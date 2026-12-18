#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
MAYANK PREMIUM STOCK SCREENER | DHAN AUTO LOGIN | LIVE + CONFIRMED ALERTS
Based on the user's Pine Script:
GapUp GapDown - 10 SMA + 50/200 Bullish Filter + Trade Box.

ALERT-ONLY APPLICATION. No order placement code.

Requires:  pip install requests websocket-client certifi
(The dhanhq SDK is no longer needed.)
"""

from __future__ import annotations

import base64
import csv
import hashlib
import hmac
import json
import os
import queue
import sqlite3
import struct
import ssl
import certifi
import subprocess
import sys
import threading
import time
import urllib.parse
import urllib.request
from dataclasses import dataclass, asdict
from datetime import datetime, date, time as dt_time, timedelta, timezone
from pathlib import Path
from typing import Optional

import requests
import tkinter as tk
from tkinter import ttk, messagebox, filedialog
from tkinter import font as tkfont

try:
    from zoneinfo import ZoneInfo
    IST = ZoneInfo("Asia/Kolkata")
except Exception:
    IST = timezone(timedelta(hours=5, minutes=30))

RESOURCE_DIR = Path(getattr(sys, "_MEIPASS", Path(__file__).resolve().parent))
if getattr(sys, "frozen", False) and sys.platform == "darwin":
    APP_DIR = Path.home() / "Library" / "Application Support" / "MAYANK PREMIUM STOCK SCREENER"
else:
    APP_DIR = Path(__file__).resolve().parent
APP_DIR.mkdir(parents=True, exist_ok=True)
DATA_DIR = APP_DIR / "data"
DATA_DIR.mkdir(parents=True, exist_ok=True)
CONFIG_FILE = APP_DIR / "mayank_dhan_gap_scanner_config.json"
TOKEN_CACHE = DATA_DIR / "dhan_token_cache.json"
DB_PATH = DATA_DIR / "mayank_gap_scanner.sqlite3"
SCRIP_URL = "https://images.dhan.co/api-data/api-scrip-master.csv"
Dhan_API = "https://api.dhan.co/v2"
AUTH_URL = "https://auth.dhan.co/app/generateAccessToken"


def now_ist():
    return datetime.now(IST)


def today_ist():
    return now_ist().date()


def last_completed_session():
    """Most recent weekday whose daily candle is complete (after 15:35 IST, today counts)."""
    n = now_ist()
    d = n.date()
    if n.time() < dt_time(15, 35):
        d -= timedelta(days=1)
    while d.weekday() >= 5:
        d -= timedelta(days=1)
    return d


def safe_float(value, default=0.0):
    try:
        if value is None or value == "":
            return default
        return float(value)
    except (TypeError, ValueError):
        return default


def fmt_price(value):
    return "-" if value is None else f"{float(value):,.2f}"


def parse_expiry(value):
    if not value:
        return None
    raw = str(value).strip().replace("Z", "")
    formats = (
        "%d/%m/%Y %H:%M", "%d/%m/%Y %H:%M:%S",
        "%Y-%m-%dT%H:%M:%S.%f", "%Y-%m-%dT%H:%M:%S",
        "%Y-%m-%d %H:%M:%S", "%Y-%m-%dT%H:%M",
        "%Y-%m-%d %H:%M",
    )
    for fmt in formats:
        try:
            return datetime.strptime(raw, fmt).replace(tzinfo=IST)
        except ValueError:
            continue
    try:
        return datetime.fromisoformat(raw).replace(tzinfo=IST)
    except ValueError:
        return None


# =============================================================================
# Settings: Pine Script defaults preserved
# =============================================================================

@dataclass
class StrategySettings:
    enable_signal: bool = True
    show_gapup: bool = True
    show_gapdown: bool = True
    bullish_only: bool = True
    volume_length: int = 20
    volume_multiplier: float = 1.5
    show_low_volume_gap: bool = True
    require_bullish_candle: bool = True
    require_bearish_candle: bool = True
    use_previous_candle_size_filter: bool = True
    max_previous_candle_size_percent: float = 5.0
    require_gapup_low_above_previous_low: bool = True
    require_gapdown_high_below_previous_high: bool = True
    enable_10_sma_filter: bool = True
    sma_10_length: int = 10
    maximum_distance_from_10_sma_percent: float = 1.0
    gapup_sma_reference: str = "Open"
    enable_50_200_filter: bool = True
    require_price_above_50_200: bool = True
    require_recent_50_200_cross: bool = False
    recent_cross_bars: int = 20
    # Individual desktop alert switches (all enabled by default for compatibility).
    alert_gapup_high_volume: bool = True
    alert_gapup_low_volume: bool = True
    alert_gapup_buy: bool = True
    alert_sma50_200_cross: bool = True


DEFAULTS = {
    "dhan_client_id": "",
    "dhan_pin": "",
    "dhan_totp_secret": "",
    "dhan_token": "",
    "auto_token": True,
    "remember_login": True,
    "max_live_symbols": "5000",
    "refresh_history_days": 7,
    "theme": "Dark",
    **asdict(StrategySettings()),
}


def load_config():
    cfg = dict(DEFAULTS)
    try:
        with open(CONFIG_FILE, "r", encoding="utf-8") as f:
            cfg.update(json.load(f))
    except Exception:
        pass
    for key, env in (
        ("dhan_client_id", "DHAN_CLIENT_ID"),
        ("dhan_pin", "DHAN_PIN"),
        ("dhan_totp_secret", "DHAN_TOTP_SECRET"),
        ("dhan_token", "DHAN_ACCESS_TOKEN"),
    ):
        if not cfg.get(key) and os.environ.get(env):
            cfg[key] = os.environ[env]
    return cfg


def save_config(cfg):
    out = dict(cfg)
    if not out.get("remember_login", True):
        for key in ("dhan_pin", "dhan_totp_secret", "dhan_token"):
            out[key] = ""
    with open(CONFIG_FILE, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    try:
        os.chmod(CONFIG_FILE, 0o600)
    except OSError:
        pass


# =============================================================================
# Dhan automatic login: PIN + TOTP, token validation, renewal, recovery
# =============================================================================

def totp_now(secret, timestamp=None, step=30, digits=6):
    sec = str(secret).strip()
    if sec.lower().startswith("otpauth://"):
        parsed = urllib.parse.parse_qs(urllib.parse.urlparse(sec).query)
        sec = (parsed.get("secret") or [""])[0]
    sec = sec.replace(" ", "").replace("-", "").upper()
    if not sec:
        raise ValueError("Dhan TOTP secret is empty.")
    sec += "=" * (-len(sec) % 8)
    key = base64.b32decode(sec, casefold=True)
    counter = int((time.time() if timestamp is None else timestamp) // step)
    digest = hmac.new(key, struct.pack(">Q", counter), hashlib.sha1).digest()
    offset = digest[-1] & 0x0F
    code = (struct.unpack(">I", digest[offset:offset + 4])[0] & 0x7FFFFFFF) % (10 ** digits)
    return str(code).zfill(digits)


class TokenInvalid(RuntimeError):
    pass


class DhanTokenManager:
    def __init__(self, cfg, log):
        self.client_id = str(cfg.get("dhan_client_id", "")).strip()
        self.manual_token = str(cfg.get("dhan_token", "")).strip()
        self.pin = str(cfg.get("dhan_pin", "")).strip()
        self.totp_secret = str(cfg.get("dhan_totp_secret", "")).strip()
        self.auto = bool(cfg.get("auto_token", True))
        self.log = log
        self.http = requests.Session()
        self.lock = threading.RLock()
        self.token = None
        self.expiry = None

    @staticmethod
    def mask(token):
        return "••••" + token[-4:] if token else "not available"

    def _profile(self, token):
        try:
            r = self.http.get(
                Dhan_API + "/profile",
                headers={"access-token": token, "client-id": self.client_id, "Accept": "application/json"},
                timeout=25,
            )
        except requests.RequestException as exc:
            raise RuntimeError(f"Dhan profile request failed: {exc}") from exc
        if r.status_code in (401, 403):
            raise TokenInvalid(f"Dhan token rejected (HTTP {r.status_code}).")
        if r.status_code != 200:
            raise RuntimeError(f"Dhan profile HTTP {r.status_code}: {r.text[:250]}")
        try:
            data = r.json()
        except ValueError as exc:
            raise RuntimeError("Dhan profile returned invalid JSON.") from exc
        if isinstance(data, dict) and (
            data.get("errorCode") in ("DH-901", "DH-902")
            or data.get("errorType") == "Invalid_Authentication"
        ):
            raise TokenInvalid(str(data.get("errorMessage", "Invalid Dhan authentication")))
        return data

    def _save_token_cache(self):
        if not self.token:
            return
        try:
            with open(TOKEN_CACHE, "w", encoding="utf-8") as f:
                json.dump({
                    "client_id": self.client_id,
                    "token": self.token,
                    "expiry": self.expiry.isoformat() if self.expiry else None,
                    "saved_at": now_ist().isoformat(),
                }, f, indent=2)
            try:
                os.chmod(TOKEN_CACHE, 0o600)
            except OSError:
                pass
        except Exception as exc:
            self.log(f"Token cache could not be saved: {exc}")

    def _load_token_cache(self):
        try:
            with open(TOKEN_CACHE, "r", encoding="utf-8") as f:
                data = json.load(f)
            if data.get("client_id") == self.client_id:
                return data.get("token")
        except Exception:
            pass
        return None

    def _extract_token(self, response, label):
        try:
            data = response.json()
        except ValueError:
            data = {}
        token = None
        if isinstance(data, dict):
            token = data.get("accessToken") or data.get("access_token") or data.get("token")
        if response.status_code != 200 or not token:
            raise RuntimeError(f"{label} failed (HTTP {response.status_code}): {response.text[:300]}")
        expiry = parse_expiry(data.get("expiryTime") or data.get("expiry_time"))
        return str(token), expiry

    def generate(self):
        if not self.client_id or not self.pin or not self.totp_secret:
            raise RuntimeError("Automatic login requires Dhan Client ID, PIN and TOTP secret.")
        last_error = None
        for attempt in range(1, 4):
            try:
                code = totp_now(self.totp_secret, now_ist().timestamp())
                response = self.http.post(
                    AUTH_URL,
                    params={"dhanClientId": self.client_id, "pin": self.pin, "totp": code},
                    timeout=30,
                )
                token, expiry = self._extract_token(response, "Dhan automatic token generation")
                self.token, self.expiry = token, expiry
                self._save_token_cache()
                self.log(f"Dhan access token generated ({self.mask(token)}), valid till {expiry or 'unknown'}.")
                return token
            except Exception as exc:
                last_error = exc
                self.log(f"Dhan auto-login attempt {attempt}/3 failed: {str(exc)[:180]}")
                if attempt < 3:
                    message = str(exc).lower()
                    wait = 125 if any(x in message for x in ("2 minute", "once every", "rate", "too many")) else 31
                    time.sleep(wait)
        raise RuntimeError(
            f"Dhan automatic login failed: {last_error}. Check Client ID, PIN, TOTP secret, "
            "TOTP activation and your computer clock."
        )

    def renew(self, old_token):
        response = self.http.get(
            Dhan_API + "/RenewToken",
            headers={
                "access-token": old_token,
                "dhanClientId": self.client_id,
                "Content-Type": "application/json",
            },
            timeout=30,
        )
        token, expiry = self._extract_token(response, "Dhan token renewal")
        self.token, self.expiry = token, expiry
        self._save_token_cache()
        self.log(f"Dhan access token renewed ({self.mask(token)}), valid till {expiry or 'unknown'}.")
        return token

    def ensure(self, need_until=None):
        with self.lock:
            if not self.client_id:
                raise RuntimeError("Dhan Client ID is missing.")
            candidates = []
            cached = self._load_token_cache() if self.auto else None
            for source, token in (("cache", cached), ("settings", self.manual_token)):
                if token and token not in [item[1] for item in candidates]:
                    candidates.append((source, token))
            for source, token in candidates:
                try:
                    profile = self._profile(token)
                except TokenInvalid:
                    self.log(f"Saved Dhan token ({source}) is expired or invalid.")
                    continue
                expiry = parse_expiry(profile.get("tokenValidity"))
                if expiry is None or need_until is None or expiry >= need_until:
                    self.token, self.expiry = token, expiry
                    if source != "cache":
                        self._save_token_cache()
                    self.log(f"Dhan login OK ({source}), valid till {expiry or 'unknown'}.")
                    return token
                if self.auto:
                    try:
                        self.log(f"Dhan token expires {expiry}; trying renewal.")
                        return self.renew(token)
                    except Exception as exc:
                        self.log(f"Token renewal failed ({str(exc)[:140]}). Trying fresh auto-login.")
                else:
                    self.token, self.expiry = token, expiry
                    self.log(f"Warning: token expires {expiry}; auto-token is disabled.")
                    return token
            if self.auto:
                return self.generate()
            raise RuntimeError("Dhan token missing/expired and automatic token login is disabled.")

    def recover(self, failed_token=None):
        with self.lock:
            if self.token and failed_token and self.token != failed_token:
                return self.token
            if not self.auto:
                raise RuntimeError("Dhan token rejected and automatic login is disabled.")
            self.log("Dhan rejected the token. Starting automatic token recovery.")
            return self.generate()


# =============================================================================
# Dhan REST data client and NSE equity instrument master
# =============================================================================

class DhanClient:
    def __init__(self, client_id, token, token_manager, log):
        self.client_id = client_id
        self.token = token
        self.token_manager = token_manager
        self.log = log
        self.session = requests.Session()
        self.session.headers.update({
            "access-token": token,
            "client-id": client_id,
            "Content-Type": "application/json",
            "Accept": "application/json",
        })
        self.lock = threading.Lock()
        self.last_call = 0.0

    def set_token(self, token):
        self.token = token
        self.session.headers["access-token"] = token

    def request(self, method, path, body=None, tries=3):
        last_error = None
        recovered = False
        for attempt in range(tries):
            with self.lock:
                wait = 0.30 - (time.time() - self.last_call)
                if wait > 0:
                    time.sleep(wait)
                try:
                    response = self.session.request(method, Dhan_API + path, json=body, timeout=35)
                except requests.RequestException as exc:
                    response = None
                    last_error = exc
                self.last_call = time.time()
            if response is None:
                time.sleep(1 + attempt)
                continue
            if response.status_code in (401, 403) and not recovered:
                recovered = True
                new_token = self.token_manager.recover(self.token)
                self.set_token(new_token)
                continue
            if response.status_code == 429 or response.status_code >= 500:
                last_error = RuntimeError(f"HTTP {response.status_code}: {response.text[:200]}")
                time.sleep(1.5 * (attempt + 1))
                continue
            if response.status_code >= 400:
                raise RuntimeError(f"Dhan HTTP {response.status_code}: {response.text[:350]}")
            try:
                data = response.json() if response.text else {}
            except ValueError as exc:
                raise RuntimeError("Dhan returned invalid JSON.") from exc
            if isinstance(data, dict) and str(data.get("status", "")).lower() in ("failure", "failed", "error"):
                raise RuntimeError(str(data.get("remarks") or data.get("message") or data)[:300])
            return data
        raise RuntimeError(f"Dhan API request failed after retries: {last_error}")

    def profile(self):
        return self.request("GET", "/profile")

    def historical_daily(self, security_id, from_date, to_date):
        body = {
            "securityId": str(security_id),
            "exchangeSegment": "NSE_EQ",
            "instrument": "EQUITY",
            "expiryCode": 0,
            "oi": False,
            "fromDate": from_date.strftime("%Y-%m-%d"),
            "toDate": to_date.strftime("%Y-%m-%d"),
        }
        try:
            result = self.request("POST", "/charts/historical", body)
        except Exception as exc:
            # A one-session-only request can be rejected by Dhan when that day's
            # candle is not yet available. Retry with a wider window that includes
            # the most recent cached session; SQLite upsert safely de-duplicates it.
            if "DH-907" not in str(exc):
                raise
            retry_from = from_date - timedelta(days=7)
            retry_body = dict(body)
            retry_body["fromDate"] = retry_from.strftime("%Y-%m-%d")
            self.log(
                f"Dhan DH-907 for {security_id}; retrying daily history "
                f"from {retry_body['fromDate']} to {retry_body['toDate']}."
            )
            result = self.request("POST", "/charts/historical", retry_body)
        data = result.get("data", result) if isinstance(result, dict) else {}
        if not isinstance(data, dict):
            raise RuntimeError(f"Unexpected daily-history response for security {security_id}.")
        ts = data.get("timestamp") or []
        arrays = [data.get(k) or [] for k in ("open", "high", "low", "close", "volume")]
        n = min([len(ts)] + [len(a) for a in arrays]) if ts else 0
        rows = []
        for i in range(n):
            raw = float(ts[i])
            if raw > 1e12:
                raw /= 1000.0
            dt = datetime.fromtimestamp(raw, timezone.utc).astimezone(IST).date()
            rows.append((
                dt.isoformat(),
                float(arrays[0][i]), float(arrays[1][i]), float(arrays[2][i]),
                float(arrays[3][i]), float(arrays[4][i]),
            ))
        return rows


def load_nse_equity_master(log):
    """Load current Dhan scrip master and return NSE cash EQ instruments."""
    last_error = None
    for url in (SCRIP_URL, "https://images.dhan.co/api-data/api-scrip-master-detailed.csv"):
        try:
            log("Downloading Dhan NSE instrument master...")
            response = requests.get(url, timeout=90, headers={"User-Agent": "Mozilla/5.0"})
            response.raise_for_status()
            text = response.content.decode("utf-8-sig", errors="replace")
            reader = csv.DictReader(text.splitlines())
            instruments = []
            seen = set()
            for row in reader:
                exchange = str(row.get("SEM_EXM_EXCH_ID") or row.get("EXCH_ID") or "").strip().upper()
                segment = str(row.get("SEM_SEGMENT") or row.get("SEGMENT") or "").strip().upper()
                instrument = str(row.get("SEM_INSTRUMENT_NAME") or row.get("INSTRUMENT") or "").strip().upper()
                series = str(row.get("SEM_SERIES") or row.get("SERIES") or "").strip().upper()
                security_id = str(row.get("SEM_SMST_SECURITY_ID") or row.get("SECURITY_ID") or "").strip()
                symbol = str(row.get("SEM_TRADING_SYMBOL") or row.get("TRADING_SYMBOL") or "").strip()
                if exchange != "NSE" or segment != "E" or instrument != "EQUITY":
                    continue
                if series and series != "EQ":
                    continue
                if not security_id.isdigit() or not symbol:
                    continue
                if security_id in seen:
                    continue
                seen.add(security_id)
                display = str(row.get("SEM_CUSTOM_SYMBOL") or row.get("DISPLAY_NAME") or symbol).strip()
                instruments.append({
                    "security_id": security_id,
                    "symbol": symbol,
                    "display": display,
                    "exchange_segment": "NSE_EQ",
                })
            if instruments:
                instruments.sort(key=lambda x: x["symbol"])
                log(f"Dhan master loaded: {len(instruments)} NSE EQ stocks.")
                return instruments
            raise RuntimeError("No NSE EQ stocks found in Dhan master. Check master CSV column names.")
        except Exception as exc:
            last_error = exc
            log(f"Instrument master source failed: {exc}")
    raise RuntimeError(f"Could not load Dhan NSE EQ instrument master: {last_error}")


# =============================================================================
# Strategy engine: exact signal conditions from the uploaded Pine Script
# =============================================================================

@dataclass
class DailyBar:
    day: date
    open: float
    high: float
    low: float
    close: float
    volume: float


def sma(values, length):
    if length <= 0 or len(values) < length:
        return None
    return sum(values[-length:]) / length


def evaluate_pine_conditions(history, live, cfg):
    # Pine ta.sma includes the current developing daily candle.
    bars = [bar for bar in history if bar.day < live.day] + [live]
    required = max(200, cfg.volume_length, cfg.sma_10_length)
    if len(bars) < required + 1:
        return {"ready": False, "signals": [], "reason": f"Need {required} completed daily bars"}

    prev = bars[-2]
    closes = [b.close for b in bars]
    volumes = [b.volume for b in bars]
    sma10 = sma(closes, cfg.sma_10_length)
    sma50 = sma(closes, 50)
    sma200 = sma(closes, 200)
    avg_volume = sma(volumes, cfg.volume_length)

    previous_range = prev.high - prev.low
    previous_size_pct = previous_range / prev.close * 100 if prev.close else None
    previous_size_allowed = (
        not cfg.use_previous_candle_size_filter or
        (previous_size_pct is not None and previous_size_pct <= cfg.max_previous_candle_size_percent)
    )

    high_volume = avg_volume is not None and live.volume >= avg_volume * cfg.volume_multiplier
    low_volume = avg_volume is not None and live.volume < avg_volume * cfg.volume_multiplier
    bullish_candle = live.close > live.open
    bearish_candle = live.close < live.open

    bullish_alignment = sma50 is not None and sma200 is not None and sma50 > sma200
    price_above_50_200 = (
        sma50 is not None and sma200 is not None and
        live.close > sma50 and live.close > sma200
    )

    prev_sma50 = sma(closes[:-1], 50)
    prev_sma200 = sma(closes[:-1], 200)
    bullish_cross = (
        None not in (prev_sma50, prev_sma200, sma50, sma200)
        and prev_sma50 <= prev_sma200 and sma50 > sma200
    )

    recent_cross = False
    if cfg.require_recent_50_200_cross:
        # Search current + configured previous bars, mirroring ta.barssince().
        first = max(200, len(bars) - cfg.recent_cross_bars - 1)
        for end in range(first, len(bars)):
            c = [b.close for b in bars[:end + 1]]
            p = [b.close for b in bars[:end]]
            a50, a200 = sma(c, 50), sma(c, 200)
            p50, p200 = sma(p, 50), sma(p, 200)
            if None not in (a50, a200, p50, p200) and p50 <= p200 and a50 > a200:
                recent_cross = True
                break

    bullish_50_200_condition = (
        not cfg.enable_50_200_filter or (
            bullish_alignment and
            (not cfg.require_price_above_50_200 or price_above_50_200) and
            (not cfg.require_recent_50_200_cross or recent_cross)
        )
    )

    sma_reference_price = (
        live.open if cfg.gapup_sma_reference == "Open" else
        live.close if cfg.gapup_sma_reference == "Close" else live.high
    )
    distance_from_10 = abs(sma_reference_price - sma10) / sma10 * 100 if sma10 else None
    gapup_near_10 = (
        not cfg.enable_10_sma_filter or
        (distance_from_10 is not None and distance_from_10 <= cfg.maximum_distance_from_10_sma_percent)
    )

    gap_up = live.open > prev.close
    close_above_previous_high = live.close > prev.high
    gapup_low_above_previous_low = live.low > prev.low
    gapup_low_condition = not cfg.require_gapup_low_above_previous_low or gapup_low_above_previous_low
    gapup_bullish_condition = not cfg.bullish_only or bullish_candle
    gapup_candle_condition = bullish_candle if cfg.require_bullish_candle else gapup_bullish_condition

    gapup_price_condition = (
        gap_up and close_above_previous_high and gapup_low_condition and
        previous_size_allowed and gapup_candle_condition and
        gapup_near_10 and bullish_50_200_condition
    )

    # GapDown calculations retained for dashboard parity, but the uploaded
    # Pine source has no GapDown alertcondition(), so they do not notify.
    gap_down = live.open < prev.close
    close_below_previous_low = live.close < prev.low
    gapdown_high_below_previous_high = live.high < prev.high
    gapdown_high_condition = (
        not cfg.require_gapdown_high_below_previous_high or gapdown_high_below_previous_high
    )
    gapdown_bearish_condition = not cfg.require_bearish_candle or bearish_candle
    gapdown_price_condition = (
        gap_down and close_below_previous_low and gapdown_high_condition and
        previous_size_allowed and gapdown_bearish_condition
    )

    signals = []
    if cfg.enable_signal and cfg.show_gapup and gapup_price_condition:
        if high_volume and cfg.alert_gapup_high_volume:
            signals.append(("GAPUP_HIGH_VOLUME", "GapUp HIGH VOLUME", "BUY"))
        if low_volume and cfg.show_low_volume_gap and cfg.alert_gapup_low_volume:
            signals.append(("GAPUP_LOW_VOLUME", "GapUp LOW VOLUME", "BUY"))
        if (high_volume or low_volume) and cfg.alert_gapup_buy:
            signals.append(("GAPUP_BUY", "GapUp BUY", "BUY"))

    # Pine alertcondition for 50/200 crossover is independently selectable.
    if bullish_cross and cfg.alert_sma50_200_cross:
        signals.append(("SMA50_200_CROSS", "50 SMA Crossed Above 200 SMA", "CROSS"))

    return {
        "ready": True,
        "signals": signals,
        "sma10": sma10, "sma50": sma50, "sma200": sma200,
        "avg_volume": avg_volume, "high_volume": high_volume, "low_volume": low_volume,
        "previous_high": prev.high, "previous_low": prev.low,
        "buy_reference": prev.high, "stop_reference": prev.low,
        "distance_10": distance_from_10, "previous_size_pct": previous_size_pct,
        "gapdown_condition": gapdown_price_condition,
    }


# =============================================================================
# SQLite storage: daily candle cache + signal history + duplicate protection
# =============================================================================

class Store:
    def __init__(self):
        self.conn = sqlite3.connect(DB_PATH, check_same_thread=False)
        self.lock = threading.RLock()
        with self.conn:
            self.conn.execute("""
                CREATE TABLE IF NOT EXISTS daily_bars(
                    security_id TEXT NOT NULL, symbol TEXT NOT NULL, day TEXT NOT NULL,
                    open REAL, high REAL, low REAL, close REAL, volume REAL,
                    PRIMARY KEY(security_id, day)
                )
            """)
            self.conn.execute("""
                CREATE TABLE IF NOT EXISTS signals(
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    trading_date TEXT NOT NULL, event_time TEXT NOT NULL,
                    security_id TEXT NOT NULL, symbol TEXT NOT NULL,
                    signal_key TEXT NOT NULL, signal_name TEXT NOT NULL,
                    side TEXT NOT NULL, stage TEXT NOT NULL, price REAL, volume REAL,
                    buy_reference REAL, stop_reference REAL,
                    UNIQUE(trading_date, security_id, signal_key, stage)
                )
            """)
            self.conn.execute("""
                CREATE TABLE IF NOT EXISTS history_sync(
                    security_id TEXT PRIMARY KEY,
                    sync_date TEXT NOT NULL,
                    last_bar_day TEXT
                )
            """)

    def history_synced_today(self, security_id, day):
        with self.lock:
            row = self.conn.execute(
                "SELECT sync_date FROM history_sync WHERE security_id=?", (str(security_id),)
            ).fetchone()
        return bool(row and row[0] == day.isoformat())

    def mark_history_synced(self, security_id, day, last_bar_day=None):
        with self.lock, self.conn:
            self.conn.execute("""
                INSERT INTO history_sync(security_id,sync_date,last_bar_day) VALUES(?,?,?)
                ON CONFLICT(security_id) DO UPDATE SET
                    sync_date=excluded.sync_date, last_bar_day=excluded.last_bar_day
            """, (str(security_id), day.isoformat(), last_bar_day.isoformat() if last_bar_day else None))

    def get_bars(self, security_id):
        with self.lock:
            rows = self.conn.execute("""
                SELECT day,open,high,low,close,volume FROM daily_bars
                WHERE security_id=? ORDER BY day
            """, (str(security_id),)).fetchall()
        return [DailyBar(date.fromisoformat(r[0]), *map(float, r[1:])) for r in rows]

    def upsert_bars(self, security_id, symbol, rows):
        if not rows:
            return
        with self.lock, self.conn:
            self.conn.executemany("""
                INSERT INTO daily_bars(security_id,symbol,day,open,high,low,close,volume)
                VALUES(?,?,?,?,?,?,?,?)
                ON CONFLICT(security_id,day) DO UPDATE SET
                    symbol=excluded.symbol, open=excluded.open, high=excluded.high,
                    low=excluded.low, close=excluded.close, volume=excluded.volume
            """, [(str(security_id), symbol, *row) for row in rows])

    def add_signal_once(self, instrument, signal, stage, live, result):
        key, name, side = signal
        with self.lock, self.conn:
            cur = self.conn.execute("""
                INSERT OR IGNORE INTO signals
                (trading_date,event_time,security_id,symbol,signal_key,signal_name,side,stage,price,volume,buy_reference,stop_reference)
                VALUES(?,?,?,?,?,?,?,?,?,?,?,?)
            """, (
                today_ist().isoformat(), now_ist().strftime("%Y-%m-%d %H:%M:%S"),
                instrument["security_id"], instrument["symbol"], key, name, side, stage,
                live.close, live.volume, result.get("buy_reference"), result.get("stop_reference")
            ))
            return cur.rowcount == 1

    def recent_signals(self, limit=1000):
        with self.lock:
            return self.conn.execute("""
                SELECT trading_date,event_time,symbol,signal_name,side,stage,price,volume,buy_reference,stop_reference
                FROM signals
                ORDER BY trading_date DESC, event_time DESC, id DESC
                LIMIT ?
            """, (limit,)).fetchall()

    def signals_for_day(self, selected_day, days_back=30):
        """Return alerts for one date, restricted to the rolling last-N-day archive."""
        selected = selected_day.isoformat()
        earliest = (today_ist() - timedelta(days=days_back - 1)).isoformat()
        if selected < earliest or selected > today_ist().isoformat():
            return []
        with self.lock:
            return self.conn.execute("""
                SELECT trading_date,event_time,symbol,signal_name,side,stage,price,volume,buy_reference,stop_reference
                FROM signals WHERE trading_date=? ORDER BY event_time DESC, id DESC
            """, (selected,)).fetchall()

    def signals_last_days(self, days_back=30):
        earliest = (today_ist() - timedelta(days=days_back - 1)).isoformat()
        with self.lock:
            return self.conn.execute("""
                SELECT trading_date,event_time,symbol,signal_name,side,stage,price,volume,buy_reference,stop_reference
                FROM signals WHERE trading_date>=? AND trading_date<=?
                ORDER BY trading_date DESC,event_time DESC,id DESC
            """, (earliest, today_ist().isoformat())).fetchall()

    def calendar_signal_summary(self, days_back=30):
        """Return per-date alert counts and distinct symbols for the rolling calendar."""
        earliest = (today_ist() - timedelta(days=days_back - 1)).isoformat()
        with self.lock:
            rows = self.conn.execute("""
                SELECT trading_date, COUNT(*) AS alert_count,
                       GROUP_CONCAT(DISTINCT symbol) AS symbols
                FROM signals
                WHERE trading_date>=? AND trading_date<=?
                GROUP BY trading_date
                ORDER BY trading_date
            """, (earliest, today_ist().isoformat())).fetchall()
        return {r[0]: {"count": int(r[1]), "symbols": (r[2] or "").split(",") if r[2] else []} for r in rows}

    def saved_instruments(self):
        """Distinct instruments already represented in the local candle database."""
        with self.lock:
            rows = self.conn.execute(
                "SELECT security_id, symbol FROM daily_bars GROUP BY security_id, symbol ORDER BY symbol"
            ).fetchall()
        return [{"security_id": str(r[0]), "symbol": r[1], "display": r[1], "exchange_segment": "NSE_EQ"} for r in rows]

    def save_database_copy(self, path):
        """Create a consistent standalone SQLite backup of candles and alerts."""
        target = sqlite3.connect(path)
        try:
            with self.lock:
                self.conn.backup(target)
        finally:
            target.close()

    def load_database_copy(self, path):
        """Merge a saved scanner database into the current local database."""
        source = sqlite3.connect(path)
        try:
            with self.lock, self.conn:
                for table in ("daily_bars", "signals", "history_sync"):
                    columns = [r[1] for r in self.conn.execute(f"PRAGMA table_info({table})").fetchall()]
                    if table == "signals":
                        columns = [c for c in columns if c != "id"]
                    names = ",".join(columns)
                    placeholders = ",".join("?" for _ in columns)
                    rows = source.execute(f"SELECT {names} FROM {table}").fetchall()
                    if rows:
                        if table == "signals":
                            self.conn.executemany(
                                f"INSERT OR IGNORE INTO {table} ({names}) VALUES ({placeholders})", rows
                            )
                        else:
                            self.conn.executemany(
                                f"INSERT OR REPLACE INTO {table} ({names}) VALUES ({placeholders})", rows
                            )
            return True
        finally:
            source.close()

    def add_historical_signal_once(self, instrument, signal, trading_day, live, result):
        key, name, side = signal
        with self.lock, self.conn:
            cur = self.conn.execute("""
                INSERT OR IGNORE INTO signals
                (trading_date,event_time,security_id,symbol,signal_key,signal_name,side,stage,price,volume,buy_reference,stop_reference)
                VALUES(?,?,?,?,?,?,?,?,?,?,?,?)
            """, (
                trading_day.isoformat(), datetime.combine(trading_day, dt_time(15, 35), tzinfo=IST).strftime("%Y-%m-%d %H:%M:%S"),
                instrument["security_id"], instrument["symbol"], key, name, side, "HISTORICAL",
                live.close, live.volume, result.get("buy_reference"), result.get("stop_reference")
            ))
            return cur.rowcount == 1

    def export_csv(self, path):
        rows = self.recent_signals(200000)
        with open(path, "w", newline="", encoding="utf-8-sig") as f:
            writer = csv.writer(f)
            writer.writerow(["Date","Time","Symbol","Signal","Side","Stage","Price","Volume","BUY Reference","STOP Reference"])
            writer.writerows(rows)


# =============================================================================
# Dhan Market Feed v2 - direct WebSocket (no dhanhq SDK)
# =============================================================================

class DhanLiveFeed:
    """Direct Dhan Market Feed v2 client. Quote packets for NSE_EQ."""
    WS_URL = "wss://api-feed.dhan.co"
    FATAL_CODES = {806, 808}
    DISCONNECT_REASONS = {
        805: "Too many websocket connections (max 5) - close other Dhan feed sessions",
        806: "Data APIs not subscribed on this Dhan account",
        807: "Access token expired",
        808: "Invalid client id",
        809: "Access token is invalid",
        810: "Client ID is invalid",
    }

    def __init__(self, client_id, token, instruments, on_tick, on_status, token_provider=None):
        self.client_id = client_id
        self.token = token
        self.instruments = instruments
        self.on_tick = on_tick
        self.on_status = on_status
        self.token_provider = token_provider
        self.ws = None
        self.thread = None
        self.stop_event = threading.Event()
        self.fatal = False

    def start(self):
        self.thread = threading.Thread(target=self._run, daemon=True, name="DhanMarketFeed")
        self.thread.start()

    def _run(self):
        try:
            import websocket
        except ImportError:
            self.on_status("Dhan live feed failed: run  pip install websocket-client")
            return
        delay = 2
        while not self.stop_event.is_set() and not self.fatal:
            try:
                if not self.token and self.token_provider:
                    try:
                        try:
                            self.token = self.token_provider(force=True)
                        except TypeError:
                            self.token = self.token_provider()
                    except Exception as exc:
                        self.on_status(f"Token refresh warning: {exc}")
                        self.on_status("Will retry token recovery after the reconnect delay.")
                url = (f"{self.WS_URL}?version=2&token={self.token}"
                       f"&clientId={self.client_id}&authType=2")
                opened = {"ok": False, "at": 0.0}

                def on_open(ws):
                    opened["ok"] = True
                    opened["at"] = time.monotonic()
                    self.on_status("Dhan WebSocket authenticated; subscribing to symbols...")
                    threading.Thread(target=self._subscribe, args=(ws,), daemon=True).start()

                def on_message(ws, message):
                    if isinstance(message, (bytes, bytearray)):
                        self._parse(ws, bytes(message))

                def on_error(ws, error):
                    self.on_status(f"Dhan WebSocket error: {error}")

                def on_close(ws, code, msg):
                    if not self.stop_event.is_set() and not self.fatal:
                        self.on_status("Dhan WebSocket disconnected; reconnecting automatically...")

                self.ws = websocket.WebSocketApp(
                    url, on_open=on_open, on_message=on_message,
                    on_error=on_error, on_close=on_close,
                )
                self.ws.run_forever(
                    ping_interval=20,
                    ping_timeout=10,
                    sslopt={
                        "cert_reqs": ssl.CERT_REQUIRED,
                        "ca_certs": certifi.where(),
                        "check_hostname": True,
                    },
                )  # TLS verification remains enabled using certifi's CA bundle
                # Reset exponential backoff only after a stable connection.
                if opened["ok"] and time.monotonic() - opened["at"] >= 20:
                    delay = 2
                else:
                    delay = min(max(delay * 2, 4), 60)
            except Exception as exc:
                self.on_status(f"Dhan live feed stopped: {exc}")
            if self.stop_event.is_set() or self.fatal:
                break
            self.on_status(f"Reconnecting Dhan WebSocket in {delay} seconds...")
            self.stop_event.wait(delay)
            delay = min(delay * 2, 30)

    def _subscribe(self, ws):
        ids = [str(x["security_id"]) for x in self.instruments]
        self.on_status(f"Subscribing {len(ids)} NSE EQ symbols using Dhan Quote feed...")
        try:
            for i in range(0, len(ids), 100):          # Dhan allows max 100 per message
                if self.stop_event.is_set():
                    return
                chunk = ids[i:i + 100]
                ws.send(json.dumps({
                    "RequestCode": 17,                  # 17 = Quote
                    "InstrumentCount": len(chunk),
                    "InstrumentList": [
                        {"ExchangeSegment": "NSE_EQ", "SecurityId": sid} for sid in chunk
                    ],
                }))
                time.sleep(0.05)
            self.on_status("Dhan WebSocket connected. Live ticks active.")
        except Exception as exc:
            self.on_status(f"Dhan subscribe error: {exc}")

    def _parse(self, ws, data):
        try:
            offset = 0
            while offset + 8 <= len(data):
                code = data[offset]
                length = struct.unpack_from("<H", data, offset + 1)[0]
                if length < 8 or offset + length > len(data):
                    length = len(data) - offset
                pkt = data[offset:offset + length]
                offset += length
                if code == 50:                           # server disconnect
                    reason = struct.unpack_from("<h", pkt, 8)[0] if len(pkt) >= 10 else 0
                    text = self.DISCONNECT_REASONS.get(reason, f"code {reason}")
                    self.on_status(f"Dhan feed disconnected by server: {text}")
                    if reason in (807, 809):
                        # Dhan explicitly rejected the token. Force token-manager
                        # validation/regeneration before the next reconnect.
                        self.token = None
                    if reason in self.FATAL_CODES or reason == 810:
                        self.fatal = True
                    try:
                        ws.close()
                    except Exception:
                        pass
                    return
                if code == 4 and len(pkt) >= 50:         # Quote packet
                    sid = struct.unpack_from("<i", pkt, 4)[0]
                    ltp = struct.unpack_from("<f", pkt, 8)[0]
                    volume = struct.unpack_from("<i", pkt, 22)[0]
                    day_open = struct.unpack_from("<f", pkt, 34)[0]
                    day_high = struct.unpack_from("<f", pkt, 42)[0]
                    day_low = struct.unpack_from("<f", pkt, 46)[0]
                    if ltp > 0:
                        self.on_tick({
                            "security_id": str(sid), "ltp": float(ltp),
                            "open": float(day_open), "high": float(day_high),
                            "low": float(day_low), "volume": float(volume),
                        })
        except Exception as exc:
            self.on_status(f"Tick parsing warning: {exc}")

    def stop(self):
        self.stop_event.set()
        try:
            if self.ws:
                self.ws.close()
        except Exception:
            pass


# =============================================================================
# Scanner worker
# =============================================================================

class ScannerWorker:
    def __init__(self, app, broker, token_manager, instruments, cfg, strategy):
        self.app = app
        self.broker = broker
        self.token_manager = token_manager
        self.instruments = instruments
        self.all_instruments = list(instruments)
        self.cfg = cfg
        self.strategy = strategy
        self.store = app.store
        self.histories = {}
        self.latest = {}
        self.by_id = {str(x["security_id"]): x for x in instruments}
        self.lock = threading.RLock()
        self.running = False
        self.feed = None
        self.confirmed_day = None
        self.warmed = 0
        self.failed = 0
        self.warmup_complete = False
        self.history_job_lock = threading.Lock()

    def _fresh_token(self, force=False):
        current = self.token_manager.token
        if force and current:
            # WebSocket explicitly rejected the token; do not reuse it just
            # because its locally stored expiry timestamp still looks valid.
            token = self.token_manager.recover(current)
            self.broker.set_token(token)
            return token
        expiry = self.token_manager.expiry
        if current and (expiry is None or expiry > now_ist() + timedelta(minutes=5)):
            self.broker.set_token(current)
            return current
        token = self.token_manager.ensure(now_ist() + timedelta(minutes=5))
        self.broker.set_token(token)
        return token

    def start(self):
        threading.Thread(target=self._warm_and_connect, daemon=True, name="DhanScannerWarmup").start()

    def _warm_and_connect(self):
        self.running = True
        today = today_ist()
        self.app.post_status(f"Loading saved history for {len(self.instruments)} NSE stocks (fast live start)...")
        for index, instrument in enumerate(self.instruments, 1):
            if not self.running:
                return
            sid = str(instrument["security_id"])
            try:
                cached = [b for b in self.store.get_bars(sid) if b.day < today]
                if len(cached) >= 200:
                    self.histories[sid] = cached[-300:]
                    self.warmed += 1
                else:
                    self.failed += 1
                    self.app.post_log(
                        f"{instrument['symbol']} skipped for now: {len(cached)}/200 saved daily candles. "
                        "Use DOWNLOAD MISSING DATA to prepare its history."
                    )
            except Exception as exc:
                self.failed += 1
                self.app.post_log(f"Local history error {instrument['symbol']}: {str(exc)[:150]}")
            if index % 250 == 0 or index == len(self.instruments):
                self.app.post_status(
                    f"Local history loaded {index}/{len(self.instruments)} | "
                    f"live-ready {self.warmed} | awaiting history {self.failed}"
                )

        if not self.running:
            return
        valid = [x for x in self.instruments if str(x["security_id"]) in self.histories]
        if not valid:
            self.app.post_status("No stocks have enough historical data. Run DOWNLOAD MISSING DATA first.")
            self.running = False
            return
        self.instruments = valid
        self.by_id = {str(x["security_id"]): x for x in valid}
        self.app.post_status(
            f"History ready: {len(valid)} stocks from local cache. Starting live feed now..."
        )
        self.feed = DhanLiveFeed(
            self.broker.client_id, self.broker.token, valid,
            self.handle_tick, self.app.post_status,
            token_provider=self._fresh_token,
        )
        self.warmup_complete = True
        self.feed.start()

    def run_history_action(self, mode):
        """Run a manual incremental history task without blocking the GUI."""
        if mode not in ("missing", "daily"):
            return
        if not self.warmup_complete:
            self.app.post_status("Wait until initial history warm-up and live-feed startup finish.")
            return
        if not self.history_job_lock.acquire(blocking=False):
            self.app.post_status("A historical-data task is already running. Please wait.")
            return
        threading.Thread(
            target=self._manual_history_job, args=(mode,), daemon=True,
            name=f"DhanHistory-{mode}"
        ).start()

    def _manual_history_job(self, mode):
        today = today_ist()
        last_done = last_completed_session()
        history_to = last_done + timedelta(days=1)   # Dhan toDate is exclusive
        completed = 0
        updated = 0
        failed = 0
        newly_ready = []
        try:
            label = "missing-history stocks" if mode == "missing" else "daily updates"
            targets = self.all_instruments if mode == "missing" else list(self.instruments)
            self.app.post_status(f"Starting {label} for {len(targets)} NSE stocks...")
            for index, instrument in enumerate(targets, 1):
                if not self.running:
                    break
                sid = str(instrument["security_id"])
                cached = [b for b in self.store.get_bars(sid) if b.day <= last_done]
                is_ready = len(cached) >= 200
                if mode == "missing" and is_ready:
                    continue
                if mode == "daily" and not is_ready:
                    continue
                if is_ready:
                    # Include the most recent cached session as an overlap. Dhan
                    # can reject a request containing only the not-yet-published
                    # current daily candle with DH-907. Upsert removes duplicates.
                    start = cached[-1].day if mode == "daily" else cached[-1].day + timedelta(days=1)
                else:
                    start = last_done - timedelta(days=500)
                if start > last_done:
                    completed += 1
                    continue
                try:
                    rows = self.broker.historical_daily(sid, start, history_to)
                    if rows:
                        self.store.upsert_bars(sid, instrument["symbol"], rows)
                        updated += len(rows)
                    refreshed = [b for b in self.store.get_bars(sid) if b.day < today]
                    if len(refreshed) >= 200:
                        self.histories[sid] = refreshed[-300:]
                        if not is_ready:
                            newly_ready.append(instrument)
                    completed += 1
                except Exception as exc:
                    failed += 1
                    self.app.post_log(f"{mode.title()} history error {instrument['symbol']}: {str(exc)[:180]}")
                if index % 25 == 0:
                    self.app.post_status(
                        f"{mode.title()} history progress {index}/{len(targets)} | "
                        f"processed {completed} | candles added {updated} | errors {failed}"
                    )
                    time.sleep(0.32)
            # A newly eligible stock must be added to the live subscription set.
            if mode == "missing" and newly_ready and self.running:
                eligible = [x for x in self.all_instruments if str(x["security_id"]) in self.histories]
                self.instruments = eligible
                self.by_id = {str(x["security_id"]): x for x in eligible}
                if self.feed:
                    self.feed.stop()
                self.feed = DhanLiveFeed(
                    self.broker.client_id, self.broker.token, eligible,
                    self.handle_tick, self.app.post_status,
                    token_provider=self._fresh_token,
                )
                self.feed.start()
            self.app.post_status(
                f"{mode.title()} history finished | stocks processed {completed} | "
                f"candles added {updated} | newly live-eligible {len(newly_ready)} | errors {failed}."
            )
            if mode == "daily" and self.running:
                try:
                    cfg = self.app.cfg
                    strategy = StrategySettings(**{k: cfg[k] for k in asdict(StrategySettings())})
                    saved = self.store.saved_instruments()
                    self.app.post_status("Daily history downloaded. Running offline scan on saved candles...")
                    self.app._offline_scan_job(saved, strategy)
                except Exception as scan_exc:
                    self.app.post_log(f"Daily offline scan error: {scan_exc}")
            self.app.events.put(("history_job_done", mode))
        finally:
            self.history_job_lock.release()

    def handle_tick(self, tick):
        sid = str(tick["security_id"])
        instrument = self.by_id.get(sid)
        history = self.histories.get(sid)
        if not instrument or not history:
            return
        ltp = tick["ltp"]
        if ltp <= 0:
            return
        # Live signals only during NSE regular market hours.
        current_time = now_ist().time()
        if not (dt_time(9, 15) <= current_time <= dt_time(15, 30)):
            return
        day = today_ist()
        old = self.latest.get(sid, {})
        op = tick["open"] or (old["live"].open if old else 0) or ltp
        hi = max(tick["high"] or ltp, ltp)
        lo = min(tick["low"] or ltp, ltp)
        volume = tick["volume"] if tick["volume"] >= 0 else (old["live"].volume if old else 0.0)
        live = DailyBar(day, op, hi, lo, ltp, volume)
        result = evaluate_pine_conditions(history, live, self.strategy)
        if not result.get("ready"):
            return
        with self.lock:
            self.latest[sid] = {
                "live": live, "result": result, "updated": now_ist().strftime("%H:%M:%S")
            }
        for signal in result["signals"]:
            if self.store.add_signal_once(instrument, signal, "LIVE", live, result):
                self.app.emit_signal(instrument, signal, "LIVE", live, result)
        self.app.post_tick(instrument, live, result)

    def confirm_daily_close(self):
        current = now_ist()
        if current.hour < 15 or (current.hour == 15 and current.minute < 35):
            return
        day = today_ist()
        if self.confirmed_day == day:
            return
        with self.lock:
            snapshot = list(self.latest.items())
        if not snapshot:
            return          # nothing received today; leave it to Daily Update + Offline Scan
        self.confirmed_day = day
        count = 0
        for sid, item in snapshot:
            instrument = self.by_id.get(sid)
            if not instrument:
                continue
            live = item["live"]
            # Save the completed candle locally after the session.
            self.store.upsert_bars(sid, instrument["symbol"], [(
                live.day.isoformat(), live.open, live.high, live.low, live.close, live.volume
            )])
            history = self.histories.get(sid) or []
            completed = [b for b in history if b.day < live.day]
            result = evaluate_pine_conditions(completed, live, self.strategy)
            if result.get("ready"):
                for signal in result["signals"]:
                    if self.store.add_signal_once(instrument, signal, "CONFIRMED", live, result):
                        self.app.emit_signal(instrument, signal, "CONFIRMED", live, result)
                        count += 1
            # Make today's bar part of history for tomorrow.
            completed.append(live)
            self.histories[sid] = completed[-300:]
        self.app.post_status(f"Daily close confirmation finished. {count} confirmed alerts saved.")

    def stop(self):
        self.running = False
        if self.feed:
            self.feed.stop()


# =============================================================================
# Colorful Tkinter dashboard: dark/light themes
# =============================================================================

THEMES = {
    "Dark": {
        "bg": "#0b1220", "panel": "#111c30", "card": "#16243d", "line": "#26395d",
        "head": "#1d3557", "fg": "#e6edf7", "muted": "#8ea3c4", "green": "#22c55e",
        "red": "#ef4444", "blue": "#3b82f6", "amber": "#f59e0b", "purple": "#a78bfa",
        "cyan": "#22d3ee", "sel": "#2b4a7a", "odd": "#0f1a2e", "even": "#14223c",
        "slate": "#334155", "orange": "#fb923c", "field": "#0d1830",
    },
    "Light": {
        "bg": "#eef3f9", "panel": "#ffffff", "card": "#ffffff", "line": "#d5dfeb",
        "head": "#dce8f7", "fg": "#17243a", "muted": "#60718a", "green": "#16834a",
        "red": "#d93645", "blue": "#2563eb", "amber": "#b7791f", "purple": "#7c3aed",
        "cyan": "#087f9c", "sel": "#c9ddf8", "odd": "#f7faff", "even": "#edf3fa",
        "slate": "#64748b", "orange": "#c25b12", "field": "#ffffff",
    },
}


class CalendarPopup:
    """Small built-in calendar widget; no third-party calendar package required."""
    def __init__(self, parent, selected, on_select):
        import calendar as _calendar
        self.calendar = _calendar
        self.parent, self.on_select = parent, on_select
        self.year, self.month = selected.year, selected.month
        self.top = tk.Toplevel(parent)
        self.top.title("Select alert date")
        self.top.transient(parent)
        self.top.grab_set()
        self.top.resizable(False, False)
        self.frame = ttk.Frame(self.top, padding=10)
        self.frame.pack(fill="both", expand=True)
        self.draw()

    def move(self, delta):
        self.month += delta
        if self.month < 1:
            self.month, self.year = 12, self.year - 1
        elif self.month > 12:
            self.month, self.year = 1, self.year + 1
        self.draw()

    def choose(self, day_num):
        chosen = date(self.year, self.month, day_num)
        self.top.destroy()
        self.on_select(chosen)

    def draw(self):
        for w in self.frame.winfo_children():
            w.destroy()
        nav = ttk.Frame(self.frame)
        nav.pack(fill="x", pady=(0, 8))
        ttk.Button(nav, text="‹", width=3, command=lambda: self.move(-1)).pack(side="left")
        ttk.Label(nav, text=f"{self.calendar.month_name[self.month]} {self.year}", width=18, anchor="center").pack(side="left", padx=8)
        ttk.Button(nav, text="›", width=3, command=lambda: self.move(1)).pack(side="right")
        for i, name in enumerate(("Mo", "Tu", "We", "Th", "Fr", "Sa", "Su")):
            ttk.Label(self.frame, text=name, width=4, anchor="center").grid(row=1, column=i, padx=1, pady=2)
        earliest = today_ist() - timedelta(days=29)
        for row_idx, week in enumerate(self.calendar.monthcalendar(self.year, self.month), start=2):
            for col_idx, day_num in enumerate(week):
                if not day_num:
                    ttk.Label(self.frame, text="", width=4).grid(row=row_idx, column=col_idx, padx=1, pady=1)
                    continue
                d = date(self.year, self.month, day_num)
                enabled = earliest <= d <= today_ist()
                btn = ttk.Button(self.frame, text=str(day_num), width=4,
                    command=lambda n=day_num: self.choose(n))
                if not enabled:
                    btn.state(["disabled"])
                btn.grid(row=row_idx, column=col_idx, padx=1, pady=1)


class App:
    def __init__(self, root):
        self.root = root
        self.cfg = load_config()
        self.theme_name = self.cfg.get("theme", "Dark")
        self.C = THEMES.get(self.theme_name, THEMES["Dark"])
        self.store = Store()
        self.events = queue.Queue()
        self.worker = None
        self._scanner_starting = False
        self.token_manager = None
        self.broker = None
        self.live_iids = {}
        self.live_counts = {"stocks": 0, "buy": 0, "cross": 0}
        self.setting_vars = {}
        self.credential_vars = {}
        self._history_only_running = False
        self._init_fonts()
        self._init_style()
        self._build()
        self._apply_theme()
        self.root.title("MAYANK PREMIUM STOCK SCREENER | DHAN")
        self.root.geometry("1440x900")
        self.root.minsize(1120, 720)
        self.root.configure(bg=self.C["bg"])
        self.root.protocol("WM_DELETE_WINDOW", self.close)
        self.refresh_history()
        self.root.after(150, self._process_events)
        self.root.after(1000, self._clock_loop)

    def _init_fonts(self):
        families = set(tkfont.families())
        ui = next((f for f in ("SF Pro Display", "Helvetica Neue", "Segoe UI", "Inter", "Arial", "DejaVu Sans") if f in families), "TkDefaultFont")
        mono = next((f for f in ("Menlo", "SF Mono", "Consolas", "DejaVu Sans Mono", "Courier New") if f in families), "TkFixedFont")
        self.F = {
            "base": tkfont.Font(family=ui, size=11),
            "bold": tkfont.Font(family=ui, size=11, weight="bold"),
            "small": tkfont.Font(family=ui, size=9),
            "small_b": tkfont.Font(family=ui, size=9, weight="bold"),
            "big": tkfont.Font(family=ui, size=18, weight="bold"),
            "huge": tkfont.Font(family=ui, size=25, weight="bold"),
            "title": tkfont.Font(family=ui, size=17, weight="bold"),
            "mono": tkfont.Font(family=mono, size=10),
            "mono_b": tkfont.Font(family=mono, size=10, weight="bold"),
        }

    def _init_style(self):
        self.style = ttk.Style()
        self.style.theme_use("clam")

    def _apply_theme(self):
        c = self.C
        self.root.configure(bg=c["bg"])
        s = self.style
        s.configure(".", background=c["bg"], foreground=c["fg"], fieldbackground=c["field"], bordercolor=c["line"], font=self.F["base"])
        s.configure("TFrame", background=c["bg"])
        s.configure("Panel.TFrame", background=c["panel"])
        s.configure("TLabel", background=c["bg"], foreground=c["fg"], font=self.F["base"])
        s.configure("Panel.TLabel", background=c["panel"], foreground=c["fg"], font=self.F["base"])
        s.configure("Muted.TLabel", background=c["panel"], foreground=c["muted"], font=self.F["small"])
        s.configure("TLabelframe", background=c["panel"], bordercolor=c["line"])
        s.configure("TLabelframe.Label", background=c["panel"], foreground=c["cyan"], font=self.F["bold"])
        s.configure("TEntry", fieldbackground=c["field"], foreground=c["fg"], insertcolor=c["fg"])
        s.configure("TCombobox", fieldbackground=c["field"], background=c["head"], foreground=c["fg"], arrowcolor=c["fg"])
        s.map("TCombobox", fieldbackground=[("readonly", c["field"])], foreground=[("readonly", c["fg"])])
        s.configure("TCheckbutton", background=c["panel"], foreground=c["fg"])
        s.map("TCheckbutton", background=[("active", c["panel"])], foreground=[("active", c["fg"])])
        s.configure("TNotebook", background=c["bg"], borderwidth=0)
        s.configure("TNotebook.Tab", background=c["panel"], foreground=c["muted"], padding=(18, 9), font=self.F["bold"])
        s.map("TNotebook.Tab", background=[("selected", c["head"])], foreground=[("selected", c["fg"])])
        s.configure("Treeview", background=c["panel"], fieldbackground=c["panel"], foreground=c["fg"], font=self.F["mono"], rowheight=27)
        s.configure("Treeview.Heading", background=c["head"], foreground=c["fg"], font=self.F["bold"], padding=(5, 7), relief="flat")
        s.map("Treeview", background=[("selected", c["sel"])], foreground=[("selected", c["fg"])])
        for name, color, active in (
            ("Green", c["green"], c["green"]), ("Red", c["red"], c["red"]),
            ("Blue", c["blue"], c["blue"]), ("Grey", c["slate"], c["slate"]),
        ):
            s.configure(f"{name}.TButton", background=color, foreground="#ffffff", padding=(12, 7), font=self.F["bold"], borderwidth=0)
            s.map(f"{name}.TButton", background=[("active", active), ("pressed", active)], foreground=[("active", "#ffffff")])
        for tree in getattr(self, "trees", []):
            tree.tag_configure("BUY", foreground=c["green"])
            tree.tag_configure("CROSS", foreground=c["cyan"])
            tree.tag_configure("LIVE", foreground=c["amber"])
            tree.tag_configure("CONFIRMED", foreground=c["green"])
            tree.tag_configure("odd", background=c["odd"])
            tree.tag_configure("even", background=c["even"])
        self._repaint_custom_widgets()

    def _repaint_custom_widgets(self):
        c = self.C
        for widget in getattr(self, "custom_panels", []):
            try:
                widget.configure(bg=c["panel"], highlightbackground=c["line"])
            except Exception:
                pass
        for widget in getattr(self, "custom_labels", []):
            try:
                role = getattr(widget, "_mayank_role", "normal")
                widget.configure(
                    bg=c["panel"],
                    fg=c["muted"] if role == "muted" else c["fg"],
                )
            except Exception:
                pass

    def _build(self):
        c = self.C
        self.custom_panels = []
        self.custom_labels = []
        header = tk.Frame(self.root, bg=c["panel"], highlightbackground=c["line"], highlightthickness=1)
        header.pack(fill="x")
        self.custom_panels.append(header)
        brand = tk.Frame(header, bg=c["panel"])
        brand.pack(side="left", padx=18, pady=12)
        tk.Label(brand, text="MAYANK  PREMIUM STOCK SCREENER", bg=c["panel"], fg="#ffffff", font=self.F["title"]).pack(anchor="w")
        tk.Label(brand, text="DHAN MARKET DATA  •  DAILY TIMEFRAME  •  LIVE + OFFLINE ALERTS", bg=c["panel"], fg=c["muted"], font=self.F["small_b"]).pack(anchor="w")
        self.header_status = tk.Label(header, text="● DISCONNECTED", bg=c["panel"], fg=c["red"], font=self.F["bold"])
        self.header_status.pack(side="left", padx=18)
        right = tk.Frame(header, bg=c["panel"])
        right.pack(side="right", padx=14, pady=10)
        self.clock_label = tk.Label(right, text="--", bg=c["panel"], fg=c["cyan"], font=self.F["big"])
        self.clock_label.pack(side="right", padx=10)
        self.theme_button = ttk.Button(right, text="☀ Light Mode", style="Grey.TButton", command=self.toggle_theme)
        self.theme_button.pack(side="right", padx=6)

        self.notebook = ttk.Notebook(self.root)
        self.notebook.pack(fill="both", expand=True, padx=8, pady=8)
        self.dashboard_tab = ttk.Frame(self.notebook)
        self.signals_tab = ttk.Frame(self.notebook)
        self.archive_tab = ttk.Frame(self.notebook)
        self.settings_tab = ttk.Frame(self.notebook)
        self.logs_tab = ttk.Frame(self.notebook)
        self.notebook.add(self.dashboard_tab, text="  LIVE DASHBOARD  ")
        self.notebook.add(self.signals_tab, text="  ALERT LIST  ")
        self.notebook.add(self.archive_tab, text="  ALERT HISTORY  ")
        self.notebook.add(self.settings_tab, text="  SETTINGS  ")
        self.notebook.add(self.logs_tab, text="  ACTIVITY LOG  ")

        self._build_dashboard()
        self._build_signals()
        self._build_archive()
        self._build_settings()
        self._build_logs()

    def _card(self, parent, title, value, accent, subtitle=""):
        c = self.C
        frame = tk.Frame(parent, bg=c["card"], highlightbackground=accent, highlightthickness=2)
        tk.Label(frame, text=title, bg=c["card"], fg=c["muted"], font=self.F["small_b"]).pack(anchor="w", padx=12, pady=(9, 0))
        value_label = tk.Label(frame, text=value, bg=c["card"], fg=c["fg"], font=self.F["huge"])
        value_label.pack(anchor="w", padx=12)
        sub_label = tk.Label(frame, text=subtitle, bg=c["card"], fg=c["muted"], font=self.F["small"])
        sub_label.pack(anchor="w", padx=12, pady=(0, 9))
        return frame, value_label, sub_label

    def _build_dashboard(self):
        c = self.C
        cards = tk.Frame(self.dashboard_tab, bg=c["bg"])
        cards.pack(fill="x", padx=10, pady=10)
        self.card_values = {}
        definitions = [
            ("stocks", "NSE STOCKS READY", "0", c["cyan"], "Historical daily candles loaded"),
            ("buy", "BUY ALERTS TODAY", "0", c["green"], "Live + confirmed"),
            ("cross", "50 / 200 CROSS", "0", c["purple"], "Bullish crossover alerts"),
            ("feed", "DATA FEED", "OFFLINE", c["amber"], "Dhan WebSocket"),
        ]
        for index, (key, title, value, accent, sub) in enumerate(definitions):
            frame, val, subtitle = self._card(cards, title, value, accent, sub)
            frame.grid(row=0, column=index, sticky="nsew", padx=5)
            cards.columnconfigure(index, weight=1)
            self.card_values[key] = (val, subtitle)

        toolbar = ttk.Frame(self.dashboard_tab)
        toolbar.pack(fill="x", padx=12, pady=(0, 8))
        ttk.Button(toolbar, text="▶  LIVE SCANNER", style="Green.TButton", command=self.start_scanner).pack(side="left", padx=4)
        ttk.Button(toolbar, text="■  STOP", style="Red.TButton", command=self.stop_scanner).pack(side="left", padx=4)
        ttk.Button(toolbar, text="⬇  DOWNLOAD MISSING DATA", style="Blue.TButton", command=self.download_missing_data).pack(side="left", padx=4)
        ttk.Button(toolbar, text="↻  DAILY UPDATE", style="Green.TButton", command=self.run_daily_update).pack(side="left", padx=4)
        ttk.Button(toolbar, text="▶  RUN OFFLINE SCAN", style="Blue.TButton", command=self.run_offline_scan).pack(side="left", padx=4)
        ttk.Button(toolbar, text="SAVE HISTORICAL DATA", style="Grey.TButton", command=self.save_historical_data).pack(side="left", padx=4)
        ttk.Button(toolbar, text="LOAD HISTORICAL DATA", style="Grey.TButton", command=self.load_historical_data).pack(side="left", padx=4)
        ttk.Button(toolbar, text="Refresh History", style="Grey.TButton", command=self.refresh_history).pack(side="left", padx=4)
        ttk.Button(toolbar, text="Export CSV", style="Grey.TButton", command=self.export_csv).pack(side="left", padx=4)
        self.status_text = tk.StringVar(value="Select alert conditions in Settings, connect Dhan, then click LIVE SCANNER.")
        ttk.Label(self.dashboard_tab, textvariable=self.status_text).pack(fill="x", padx=16, pady=(0, 2))
        self.data_detail_var = tk.StringVar(value="History: not loaded  |  Subscribed: 0  |  Receiving live ticks: 0")
        ttk.Label(self.dashboard_tab, textvariable=self.data_detail_var, style="Muted.TLabel").pack(fill="x", padx=16, pady=(0, 6))

        self.last_alert = tk.Label(
            self.dashboard_tab, text="  WAITING FOR FIRST SIGNAL  ",
            bg=c["head"], fg="#ffffff", font=self.F["bold"], anchor="w", padx=12, pady=8
        )
        self.last_alert.pack(fill="x", padx=12, pady=(0, 8))

        title = tk.Label(self.dashboard_tab, text="  LIVE STOCK MONITOR  ", bg=c["bg"], fg=c["cyan"], font=self.F["bold"], anchor="w")
        title.pack(fill="x", padx=12, pady=(2, 5))
        cols = ("symbol", "signal", "stage", "ltp", "volume", "sma10", "sma50", "sma200", "updated")
        self.live_tree = ttk.Treeview(self.dashboard_tab, columns=cols, show="headings", height=17)
        self.trees = [self.live_tree]
        labels = ("SYMBOL", "CURRENT CONDITION", "STAGE", "LTP", "DAY VOLUME", "10 SMA", "50 SMA", "200 SMA", "UPDATED")
        widths = (150, 220, 105, 100, 120, 100, 100, 100, 95)
        for col, label, width in zip(cols, labels, widths):
            self.live_tree.heading(col, text=label)
            self.live_tree.column(col, width=width, anchor="center")
        self.live_tree.tag_configure("BUY", foreground=c["green"])
        self.live_tree.tag_configure("CROSS", foreground=c["cyan"])
        self.live_tree.pack(fill="both", expand=True, padx=12, pady=(0, 10))

    def _build_signals(self):
        """Clean, newest-first alert list with readable columns and scrollbars."""
        c = self.C
        toolbar = ttk.Frame(self.signals_tab)
        toolbar.pack(fill="x", padx=12, pady=(10, 6))
        title_box = ttk.Frame(toolbar)
        title_box.pack(side="left", fill="x", expand=True)
        ttk.Label(title_box, text="ALERT LIST", font=self.F["bold"]).pack(anchor="w")
        ttk.Label(
            title_box,
            text="Only the alert conditions enabled in Settings are recorded here. Live alerts trigger desktop sound and notification.",
            style="Muted.TLabel",
        ).pack(anchor="w", pady=(2, 0))
        ttk.Button(toolbar, text="↻  Refresh", style="Blue.TButton", command=self.refresh_history).pack(side="right", padx=4)
        ttk.Button(toolbar, text="⇩  Export CSV", style="Grey.TButton", command=self.export_csv).pack(side="right", padx=4)
        ttk.Label(toolbar, text="SORT BY:", style="Muted.TLabel").pack(side="right", padx=(10, 3))
        self.signal_sort_var = tk.StringVar(value="Date (newest first)")
        self.signal_sort_box = ttk.Combobox(
            toolbar, textvariable=self.signal_sort_var, state="readonly", width=22,
            values=("Date (newest first)", "Alert type (A-Z)")
        )
        self.signal_sort_box.pack(side="right", padx=4)
        self.signal_sort_box.bind("<<ComboboxSelected>>", lambda _event: self.refresh_history())
        ttk.Label(toolbar, text="SHOW ALERT:", style="Muted.TLabel").pack(side="left", padx=(12, 3))
        self.signal_filter_var = tk.StringVar(value="All alert conditions")
        self.signal_filter_box = ttk.Combobox(
            toolbar, textvariable=self.signal_filter_var, state="readonly", width=29,
            values=("All alert conditions", "GapUp High Volume", "GapUp Low Volume", "GapUp BUY", "50 SMA Crossed Above 200 SMA")
        )
        self.signal_filter_box.pack(side="left", padx=4)
        self.signal_filter_box.bind("<<ComboboxSelected>>", lambda _event: self.refresh_history())

        table_wrap = ttk.Frame(self.signals_tab)
        table_wrap.pack(fill="both", expand=True, padx=12, pady=(0, 12))
        cols = ("date", "time", "symbol", "signal", "side", "stage", "price", "volume", "buy", "sl")
        self.signal_tree = ttk.Treeview(table_wrap, columns=cols, show="headings", height=24)
        self.trees.append(self.signal_tree)
        labels = ("DATE", "TIME", "STOCK", "ALERT CONDITION", "SIDE", "STATUS", "PRICE", "DAY VOLUME", "BUY REF", "STOP REF")
        widths = (105, 90, 105, 245, 75, 95, 105, 120, 100, 100)
        for col, label, width in zip(cols, labels, widths):
            self.signal_tree.heading(col, text=label)
            self.signal_tree.column(col, width=width, minwidth=65, anchor="center", stretch=(col == "signal"))
        self.signal_tree.tag_configure("BUY", foreground=c["green"])
        self.signal_tree.tag_configure("CROSS", foreground=c["cyan"])
        self.signal_tree.tag_configure("LIVE", foreground=c["amber"])
        self.signal_tree.tag_configure("CONFIRMED", foreground=c["green"])
        self.signal_tree.tag_configure("HISTORICAL", foreground=c["muted"])
        self.signal_tree.tag_configure("odd", background=c["odd"])
        self.signal_tree.tag_configure("even", background=c["even"])
        self.signal_tree.tag_configure("month_header", background=c["head"], foreground="#ffffff", font=self.F["bold"])
        yscroll = ttk.Scrollbar(table_wrap, orient="vertical", command=self.signal_tree.yview)
        xscroll = ttk.Scrollbar(table_wrap, orient="horizontal", command=self.signal_tree.xview)
        self.signal_tree.configure(yscrollcommand=yscroll.set, xscrollcommand=xscroll.set)
        self.signal_tree.grid(row=0, column=0, sticky="nsew")
        yscroll.grid(row=0, column=1, sticky="ns")
        xscroll.grid(row=1, column=0, sticky="ew")
        table_wrap.rowconfigure(0, weight=1)
        table_wrap.columnconfigure(0, weight=1)

    def _build_archive(self):
        """Offline alert history for the latest 1, 2, or 3 months (NSE weekdays only)."""
        c = self.C
        toolbar = ttk.Frame(self.archive_tab)
        toolbar.pack(fill="x", padx=10, pady=(10, 6))
        ttk.Label(toolbar, text="NSE ALERT HISTORY", font=self.F["bold"]).pack(side="left", padx=(4, 10))
        ttk.Label(toolbar, text="History range:").pack(side="left", padx=(4, 4))
        self.archive_range_var = tk.StringVar(value="3 Months")
        self.archive_range_box = ttk.Combobox(
            toolbar, textvariable=self.archive_range_var,
            values=("1 Month", "2 Months", "3 Months"), state="readonly", width=12
        )
        self.archive_range_box.pack(side="left", padx=4)
        self.archive_range_box.bind("<<ComboboxSelected>>", lambda _e: self.refresh_archive())
        ttk.Button(toolbar, text="Today", style="Grey.TButton", command=self.show_today_alerts).pack(side="left", padx=4)
        ttk.Button(toolbar, text="Refresh", style="Grey.TButton", command=self.refresh_archive).pack(side="left", padx=4)
        ttk.Button(toolbar, text="Export CSV", style="Blue.TButton", command=self.export_archive_day).pack(side="right", padx=4)

        self.archive_summary = tk.StringVar(value="Saved NSE alerts, Monday to Friday. Select 1, 2, or 3 months.")
        ttk.Label(self.archive_tab, textvariable=self.archive_summary, style="Muted.TLabel").pack(fill="x", padx=16, pady=(0, 6))
        ttk.Label(self.archive_tab, text="ALERTS — DATE AND TIME (NEWEST FIRST)", font=self.F["bold"]).pack(anchor="w", padx=14, pady=(4, 5))
        archive_wrap = ttk.Frame(self.archive_tab)
        archive_wrap.pack(fill="both", expand=True, padx=10, pady=(0, 10))
        cols = ("date", "time", "symbol", "signal", "side", "stage", "price", "volume", "buy", "sl")
        self.archive_tree = ttk.Treeview(archive_wrap, columns=cols, show="headings", height=20)
        self.trees.append(self.archive_tree)
        labels = ("DATE", "TIME", "SYMBOL", "ALERT TYPE", "SIDE", "STAGE", "PRICE", "DAY VOLUME", "BUY REF", "STOP REF")
        widths = (105, 90, 120, 235, 75, 100, 95, 115, 100, 100)
        for col, label, width in zip(cols, labels, widths):
            self.archive_tree.heading(col, text=label)
            self.archive_tree.column(col, width=width, minwidth=65, anchor="center", stretch=(col == "signal"))
        self.archive_tree.tag_configure("BUY", foreground=c["green"])
        self.archive_tree.tag_configure("CROSS", foreground=c["cyan"])
        self.archive_tree.tag_configure("LIVE", foreground=c["amber"])
        self.archive_tree.tag_configure("CONFIRMED", foreground=c["green"])
        archive_y = ttk.Scrollbar(archive_wrap, orient="vertical", command=self.archive_tree.yview)
        archive_x = ttk.Scrollbar(archive_wrap, orient="horizontal", command=self.archive_tree.xview)
        self.archive_tree.configure(yscrollcommand=archive_y.set, xscrollcommand=archive_x.set)
        self.archive_tree.grid(row=0, column=0, sticky="nsew")
        archive_y.grid(row=0, column=1, sticky="ns")
        archive_x.grid(row=1, column=0, sticky="ew")
        archive_wrap.rowconfigure(0, weight=1)
        archive_wrap.columnconfigure(0, weight=1)
        self.refresh_archive()

    def _archive_days(self):
        value = self.archive_range_var.get() if hasattr(self, "archive_range_var") else "3 Months"
        return {"1 Month": 30, "2 Months": 60, "3 Months": 90}.get(value, 90)

    def show_today_alerts(self):
        self.archive_range_var.set("1 Month")
        self.refresh_archive()
        today = today_ist().isoformat()
        for item in self.archive_tree.get_children():
            vals = self.archive_tree.item(item, "values")
            if vals and vals[0] == today:
                self.archive_tree.selection_set(item)
                self.archive_tree.focus(item)
                self.archive_tree.see(item)
                break

    def refresh_archive(self):
        if not hasattr(self, "archive_tree"):
            return
        for item in self.archive_tree.get_children():
            self.archive_tree.delete(item)
        days_back = self._archive_days()
        rows = self.store.signals_last_days(days_back)
        rows = [r for r in rows if date.fromisoformat(r[0]).weekday() < 5]
        today_rows = [r for r in rows if r[0] == today_ist().isoformat()]
        type_counts = {}
        stocks = set()
        for trading_day, event_time, symbol, name, side, stage, price, volume, buy, sl in rows:
            stocks.add(symbol)
            type_counts[name] = type_counts.get(name, 0) + 1
            try:
                tm = datetime.fromisoformat(event_time).strftime("%H:%M:%S")
            except Exception:
                tm = event_time
            self.archive_tree.insert("", "end", values=(trading_day, tm, symbol, name, side, stage,
                fmt_price(price), f"{volume:,.0f}" if volume is not None else "", fmt_price(buy), fmt_price(sl)),
                tags=(side, stage))
        type_text = " | ".join(f"{kind}: {count}" for kind, count in sorted(type_counts.items())) if type_counts else "No saved alerts"
        if today_rows:
            today_text = f"Today's alerts: {len(today_rows)} across {len({r[2] for r in today_rows})} stocks"
        else:
            today_text = "Today's alerts: none saved yet"
        self.archive_summary.set(
            f"Last {days_back} calendar days | {len(rows)} alerts | {len(stocks)} unique stocks | "
            f"{today_text} | {type_text} | Offline history from local database."
        )

    def export_archive_day(self):
        days_back = self._archive_days()
        rows = [r for r in self.store.signals_last_days(days_back) if date.fromisoformat(r[0]).weekday() < 5]
        path = filedialog.asksaveasfilename(defaultextension=".csv", filetypes=[("CSV files", "*.csv")],
            initialfile=f"mayank_nse_alerts_last_{days_back}_days.csv")
        if path:
            with open(path, "w", newline="", encoding="utf-8-sig") as f:
                writer = csv.writer(f)
                writer.writerow(("Date", "Time", "Symbol", "Alert", "Side", "Stage", "Price", "Volume", "Buy Reference", "Stop Reference"))
                for trading_day, event_time, symbol, name, side, stage, price, volume, buy, sl in rows:
                    writer.writerow((trading_day, event_time, symbol, name, side, stage, price, volume, buy, sl))
            messagebox.showinfo("Export", f"Exported {len(rows)} alerts:\n{path}", parent=self.root)

    def _build_settings(self):
        outer = ttk.Frame(self.settings_tab)
        outer.pack(fill="both", expand=True, padx=8, pady=8)
        canvas = tk.Canvas(outer, highlightthickness=0, bg=self.C["bg"])
        scroll = ttk.Scrollbar(outer, orient="vertical", command=canvas.yview)
        inner = ttk.Frame(canvas)
        inner.bind("<Configure>", lambda e: canvas.configure(scrollregion=canvas.bbox("all")))
        window = canvas.create_window((0, 0), window=inner, anchor="nw")
        canvas.bind("<Configure>", lambda e: canvas.itemconfigure(window, width=e.width))
        canvas.configure(yscrollcommand=scroll.set)
        canvas.pack(side="left", fill="both", expand=True)
        scroll.pack(side="right", fill="y")

        credentials = ttk.LabelFrame(inner, text=" DHAN AUTOMATIC LOGIN ")
        credentials.pack(fill="x", padx=8, pady=8)
        cred_fields = [
            ("dhan_client_id", "Dhan Client ID", "entry"),
            ("dhan_pin", "Dhan PIN", "password"),
            ("dhan_totp_secret", "Dhan TOTP secret / otpauth URI", "password"),
            ("dhan_token", "Existing access token (optional)", "password"),
        ]
        self.credential_vars = {}
        for row, (key, label, kind) in enumerate(cred_fields):
            ttk.Label(credentials, text=label, style="Panel.TLabel").grid(row=row, column=0, sticky="w", padx=10, pady=5)
            var = tk.StringVar(value=str(self.cfg.get(key, "")))
            entry = ttk.Entry(credentials, textvariable=var, width=58, show="*" if kind == "password" else "")
            entry.grid(row=row, column=1, sticky="w", padx=10, pady=5)
            self.credential_vars[key] = var
        self.auto_token_var = tk.BooleanVar(value=bool(self.cfg.get("auto_token", True)))
        self.remember_var = tk.BooleanVar(value=bool(self.cfg.get("remember_login", True)))
        ttk.Checkbutton(credentials, text="Automatic token generation / renewal using PIN + TOTP", variable=self.auto_token_var).grid(row=4, column=0, columnspan=2, sticky="w", padx=10, pady=4)
        ttk.Checkbutton(credentials, text="Remember Dhan credentials on this Mac (config file permission 600)", variable=self.remember_var).grid(row=5, column=0, columnspan=2, sticky="w", padx=10, pady=4)
        ttk.Button(credentials, text="Test Dhan Login", style="Blue.TButton", command=self.test_login).grid(row=6, column=0, sticky="w", padx=10, pady=8)
        ttk.Label(credentials, text="PIN/TOTP are saved locally only when Remember is enabled. Never share the config or token-cache files.", style="Muted.TLabel").grid(row=6, column=1, sticky="w", padx=10)

        general = ttk.LabelFrame(inner, text=" SCANNER UNIVERSE ")
        general.pack(fill="x", padx=8, pady=8)
        ttk.Label(general, text="Maximum live symbols (Dhan supports up to 5,000 per v2 connection)", style="Panel.TLabel").grid(row=0, column=0, sticky="w", padx=10, pady=6)
        self.max_symbols_var = tk.StringVar(value=str(self.cfg.get("max_live_symbols", "5000")))
        ttk.Combobox(general, textvariable=self.max_symbols_var, values=("100","250","500","1000","2000","3000","4000","5000"), state="readonly", width=12).grid(row=0, column=1, sticky="w", padx=10)
        ttk.Label(general, text="Historical data downloads once initially; later runs fetch only missing completed daily candles. Today's developing candle comes from the live WebSocket.", style="Muted.TLabel").grid(row=1, column=0, columnspan=2, sticky="w", padx=10, pady=4)

        alerts = ttk.LabelFrame(inner, text=" SELECT ALERTS TO RECEIVE ")
        alerts.pack(fill="x", padx=8, pady=8)
        ttk.Label(alerts, text="Select any combination. Only checked alert types will appear in the dashboard, history and notifications.", style="Muted.TLabel").grid(row=0, column=0, columnspan=2, sticky="w", padx=10, pady=(7, 9))
        alert_options = (
            ("alert_gapup_high_volume", "1. GapUp High Volume"),
            ("alert_gapup_low_volume", "2. GapUp Low Volume"),
            ("alert_gapup_buy", "3. GapUp BUY"),
            ("alert_sma50_200_cross", "4. 50 SMA Crossed Above 200 SMA"),
        )
        self.alert_vars = {}
        for idx, (key, label) in enumerate(alert_options, start=1):
            var = tk.BooleanVar(value=bool(self.cfg.get(key, True)))
            ttk.Checkbutton(alerts, text=label, variable=var).grid(row=idx, column=0, sticky="w", padx=12, pady=3)
            self.alert_vars[key] = var
        ttk.Button(alerts, text="Select All", style="Blue.TButton", command=lambda: [v.set(True) for v in self.alert_vars.values()]).grid(row=1, column=1, padx=8, pady=3, sticky="w")
        ttk.Button(alerts, text="Clear All", style="Red.TButton", command=lambda: [v.set(False) for v in self.alert_vars.values()]).grid(row=2, column=1, padx=8, pady=3, sticky="w")

        settings = ttk.LabelFrame(inner, text=" PINE SCRIPT STRATEGY SETTINGS ")
        settings.pack(fill="x", padx=8, pady=8)
        defaults = asdict(StrategySettings())
        alert_setting_keys = {"alert_gapup_high_volume", "alert_gapup_low_volume", "alert_gapup_buy", "alert_sma50_200_cross"}
        defaults = {k: v for k, v in defaults.items() if k not in alert_setting_keys}
        bool_keys = {k for k, v in defaults.items() if isinstance(v, bool)}
        self.setting_vars = {}
        row = 0
        for key, default in defaults.items():
            label = key.replace("_", " ").title()
            ttk.Label(settings, text=label, style="Panel.TLabel").grid(row=row, column=0, sticky="w", padx=10, pady=4)
            if key in bool_keys:
                var = tk.BooleanVar(value=bool(self.cfg.get(key, default)))
                ttk.Checkbutton(settings, variable=var).grid(row=row, column=1, sticky="w", padx=10)
            elif key == "gapup_sma_reference":
                var = tk.StringVar(value=str(self.cfg.get(key, default)))
                ttk.Combobox(settings, textvariable=var, values=("Open","Close","High"), state="readonly", width=18).grid(row=row, column=1, sticky="w", padx=10)
            else:
                var = tk.StringVar(value=str(self.cfg.get(key, default)))
                ttk.Entry(settings, textvariable=var, width=20).grid(row=row, column=1, sticky="w", padx=10)
            self.setting_vars[key] = var
            row += 1

        buttons = ttk.Frame(inner)
        buttons.pack(fill="x", padx=8, pady=10)
        ttk.Button(buttons, text="Save Settings", style="Green.TButton", command=self.save_settings).pack(side="left", padx=4)
        ttk.Label(inner, text=(
            "Alert policy: LIVE provisional alert while the daily candle is developing, then CONFIRMED alert "
            "after 15:35 IST if the condition remains true. One alert per symbol / Pine alertcondition / stage / day. "
            "The GapDown plot conditions are retained for reference, but the supplied Pine file has no GapDown "
            "alertcondition(), so no GapDown desktop alert is generated. No orders are ever sent."
        ), style="Muted.TLabel", wraplength=1250).pack(anchor="w", padx=12, pady=8)

    def _build_logs(self):
        frame = ttk.Frame(self.logs_tab)
        frame.pack(fill="both", expand=True, padx=10, pady=10)
        self.log_text = tk.Text(frame, wrap="word", height=25, relief="flat", font=self.F["mono"], padx=10, pady=10)
        self.log_text.pack(side="left", fill="both", expand=True)
        scroll = ttk.Scrollbar(frame, command=self.log_text.yview)
        scroll.pack(side="right", fill="y")
        self.log_text.configure(yscrollcommand=scroll.set)
        self.log_text.tag_configure("normal", foreground="#94a3b8")
        self.log_text.tag_configure("success", foreground="#22c55e")
        self.log_text.tag_configure("error", foreground="#ef4444")
        self.log_text.tag_configure("signal", foreground="#22d3ee", font=self.F["mono_b"])
        self.log_text.tag_configure("warn", foreground="#f59e0b")

    def _collect_cfg(self):
        cfg = dict(self.cfg)
        try:
            for key, var in self.credential_vars.items():
                cfg[key] = var.get().strip()
            cfg["auto_token"] = bool(self.auto_token_var.get())
            cfg["remember_login"] = bool(self.remember_var.get())
            cfg["max_live_symbols"] = str(self.max_symbols_var.get())
            for key, var in self.alert_vars.items():
                cfg[key] = bool(var.get())
            for key, var in self.setting_vars.items():
                default = asdict(StrategySettings())[key]
                raw = var.get()
                if isinstance(default, bool):
                    cfg[key] = bool(raw)
                elif isinstance(default, int):
                    cfg[key] = int(float(raw))
                elif isinstance(default, float):
                    cfg[key] = float(raw)
                else:
                    cfg[key] = str(raw)
            StrategySettings(**{k: cfg[k] for k in asdict(StrategySettings())})
            if cfg["volume_length"] < 1 or cfg["sma_10_length"] < 1:
                raise ValueError("SMA lengths must be at least 1.")
            if cfg["volume_multiplier"] <= 0:
                raise ValueError("Volume multiplier must be positive.")
            if cfg["max_previous_candle_size_percent"] <= 0:
                raise ValueError("Previous candle size maximum must be positive.")
            if cfg["maximum_distance_from_10_sma_percent"] <= 0:
                raise ValueError("Maximum 10 SMA distance must be positive.")
            if cfg["recent_cross_bars"] < 1:
                raise ValueError("Recent crossover bars must be at least 1.")
        except Exception as exc:
            messagebox.showerror("Settings validation", str(exc), parent=self.root)
            return None
        return cfg

    def save_settings(self):
        cfg = self._collect_cfg()
        if cfg is None:
            return
        self.cfg = cfg
        save_config(cfg)
        self.log("Settings saved.") if hasattr(self, "log") else self.post_log("Settings saved.")
        messagebox.showinfo("Saved", "Dhan login, alert selections and Pine Script settings saved.", parent=self.root)

    def test_login(self):
        cfg = self._collect_cfg()
        if cfg is None:
            return
        if not cfg.get("dhan_client_id"):
            messagebox.showwarning("Dhan login", "Enter Dhan Client ID.", parent=self.root)
            return
        self.cfg = cfg
        save_config(cfg)
        self.post_status("Checking Dhan login...")
        threading.Thread(target=self._test_login_thread, args=(cfg,), daemon=True).start()

    def _test_login_thread(self, cfg):
        try:
            manager = DhanTokenManager(cfg, self.post_log)
            token = manager.ensure(now_ist() + timedelta(minutes=10))
            client = DhanClient(cfg["dhan_client_id"], token, manager, self.post_log)
            profile = client.profile()
            client_id = profile.get("dhanClientId", cfg["dhan_client_id"]) if isinstance(profile, dict) else cfg["dhan_client_id"]
            self.post_status(f"Dhan login successful: {client_id}")
            self.events.put(("login_ok", None))
        except Exception as exc:
            self.post_status(f"Dhan login failed: {exc}")
            self.post_log(f"Dhan login failed: {exc}")

    def start_scanner(self):
        if self._scanner_starting:
            messagebox.showinfo("Scanner", "Scanner startup is already in progress.", parent=self.root)
            return
        if self.worker and self.worker.running:
            messagebox.showinfo("Scanner", "Scanner is already running.", parent=self.root)
            return
        cfg = self._collect_cfg()
        if cfg is None:
            return
        if not cfg.get("dhan_client_id"):
            messagebox.showwarning("Dhan login", "Enter Dhan Client ID in Settings.", parent=self.root)
            self.notebook.select(self.settings_tab)
            return
        if not (cfg.get("dhan_token") or cfg.get("dhan_pin") and cfg.get("dhan_totp_secret") or TOKEN_CACHE.exists()):
            messagebox.showwarning("Dhan login", "Enter PIN + TOTP secret for automatic login, or a valid access token.", parent=self.root)
            self.notebook.select(self.settings_tab)
            return
        enabled_alerts = [
            cfg.get("alert_gapup_high_volume"), cfg.get("alert_gapup_low_volume"),
            cfg.get("alert_gapup_buy"), cfg.get("alert_sma50_200_cross"),
        ]
        if not any(enabled_alerts):
            messagebox.showwarning("No alerts selected", "Turn ON at least one alert in Settings before starting the live scanner.", parent=self.root)
            self.notebook.select(self.settings_tab)
            return
        self.cfg = cfg
        save_config(cfg)
        self._scanner_starting = True
        self._clear_live()
        self.post_status("Logging in to Dhan and loading NSE symbol master...")
        threading.Thread(target=self._start_thread, args=(cfg,), daemon=True).start()

    def _start_thread(self, cfg):
        try:
            manager = DhanTokenManager(cfg, self.post_log)
            token = manager.ensure(now_ist() + timedelta(minutes=30))
            broker = DhanClient(cfg["dhan_client_id"], token, manager, self.post_log)
            broker.profile()
            instruments = load_nse_equity_master(self.post_log)
            limit = min(5000, max(1, int(cfg.get("max_live_symbols", "5000"))))
            instruments = instruments[:limit]
            self.post_log(f"Selected {len(instruments)} NSE EQ stocks for scanning.")
            strategy = StrategySettings(**{k: cfg[k] for k in asdict(StrategySettings())})
            self.token_manager, self.broker = manager, broker
            worker = ScannerWorker(self, broker, manager, instruments, cfg, strategy)
            self.worker = worker
            self._scanner_starting = False
            worker.start()
        except Exception as exc:
            self._scanner_starting = False
            self.post_status(f"Scanner start failed: {exc}")
            self.post_log(f"Scanner start failed: {exc}")

    def save_historical_data(self):
        path = filedialog.asksaveasfilename(
            title="Save Historical Data Backup", defaultextension=".sqlite3",
            filetypes=[("SQLite database", "*.sqlite3"), ("All files", "*.*")],
            initialfile=f"mayank_nse_historical_data_{today_ist().isoformat()}.sqlite3",
        )
        if not path:
            return
        try:
            self.store.save_database_copy(path)
            self.post_status(f"Historical data and alert archive saved: {path}")
            messagebox.showinfo("Saved", "Historical candles and alert history saved successfully.", parent=self.root)
        except Exception as exc:
            messagebox.showerror("Save failed", str(exc), parent=self.root)

    def load_historical_data(self):
        path = filedialog.askopenfilename(
            title="Load Historical Data Backup",
            filetypes=[("SQLite database", "*.sqlite3 *.db"), ("All files", "*.*")],
        )
        if not path:
            return
        if self.worker and self.worker.running:
            messagebox.showwarning("Scanner running", "Stop the live scanner before loading a database backup.", parent=self.root)
            return
        try:
            self.store.load_database_copy(path)
            self.refresh_history()
            instruments = self.store.saved_instruments()
            self.card_values["stocks"][0].configure(text=str(len(instruments)))
            self.card_values["feed"][0].configure(text="OFFLINE", fg=self.C["amber"])
            self.header_status.configure(text="● LOCAL DATA", fg=self.C["cyan"])
            self.data_detail_var.set(f"Loaded local database: {len(instruments)} stocks | Dhan connection not required")
            self.post_status(f"Loaded historical database: {len(instruments)} stocks.")
            messagebox.showinfo("Loaded", f"Historical data loaded. {len(instruments)} stocks are available for offline scanning.", parent=self.root)
        except Exception as exc:
            messagebox.showerror("Load failed", str(exc), parent=self.root)

    def run_offline_scan(self):
        if self.worker and self.worker.running:
            messagebox.showwarning("Scanner running", "Stop the live scanner before running the offline scan.", parent=self.root)
            return
        instruments = self.store.saved_instruments()
        if not instruments:
            messagebox.showinfo("No historical data", "Download or load historical data first.", parent=self.root)
            return
        if not messagebox.askyesno("Run offline scanner", f"Scan locally saved daily candles for {len(instruments)} stocks?\n\nNo Dhan login, API request, or WebSocket will be used.", parent=self.root):
            return
        cfg = self._collect_cfg()
        if cfg is None:
            return
        enabled_alerts = [cfg.get(k, False) for k in (
            "alert_gapup_high_volume", "alert_gapup_low_volume", "alert_gapup_buy", "alert_sma50_200_cross"
        )]
        if not any(enabled_alerts):
            messagebox.showwarning("No alerts selected", "Enable at least one of the four alert conditions in Settings before scanning.", parent=self.root)
            self.notebook.select(self.settings_tab)
            return
        self.cfg = cfg
        save_config(cfg)
        strategy = StrategySettings(**{k: cfg[k] for k in asdict(StrategySettings())})
        if hasattr(self, "signal_filter_var"):
            self.signal_filter_var.set("All alert conditions")
        threading.Thread(target=self._offline_scan_job, args=(instruments, strategy), daemon=True, name="OfflineHistoricalScan").start()

    def _offline_scan_job(self, instruments, strategy):
        inserted = 0
        scanned = 0
        skipped_short = 0
        scan_through = last_completed_session()
        # Match the Archive tab's maximum range (3 months / 90 calendar days).
        first_day = today_ist() - timedelta(days=89)
        self.post_status(
            f"Offline scan started for {len(instruments)} locally saved stocks "
            f"(last 90 calendar days, candles up to {scan_through.isoformat()})..."
        )
        for idx, instrument in enumerate(instruments, 1):
            try:
                bars = [
                    b for b in self.store.get_bars(instrument["security_id"])
                    if b.day <= scan_through
                ]
                if len(bars) < 201:
                    skipped_short += 1
                    continue
                first_recent = next(
                    (i for i, bar in enumerate(bars) if bar.day >= first_day),
                    len(bars),
                )
                for pos in range(max(200, first_recent), len(bars)):
                    live = bars[pos]
                    if live.day < first_day:
                        continue
                    result = evaluate_pine_conditions(bars[:pos], live, strategy)
                    if not result.get("ready"):
                        continue
                    scanned += 1
                    for signal in result.get("signals", []):
                        if self.store.add_historical_signal_once(
                            instrument, signal, live.day, live, result
                        ):
                            inserted += 1
                if idx % 50 == 0 or idx == len(instruments):
                    self.post_status(
                        f"Offline scan progress {idx}/{len(instruments)} | "
                        f"candles checked {scanned} | new alerts {inserted} | "
                        f"insufficient history {skipped_short}"
                    )
            except Exception as exc:
                self.post_log(
                    f"Offline scan error {instrument['symbol']}: {str(exc)[:160]}"
                )
        self.events.put(("offline_scan_done", {
            "scanned": scanned,
            "inserted": inserted,
            "stocks": len(instruments),
            "skipped_short": skipped_short,
            "through": scan_through.isoformat(),
        }))

    def _start_history_only(self, mode):
        if self._history_only_running:
            messagebox.showinfo("Historical download", "A historical-data task is already running.", parent=self.root)
            return
        cfg = self._collect_cfg()
        if cfg is None:
            return
        if not cfg.get("dhan_client_id"):
            messagebox.showwarning("Dhan login", "Enter Dhan Client ID in Settings first.", parent=self.root)
            self.notebook.select(self.settings_tab)
            return
        if not (cfg.get("dhan_token") or cfg.get("dhan_pin") and cfg.get("dhan_totp_secret") or TOKEN_CACHE.exists()):
            messagebox.showwarning("Dhan login", "Enter PIN + TOTP secret for automatic login, or a valid access token.", parent=self.root)
            self.notebook.select(self.settings_tab)
            return
        self.cfg = cfg
        save_config(cfg)
        self._history_only_running = True
        self.card_values["feed"][0].configure(text="HISTORY", fg=self.C["amber"])
        self.post_status("Starting Dhan historical-data-only session. No WebSocket will be started...")
        threading.Thread(target=self._history_only_job, args=(mode, cfg), daemon=True, name=f"DhanHistoryOnly-{mode}").start()

    def _history_only_job(self, mode, cfg):
        completed = added = failed = 0
        try:
            manager = DhanTokenManager(cfg, self.post_log)
            token = manager.ensure(now_ist() + timedelta(minutes=30))
            broker = DhanClient(cfg["dhan_client_id"], token, manager, self.post_log)
            broker.profile()
            instruments = load_nse_equity_master(self.post_log)
            limit = min(5000, max(1, int(cfg.get("max_live_symbols", "5000"))))
            instruments = instruments[:limit]
            # Last fully completed session. After 15:35 IST this is TODAY, so today's
            # candle gets downloaded. Dhan's toDate is exclusive -> request last_done + 1 day.
            last_done = last_completed_session()
            history_to = last_done + timedelta(days=1)
            self.post_status(
                f"Historical download only: checking {len(instruments)} NSE stocks up to "
                f"{last_done.isoformat()}. No live feed..."
            )
            for idx, instrument in enumerate(instruments, 1):
                sid = str(instrument["security_id"])
                cached = [b for b in self.store.get_bars(sid) if b.day <= last_done]
                ready = len(cached) >= 200
                if mode == "missing" and ready:
                    continue
                if mode == "daily" and not ready:
                    continue
                start = (
                    cached[-1].day if (ready and mode == "daily")
                    else cached[-1].day + timedelta(days=1) if ready
                    else last_done - timedelta(days=500)
                )
                if start <= last_done:
                    try:
                        rows = broker.historical_daily(sid, start, history_to)
                        if rows:
                            self.store.upsert_bars(sid, instrument["symbol"], rows)
                            added += len(rows)
                        completed += 1
                    except Exception as exc:
                        failed += 1
                        self.post_log(f"History-only error {instrument['symbol']}: {str(exc)[:160]}")
                else:
                    completed += 1
                if idx % 25 == 0 or idx == len(instruments):
                    self.post_status(f"Historical download {idx}/{len(instruments)} | stocks checked {completed} | candles added {added} | errors {failed}")
                    time.sleep(0.32)
            saved = self.store.saved_instruments()
            self.events.put(("history_only_ready", {"stocks": len(saved), "added": added, "failed": failed}))
            self.post_status(f"Historical download complete | candles added {added} | errors {failed}. Running offline scan...")
            strategy = StrategySettings(**{k: cfg[k] for k in asdict(StrategySettings())})
            self._offline_scan_job(saved, strategy)
        except Exception as exc:
            self.post_status(f"Historical download failed: {exc}")
            self.post_log(f"Historical download-only error: {exc}")
        finally:
            self._history_only_running = False

    def download_missing_data(self):
        """Backfill stocks with fewer than 200 bars; works without starting WebSocket."""
        if messagebox.askyesno(
            "Download missing data",
            "Download historical candles for NSE stocks that still have fewer than 200 completed daily candles?\n\nThis uses Dhan historical API only. No live WebSocket will be started.",
            parent=self.root,
        ):
            if self.worker and self.worker.running and self.worker.warmup_complete:
                self.worker.run_history_action("missing")
            else:
                self._start_history_only("missing")

    def run_daily_update(self):
        """Fetch missing completed daily candles (including today after 15:35) then run the offline scan."""
        if messagebox.askyesno(
            "Daily update",
            "Download only missing completed daily candles for history-ready NSE stocks, then run the offline scanner?\n\nNo Dhan WebSocket will be started.",
            parent=self.root,
        ):
            if self.worker and self.worker.running and self.worker.warmup_complete:
                self.worker.run_history_action("daily")
            else:
                self._start_history_only("daily")

    def stop_scanner(self):
        self._scanner_starting = False
        if self.worker:
            self.worker.stop()
        self.worker = None
        self.header_status.configure(text="● STOPPED", fg=self.C["amber"])
        self.card_values["feed"][0].configure(text="STOPPED", fg=self.C["amber"])
        self.post_status("Scanner stopped. No broker orders were placed.")

    def _clear_live(self):
        for item in self.live_tree.get_children():
            self.live_tree.delete(item)
        self.live_iids.clear()
        self.card_values["stocks"][0].configure(text="0")
        self.card_values["buy"][0].configure(text="0")
        self.card_values["cross"][0].configure(text="0")
        self.card_values["feed"][0].configure(text="WARMUP", fg=self.C["amber"])

    def post_status(self, message):
        self.events.put(("status", str(message)))

    def post_log(self, message):
        self.events.put(("log", str(message)))

    def post_tick(self, instrument, live, result):
        self.events.put(("tick", (instrument, live, result)))

    def emit_signal(self, instrument, signal, stage, live, result):
        self.events.put(("signal", (instrument, signal, stage, live, result)))

    def _process_events(self):
        try:
            while True:
                kind, payload = self.events.get_nowait()
                if kind == "status":
                    self.status_text.set(payload)
                    self._append_log(payload)
                    lower = payload.lower()
                    if "websocket connected" in lower:
                        self.header_status.configure(text="● LIVE DATA", fg=self.C["green"])
                        self.card_values["feed"][0].configure(text="LIVE", fg=self.C["green"])
                    elif "disconnected by server" in lower or "feed failed" in lower:
                        self.header_status.configure(text="● CHECK", fg=self.C["red"])
                        self.card_values["feed"][0].configure(text="ERROR", fg=self.C["red"])
                    elif "reconnecting" in lower or "websocket disconnected" in lower:
                        self.card_values["feed"][0].configure(text="RECONNECTING", fg=self.C["amber"])
                        self.header_status.configure(text="● RECONNECTING", fg=self.C["amber"])
                    elif "failed" in lower or "error" in lower:
                        self.header_status.configure(text="● CHECK", fg=self.C["red"])
                    elif "history ready" in lower:
                        self.card_values["feed"][0].configure(text="CONNECTING", fg=self.C["amber"])
                        import re
                        match = re.search(r"history ready:\s*(\d+) stocks", payload, re.I)
                        if match:
                            count = int(match.group(1))
                            self.card_values["stocks"][0].configure(text=str(count))
                            self.data_detail_var.set(
                                f"History ready: {count} stocks  |  Last history check: {today_ist().isoformat()}  |  Subscribed: pending  |  Receiving live ticks: 0"
                            )
                    elif "subscribing" in lower:
                        import re
                        match = re.search(r"subscribing (\d+)", payload, re.I)
                        if match:
                            count = int(match.group(1))
                            self.data_detail_var.set(
                                f"History ready  |  Subscribed: {count}  |  Receiving live ticks: {len(self.live_iids)}"
                            )
                elif kind == "log":
                    self._append_log(payload)
                elif kind == "tick":
                    self._update_live(*payload)
                elif kind == "signal":
                    self._show_signal(*payload)
                elif kind == "login_ok":
                    self.header_status.configure(text="● DHAN LOGIN OK", fg=self.C["green"])
                elif kind == "history_only_ready":
                    self.card_values["stocks"][0].configure(text=str(payload["stocks"]))
                    self.card_values["feed"][0].configure(text="OFFLINE", fg=self.C["amber"])
                    self.header_status.configure(text="● LOCAL DATA READY", fg=self.C["cyan"])
                    self.data_detail_var.set(f"Local history: {payload['stocks']} stocks | candles added: {payload['added']} | errors: {payload['failed']} | WebSocket: OFF")
                elif kind == "offline_scan_done":
                    self.refresh_history()
                    info = payload
                    self.header_status.configure(text="● OFFLINE SCAN COMPLETE", fg=self.C["green"])
                    self.card_values["feed"][0].configure(text="OFFLINE", fg=self.C["amber"])
                    self.post_status(
                        f"Offline scan complete | stocks {info['stocks']} | candles checked {info['scanned']} | "
                        f"insufficient history {info.get('skipped_short', 0)} | new alerts {info['inserted']}."
                    )
                    messagebox.showinfo(
                        "Offline scan complete",
                        f"Stocks: {info['stocks']}\nCompleted candles checked: {info['scanned']}\n"
                        f"Latest candle scanned: {info.get('through', '-')}\n"
                        f"Stocks with insufficient history: {info.get('skipped_short', 0)}\n"
                        f"New alerts saved: {info['inserted']}\n\n"
                        "No Dhan live connection was used.", parent=self.root)
                elif kind == "history_job_done":
                    self.refresh_history()
                    if self.worker:
                        ready = len(self.worker.histories)
                        self.card_values["stocks"][0].configure(text=str(ready))
                        self.data_detail_var.set(
                            f"History ready: {ready}  |  Last manual task: {payload}  |  "
                            f"Subscribed: {len(self.worker.instruments)}  |  Receiving live ticks: {len(self.live_iids)}"
                        )
        except queue.Empty:
            pass
        self.root.after(150, self._process_events)

    def _append_log(self, message):
        tag = "normal"
        low = message.lower()
        if "failed" in low or "error" in low:
            tag = "error"
        elif "signal" in low or "alert" in low:
            tag = "signal"
        elif "warning" in low or "skipped" in low:
            tag = "warn"
        elif "connected" in low or "login ok" in low or "ready" in low or "generated" in low:
            tag = "success"
        self.log_text.insert("end", f"{now_ist().strftime('%H:%M:%S')}  {message}\n", tag)
        self.log_text.see("end")

    def _update_live(self, instrument, live, result):
        symbol = instrument["symbol"]
        signals = result.get("signals", [])
        condition = signals[-1][1] if signals else ("GapDown setup" if result.get("gapdown_condition") else "Monitoring")
        stage = "LIVE" if signals else "—"
        values = (
            symbol, condition, stage, fmt_price(live.close), f"{live.volume:,.0f}",
            fmt_price(result.get("sma10")), fmt_price(result.get("sma50")),
            fmt_price(result.get("sma200")), now_ist().strftime("%H:%M:%S")
        )
        if symbol in self.live_iids:
            self.live_tree.item(self.live_iids[symbol], values=values, tags=("BUY",) if signals else ())
        else:
            self.live_iids[symbol] = self.live_tree.insert("", "end", values=values, tags=("BUY",) if signals else ())
        self.card_values["stocks"][0].configure(text=str(len(self.live_iids)))
        if hasattr(self, "data_detail_var"):
            self.data_detail_var.set(
                f"History ready  |  Subscribed: {len(self.worker.instruments) if self.worker else 0}  |  Receiving live ticks: {len(self.live_iids)}"
            )

    def _show_signal(self, instrument, signal, stage, live, result):
        key, name, side = signal
        color = self.C["green"] if side == "BUY" else self.C["cyan"]
        self.last_alert.configure(
            text=f"  {stage}  •  {side}  •  {instrument['symbol']}  •  {name}  •  ₹{live.close:.2f}",
            bg=color, fg="#ffffff"
        )
        if side == "BUY":
            count = int(self.card_values["buy"][0].cget("text") or 0) + 1
            self.card_values["buy"][0].configure(text=str(count), fg=self.C["green"])
        if side == "CROSS":
            count = int(self.card_values["cross"][0].cget("text") or 0) + 1
            self.card_values["cross"][0].configure(text=str(count), fg=self.C["purple"])
        self._sound_and_notification(instrument["symbol"], name, stage, live.close)
        self._append_log(f"{stage} ALERT | {instrument['symbol']} | {name} | Price {live.close:.2f} | Volume {live.volume:,.0f}")
        self.refresh_history()

    def _sound_and_notification(self, symbol, name, stage, price):
        try:
            if sys.platform == "darwin":
                subprocess.Popen(
                    ["afplay", "/System/Library/Sounds/Glass.aiff"],
                    stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL
                )
                text = f"{stage}: {symbol} {name} at {price:.2f}".replace('"', "'")
                subprocess.Popen(
                    ["osascript", "-e", f'display notification "{text}" with title "MAYANK PREMIUM STOCK SCREENER"'],
                    stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL
                )
            elif sys.platform.startswith("win"):
                import winsound
                winsound.MessageBeep(winsound.MB_ICONASTERISK)
            else:
                self.root.bell()
        except Exception:
            try:
                self.root.bell()
            except Exception:
                pass

    def refresh_history(self):
        if not hasattr(self, "signal_tree"):
            return
        for item in self.signal_tree.get_children():
            self.signal_tree.delete(item)
        rows = self.store.recent_signals(5000)
        selected_alert = self.signal_filter_var.get() if hasattr(self, "signal_filter_var") else "All alert conditions"
        if selected_alert != "All alert conditions":
            rows = [r for r in rows if (r[3] or "").casefold() == selected_alert.casefold()]
        sort_mode = self.signal_sort_var.get() if hasattr(self, "signal_sort_var") else "Date (newest first)"
        if sort_mode == "Alert type (A-Z)":
            rows.sort(key=lambda r: ((r[3] or "").casefold(), r[0], r[1]), reverse=False)
        else:
            rows.sort(key=lambda r: (r[0], r[1]), reverse=True)
        group_key = None

        stripe_index = 0
        for row in rows:
            trading_day, time_s, symbol, name, side, stage, price, volume, buy, sl = row
            try:
                day_obj = date.fromisoformat(trading_day)
                date_label = day_obj.strftime("%d %b %Y")
                month_key = day_obj.strftime("%Y-%m")
                month_label = day_obj.strftime("%B %Y").upper()
            except Exception:
                date_label = str(trading_day)
                month_key = str(trading_day)[:7]
                month_label = month_key.upper()

            if sort_mode == "Alert type (A-Z)":
                next_group = (name or "UNKNOWN").strip().upper()
                if next_group != group_key:
                    group_key = next_group
                    self.signal_tree.insert(
                        "", "end",
                        values=("", f"— {group_key} —", "", "", "", "", "", "", "", ""),
                        tags=("month_header",)
                    )
            else:
                next_group = month_key
                if next_group != group_key:
                    group_key = next_group
                    self.signal_tree.insert(
                        "", "end",
                        values=("", f"— {month_label} —", "", "", "", "", "", "", "", ""),
                        tags=("month_header",)
                    )

            values = (
                date_label, time_s[-8:] if len(time_s) >= 8 else time_s,
                symbol, name, side, stage, fmt_price(price),
                f"{volume:,.0f}" if volume is not None else "",
                fmt_price(buy), fmt_price(sl)
            )
            stripe = "even" if stripe_index % 2 == 0 else "odd"
            self.signal_tree.insert("", "end", values=values, tags=(side, stage, stripe))
            stripe_index += 1
        if hasattr(self, "archive_tree"):
            self.refresh_archive()

    def export_csv(self):
        path = filedialog.asksaveasfilename(
            defaultextension=".csv", filetypes=[("CSV files", "*.csv")],
            initialfile=f"mayank_dhan_gap_signals_{today_ist().isoformat()}.csv"
        )
        if path:
            self.store.export_csv(path)
            messagebox.showinfo("Export", f"Signal history exported:\n{path}", parent=self.root)

    def toggle_theme(self):
        self.theme_name = "Light" if self.theme_name == "Dark" else "Dark"
        self.C = THEMES[self.theme_name]
        self.cfg["theme"] = self.theme_name
        save_config(self.cfg)
        for child in self.root.winfo_children():
            child.destroy()
        self._build()
        self._apply_theme()
        self.refresh_history()

    def _clock_loop(self):
        self.clock_label.configure(text=now_ist().strftime("%d %b %Y  %H:%M:%S IST"))
        if self.worker and self.worker.running:
            try:
                self.worker.confirm_daily_close()
            except Exception as exc:
                self.post_log(f"Close confirmation warning: {exc}")
        self.root.after(1000, self._clock_loop)

    def close(self):
        if self.worker:
            self.worker.stop()
        self.root.destroy()


def main():
    root = tk.Tk()
    App(root)
    root.mainloop()


if __name__ == "__main__":
    main()

