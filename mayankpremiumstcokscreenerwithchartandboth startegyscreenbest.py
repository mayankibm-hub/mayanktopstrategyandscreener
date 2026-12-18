#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
MAYANK PREMIUM STOCK SCREENER | DHAN DATA + AUTOTRADER ORDERS | LIVE + CONFIRMED ALERTS
Based on the user's Pine Script:
GapUp GapDown - 10 SMA + 50/200 Bullish Filter + Trade Box.

LIVE order routing uses Stocks Developer AutoTrader. Dhan is used for market data only.

Requires:  pip install requests websocket-client certifi AutoTrader-Web-API-Stocks-Developer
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


def round_to_tick(value, tick=0.05):
    """Round NSE equity prices to the nearest 5-paise tick."""
    return round(round(float(value) / tick) * tick, 2)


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
    # Pivot Break + RSI Recovery + MACD V2
    pivot_enable: bool = True
    pivot_left_bars: int = 10
    pivot_right_bars: int = 10
    pivot_rsi_length: int = 14
    pivot_rsi_oversold: float = 30.0
    pivot_rsi_overbought: float = 70.0
    pivot_macd_fast: int = 12
    pivot_macd_slow: int = 26
    pivot_macd_signal: int = 9
    alert_pivot_buy: bool = True
    alert_pivot_sell: bool = True
    alert_pivot_buy_diamond: bool = True
    alert_pivot_sell_diamond: bool = True
    alert_pivot_combined_buy: bool = True
    alert_pivot_combined_sell: bool = True


DEFAULTS = {
    "dhan_client_id": "",
    "dhan_pin": "",
    "dhan_totp_secret": "",
    "dhan_token": "",
    "autotrader_api_key": "",
    "autotrader_account": "dm3966",
    "auto_token": True,
    "remember_login": True,
    "max_live_symbols": "5000",
    "refresh_history_days": 7,
    "theme": "Dark",
    "auto_trade_quantity": 1,
    "auto_trade_capital": 50000.0,
    "auto_trade_max_trades": 5,
    "auto_trade_risk_percent": 2.0,
    "auto_trade_risk_basis": "Per-trade allocation",
    "auto_trade_target_percent": 3.0,
    "auto_trade_min_price": 50.0,
    "auto_trade_max_price": 200.0,
    "auto_trade_entry_buffer": 0.05,
    "auto_trade_product_type": "INTRADAY",
    "auto_trade_enabled": False,
    "paper_trade_quantity": 50,
    "paper_trade_strategy": "Both",
    "paper_trade_capital": 50000.0,
    "paper_trade_max_trades": 5,
    "paper_trade_risk_percent": 2.0,
    "paper_trade_risk_basis": "Per-trade allocation",
    "paper_trade_target_percent": 3.0,
    "paper_trade_min_price": 50.0,
    "paper_trade_max_price": 200.0,
    "paper_trade_entry_buffer": 0.05,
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
        ("autotrader_api_key", "AUTOTRADER_API_KEY"),
        ("autotrader_account", "AUTOTRADER_ACCOUNT"),
    ):
        if not cfg.get(key) and os.environ.get(env):
            cfg[key] = os.environ[env]
    return cfg


def save_config(cfg):
    out = dict(cfg)
    # Live auto-trading is session-only; never re-arm automatically after restart.
    out["auto_trade_enabled"] = False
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
# Stocks Developer AutoTrader order router (Dhan remains market-data only)
# =============================================================================
class AutoTraderOrderClient:
    """Documented Stocks Developer SDK adapter for NSE equity AT_BO orders."""
    def __init__(self, api_key, pseudo_account):
        if not str(api_key or "").strip():
            raise ValueError("Stocks Developer AutoTrader API key is missing.")
        if not str(pseudo_account or "").strip():
            raise ValueError("AutoTrader account nickname is missing.")
        try:
            from com.dakshata.autotrader.api.AutoTrader import AutoTrader
        except Exception as exc:
            raise RuntimeError(
                "AutoTrader SDK is not installed. Run: python -m pip install --upgrade AutoTrader-Web-API-Stocks-Developer"
            ) from exc
        self.client = AutoTrader.create_instance(str(api_key).strip(), AutoTrader.SERVER_URL)
        self.account = str(pseudo_account).strip()

    def verify(self):
        # One account check before arming; do not poll this endpoint on every market tick.
        response = self.client.read_platform_positions(self.account)
        if not response.success():
            raise RuntimeError(f"AutoTrader account check failed: {getattr(response, 'message', 'unknown error')}")
        return response.result or []

    def place_entry_bracket(self, symbol, quantity, trigger_price, entry_limit, stop_price, target_price):
        qty = int(quantity)
        trigger = float(trigger_price)
        entry = float(entry_limit)
        stop = float(stop_price)
        target = float(target_price)
        stop_distance = entry - stop
        target_distance = target - entry
        if qty <= 0 or trigger <= 0 or entry < trigger or stop_distance <= 0 or target_distance <= 0:
            raise ValueError("Invalid AutoTrader bracket order prices or quantity.")
        # AutoTrader AT_BO accepts stop/target as RUPEE DISTANCES from actual fill.
        response = self.client.place_autotrader_bracket_order(
            pseudo_account=self.account,
            exchange="NSE",
            symbol=str(symbol).strip().upper(),
            tradeType="BUY",
            orderType="STOP_LOSS",
            quantity=qty,
            price=entry,
            triggerPrice=trigger,
            target=target_distance,
            stoploss=stop_distance,
            trailingStoploss=0.0,
        )
        if not response.success():
            raise RuntimeError(f"AutoTrader rejected {symbol}: {getattr(response, 'message', 'unknown error')}")
        return str(response.result)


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

    def place_super_order(self, instrument, quantity, entry_price, stop_price, target_price, product_type="CNC", trigger_price=None):
        """Place a Dhan Super Order with a trigger-activated LIMIT entry and broker-side OCO exits."""
        correlation_id = f"MK{today_ist():%y%m%d}{str(instrument['security_id'])[-8:]}"[:30]
        body = {
            "dhanClientId": str(self.client_id),
            "correlationId": correlation_id,
            "transactionType": "BUY",
            "exchangeSegment": "NSE_EQ",
            "productType": str(product_type),
            "orderType": "LIMIT",
            "securityId": str(instrument["security_id"]),
            "quantity": int(quantity),
            "price": round(float(entry_price), 2),
            "triggerPrice": round(float(trigger_price), 2) if trigger_price is not None else 0,
            "targetPrice": round(float(target_price), 2),
            "stopLossPrice": round(float(stop_price), 2),
            "trailingJump": 0
        }
        return self.request("POST", "/super/orders", body)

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

    def historical_intraday(self, security_id, from_date, to_date, interval="5"):
        """Fetch NSE equity intraday candles from Dhan charts API."""
        interval = str(interval)
        if interval not in ("1", "5", "15", "25", "60"):
            raise ValueError("Supported chart intervals: 1, 5, 15, 25, 60 minutes.")
        body = {
            "securityId": str(security_id), "exchangeSegment": "NSE_EQ",
            "instrument": "EQUITY", "interval": interval, "oi": False,
            "fromDate": from_date.strftime("%Y-%m-%d %H:%M:%S"),
            "toDate": to_date.strftime("%Y-%m-%d %H:%M:%S"),
        }
        result = self.request("POST", "/charts/intraday", body)
        data = result.get("data", result) if isinstance(result, dict) else {}
        if not isinstance(data, dict):
            raise RuntimeError("Unexpected Dhan intraday chart response.")
        ts = data.get("timestamp") or []
        arrays = [data.get(k) or [] for k in ("open", "high", "low", "close", "volume")]
        n = min([len(ts)] + [len(a) for a in arrays]) if ts else 0
        rows = []
        for i in range(n):
            raw = float(ts[i])
            if raw > 1e12: raw /= 1000.0
            stamp = datetime.fromtimestamp(raw, timezone.utc).astimezone(IST)
            rows.append({"time": stamp, "open": float(arrays[0][i]), "high": float(arrays[1][i]),
                         "low": float(arrays[2][i]), "close": float(arrays[3][i]), "volume": float(arrays[4][i])})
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


def _ema_series(values, length):
    if not values:
        return []
    alpha = 2.0 / (length + 1.0)
    out = [float(values[0])]
    for value in values[1:]:
        out.append(alpha * float(value) + (1.0 - alpha) * out[-1])
    return out


def _rsi_series(values, length):
    n = len(values)
    out = [None] * n
    if n <= length:
        return out
    gains = [max(values[i] - values[i-1], 0.0) for i in range(1, n)]
    losses = [max(values[i-1] - values[i], 0.0) for i in range(1, n)]
    avg_gain = sum(gains[:length]) / length
    avg_loss = sum(losses[:length]) / length
    def value(g, l):
        if l == 0:
            return 100.0 if g > 0 else 50.0
        return 100.0 - 100.0 / (1.0 + g / l)
    out[length] = value(avg_gain, avg_loss)
    for i in range(length + 1, n):
        avg_gain = ((avg_gain * (length - 1)) + gains[i-1]) / length
        avg_loss = ((avg_loss * (length - 1)) + losses[i-1]) / length
        out[i] = value(avg_gain, avg_loss)
    return out


def evaluate_pivot_rsi_macd(history, live, cfg):
    """Replays the supplied daily candles using the Pine V2 state machine."""
    if not cfg.pivot_enable:
        return []
    bars = [b for b in history if b.day < live.day] + [live]
    left, right = cfg.pivot_left_bars, cfg.pivot_right_bars
    min_needed = max(cfg.pivot_rsi_length + 2, cfg.pivot_macd_slow + cfg.pivot_macd_signal + 2, left + right + 3)
    if len(bars) < min_needed:
        return []
    closes = [b.close for b in bars]
    lows = [b.low for b in bars]
    highs = [b.high for b in bars]
    rsi = _rsi_series(closes, cfg.pivot_rsi_length)
    macd_line = [a-b for a,b in zip(_ema_series(closes, cfg.pivot_macd_fast), _ema_series(closes, cfg.pivot_macd_slow))]
    macd_sig = _ema_series(macd_line, cfg.pivot_macd_signal)
    last_pivot_low = last_pivot_high = None
    waiting_recovery_buy = waiting_macd_buy = diamond_buy = False
    waiting_recovery_sell = waiting_macd_sell = diamond_sell = False
    confirmed_low = confirmed_high = None
    signals = []
    for i in range(len(bars)):
        if i >= left + right:
            candidate = i - right
            lo_slice = lows[candidate-left:candidate+right+1]
            hi_slice = highs[candidate-left:candidate+right+1]
            # Pine pivots confirm only after right_bars; strict comparison avoids ambiguous ties.
            if lows[candidate] == min(lo_slice) and lo_slice.count(lows[candidate]) == 1:
                last_pivot_low = lows[candidate]
            if highs[candidate] == max(hi_slice) and hi_slice.count(highs[candidate]) == 1:
                last_pivot_high = highs[candidate]
        rv = rsi[i]
        if rv is None or i == 0:
            continue
        green_turn = macd_line[i] > macd_sig[i] and macd_line[i-1] <= macd_sig[i-1]
        red_turn = macd_line[i] < macd_sig[i] and macd_line[i-1] >= macd_sig[i-1]
        pivot_break_low = last_pivot_low is not None and lows[i] < last_pivot_low
        rsi_break_buy = pivot_break_low and rv < cfg.pivot_rsi_oversold
        if rsi_break_buy:
            waiting_recovery_buy = True
            confirmed_low = lows[i]
            diamond_buy = False
        if waiting_recovery_buy and confirmed_low is not None and lows[i] < confirmed_low and rv < cfg.pivot_rsi_oversold:
            confirmed_low = lows[i]
        recovery_buy = waiting_recovery_buy and confirmed_low is not None and lows[i] < confirmed_low and rv > cfg.pivot_rsi_oversold
        if recovery_buy:
            waiting_macd_buy = True
            waiting_recovery_buy = False
            diamond_buy = True
        if waiting_macd_buy and confirmed_low is not None and lows[i] < confirmed_low and rv < cfg.pivot_rsi_oversold:
            waiting_macd_buy = waiting_recovery_buy = diamond_buy = False
            confirmed_low = None
        buy_signal = waiting_macd_buy and diamond_buy and green_turn
        combined_buy = recovery_buy and green_turn
        if buy_signal:
            waiting_macd_buy = waiting_recovery_buy = diamond_buy = False
            confirmed_low = None

        pivot_break_high = last_pivot_high is not None and highs[i] > last_pivot_high
        rsi_break_sell = pivot_break_high and rv > cfg.pivot_rsi_overbought
        if rsi_break_sell:
            waiting_recovery_sell = True
            confirmed_high = highs[i]
            diamond_sell = False
        if waiting_recovery_sell and confirmed_high is not None and highs[i] > confirmed_high and rv > cfg.pivot_rsi_overbought:
            confirmed_high = highs[i]
        recovery_sell = waiting_recovery_sell and confirmed_high is not None and highs[i] > confirmed_high and rv < cfg.pivot_rsi_overbought
        if recovery_sell:
            waiting_macd_sell = True
            waiting_recovery_sell = False
            diamond_sell = True
        if waiting_macd_sell and confirmed_high is not None and highs[i] > confirmed_high and rv > cfg.pivot_rsi_overbought:
            waiting_macd_sell = waiting_recovery_sell = diamond_sell = False
            confirmed_high = None
        sell_signal = waiting_macd_sell and diamond_sell and red_turn
        combined_sell = recovery_sell and red_turn
        if sell_signal:
            waiting_macd_sell = waiting_recovery_sell = diamond_sell = False
            confirmed_high = None
        if i == len(bars)-1:
            if recovery_buy and cfg.alert_pivot_buy_diamond: signals.append(("PIVOT_BUY_DIAMOND", "BUY Diamond Recovery", "BUY"))
            if buy_signal and cfg.alert_pivot_buy: signals.append(("PIVOT_MACD_BUY", "PIVOT MACD BUY", "BUY"))
            if combined_buy and cfg.alert_pivot_combined_buy: signals.append(("PIVOT_COMBINED_BUY", "COMBINED BUY", "BUY"))
            if recovery_sell and cfg.alert_pivot_sell_diamond: signals.append(("PIVOT_SELL_DIAMOND", "SELL Diamond Recovery", "SELL"))
            if sell_signal and cfg.alert_pivot_sell: signals.append(("PIVOT_MACD_SELL", "PIVOT MACD SELL", "SELL"))
            if combined_sell and cfg.alert_pivot_combined_sell: signals.append(("PIVOT_COMBINED_SELL", "COMBINED SELL", "SELL"))
    return signals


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

    signals.extend(evaluate_pivot_rsi_macd(bars[:-1], live, cfg))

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
            self.conn.execute("""
                CREATE TABLE IF NOT EXISTS paper_trades(
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    trading_date TEXT NOT NULL, event_time TEXT NOT NULL,
                    security_id TEXT NOT NULL, symbol TEXT NOT NULL,
                    signal_name TEXT NOT NULL, status TEXT NOT NULL,
                    quantity INTEGER NOT NULL, trigger_price REAL NOT NULL,
                    entry_limit REAL NOT NULL, entry_price REAL,
                    stop_price REAL NOT NULL, target_price REAL NOT NULL,
                    exit_time TEXT, exit_price REAL, pnl REAL, details TEXT,
                    UNIQUE(trading_date, security_id)
                )
            """)
            self.conn.execute("""
                CREATE TABLE IF NOT EXISTS auto_trade_orders(
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    trading_date TEXT NOT NULL,
                    event_time TEXT NOT NULL,
                    security_id TEXT NOT NULL,
                    symbol TEXT NOT NULL,
                    order_id TEXT,
                    status TEXT NOT NULL,
                    quantity INTEGER NOT NULL,
                    entry_price REAL NOT NULL,
                    stop_price REAL NOT NULL,
                    target_price REAL NOT NULL,
                    details TEXT,
                    UNIQUE(trading_date, security_id)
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

    def chart_signals_for_symbol(self, symbol, from_day, to_day):
        """Saved scanner signals for chart annotations over the visible date range."""
        with self.lock:
            return self.conn.execute("""
                SELECT event_time,signal_name,side,stage,price,buy_reference,stop_reference
                FROM signals
                WHERE UPPER(symbol)=UPPER(?) AND trading_date BETWEEN ? AND ?
                ORDER BY event_time,id
            """, (str(symbol), str(from_day), str(to_day))).fetchall()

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

    def paper_signal_candidates_today(self):
        """Today's saved GapUp BUY alerts, used to catch up when paper mode starts later."""
        with self.lock:
            return self.conn.execute("""
                SELECT security_id,symbol,signal_key,signal_name,stage,price,volume,buy_reference,stop_reference,event_time
                FROM signals
                WHERE trading_date=? AND side='BUY'
                  AND signal_key IN ('GAPUP_HIGH_VOLUME','GAPUP_LOW_VOLUME')
                ORDER BY event_time,id
            """, (today_ist().isoformat(),)).fetchall()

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

    def reserve_auto_trade(self, instrument, quantity, entry_price, stop_price, target_price):
        """Reserve one attempt per stock/day before the network call to prevent duplicate orders."""
        with self.lock, self.conn:
            cur = self.conn.execute("""
                INSERT OR IGNORE INTO auto_trade_orders
                (trading_date,event_time,security_id,symbol,status,quantity,entry_price,stop_price,target_price,details)
                VALUES(?,?,?,?,?,?,?,?,?,?)
            """, (
                today_ist().isoformat(), now_ist().strftime("%Y-%m-%d %H:%M:%S"),
                str(instrument["security_id"]), instrument["symbol"], "SUBMITTING",
                int(quantity), float(entry_price), float(stop_price), float(target_price),
                "GapUp high/low volume breakout entry"
            ))
            return cur.rowcount == 1

    def update_auto_trade(self, security_id, order_id=None, status=None, details=None):
        with self.lock, self.conn:
            self.conn.execute("""
                UPDATE auto_trade_orders
                SET order_id=COALESCE(?,order_id),
                    status=COALESCE(?,status),
                    details=COALESCE(?,details)
                WHERE trading_date=? AND security_id=?
            """, (order_id, status, details, today_ist().isoformat(), str(security_id)))

    def count_today_auto_trades(self):
        with self.lock:
            return int(self.conn.execute("SELECT COUNT(*) FROM auto_trade_orders WHERE trading_date=?", (today_ist().isoformat(),)).fetchone()[0])

    def count_today_paper_trades(self):
        with self.lock:
            return int(self.conn.execute("SELECT COUNT(*) FROM paper_trades WHERE trading_date=?", (today_ist().isoformat(),)).fetchone()[0])

    def recent_auto_trades(self, limit=500):
        with self.lock:
            return self.conn.execute("""
                SELECT event_time,symbol,order_id,status,quantity,entry_price,stop_price,target_price,details
                FROM auto_trade_orders
                ORDER BY id DESC LIMIT ?
            """, (int(limit),)).fetchall()

    def create_paper_trade(self, instrument, signal_name, quantity, trigger, entry_limit, stop, target):
        with self.lock, self.conn:
            cur = self.conn.execute("""
                INSERT OR IGNORE INTO paper_trades
                (trading_date,event_time,security_id,symbol,signal_name,status,quantity,trigger_price,entry_limit,stop_price,target_price,details)
                VALUES(?,?,?,?,?,?,?,?,?,?,?,?)
            """, (today_ist().isoformat(), now_ist().strftime("%Y-%m-%d %H:%M:%S"),
                  str(instrument["security_id"]), instrument["symbol"], signal_name, "PENDING",
                  int(quantity), float(trigger), float(entry_limit), float(stop), float(target),
                  "Waiting for LTP to cross BUY Reference within limit price."))
            return cur.rowcount == 1

    def get_open_paper_trades(self):
        with self.lock:
            return self.conn.execute("""SELECT id,security_id,symbol,status,quantity,trigger_price,entry_limit,entry_price,stop_price,target_price
                FROM paper_trades WHERE trading_date=? AND status IN ('PENDING','OPEN')""",
                (today_ist().isoformat(),)).fetchall()

    def update_paper_trade(self, trade_id, status, entry_price=None, exit_price=None, pnl=None, details=None):
        now = now_ist().strftime("%Y-%m-%d %H:%M:%S")
        with self.lock, self.conn:
            if status == "OPEN":
                self.conn.execute("UPDATE paper_trades SET status=?,entry_price=?,details=? WHERE id=?",
                                  (status, float(entry_price), details, int(trade_id)))
            else:
                self.conn.execute("UPDATE paper_trades SET status=?,exit_time=?,exit_price=?,pnl=?,details=? WHERE id=?",
                                  (status, now, float(exit_price), float(pnl), details, int(trade_id)))

    def cancel_pending_paper_trades(self):
        with self.lock, self.conn:
            self.conn.execute("UPDATE paper_trades SET status='CANCELLED', details='Paper mode disabled before entry fill.' WHERE trading_date=? AND status='PENDING'", (today_ist().isoformat(),))

    def paper_trades_for_date(self, trading_date):
        with self.lock:
            return self.conn.execute("""SELECT event_time,symbol,signal_name,status,quantity,trigger_price,entry_price,stop_price,target_price,exit_time,exit_price,pnl,details
                FROM paper_trades WHERE trading_date=? ORDER BY id DESC""", (str(trading_date),)).fetchall()

    def paper_summary_for_date(self, trading_date):
        with self.lock:
            trade_row = self.conn.execute("""SELECT COUNT(*),
                SUM(CASE WHEN status='PENDING' THEN 1 ELSE 0 END),
                SUM(CASE WHEN status='OPEN' THEN 1 ELSE 0 END),
                SUM(CASE WHEN status='TARGET HIT' THEN 1 ELSE 0 END),
                SUM(CASE WHEN status='STOP HIT' THEN 1 ELSE 0 END),
                SUM(CASE WHEN status='CANCELLED' THEN 1 ELSE 0 END),
                COALESCE(SUM(CASE WHEN pnl IS NOT NULL THEN pnl ELSE 0 END),0),
                COALESCE(SUM(CASE WHEN status IN ('OPEN','TARGET HIT','STOP HIT') THEN quantity ELSE 0 END),0)
                FROM paper_trades WHERE trading_date=?""", (str(trading_date),)).fetchone()
            signal_row = self.conn.execute("""SELECT COUNT(DISTINCT security_id)
                FROM signals WHERE trading_date=? AND UPPER(side)='BUY'
                AND (UPPER(signal_name) LIKE '%HIGH VOLUME%' OR UPPER(signal_name) LIKE '%LOW VOLUME%')""", (str(trading_date),)).fetchone()
            return (int(signal_row[0] or 0),) + tuple(trade_row)

    def today_paper_trades(self):
        return self.paper_trades_for_date(today_ist().isoformat())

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


import math


# =============================================================================
# CHART TAB: fast canvas candlesticks, zoom/pan, indicators, alert markers
# =============================================================================

def mix_color(c1, c2, t):
    a = [int(c1[i:i + 2], 16) for i in (1, 3, 5)]
    b = [int(c2[i:i + 2], 16) for i in (1, 3, 5)]
    return "#%02x%02x%02x" % tuple(int(a[k] + (b[k] - a[k]) * t) for k in range(3))


def nice_ticks(lo, hi, target=8):
    span = max(hi - lo, 1e-9)
    raw = span / max(target, 1)
    mag = 10 ** math.floor(math.log10(raw))
    step = mag * 10
    for m in (1, 2, 2.5, 5, 10):
        if raw <= m * mag:
            step = m * mag
            break
    v = math.floor(lo / step) * step
    ticks = []
    while v <= hi + step * 0.01 and len(ticks) < 60:
        if v >= lo - step * 0.01:
            ticks.append(v)
        v += step
    return ticks


def compute_sma(values, n):
    out = [None] * len(values)
    run = 0.0
    for i, v in enumerate(values):
        run += v
        if i >= n:
            run -= values[i - n]
        if i >= n - 1:
            out[i] = run / n
    return out


def compute_ema(values, n):
    out = [None] * len(values)
    if len(values) < n:
        return out
    k = 2.0 / (n + 1)
    ema = sum(values[:n]) / n
    out[n - 1] = ema
    for i in range(n, len(values)):
        ema = values[i] * k + ema * (1 - k)
        out[i] = ema
    return out


def compact_number(v):
    v = float(v)
    if v >= 1e7:
        return f"{v / 1e7:.2f}Cr"
    if v >= 1e5:
        return f"{v / 1e5:.2f}L"
    if v >= 1e3:
        return f"{v / 1e3:.1f}K"
    return f"{v:.0f}"


SIGNAL_LABELS = {
    "GAPUP_HIGH_VOLUME": "BUY  GapUp HV",
    "GAPUP_LOW_VOLUME": "BUY  GapUp LV",
    "GAPUP_BUY": "BUY  GapUp",
    "SMA50_200_CROSS": "50 > 200 CROSS",
    "PIVOT_MACD_BUY": "PIVOT MACD BUY",
    "PIVOT_MACD_SELL": "PIVOT MACD SELL",
    "PIVOT_BUY_DIAMOND": "BUY DIAMOND",
    "PIVOT_SELL_DIAMOND": "SELL DIAMOND",
    "PIVOT_COMBINED_BUY": "COMBINED BUY",
    "PIVOT_COMBINED_SELL": "COMBINED SELL",
}
SIGNAL_ORDER = {
    "GAPUP_HIGH_VOLUME": 0, "GAPUP_LOW_VOLUME": 1, "GAPUP_BUY": 2, "SMA50_200_CROSS": 3,
    "PIVOT_MACD_BUY": 4, "PIVOT_MACD_SELL": 5,
    "PIVOT_BUY_DIAMOND": 6, "PIVOT_SELL_DIAMOND": 7,
    "PIVOT_COMBINED_BUY": 8, "PIVOT_COMBINED_SELL": 9,
}


class ChartTab:
    """Daily chart tab. Wheel = zoom at cursor, drag = pan, double-click = fit, Shift+wheel = scroll."""
    MIN_VIS = 12
    AXIS_W = 74
    TIME_H = 26
    CHART_TYPES = ("Candles", "Hollow candles", "Heikin Ashi", "OHLC bars", "Line", "Area")
    RANGES = (("1M", 21), ("3M", 63), ("6M", 126), ("1Y", 252), ("ALL", 0))
    OVERLAYS = (
        ("sma10", "SMA 10", "amber"),
        ("sma50", "SMA 50", "cyan"),
        ("sma200", "SMA 200", "purple"),
        ("ema9", "EMA 9", "orange"),
        ("ema21", "EMA 21", "blue"),
    )
    TOGGLES = (
        ("sma10", True), ("sma50", True), ("sma200", True), ("ema9", False), ("ema21", False),
        ("volume", True), ("signals", True), ("levels", True), ("grid", True),
    )
    ALERT_TYPES = (
        "All alerts", "GapUp High Volume", "GapUp Low Volume", "GapUp BUY",
        "50 SMA Crossed Above 200 SMA", "PIVOT MACD BUY", "PIVOT MACD SELL",
        "BUY Diamond Recovery", "SELL Diamond Recovery", "COMBINED BUY", "COMBINED SELL",
    )

    # ------------------------------------------------------------------ setup
    def __init__(self, app, parent):
        self.app = app
        self.parent = parent
        self.C = app.C
        self.F = app.F
        st = getattr(app, "_chart_state", None) or {}
        self.symbol = st.get("symbol")
        self.sid = st.get("sid")
        self.n_vis = float(st.get("n_vis", 126))
        self.left = st.get("left")
        self.instruments = list(getattr(app, "_chart_instruments", None) or [])
        self.symbols = sorted(x["symbol"].upper() for x in self.instruments)
        self.sym_map = {x["symbol"].upper(): x for x in self.instruments}
        self.base_bars = []
        self.bars = []
        self.dates = []
        self.date_index = {}
        self.O = self.H = self.L = self.Cl = self.V = []
        self.HA = ([], [], [], [])
        self.series = {}
        self.vavg = []
        self.sig_by_date = {}
        self.level_ref = None
        self.focus_date = None
        self.has_live = False
        self._geo = None
        self._draw_pending = False
        self._draw_err_logged = False
        self._drag = None
        self._alert_rows = {}
        self._alert_list_rows = []
        self._suppress_select = False
        self._inst_thread = None
        self._inst_result = None
        self._inst_loaded_at = 0.0
        self._initialized = False
        self._alerts_job = None
        self._alerts_dirty = False
        self._live_sig = None
        self.var = {}
        for key, default in self.TOGGLES:
            v = tk.BooleanVar(master=parent, value=bool(st.get(key, default)))
            v.trace_add("write", lambda *_: self.schedule_draw())
            self.var[key] = v
        self.type_var = tk.StringVar(master=parent, value=st.get("chart_type", "Candles"))
        self.type_var.trace_add("write", lambda *_: self.schedule_draw())
        self._build()
        # Refresh the alert panel whenever the main app refreshes its alert tables (installed once).
        if not hasattr(app, "_orig_refresh_history"):
            app._orig_refresh_history = app.refresh_history

            def wrapped_refresh():
                app._orig_refresh_history()
                chart = getattr(app, "chart", None)
                if chart is not None:
                    chart.schedule_alert_refresh()
            app.refresh_history = wrapped_refresh
        app.notebook.bind("<<NotebookTabChanged>>", self._on_tab_changed, add="+")
        self.parent.after(400, self._init_sash)
        self.parent.after(1500, self._tick)

    def _alive(self):
        try:
            return bool(self.parent.winfo_exists())
        except Exception:
            return False

    def _visible(self):
        try:
            return self.app.notebook.select() == str(self.parent)
        except Exception:
            return False

    def _build(self):
        c, F, p = self.C, self.F, self.parent
        bar1 = ttk.Frame(p, style="Panel.TFrame")
        bar1.pack(fill="x", padx=10, pady=(10, 2))
        ttk.Label(bar1, text="STOCK", style="Muted.TLabel").pack(side="left", padx=(10, 4), pady=7)
        self.symbol_var = tk.StringVar(master=p, value=self.symbol or "")
        self.symbol_box = ttk.Combobox(bar1, textvariable=self.symbol_var, width=16, values=self.symbols[:500])
        self.symbol_box.pack(side="left", pady=7)
        self.symbol_box.bind("<Return>", self._on_symbol_enter)
        self.symbol_box.bind("<<ComboboxSelected>>", self._on_symbol_enter)
        self.symbol_box.bind("<KeyRelease>", self._on_symbol_typing)
        ttk.Button(bar1, text="▲ PREV ALERT", style="Grey.TButton", command=lambda: self.step_alert(-1)).pack(side="left", padx=(10, 3))
        ttk.Button(bar1, text="NEXT ALERT ▼", style="Grey.TButton", command=lambda: self.step_alert(1)).pack(side="left", padx=3)
        ttk.Label(bar1, text="TYPE", style="Muted.TLabel").pack(side="left", padx=(14, 4))
        ttk.Combobox(bar1, textvariable=self.type_var, values=self.CHART_TYPES, state="readonly", width=15).pack(side="left")
        ttk.Label(bar1, text="RANGE", style="Muted.TLabel").pack(side="left", padx=(14, 4))
        for label, n in self.RANGES:
            ttk.Button(bar1, text=label, width=4, style="Grey.TButton", command=lambda n=n: self.set_range(n)).pack(side="left", padx=1)
        ttk.Button(bar1, text="＋", width=3, style="Blue.TButton", command=lambda: self.zoom(0.75, 1.0)).pack(side="left", padx=(12, 1))
        ttk.Button(bar1, text="－", width=3, style="Blue.TButton", command=lambda: self.zoom(1.33, 1.0)).pack(side="left", padx=1)
        ttk.Button(bar1, text="FIT", width=5, style="Green.TButton", command=self.fit_view).pack(side="left", padx=(8, 1))
        ttk.Button(bar1, text="↻", width=3, style="Grey.TButton", command=self.reload_all).pack(side="left", padx=(8, 1))

        bar2 = ttk.Frame(p, style="Panel.TFrame")
        bar2.pack(fill="x", padx=10, pady=(0, 4))
        labels = {"sma10": "SMA 10", "sma50": "SMA 50", "sma200": "SMA 200", "ema9": "EMA 9", "ema21": "EMA 21",
                  "volume": "Volume", "signals": "Alert signals", "levels": "BUY / STOP levels", "grid": "Grid"}
        for key, _default in self.TOGGLES:
            ttk.Checkbutton(bar2, text=labels[key], variable=self.var[key]).pack(side="left", padx=(10, 2), pady=5)

        head = tk.Frame(p, bg=c["panel"])
        head.pack(fill="x", padx=10, pady=(0, 4))
        self.title_var = tk.StringVar(master=p, value="—")
        self.price_var = tk.StringVar(master=p, value="")
        self.change_var = tk.StringVar(master=p, value="")
        self.ohlc_var = tk.StringVar(master=p, value="Choose a stock or click an alert on the right.")
        self.ind_var = tk.StringVar(master=p, value="")
        row1 = tk.Frame(head, bg=c["panel"])
        row1.pack(fill="x", padx=10, pady=(6, 0))
        tk.Label(row1, textvariable=self.title_var, bg=c["panel"], fg=c["fg"], font=F["huge"]).pack(side="left")
        tk.Label(row1, textvariable=self.price_var, bg=c["panel"], fg=c["fg"], font=F["big"]).pack(side="left", padx=(16, 8))
        self.change_lbl = tk.Label(row1, textvariable=self.change_var, bg=c["panel"], fg=c["green"], font=F["bold"])
        self.change_lbl.pack(side="left")
        tk.Label(head, textvariable=self.ohlc_var, bg=c["panel"], fg=c["fg"], font=F["mono"], anchor="w").pack(fill="x", padx=10)
        tk.Label(head, textvariable=self.ind_var, bg=c["panel"], fg=c["muted"], font=F["small"], anchor="w").pack(fill="x", padx=10, pady=(0, 6))

        self.paned = ttk.PanedWindow(p, orient="horizontal")
        self.paned.pack(fill="both", expand=True, padx=10, pady=(0, 10))
        left = ttk.Frame(self.paned)
        right = ttk.Frame(self.paned, style="Panel.TFrame")
        self.paned.add(left, weight=5)
        self.paned.add(right, weight=1)

        self.canvas = tk.Canvas(left, bg=c["panel"], highlightthickness=1, highlightbackground=c["line"], cursor="crosshair", takefocus=1)
        self.canvas.pack(fill="both", expand=True)
        self.status_var = tk.StringVar(master=p, value="Mouse wheel = zoom at cursor  •  drag = pan  •  Shift+wheel / ← → = scroll  •  double-click = fit")
        ttk.Label(left, textvariable=self.status_var, style="Muted.TLabel").pack(fill="x", pady=(3, 0))
        cv = self.canvas
        cv.bind("<Configure>", lambda e: self.schedule_draw())
        cv.bind("<MouseWheel>", self._on_wheel)
        cv.bind("<Button-4>", lambda e: self._wheel(1, e.x, False))
        cv.bind("<Button-5>", lambda e: self._wheel(-1, e.x, False))
        cv.bind("<ButtonPress-1>", self._on_press)
        cv.bind("<B1-Motion>", self._on_drag)
        cv.bind("<ButtonRelease-1>", self._on_release)
        cv.bind("<Motion>", self._on_motion)
        cv.bind("<Leave>", self._on_leave)
        cv.bind("<Double-Button-1>", lambda e: self.fit_view())
        cv.bind("<Enter>", lambda e: cv.focus_set())
        cv.bind("<Left>", lambda e: self.pan_bars(-3))
        cv.bind("<Right>", lambda e: self.pan_bars(3))
        cv.bind("<Shift-Left>", lambda e: self.pan_bars(-12))
        cv.bind("<Shift-Right>", lambda e: self.pan_bars(12))
        cv.bind("<Home>", lambda e: self._go_start())
        cv.bind("<End>", lambda e: self._go_end())
        for key in ("<plus>", "<equal>", "<KP_Add>"):
            cv.bind(key, lambda e: self.zoom(0.8, 1.0))
        for key in ("<minus>", "<KP_Subtract>"):
            cv.bind(key, lambda e: self.zoom(1.25, 1.0))

        # ---- alerts panel (all alerts, click to open chart)
        top = ttk.Frame(right, style="Panel.TFrame")
        top.pack(fill="x", padx=8, pady=(8, 4))
        ttk.Label(top, text="ALL ALERTS", style="Panel.TLabel", font=F["bold"]).pack(side="left")
        self.alert_count_var = tk.StringVar(master=p, value="")
        ttk.Label(top, textvariable=self.alert_count_var, style="Muted.TLabel").pack(side="right")
        filt = ttk.Frame(right, style="Panel.TFrame")
        filt.pack(fill="x", padx=8, pady=(0, 4))
        self.scope_var = tk.StringVar(master=p, value="All stocks")
        self.type_filter_var = tk.StringVar(master=p, value="All alerts")
        scope = ttk.Combobox(filt, textvariable=self.scope_var, values=("All stocks", "Selected stock"), state="readonly", width=13)
        scope.pack(side="left")
        kind = ttk.Combobox(filt, textvariable=self.type_filter_var, values=self.ALERT_TYPES, state="readonly", width=24)
        kind.pack(side="left", padx=(6, 0))
        scope.bind("<<ComboboxSelected>>", lambda e: self._refresh_alert_list())
        kind.bind("<<ComboboxSelected>>", lambda e: self._refresh_alert_list())
        wrap = ttk.Frame(right, style="Panel.TFrame")
        wrap.pack(fill="both", expand=True, padx=8, pady=(0, 8))
        cols = ("date", "symbol", "alert", "stage", "price")
        self.alert_tree = ttk.Treeview(wrap, columns=cols, show="headings", selectmode="browse")
        for col, label, width in zip(cols, ("DATE", "STOCK", "ALERT", "STATUS", "PRICE"), (66, 92, 150, 92, 72)):
            self.alert_tree.heading(col, text=label)
            self.alert_tree.column(col, width=width, minwidth=50, anchor="center", stretch=(col == "alert"))
        ys = ttk.Scrollbar(wrap, orient="vertical", command=self.alert_tree.yview)
        self.alert_tree.configure(yscrollcommand=ys.set)
        self.alert_tree.grid(row=0, column=0, sticky="nsew")
        ys.grid(row=0, column=1, sticky="ns")
        wrap.rowconfigure(0, weight=1)
        wrap.columnconfigure(0, weight=1)
        self.alert_tree.tag_configure("HISTORICAL", foreground=c["muted"])
        self.alert_tree.bind("<<TreeviewSelect>>", self._on_alert_select)
        try:
            app_trees = self.app.trees
            app_trees.append(self.alert_tree)
        except Exception:
            pass

    def _init_sash(self):
        try:
            w = self.paned.winfo_width()
            if w > 900:
                self.paned.sashpos(0, w - 470)
        except Exception:
            pass

    # ---------------------------------------------------------- tab lifecycle
    def _on_tab_changed(self, _event=None):
        if not self._alive() or not self._visible():
            return
        self._on_show()

    def _on_show(self):
        if not self._initialized:
            self._initialized = True
            self._refresh_alert_list()
            self._load_instruments_async()
            if self.sid and self.symbol:
                self._reload_data(keep_view=True)
            return
        if time.time() - self._inst_loaded_at > 600:
            self._load_instruments_async()
        self._refresh_alert_list()
        if self.sid:
            self._reload_data(keep_view=True)

    def _load_instruments_async(self):
        if self._inst_thread is not None and self._inst_thread.is_alive():
            return
        self._inst_result = "pending"

        def work():
            try:
                self._inst_result = self.app.store.saved_instruments()
            except Exception:
                self._inst_result = None
        self._inst_thread = threading.Thread(target=work, daemon=True, name="ChartInstruments")
        self._inst_thread.start()
        self.parent.after(250, self._poll_instruments)

    def _poll_instruments(self):
        if not self._alive():
            return
        if isinstance(self._inst_result, str) and self._inst_result == "pending":
            self.parent.after(250, self._poll_instruments)
            return
        res = self._inst_result
        if res:
            self.instruments = res
            self.app._chart_instruments = res
            self.symbols = sorted(x["symbol"].upper() for x in res)
            self.sym_map = {x["symbol"].upper(): x for x in res}
            self.symbol_box["values"] = self.symbols[:500]
            self._inst_loaded_at = time.time()
            if not self.sid:
                first_alert = next((r[2] for r in self._alert_list_rows if r[2].upper() in self.sym_map), None)
                inst = self.sym_map.get((first_alert or "").upper()) or (self.instruments[0] if self.instruments else None)
                if inst:
                    self.load_symbol(inst["symbol"])
        elif not self.sid:
            self.ohlc_var.set("No saved daily history yet. Use DOWNLOAD MISSING DATA on the dashboard first.")

    def _tick(self):
        if not self._alive():
            return
        try:
            if self._visible() and self.sid:
                lb = self._live_bar()
                sig = (lb.close, lb.high, lb.low, lb.volume) if lb is not None else None
                if sig != self._live_sig:
                    self._live_sig = sig
                    self._rebuild_series(follow=True)
                    self.schedule_draw()
        except Exception:
            pass
        self.parent.after(1500, self._tick)

    def reload_all(self):
        self._load_instruments_async()
        self._refresh_alert_list()
        if self.sid:
            self._reload_data(keep_view=True)

    # ------------------------------------------------------------------ data
    def load_symbol(self, symbol, keep_view=False):
        symbol = (symbol or "").strip().upper()
        inst = self.sym_map.get(symbol)
        if not inst:
            self.status_var.set(f"'{symbol}' has no saved daily history. Download its data first.")
            return False
        self.symbol, self.sid = inst["symbol"], str(inst["security_id"])
        self.symbol_var.set(self.symbol)
        self.focus_date = None
        self.level_ref = None
        self._reload_data(keep_view=keep_view)
        if self.scope_var.get() == "Selected stock":
            self._refresh_alert_list()
        return True

    def _live_bar(self):
        w = getattr(self.app, "worker", None)
        if not w or not getattr(w, "running", False) or not self.sid:
            return None
        item = w.latest.get(self.sid)
        if not item:
            return None
        lb = item["live"]
        return lb if lb.day == today_ist() else None

    def _reload_data(self, keep_view=False):
        if not self.sid:
            return
        try:
            self.base_bars = self.app.store.get_bars(self.sid)
        except Exception as exc:
            self.status_var.set(f"Could not read saved candles: {exc}")
            return
        self._load_signals()
        self._rebuild_series()
        n = len(self.bars)
        if not keep_view or self.left is None:
            self.n_vis = float(min(max(self.n_vis, self.MIN_VIS), max(n, 1)))
            self.left = self._max_left()
        else:
            self._clamp()
        self.schedule_draw()

    def _load_signals(self):
        self.sig_by_date = {}
        if not self.sid:
            return
        store = self.app.store
        try:
            with store.lock:
                rows = store.conn.execute(
                    "SELECT trading_date,signal_key,signal_name,side,stage,price,buy_reference,stop_reference "
                    "FROM signals WHERE security_id=? ORDER BY trading_date, event_time", (self.sid,)
                ).fetchall()
        except Exception:
            rows = []
        rank = {"LIVE": 0, "HISTORICAL": 1, "CONFIRMED": 2}
        for day, key, name, side, stage, price, buy, sl in rows:
            slot = self.sig_by_date.setdefault(day, {})
            cur = slot.get(key)
            if cur is None or rank.get(stage, 0) >= rank.get(cur["stage"], 0):
                slot[key] = {"key": key, "name": name, "side": side, "stage": stage, "price": price, "buy": buy, "sl": sl}
        if self.level_ref is None:
            for day in sorted(self.sig_by_date, reverse=True):
                for s in self.sig_by_date[day].values():
                    if s["side"] == "BUY" and s["buy"] and s["sl"]:
                        self.level_ref = (day, s["buy"], s["sl"])
                        break
                if self.level_ref:
                    break

    def _rebuild_series(self, follow=False):
        at_right = bool(self.bars) and self.left is not None and self.left >= self._max_left() - 1.5
        bars = list(self.base_bars)
        self.has_live = False
        lb = self._live_bar()
        if lb is not None:
            if bars and bars[-1].day == lb.day:
                bars[-1] = lb
            else:
                bars.append(lb)
            self.has_live = True
        self.bars = bars
        self.dates = [b.day for b in bars]
        self.date_index = {d.isoformat(): i for i, d in enumerate(self.dates)}
        self.O = [b.open for b in bars]
        self.H = [b.high for b in bars]
        self.L = [b.low for b in bars]
        self.Cl = [b.close for b in bars]
        self.V = [b.volume for b in bars]
        self.series = {
            "sma10": compute_sma(self.Cl, 10), "sma50": compute_sma(self.Cl, 50), "sma200": compute_sma(self.Cl, 200),
            "ema9": compute_ema(self.Cl, 9), "ema21": compute_ema(self.Cl, 21),
        }
        self.vavg = compute_sma(self.V, 20)
        ha_c = [(o + h + l + c) / 4.0 for o, h, l, c in zip(self.O, self.H, self.L, self.Cl)]
        ha_o, ha_h, ha_l = [], [], []
        for i in range(len(bars)):
            o = (self.O[0] + self.Cl[0]) / 2.0 if i == 0 else (ha_o[i - 1] + ha_c[i - 1]) / 2.0
            ha_o.append(o)
            ha_h.append(max(self.H[i], o, ha_c[i]))
            ha_l.append(min(self.L[i], o, ha_c[i]))
        self.HA = (ha_o, ha_h, ha_l, ha_c)
        if follow and at_right:
            self.left = self._max_left()
        elif self.left is not None:
            self._clamp()

    # ------------------------------------------------------------- view math
    def _max_left(self):
        n = len(self.bars)
        nv = self.n_vis
        return n - nv + max(3.0, nv * 0.05)

    def _clamp(self):
        n = len(self.bars)
        nv = self.n_vis
        hi = n - nv + max(3.0, nv * 0.05)
        lo = -nv * 0.5
        if self.left is None:
            self.left = hi
        self.left = max(lo, min(hi, self.left))

    def schedule_draw(self):
        if self._draw_pending:
            return
        self._draw_pending = True
        try:
            self.canvas.after_idle(self._draw)
        except Exception:
            self._draw_pending = False

    def set_range(self, bars_count):
        n = len(self.bars)
        if n == 0:
            return
        self.n_vis = float(n if bars_count <= 0 else min(bars_count, n))
        self.n_vis = max(self.n_vis, float(min(self.MIN_VIS, n)))
        self.left = self._max_left()
        self.schedule_draw()

    def fit_view(self):
        self.set_range(126)

    def _go_start(self):
        self.left = -self.n_vis * 0.5
        self.schedule_draw()

    def _go_end(self):
        self.left = self._max_left()
        self.schedule_draw()

    def pan_bars(self, delta):
        if not self.bars:
            return
        self.left = (self.left or 0.0) + delta
        self._clamp()
        self.schedule_draw()

    def zoom(self, factor, anchor_x=None):
        n = len(self.bars)
        if n == 0:
            return
        g = self._geo
        if g and anchor_x is not None and anchor_x > 1.5:       # pixel position (mouse wheel)
            frac = (anchor_x - g["x0"]) / max(1.0, g["x1"] - g["x0"])
        elif anchor_x is not None:                              # fraction 0..1 (buttons / keys)
            frac = anchor_x
        else:
            frac = 0.5
        frac = min(max(frac, 0.0), 1.0)
        new = min(max(self.n_vis * factor, float(min(self.MIN_VIS, n))), float(max(n, 1)))
        if abs(new - self.n_vis) < 1e-9:
            return
        anchor_idx = (self.left or 0.0) + frac * self.n_vis
        self.n_vis = new
        self.left = anchor_idx - frac * new
        self._clamp()
        self.schedule_draw()

    # ---------------------------------------------------------- mouse events
    def _on_wheel(self, e):
        if e.delta == 0:
            return
        self._wheel(1 if e.delta > 0 else -1, e.x, bool(e.state & 0x1))

    def _wheel(self, direction, x, shift):
        if shift:
            self.pan_bars(-direction * max(1, int(self.n_vis // 12)))
        else:
            self.zoom(0.88 if direction > 0 else 1.14, float(x))

    def _on_press(self, e):
        self.canvas.focus_set()
        self._drag = (e.x, self.left or 0.0)
        self.canvas.configure(cursor="fleur")

    def _on_drag(self, e):
        g = self._geo
        if not self._drag or not g:
            return
        x0, left0 = self._drag
        self.left = left0 - (e.x - x0) / g["bw"]
        self._clamp()
        self.schedule_draw()

    def _on_release(self, _e):
        self._drag = None
        self.canvas.configure(cursor="crosshair")

    def _on_leave(self, _e):
        self.canvas.delete("cross")
        self._update_header(None)

    def _on_motion(self, e):
        g = self._geo
        if not g or not self.bars or self._drag:
            return
        if e.x < g["x0"] or e.x > g["x1"] or e.y < g["top"] or e.y > g["bottom_axis"]:
            self.canvas.delete("cross")
            self._update_header(None)
            return
        idx = int(math.floor((e.x - g["x0"]) / g["bw"] + (self.left or 0.0)))
        idx = max(0, min(len(self.bars) - 1, idx))
        self._draw_cross(e.y, idx)

    # -------------------------------------------------------------- symbols
    def _on_symbol_typing(self, e):
        if e.keysym in ("Return", "Up", "Down", "Left", "Right", "Tab", "Escape", "Shift_L", "Shift_R", "Caps_Lock"):
            return
        t = self.symbol_var.get().strip().upper()
        if not t:
            values = self.symbols[:500]
        else:
            starts = [s for s in self.symbols if s.startswith(t)]
            contains = [s for s in self.symbols if t in s and not s.startswith(t)]
            values = (starts + contains)[:300]
        self.symbol_box["values"] = values

    def _on_symbol_enter(self, _e=None):
        t = self.symbol_var.get().strip().upper()
        if not t:
            return
        if t not in self.sym_map:
            match = next((s for s in self.symbols if s.startswith(t)), None)
            if match:
                t = match
        self.load_symbol(t)

    # ------------------------------------------------------------ alerts list
    def schedule_alert_refresh(self):
        if not self._initialized or self._alerts_job is not None:
            return

        def run():
            self._alerts_job = None
            if not self._alive():
                return
            if self._visible():
                self._refresh_alert_list()
                self._load_signals()
                self.schedule_draw()
            else:
                self._alerts_dirty = True
        try:
            self._alerts_job = self.parent.after(700, run)
        except Exception:
            self._alerts_job = None

    def _refresh_alert_list(self):
        if not hasattr(self, "alert_tree"):
            return
        try:
            rows = self.app.store.recent_signals(4000)
        except Exception:
            rows = []
        scope = self.scope_var.get()
        kind = self.type_filter_var.get()
        seen, out = set(), []
        for r in rows:
            if scope == "Selected stock" and r[2] != self.symbol:
                continue
            if kind != "All alerts" and (r[3] or "").casefold() != kind.casefold():
                continue
            key = (r[0], r[2], r[3])
            if key in seen:
                continue
            seen.add(key)
            out.append(r)
            if len(out) >= 1500:
                break
        keep = None
        sel = self.alert_tree.selection()
        if sel and sel[0] in self._alert_rows:
            old = self._alert_rows[sel[0]]
            keep = (old[0], old[2], old[3])
        self._suppress_select = True
        try:
            for item in self.alert_tree.get_children():
                self.alert_tree.delete(item)
            self._alert_rows = {}
            reselect = None
            for n, r in enumerate(out):
                day, _tm, symbol, name, side, stage, price, _vol, _buy, _sl = r
                try:
                    dlabel = date.fromisoformat(day).strftime("%d %b")
                except Exception:
                    dlabel = day
                iid = self.alert_tree.insert(
                    "", "end", values=(dlabel, symbol, name, stage, fmt_price(price)),
                    tags=(side, stage, "even" if n % 2 == 0 else "odd"))
                self._alert_rows[iid] = r
                if keep and (day, symbol, name) == keep:
                    reselect = iid
            if reselect:
                self.alert_tree.selection_set(reselect)
        finally:
            self._suppress_select = False
        self._alert_list_rows = out
        self.alert_count_var.set(f"{len(out)} alerts")

    def _on_alert_select(self, _e=None):
        if self._suppress_select:
            return
        sel = self.alert_tree.selection()
        if not sel:
            return
        row = self._alert_rows.get(sel[0])
        if not row:
            return
        day, _tm, symbol, _name, _side, _stage, _price, _vol, buy, sl = row
        if symbol != self.symbol:
            if not self.load_symbol(symbol, keep_view=True):
                return
        self.focus_date = day
        if buy and sl:
            self.level_ref = (day, buy, sl)
        idx = self.date_index.get(day)
        if idx is not None:
            self.left = idx - self.n_vis / 2.0
            self._clamp()
        self.schedule_draw()

    def step_alert(self, delta):
        items = self.alert_tree.get_children()
        if not items:
            return
        sel = self.alert_tree.selection()
        if sel and sel[0] in items:
            pos = items.index(sel[0]) + delta
        else:
            pos = 0 if delta > 0 else len(items) - 1
        pos = max(0, min(len(items) - 1, pos))
        self.alert_tree.selection_set(items[pos])
        self.alert_tree.focus(items[pos])
        self.alert_tree.see(items[pos])

    # --------------------------------------------------------------- header
    def _update_header(self, idx=None):
        if not self.bars:
            self.title_var.set(self.symbol or "—")
            self.price_var.set("")
            self.change_var.set("")
            self.ind_var.set("")
            return
        i = len(self.bars) - 1 if idx is None else max(0, min(len(self.bars) - 1, idx))
        b = self.bars[i]
        prev = self.bars[i - 1].close if i > 0 else b.open
        chg = b.close - prev
        pct = (chg / prev * 100.0) if prev else 0.0
        up = chg >= 0
        self.title_var.set(self.symbol or "—")
        self.price_var.set(f"₹{b.close:,.2f}")
        self.change_var.set(f"{'▲' if up else '▼'} {chg:+.2f}  ({pct:+.2f}%)")
        self.change_lbl.configure(fg=self.C["green"] if up else self.C["red"])
        live_txt = "   ● LIVE" if (self.has_live and i == len(self.bars) - 1) else ""
        self.ohlc_var.set(
            f"{b.day:%a %d %b %Y}{live_txt}    O {b.open:,.2f}   H {b.high:,.2f}   L {b.low:,.2f}   "
            f"C {b.close:,.2f}    Vol {b.volume:,.0f}")
        parts = []
        for key, label, _col in self.OVERLAYS:
            vals = self.series.get(key) or []
            if i < len(vals) and vals[i] is not None and self.var[key].get():
                parts.append(f"{label} {vals[i]:,.2f}")
        slot = self.sig_by_date.get(b.day.isoformat())
        if slot:
            names = ", ".join(s["name"] for s in sorted(slot.values(), key=lambda s: SIGNAL_ORDER.get(s["key"], 9)))
            parts.append(f"ALERT: {names}")
        self.ind_var.set("    ".join(parts))

    def _save_state(self):
        try:
            self.app._chart_state = {
                "symbol": self.symbol, "sid": self.sid, "n_vis": self.n_vis, "left": self.left,
                "chart_type": self.type_var.get(), **{k: v.get() for k, v in self.var.items()},
            }
        except Exception:
            pass

    # --------------------------------------------------------------- drawing
    def _draw(self):
        self._draw_pending = False
        try:
            if not self.canvas.winfo_exists():
                return
            self._draw_inner()
            self._save_state()
        except Exception as exc:
            if not self._draw_err_logged:
                self._draw_err_logged = True
                self.app.post_log(f"Chart draw issue: {exc}")

    def _draw_inner(self):
        c, F, cv = self.C, self.F, self.canvas
        W, H = cv.winfo_width(), cv.winfo_height()
        if W < 240 or H < 160:
            return
        cv.delete("chart")
        cv.delete("cross")
        n = len(self.bars)
        x0, x1 = 6, W - self.AXIS_W
        top = 8
        bottom_axis = H - self.TIME_H
        show_vol = bool(self.var["volume"].get())
        vol_h = (bottom_axis - top) * 0.20 if show_vol else 0
        price_bottom = bottom_axis - (vol_h + 10 if show_vol else 0)
        vol_top = price_bottom + 10
        if n == 0:
            msg = "Select a stock above, or click an alert on the right." if not self.sid else "No saved candles for this stock."
            cv.create_text(W / 2, H / 2, text=msg, fill=c["muted"], font=F["bold"], tags="chart")
            self._geo = None
            self._update_header(None)
            return
        self._clamp()
        nv = self.n_vis
        left = self.left
        bw = (x1 - x0) / nv
        i0 = max(0, int(math.floor(left)))
        i1 = min(n - 1, int(math.ceil(left + nv)))
        if i1 < i0:
            i0 = i1 = max(0, min(n - 1, i0))
        X = lambda i: x0 + (i - left + 0.5) * bw
        ctype = self.type_var.get()
        PO, PH, PL, PC = self.HA if ctype == "Heikin Ashi" else (self.O, self.H, self.L, self.Cl)

        # visible alert markers decide how much breathing room the price pane needs
        vis_sigs = []
        if self.var["signals"].get():
            for i in range(i0, i1 + 1):
                slot = self.sig_by_date.get(self.dates[i].isoformat())
                if slot:
                    items = sorted(slot.values(), key=lambda s: SIGNAL_ORDER.get(s["key"], 9))
                    buys = [s for s in items if s["side"] == "BUY"]
                    others = [s for s in items if s["side"] != "BUY"]
                    vis_sigs.append((i, buys, others))
        max_buy = max((len(b) for _i, b, _o in vis_sigs), default=0)
        max_oth = max((len(o) for _i, _b, o in vis_sigs), default=0)
        pad_bot = 16 + (26 + 17 * max_buy if max_buy else 0)
        pad_top = 18 + (26 + 17 * max_oth if max_oth else 0)
        avail = price_bottom - top
        if pad_bot + pad_top > avail * 0.55:
            scale = avail * 0.55 / float(pad_bot + pad_top)
            pad_bot, pad_top = pad_bot * scale, pad_top * scale
        ytop = top + pad_top
        ybot = price_bottom - pad_bot

        lo = min(min(self.L[i0:i1 + 1]), min(PL[i0:i1 + 1]))
        hi = max(max(self.H[i0:i1 + 1]), max(PH[i0:i1 + 1]))
        if hi <= lo:
            hi = lo + max(abs(lo) * 0.01, 0.01)
        span = hi - lo
        Y = lambda v: ybot - (v - lo) / span * (ybot - ytop)
        v_top = lo + (ybot - top) / (ybot - ytop) * span
        v_bot = lo - (price_bottom - ybot) / (ybot - ytop) * span

        # ---- pass A: grid, separators
        grid_col = mix_color(c["line"], c["panel"], 0.35)
        if self.var["grid"].get():
            for v in nice_ticks(v_bot, v_top, max(3, int((price_bottom - top) / 52))):
                y = Y(v)
                if top + 4 < y < price_bottom - 2:
                    cv.create_line(x0, y, x1, y, fill=grid_col, tags="chart")
        time_labels = []
        last_x = -1e9
        if nv > 150:
            last_m = None
            for i in range(i0, i1 + 1):
                d = self.dates[i]
                if (d.year, d.month) != last_m:
                    last_m = (d.year, d.month)
                    xx = X(i)
                    if xx - last_x >= 50 and x0 < xx < x1:
                        time_labels.append((xx, d.strftime("%b '%y") if d.month == 1 else d.strftime("%b")))
                        last_x = xx
        else:
            step = max(1, int(math.ceil(80.0 / bw)))
            for i in range((i0 // step) * step, i1 + 1, step):
                if i < i0 or i >= n:
                    continue
                xx = X(i)
                if x0 < xx < x1:
                    time_labels.append((xx, self.dates[i].strftime("%d %b")))
        if self.var["grid"].get():
            for xx, _t in time_labels:
                cv.create_line(xx, top, xx, bottom_axis, fill=grid_col, tags="chart")
        cv.create_line(x0, vol_top - 5 if show_vol else price_bottom, x1, vol_top - 5 if show_vol else price_bottom,
                       fill=c["line"], tags="chart")

        # alert guide lines behind the candles
        for i, buys, others in vis_sigs:
            col = c["green"] if buys else c["cyan"]
            xc = X(i)
            cv.create_line(xc, top, xc, price_bottom, fill=mix_color(col, c["panel"], 0.62), dash=(2, 5), tags="chart")

        # ---- Gap-up candle classification (same 1.5x volume rule as scanner)
        # Gap-up = today's open is above the previous candle's close.
        # High volume = volume >= 20-bar average * configured multiplier (1.5 default).
        # These are visual-only highlights; no text labels are drawn on the chart.
        gapup_colors = {}
        try:
            cfg_obj = getattr(self.app, "cfg", None)
            if isinstance(cfg_obj, dict):
                gap_multiplier = float(cfg_obj.get("volume_multiplier", 1.5) or 1.5)
            else:
                gap_multiplier = float(getattr(cfg_obj, "volume_multiplier", 1.5) or 1.5)
        except Exception:
            gap_multiplier = 1.5
        for i in range(max(1, i0), i1 + 1):
            if self.O[i] > self.Cl[i - 1]:
                avg = self.vavg[i]
                if avg is not None:
                    gapup_colors[i] = "#FFD54F" if self.V[i] >= avg * gap_multiplier else "#339CFF"

        # ---- pass B: volume pane
        maxvol = 1.0
        if show_vol:
            maxvol = max(max(self.V[i0:i1 + 1]), 1.0)
            for i in range(i0, i1 + 1):
                up = self.Cl[i] >= self.O[i]
                col = gapup_colors.get(i, c["green"] if up else c["red"])
                avg = self.vavg[i]
                strong = avg is not None and self.V[i] >= avg * 1.5
                fill = col if (strong or i in gapup_colors) else mix_color(col, c["panel"], 0.5)
                hgt = max(1.0, self.V[i] / maxvol * (vol_h - 4))
                xc = X(i)
                half = max(0.6, bw * 0.36)
                cv.create_rectangle(xc - half, bottom_axis - hgt, xc + half, bottom_axis, fill=fill, outline=fill, tags="chart")
            pts = []
            for i in range(i0, i1 + 1):
                if self.vavg[i] is not None:
                    pts += [X(i), bottom_axis - min(self.vavg[i] / maxvol, 1.0) * (vol_h - 4)]
            if len(pts) >= 4:
                cv.create_line(*pts, fill=c["amber"], width=1, tags="chart")
            cv.create_text(x1 + 8, vol_top + 6, text=f"Vol {compact_number(maxvol)}", fill=c["muted"],
                           font=F["small"], anchor="w", tags="chart")

        # ---- pass C: price series
        up_c, dn_c = c["green"], c["red"]
        if ctype in ("Line", "Area"):
            pts = []
            for i in range(i0, i1 + 1):
                pts += [X(i), Y(PC[i])]
            if len(pts) >= 4:
                if ctype == "Area":
                    poly = [pts[0], price_bottom] + pts + [pts[-2], price_bottom]
                    cv.create_polygon(*poly, fill=mix_color(c["blue"], c["panel"], 0.78), outline="", tags="chart")
                cv.create_line(*pts, fill=c["blue"], width=2, tags="chart")
        else:
            thin = bw < 3.0
            half = max(1.0, bw * 0.36)
            for i in range(i0, i1 + 1):
                xc = X(i)
                o, h, l, cl = PO[i], PH[i], PL[i], PC[i]
                col = gapup_colors.get(i, up_c if cl >= o else dn_c)
                yh, yl, yo, yc = Y(h), Y(l), Y(o), Y(cl)
                if thin:
                    cv.create_line(xc, yh, xc, yl, fill=col, tags="chart")
                    continue
                if ctype == "OHLC bars":
                    cv.create_line(xc, yh, xc, yl, fill=col, width=1, tags="chart")
                    cv.create_line(xc - half, yo, xc, yo, fill=col, tags="chart")
                    cv.create_line(xc, yc, xc + half, yc, fill=col, tags="chart")
                    continue
                cv.create_line(xc, yh, xc, yl, fill=col, width=1, tags="chart")
                tb, bb = min(yo, yc), max(yo, yc)
                if bb - tb < 1:
                    bb = tb + 1
                hollow = ctype == "Hollow candles" and cl >= o and i not in gapup_colors
                cv.create_rectangle(xc - half, tb, xc + half, bb, fill=c["panel"] if hollow else col, outline=col, tags="chart")

        # ---- overlays (SMA / EMA)
        legend_x = x0 + 10
        for key, label, ckey in self.OVERLAYS:
            if not self.var[key].get():
                continue
            vals = self.series.get(key) or []
            pts = []
            for i in range(i0, i1 + 1):
                v = vals[i]
                if v is not None:
                    pts += [X(i), Y(v)]
            if len(pts) >= 4:
                cv.create_line(*pts, fill=c[ckey], width=1.6, tags="chart")
            cv.create_text(legend_x, top + 9, text=f"● {label}", fill=c[ckey], font=F["small_b"], anchor="w", tags="chart")
            legend_x += 78

        # ---- focus highlight + alert markers + trade levels
        if self.focus_date:
            fi = self.date_index.get(self.focus_date)
            if fi is not None and i0 <= fi <= i1:
                xc = X(fi)
                cv.create_rectangle(xc - bw / 2, Y(self.H[fi]) - 5, xc + bw / 2, Y(self.L[fi]) + 5,
                                    outline=c["amber"], width=2, tags="chart")
        fnt = F["small_b"]
        for i, buys, others in vis_sigs:
            xc = X(i)
            if buys:
                live_only = all(s["stage"] == "LIVE" for s in buys)
                col = c["amber"] if live_only else c["green"]
                ty = Y(self.L[i]) + 8
                cv.create_polygon(xc, ty, xc - 7, ty + 13, xc + 7, ty + 13, fill=col, outline=col, tags="chart")
                ly = ty + 17
                for s in buys:
                    text = SIGNAL_LABELS.get(s["key"], s["name"])
                    tw = fnt.measure(text)
                    cx = min(max(xc, x0 + tw / 2 + 7), x1 - tw / 2 - 7)
                    cv.create_rectangle(cx - tw / 2 - 5, ly, cx + tw / 2 + 5, ly + 15, fill=c["card"], outline=col, tags="chart")
                    cv.create_text(cx, ly + 8, text=text, fill=col, font=fnt, tags="chart")
                    ly += 17
            if others:
                col = c["cyan"]
                ty = Y(self.H[i]) - 8
                cv.create_polygon(xc, ty - 7, xc + 7, ty, xc, ty + 7, xc - 7, ty, fill=col, outline=col, tags="chart")
                ly = ty - 24
                for s in others:
                    text = SIGNAL_LABELS.get(s["key"], s["name"])
                    tw = fnt.measure(text)
                    cx = min(max(xc, x0 + tw / 2 + 7), x1 - tw / 2 - 7)
                    cv.create_rectangle(cx - tw / 2 - 5, ly, cx + tw / 2 + 5, ly + 15, fill=c["card"], outline=col, tags="chart")
                    cv.create_text(cx, ly + 8, text=text, fill=col, font=fnt, tags="chart")
                    ly -= 17

        if self.var["levels"].get() and self.level_ref:
            day, buy, sl = self.level_ref
            li = self.date_index.get(day)
            if li is not None:
                xs = max(x0, X(li))
                for val, col, text in ((buy, c["green"], "BUY REF"), (sl, c["red"], "STOP REF")):
                    if not val:
                        continue
                    y = Y(float(val))
                    if top + 6 < y < price_bottom - 4:
                        cv.create_line(xs, y, x1, y, fill=col, dash=(6, 4), width=1, tags="chart")
                        cv.create_text(x1 - 8, y - 8, text=f"{text} {float(val):,.2f}", fill=col, font=F["small_b"], anchor="e", tags="chart")

        # ---- axes
        cv.create_line(x1, top, x1, bottom_axis, fill=c["line"], tags="chart")
        cv.create_line(x0, bottom_axis, W, bottom_axis, fill=c["line"], tags="chart")
        for v in nice_ticks(v_bot, v_top, max(3, int((price_bottom - top) / 52))):
            y = Y(v)
            if top + 4 < y < price_bottom - 2:
                cv.create_text(x1 + 8, y, text=f"{v:,.2f}", fill=c["muted"], font=F["small"], anchor="w", tags="chart")
        for xx, t in time_labels:
            cv.create_text(xx, bottom_axis + 13, text=t, fill=c["muted"], font=F["small"], tags="chart")

        # last price tag
        last = self.Cl[-1]
        y = Y(last)
        if top + 4 < y < price_bottom - 2:
            col = up_c if last >= (self.Cl[-2] if n > 1 else self.O[-1]) else dn_c
            cv.create_line(x0, y, x1, y, fill=col, dash=(2, 3), tags="chart")
            cv.create_rectangle(x1 + 1, y - 9, W - 2, y + 9, fill=col, outline=col, tags="chart")
            cv.create_text(x1 + 8, y, text=f"{last:,.2f}", fill="#ffffff", font=F["small_b"], anchor="w", tags="chart")
        if self.has_live:
            cv.create_text(x1 - 10, top + 9, text="● LIVE", fill=c["amber"], font=F["small_b"], anchor="e", tags="chart")

        self._geo = {
            "x0": x0, "x1": x1, "top": top, "bw": bw, "lo": lo, "hi": hi, "ytop": ytop, "ybot": ybot,
            "price_bottom": price_bottom, "vol_top": vol_top, "vol_h": vol_h, "bottom_axis": bottom_axis, "maxvol": maxvol,
        }
        sig_count = sum(len(v) for v in self.sig_by_date.values())
        self.status_var.set(
            f"{n} daily bars  •  showing {i1 - i0 + 1}  •  {sig_count} alerts on this stock  •  "
            "wheel = zoom  •  drag = pan  •  Shift+wheel / ← → = scroll  •  double-click = fit")
        self._update_header(None)

    def _draw_cross(self, y, idx):
        g, cv, c = self._geo, self.canvas, self.C
        cv.delete("cross")
        xc = g["x0"] + (idx - self.left + 0.5) * g["bw"]
        cv.create_line(xc, g["top"], xc, g["bottom_axis"], fill=c["muted"], dash=(3, 3), tags="cross")
        cv.create_line(g["x0"], y, g["x1"], y, fill=c["muted"], dash=(3, 3), tags="cross")
        label = ""
        if y <= g["price_bottom"]:
            v = g["lo"] + (g["ybot"] - y) / (g["ybot"] - g["ytop"]) * (g["hi"] - g["lo"])
            label = f"{v:,.2f}"
        elif g["vol_h"] and y >= g["vol_top"]:
            v = (g["bottom_axis"] - y) / g["vol_h"] * g["maxvol"]
            label = compact_number(max(v, 0))
        if label:
            cv.create_rectangle(g["x1"] + 1, y - 9, g["x1"] + self.AXIS_W - 2, y + 9, fill=c["head"], outline=c["head"], tags="cross")
            cv.create_text(g["x1"] + 8, y, text=label, fill=c["fg"], font=self.F["small_b"], anchor="w", tags="cross")
        text = self.dates[idx].strftime("%d %b %Y")
        tw = self.F["small_b"].measure(text)
        cx = min(max(xc, g["x0"] + tw / 2 + 6), g["x1"] - tw / 2 - 6)
        cv.create_rectangle(cx - tw / 2 - 6, g["bottom_axis"] + 2, cx + tw / 2 + 6, g["bottom_axis"] + 22, fill=c["head"], outline=c["head"], tags="cross")
        cv.create_text(cx, g["bottom_axis"] + 12, text=text, fill=c["fg"], font=self.F["small_b"], tags="cross")
        self._update_header(idx)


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
        self.autotrader = None
        self.live_iids = {}
        self.live_counts = {"stocks": 0, "buy": 0, "cross": 0}
        self.setting_vars = {}
        self.credential_vars = {}
        self._history_only_running = False
        self.auto_trade_enabled_var = None
        self.auto_trade_seen = set()
        self.auto_trade_setting_vars = {}
        self.auto_trade_tree = None
        self.paper_trade_enabled_var = None
        self.paper_trade_setting_vars = {}
        self.paper_trade_tree = None
        self.paper_trade_seen = set()
        self.paper_trade_skip_logged = set()
        self._init_fonts()
        self._init_style()
        self._build()
        self._apply_theme()
        self.root.title("MAYANK PREMIUM STOCK SCREENER | DHAN DATA + AUTOTRADER ORDERS")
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
        self.auto_trading_tab = ttk.Frame(self.notebook)
        self.paper_trading_tab = ttk.Frame(self.notebook)
        self.chart_tab = ttk.Frame(self.notebook)
        self.notebook.add(self.dashboard_tab, text="  LIVE DASHBOARD  ")
        self.notebook.add(self.signals_tab, text="  ALERT LIST  ")
        self.notebook.add(self.archive_tab, text="  ALERT HISTORY  ")
        self.notebook.add(self.settings_tab, text="  SETTINGS  ")
        self.notebook.add(self.logs_tab, text="  ACTIVITY LOG  ")
        self.notebook.add(self.auto_trading_tab, text="  AUTO TRADING  ")
        self.notebook.add(self.paper_trading_tab, text="  PAPER TRADING  ")
        self.notebook.add(self.chart_tab, text="  CHART  ")

        self._build_dashboard()
        self._build_signals()
        self._build_archive()
        self._build_settings()
        self._build_logs()
        self._build_auto_trading()
        self._build_paper_trading()
        self.chart = ChartTab(self, self.chart_tab)

    def _open_chart_from_signal_row(self, _event=None):
        selected = self.signal_tree.selection() if self.signal_tree else ()
        if not selected: return
        values = self.signal_tree.item(selected[0], "values")
        if len(values) > 2 and values[2]: self.open_chart_for_symbol(str(values[2]))

    def _open_chart_from_paper_row(self, _event=None):
        selected = self.paper_trade_tree.selection() if self.paper_trade_tree else ()
        if not selected: return
        values = self.paper_trade_tree.item(selected[0], "values")
        if len(values) > 1 and values[1]: self.open_chart_for_symbol(str(values[1]))

    def _build_chart(self):
        tab = self.chart_tab
        toolbar = ttk.Frame(tab); toolbar.pack(fill="x", padx=12, pady=10)
        ttk.Label(toolbar, text="Stock:", style="Panel.TLabel").pack(side="left", padx=(0,5))
        self.chart_symbol_var = tk.StringVar()
        self.chart_symbol_box = ttk.Combobox(toolbar, textvariable=self.chart_symbol_var, width=22, state="normal")
        self.chart_symbol_box.pack(side="left", padx=5)
        ttk.Label(toolbar, text="Timeframe:", style="Panel.TLabel").pack(side="left", padx=(12,5))
        self.chart_interval_var = tk.StringVar(value="5")
        self.chart_interval_box = ttk.Combobox(toolbar, textvariable=self.chart_interval_var, values=("1","5","15","25","60"), width=7, state="readonly")
        self.chart_interval_box.pack(side="left", padx=5)
        ttk.Label(toolbar, text="minutes", style="Panel.TLabel").pack(side="left")
        ttk.Button(toolbar, text="LOAD CHART", style="Blue.TButton", command=self.load_chart).pack(side="left", padx=12)
        ttk.Button(toolbar, text="REFRESH", style="Grey.TButton", command=self.load_chart).pack(side="left", padx=4)
        ttk.Button(toolbar, text="OPEN FAST TRADINGVIEW CHART", style="Green.TButton",
                   command=self.open_lightweight_chart).pack(side="left", padx=8)
        self.chart_status_var = tk.StringVar(value="Connect Dhan market data, select a stock and load intraday candles.")
        ttk.Label(tab, textvariable=self.chart_status_var, style="Panel.TLabel", wraplength=1500).pack(anchor="w", padx=15, pady=(0,5))
        self.chart_canvas = tk.Canvas(tab, bg="#101827", highlightthickness=1, highlightbackground="#34445c")
        self.chart_canvas.pack(fill="both", expand=True, padx=12, pady=(0,12))
        self.chart_canvas.bind("<Configure>", lambda _e: self._draw_chart())
        self.chart_rows = []; self.chart_symbol_map = {}; self.chart_signals = []

    def _refresh_chart_symbols(self):
        if not hasattr(self, "chart_symbol_box"): return
        instruments = self.worker.instruments if self.worker else []
        self.chart_symbol_map = {str(x["symbol"]): x for x in instruments}
        values = sorted(self.chart_symbol_map)
        self.chart_symbol_box["values"] = values
        if values and not self.chart_symbol_var.get(): self.chart_symbol_var.set(values[0])

    def load_chart(self):
        if not self.broker or not self.worker or not self.worker.running:
            messagebox.showwarning("Chart", "Start the Dhan market-data scanner/login first.", parent=self.root); return
        self._refresh_chart_symbols()
        symbol = self.chart_symbol_var.get().strip(); instrument = self.chart_symbol_map.get(symbol)
        if not instrument:
            messagebox.showwarning("Chart", "Select a stock from the loaded NSE instrument list.", parent=self.root); return
        interval = self.chart_interval_var.get()
        self.chart_status_var.set(f"Loading {symbol} {interval}-minute candles from Dhan...")
        self.chart_rows = []; self._draw_chart()
        def job():
            try:
                end = now_ist(); start = end - timedelta(days=5)
                rows = self.broker.historical_intraday(instrument["security_id"], start, end, interval)
                self.root.after(0, lambda r=rows, sym=symbol, tf=interval: self._chart_loaded(sym, tf, r))
            except Exception as exc:
                self.root.after(0, lambda err=str(exc): self.chart_status_var.set(f"Chart load failed: {err}"))
        threading.Thread(target=job, daemon=True, name="DhanChartLoad").start()

    def _chart_loaded(self, symbol, interval, rows):
        self.chart_rows = rows
        if rows:
            first_day = rows[0]["time"].date().isoformat()
            last_day = rows[-1]["time"].date().isoformat()
            self.chart_signals = self.store.chart_signals_for_symbol(symbol, first_day, last_day)
        else:
            self.chart_signals = []
        self.chart_status_var.set(
            f"{symbol} | {interval}-minute | {len(rows)} candles | "
            f"{len(self.chart_signals)} saved scanner signals | Dhan market data"
        )
        self._draw_chart()


    def open_lightweight_chart(self):
        """Open loaded candles in a separate fast Lightweight Charts window."""
        rows = getattr(self, "chart_rows", [])
        if not rows:
            messagebox.showwarning("Fast chart", "First select a stock and click LOAD CHART.", parent=self.root)
            return
        try:
            import json
            import subprocess
            import tempfile

            payload = {
                "symbol": self.chart_symbol_var.get().strip(),
                "timeframe": self.chart_interval_var.get().strip(),
                "candles": [
                    {
                        "time": r["time"].strftime("%Y-%m-%d %H:%M:%S") if hasattr(r["time"], "strftime") else str(r["time"]),
                        "open": float(r["open"]), "high": float(r["high"]),
                        "low": float(r["low"]), "close": float(r["close"]),
                        "volume": float(r.get("volume", 0) or 0),
                    } for r in rows
                ],
                "signals": [
                    {
                        "event_time": str(x[0]), "signal_name": str(x[1]),
                        "side": str(x[2]), "stage": str(x[3]),
                        "price": float(x[4]) if x[4] is not None else None,
                        "buy_reference": float(x[5]) if x[5] is not None else None,
                        "stop_reference": float(x[6]) if x[6] is not None else None,
                    } for x in getattr(self, "chart_signals", [])
                ],
            }
            helper_path = APP_DIR / "mayank_lightweight_chart_viewer.py"
            helper_source = 'import json, sys\nfrom pathlib import Path\nimport pandas as pd\nfrom lightweight_charts import Chart\n\ndef main():\n    payload_path = Path(sys.argv[1])\n    payload = json.loads(payload_path.read_text(encoding="utf-8"))\n    df = pd.DataFrame(payload.get("candles", []))\n    if df.empty:\n        raise RuntimeError("No candle data was supplied.")\n    df["time"] = pd.to_datetime(df["time"])\n    df = df.sort_values("time").drop_duplicates("time")\n    chart = Chart(toolbox=True, width=1500, height=850)\n    chart.layout(background_color="#101827", text_color="#d9e2f2",\n                 font_size=12, font_family="Arial")\n    chart.grid(vert_color="#26364c", horz_color="#26364c", enabled=True)\n    chart.candle_style(up_color="#20c997", down_color="#ff5c70",\n                       border_up_color="#20c997", border_down_color="#ff5c70",\n                       wick_up_color="#20c997", wick_down_color="#ff5c70")\n    chart.watermark(f"{payload.get(\'symbol\', \'STOCK\')} | {payload.get(\'timeframe\', \'\')}",\n                    color="rgba(220,230,245,0.18)")\n    chart.set(df[["time", "open", "high", "low", "close", "volume"]])\n    ema20 = df["close"].ewm(span=20, adjust=False).mean()\n    ema50 = df["close"].ewm(span=50, adjust=False).mean()\n    line20 = chart.create_line("EMA 20", color="#f5b942", width=2)\n    line20.set(pd.DataFrame({"time": df["time"], "EMA 20": ema20}))\n    line50 = chart.create_line("EMA 50", color="#55a7ff", width=2)\n    line50.set(pd.DataFrame({"time": df["time"], "EMA 50": ema50}))\n    if str(payload.get("timeframe")) != "Daily":\n        typical = (df["high"] + df["low"] + df["close"]) / 3.0\n        session = df["time"].dt.date\n        cum_pv = (typical * df["volume"]).groupby(session).cumsum()\n        cum_vol = df["volume"].groupby(session).cumsum()\n        vwap = cum_pv / cum_vol.where(cum_vol != 0)\n        vwap_line = chart.create_line("VWAP", color="#b58cff", width=2)\n        vwap_line.set(pd.DataFrame({"time": df["time"], "VWAP": vwap}).dropna())\n    for signal in payload.get("signals", []):\n        try:\n            stamp = pd.to_datetime(signal["event_time"])\n            idx = (df["time"] - stamp).abs().idxmin()\n            is_buy = str(signal.get("side", "")).upper() == "BUY"\n            chart.marker(time=df.loc[idx, "time"],\n                         position="below" if is_buy else "above",\n                         shape="arrow_up" if is_buy else "arrow_down",\n                         color="#20c997" if is_buy else "#ff5c70",\n                         text=str(signal.get("signal_name", "SIGNAL"))[:28])\n        except Exception:\n            continue\n    chart.show(block=True)\n\nif __name__ == "__main__":\n    main()\n'
            helper_path.write_text(helper_source, encoding="utf-8")
            with tempfile.NamedTemporaryFile(mode="w", suffix=".json", prefix="mayank_chart_",
                                             encoding="utf-8", delete=False) as handle:
                json.dump(payload, handle, default=str)
                payload_path = handle.name
            subprocess.Popen([sys.executable, str(helper_path), payload_path], cwd=str(APP_DIR))
            self.post_log(f"Opened fast Lightweight Charts window for {payload['symbol']} ({payload['timeframe']}).")
        except Exception as exc:
            messagebox.showerror(
                "Fast chart",
                f"Could not open Lightweight Charts.\\n{exc}\\n\\nInstall with:\\npython -m pip install lightweight-charts",
                parent=self.root
            )

    def _draw_chart(self):
        canvas = getattr(self, "chart_canvas", None)
        if canvas is None: return
        canvas.delete("all"); w=max(canvas.winfo_width(),500); h=max(canvas.winfo_height(),350)
        bg="#101827"; fg="#d9e2f2"; grid="#29384d"; green="#20c997"; red="#ff5c70"; canvas.configure(bg=bg)
        rows=getattr(self,"chart_rows",[])
        if not rows:
            canvas.create_text(w/2,h/2,text="Select a stock and click LOAD CHART",fill=fg,font=("Helvetica",14,"bold")); return
        left,right,top,bottom=65,w-20,25,h-55; vol_h=max(55,int((bottom-top)*0.19)); price_bottom=bottom-vol_h-18
        highs=[r["high"] for r in rows]; lows=[r["low"] for r in rows]; pmax=max(highs); pmin=min(lows); span=max(pmax-pmin,0.01); pmax+=span*.06; pmin-=span*.06; span=pmax-pmin
        def yp(v): return top+(pmax-v)/span*(price_bottom-top)
        n=len(rows); step=(right-left)/max(n,1); cw=max(2,min(10,step*.62))
        for k in range(5):
            yy=top+(price_bottom-top)*k/4; price=pmax-(pmax-pmin)*k/4
            canvas.create_line(left,yy,right,yy,fill=grid); canvas.create_text(left-8,yy,text=f"{price:.2f}",fill=fg,anchor="e",font=("Helvetica",8))
        closes=[r["close"] for r in rows]
        for length,color in ((20,"#f6c85f"),(50,"#55b8ff")):
            alpha=2/(length+1); vals=[]; cur=None
            for v in closes: cur=v if cur is None else alpha*v+(1-alpha)*cur; vals.append(cur)
            pts=[]
            for i,v in enumerate(vals): pts.extend((left+(i+.5)*step,yp(v)))
            if len(pts)>=4: canvas.create_line(*pts,fill=color,width=2,smooth=True)
        # Session VWAP (resets at each trading date).
        vwap_pts=[]; cum_pv=0.0; cum_vol=0.0; active_day=None
        for i,r in enumerate(rows):
            day=r["time"].date()
            if day != active_day: cum_pv=0.0; cum_vol=0.0; active_day=day
            vol=max(r["volume"],0.0); typical=(r["high"]+r["low"]+r["close"])/3.0
            cum_pv += typical*vol; cum_vol += vol
            if cum_vol>0: vwap_pts.extend((left+(i+.5)*step,yp(cum_pv/cum_vol)))
        if len(vwap_pts)>=4: canvas.create_line(*vwap_pts,fill="#d18cff",width=2,smooth=True)
        # Overlay today's saved paper-trade reference, entry, stop and target levels.
        try:
            chosen=self.chart_symbol_var.get().strip()
            for trade in self.store.paper_trades_for_date(today_ist().isoformat()):
                _tm,sym,_signal,_status,_qty,trigger,entry,stop,target,*_rest=trade
                if str(sym).upper()!=chosen.upper(): continue
                for label,value,color in (("BUY REF",trigger,"#ffffff"),("ENTRY",entry,"#42d4f5"),("STOP",stop,"#ff5c70"),("TARGET",target,"#20c997")):
                    if value is None: continue
                    yy=yp(float(value))
                    canvas.create_line(left,yy,right,yy,fill=color,width=1,dash=(5,3))
                    canvas.create_text(right-2,yy-8,text=f"{label} {float(value):.2f}",fill=color,anchor="e",font=("Helvetica",8,"bold"))
        except Exception:
            pass
        vmax=max([r["volume"] for r in rows]+[1])
        for i,r in enumerate(rows):
            x=left+(i+.5)*step; yo=yp(r["open"]); yc=yp(r["close"]); color=green if r["close"]>=r["open"] else red
            canvas.create_line(x,yp(r["high"]),x,yp(r["low"]),fill=color,width=1)
            canvas.create_rectangle(x-cw/2,min(yo,yc),x+cw/2,max(yo,yc)+1,fill=color,outline=color)
            vy=bottom-(r["volume"]/vmax)*vol_h; canvas.create_rectangle(x-cw/2,vy,x+cw/2,bottom,fill="#1d755f" if color==green else "#873c4b",outline="")
        # Plot the screener's own saved BUY/CROSS signals on the nearest candle.
        # The marker is based on the signal's recorded price/time, not inferred candle patterns.
        signal_markers = []
        for sig in getattr(self, "chart_signals", []):
            event_time, signal_name, side, stage, signal_price, buy_ref, stop_ref = sig
            try:
                stamp = datetime.strptime(event_time, "%Y-%m-%d %H:%M:%S").replace(tzinfo=IST)
                idx = min(range(n), key=lambda j: abs((rows[j]["time"] - stamp).total_seconds()))
                # Only draw when the recorded signal is reasonably close to the candle time.
                if abs((rows[idx]["time"] - stamp).total_seconds()) > max(3600, int(self.chart_interval_var.get()) * 60 * 3):
                    continue
                signal_markers.append((idx, signal_name, side, stage, signal_price, buy_ref, stop_ref))
            except Exception:
                continue
        for idx, signal_name, side, stage, signal_price, buy_ref, stop_ref in signal_markers:
            r = rows[idx]
            x = left + (idx + .5) * step
            marker_color = "#20c997" if str(side).upper() == "BUY" else "#55b8ff"
            if str(side).upper() == "BUY":
                y = min(price_bottom - 8, yp(r["low"]) + 14)
                canvas.create_polygon(x, y-10, x-7, y+2, x+7, y+2, fill=marker_color, outline=marker_color)
                marker_text = "BUY"
            else:
                y = max(top + 12, yp(r["high"]) - 14)
                canvas.create_polygon(x, y+10, x-7, y-2, x+7, y-2, fill=marker_color, outline=marker_color)
                marker_text = str(side).upper()
            canvas.create_text(x, y-14 if str(side).upper()=="BUY" else y+14,
                text=f"{marker_text} {signal_name} [{stage}]", fill=marker_color,
                anchor="s" if str(side).upper()=="BUY" else "n", font=("Helvetica",7,"bold"))
        # Latest saved scanner levels are drawn as dashed horizontal guides.
        if signal_markers:
            latest = signal_markers[-1]
            for label, value, color in (("SIGNAL PRICE", latest[4], "#20c997"),
                                        ("SCANNER BUY REF", latest[5], "#f6c85f"),
                                        ("SCANNER STOP", latest[6], "#ff5c70")):
                if value is None:
                    continue
                yy = yp(float(value))
                canvas.create_line(left, yy, right, yy, fill=color, width=1, dash=(2,4))
                canvas.create_text(right-2, yy-8, text=f"{label} {float(value):.2f}",
                    fill=color, anchor="e", font=("Helvetica",8,"bold"))
        for i in range(0,n,max(1,n//6)):
            canvas.create_text(left+(i+.5)*step,bottom+15,text=rows[i]["time"].strftime("%d %H:%M"),fill=fg,font=("Helvetica",8))
        canvas.create_text(left,10,text="PRICE | EMA 20 | EMA 50 | VWAP | SCREENER SIGNALS (BUY/CROSS) | PAPER LEVELS | VOLUME",fill=fg,anchor="w",font=("Helvetica",9,"bold"))

    def _card(self, parent, title, value, accent, subtitle=""):
        c = self.C
        frame = tk.Frame(parent, bg=c["card"], highlightbackground=accent, highlightthickness=2)
        tk.Label(frame, text=title, bg=c["card"], fg=c["muted"], font=self.F["small_b"]).pack(anchor="w", padx=12, pady=(9, 0))
        value_label = tk.Label(frame, text=value, bg=c["card"], fg=c["fg"], font=self.F["huge"])
        value_label.pack(anchor="w", padx=12)
        sub_label = tk.Label(frame, text=subtitle, bg=c["card"], fg=c["muted"], font=self.F["small"])
        sub_label.pack(anchor="w", padx=12, pady=(0, 9))
        return frame, value_label, sub_label

    def _build_auto_trading(self):
        tab = self.auto_trading_tab
        intro = ttk.LabelFrame(tab, text=" GAPUP HIGH + LOW VOLUME — AUTOTRADER LIVE EXECUTION ")
        intro.pack(fill="x", padx=14, pady=12)
        ttk.Label(
            intro,
            text=("Both LIVE GapUp HIGH VOLUME BUY and GapUp LOW VOLUME BUY signals are eligible. "
                  "Entry is an AutoTrader STOP_LOSS LIMIT: trigger at previous candle HIGH (BUY Reference), "
                  "then place the limit price above it. AutoTrader AT_BO attaches target and stop distances. "
                  "Share quantity is auto-sized from your capital and selected 2% risk basis. "
                  "Skip if current stock price is outside your price band or stop distance exceeds 3%."),
            wraplength=1180, style="Panel.TLabel"
        ).grid(row=0, column=0, columnspan=6, sticky="w", padx=12, pady=10)

        self.auto_trade_enabled_var = tk.BooleanVar(value=False)
        ttk.Checkbutton(
            intro, text="ARM LIVE AUTO BUY (session only)",
            variable=self.auto_trade_enabled_var, command=self._toggle_auto_trade
        ).grid(row=1, column=0, sticky="w", padx=12, pady=8)

        self.auto_trade_setting_vars = {}
        fields = (
            ("auto_trade_target_percent", "Target (%) — 3 to 5", str(self.cfg.get("auto_trade_target_percent", 3.0)), 1, 3),
            ("auto_trade_min_price", "Minimum stock price (₹)", str(self.cfg.get("auto_trade_min_price", 50.0)), 2, 0),
            ("auto_trade_max_price", "Maximum stock price (₹)", str(self.cfg.get("auto_trade_max_price", 200.0)), 2, 2),
            ("auto_trade_entry_buffer", "Entry limit buffer (₹)", str(self.cfg.get("auto_trade_entry_buffer", 0.05)), 2, 4),
        )
        for key, label, value, row, col in fields:
            ttk.Label(intro, text=label, style="Panel.TLabel").grid(row=row, column=col, sticky="e", padx=(10, 4), pady=5)
            var = tk.StringVar(value=value)
            ttk.Entry(intro, textvariable=var, width=10).grid(row=row, column=col + 1, sticky="w", padx=(0, 10), pady=5)
            self.auto_trade_setting_vars[key] = var

        risk_fields = (
            ("auto_trade_capital", "Total capital ₹", str(self.cfg.get("auto_trade_capital", 50000)), 3, 0),
            ("auto_trade_max_trades", "Max trades/day", str(self.cfg.get("auto_trade_max_trades", 5)), 3, 2),
            ("auto_trade_risk_percent", "Risk %", str(self.cfg.get("auto_trade_risk_percent", 2.0)), 4, 0),
        )
        for key, label, value, row, col in risk_fields:
            ttk.Label(intro, text=label, style="Panel.TLabel").grid(row=row, column=col, sticky="e", padx=(10,4), pady=5)
            var=tk.StringVar(value=value); ttk.Entry(intro,textvariable=var,width=10).grid(row=row,column=col+1,sticky="w",padx=(0,10),pady=5)
            self.auto_trade_setting_vars[key]=var
        ttk.Label(intro,text="Risk basis",style="Panel.TLabel").grid(row=4,column=2,sticky="e",padx=(10,4),pady=5)
        basis=tk.StringVar(value=str(self.cfg.get("auto_trade_risk_basis","Per-trade allocation")))
        ttk.Combobox(intro,textvariable=basis,values=("Per-trade allocation","Total capital"),state="readonly",width=22).grid(row=4,column=3,columnspan=2,sticky="w",padx=4)
        self.auto_trade_setting_vars["auto_trade_risk_basis"]=basis
        ttk.Label(intro,text="Quantity is calculated automatically from entry-to-stop risk and capital allocation.",style="Muted.TLabel").grid(row=5,column=0,columnspan=6,sticky="w",padx=12,pady=4)
        ttk.Label(intro, text="AutoTrader account", style="Panel.TLabel").grid(row=6, column=0, sticky="e", padx=10, pady=5)
        account_var = tk.StringVar(value=str(self.cfg.get("autotrader_account", "dm3966")))
        ttk.Entry(intro, textvariable=account_var, width=18).grid(row=6, column=1, sticky="w", padx=4, pady=5)
        self.auto_trade_setting_vars["autotrader_account"] = account_var
        ttk.Label(intro, text="AutoTrader API key", style="Panel.TLabel").grid(row=6, column=2, sticky="e", padx=10, pady=5)
        api_var = tk.StringVar(value=str(self.cfg.get("autotrader_api_key", os.environ.get("AUTOTRADER_API_KEY", ""))))
        ttk.Entry(intro, textvariable=api_var, width=30, show="•").grid(row=6, column=3, columnspan=2, sticky="w", padx=4, pady=5)
        self.auto_trade_setting_vars["autotrader_api_key"] = api_var
        ttk.Button(intro, text="SAVE TRADE SETTINGS", style="Blue.TButton", command=self.save_auto_trade_settings).grid(row=7, column=0, padx=8, pady=6, sticky="w")
        ttk.Button(intro, text="REFRESH ORDERS", style="Grey.TButton", command=self.refresh_auto_trades).grid(row=7, column=1, padx=8, pady=6, sticky="w")

        warning = ttk.LabelFrame(tab, text=" ORDER EXECUTION & RISK FILTERS ")
        warning.pack(fill="x", padx=14, pady=(0, 10))
        ttk.Label(
            warning,
            text=("Entry trigger = previous candle HIGH (BUY Reference); AutoTrader STOP_LOSS LIMIT price = trigger + buffer. "
                  "Orders route through Stocks Developer AutoTrader to the broker account nickname above. "
                  "AT_BO target/stop are RUPEE DISTANCES from actual fill and are monitored by AutoTrader Web; AT_BO is INTRADAY only. "
                  "Current LTP must be within your min/max stock-price band; stop-distance filter must be ≤ 3%. "
                  "Historical/offline alerts never place orders. Dhan is used only for market data."),
            wraplength=1180, style="Muted.TLabel"
        ).pack(anchor="w", padx=12, pady=9)

        cols = ("time", "symbol", "order_id", "status", "qty", "entry", "stop", "target", "details")
        self.auto_trade_tree = ttk.Treeview(tab, columns=cols, show="headings", height=16)
        labels = ("TIME", "SYMBOL", "AUTOTRADER ORDER ID", "STATUS", "QTY", "BUY TRIGGER", "STOP REF", "TARGET", "DETAILS")
        widths = (150, 110, 160, 110, 60, 100, 95, 95, 360)
        for col, label, width in zip(cols, labels, widths):
            self.auto_trade_tree.heading(col, text=label)
            self.auto_trade_tree.column(col, width=width, anchor="center")
        self.auto_trade_tree.pack(fill="both", expand=True, padx=14, pady=(0, 12))
        self.trees.append(self.auto_trade_tree)
        self.refresh_auto_trades()

    def _build_paper_trading(self):
        tab = self.paper_trading_tab
        panel = ttk.LabelFrame(tab, text=" PAPER TRADING — NO BROKER ORDERS ")
        panel.pack(fill="x", padx=14, pady=12)
        ttk.Label(panel, text=("Paper mode simulates the same GapUp HIGH VOLUME and LOW VOLUME BUY setups. "
            "A pending limit fills only after LTP reaches BUY Reference and remains at or below the entry limit. "
            "After entry, stop/target are monitored from live LTP. No Dhan order is sent."),
            wraplength=1180, style="Panel.TLabel").grid(row=0, column=0, columnspan=8, sticky="w", padx=12, pady=9)
        self.paper_trade_enabled_var = tk.BooleanVar(value=False)
        self.paper_trade_status_var = tk.StringVar(value="STOPPED")
        ttk.Label(panel, text="Paper mode:", style="Panel.TLabel").grid(row=1, column=0, sticky="e", padx=(10,4), pady=7)
        ttk.Label(panel, textvariable=self.paper_trade_status_var, style="Panel.TLabel").grid(row=1, column=1, sticky="w", padx=4, pady=7)
        # Keep the strategy selector on the far right of row 1. The target
        # field also occupies row 1, columns 2-3; placing both there hid the
        # selector underneath the target controls in Tkinter's grid layout.
        ttk.Label(panel, text="Strategy", style="Panel.TLabel").grid(row=1, column=6, sticky="e", padx=(10,4), pady=7)
        self.paper_trade_strategy_var = tk.StringVar(value=str(self.cfg.get("paper_trade_strategy", "Both")))
        ttk.Combobox(panel, textvariable=self.paper_trade_strategy_var,
                     values=("Both", "GapUp High Volume", "GapUp Low Volume"),
                     state="readonly", width=22).grid(row=1, column=7, columnspan=2, sticky="w", padx=4, pady=7)
        self.paper_trade_setting_vars["paper_trade_strategy"] = self.paper_trade_strategy_var
        fields = (
            ("paper_trade_target_percent", "Target (%) 3–5", 3.0, 1, 2),
            ("paper_trade_min_price", "Min stock price ₹", 50.0, 2, 0),
            ("paper_trade_max_price", "Max stock price ₹", 200.0, 2, 2),
            ("paper_trade_entry_buffer", "Entry buffer ₹", 0.05, 2, 4),
            ("paper_trade_quantity", "Quantity (shares)", 50, 3, 4),
        )
        for key, label, default, row, col in fields:
            ttk.Label(panel, text=label, style="Panel.TLabel").grid(row=row, column=col, sticky="e", padx=(10,4), pady=5)
            var = tk.StringVar(value=str(self.cfg.get(key, default)))
            ttk.Entry(panel, textvariable=var, width=11).grid(row=row, column=col+1, sticky="w", padx=(0,10), pady=5)
            self.paper_trade_setting_vars[key] = var
        risk_fields=(
            ("paper_trade_capital","Total capital ₹",50000,3,0),
            ("paper_trade_max_trades","Max trades/day",5,3,2),
            ("paper_trade_risk_percent","Risk %",2.0,4,0),
        )
        for key,label,default,row,col in risk_fields:
            ttk.Label(panel,text=label,style="Panel.TLabel").grid(row=row,column=col,sticky="e",padx=(10,4),pady=5)
            var=tk.StringVar(value=str(self.cfg.get(key,default))); ttk.Entry(panel,textvariable=var,width=11).grid(row=row,column=col+1,sticky="w",padx=(0,10),pady=5)
            self.paper_trade_setting_vars[key]=var
        ttk.Label(panel,text="Risk basis",style="Panel.TLabel").grid(row=4,column=2,sticky="e",padx=(10,4),pady=5)
        basis=tk.StringVar(value=str(self.cfg.get("paper_trade_risk_basis","Per-trade allocation")))
        ttk.Combobox(panel,textvariable=basis,values=("Per-trade allocation","Total capital"),state="readonly",width=22).grid(row=4,column=3,columnspan=2,sticky="w",padx=4)
        self.paper_trade_setting_vars["paper_trade_risk_basis"]=basis
        ttk.Label(panel,text="Selected strategy controls which BUY signals create paper trades. Quantity is fixed shares per trade. A PENDING row is recorded as soon as a qualifying signal passes the price filters; it becomes OPEN when the limit-entry condition is met.",style="Muted.TLabel",wraplength=1120).grid(row=5,column=0,columnspan=8,sticky="w",padx=12,pady=4)
        ttk.Button(panel, text="SAVE PAPER SETTINGS", style="Blue.TButton", command=self.save_paper_trade_settings).grid(row=6, column=0, padx=10, pady=8, sticky="w")
        ttk.Button(panel, text="REFRESH TODAY", style="Grey.TButton", command=self.refresh_paper_trades).grid(row=6, column=1, padx=6, pady=8, sticky="w")
        ttk.Button(panel, text="START PAPER TRADING", style="Blue.TButton", command=self.start_paper_trading).grid(row=6, column=2, padx=8, pady=8, sticky="w")
        ttk.Button(panel, text="STOP PAPER TRADING", style="Grey.TButton", command=self.stop_paper_trading).grid(row=6, column=3, padx=8, pady=8, sticky="w")
        history_bar = ttk.Frame(tab)
        history_bar.pack(fill="x", padx=14, pady=(5,4))
        ttk.Label(history_bar, text="Trade date (YYYY-MM-DD):", style="Panel.TLabel").pack(side="left", padx=(2,6))
        self.paper_history_date_var = tk.StringVar(value=today_ist().isoformat())
        ttk.Entry(history_bar, textvariable=self.paper_history_date_var, width=13).pack(side="left", padx=4)
        ttk.Button(history_bar, text="VIEW DATE", style="Blue.TButton", command=self.refresh_paper_trades).pack(side="left", padx=5)
        ttk.Button(history_bar, text="TODAY", style="Grey.TButton", command=self.show_today_paper_trades).pack(side="left", padx=5)
        self.paper_history_summary_var = tk.StringVar(value="Select a date and click VIEW DATE.")
        ttk.Label(tab, textvariable=self.paper_history_summary_var, style="Panel.TLabel", wraplength=1500).pack(anchor="w", padx=16, pady=(3,6))
        ttk.Label(tab, text="PAPER TRADE HISTORY — PENDING / OPEN / STOP HIT / TARGET HIT", style="Panel.TLabel").pack(anchor="w", padx=16, pady=(2,6))
        cols=("time","symbol","signal","status","qty","trigger","entry","stop","target","exit_time","exit","pnl")
        self.paper_trade_tree=ttk.Treeview(tab,columns=cols,show="headings",height=17)
        labels=("SIGNAL TIME","SYMBOL","SIGNAL TYPE","STATUS","QTY","BUY REF","ENTRY","STOP","TARGET","EXIT TIME","EXIT PRICE","P&L ₹")
        widths=(145,100,165,100,65,90,90,90,90,145,95,100)
        for col,label,width in zip(cols,labels,widths):
            self.paper_trade_tree.heading(col,text=label); self.paper_trade_tree.column(col,width=width,anchor="center")
        self.paper_trade_tree.pack(fill="both",expand=True,padx=14,pady=(0,12))
        self.paper_trade_tree.bind("<Double-1>", self._open_chart_from_paper_row)
        self.trees.append(self.paper_trade_tree)
        self.refresh_paper_trades()

    def start_paper_trading(self):
        """Arm paper-only execution and import qualifying alerts already saved today."""
        if not self.worker or not self.worker.running:
            messagebox.showwarning("Scanner not running", "Start LIVE SCANNER first. Paper trading needs live Dhan market data; it never sends broker orders.", parent=self.root)
            return
        try:
            # Validate and persist the currently visible settings before arming.
            q=int(self.paper_trade_setting_vars["paper_trade_quantity"].get())
            max_trades=int(self.paper_trade_setting_vars["paper_trade_max_trades"].get())
            if q < 1 or max_trades < 1:
                raise ValueError("Quantity and Max trades/day must both be at least 1.")
            self.save_paper_trade_settings()
            self.paper_trade_enabled_var.set(True)
            self.paper_trade_status_var.set("RUNNING")
            selected=self.paper_trade_strategy_var.get()
            self.post_status(f"PAPER TRADING STARTED | Strategy: {selected} | Max trades: {max_trades} | Qty: {q} | No broker orders.")
            self.post_log(f"PAPER STARTED | Strategy {selected} | Max trades/day {max_trades} | Qty {q}")

            # Catch up alerts already stored today (for example, user starts paper mode
            # after the scanner has already produced its GapUp alert).
            for row in self.store.paper_signal_candidates_today():
                sid,symbol,signal_key,signal_name,stage,price,volume,buy_ref,stop_ref,event_time=row
                if selected == "GapUp High Volume" and signal_key != "GAPUP_HIGH_VOLUME":
                    continue
                if selected == "GapUp Low Volume" and signal_key != "GAPUP_LOW_VOLUME":
                    continue
                instrument=(self.worker.by_id.get(str(sid)) if self.worker else None) or {"security_id":str(sid),"symbol":symbol}
                px=safe_float(price)
                live=DailyBar(today_ist(),px,px,px,px,safe_float(volume))
                result={"buy_reference":safe_float(buy_ref),"stop_reference":safe_float(stop_ref)}
                self._maybe_start_paper_trade(instrument,result,live,signal_name)
            self.refresh_paper_trades()
        except Exception as exc:
            self.paper_trade_enabled_var.set(False)
            self.paper_trade_status_var.set("STOPPED")
            messagebox.showerror("Paper trading", str(exc), parent=self.root)

    def stop_paper_trading(self):
        self.paper_trade_enabled_var.set(False)
        self.paper_trade_status_var.set("STOPPED")
        self.store.cancel_pending_paper_trades()
        self.post_status("Paper trading stopped. Unfilled pending entries cancelled; open paper positions continue to be monitored. No broker orders were placed.")
        self.post_log("PAPER STOPPED | Pending entries cancelled; open positions continue to be monitored.")
        self.refresh_paper_trades()

    def _toggle_paper_trading(self):
        # Backward-compatible handler for any existing callers.
        if self.paper_trade_enabled_var.get():
            self.start_paper_trading()
        else:
            self.stop_paper_trading()

    @staticmethod
    def _risk_sized_quantity(capital, max_trades, risk_percent, risk_basis, entry, stop):
        capital=float(capital); max_trades=int(max_trades); risk_percent=float(risk_percent)
        entry=float(entry); stop=float(stop)
        if capital<=0 or max_trades<1 or not 0<risk_percent<=10 or entry<=stop or stop<=0:
            raise ValueError("Capital, max trades, risk %, entry and stop settings are invalid.")
        allocation=capital/max_trades
        risk_base=allocation if risk_basis=="Per-trade allocation" else capital
        risk_cash=risk_base*risk_percent/100.0
        risk_per_share=entry-stop
        qty_by_risk=int(risk_cash//risk_per_share)
        qty_by_capital=int(allocation//entry)
        qty=min(qty_by_risk,qty_by_capital)
        if qty<1:
            raise ValueError("Calculated quantity is 0: capital allocation is too small or stop distance is too wide.")
        return qty, allocation, risk_cash

    def save_paper_trade_settings(self):
        try:
            q=int(self.paper_trade_setting_vars["paper_trade_quantity"].get())
            target=float(self.paper_trade_setting_vars["paper_trade_target_percent"].get())
            pmin=float(self.paper_trade_setting_vars["paper_trade_min_price"].get())
            pmax=float(self.paper_trade_setting_vars["paper_trade_max_price"].get())
            buf=float(self.paper_trade_setting_vars["paper_trade_entry_buffer"].get())
            capital=float(self.paper_trade_setting_vars["paper_trade_capital"].get()); max_trades=int(self.paper_trade_setting_vars["paper_trade_max_trades"].get()); risk_pct=float(self.paper_trade_setting_vars["paper_trade_risk_percent"].get())
            if q < 1 or not 3.0<=target<=5.0 or pmin<=0 or pmax<=pmin or buf<0 or capital<=0 or max_trades<1 or not 0<risk_pct<=10:
                raise ValueError("Quantity must be at least 1 share. Target must be 3–5%; also check price band, capital, max trades and risk %.")
            for key,var in self.paper_trade_setting_vars.items(): self.cfg[key]=var.get()
            save_config(self.cfg)
            messagebox.showinfo("Saved", "Paper trading settings saved. Paper enable state is session-only.", parent=self.root)
        except Exception as exc:
            messagebox.showerror("Paper settings", str(exc), parent=self.root)

    def _maybe_start_paper_trade(self, instrument, result, live, signal_name):
        if not self.paper_trade_enabled_var or not self.paper_trade_enabled_var.get(): return

        # Do not create/recover fresh paper orders after the NSE session.
        # After-hours is for reviewing saved trades, not manufacturing new entries
        # from today's historical/confirmed alert snapshots.
        session_hhmm = now_ist().strftime("%H:%M")
        if not ("09:15" <= session_hhmm <= "15:30"):
            skip_key = (today_ist().isoformat(), str(instrument["security_id"]), "outside_session")
            if skip_key not in self.paper_trade_skip_logged:
                self.paper_trade_skip_logged.add(skip_key)
                self.post_log(f"PAPER SKIPPED {instrument['symbol']}: new paper entries are accepted only during NSE session (09:15–15:30 IST). Existing trades remain available in history.")
            return

        selected = self.paper_trade_strategy_var.get() if getattr(self, "paper_trade_strategy_var", None) else "Both"
        if selected == "GapUp High Volume" and "HIGH VOLUME" not in signal_name.upper(): return
        if selected == "GapUp Low Volume" and "LOW VOLUME" not in signal_name.upper(): return
        sid=str(instrument["security_id"]); key=(today_ist().isoformat(),sid)
        if key in self.paper_trade_seen: return
        try:
            target_pct=float(self.paper_trade_setting_vars["paper_trade_target_percent"].get())
            pmin=float(self.paper_trade_setting_vars["paper_trade_min_price"].get())
            pmax=float(self.paper_trade_setting_vars["paper_trade_max_price"].get())
            buffer=float(self.paper_trade_setting_vars["paper_trade_entry_buffer"].get())
            trigger=safe_float(result.get("buy_reference")); stop=safe_float(result.get("stop_reference")); ltp=safe_float(live.close)
            if not 3<=target_pct<=5 or pmin<=0 or pmax<=pmin or buffer<0: raise ValueError("Invalid paper settings")
            if not pmin<=ltp<=pmax:
                skip_key=(today_ist().isoformat(),sid,"price_band")
                if skip_key not in self.paper_trade_skip_logged:
                    self.paper_trade_skip_logged.add(skip_key)
                    self.post_log(f"PAPER SKIPPED {instrument['symbol']}: LTP ₹{ltp:.2f} outside configured price band ₹{pmin:.2f}–₹{pmax:.2f}.")
                return
            if trigger<=0 or stop<=0 or stop>=trigger:
                skip_key=(today_ist().isoformat(),sid,"invalid_levels")
                if skip_key not in self.paper_trade_skip_logged:
                    self.paper_trade_skip_logged.add(skip_key)
                    self.post_log(f"PAPER SKIPPED {instrument['symbol']}: invalid BUY reference/stop values (BUY REF {trigger:.2f}, STOP {stop:.2f}).")
                return
            limit=round_to_tick(trigger+buffer)
            if self.store.count_today_paper_trades() >= int(self.paper_trade_setting_vars["paper_trade_max_trades"].get()):
                skip_key=(today_ist().isoformat(),sid,"max_trades")
                if skip_key not in self.paper_trade_skip_logged:
                    self.paper_trade_skip_logged.add(skip_key)
                    self.post_log("PAPER SKIPPED: maximum trades/day reached. Increase Max trades/day in Paper Settings if required.")
                return
            qty=int(self.paper_trade_setting_vars["paper_trade_quantity"].get())
            if qty < 1:
                raise ValueError("Paper quantity must be at least 1 share. Save valid paper settings first.")
            risk=(limit-stop)/limit*100
            target=round_to_tick(limit*(1+target_pct/100))
            if self.store.create_paper_trade(instrument,signal_name,qty,trigger,limit,stop,target):
                self.paper_trade_seen.add(key)

                # If the live price is already inside the simulated buy-limit
                # range at signal time, record the fill immediately. Otherwise
                # leave it PENDING until a later live tick reaches that range.
                if trigger <= ltp <= limit:
                    rows = self.store.get_open_paper_trades()
                    created = next((r for r in rows if str(r[1]) == sid and r[3] == "PENDING"), None)
                    if created:
                        self.store.update_paper_trade(created[0], "OPEN", entry_price=ltp,
                            details="Paper limit entry filled immediately: live price was within BUY Reference and entry limit at signal time.")
                        self.post_log(f"PAPER ENTRY FILLED {instrument['symbol']} | Qty {qty} | Entry {ltp:.2f} | BUY REF {trigger:.2f} | Limit {limit:.2f}")
                else:
                    self.post_log(f"PAPER PENDING {instrument['symbol']} | {signal_name} | Qty {qty} | Trigger {trigger:.2f} | Limit {limit:.2f} | LTP {ltp:.2f} | SL {stop:.2f} | Target {target:.2f} | Waiting for price to enter limit range.")
                self.refresh_paper_trades()
            else:
                self.paper_trade_seen.add(key)
                self.post_log(f"PAPER SKIPPED {instrument['symbol']}: a paper trade for this stock is already recorded today.")
        except Exception as exc: self.post_log(f"PAPER TRADE SETUP ERROR {instrument['symbol']}: {exc}")

    def _update_paper_trades_on_tick(self, instrument, live):
        paper_armed = bool(self.paper_trade_enabled_var and self.paper_trade_enabled_var.get())
        sid=str(instrument["security_id"]); ltp=safe_float(live.close)
        for row in self.store.get_open_paper_trades():
            trade_id,trade_sid,symbol,status,qty,trigger,limit,entry,stop,target=row
            if str(trade_sid)!=sid: continue
            if status=="PENDING":
                if not paper_armed:
                    continue
                if ltp>=trigger and ltp<=limit:
                    self.store.update_paper_trade(trade_id,"OPEN",entry_price=ltp,details="Paper limit entry filled from live LTP.")
                    self.post_log(f"PAPER ENTRY FILLED {symbol} | Qty {qty} | Entry {ltp:.2f}")
                    self.refresh_paper_trades()
                elif ltp>limit:
                    # Limit buy is not filled above its limit; keep it pending for a later retracement.
                    pass
            elif status=="OPEN":
                # If both levels are crossed between ticks, use the stop first (conservative simulation).
                if ltp<=stop:
                    pnl=(stop-entry)*qty
                    self.store.update_paper_trade(trade_id,"STOP HIT",exit_price=stop,pnl=pnl,details="Stop-loss hit; conservative tick-based fill at stop reference.")
                    self.post_log(f"PAPER STOP HIT {symbol} | Exit {stop:.2f} | P&L ₹{pnl:.2f}"); self.refresh_paper_trades()
                elif ltp>=target:
                    pnl=(target-entry)*qty
                    self.store.update_paper_trade(trade_id,"TARGET HIT",exit_price=target,pnl=pnl,details="Target hit; simulated fill at target price.")
                    self.post_log(f"PAPER TARGET HIT {symbol} | Exit {target:.2f} | P&L ₹{pnl:.2f}"); self.refresh_paper_trades()

    def show_today_paper_trades(self):
        if hasattr(self, "paper_history_date_var"):
            self.paper_history_date_var.set(today_ist().isoformat())
        self.refresh_paper_trades()

    def refresh_paper_trades(self):
        if self.paper_trade_tree is None: return
        selected_date = self.paper_history_date_var.get().strip() if hasattr(self, "paper_history_date_var") else today_ist().isoformat()
        try:
            datetime.strptime(selected_date, "%Y-%m-%d")
        except ValueError:
            messagebox.showerror("Invalid date", "Enter date in YYYY-MM-DD format, for example 2026-12-17.", parent=self.root)
            return
        for item in self.paper_trade_tree.get_children(): self.paper_trade_tree.delete(item)
        rows = self.store.paper_trades_for_date(selected_date)
        for row in rows:
            tm,symbol,signal,status,qty,trigger,entry,stop,target,exit_tm,exit_price,pnl,details=row
            self.paper_trade_tree.insert("","end",values=(tm,symbol,signal,status,qty,fmt_price(trigger),fmt_price(entry),fmt_price(stop),fmt_price(target),exit_tm or "-",fmt_price(exit_price),f"{pnl:.2f}" if pnl is not None else "-"),tags=("BUY",) if status in ("OPEN","TARGET HIT") else ())
        signal_count,total,pending,opened,target_hits,stop_hits,cancelled,realized_pnl,qty_total = self.store.paper_summary_for_date(selected_date)
        self.paper_history_summary_var.set(
            f"{selected_date} | BUY alert stocks: {signal_count} | Paper trades: {total} | "
            f"Pending: {pending or 0} | Open: {opened or 0} | Target hits: {target_hits or 0} | "
            f"Stop hits: {stop_hits or 0} | Cancelled: {cancelled or 0} | "
            f"Shares traded (filled + closed): {qty_total or 0} | Realized P&L: ₹{realized_pnl or 0:.2f}"
        )

    def _toggle_auto_trade(self):
        if not self.auto_trade_enabled_var.get():
            self.post_status("AutoTrader live execution disarmed for this session.")
            return
        if not messagebox.askyesno(
            "Arm LIVE AUTO BUY",
            "This enables REAL BUY orders through Stocks Developer AutoTrader for LIVE GapUp HIGH VOLUME and LOW VOLUME signals.\n\n"
            "Entry: AutoTrader STOP_LOSS LIMIT at BUY Reference + buffer\n"
            "Exit protection: AutoTrader AT_BO target and stop distances (INTRADAY only)\n"
            "Account nickname: " + str(self.auto_trade_setting_vars.get("autotrader_account", tk.StringVar(value="dm3966")).get()) + "\n"
            "Quantity: automatic risk sizing; maximum 5 configured trades\n"
            "Paper Trading remains separate.\n\n"
            "Confirm that the AutoTrader account maps to your intended broker account and AT_BO terms are accepted in AutoTrader Web.",
            parent=self.root
        ):
            self.auto_trade_enabled_var.set(False)
            return
        cfg = self._collect_cfg()
        if cfg is None:
            self.auto_trade_enabled_var.set(False)
            return
        self.cfg.update(cfg)
        save_config(self.cfg)
        if not self.worker or not self.worker.running or not self.broker:
            self.auto_trade_enabled_var.set(False)
            messagebox.showwarning("Scanner not running", "Start LIVE SCANNER and confirm Dhan market-data login before arming AutoTrader.", parent=self.root)
            return
        try:
            api_key = str(self.auto_trade_setting_vars["autotrader_api_key"].get()).strip()
            account = str(self.auto_trade_setting_vars["autotrader_account"].get()).strip()
            client = AutoTraderOrderClient(api_key, account)
            positions = client.verify()
            self.autotrader = client
            self.cfg["autotrader_api_key"] = api_key
            self.cfg["autotrader_account"] = account
            save_config(self.cfg)
            self.post_log(f"AutoTrader connected | account {account} | positions read: {len(positions)}")
        except Exception as exc:
            self.autotrader = None
            self.auto_trade_enabled_var.set(False)
            messagebox.showerror("AutoTrader connection failed", str(exc), parent=self.root)
            self.post_log(f"AutoTrader connection failed: {exc}")
            return
        self.post_status("AUTOTRADER LIVE BUY ARMED. New LIVE GapUp HIGH/LOW VOLUME signals can submit orders.")

    def save_auto_trade_settings(self):
        cfg = self._collect_cfg()
        if cfg is None:
            return
        try:
            capital=float(self.auto_trade_setting_vars["auto_trade_capital"].get())
            max_trades=int(self.auto_trade_setting_vars["auto_trade_max_trades"].get())
            risk_pct=float(self.auto_trade_setting_vars["auto_trade_risk_percent"].get())
            if capital<=0 or max_trades<1 or not 0<risk_pct<=10: raise ValueError("Enter positive capital, at least 1 max trade, and risk between 0 and 10%.")
        except Exception as exc:
            messagebox.showerror("Auto-trade settings",str(exc),parent=self.root); return
        self.cfg.update(cfg)
        for key,var in self.auto_trade_setting_vars.items(): self.cfg[key]=var.get()
        save_config(self.cfg)
        self.post_status("Auto-trading risk sizing, target and AutoTrader execution and risk settings saved. Live arm state will reset on restart.")
        messagebox.showinfo("Saved", "Auto-trading settings saved. Live auto-buy remains session-only.", parent=self.root)

    def refresh_auto_trades(self):
        if self.auto_trade_tree is None:
            return
        for item in self.auto_trade_tree.get_children():
            self.auto_trade_tree.delete(item)
        for row in self.store.recent_auto_trades(500):
            time_text, symbol, order_id, status, qty, entry, stop, target, details = row
            self.auto_trade_tree.insert("", "end", values=(
                time_text, symbol, order_id or "-", status, qty,
                fmt_price(entry), fmt_price(stop), fmt_price(target), details or ""
            ), tags=("BUY",) if status in ("PENDING", "TRANSIT", "TRADED", "SUBMITTING") else ())

    def _maybe_submit_auto_trade(self, instrument, result, live, signal_key, signal_name):
        if not self.auto_trade_enabled_var or not self.auto_trade_enabled_var.get():
            return
        if not self.worker or not self.worker.running or not self.broker:
            self.post_log("AUTO TRADE SKIPPED: live scanner/Dhan connection is not active.")
            return
        sid = str(instrument["security_id"])
        trade_key = (today_ist().isoformat(), sid)
        if trade_key in self.auto_trade_seen:
            return

        trigger = safe_float(result.get("buy_reference"))
        stop = safe_float(result.get("stop_reference"))
        ltp = safe_float(live.close)
        try:
            target_pct = float(self.auto_trade_setting_vars["auto_trade_target_percent"].get())
            min_price = float(self.auto_trade_setting_vars["auto_trade_min_price"].get())
            max_price = float(self.auto_trade_setting_vars["auto_trade_max_price"].get())
            entry_buffer = float(self.auto_trade_setting_vars["auto_trade_entry_buffer"].get())
            if not 3.0 <= target_pct <= 5.0:
                raise ValueError("Target must be 3–5%.")
            if min_price <= 0 or max_price <= min_price:
                raise ValueError("Stock price band is invalid: maximum must be greater than minimum.")
            if entry_buffer < 0:
                raise ValueError("Entry limit buffer cannot be negative.")
            if not min_price <= ltp <= max_price:
                self.post_log(
                    f"AUTO TRADE SKIPPED {instrument['symbol']}: current price ₹{ltp:.2f} "
                    f"outside configured ₹{min_price:.2f}–₹{max_price:.2f} band."
                )
                return
            if trigger <= 0 or stop <= 0 or stop >= trigger:
                raise ValueError(f"Invalid references: BUY={trigger:.2f}, STOP={stop:.2f}.")
        except Exception as exc:
            self.post_log(f"AUTO TRADE SKIPPED {instrument['symbol']}: {exc}")
            return

        # Trigger at previous high; limit execution price sits above the trigger.
        entry_limit = round_to_tick(trigger + entry_buffer)
        if entry_limit <= trigger:
            self.post_log(f"AUTO TRADE SKIPPED {instrument['symbol']}: entry limit must be above BUY Reference trigger.")
            return
        if self.store.count_today_auto_trades() >= int(self.auto_trade_setting_vars["auto_trade_max_trades"].get()):
            self.post_log("AUTO TRADE SKIPPED: maximum trades/day reached."); return
        try:
            qty, allocation, risk_cash = self._risk_sized_quantity(self.auto_trade_setting_vars["auto_trade_capital"].get(), self.auto_trade_setting_vars["auto_trade_max_trades"].get(), self.auto_trade_setting_vars["auto_trade_risk_percent"].get(), self.auto_trade_setting_vars["auto_trade_risk_basis"].get(), entry_limit, stop)
        except Exception as exc:
            self.post_log(f"AUTO TRADE SKIPPED {instrument['symbol']}: {exc}"); return
        stop_pct = ((entry_limit - stop) / entry_limit) * 100.0
        if stop_pct > 3.0:
            self.post_log(
                f"AUTO TRADE SKIPPED {instrument['symbol']}: stop distance {stop_pct:.2f}% "
                f"from entry limit exceeds maximum 3.00%."
            )
            return
        target = round_to_tick(entry_limit * (1.0 + target_pct / 100.0))
        if target <= entry_limit:
            self.post_log(f"AUTO TRADE SKIPPED {instrument['symbol']}: invalid target price.")
            return
        if not self.store.reserve_auto_trade(instrument, qty, trigger, stop, target):
            self.auto_trade_seen.add(trade_key)
            self.post_log(f"AUTO TRADE DUPLICATE BLOCKED: {instrument['symbol']} already attempted today.")
            return
        self.auto_trade_seen.add(trade_key)
        self.post_log(
            f"AUTO BUY {signal_name} | {instrument['symbol']} | Qty {qty} | "
            f"Trigger {trigger:.2f} | Limit {entry_limit:.2f} | Stop {stop:.2f} "
            f"({stop_pct:.2f}%) | Target {target:.2f}"
        )
        threading.Thread(
            target=self._submit_super_order,
            args=(dict(instrument), qty, entry_limit, stop, target, trigger, signal_name),
            daemon=True, name=f"DhanAutoOrder-{instrument['symbol']}"
        ).start()

    def _submit_super_order(self, instrument, quantity, entry, stop, target, trigger, signal_name):
        info = {
            "security_id": str(instrument["security_id"]),
            "symbol": instrument["symbol"],
            "status": "ERROR",
            "order_id": None,
            "details": ""
        }
        try:
            client = self.autotrader
            if client is None:
                raise RuntimeError("AutoTrader is not connected/armed; no order was sent.")
            order_id = client.place_entry_bracket(
                symbol=instrument["symbol"], quantity=quantity, trigger_price=trigger,
                entry_limit=entry, stop_price=stop, target_price=target
            )
            info.update({
                "order_id": str(order_id) if order_id else None,
                "status": "SUBMITTED",
                "details": (f"{signal_name} | AutoTrader AT_BO STOP_LOSS LIMIT | trigger {trigger:.2f} / "
                            f"limit {entry:.2f} | target distance {target-entry:.2f} | "
                            f"stop distance {entry-stop:.2f} | INTRADAY")
            })
        except Exception as exc:
            info["details"] = str(exc)[:300]
        self.events.put(("auto_trade_result", info))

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
            values=("All alert conditions", "GapUp High Volume", "GapUp Low Volume", "GapUp BUY", "50 SMA Crossed Above 200 SMA", "PIVOT MACD BUY", "PIVOT MACD SELL", "BUY Diamond Recovery", "SELL Diamond Recovery", "COMBINED BUY", "COMBINED SELL")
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
        self.signal_tree.bind("<Double-1>", self._open_chart_from_signal_row)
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
            ("alert_pivot_buy", "5. Pivot MACD BUY"),
            ("alert_pivot_sell", "6. Pivot MACD SELL"),
            ("alert_pivot_buy_diamond", "7. BUY Diamond Recovery"),
            ("alert_pivot_sell_diamond", "8. SELL Diamond Recovery"),
            ("alert_pivot_combined_buy", "9. Combined BUY"),
            ("alert_pivot_combined_sell", "10. Combined SELL"),
        )
        self.alert_vars = {}
        for idx, (key, label) in enumerate(alert_options, start=1):
            var = tk.BooleanVar(value=bool(self.cfg.get(key, True)))
            ttk.Checkbutton(alerts, text=label, variable=var).grid(row=idx, column=0, sticky="w", padx=12, pady=3)
            self.alert_vars[key] = var
        ttk.Button(alerts, text="Select All", style="Blue.TButton", command=lambda: [v.set(True) for v in self.alert_vars.values()]).grid(row=1, column=1, padx=8, pady=3, sticky="w")
        ttk.Button(alerts, text="Clear All", style="Red.TButton", command=lambda: [v.set(False) for v in self.alert_vars.values()]).grid(row=2, column=1, padx=8, pady=3, sticky="w")

        settings = ttk.LabelFrame(inner, text=" GAP + PIVOT / RSI / MACD STRATEGY SETTINGS ")
        settings.pack(fill="x", padx=8, pady=8)
        defaults = asdict(StrategySettings())
        alert_setting_keys = {k for k in defaults if k.startswith("alert_")}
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
            for key, var in self.auto_trade_setting_vars.items():
                cfg[key] = var.get()
            cfg["auto_trade_enabled"] = bool(self.auto_trade_enabled_var.get()) if self.auto_trade_enabled_var else False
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
            if min(cfg["pivot_left_bars"], cfg["pivot_right_bars"], cfg["pivot_rsi_length"], cfg["pivot_macd_fast"], cfg["pivot_macd_slow"], cfg["pivot_macd_signal"]) < 1:
                raise ValueError("Pivot, RSI and MACD lengths must be at least 1.")
            if cfg["pivot_macd_fast"] >= cfg["pivot_macd_slow"]:
                raise ValueError("Pivot MACD Fast must be smaller than MACD Slow.")
            if not 0 < cfg["pivot_rsi_oversold"] < cfg["pivot_rsi_overbought"] < 100:
                raise ValueError("Set RSI levels so 0 < Oversold < Overbought < 100.")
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
            if int(cfg.get("auto_trade_quantity", 1)) < 1:
                raise ValueError("Auto-trade quantity must be at least 1 share.")
            if not 3.0 <= float(cfg.get("auto_trade_target_percent", 3.0)) <= 5.0:
                raise ValueError("Auto-trade target must be between 3% and 5%.")
            if float(cfg.get("auto_trade_min_price", 50.0)) <= 0:
                raise ValueError("Minimum stock price must be positive.")
            if float(cfg.get("auto_trade_max_price", 200.0)) <= float(cfg.get("auto_trade_min_price", 50.0)):
                raise ValueError("Maximum stock price must be greater than minimum stock price.")
            if float(cfg.get("auto_trade_entry_buffer", 0.05)) < 0:
                raise ValueError("Entry limit buffer cannot be negative.")
            if not str(cfg.get("autotrader_account", "dm3966")).strip():
                raise ValueError("Enter your AutoTrader account nickname.")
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
            cfg.get("alert_pivot_buy"), cfg.get("alert_pivot_sell"), cfg.get("alert_pivot_buy_diamond"),
            cfg.get("alert_pivot_sell_diamond"), cfg.get("alert_pivot_combined_buy"), cfg.get("alert_pivot_combined_sell"),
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
            "alert_gapup_high_volume", "alert_gapup_low_volume", "alert_gapup_buy", "alert_sma50_200_cross",
            "alert_pivot_buy", "alert_pivot_sell", "alert_pivot_buy_diamond", "alert_pivot_sell_diamond",
            "alert_pivot_combined_buy", "alert_pivot_combined_sell"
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
                elif kind == "auto_trade_result":
                    info = payload
                    self.store.update_auto_trade(
                        info["security_id"], info.get("order_id"), info.get("status"), info.get("details")
                    )
                    self.refresh_auto_trades()
                    self._append_log(
                        f"AUTO TRADE | {info['symbol']} | {info.get('status')} | "
                        f"Order {info.get('order_id') or '-'} | {info.get('details','')}"
                    )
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
        self._update_paper_trades_on_tick(instrument, live)
        symbol = instrument["symbol"]
        signals = result.get("signals", [])
        # Evaluate paper entries on every live tick, not only on the first alert
        # event. This allows paper mode to start after an alert was already
        # recorded in the signal-history table earlier in the session.
        for paper_signal in signals:
            signal_key, signal_name, signal_side = paper_signal
            if signal_key in ("GAPUP_HIGH_VOLUME", "GAPUP_LOW_VOLUME") and signal_side == "BUY":
                self._maybe_start_paper_trade(instrument, result, live, signal_name)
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
        # Either live GapUp volume class may trigger the separate auto-trade engine.
        if key in ("GAPUP_HIGH_VOLUME", "GAPUP_LOW_VOLUME") and side == "BUY":
            # Live alerts can arm AutoTrader. Both LIVE and daily CONFIRMED
            # alerts can create a paper record; confirmation runs after the
            # daily candle is complete and must not be silently ignored.
            if stage == "LIVE":
                self._maybe_submit_auto_trade(instrument, result, live, key, name)
            if stage in ("LIVE", "CONFIRMED"):
                self._maybe_start_paper_trade(instrument, result, live, name)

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
            initialfile=f"mayank_dhan_stock_signals_{today_ist().isoformat()}.csv"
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

