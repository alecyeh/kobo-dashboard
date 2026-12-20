#!/usr/bin/env python3
# dashboard.py — Kobo Libra H2O e-ink dashboard (clock / Calgary weather /
# Google Calendar), Python 3 stdlib only. v6: Python rewrite of the shell
# version for stability (proper JSON/ICS parsing, no awk).
# v7: fix sections disappearing on minute refresh. The clock-only redraw
# used fbink TrueType padding=BOTH, which pads the text background
# vertically as well as horizontally — drawing the clock painted white
# over the weather/schedule below it. (v5 never showed this because it
# was always stale and full-redrew every minute; v6 fetches succeed, so
# minute ticks took the clock-only path and wiped the data sections.)
# Now: no padding, explicit -B WHITE -C BLACK, and a full redraw of ALL
# sections every minute from cached data (flash refresh hourly).
# v8: 12-hour clock (AM/PM), sunrise/sunset line, and next-12-hours
# hourly forecast (+3/+6/+9/+12h) instead of the 4-day row. No icons
# (Alec: they looked messy). Schedule event times stay 24-hour.
# v9: three on-device fixes. (1) Negative hourly temps ("-5°") never
# rendered: fbink's getopt ate text starting with "-" as a flag; all
# text now goes after a "--" separator. (2) Clock ran 1h behind and
# (3) a 14:30 event showed 13:30: ZoneInfo("America/Edmonton") on the
# Kobo uses stale system tzdata that still thinks winter is MST
# (UTC-7); Alberta is permanent UTC-6 since 2026-11-01, so local time
# is now a fixed UTC-6 offset everywhere (clock, grouping, hourly
# slots, footer, log, UTC-event conversion).
# v10: Chinese calendar titles. DejaVu Sans has no CJK glyphs, so the
# font is now Noto Sans TC (Regular/Bold, glyf TTF subset to Latin +
# Big5/GB2312 repertoires, ~5 MB each — FBInk renders via
# stb_truetype, which cannot do CFF/OTF outlines, so the usual
# NotoSansCJK .ttc/.otf would render nothing). FBInk scales by
# stbtt_ScaleForPixelHeight, and Noto's ascent-descent is 1.448 em
# vs DejaVu's 1.164 em, so tt() multiplies px by 1.244 to keep the
# on-screen glyph size (and Latin advance widths) unchanged.
# Event-title truncation is now display-width aware (CJK = double
# width) with an ellipsis, instead of a flat 48 characters.
# v11: weather accuracy. Open-Meteo's default best_match is GFS in
# North America, which ran ~2°C warm vs iPhone/observed on
# 2026-12-15, and the coordinates were downtown Calgary. Now:
# coordinates default to Calgary (approx. 51.05, -114.07; still
# overridable via LAT/LON in config.sh) and the forecast averages
# ECMWF IFS 0.25° + Canadian GEM (gem_seamless) — temp, feels-like,
# hi/lo, rain chance and hourly temps are two-model means; weather
# code is ECMWF's, sunrise/sunset GEM's. With &models=a,b Open-Meteo
# suffixes hourly/daily fields per model but "current" only carries
# the first model, so current temp/feels come from the current
# hour's hourly values. parse_weather still accepts the old
# unsuffixed single-model JSON (stale cache from <=v10).
# v12: past events are hidden. parse_ics now reads DTEND/DURATION
# and returns each occurrence's end; draw_full (redrawn every
# minute) drops events whose end has passed, so an event vanishes
# the minute it finishes without waiting for the next fetch.
# Ongoing events (started, not yet ended) and today's all-day
# events stay; if nothing remains today, the Today header is
# skipped entirely so future days get the rows. Multi-day events
# that started before today but are still running now show too.
# v13: (1) Environment Canada weather-alert banner. Each refresh
# also queries the GeoMet weather-alerts collection for a small
# bbox around LAT/LON; an active warning/watch (not advisory/
# statement, not ended/expired) draws a black banner across the
# top and shifts the clock down. No alert = layout unchanged.
# Alert fetch failure never marks the dashboard stale; the cached
# response is reused but expired alerts are filtered at parse time.
# (2) Night mode 23:00-06:00 (NIGHT_START/NIGHT_END in config.sh):
# only a large centred clock, date, one temperature line, and the
# alert banner if any. Full layout returns at 06:00.
# v14: banner expiry on a later day shows its weekday ("until Fri
# 12:30 PM") — time alone looked expired-but-stuck.
# v17: holidays filtered to statutory only (Alec's request).
# Canada = Alberta's 9 statutory holidays; Google's feed lacks
# Family Day, so it is computed (3rd Monday of February). Boxing
# Day / Heritage Day / Sep 30 are not Alberta statutory holidays
# and are excluded. Taiwan = national holidays incl. 補假 days;
# observances （冬至/元宵/中元/重陽/婦女節/青年節/軍人節/農民節） excluded.
# v16: Canada + Taiwan public holiday calendars (Google's public
# feeds, built in — no config needed; HOLIDAYS=0 in config.sh
# disables). Holidays appear as all-day schedule rows prefixed
# "CA ·" / "TW ·" (Taiwan titles in Traditional Chinese). Fetch
# failure uses cache and never marks the dashboard stale.
# v15: optional self-update, so new versions need no USB. If
# UPDATE_URL is set in config.sh it points at a JSON manifest
# {"version": N, "url": ".../dashboard.py", "sha256": "..."}.
# Checked at startup and every 6 hours (only when a data fetch is
# already due, after ensure_wifi). A newer version is downloaded,
# SHA-256-verified, syntax-checked, the current file backed up to
# dashboard.py.bak, then swapped in and the process re-executes
# itself. config.sh is never touched. A marker file
# (cache/update_pending) is written before the swap and cleared
# after the new version's first successful draw; if the new
# version crashes before that, the next manual Start Dashboard
# restores the .bak (start.sh). UPDATE_URL unset = fully disabled,
# behaviour identical to v14. Only dashboard.py self-updates;
# fonts/scripts still need USB if they ever change.
#
# Nickel keeps running underneath; the dashboard just paints over the
# framebuffer with FBInk. Tap the screen to get the Nickel UI back, then
# NickelMenu > Stop Dashboard.
#
# Config: reads the existing config.sh next to this file (ICS_URL_1 /
# ICS_URL_2, optional CITY/LAT/LON) so secret iCal URLs never need to be
# re-pasted. An optional config.json in the same folder overrides it.
#
# Test mode (on a computer):
#   DASH_TEST=1 DASH_TODAY=2026-12-15 ICS_FILE=tests/sample.ics \
#       python3 dashboard/dashboard.py
#   Fetches live Open-Meteo (or WEATHER_JSON=file), prints parsed data and
#   the fbink commands it would run, draws nothing.

import hashlib
import json
import os
import re
import signal
import subprocess
import sys
import time
import unicodedata
from datetime import date, datetime, time as dtime, timedelta, timezone

try:
    from zoneinfo import ZoneInfo
except ImportError:  # Python < 3.9
    ZoneInfo = None

DASH_VERSION = 17
DIR = os.path.dirname(os.path.abspath(__file__))
CACHE = os.path.join(DIR, "cache")
LOG_PATH = os.path.join(DIR, "dashboard.log")
PID_PATH = os.path.join(DIR, "dashboard.pid")
FONT_R = os.path.join(DIR, "fonts", "NotoSansTC-Regular.ttf")
FONT_B = os.path.join(DIR, "fonts", "NotoSansTC-Bold.ttf")

# Alberta is on permanent Alberta Time (UTC-6) since 2026-11-01, so a
# fixed offset is correct year-round. Do NOT use
# ZoneInfo("America/Edmonton") for local time: the Kobo's system
# tzdata is stale and still applies the old MST (UTC-7) winter rule,
# which put the clock (and UTC-event conversions) an hour behind.
# ZoneInfo is kept only for non-Edmonton TZIDs in calendar events.
LOCAL_TZ_NAME = "America/Edmonton"
LOCAL_TZ = timezone(timedelta(hours=-6))

TEST = os.environ.get("DASH_TEST") == "1"


def fmt12(dt):
    """datetime -> '3:36 PM' (manual, no %-I platform dependency)."""
    hour = dt.hour % 12 or 12
    return "%d:%02d %s" % (hour, dt.minute, "AM" if dt.hour < 12 else "PM")


def fmt12_hour(dt):
    """datetime -> '6 PM' for hourly forecast labels."""
    hour = dt.hour % 12 or 12
    return "%d %s" % (hour, "AM" if dt.hour < 12 else "PM")


def now_local():
    """Local now (fixed UTC-6); DASH_NOW=ISO overrides in tests.

    An offset-aware DASH_NOW (e.g. ...+00:00) is converted to local;
    a naive one is taken as local wall time.
    """
    override = os.environ.get("DASH_NOW")
    if override:
        try:
            dt = datetime.fromisoformat(override)
        except ValueError:
            dt = None
        if dt is not None:
            if dt.tzinfo is not None:
                return dt.astimezone(LOCAL_TZ)
            return dt.replace(tzinfo=LOCAL_TZ)
    return datetime.now(LOCAL_TZ)


def log(msg):
    line = "%s %s" % (datetime.now(LOCAL_TZ).strftime("%Y-%m-%d %H:%M:%S"), msg)
    if TEST:
        print(line)
    try:
        # keep the log small enough to read in the NickelMenu dialog
        if os.path.exists(LOG_PATH) and os.path.getsize(LOG_PATH) > 200000:
            with open(LOG_PATH, "r", encoding="utf-8", errors="ignore") as f:
                tail = f.readlines()[-200:]
            with open(LOG_PATH, "w", encoding="utf-8") as f:
                f.writelines(tail)
        with open(LOG_PATH, "a", encoding="utf-8") as f:
            f.write(line + "\n")
    except OSError:
        pass


# ---------------------------------------------------------------- config

def parse_config_sh(path):
    """Parse KEY=value / KEY="value" lines from the existing config.sh."""
    cfg = {}
    try:
        with open(path, "r", encoding="utf-8", errors="ignore") as f:
            for raw in f:
                line = raw.strip().strip("\r")
                if not line or line.startswith("#") or "=" not in line:
                    continue
                key, _, val = line.partition("=")
                key = key.strip()
                val = val.strip()
                if len(val) >= 2 and val[0] == val[-1] and val[0] in "\"'":
                    val = val[1:-1]
                cfg[key] = val
    except OSError:
        pass
    return cfg


def load_config():
    cfg = {
        "CITY": "Calgary",
        # Calgary, approximate — set LAT/LON in config.sh
        "LAT": "51.05",
        "LON": "-114.07",
        "ICS_URL_1": "",
        "ICS_URL_2": "",
    }
    cfg.update(parse_config_sh(os.path.join(DIR, "config.sh")))
    # optional config.json overrides config.sh
    try:
        with open(os.path.join(DIR, "config.json"), "r", encoding="utf-8") as f:
            for k, v in json.load(f).items():
                cfg[str(k)] = str(v)
    except (OSError, ValueError):
        pass
    # ignore unfilled placeholders / junk instead of failing every fetch
    for k in ("ICS_URL_1", "ICS_URL_2"):
        url = re.sub(r"[\s\r\n\t]", "", cfg.get(k, ""))
        cfg[k] = url if url.startswith(("http://", "https://")) else ""
    return cfg


CFG = load_config()
WEATHER_URL = (
    "https://api.open-meteo.com/v1/forecast?latitude=%s&longitude=%s"
    "&current=temperature_2m,apparent_temperature,weather_code"
    "&hourly=temperature_2m,apparent_temperature,"
    "precipitation_probability,weather_code"
    "&daily=temperature_2m_max,temperature_2m_min,"
    "precipitation_probability_max,sunrise,sunset"
    "&timezone=America%%2FEdmonton&forecast_days=2"
    # v11: average ECMWF + Canadian GEM instead of the GFS-backed
    # best_match default (see header note)
    "&models=ecmwf_ifs025,gem_seamless"
    % (CFG["LAT"], CFG["LON"])
)
WEATHER_MODELS = ("ecmwf_ifs025", "gem_seamless")
try:
    _lat, _lon = float(CFG["LAT"]), float(CFG["LON"])
except ValueError:
    _lat, _lon = 51.05, -114.07
ALERT_URL = (
    "https://api.weather.gc.ca/collections/weather-alerts/items"
    "?f=json&limit=20&skipGeometry=true&bbox=%.3f,%.3f,%.3f,%.3f"
    % (_lon - 0.05, _lat - 0.03, _lon + 0.05, _lat + 0.03)
)


def find_tool(name, extra_paths):
    for p in extra_paths:
        if os.path.isfile(p) and os.access(p, os.X_OK):
            return p
    for d in os.environ.get("PATH", "").split(":"):
        p = os.path.join(d, name)
        if os.path.isfile(p) and os.access(p, os.X_OK):
            return p
    return None


FBINK = os.environ.get("FBINK") or find_tool(
    "fbink", [os.path.join(DIR, "fbink"), "/usr/bin/fbink",
              "/usr/local/stuff/bin/fbink"])
CURL = os.environ.get("CURL") or find_tool(
    "curl", ["/usr/bin/curl", "/usr/local/stuff/bin/curl"])


# ---------------------------------------------------------------- fetching

def ensure_wifi():
    """Run the Wi-Fi watchdog before every fetch (not in test mode).

    Kobo idles Wi-Fi off / power-save can leave a stale IP that passes
    Nickel's icon check but no traffic; the watchdog ping-checks real
    connectivity and reconnects (soft, then hard reset of the Wi-Fi
    stack) only when needed.
    """
    if TEST:
        return
    script = os.path.join(DIR, "ensure_wifi.sh")
    if not os.path.isfile(script):
        return
    try:
        res = subprocess.run(["/bin/sh", script], capture_output=True,
                             text=True, timeout=90)
        for line in (res.stdout or "").splitlines():
            line = line.strip()
            if line:
                log("wifi: " + line[:120])
    except Exception as e:  # watchdog must never kill the dashboard
        log("wifi: watchdog error %s" % e)


def curl_fetch(url, label, required=None):
    """Fetch URL with plain curl flags; return body text or None.

    Logs the curl exit code on failure — never the URL (calendar URLs
    are secrets). TLS verification is left on: on this Kobo plain curl
    verifies fine (proven by Google's version fetching successfully).
    """
    if not CURL:
        log("%s fetch failed: no curl found (install KoboStuff)" % label)
        return None
    try:
        res = subprocess.run(
            [CURL, "-fsSL", "--max-time", "20", "-A", "KoboDashboard/1.0", url],
            capture_output=True, text=True, timeout=30)
    except Exception as e:
        log("%s fetch failed: %s (keeping cache)" % (label, e))
        return None
    if res.returncode != 0 or not res.stdout:
        err = (res.stderr or "").strip().splitlines()
        log("%s fetch failed rc=%d%s (keeping cache)"
            % (label, res.returncode, (": " + err[0][:90]) if err else ""))
        return None
    if required and required not in res.stdout:
        log("%s: unexpected content, not cached (keeping cache)" % label)
        return None
    return res.stdout


def cache_read(name):
    try:
        with open(os.path.join(CACHE, name), "r", encoding="utf-8",
                  errors="ignore") as f:
            return f.read()
    except OSError:
        return None


def cache_write(name, text):
    try:
        os.makedirs(CACHE, exist_ok=True)
        tmp = os.path.join(CACHE, name + ".tmp")
        with open(tmp, "w", encoding="utf-8") as f:
            f.write(text)
        os.replace(tmp, os.path.join(CACHE, name))
    except OSError:
        pass


# ---------------------------------------------------------------- weather

WMO_TEXT = {
    0: "Clear sky", 1: "Mostly clear", 2: "Partly cloudy", 3: "Overcast",
    45: "Fog", 48: "Fog", 51: "Drizzle", 53: "Drizzle", 55: "Drizzle",
    56: "Freezing drizzle", 57: "Freezing drizzle",
    61: "Light rain", 63: "Rain", 65: "Heavy rain",
    66: "Freezing rain", 67: "Freezing rain",
    71: "Light snow", 73: "Snow", 75: "Heavy snow", 77: "Snow grains",
    80: "Rain showers", 81: "Rain showers", 82: "Heavy showers",
    85: "Snow showers", 86: "Snow showers",
    95: "Thunderstorm", 96: "Thunderstorm, hail", 99: "Thunderstorm, hail",
}


def _parse_iso_local(value):
    try:
        return datetime.fromisoformat(value).replace(tzinfo=LOCAL_TZ)
    except (TypeError, ValueError):
        return None


def _model_series(section, field):
    """Per-model lists for a field, e.g. temperature_2m_ecmwf_ifs025
    and temperature_2m_gem_seamless. Falls back to the unsuffixed
    field (single-model JSON cached by <=v10)."""
    series = [section[field + "_" + m] for m in WEATHER_MODELS
              if isinstance(section.get(field + "_" + m), list)]
    if not series and isinstance(section.get(field), list):
        series = [section[field]]
    return series


def _avg_at(series, i):
    """Mean of series[*][i] over the models that have a value."""
    vals = [s[i] for s in series
            if i < len(s) and s[i] is not None]
    return sum(vals) / len(vals) if vals else None


def parse_weather(body):
    """Open-Meteo JSON -> dict(temp, feels, code, today=(hi,lo,rain),
    sunrise, sunset, hourly=[(datetime, temp, rain, code), ...]).

    v11: two-model (ECMWF + GEM) means for temp/feels/hi/lo/rain/
    hourly temps; weather code from ECMWF ("current" only carries
    the first model), sunrise/sunset from GEM. Current temp/feels
    come from the current hour's hourly values so both models count.

    Hourly slots are +3/+6/+9/+12h from the current hour (floored),
    so they cross midnight correctly with forecast_days=2.
    """
    data = json.loads(body)
    cur = data["current"]
    daily = data["daily"]
    hi = _avg_at(_model_series(daily, "temperature_2m_max"), 0)
    lo = _avg_at(_model_series(daily, "temperature_2m_min"), 0)
    rain = _avg_at(_model_series(daily, "precipitation_probability_max"), 0)
    today = (
        round(hi) if hi is not None else 0,
        round(lo) if lo is not None else 0,
        int(round(rain)) if rain is not None else 0,
    )
    # sunrise/sunset: prefer GEM's, then ECMWF's, then unsuffixed
    def _sun(field):
        for key in (field + "_gem_seamless", field + "_ecmwf_ifs025", field):
            vals = daily.get(key) or []
            if vals and vals[0]:
                return _parse_iso_local(vals[0])
        return None
    sunrise = _sun("sunrise")
    sunset = _sun("sunset")

    hourly = data.get("hourly") or {}
    temp_s = _model_series(hourly, "temperature_2m")
    feels_s = _model_series(hourly, "apparent_temperature")
    rain_s = _model_series(hourly, "precipitation_probability")
    code_s = _model_series(hourly, "weather_code")
    by_time = {}
    for i, t in enumerate(hourly.get("time") or []):
        dt = _parse_iso_local(t)
        if dt is None:
            continue
        temp = _avg_at(temp_s, i)
        rain_h = _avg_at(rain_s, i)
        code = code_s[0][i] if code_s and i < len(code_s[0]) else None
        by_time[dt] = (
            dt,
            round(temp) if temp is not None else None,
            int(round(rain_h)) if rain_h is not None else 0,
            int(code) if code is not None else None,
            _avg_at(feels_s, i),
        )
    base = now_local().replace(minute=0, second=0, microsecond=0)
    slots = []
    for h in (3, 6, 9, 12):
        slot = by_time.get(base + timedelta(hours=h))
        if slot is not None:
            slots.append(slot[:4])
    # current temp/feels: two-model mean for the current hour,
    # falling back to the "current" block (first model only)
    now_slot = by_time.get(base)
    if now_slot is not None and now_slot[1] is not None:
        temp_now = now_slot[1]
        feels_now = (round(now_slot[4]) if now_slot[4] is not None
                     else round(cur["apparent_temperature"]))
    else:
        temp_now = round(cur["temperature_2m"])
        feels_now = round(cur["apparent_temperature"])
    return {
        "temp": temp_now,
        "feels": feels_now,
        "code": int(cur["weather_code"]),
        "today": today,
        "sunrise": sunrise,
        "sunset": sunset,
        "hourly": slots,
    }


# ---------------------------------------------------------------- ICS

WEEKDAYS = {"MO": 0, "TU": 1, "WE": 2, "TH": 3, "FR": 4, "SA": 5, "SU": 6}


def unfold_ics(text):
    lines = []
    for raw in text.replace("\r\n", "\n").replace("\r", "\n").split("\n"):
        if raw[:1] in (" ", "\t") and lines:
            lines[-1] += raw[1:]
        elif raw.strip():
            lines.append(raw.rstrip())
    return lines


def parse_ics_dt(value, params):
    """Return (aware datetime in LOCAL_TZ, all_day_bool) or (None, False)."""
    value = value.strip()
    if params.get("VALUE") == "DATE" or re.fullmatch(r"\d{8}", value):
        try:
            d = datetime.strptime(value, "%Y%m%d").date()
        except ValueError:
            return None, False
        return datetime.combine(d, dtime.min, tzinfo=LOCAL_TZ), True
    m = re.fullmatch(r"(\d{8})T(\d{6})(Z?)", value)
    if not m:
        return None, False
    try:
        naive = datetime.strptime(m.group(1) + m.group(2), "%Y%m%d%H%M%S")
    except ValueError:
        return None, False
    if m.group(3) == "Z":
        return naive.replace(tzinfo=timezone.utc).astimezone(LOCAL_TZ), False
    tzid = params.get("TZID", "")
    tz = LOCAL_TZ
    if tzid and tzid != LOCAL_TZ_NAME and ZoneInfo is not None:
        try:
            tz = ZoneInfo(tzid)
        except Exception:
            tz = LOCAL_TZ  # unknown TZID: treat as local wall time
    return naive.replace(tzinfo=tz).astimezone(LOCAL_TZ), False


def parse_rrule(value):
    rule = {}
    for part in value.split(";"):
        if "=" in part:
            k, v = part.split("=", 1)
            rule[k.strip().upper()] = v.strip()
    return rule


def parse_duration(value):
    """ICS DURATION (e.g. PT1H30M, P1D, P1W) -> timedelta, else None."""
    m = re.fullmatch(
        r"P(?:(\d+)W|(?:(\d+)D)?(?:T(?:(\d+)H)?(?:(\d+)M)?(?:(\d+)S)?)?)",
        value.strip().upper())
    if not m:
        return None
    weeks, days, hours, minutes, seconds = (
        int(g) if g else 0 for g in m.groups())
    return timedelta(weeks=weeks, days=days, hours=hours,
                     minutes=minutes, seconds=seconds)


def expand_event(start, all_day, rule, exdates, window_start, window_end,
                 duration=timedelta(0)):
    """Yield occurrence datetimes of one event inside [window_start, window_end)."""
    if not rule or rule.get("FREQ") not in ("DAILY", "WEEKLY"):
        # one-off (or MONTHLY/YEARLY, not expanded — first occurrence only)
        if start < window_end and start + duration > window_start \
                and start not in exdates:
            yield start
        return
    freq = rule["FREQ"]
    interval = max(1, int(rule.get("INTERVAL", "1") or 1))
    count = int(rule["COUNT"]) if rule.get("COUNT", "").isdigit() else None
    until = None
    if rule.get("UNTIL"):
        until, _ = parse_ics_dt(rule["UNTIL"], {})
        if until is not None and re.fullmatch(r"\d{8}", rule["UNTIL"].strip()):
            until = until + timedelta(days=1)  # DATE UNTIL is inclusive
    byday = None
    if rule.get("BYDAY"):
        byday = sorted({WEEKDAYS[d[-2:]] for d in rule["BYDAY"].split(",")
                        if d[-2:] in WEEKDAYS})
    if freq == "WEEKLY" and not byday:
        byday = [start.weekday()]

    produced = 0
    # iterate day by day from DTSTART's date; window is only 4 days but
    # COUNT needs counting from the beginning. Cap iterations for safety.
    day = start.date()
    hard_stop = window_end.date() + timedelta(days=1)
    while day <= hard_stop and (day - start.date()).days < 3650:
        if freq == "DAILY":
            match = (day - start.date()).days % interval == 0
            if match and byday:
                match = day.weekday() in byday
        else:  # WEEKLY
            weeks = ((day - timedelta(days=day.weekday()))
                     - (start.date() - timedelta(days=start.weekday()))).days // 7
            match = weeks % interval == 0 and day.weekday() in byday \
                and day >= start.date()
        if match:
            occ = datetime.combine(day, start.timetz())
            if occ >= start:
                if until is not None and occ >= until:
                    return
                produced += 1
                if count is not None and produced > count:
                    return
                if occ < window_end and occ + duration > window_start \
                        and occ not in exdates:
                    yield occ
        day += timedelta(days=1)


def parse_ics(text, today):
    """Return sorted [(day_offset, time_label, title, end)] for
    today..today+3, including still-running events that started
    before today (offset clamped to 0). Filtering out events that
    have already ended happens at draw time (v12)."""
    window_start = datetime.combine(today, dtime.min, tzinfo=LOCAL_TZ)
    window_end = window_start + timedelta(days=4)
    events = []
    current = None
    for line in unfold_ics(text):
        if line == "BEGIN:VEVENT":
            current = {"exdates": set()}
            continue
        if line == "END:VEVENT":
            if current and current.get("start") and not current.get("cancelled"):
                if current.get("end") is not None:
                    duration = current["end"] - current["start"]
                elif current.get("duration") is not None:
                    duration = current["duration"]
                elif current["all_day"]:
                    duration = timedelta(days=1)
                else:
                    duration = timedelta(0)
                if duration < timedelta(0):
                    duration = timedelta(0)
                for occ in expand_event(current["start"], current["all_day"],
                                        current.get("rrule"),
                                        current["exdates"],
                                        window_start, window_end, duration):
                    offset = max(0, (occ.date() - today).days)
                    label = "All day" if current["all_day"] else occ.strftime("%H:%M")
                    events.append((offset, 0 if current["all_day"] else 1,
                                   occ, label,
                                   current.get("summary", "(no title)"),
                                   occ + duration))
            current = None
            continue
        if current is None or ":" not in line:
            continue
        name_params, _, value = line.partition(":")
        parts = name_params.split(";")
        name = parts[0].upper()
        params = {}
        for p in parts[1:]:
            if "=" in p:
                k, v = p.split("=", 1)
                params[k.upper()] = v.strip('"')
        if name == "DTSTART":
            current["start"], current["all_day"] = parse_ics_dt(value, params)
        elif name == "DTEND":
            current["end"], _ = parse_ics_dt(value, params)
        elif name == "DURATION":
            current["duration"] = parse_duration(value)
        elif name == "SUMMARY":
            current["summary"] = (value.replace("\\,", ",").replace("\\;", ";")
                                  .replace("\\n", " ").replace("\\\\", "\\").strip())
        elif name == "STATUS":
            current["cancelled"] = value.strip().upper() == "CANCELLED"
        elif name == "RRULE":
            current["rrule"] = parse_rrule(value)
        elif name == "EXDATE":
            for v in value.split(","):
                dt, _ = parse_ics_dt(v, params)
                if dt is not None:
                    current["exdates"].add(dt)
    events.sort(key=lambda e: (e[0], e[1], e[2], e[4]))
    return [(off, label, title, end)
            for off, _, _, label, title, end in events]


def parse_alerts(body, now):
    """GeoMet weather-alerts GeoJSON -> banner text or None.

    Only active warning/watch alerts count (advisories/statements
    are too minor to break the clean layout). Highest severity
    first: warning before watch, then red > orange > yellow.
    """
    data = json.loads(body)
    rank_type = {"warning": 0, "watch": 1}
    rank_colour = {"red": 0, "orange": 1, "yellow": 2}
    found = []
    for feat in data.get("features") or []:
        p = feat.get("properties") or {}
        atype = (p.get("alert_type") or "").lower()
        if atype not in rank_type:
            continue
        if (p.get("status_en") or "").lower() == "ended":
            continue
        end = None
        for key in ("event_end_datetime", "expiration_datetime"):
            raw = p.get(key)
            if raw:
                try:
                    end = datetime.strptime(
                        raw[:19], "%Y-%m-%dT%H:%M:%S").replace(
                        tzinfo=timezone.utc).astimezone(LOCAL_TZ)
                    break
                except ValueError:
                    pass
        if end is not None and end <= now:
            continue
        name = (p.get("alert_name_en") or atype).strip().title()
        found.append((rank_type[atype],
                      rank_colour.get((p.get("risk_colour_en") or "").lower(), 3),
                      name, end))
    if not found:
        return None
    found.sort(key=lambda a: (a[0], a[1], a[2]))
    _, _, name, end = found[0]
    text = name
    if end is not None:
        # v14: an expiry on a later day needs its weekday, else
        # "until 12:30 PM" seen at 4 PM looks expired-but-stuck
        # (the 2026-12-17 wind warning actually ended Fri noon).
        if end.date() != now.date():
            text += " until %s %s" % (end.strftime("%a"), fmt12(end))
        else:
            text += " until " + fmt12(end)
    if len(found) > 1:
        text += "  (+%d more)" % (len(found) - 1)
    return text


# ---------------------------------------------------------------- data cycle

def today_local():
    override = os.environ.get("DASH_TODAY")
    if override:
        return datetime.strptime(override, "%Y-%m-%d").date()
    return now_local().date()


UPDATE_PENDING = os.path.join(CACHE, "update_pending")
_last_update_check = 0.0


def maybe_self_update():
    """v15 self-update; see header. No-op unless UPDATE_URL is set.

    On a successful swap this re-executes the process and never
    returns. Every failure path just logs and keeps running the
    current version."""
    global _last_update_check
    url = (CFG.get("UPDATE_URL") or "").strip()
    if not url or TEST:
        return
    now = time.time()
    if now - _last_update_check < 6 * 3600:
        return
    _last_update_check = now
    body = curl_fetch(url, "update manifest", required='"version"')
    if not body:
        return
    try:
        manifest = json.loads(body)
        version = int(manifest["version"])
        code_url = str(manifest["url"])
        sha = str(manifest["sha256"]).lower()
    except Exception as e:
        log("update manifest invalid: %s" % e)
        return
    if version <= DASH_VERSION:
        log("update check: v%d is current (manifest v%d)"
            % (DASH_VERSION, version))
        return
    log("update available: v%d -> v%d, downloading"
        % (DASH_VERSION, version))
    code = curl_fetch(code_url, "update code",
                      required="DASH_VERSION = %d" % version)
    if not code:
        return
    digest = hashlib.sha256(code.encode("utf-8")).hexdigest()
    if digest != sha:
        log("update aborted: sha256 mismatch (manifest %s..., got %s...)"
            % (sha[:12], digest[:12]))
        return
    try:
        compile(code, "dashboard.py", "exec")
    except SyntaxError as e:
        log("update aborted: syntax error in v%d: %s" % (version, e))
        return
    target = os.path.join(DIR, "dashboard.py")
    try:
        with open(target, encoding="utf-8") as f:
            current = f.read()
        with open(target + ".bak", "w", encoding="utf-8") as f:
            f.write(current)
        os.makedirs(CACHE, exist_ok=True)
        with open(UPDATE_PENDING, "w") as f:
            f.write(str(version))
        tmp = target + ".new"
        with open(tmp, "w", encoding="utf-8") as f:
            f.write(code)
        os.replace(tmp, target)
    except OSError as e:
        log("update aborted: cannot write new version: %s" % e)
        return
    log("updated to v%d, restarting" % version)
    try:
        os.execv(sys.executable, [sys.executable, target])
    except OSError as e:
        log("update restart failed (%s); new version runs on next start" % e)


# Statutory holidays only (v17). Canada: Alberta's statutory list
# (Family Day is computed separately — Google's feed omits it).
# Taiwan: national holidays; 補假 (make-up) days of these count too.
STATUTORY_CA = {
    "New Year's Day", "Good Friday", "Victoria Day", "Canada Day",
    "Labour Day", "Thanksgiving Day", "Remembrance Day",
    "Christmas Day",
}
STATUTORY_TW = {
    "中華民國開國紀念日/元旦", "農曆除夕", "農曆春節", "農曆春節假日",
    "和平紀念日", "兒童節", "清明節", "勞動節", "端午節", "中秋節",
    "教師節", "台灣光復節", "中華民國國慶日", "行憲紀念日",
}


def is_statutory_holiday(tag, title):
    if tag == "CA":
        return title in STATUTORY_CA
    if title in STATUTORY_TW:
        return True
    return title.endswith("補假") and title[:-2] in STATUTORY_TW


def refresh_data():
    """Fetch weather + calendars; keep last good cache on failure.

    Returns (weather_dict_or_None, events_list, stale_bool, stale_what).
    """
    ensure_wifi()
    maybe_self_update()
    stale_what = []

    weather = None
    body = None
    if os.environ.get("WEATHER_JSON"):
        try:
            with open(os.environ["WEATHER_JSON"], encoding="utf-8") as f:
                body = f.read()
        except OSError:
            body = None
    else:
        body = curl_fetch(WEATHER_URL, "weather", required='"current"')
        if body:
            cache_write("weather.json", body)
    if not body:
        body = cache_read("weather.json")
        stale_what.append("weather")
    if body:
        try:
            weather = parse_weather(body)
        except Exception as e:
            log("weather parse failed: %s" % e)
            if "weather" not in stale_what:
                stale_what.append("weather")

    events = []
    today = today_local()
    if os.environ.get("ICS_FILE"):
        try:
            with open(os.environ["ICS_FILE"], encoding="utf-8",
                      errors="ignore") as f:
                events = parse_ics(f.read(), today)
        except OSError:
            pass
    else:
        for n, key in ((1, "ICS_URL_1"), (2, "ICS_URL_2")):
            url = CFG.get(key, "")
            if not url:
                continue
            body = curl_fetch(url, "calendar %d" % n,
                              required="BEGIN:VCALENDAR")
            if body:
                cache_write("cal%d.ics" % n, body)
            else:
                body = cache_read("cal%d.ics" % n)
                stale_what.append("calendar %d" % n)
            if body:
                try:
                    events.extend(parse_ics(body, today))
                except Exception as e:
                    log("calendar %d parse failed: %s" % (n, e))
        events.sort(key=lambda e: (e[0], e[1] != "All day", e[1], e[2]))

    # v16: Canada + Taiwan holidays from Google's public feeds.
    if str(CFG.get("HOLIDAYS", "1")).strip() != "0":
        for tag, cache_name, default_url in (
            ("CA", "hol_ca.ics",
             "https://calendar.google.com/calendar/ical/"
             "en.canadian%23holiday%40group.v.calendar.google.com"
             "/public/basic.ics"),
            ("TW", "hol_tw.ics",
             "https://calendar.google.com/calendar/ical/"
             "zh-tw.taiwan%23holiday%40group.v.calendar.google.com"
             "/public/basic.ics"),
        ):
            url = CFG.get("HOLIDAYS_" + tag, "") or default_url
            body = curl_fetch(url, "holidays " + tag,
                              required="BEGIN:VCALENDAR")
            if body:
                cache_write(cache_name, body)
            else:
                body = cache_read(cache_name)
            if body:
                try:
                    for offset, label, title, end in parse_ics(body, today):
                        title = title.replace(" (regional holiday)", "")
                        if not is_statutory_holiday(tag, title):
                            continue
                        events.append((offset, label,
                                       "%s · %s" % (tag, title), end))
                except Exception as e:
                    log("holidays %s parse failed: %s" % (tag, e))
        # Alberta Family Day is missing from Google's Canada feed;
        # compute it (3rd Monday of February).
        for year in (today.year, today.year + 1):
            feb1 = date(year, 2, 1)
            first_monday = feb1 + timedelta(days=(7 - feb1.weekday()) % 7)
            family_day = first_monday + timedelta(days=14)
            offset = (family_day - today).days
            if 0 <= offset < 4:
                end = datetime(family_day.year, family_day.month,
                               family_day.day, tzinfo=LOCAL_TZ) \
                    + timedelta(days=1)
                events.append((offset, "All day",
                               "CA · Family Day", end))
        events.sort(key=lambda e: (e[0], e[1] != "All day", e[1], e[2]))

    # v13: Environment Canada alert banner. Failure here must not
    # mark the whole dashboard stale or trigger minute retries;
    # fall back to the cached response (expired alerts are filtered
    # in parse_alerts, so a stale cache cannot resurrect a banner).
    alert = None
    abody = None
    if os.environ.get("ALERT_JSON"):
        try:
            with open(os.environ["ALERT_JSON"], encoding="utf-8") as f:
                abody = f.read()
        except OSError:
            abody = None
    else:
        abody = curl_fetch(ALERT_URL, "alerts", required='"features"')
        if abody:
            cache_write("alerts.json", abody)
    if not abody:
        abody = cache_read("alerts.json")
    if abody:
        try:
            alert = parse_alerts(abody, now_local())
        except Exception as e:
            log("alert parse failed: %s" % e)

    stale = bool(stale_what)
    if not stale:
        cache_write("updated.txt", fmt12(now_local()))
    log("fetch done: weather=%s events=%d alert=%s stale=%s%s"
        % ("ok" if weather else "none", len(events),
           alert or "none", stale,
           (" (%s)" % " + ".join(stale_what)) if stale else ""))
    return weather, events, stale, " + ".join(stale_what), alert


# ---------------------------------------------------------------- drawing

def fbink(args):
    cmd = [FBINK or "fbink", "-q"] + args
    if TEST:
        print("FBINK:", " ".join(cmd))
        return
    try:
        subprocess.run(cmd, timeout=15)
    except Exception as e:
        log("fbink error: %s" % e)


def tt(px, top, left, text, bold=False, center=False, invert=False):
    # NOTE: never use padding=BOTH here — it pads the text background
    # vertically too, painting white over sections below the text
    # (the v6 disappearing-weather/calendar bug). Explicit colors,
    # like Google's working renderer.
    # v10: callers pass px in the old DejaVu scale. FBInk uses
    # stbtt_ScaleForPixelHeight (px = ascent-to-descent height), and
    # Noto Sans TC's ascent-descent is 1.448 em vs DejaVu's 1.164 em,
    # so scale up by the ratio to keep glyphs the same on-screen size.
    px = int(round(px * 1.448 / 1.164))
    style = "BOLD" if bold else "REGULAR"
    bg, fg = ("BLACK", "WHITE") if invert else ("WHITE", "BLACK")
    # "--" stops fbink's getopt from eating text that starts with "-"
    # (negative temps like "-5°" silently vanished without it; same
    # protection for event titles starting with "-").
    if center:
        spec = ("regular=%s,bold=%s,px=%d,top=%d,left=0,right=0,"
                "style=%s" % (FONT_R, FONT_B, px, top, style))
        fbink(["-B", bg, "-C", fg, "-m", "-t", spec, "--", text])
    else:
        spec = ("regular=%s,bold=%s,px=%d,top=%d,left=%d,right=40,"
                "style=%s" % (FONT_R, FONT_B, px, top, left, style))
        fbink(["-B", bg, "-C", fg, "-t", spec, "--", text])


def divider(y):
    fbink(["-B", "BLACK", "-k", "top=%d,left=80,width=1104,height=4" % y])


BANNER_H = 76


def draw_banner(alert):
    fbink(["-B", "BLACK", "-k",
           "top=0,left=0,width=1264,height=%d" % BANNER_H])
    tt(44, 16, 0, alert, bold=True, center=True, invert=True)


def draw_clock(now, alert=None):
    fbink(["-B", "WHITE", "-k", "top=0,left=0,width=1264,height=400"])
    if alert:
        # banner across the top; clock/date compress below it
        draw_banner(alert)
        tt(200, BANNER_H + 6, 0, fmt12(now), bold=True, center=True)
        tt(56, 302, 0, "%s, %s %d" % (now.strftime("%A"),
                                      now.strftime("%B"), now.day),
           center=True)
    else:
        tt(200, 30, 0, fmt12(now), bold=True, center=True)
        tt(64, 280, 0, "%s, %s %d" % (now.strftime("%A"),
                                      now.strftime("%B"), now.day),
           center=True)
    divider(400)


def night_hours():
    try:
        return int(CFG.get("NIGHT_START", 23)) % 24, \
            int(CFG.get("NIGHT_END", 6)) % 24
    except (TypeError, ValueError):
        return 23, 6


def is_night(now):
    start, end = night_hours()
    if start == end:
        return False
    if start < end:
        return start <= now.hour < end
    return now.hour >= start or now.hour < end


def draw_night(now, weather, alert):
    """v13 night mode: big clock, date, one temperature line."""
    if alert:
        draw_banner(alert)
    tt(260, 520, 0, fmt12(now), bold=True, center=True)
    tt(64, 880, 0, "%s, %s %d" % (now.strftime("%A"),
                                  now.strftime("%B"), now.day),
       center=True)
    if weather:
        tt(56, 990, 0, "%s %d°C · Feels like %d°C"
           % (CFG["CITY"], weather["temp"], weather["feels"]),
           center=True)
    log("render %s night mode alert=%s"
        % (now.strftime("%H:%M"), alert or "none"))


def day_label(today, offset):
    d = today + timedelta(days=offset)
    name = "Today" if offset == 0 else d.strftime("%a")
    return "%s %s %d" % (name, d.strftime("%b"), d.day)


def truncate_title(title, max_units=40):
    """Fit an event title in the schedule column (x=330..1224 at
    px=48, ~894 px wide). CJK/fullwidth glyphs advance a full em
    (~41 px at this size), Latin about half that, so count CJK as
    2 units and everything else as 1; 40 units stays inside the
    column for both scripts. Without this a long Chinese title
    would wrap onto the next row (FBInk line-breaks at right=40)."""
    units = 0
    for i, ch in enumerate(title):
        units += 2 if unicodedata.east_asian_width(ch) in ("W", "F") else 1
        if units > max_units:
            return title[:i].rstrip() + "…"
    return title


def draw_full(weather, events, stale, stale_what, flash=False, alert=None):
    """Redraw ALL sections. Called every minute from cached data, so a
    partial-redraw quirk can never leave sections erased. flash=True
    does the GC16 full-flash refresh (hourly, clears ghosting);
    otherwise a plain white clear + redraw."""
    now = now_local()
    today = today_local()
    if flash:
        fbink(["-f", "-c"])
    else:
        fbink(["-B", "WHITE", "-k", "top=0,left=0,width=1264,height=1680"])
    if is_night(now):
        draw_night(now, weather, alert)
        return
    draw_clock(now, alert)

    # --- compact weather block (y 410..910, mockup_en_v3) ---
    if weather:
        tt(72, 440, 80, CFG["CITY"], bold=True)
        temp_str = "%d°C" % weather["temp"]
        # right-align big temp: Noto Sans TC Bold advances (em) are
        # digit 0.59, "-" 0.36, "°" 0.40, "C" 0.66; glyph em size on
        # screen is px/1.164 in the old DejaVu scale tt() expects
        adv = {"-": 0.36, "°": 0.40, "C": 0.66}
        em_w = sum(adv.get(c, 0.59) for c in temp_str)
        tt(120, 410, int(1184 - em_w * 120 / 1.164),
           temp_str, bold=True)
        tt(50, 540, 80, "%s · Feels like %d°C"
           % (WMO_TEXT.get(weather["code"], "—"), weather["feels"]))
        hi, lo, rain = weather["today"]
        tt(50, 610, 80, "High %d°C / Low %d°C · Rain %d%%" % (hi, lo, rain))
        if weather.get("sunrise") and weather.get("sunset"):
            tt(50, 680, 80, "Sunrise %s · Sunset %s"
               % (fmt12(weather["sunrise"]), fmt12(weather["sunset"])))
        # next 12 hours: +3/+6/+9/+12h slots, time label over temp
        for i, (dt, temp, _rain, _code) in enumerate(weather["hourly"][:4]):
            x = 80 + i * 285
            tt(46, 760, x, fmt12_hour(dt))
            tt(52, 820, x, "%d°" % temp if temp is not None else "--°",
               bold=True)
    else:
        tt(56, 560, 0, "Weather unavailable", center=True)
        tt(44, 640, 0, "(check Wi-Fi)", center=True)
    divider(910)

    # --- schedule grouped by day: today + next 3 days, ~8 rows ---
    tt(60, 950, 80, "Schedule")
    by_day = {d: [] for d in range(4)}
    for offset, label, title, end in events:
        # v12: hide events that have already ended (ongoing and
        # all-day-today events have end > now, so they stay)
        if end is not None and end <= now:
            continue
        if 0 <= offset < 4:
            by_day[offset].append((label, title))
    # if nothing remains today, skip the Today header entirely
    days = [d for d in range(4) if d > 0 or by_day[d]]
    total_rows = sum(1 + max(1, len(by_day[d])) for d in days)
    max_rows = 8
    content_max = max_rows - 1 if total_rows > max_rows else max_rows
    y, shown = 1030, 0
    for d in days:
        if shown >= content_max:
            break
        tt(50, y, 80, day_label(today, d), bold=True)
        y += 68
        shown += 1
        rows = by_day[d] or [("—", "No events")]
        for label, title in rows:
            if shown >= content_max:
                break
            tt(48, y, 120, label)
            tt(48, y, 330, truncate_title(title))
            y += 68
            shown += 1
    if total_rows > shown:
        tt(44, y, 120, "+%d more" % (total_rows - shown))

    # footer: last successful update / stale marker naming the source
    upd = (cache_read("updated.txt") or "").strip()
    m = re.fullmatch(r"(\d{1,2}):(\d{2})", upd)  # legacy 24h cache
    if m:
        upd = fmt12(datetime(2000, 1, 1, int(m.group(1)), int(m.group(2))))
    if stale:
        tt(36, 1600, 80, "Offline: %s — retrying%s"
           % (stale_what or "data", (" (updated %s)" % upd) if upd else ""))
    elif upd:
        tt(36, 1600, 80, "Updated %s" % upd)
    log("render %s flash=%s weather=%s events=%d stale=%s"
        % (now.strftime("%H:%M"), flash,
           "ok" if weather else "none", len(events), stale))


# ---------------------------------------------------------------- main

def main():
    os.makedirs(CACHE, exist_ok=True)
    if TEST:
        weather, events, stale, stale_what, alert = refresh_data()
        print("== weather ==")
        print(weather)
        print("== events (today + 3 days, grouped) ==")
        for offset, label, title, end in events:
            print("%d\t%s\t%s\tends %s" % (offset, label, title,
                  end.strftime("%m-%d %H:%M") if end else "-"))
        print("ALERT=%s" % alert)
        print("STALE=%s STALE_WHAT=%s" % (stale, stale_what))
        print("== cycle 1: initial full draw (flash) ==")
        draw_full(weather, events, stale, stale_what, flash=True, alert=alert)
        print("== cycle 2: minute refresh from cache (no fetch) ==")
        draw_full(weather, events, stale, stale_what, alert=alert)
        print("== cycle 3: failed-fetch refresh (last-good kept) ==")
        draw_full(weather, events, True,
                  "weather + calendar 1 + calendar 2", alert=alert)
        return 0

    with open(PID_PATH, "w") as f:
        f.write(str(os.getpid()))

    def handle_term(signum, frame):
        try:
            with open("/sys/power/wake_unlock", "w") as f:
                f.write("dashboard")
        except OSError:
            pass
        try:
            os.remove(PID_PATH)
        except OSError:
            pass
        sys.exit(0)

    signal.signal(signal.SIGTERM, handle_term)
    signal.signal(signal.SIGINT, handle_term)
    try:  # best-effort wake lock, harmless if node doesn't exist
        with open("/sys/power/wake_lock", "w") as f:
            f.write("dashboard")
    except OSError:
        pass

    log("dashboard v%d started (python=%s fbink=%s curl=%s)"
        % (DASH_VERSION, sys.executable, FBINK or "none", CURL or "none"))
    weather, events, stale, stale_what, alert = refresh_data()
    draw_full(weather, events, stale, stale_what, flash=True, alert=alert)
    # reaching here means this version runs: clear the self-update
    # marker so start.sh does not roll back on the next manual start
    try:
        os.remove(UPDATE_PENDING)
    except OSError:
        pass
    last_fetch = time.time()
    hour = datetime.now(LOCAL_TZ).hour
    while True:
        # sleep until just after the next minute boundary
        time.sleep(62 - datetime.now(LOCAL_TZ).second)
        now = datetime.now(LOCAL_TZ)
        interval = 60 if stale else 900  # retry failed fetch after ~1 min
        if time.time() - last_fetch >= interval:
            weather, events, stale, stale_what, alert = refresh_data()
            last_fetch = time.time()
        # Full redraw of ALL sections every minute from cached data.
        # Never a clock-only partial redraw: that erased the weather /
        # schedule sections on this device (v6 bug). Hourly flash
        # refresh clears ghosting.
        flash = now.hour != hour
        hour = now.hour
        draw_full(weather, events, stale, stale_what, flash=flash, alert=alert)


if __name__ == "__main__":
    sys.exit(main())
