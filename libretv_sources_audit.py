#!/usr/bin/env python3
# -*- coding: utf-8 -*-
r"""Audit LibreTV source catalogs and create a flat, ranked source list.

Only Python's standard library is used. The script checks API/list metadata,
not video files or playback URLs.

Examples (PowerShell):
  Put all input JSON files in .\input\, then run:
  python .\libretv_sources_audit.py
  Results are written to .\output\libretv-sources.json and the audit CSV.

Repeated --input arguments can override automatic input discovery.

Default catalogs include the user's current GitHub source list and a public
community candidate list. JSON subscriptions are flattened into individual
sources; the subscription/bundle URL itself is never emitted.
"""

from __future__ import annotations

import argparse
import csv
from datetime import datetime
import ipaddress
import json
import re
import shutil
import socket
import statistics
import sys
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from typing import Any
from urllib.error import HTTPError, URLError
from urllib.parse import parse_qsl, urlencode, urlsplit, urlunsplit
from urllib.request import Request, urlopen

DEFAULT_CATALOGS = [
    "https://raw.githubusercontent.com/LiubeibeiLiu/libretv-sources/main/libretv-sources.json",
    "https://raw.githubusercontent.com/haojun19980728-prog/libretv-source-list/main/libretv-sources.json",
]
BASELINE_CATALOGS = {DEFAULT_CATALOGS[0].rstrip("/").lower()}
USER_AGENT = "LibreTV-Source-Auditor/1.1"
MAX_BODY_BYTES = 512 * 1024
MAX_CATALOGS = 50
MAX_CATALOG_DEPTH = 2
MAX_CANDIDATES = 1000

# Unicode escapes keep this file safe across Windows console/code-page settings.
PORN_RE = re.compile(
    r"\u827e\u65e6\u5f71\u89c6|\u68ee\u6797\u8d44\u6e90|\u4e1d\u889c\u8d44\u6e90|\u5c0f\u9ec4\u4eba|"
    r"\u8272\u60c5|\u9ec4\u7247|\u8272\u7247|\u65e0\u7801|\u6210\u4eba\u8272\u60c5|"
    r"\u9ebb\u8c46\u4f20\u5a92|\u0041\u0056\u8d44\u6e90|\u0041\u7247|"
    r"\bporn\b|\bxxx\b|\bhentai\b|\bjav\b|\buncensored\b|\bswag\b",
    re.IGNORECASE,
)
VOD_URL_RE = re.compile(
    r"/provide/vod(?:/|[?#]|$)|apijson\.php|/api_mac\d*\.php|/vod/json(?:\.html)?(?:[?#]|$)",
    re.IGNORECASE,
)
LIVE_URL_RE = re.compile(r"\.(?:m3u|m3u8)(?:$|[?#])", re.IGNORECASE)
NAME_KEYS = ("name", "title", "key", "label", "siteName")
URL_KEYS = ("url", "api", "api_url", "apiUrl", "baseUrl", "sourceUrl", "address")
DISABLED_KEYS = ("enabled", "isEnabled", "active", "isActive", "searchable")
SUBSCRIPTION_KEYS = {"subscriptions", "subscriptionurls", "catalogs", "catalogurls", "repos"}


def public_http_url(url: str) -> bool:
    try:
        parts = urlsplit(url)
        if parts.scheme not in ("http", "https") or not parts.hostname:
            return False
        host = parts.hostname.rstrip(".").lower()
        if host in {"localhost", "localhost.localdomain"} or "." not in host:
            return False
        try:
            address = ipaddress.ip_address(host)
        except ValueError:
            if host.endswith((".local", ".internal", ".localhost")):
                return False
            try:
                addresses = {ipaddress.ip_address(info[4][0]) for info in socket.getaddrinfo(host, None)}
            except OSError:
                # Let HTTP report DNS/network restrictions without treating an
                # unresolved public hostname as a private host.
                return True
            return bool(addresses) and all(ip.is_global for ip in addresses)
        return address.is_global
    except Exception:
        return False


def http_get(url: str, timeout: float, limit: int = MAX_BODY_BYTES) -> tuple[bytes, float, float, str]:
    if not public_http_url(url):
        raise ValueError("URL is not a public HTTP/HTTPS address")
    req = Request(url, headers={"User-Agent": USER_AGENT, "Accept": "application/json,text/plain,*/*"})
    started = time.perf_counter()
    with urlopen(req, timeout=timeout) as response:
        ttfb_ms = (time.perf_counter() - started) * 1000
        body = response.read(limit + 1)
        total_ms = (time.perf_counter() - started) * 1000
        return body[:limit], ttfb_ms, total_ms, response.headers.get("Content-Type", "")


def first_string(item: dict[str, Any], keys: tuple[str, ...]) -> str:
    for key in keys:
        value = item.get(key)
        if isinstance(value, str) and value.strip():
            return value.strip()
    return ""


def disabled_reason(item: dict[str, Any]) -> str | None:
    for key in DISABLED_KEYS:
        value = item.get(key)
        if key == "searchable" and value in (0, False, "0", "false"):
            return "marked disabled/not searchable in input"
        if key != "searchable" and value in (False, 0, "0", "false"):
            return "marked disabled in input"
    status = str(item.get("status", "")).strip().lower()
    if status in {"disabled", "inactive", "ͣ��", "��ͣ��", "ʧЧ"}:
        return "marked disabled in input"
    return None


def classify_url(url: str, item: dict[str, Any], parent_key: str = "") -> str | None:
    hint = " ".join(str(item.get(k, "")) for k in ("type", "kind", "category")).lower()
    parent = parent_key.lower()
    if LIVE_URL_RE.search(url) or "live" in hint or "\u76f4\u64ad" in hint or parent in {"livesources", "live", "lives", "iptv"}:
        return "live"
    if VOD_URL_RE.search(url) or parent in {"vodsources", "vod", "sites"}:
        return "vod"
    return None


def walk_entries(payload: Any, parent_key: str = ""):
    """Yield only individual Apple-CMS-like VOD endpoints and M3U URLs."""
    if isinstance(payload, dict):
        url = first_string(payload, URL_KEYS)
        if url:
            kind = classify_url(url, payload, parent_key)
            name = first_string(payload, NAME_KEYS) or urlsplit(url).hostname or url
            if kind:
                yield kind, {"name": name, "url": url, **payload}
        for key, child in payload.items():
            if isinstance(child, (dict, list)):
                yield from walk_entries(child, str(key))
    elif isinstance(payload, list):
        for child in payload:
            yield from walk_entries(child, parent_key)


def subscription_links(payload: Any):
    """Find remote source-list URLs without treating a bundle as a source."""
    if isinstance(payload, dict):
        for key, value in payload.items():
            if str(key).lower() in SUBSCRIPTION_KEYS:
                values = value if isinstance(value, list) else [value]
                for entry in values:
                    url = entry if isinstance(entry, str) else first_string(entry, URL_KEYS) if isinstance(entry, dict) else ""
                    if url.startswith(("http://", "https://")):
                        yield url.strip()
            elif isinstance(value, (dict, list)):
                yield from subscription_links(value)
    elif isinstance(payload, list):
        for value in payload:
            yield from subscription_links(value)


def load_json_url(url: str, timeout: float) -> Any:
    body, _, _, _ = http_get(url, timeout)
    return json.loads(body.decode("utf-8-sig"))


def canonical_source_url(url: str) -> str:
    """Normalize equivalent URL spellings for source deduplication."""
    try:
        parts = urlsplit(url.strip())
        scheme = parts.scheme.lower()
        host = (parts.hostname or "").lower()
        port = parts.port
        if ":" in host and not host.startswith("["):
            host = f"[{host}]"
        if port and not ((scheme == "http" and port == 80) or (scheme == "https" and port == 443)):
            host = f"{host}:{port}"
        path = parts.path.rstrip("/") or "/"
        query = urlencode(sorted(parse_qsl(parts.query, keep_blank_values=True)))
        return urlunsplit((scheme, host, path, query, ""))
    except Exception:
        return url.strip()


def load_candidates(input_paths: list[Path], catalog_urls: list[str], timeout: float):
    found: list[tuple[str, dict[str, Any], str]] = []
    pending: list[tuple[str, int, str]] = [(url, 0, url) for url in catalog_urls]

    for path in input_paths:
        try:
            payload = json.loads(path.read_text(encoding="utf-8-sig"))
        except Exception as exc:
            print(f"[���������ļ�] {path}���޷���ȡ������Ч JSON��", file=sys.stderr)
            continue
        found.extend((kind, item, str(path)) for kind, item in walk_entries(payload))
        pending.extend((url, 0, str(path)) for url in subscription_links(payload))

    seen: set[str] = set()
    visited = 0
    while pending and visited < MAX_CATALOGS:
        url, depth, parent = pending.pop(0)
        key = canonical_source_url(url)
        if key in seen:
            continue
        seen.add(key)
        visited += 1

        # A direct M3U link is one live-source entry; JSON bundles are flattened.
        if LIVE_URL_RE.search(url):
            name = urlsplit(url).hostname or url
            found.append(("live", {"name": name, "url": url}, parent))
            continue

        try:
            payload = load_json_url(url, timeout)
        except Exception as exc:
            print(f"[��������ԴĿ¼] {url}������ʧ�ܡ���Ӧ������Ч JSON �����粻�ɴ", file=sys.stderr)
            continue
        found.extend((kind, item, url) for kind, item in walk_entries(payload))
        if depth < MAX_CATALOG_DEPTH:
            pending.extend((child, depth + 1, url) for child in subscription_links(payload))
        if len(found) >= MAX_CANDIDATES:
            break

    unique: dict[tuple[str, str], tuple[str, dict[str, Any], str]] = {}
    duplicate_count = 0
    for kind, item, origin in found:
        url = str(item.get("url", "")).strip().rstrip("/")
        if url:
            entry = (kind, {**item, "url": url}, origin)
            key = (kind, canonical_source_url(url))
            old = unique.get(key)
            if old is not None:
                duplicate_count += 1
            if old is None or origin.rstrip("/").lower() in BASELINE_CATALOGS:
                unique[key] = entry
    return list(unique.values()), duplicate_count


def add_query(url: str, values: dict[str, str]) -> str:
    parts = urlsplit(url)
    query = dict(parse_qsl(parts.query, keep_blank_values=True))
    query.update(values)
    return urlunsplit((parts.scheme, parts.netloc, parts.path, urlencode(query), parts.fragment))


def collect_category_text(obj: Any) -> list[str]:
    output: list[str] = []
    if isinstance(obj, dict):
        for key, value in obj.items():
            if str(key).lower() in {"class", "classes", "category", "categories", "type_name", "typename"}:
                if isinstance(value, str):
                    output.append(value)
                elif isinstance(value, list):
                    for row in value:
                        if isinstance(row, str):
                            output.append(row)
                        elif isinstance(row, dict):
                            output.extend(str(row.get(k, "")) for k in ("type_name", "name", "title"))
            else:
                output.extend(collect_category_text(value))
    elif isinstance(obj, list):
        for value in obj:
            output.extend(collect_category_text(value))
    return [value for value in output if value]


def has_expected_vod_shape(obj: Any) -> bool:
    if not isinstance(obj, dict):
        return False
    keys = {str(key).lower() for key in obj}
    envelope = {"class", "classes", "list", "data"}
    return bool(keys & envelope)


def probe_summary(ttfb_samples: list[float], total_samples: list[float]) -> dict[str, Any]:
    if not total_samples:
        return {"samples": "", "success_count": 0, "median_ttfb_ms": "", "median_total_ms": "", "max_total_ms": ""}
    return {
        "samples": ";".join(str(round(value)) for value in total_samples),
        "success_count": len(total_samples),
        "median_ttfb_ms": round(statistics.median(ttfb_samples)),
        "median_total_ms": round(statistics.median(total_samples)),
        "max_total_ms": round(max(total_samples)),
    }


def audit_vod(candidate: tuple[str, dict[str, Any], str], timeout: float, max_latency: float, repeats: int):
    kind, item, origin = candidate
    name, url = item["name"], item["url"]
    blocked = disabled_reason(item)
    if blocked:
        return {"kind": kind, "name": name, "url": url, "origin": origin, "ok": False, "reason": blocked}
    if PORN_RE.search(name + " " + url):
        return {"kind": kind, "name": name, "url": url, "origin": origin, "ok": False, "reason": "porn keyword in source name/URL"}
    ttfb_samples: list[float] = []
    total_samples: list[float] = []
    errors: list[str] = []
    for _ in range(repeats):
        try:
            body, ttfb_ms, total_ms, _ = http_get(add_query(url, {"ac": "list"}), timeout)
            obj = json.loads(body.decode("utf-8-sig"))
            if not has_expected_vod_shape(obj):
                raise ValueError("invalid Apple CMS JSON shape")
            if PORN_RE.search(" ".join(collect_category_text(obj))):
                metrics = probe_summary(ttfb_samples + [ttfb_ms], total_samples + [total_ms])
                return {"kind": kind, "name": name, "url": url, "origin": origin, "ok": False, **metrics, "reason": "porn keyword in category metadata"}
            ttfb_samples.append(ttfb_ms)
            total_samples.append(total_ms)
        except HTTPError as exc:
            errors.append(f"HTTP {exc.code}")
        except (TimeoutError, URLError) as exc:
            errors.append(f"connection/timeout: {exc}")
        except json.JSONDecodeError:
            errors.append("response is not JSON")
        except Exception as exc:
            errors.append(str(exc))

    metrics = probe_summary(ttfb_samples, total_samples)
    if len(total_samples) < repeats:
        reason = f"unstable/invalid probe: {len(total_samples)}/{repeats} passed; " + "; ".join(errors[:2])
        return {"kind": kind, "name": name, "url": url, "origin": origin, "ok": False, **metrics, "reason": reason}
    if statistics.median(total_samples) > max_latency * 1000:
        return {"kind": kind, "name": name, "url": url, "origin": origin, "ok": False, **metrics, "reason": f"median total response slower than {max_latency:g}s"}
    clean = {"name": name, "url": url}
    if isinstance(item.get("isAdult"), bool):
        clean["isAdult"] = item["isAdult"]
    detail = item.get("detail")
    if isinstance(detail, str) and detail.startswith(("http://", "https://")):
        clean["detail"] = detail
    return {"kind": kind, "name": name, "url": url, "origin": origin, "ok": True, **metrics, "clean": clean, "reason": "passed"}


def audit_live(candidate: tuple[str, dict[str, Any], str], timeout: float, max_latency: float, repeats: int):
    kind, item, origin = candidate
    name, url = item["name"], item["url"]
    blocked = disabled_reason(item)
    if blocked:
        return {"kind": kind, "name": name, "url": url, "origin": origin, "ok": False, "reason": blocked}
    if PORN_RE.search(name + " " + url):
        return {"kind": kind, "name": name, "url": url, "origin": origin, "ok": False, "reason": "porn keyword in source name/URL"}
    ttfb_samples: list[float] = []
    total_samples: list[float] = []
    errors: list[str] = []
    for _ in range(repeats):
        try:
            body, ttfb_ms, total_ms, _ = http_get(url, timeout, limit=256 * 1024)
            text = body.decode("utf-8-sig", errors="replace")
            if "#EXTM3U" not in text[:4096] or not re.search(r"#EXTINF:|#EXT-X-STREAM-INF", text):
                raise ValueError("invalid M3U/M3U8 playlist")
            if PORN_RE.search(text[:256 * 1024]):
                metrics = probe_summary(ttfb_samples + [ttfb_ms], total_samples + [total_ms])
                return {"kind": kind, "name": name, "url": url, "origin": origin, "ok": False, **metrics, "reason": "porn keyword in playlist metadata"}
            ttfb_samples.append(ttfb_ms)
            total_samples.append(total_ms)
        except HTTPError as exc:
            errors.append(f"HTTP {exc.code}")
        except (TimeoutError, URLError) as exc:
            errors.append(f"connection/timeout: {exc}")
        except Exception as exc:
            errors.append(str(exc))

    metrics = probe_summary(ttfb_samples, total_samples)
    if len(total_samples) < repeats:
        reason = f"unstable/invalid probe: {len(total_samples)}/{repeats} passed; " + "; ".join(errors[:2])
        return {"kind": kind, "name": name, "url": url, "origin": origin, "ok": False, **metrics, "reason": reason}
    if statistics.median(total_samples) > max_latency * 1000:
        return {"kind": kind, "name": name, "url": url, "origin": origin, "ok": False, **metrics, "reason": f"median total response slower than {max_latency:g}s"}
    clean = {"name": name, "url": url}
    epg = item.get("epg")
    if isinstance(epg, str) and epg.startswith(("http://", "https://")):
        clean["epg"] = epg
    return {"kind": kind, "name": name, "url": url, "origin": origin, "ok": True, **metrics, "clean": clean, "reason": "passed"}


def write_report(path: Path, rows: list[dict[str, Any]]) -> None:
    fields = ["����", "����", "��ַ", "��Դ", "ͨ��", "�ɹ�����", "������Ӧ��������", "���ֽ���λ������", "������Ӧ��λ������", "�����Ӧ����", "�ж�ԭ��"]
    labels = dict(zip(("kind", "name", "url", "origin", "ok", "success_count", "samples", "median_ttfb_ms", "median_total_ms", "max_total_ms", "reason"), fields))
    with path.open("w", encoding="utf-8-sig", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fields, extrasaction="ignore")
        writer.writeheader()
        for row in rows:
            localized = {labels[key]: value for key, value in row.items() if key in labels}
            localized["����"] = {"vod": "�㲥", "live": "ֱ��"}.get(row.get("kind"), row.get("kind", ""))
            localized["ͨ��"] = "��" if row.get("ok") else "��"
            localized["�ж�ԭ��"] = localized_reason(str(row.get("reason", "")))
            writer.writerow(localized)


def load_settings_template(paths: list[Path]) -> dict[str, Any] | None:
    """Load a LibreTV settings export as a template, if one is among inputs."""
    for path in paths:
        try:
            payload = json.loads(path.read_text(encoding="utf-8-sig"))
            data = payload.get("data") if isinstance(payload, dict) else None
            raw_settings = data.get("libretv-settings") if isinstance(data, dict) else None
            settings = json.loads(raw_settings) if isinstance(raw_settings, str) else raw_settings
            if isinstance(payload, dict) and isinstance(settings, dict) and isinstance(settings.get("state"), dict):
                return payload
        except Exception:
            continue
    return None


def build_config_export(template: dict[str, Any] | None, vods: list[dict[str, Any]], lives: list[dict[str, Any]]) -> dict[str, Any]:
    """Build a valid full-settings export, distinct from a source-subscription JSON."""
    now_ms = str(int(time.time() * 1000))
    payload = json.loads(json.dumps(template)) if template else {
        "name": "LibreTV-Settings", "time": now_ms, "cfgVer": "2.0.0",
        "data": {"viewingHistory": "[]", "libretv-settings": "{}"},
    }
    payload["name"] = "LibreTV-Settings"
    payload["time"] = now_ms
    payload.setdefault("cfgVer", "2.0.0")
    data = payload.setdefault("data", {})
    raw_settings = data.get("libretv-settings", "{}")
    try:
        settings = json.loads(raw_settings) if isinstance(raw_settings, str) else raw_settings
    except (TypeError, json.JSONDecodeError):
        settings = {}
    if not isinstance(settings, dict):
        settings = {}
    state = settings.setdefault("state", {})
    if not isinstance(state, dict):
        state = {}
        settings["state"] = state

    custom_apis = []
    selected_keys = []
    for index, row in enumerate(vods):
        key = f"custom_{index}"
        item = {"name": row["name"], "url": row["url"], "key": key}
        if isinstance(row.get("isAdult"), bool):
            item["isAdult"] = row["isAdult"]
        custom_apis.append(item)
        selected_keys.append(key)
    live_subscriptions = []
    for row in lives:
        live_subscriptions.append({
            "url": row["url"], "name": row["name"],
            "fromSubscriptions": {}, "lastSync": now_ms,
        })

    state.update({
        "customAPIs": custom_apis,
        "selectedKeys": selected_keys,
        "subscriptions": [],
        "liveSubscriptions": live_subscriptions,
        "liveSelectedUrls": [row["url"] for row in lives],
        "sourceHealth": {},
        "qualityMap": {},
    })
    settings.setdefault("version", 2)
    data["libretv-settings"] = json.dumps(settings, ensure_ascii=False, separators=(",", ":"))
    data.setdefault("viewingHistory", "[]")
    return payload


def localized_reason(reason: str) -> str:
    fixed = {
        "marked disabled/not searchable in input": "�������ݱ��Ϊͣ�û򲻿�����",
        "marked disabled in input": "�������ݱ��Ϊͣ��",
        "porn keyword in source name/URL": "Դ���ƻ��ַ����ɫ��ؼ���",
        "porn keyword in category metadata": "������Ϣ����ɫ��ؼ���",
        "porn keyword in playlist metadata": "ֱ���б���Ϣ����ɫ��ؼ���",
        "invalid Apple CMS JSON shape": "�㲥�ӿڷ��ظ�ʽ������Ҫ��",
        "invalid M3U/M3U8 playlist": "ֱ���б���ʽ����",
        "response is not JSON": "��Ӧ������Ч JSON",
        "passed": "ͨ��",
        "URL is not a public HTTP/HTTPS address": "��ַ���ǿɷ��ʵĹ��� HTTP/HTTPS ��ַ",
    }
    if reason in fixed:
        return fixed[reason]
    if reason.startswith("median total response slower than "):
        return "��Ӧ�ӳٳ�����ֵ��" + reason.rsplit(" ", 1)[-1] + " �룩"
    if reason.startswith("unstable/invalid probe: "):
        return "���ٲ��ȶ����ʽ����" + reason.removeprefix("unstable/invalid probe: ").replace(" passed; ", " ��ͨ����").replace("HTTP ", "HTTP ").replace("connection/timeout:", "����/��ʱ��").replace("response is not JSON", "��Ӧ������Ч JSON")
    return reason


def archive_existing(path: Path) -> Path | None:
    if not path.is_file():
        return None
    history_dir = path.parent / "history"
    history_dir.mkdir(parents=True, exist_ok=True)
    stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
    backup = history_dir / f"{path.stem}-{stamp}{path.suffix}"
    index = 1
    while backup.exists():
        backup = history_dir / f"{path.stem}-{stamp}-{index}{path.suffix}"
        index += 1
    shutil.copy2(path, backup)
    return backup


def main() -> int:
    parser = argparse.ArgumentParser(description="�ϲ������ٲ�ɸѡ LibreTV �㲥Դ��ֱ��Դ")
    parser.add_argument("--input", action="append", default=[], help="����Դ�б�/���� JSON�����ظ�ָ����Ĭ�϶�ȡ ./input ��ȫ�� JSON �ļ�")
    parser.add_argument("--catalog-url", action="append", default=[], help="����Ĺ��� JSON ԴĿ¼��ַ�����ظ�ָ��")
    parser.add_argument("--no-default-catalog", action="store_true", help="����ȡ���õ�������ѡԴĿ¼")
    parser.add_argument("--output", default="output/libretv-sources.json", help="Դ�б� JSON ���λ�ã�Ĭ�� ./output/libretv-sources.json")
    parser.add_argument("--subscription-output", default="output/libretv-subscription.json", help="LibreTV ����Դ���� JSON ���λ��")
    parser.add_argument("--config-output", default="output/LibreTV-Settings-generated.json", help="LibreTV �������ñ������λ��")
    parser.add_argument("--report", default="output/libretv-source-audit.csv", help="������ϸ CSV ���λ�ã�Ĭ�� ./output/libretv-source-audit.csv")
    parser.add_argument("--top", type=int, default=20, help="ÿ��������������Ĺ�����ѡԴ���������вֿ�Դ��������")
    parser.add_argument("--max-latency", type=float, default=2.5, help="������Ӧ�ӳ����ޣ���λ�룬Ĭ�� 2.5")
    parser.add_argument("--speed-tests", type=int, default=3, help="ÿ��ԴҪ��ɹ����ظ����ٴ�����Ĭ�� 3")
    parser.add_argument("--timeout", type=float, default=8.0, help="���� HTTP ����ʱ����")
    parser.add_argument("--workers", type=int, default=16, help="���������߳�����Ĭ�� 16")
    args = parser.parse_args()

    inputs = [Path(p) for p in args.input]
    if not inputs:
        input_dir = Path("input")
        inputs = sorted(path for path in input_dir.glob("*.json") if path.is_file())
        if not inputs:
            parser.error("input �ļ�����û���ҵ� JSON �ļ����뽫�����ļ����� ./input����ʹ�� --input ָ��")
    for path in inputs:
        if not path.is_file():
            parser.error(f"�Ҳ��������ļ���{path}")
    if args.top < 1 or args.max_latency <= 0 or args.speed_tests < 1 or args.timeout <= 0 or args.workers < 1:
        parser.error("--top��--max-latency��--speed-tests��--timeout �� --workers ����Ϊ����")

    catalogs = [] if args.no_default_catalog else list(DEFAULT_CATALOGS)
    catalogs.extend(args.catalog_url)
    config_template = load_settings_template(inputs)
    candidates, duplicate_count = load_candidates(inputs, catalogs, args.timeout)
    if not candidates:
        print("û���ҵ���ѡԴ������ input �ļ�������ԴĿ¼��ַ��", file=sys.stderr)
        return 2

    print(f"�Ѻϲ� {len(inputs)} �������ļ���ȥ�� {duplicate_count} ����ѡ��¼��")
    print(f"��ʼ���٣���ѡԴ {len(candidates)} �����߳� {args.workers} ����ÿԴ�ظ� {args.speed_tests} �Σ�������Ӧ��λ���벻���� {args.max_latency:g} �롣")
    results: list[dict[str, Any]] = []
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        futures = []
        for candidate in candidates:
            check = audit_live if candidate[0] == "live" else audit_vod
            futures.append(pool.submit(check, candidate, args.timeout, args.max_latency, args.speed_tests))
        for future in as_completed(futures):
            results.append(future.result())

    baseline_vod = sorted(
        (row for row in results if row["kind"] == "vod" and row["ok"] and row["origin"].rstrip("/").lower() in BASELINE_CATALOGS),
        key=lambda row: row.get("median_total_ms", 10**9) if isinstance(row.get("median_total_ms"), (int, float)) else 10**9,
    )
    candidate_vod = sorted(
        (row for row in results if row["kind"] == "vod" and row["ok"] and row["origin"].rstrip("/").lower() not in BASELINE_CATALOGS),
        key=lambda row: row.get("median_total_ms", 10**9) if isinstance(row.get("median_total_ms"), (int, float)) else 10**9,
    )
    baseline_live = sorted(
        (row for row in results if row["kind"] == "live" and row["ok"] and row["origin"].rstrip("/").lower() in BASELINE_CATALOGS),
        key=lambda row: row.get("median_total_ms", 10**9) if isinstance(row.get("median_total_ms"), (int, float)) else 10**9,
    )
    candidate_live = sorted(
        (row for row in results if row["kind"] == "live" and row["ok"] and row["origin"].rstrip("/").lower() not in BASELINE_CATALOGS),
        key=lambda row: row.get("median_total_ms", 10**9) if isinstance(row.get("median_total_ms"), (int, float)) else 10**9,
    )
    vods = baseline_vod + candidate_vod[: args.top]
    lives = baseline_live + candidate_live[: args.top]
    if not vods and not lives:
        print("û��Դͨ��ɸѡ������δ����Դ JSON���������粢�鿴���ٱ��档", file=sys.stderr)
        report_path = Path(args.report)
        report_path.parent.mkdir(parents=True, exist_ok=True)
        archive_existing(report_path)
        write_report(report_path, results)
        return 3
    output = {
        "name": "\u5bb6\u5ead\u7cbe\u9009\u6e90",
        "version": 2,
        "sources": [row["clean"] for row in vods],
        "liveSources": [row["clean"] for row in lives],
    }
    out_path = Path(args.output)
    subscription_path = Path(args.subscription_output)
    report_path = Path(args.report)
    config_path = Path(args.config_output)
    for path in (out_path, subscription_path, config_path, report_path):
        path.parent.mkdir(parents=True, exist_ok=True)
    archived: set[str] = set()
    for path in (out_path, subscription_path, config_path, report_path):
        resolved = str(path.resolve()).lower()
        if resolved not in archived:
            archive_existing(path)
            archived.add(resolved)
    serialized = json.dumps(output, ensure_ascii=False, indent=2) + "\n"
    out_path.write_text(serialized, encoding="utf-8")
    subscription_path.write_text(serialized, encoding="utf-8")
    config_payload = build_config_export(config_template, output["sources"], output["liveSources"])
    config_path.write_text(json.dumps(config_payload, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    write_report(report_path, results)

    passed = sum(bool(row["ok"]) for row in results)
    print(f"������ɣ���ѡ {len(results)} ����ͨ�� {passed} �����ų� {len(results) - passed} ����")
    print(f"�������вֿ�㲥Դ {len(baseline_vod)} �������������㲥Դ {min(len(candidate_vod), args.top)} ����")
    print(f"�������вֿ�ֱ��Դ {len(baseline_live)} ������������ֱ��Դ {min(len(candidate_live), args.top)} ����")
    print(f"Դ�б� JSON��{out_path.resolve()}")
    print(f"����Դ���� JSON��{subscription_path.resolve()}���� LibreTV������Դ���ġ��е��룩")
    print(f"�����������ã�{config_path.resolve()}���� LibreTV�����õ���/�������е��룩")
    print(f"���Ĳ��ٱ��棺{report_path.resolve()}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

