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
    if status in {"disabled", "inactive", "停用", "已停用", "失效"}:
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
            print(f"[跳过输入文件] {path}：无法读取或不是有效 JSON。", file=sys.stderr)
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
            print(f"[跳过在线源目录] {url}：请求失败、响应不是有效 JSON 或网络不可达。", file=sys.stderr)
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
    fields = ["类型", "名称", "地址", "来源", "通过", "成功次数", "完整响应样本毫秒", "首字节中位数毫秒", "完整响应中位数毫秒", "最大响应毫秒", "判定原因"]
    labels = dict(zip(("kind", "name", "url", "origin", "ok", "success_count", "samples", "median_ttfb_ms", "median_total_ms", "max_total_ms", "reason"), fields))
    with path.open("w", encoding="utf-8-sig", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=fields, extrasaction="ignore")
        writer.writeheader()
        for row in rows:
            localized = {labels[key]: value for key, value in row.items() if key in labels}
            localized["类型"] = {"vod": "点播", "live": "直播"}.get(row.get("kind"), row.get("kind", ""))
            localized["通过"] = "是" if row.get("ok") else "否"
            localized["判定原因"] = localized_reason(str(row.get("reason", "")))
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
        "marked disabled/not searchable in input": "输入数据标记为停用或不可搜索",
        "marked disabled in input": "输入数据标记为停用",
        "porn keyword in source name/URL": "源名称或地址命中色情关键词",
        "porn keyword in category metadata": "分类信息命中色情关键词",
        "porn keyword in playlist metadata": "直播列表信息命中色情关键词",
        "invalid Apple CMS JSON shape": "点播接口返回格式不符合要求",
        "invalid M3U/M3U8 playlist": "直播列表格式错误",
        "response is not JSON": "响应不是有效 JSON",
        "passed": "通过",
        "URL is not a public HTTP/HTTPS address": "地址不是可访问的公网 HTTP/HTTPS 地址",
    }
    if reason in fixed:
        return fixed[reason]
    if reason.startswith("median total response slower than "):
        return "响应延迟超过阈值（" + reason.rsplit(" ", 1)[-1] + " 秒）"
    if reason.startswith("unstable/invalid probe: "):
        return "测速不稳定或格式错误：" + reason.removeprefix("unstable/invalid probe: ").replace(" passed; ", " 次通过；").replace("HTTP ", "HTTP ").replace("connection/timeout:", "连接/超时：").replace("response is not JSON", "响应不是有效 JSON")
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
    parser = argparse.ArgumentParser(description="合并、测速并筛选 LibreTV 点播源和直播源")
    parser.add_argument("--input", action="append", default=[], help="本地源列表/配置 JSON，可重复指定；默认读取 ./input 下全部 JSON 文件")
    parser.add_argument("--catalog-url", action="append", default=[], help="额外的公开 JSON 源目录地址，可重复指定")
    parser.add_argument("--no-default-catalog", action="store_true", help="不读取内置的两个候选源目录")
    parser.add_argument("--output", default="output/libretv-sources.json", help="源列表 JSON 输出位置，默认 ./output/libretv-sources.json")
    parser.add_argument("--subscription-output", default="output/libretv-subscription.json", help="LibreTV 数据源订阅 JSON 输出位置")
    parser.add_argument("--config-output", default="output/LibreTV-Settings-generated.json", help="LibreTV 完整设置备份输出位置")
    parser.add_argument("--report", default="output/libretv-source-audit.csv", help="测速明细 CSV 输出位置，默认 ./output/libretv-source-audit.csv")
    parser.add_argument("--top", type=int, default=20, help="每种类型最多新增的公开候选源数量；自有仓库源单独保留")
    parser.add_argument("--max-latency", type=float, default=2.5, help="完整响应延迟上限，单位秒，默认 2.5")
    parser.add_argument("--speed-tests", type=int, default=3, help="每个源要求成功的重复测速次数，默认 3")
    parser.add_argument("--timeout", type=float, default=8.0, help="单次 HTTP 请求超时秒数")
    parser.add_argument("--workers", type=int, default=16, help="并发测速线程数，默认 16")
    args = parser.parse_args()

    inputs = [Path(p) for p in args.input]
    if not inputs:
        input_dir = Path("input")
        inputs = sorted(path for path in input_dir.glob("*.json") if path.is_file())
        if not inputs:
            parser.error("input 文件夹中没有找到 JSON 文件；请将输入文件放入 ./input，或使用 --input 指定")
    for path in inputs:
        if not path.is_file():
            parser.error(f"找不到输入文件：{path}")
    if args.top < 1 or args.max_latency <= 0 or args.speed_tests < 1 or args.timeout <= 0 or args.workers < 1:
        parser.error("--top、--max-latency、--speed-tests、--timeout 和 --workers 必须为正数")

    catalogs = [] if args.no_default_catalog else list(DEFAULT_CATALOGS)
    catalogs.extend(args.catalog_url)
    config_template = load_settings_template(inputs)
    candidates, duplicate_count = load_candidates(inputs, catalogs, args.timeout)
    if not candidates:
        print("没有找到候选源，请检查 input 文件和在线源目录地址。", file=sys.stderr)
        return 2

    print(f"已合并 {len(inputs)} 个输入文件，去重 {duplicate_count} 条候选记录。")
    print(f"开始测速：候选源 {len(candidates)} 条，线程 {args.workers} 个，每源重复 {args.speed_tests} 次；完整响应中位数须不高于 {args.max_latency:g} 秒。")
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
        print("没有源通过筛选，本次未覆盖源 JSON。请检查网络并查看测速报告。", file=sys.stderr)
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
    print(f"测速完成：候选 {len(results)} 条，通过 {passed} 条，排除 {len(results) - passed} 条。")
    print(f"保留自有仓库点播源 {len(baseline_vod)} 条，新增公开点播源 {min(len(candidate_vod), args.top)} 条。")
    print(f"保留自有仓库直播源 {len(baseline_live)} 条，新增公开直播源 {min(len(candidate_live), args.top)} 条。")
    print(f"源列表 JSON：{out_path.resolve()}")
    print(f"数据源订阅 JSON：{subscription_path.resolve()}（在 LibreTV“数据源订阅”中导入）")
    print(f"完整设置配置：{config_path.resolve()}（在 LibreTV“配置导入/导出”中导入）")
    print(f"中文测速报告：{report_path.resolve()}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
