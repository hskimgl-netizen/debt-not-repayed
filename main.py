"""채무증권 미상환 현황 서버. 표준 라이브러리만 사용.
하루 한 번 OpenDART에서 새 정기보고서를 확인하고, 있으면 그 회사 데이터를 갈아 끼운다.
환경변수: OPENDART_API_KEY(필수), PORT(Railway가 자동 지정), DATA_DIR(선택)"""
import copy, io, json, os, re, statistics, threading, time, zipfile
import urllib.error, urllib.parse, urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timedelta, timezone
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

HERE = Path(__file__).parent
STORE = Path(os.environ.get("DATA_DIR", HERE)) / "store.json"
API = "https://opendart.fss.or.kr/api/"
KST = timezone(timedelta(hours=9))
LOOKBACK = 10  # 올해 표에 없는 예전 발행분을 찾으려고 거슬러 올라가는 연수
BALANCE = {"회사채": "cprndNrdmpBlce", "신종자본증권": "newCaplScritsNrdmpBlce",
           "CP": "entrprsBilScritsNrdmpBlce", "단기사채": "srtpdPsndbtNrdmpBlce"}
STATE = {"data": None, "status": {"상태": "시작 중", "회사별": {}}}


class DartError(Exception):
    pass


def http(path, **params):
    key = os.environ.get("OPENDART_API_KEY", "").strip()
    if not key:
        raise DartError("OPENDART_API_KEY가 설정되지 않았어요")
    url = API + path + "?" + urllib.parse.urlencode({"crtfc_key": key, **params})
    for i in range(3):
        try:
            with urllib.request.urlopen(url, timeout=30) as r:
                time.sleep(0.1)
                return r.read()
        except (urllib.error.URLError, TimeoutError, OSError) as e:
            if i == 2:  # 주소에 인증키가 들어 있으므로 주소는 남기지 않는다
                raise DartError(f"DART 접속 실패({path}): {type(e).__name__}") from None
            time.sleep(2 * (i + 1))


def api(path, **params):
    j = json.loads(http(path + ".json", **params))
    if j.get("status") == "013":  # 데이터 없음
        return []
    if j.get("status") != "000":
        raise DartError(f"DART 오류 {j.get('status')}: {j.get('message', '')}")
    return j.get("list", [])


def norm(s):
    s = re.sub(r"\(주\)|㈜|주식회사|\s", "", s or "")
    return s.replace("씨제이", "CJ").upper()


def num(s):
    s = str(s or "").replace(",", "").replace("%", "").strip()
    try:
        return float(s)
    except ValueError:
        return None


def day(s):
    m = re.search(r"(\d{4})\D{1,3}(\d{1,2})\D{1,3}(\d{1,2})", s or "") or re.search(r"(\d{4})(\d{2})(\d{2})", s or "")
    return "%s-%02d-%02d" % (m[1], int(m[2]), int(m[3])) if m else ""


def clean(s):
    s = re.sub(r"\s+", " ", s or "").strip()
    return "" if s in ("-", "해당사항없음", "해당사항 없음") else s


def kind(s):
    s = (s or "").replace(" ", "")
    if "신종" in s: return "신종자본증권"
    if "기업어음" in s or s.upper() == "CP": return "CP"
    if "단기사채" in s: return "단기사채"
    if "조건부" in s: return "기타"
    return "회사채" if "사채" in s or "회사채" in s else "기타"


def unit_of(amounts):
    """API는 표의 단위를 알려주지 않는다. 발행 한 건의 보통 크기로 원/천원/백만원을 가려 백만원으로 나눌 값을 준다."""
    if not amounts: return None
    m = statistics.median(amounts)
    return 1e6 if m >= 6e8 else 1e3 if m >= 6e5 else 1


def parse_issues(raw, forced=None):
    raw = [r for r in raw if num(r.get("facvalu_totamt")) and "합계" not in (r.get("isu_cmpny") or "").replace(" ", "")]
    u = forced or unit_of([num(r["facvalu_totamt"]) for r in raw])
    out = []
    for r in raw:
        g = clean(r.get("evl_grad_instt"))
        m = re.match(r"([A-D][A-D0-9+\-]*)\s*\(?([^)]*)", g)
        paid = (r.get("repy_at") or "").replace(" ", "")
        out.append(dict(
            iss=clean(r.get("isu_cmpny")), t=kind(r.get("scrits_knd_nm")), ser="", m=clean(r.get("isu_mth_nm")),
            d=day(r.get("isu_de")), e=day(r.get("mtd")), a=round(num(r["facvalu_totamt"]) / u), r=num(r.get("intrt")),
            g=m[1] if m else "", ag=m[2].strip() if m else "", lead=clean(r.get("mngt_cmpny")),
            call="", step="", guar="", n=1,
            note="일부 상환됨. 남은 금액은 보고서 확인 필요" if "일부" in paid else "",
            paid=("상환" in paid and "미상환" not in paid and "일부" not in paid)))
    return out, u


def balance(rows, u):
    """연결표와 별도표가 함께 오면 큰 쪽(연결)을 쓴다."""
    def val(r): return num(r.get("sm")) or 0
    def is_(r, w): return w in ((r.get("remndr_exprtn1") or "") + (r.get("remndr_exprtn2") or "")).replace(" ", "")
    if not rows: return None
    tot = [val(r) for r in rows if is_(r, "합계") and not is_(r, "공모") and not is_(r, "사모")]
    v = max(tot) if tot else sum(val(r) for r in rows if is_(r, "공모") or is_(r, "사모"))
    if v == 0: return 0
    return None if u is None else round(v / u)


key = lambda r: (r["t"], r["d"], r["e"])


def merge(reports, old, asof):
    """reports: 최신 보고서부터. 같은 채권은 최신 보고서를 믿고, 최신 표에 없으면 예전 보고서와 기존 데이터로 채운다."""
    seen, out = set(), []
    for i, rows in enumerate(reports):
        for r in rows:
            if key(r) in seen or r["paid"] or (r["e"] and r["e"] <= asof): continue
            r = {k: v for k, v in r.items() if k != "paid"}
            if i: r["note"] = "; ".join(filter(None, [r["note"], "최신 발행실적에 없어 이전 보고서에서 가져옴"]))
            out.append(r)
        seen |= {key(r) for r in rows}
    ends = {(t, e) for t, _, e in seen}
    used = set()
    for o in old:
        near = [i for i, r in enumerate(out) if i not in used and r["t"] == o["t"] and r["e"] == o["e"]
                and (not o["d"] or r["d"] == o["d"])]
        near = [i for i in near if abs(out[i]["a"] - o["a"]) <= max(1, o["a"] * .02)] or (near if len(near) == 1 else [])
        if near:  # 직접 확인해 둔 회차, 주관사, 조기상환 조건을 이어받는다
            used.add(near[0]); r = out[near[0]]; r["iss"] = o["iss"]
            for k in ("ser", "lead", "call", "step", "guar", "g"): r[k] = r[k] or o.get(k, "")
        elif o["e"] > asof and key(o) not in seen and not (not o["d"] and (o["t"], o["e"]) in ends):
            out.append(copy.deepcopy(o))
    return out


def reports_of(code):
    now = datetime.now(KST)
    rows = api("list", corp_code=code, bgn_de=(now - timedelta(days=420)).strftime("%Y%m%d"),
               end_de=now.strftime("%Y%m%d"), pblntf_ty="A", last_reprt_at="Y", page_count=100)
    out = []
    for r in rows:
        m = re.search(r"(사업|반기|분기)보고서\s*\((\d{4})\.(\d{2})\)", r["report_nm"])
        if m: out.append((m[2] + m[3], r["rcept_dt"], r["rcept_no"], f"{m[1]}보고서 ({m[2]}.{m[3]})", m[1]))
    return sorted(out, reverse=True)


def month_end(ym):
    y, m = int(ym[:4]), int(ym[4:])
    return (datetime(y + m // 12, m % 12 + 1, 1) - timedelta(days=1)).strftime("%Y-%m-%d")


def fetch(cfg, code, rep, old, alias):
    ym, rcept_dt, rcept_no, name, typ = rep
    # 12월 결산법인 기준. 결산월이 다르면 companies.json에 fy_end를 적는다.
    fy = int(cfg.get("fy_end", 12)); y, m = int(ym[:4]), int(ym[4:])
    pos = (m - fy - 1) % 12 + 1  # 회계연도 몇 번째 달인지
    year = y if m <= fy else y + 1  # 결산일이 속한 해
    if fy != 12: year = y if pos <= 12 - fy else y - 1  # 회계연도가 시작한 해
    rc = {"사업": "11011", "반기": "11012"}.get(typ) or ("11013" if pos == 3 else "11014")
    q = dict(corp_code=code, bsns_year=year, reprt_code=rc)
    cur, u = parse_issues(api("detScritsIsuAcmslt", **q), cfg.get("unit"))
    reps = [cur]
    for by in range(year - 1, max(2014, year - 1 - LOOKBACK), -1):
        reps.append(parse_issues(api("detScritsIsuAcmslt", corp_code=code, bsns_year=by, reprt_code="11011"), cfg.get("unit"))[0])
    asof = month_end(ym)
    rows = merge(reps, old, asof)
    for r in rows: r["iss"] = alias.get(norm(r["iss"]), r["iss"])
    bal = {t: balance(api(p, **q), u) for t, p in BALANCE.items()}
    return dict(id=cfg["id"], name=cfg["name"], stock=cfg.get("stock", ""), bal=bal, asof=asof, report=name,
                filed=day(rcept_dt), url="https://dart.fss.or.kr/dsaf001/main.do?rcpNo=" + rcept_no,
                src=cfg["name"] + " " + name, note="", rcept=rcept_no, rows=rows)


def corp_codes(cfgs):
    raw = http("corpCode.xml")
    if raw[:2] != b"PK":
        t = ET.fromstring(raw); raise DartError(f"DART 오류 {t.findtext('status')}: {t.findtext('message')}")
    root = ET.fromstring(zipfile.ZipFile(io.BytesIO(raw)).read("CORPCODE.xml"))
    by_stock, by_name = {}, {}
    for x in root.iter("list"):
        c = x.findtext("corp_code").strip(); s = (x.findtext("stock_code") or "").strip()
        if s: by_stock[s] = c
        by_name.setdefault(norm(x.findtext("corp_name")), []).append(c)
    out = {}
    for c in cfgs:
        if c.get("stock"): out[c["id"]] = by_stock.get(c["stock"]); continue
        hits = {h for n in [c["name"], *c.get("aliases", [])] for h in by_name.get(norm(n), [])}
        out[c["id"]] = hits.pop() if len(hits) == 1 else None
    return out


def total(c): return {t: sum(r["a"] for r in c["rows"] if r["t"] == t) for t in BALANCE}


def refresh():
    cfgs = json.loads((HERE / "companies.json").read_text("utf-8"))
    alias = {norm(n): c["name"] for c in cfgs for n in [c["name"], *c.get("aliases", [])]}
    have = {c["id"]: c for c in STATE["data"]["companies"]}
    codes, log, changed, failed = corp_codes(cfgs), {}, False, False
    for cfg in cfgs:
        i, old = cfg["id"], have.get(cfg["id"])
        try:
            reps = reports_of(codes[i]) if codes.get(i) else []
            if not reps:
                par = have.get(cfg.get("parent"))
                if par and (not old or par["asof"] > old["asof"]):
                    rows = [r for r in par["rows"] if r["iss"] == cfg["name"]]
                    have[i] = {**par, "id": i, "name": cfg["name"], "stock": "", "rows": rows, "rcept": "",
                               "bal": {t: None for t in BALANCE}, "src": par["name"] + " 보고서의 " + cfg["name"] + " 발행분", "note": ""}
                    changed = True; log[i] = "정기보고서가 없어 지주사 보고서로 갱신"
                else: log[i] = "정기보고서 없음" + (", 기존 데이터 유지" if old else ", 표시할 데이터 없음")
                continue
            rep = reps[0]; asof = month_end(rep[0])
            if old and old.get("rcept") == rep[2]: log[i] = "새 보고서 없음 (" + old["report"] + ")"; continue
            if old and asof < old["asof"]: log[i] = "DART 최신 보고서가 보유분보다 오래됨"; continue
            new = fetch(cfg, codes[i], rep, old["rows"] if old else [], alias)
            if old and not old.get("rcept") and asof == old["asof"] and new["filed"] <= old["filed"]:
                # 사람이 확인한 첫 데이터는 그대로 두고, 받아온 값과 비교만 남긴다
                old["rcept"] = rep[2]; changed = True
                diff = {t: [new["bal"][t], old["bal"][t]] for t in BALANCE if new["bal"][t] is not None and new["bal"][t] != old["bal"][t]}
                log[i] = "수신 확인, 잔액표가 보유분과 일치" if not diff and any(v is not None for v in new["bal"].values()) else {"수신은 됐지만 다르거나 비어 있음 [DART, 보유] 백만원": diff}
                continue
            have[i] = new; changed = True
            t = total(new); off = [k for k in BALANCE if new["bal"][k] is not None and new["bal"][k] != t[k]]
            log[i] = f"{new['report']}로 갱신" + (f", 확인 필요: {', '.join(off)}" if off else "")
        except (DartError, KeyError, ValueError, IndexError) as e:
            failed = True; log[i] = f"실패, 기존 데이터 유지: {e if isinstance(e, DartError) else type(e).__name__}"
            if isinstance(e, DartError) and re.search(r"오류 0(1\d|20)", str(e)): break  # 키 문제나 호출 한도면 중단
    now = datetime.now(KST).isoformat(timespec="seconds")
    if changed:
        STATE["data"] = dict(updated=now, mode="OpenDART 자동", companies=[have[c["id"]] for c in cfgs if c["id"] in have])
        tmp = STORE.with_suffix(".tmp"); tmp.write_text(json.dumps(STATE["data"], ensure_ascii=False), "utf-8"); tmp.replace(STORE)
    STATE["status"] = {"상태": "일부 실패" if failed else "정상", "마지막 확인": now, "회사별": log}
    return not failed


def load():
    try: return json.loads(STORE.read_text("utf-8"))
    except (OSError, ValueError): pass
    d = json.loads((HERE / "seed.json").read_text("utf-8")); rows = d.pop("rows")
    for c in d["companies"]:
        iss = c.pop("issuers"); c["rows"] = [r for r in rows if r["iss"] in iss]
    return d


def loop():
    while True:
        try: ok = refresh()
        except Exception as e:
            ok = False
            STATE["status"] = {**STATE["status"], "상태": f"실패: {e if isinstance(e, DartError) else type(e).__name__}",
                               "마지막 확인": datetime.now(KST).isoformat(timespec="seconds")}
        print(json.dumps(STATE["status"], ensure_ascii=False), flush=True)
        time.sleep(86400 if ok else 3600)


class Web(BaseHTTPRequestHandler):
    def do_GET(self):
        p = self.path.split("?")[0]
        if p in ("/", "/index.html"): body, ct = (HERE / "index.html").read_bytes(), "text/html"
        elif p == "/data.json": body, ct = json.dumps(STATE["data"], ensure_ascii=False).encode(), "application/json"
        elif p == "/status": body, ct = json.dumps(STATE["status"], ensure_ascii=False, indent=2).encode(), "application/json"
        else: return self.send_error(404)
        self.send_response(200); self.send_header("Content-Type", ct + "; charset=utf-8")
        self.send_header("Content-Length", str(len(body))); self.send_header("Cache-Control", "no-cache")
        self.end_headers(); self.wfile.write(body)

    def log_message(self, *a): pass


if __name__ == "__main__":
    STATE["data"] = load()
    threading.Thread(target=loop, daemon=True).start()
    ThreadingHTTPServer(("0.0.0.0", int(os.environ.get("PORT", 8080))), Web).serve_forever()
