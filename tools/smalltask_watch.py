"""Watch for newly published low-point tasks and for the cut channel opening.

Polls the public catalogue snapshot (one request, ~1 MB, ~2 s), diffs gap ids,
and for every *new* id fetches its task detail to learn points/role.  Alerts are
recorded when

  * a new non-cut task is cheap (points <= --threshold), or
  * a new/known cut task reports takes_cuts = true (cut channel unfrozen).

Usage:  py -X utf8 smalltask_watch.py [--interval 120] [--threshold 400] [--once]
"""
import argparse
import json
import pathlib
import time
import urllib.error
import urllib.parse
import urllib.request

SITE = "https://www.goldbach.tech"
WS = pathlib.Path(r"D:\CR400BF-5033\工具\dsh-data\default-workspace")
OUT = WS / ".tmp" / "cutscan"
STATE = OUT / "small_ids.json"
ALERTS = OUT / "small_alerts.jsonl"
ALERT_MD = OUT / "ALERT.md"
HEARTBEAT = OUT / "small_heartbeat.txt"
HDRS = {"Accept": "application/json", "User-Agent": "dsh-smallwatch"}


def log(msg: str) -> None:
    line = time.strftime("%Y-%m-%dT%H:%M:%S ") + msg
    print(line, flush=True)
    with (OUT / "small_watch.log").open("a", encoding="utf-8") as fh:
        fh.write(line + "\n")


def get_json(url: str, timeout: int = 120, retries: int = 2):
    for attempt in range(retries + 1):
        try:
            req = urllib.request.Request(url, headers=HDRS)
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                return json.load(resp)
        except urllib.error.HTTPError as exc:
            if exc.code == 429 and attempt < retries:
                log("429 rate limited, sleeping 90s")
                time.sleep(90)
                continue
            raise


def catalogue_ids():
    data = get_json(SITE + "/api/catalogue-status")
    return data.get("gaps") or []


def task_detail(ident: str):
    return get_json(SITE + "/api/task?lemma=" + urllib.parse.quote(ident), timeout=60)


def load_ids() -> list:
    if STATE.exists():
        try:
            return json.loads(STATE.read_text(encoding="utf-8"))
        except Exception:
            return []
    return []


def alert(rec: dict) -> None:
    with ALERTS.open("a", encoding="utf-8") as fh:
        fh.write(json.dumps(rec, ensure_ascii=False) + "\n")
    with ALERT_MD.open("a", encoding="utf-8") as fh:
        fh.write(
            f"\n## {rec['at']}  {rec['id']}\n"
            f"- points: {rec.get('points')}  role: {rec.get('role')}  cut: {rec.get('cut')}  takes_cuts: {rec.get('takes_cuts')}\n"
            f"- plain: {str(rec.get('plain'))[:300]}\n"
        )
    log(f"ALERT {rec['id']} points={rec.get('points')} role={rec.get('role')} cut={rec.get('cut')}")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--interval", type=int, default=120)
    ap.add_argument("--threshold", type=int, default=400)
    ap.add_argument("--once", action="store_true")
    args = ap.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    known = set(load_ids())
    first = not known
    log(f"start interval={args.interval}s threshold={args.threshold} known={len(known)} first={first}")
    while True:
        try:
            gaps = catalogue_ids()
        except Exception as exc:
            log(f"catalogue-error {exc}")
            time.sleep(max(args.interval, 120))
            continue
        ids = [g.get("id") for g in gaps if g.get("id")]
        fresh = [i for i in ids if i not in known]
        if not first:
            for ident in fresh:
                try:
                    d = task_detail(ident)
                except Exception as exc:
                    log(f"detail-error {ident} {exc}")
                    time.sleep(2)
                    continue
                cut = ident.startswith("L-goldbach-cut-")
                rec = {
                    "at": time.strftime("%Y-%m-%dT%H:%M:%S"),
                    "id": ident,
                    "points": d.get("points"),
                    "role": d.get("role"),
                    "cut": cut,
                    "takes_cuts": d.get("takes_cuts"),
                    "plain": d.get("plain_statement"),
                }
                if (not cut and (d.get("points") or 0) <= args.threshold) or d.get("takes_cuts"):
                    alert(rec)
                time.sleep(1)
        known |= set(ids)
        STATE.write_text(json.dumps(sorted(known), ensure_ascii=False), encoding="utf-8")
        HEARTBEAT.write_text(
            time.strftime("%Y-%m-%dT%H:%M:%S") + f" ids={len(ids)} known={len(known)} fresh={len(fresh) if not first else '-'}\n",
            encoding="utf-8",
        )
        log(f"tick ids={len(ids)} known={len(known)} fresh={len(fresh) if not first else '-'}")
        first = False
        if args.once:
            return 0
        time.sleep(args.interval)


if __name__ == "__main__":
    raise SystemExit(main())
