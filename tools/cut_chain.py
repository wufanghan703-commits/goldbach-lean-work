"""Chain: once the catalogue scan is complete, generate and compile every
splittable cut task that has no verified .olean yet, then stop.

Run detached:  py -X utf8 .tmp/cutfiles3/chain.py
"""
import json
import pathlib
import subprocess
import sys
import time

WS = pathlib.Path(r"D:\CR400BF-5033\工具\dsh-data\default-workspace")
CAT = WS / ".tmp" / "taskprep" / "catalog.jsonl"
DIR = WS / ".tmp" / "cutfiles3"
LOG = DIR / "chain.log"
TOTAL = 1139


def log(msg: str) -> None:
    line = time.strftime("%Y-%m-%dT%H:%M:%S ") + msg
    with LOG.open("a", encoding="utf-8") as fh:
        fh.write(line + "\n")


def count_catalog() -> int:
    if not CAT.exists():
        return 0
    return sum(1 for line in CAT.open(encoding="utf-8") if line.strip())


def missing() -> list:
    rows = [json.loads(l) for l in CAT.open(encoding="utf-8") if l.strip()]
    split = [r["id"] for r in rows if r.get("status") in ("PREFIX", "BASE", "PI")]
    compiled = {p.stem for p in DIR.glob("*.olean")}
    return [i for i in split if i.split("-")[-1] not in compiled]


def main() -> int:
    log("chain start")
    last = -1
    while True:
        n = count_catalog()
        if n != last:
            log(f"catalog={n}/{TOTAL}")
            last = n
        if n >= TOTAL:
            break
        time.sleep(60)
    for round_no in range(1, 8):
        ids = missing()
        log(f"round {round_no}: {len(ids)} splittables without olean")
        if not ids:
            log("nothing left")
            return 0
        cmd = [sys.executable, "-X", "utf8", str(DIR / "prep.py"), "--ids", ",".join(ids),
               "--compile-top", "999", "--sleep", "1"]
        log("running prep for " + str(len(ids)))
        proc = subprocess.run(cmd, cwd=str(WS), capture_output=True, text=True, encoding="utf-8", errors="replace")
        log(f"prep exit={proc.returncode} tail={(proc.stdout + proc.stderr).strip()[-400:]}")
        time.sleep(5)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
