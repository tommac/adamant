#!/usr/bin/env python3
"""Plant one fault at a time in the browser port and record which check notices it.

  seeded_faults.py RECORDINGS OUT.json [--count 60] [--seed 20261223] [--jobs 4]

RECORDINGS is target/wasm/check after `wasm/check.py --arm64 .` on the same sources. A fault changes one token of
a module in FAULTY: a comparison, a connective, or an integer literal (n becomes n+1). Sites are drawn at random
with a fixed seed, before anything is run. Each faulty port is guest-compiled and cross-checked like the real one, then given to

  replay   the recorded ARM64 exchanges (tests/replay.mjs)
  rules    tests/audit.mjs and the attack tests of tests/security.py

A fault that does not compile is replaced by the next one in the drawn order and counted. The unchanged port runs first and
has to pass everything. Some faults change nothing that can be observed. The script cannot tell
them from missed ones; unnoticed.json holds a reading by hand.
"""
from __future__ import annotations
import argparse, json, random, re, subprocess, sys, tempfile, threading, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "wasm"))
import build  # noqa: E402

FAULTY = ("hal", "json", "tools", "http")   # the recorded results are from before json and tools were split off http
SWAP = {"==": "!=", "!=": "==", "<": "<=", "<=": "<", ">": ">=", ">=": ">", "&": "|", "|": "&"}
SITE = re.compile(r'"(?:\\.|[^"\\])*"|;[^\n]*|\((==|!=|<=|>=|<|>|&|\|) |(?<![\w$.%#@"-])(\d+)(?![\w."])')


def sites(name: str) -> list:
    text, out, fn = (build.HERE / f"{name}.bfc").read_text(encoding="utf-8"), [], [(m.start(), m[1]) for m in re.finditer(r"^fn (\w+)", (build.HERE / f"{name}.bfc").read_text(encoding="utf-8"), re.M)]
    for m in SITE.finditer(text):
        k = 1 if m[1] else 2 if m[2] else 0
        inside = [f for at, f in fn if at < m.start()]
        if k and inside and not text[text.rfind("\n", 0, m.start()) + 1:].startswith("fn "):   # not in a signature line
            out.append({"file": name, "at": m.start(k), "old": m[k], "new": SWAP[m[1]] if k == 1 else str(int(m[2]) + 1),
                        "kind": "literal" if k == 2 else "connective" if m[1] in "&|" else "comparison",
                        "function": inside[-1], "line": text.count("\n", 0, m.start()) + 1})
    return out


def command(cmd: list, limit: int) -> tuple:
    try:
        r = subprocess.run([str(c) for c in cmd], text=True, capture_output=True, timeout=limit)
        return r.returncode, r.stdout + r.stderr
    except subprocess.TimeoutExpired:
        return 124, "time limit"


def trial(fault: dict | None, recs: list, text: Path) -> dict | None:
    with tempfile.TemporaryDirectory() as d:
        d = Path(d); (d / "vol").mkdir(); own = {}
        if fault:
            t = (build.HERE / f"{fault['file']}.bfc").read_text(encoding="utf-8"); a = fault["at"]
            assert t[a:a + len(fault["old"])] == fault["old"]
            own[fault["file"]] = d / f"{fault['file']}.bfc"
            own[fault["file"]].write_text(t[:a] + fault["new"] + t[a + len(fault["old"]):], encoding="utf-8")
        kernel = [build.ROOT / f"{m}.bfc" for m in build.KERNEL]
        port = [own.get(m, build.HERE / f"{m}.bfc") for m in build.HAL]
        arm = {"text": text, "ledger": build.HERE / "tests/ledger_arm64.bfc", **own}
        try:
            build.compile_module("units", kernel + port + [build.HERE / "tests/units.bfc"], d, unsupported_ok=True)
            build.compile_module("arm64text", kernel + [arm.get(m, build.HERE / f"{m}.bfc") for m in build.HAL if m not in ("tab", "site", "ui")], d)
        except SystemExit:
            return None
        rc, out = command(["node", build.HERE / "tests/replay.mjs", d / "arm64text.wasm", d / "vol", *recs], 300)
        m = re.search(r'"different":(\d+)', out)
        r = {"replay": rc != 0, "replay_different": int(m[1]) if m else None}
        rc, out = command(["node", build.HERE / "tests/audit.mjs", d / "units.wasm"], 60)
        m = re.search(r'"failed":(\d+)', out)
        r |= {"audit": rc != 0 or not m or m[1] != "0"}
        rc, out = command([sys.executable, "-B", build.HERE / "tests/security.py", d / "units.wasm", "-j", "3"], 600)
        r |= {"attack": rc != 0, "attack_failed": len(re.findall(r"^FAIL", out, re.M))}
        return r | {"rules": r["audit"] or r["attack"]}


def main() -> None:
    ap = argparse.ArgumentParser(); ap.add_argument("recordings", type=Path); ap.add_argument("out", type=Path)
    ap.add_argument("--count", type=int, default=60); ap.add_argument("--seed", type=int, default=20261223); ap.add_argument("--jobs", type=int, default=4)
    a = ap.parse_args()
    recs = sorted(p for p in a.recordings.glob("*.json") if p.name not in ("page.json", ".baifai-cache.json"))
    text = a.recordings / "arm64_text.bfc"
    every = [s for name in FAULTY for s in sites(name)]
    order = random.Random(a.seed).sample(every, len(every))
    base = trial(None, recs, text)
    if not base or base["replay"] or base["rules"]:
        raise SystemExit(f"the unchanged port does not pass: {base}")
    done, broken, lock, queue = [], [], threading.Lock(), iter(enumerate(order))

    def worker(_):
        while True:
            with lock:
                if len(done) + busy[0] >= a.count: return
                n, fault = next(queue); busy[0] += 1
            r = trial(fault, recs, text)
            with lock:
                busy[0] -= 1
                (done if r else broken).append({"draw": n, **fault, **(r or {})})
                print(len(done), len(broken), fault["file"], fault["function"], fault["old"], fault["new"], r, flush=True)

    busy, t0 = [0], time.time()
    with ThreadPoolExecutor(a.jobs) as pool: list(pool.map(worker, range(a.jobs)))
    done.sort(key=lambda f: f["draw"])
    both = lambda x, y: sum(f["replay"] == x and f["rules"] == y for f in done)
    res = {"seed": a.seed, "sites": len(every), "recordings": len(recs), "faults": len(done), "did_not_compile": len(broken), "seconds": round(time.time() - t0),
           "both": both(True, True), "only_replay": both(True, False), "only_rules": both(False, True), "neither": both(False, False),
           "module_sources": {n: build.sha(build.HERE / f"{n}.bfc") for n in (*FAULTY, "ledger")}, "results": done, "not_compiled": sorted(broken, key=lambda f: f["draw"])}
    a.out.write_text(json.dumps(res, indent=1) + "\n")
    print({k: res[k] for k in ("faults", "did_not_compile", "both", "only_replay", "only_rules", "neither", "seconds")})


if __name__ == "__main__":
    main()
