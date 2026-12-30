#!/usr/bin/env python3
"""Break Parley on purpose, one line at a time, and see that its check notices.

  PYTHON parley/breaks.py BAIFAI_ROOT [part of a name ...]

Each entry is a mistake somebody could make: it builds, and the gate of the types does not see it. A check that lets one pass
does not test what it says. Python only copies files, starts the builds and reads the results.
"""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
# (module, what is wrong, text, text instead)
BREAKS = [
    ('lineage', 'a charge is not taken from what is left', '(@six 0 (@sl t (w+ o 160) (w+ o 208)) $4) (@six 2 (@sl t (w+ o 208) (w+ o 256)) $4)', '(@sl t (w+ o 160) (w+ o 208)) (@six 2 (@sl t (w+ o 208) (w+ o 256)) $4)'),
    ('lineage', 'a charge is not counted as spent', '(@six 2 (@sl t (w+ o 208) (w+ o 256)) $4)', '(@sl t (w+ o 208) (w+ o 256))'),
    ('lineage', 'a gift costs the maker nothing', '(@six 0 (@six 0 (@sl t (w+ o 160) (w+ o 208)) $4) p)', '(@six 0 (@sl t (w+ o 160) (w+ o 208)) p)'),
    ('lineage', 'a new task takes no place', '(p (@cost $5 0 0 0 0 0))', '(p (@cost 0 0 0 0 0 0))'),
    ('lineage', 'what an ended task had is lost', '(l (@six 1 (@sl t (w+ $2 160) (w+ $2 208)) (@sl t (w+ $1 160) (w+ $1 208))))', '(l (@sl t (w+ $2 160) (w+ $2 208)))'),
    ('lineage', 'an ended task keeps what it had', '$1 160 (@zeros 144)', '$1 160 (@sl t (w+ $1 160) (w+ $1 304))'),
    ('lineage', 'what an ended task spent is forgotten', '(s (@six 2 (@sl t (w+ $2 208) (w+ $2 256)) (@sl t (w+ $1 208) (w+ $1 256))))', '(s (@sl t (w+ $2 208) (w+ $2 256)))'),
    ('lineage', 'all goes to the root, not to the maker', '(if (== m 1) (@ld64 $0 (w+ $2 16)) m)', '(@ld64 $0 (w+ $2 16))'),
    ('lineage', 'the write path is not asked', '(if (== n 0) true (if (!= (@limit_tree $0) $1)', '(if (>= n 0) true (if (!= (@limit_tree $0) $1)'),
    ('lineage', 'budgets count for nobody', 'fn pays(Os I Bytes)->B:(== (@lacks $0 $1 $2 0) -1)', 'fn pays(Os I Bytes)->B:(>= (@lacks $0 $1 $2 0) -1)'),
    ('lineage', 'expired tasks give nothing back', '(if (== (.1 e) 0) $0 (@lin_after', '(if (>= (.1 e) 0) $0 (@lin_after'),
    ('hal', 'a commit counts no bytes', '(@lasting (@running $0) v)', '0'),
    ('parley', 'rows are not checked when loading', '(@rows_ok k t (.8 $2) 0 640)', 'true'),
    ('parley', 'the journal is not checked when loading', '(@jrn_ok k g (.9 $2))', 'true'),
    ('parley', 'orders are not checked when loading', '(@rows_ok k d (.10 $2) 8 512)', 'true'),
    ('lineage', 'an order holds nothing', '(h (@cost 0 0 0 (@ld64 $4 24) (@ld64 $4 32) 0))', '(h (@cost 0 0 0 0 0 0))'),
    ('lineage', 'an order leaves the budget as it was', '(@row_put t o 128 (@j (list Bytes (@jrn_link $2 (@sl t (w+ o 128) (w+ o 160)) $3) (@six 0 (@sl t (w+ o 160) (w+ o 208)) $4) (@six 2 (@sl t (w+ o 208) (w+ o 256)) s)', '(@row_put t o 128 (@j (list Bytes (@jrn_link $2 (@sl t (w+ o 128) (w+ o 160)) $3) (@sl t (w+ o 160) (w+ o 208)) (@six 2 (@sl t (w+ o 208) (w+ o 256)) s)'),
    ('orders', 'what was charged comes back too', '(@cost 0 0 0 (- 1 $3) (- $2 $4) 0)', '(@cost 0 0 0 (- 1 $3) $2 0)'),
    ('orders', 'a charge is not counted as spent', '(@cost 0 0 0 $3 $4 0))))', '(@cost 0 0 0 $3 0 0))))'),
    ('orders', 'an id that was used is forgotten', '(if (if (== (@ld64 $0 (w+ $3 8)) $1) (== (@lin_text $0 (w+ $3 376)) $2) false) $3', '(if false $3'),
    ('orders', 'the recipient is read from what nobody committed', '(let ((v (@running $0)) (i (@kv_find v $1)))', '(let ((v (.1 $0)) (i (@kv_find v $1)))'),
    ('orders', 'any record names a recipient', '(if (@in_write w 2 $2) (if (@utf8_ok', '(if (>= (bytes_len $2) 0) (if (@utf8_ok'),
    ('orders', 'whoever may mint says how an order ended', '(if (@ord_open $0 $1 $2 $3) (== (.2 $4) 1) false)', '(@ord_open $0 $1 $2 $3)'),
    ('orders', 'a receipt needs no signature', '(@ed_ok (@rcpt_key (@lin_text w 136)) $4 (@rcpt_msg (@rcpt_text (@ord_text $0 w) $2 $3)))', '(>= (bytes_len $4) 0)'),
    ('orders', 'a receipt does not say the charge', '(@rcpt_text (@ord_text $0 w) $2 $3)', '(@rcpt_text (@ord_text $0 w) $2 0)'),
    ('orders', 'more can be charged than was ordered', '(if (>= (@hold_rest (@ld64 t (w+ o 40)) $3) 0) (| (== $2 2) (== $3 0)) false)', '(| (== $2 2) (== $3 0))'),
    ('orders', 'an end can be changed', '(if (== (@order_next (@ld64 t (w+ o 24)) $2 1) 0) false', '(if (== (@order_next 1 $2 1) 0) false'),
    ('orders', 'an order stays with a task that has ended', '(@ord_moved (if (== n h) $0 ', '(@ord_moved (if (== n n) $0 '),
    ('orders', 'an order whose end is known leaves at once', '(< (@lin_at $2 (@ld64 $0 (w+ $1 8)) 0) 0))', 'true)'),
    ('orders', 'an unknown order leaves when its task has ended', '(if (== (@ld64 $0 (w+ $1 24)) 1) false (<', '(if (== (@ld64 $0 (w+ $1 24)) 4) false (<'),
    ('orders', 'the newest number comes from what is stored', '(if (== (bytes_len (@ods $0)) 0) 0 (@ld64 (@ods $0) 0))', '(/ (bytes_len (@ods $0)) 512)'),
    ('orders', 'the signature goes out for an ended order', '(@opt (== (@ld64 w 24) 1) (@j (list Bytes (@s ",', '(@opt (>= (@ld64 w 24) 1) (@j (list Bytes (@s ",'),
    ('orders', 'a task sees all orders', '(if (== me 1) true (if (== (@ld64 t (w+ $1 8)) me)', '(if (>= me 1) true (if (== (@ld64 t (w+ $1 8)) me)'),
]
GROUPS = ("budgets:1 lineage:1 lineage:2 lineage:3 lineage:4 full:1 damage:1 long:1 mints:1 journal:1 orders:1 receipts:1 "
          "market:1 market:2 market:3 many:1 rush:1 buys:1").split()


def noticed(entry: tuple[str, str, str, str], baifai: str) -> str:
    """The groups of the check that fail with this mistake, or empty."""
    mod, _, old, new = entry
    with tempfile.TemporaryDirectory(prefix="breaks.") as tmp:
        for d in ("kernel", "wasm", "parley", "fs", "db", "crypto", "net", "services", "toolchain"):
            shutil.copytree(ROOT / d, Path(tmp) / d, ignore=shutil.ignore_patterns("*.wasm", "__pycache__"))
        shutil.copy(ROOT / "Makefile", tmp)
        p = Path(tmp) / ("parley" if mod == "parley" else "wasm") / f"{mod}.bfc"
        s = p.read_text(encoding="utf-8")
        p.write_text(s.replace(old, new), encoding="utf-8")
        r = subprocess.run(["make", "target/parley/parley", "target/parley/fault", "target/parley/check", f"BAIFAI_ROOT={baifai}"], cwd=tmp, capture_output=True, text=True)
        if r.returncode:
            raise SystemExit(f"{entry[1]}: does not build\n{(r.stdout + r.stderr)[-1500:]}")
        r = subprocess.run([f"{tmp}/target/parley/check", "\n".join(GROUPS)], capture_output=True, text=True)
        return ", ".join(line.split()[1] for line in r.stdout.split("\n") if line.startswith("FAIL"))


def main() -> None:
    baifai, only = sys.argv[1], sys.argv[2:]
    todo = [b for b in BREAKS if not only or any(o in b[1] for o in only)]
    for mod, what, old, _ in todo:
        n = (ROOT / ("parley" if mod == "parley" else "wasm") / f"{mod}.bfc").read_text(encoding="utf-8").count(old)
        if n != 1:
            raise SystemExit(f"{what}: its line is there {n} times")
    with ThreadPoolExecutor(3) as pool:
        found = []
        for b, by in zip(todo, pool.map(lambda b: noticed(b, baifai), todo)):
            print(f"{b[1]}: {'noticed by ' + by if by else 'NOT NOTICED'}", flush=True)
            found.append(bool(by))
    print(f"{sum(found)} of {len(found)} mistakes noticed")
    sys.exit(0 if all(found) else 1)


if __name__ == "__main__":
    main()
