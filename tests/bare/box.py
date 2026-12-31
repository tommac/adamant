#!/usr/bin/env python3
"""The workbench of the machine (box/) by itself: candidates against a requirement, links, runs, declarations.

  tests/bare/box.py BOX.img [NAME...]

Every candidate has one thing wrong with it, and the workbench has to refuse it at the stage that is about it and say what it is. The image from its sources
(task `make`) is compared by tools/build.py, and as a job of the machine by tests/security/test_jobs.py and test_code.py.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import struct
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "tools"), str(ROOT / "tests/bare")]
os.environ.setdefault("BARE_CPU", "hvf")
import machine  # noqa: E402

BOX = b""
MIB = 64
TOP = 2 ** 63 - 1

# The plan's first application: a pure function that says how much of a wish is reserved.
MUST = """!bf2 allocate
; How much of a wish is reserved. $0 = stock, $1 = quantity, $2 = what has to stay. All of it or nothing.
fn free(I I)->I ? (& (>= $0 0) (>= $1 0)) ! (& (>= $ret 0) (<= $ret $0)):(if (> $0 $1) (- $0 $1) 0)
fn allocate(I I I)->I ? (& (>= $0 0) (& (>= $1 0) (>= $2 0))) ! (& (<= $ret $1) (& (>= $ret 0) (<= $ret $0))):0
test zero:(assert (== (@allocate 0 0 0) 0))
test short:(assert (== (@allocate 5 4 2) 0))
test enough:(assert (== (@allocate 5 3 2) 3))
"""
GOOD = MUST.replace(":0\ntest", "\n  :(if (<= $1 (@free $0 $2)) $1 0)\ntest", 1)
CASES = [{"call": "allocate", "with": w, "gives": g} for w, g in (([0, 0, 0], 0), ([TOP, TOP, 0], TOP), ([TOP, 1, TOP], 0), ([10, 8, 3], 0))] + [{"call": "allocate", "with": [-1, 8, 3], "refuses": "E_"}]
HIDDEN = [{"call": "allocate", "with": [100, 70, 30], "gives": 70}, {"call": "allocate", "with": [100, 71, 30], "gives": 0}]


def pack(files: dict) -> bytes:
    return b"".join(struct.pack("<I", len(k)) + k.encode() + struct.pack("<I", len(v)) + v for k, v in files.items())


def unpack(b: bytes) -> dict:
    out, i = {}, 0
    while i < len(b):
        n = struct.unpack_from("<I", b, i)[0]
        k = b[i + 4 : i + 4 + n].decode()
        i += 4 + n
        n = struct.unpack_from("<I", b, i)[0]
        out[k] = b[i + 4 : i + 4 + n]
        i += 4 + n
    return out


def ask(files: dict, mib: int = MIB) -> bytes:
    a = machine.Arena(BOX, machine.Disk(blocks=1), size=mib << 20, ms=600000, checked=b"")
    try:
        return a.ask(pack(files))
    finally:
        a.cpu.close()


def answer(files: dict, mib: int = MIB) -> dict:
    out = ask(files, mib)
    assert out[:1] == b"\0", out[:600]
    return unpack(out[1:])


def check(src: str, must: str = MUST, cases=CASES, hidden=HIDDEN, open_=("allocate",), last: bytes = b"", steps: int = 100000, **modules):
    f = {"!": b"check", "must": must.encode(), "open": json.dumps(open_).encode(), "cases": json.dumps(cases).encode(), "hidden": json.dumps(hidden).encode(), "source": src.encode(),
         "steps": struct.pack("<I", steps), "last": last, **{f"{n}.bf": m for n, m in modules.items()}}
    got = answer(f)
    report = json.loads(got["report"])
    assert ("module" in got) == report["passed"], report
    return report, got.get("module", b"")


def refused(stage: str, says: str, src: str, **more) -> dict:
    report, _ = check(src, **more)
    assert not report["passed"] and report["stage"] == stage and says in json.dumps(report["why"]), (stage, says, report)
    return report


def change(old: str, new: str, src: str = GOOD) -> str:
    assert old in src, old
    return src.replace(old, new)


def test_a_good_candidate():
    report, module = check(GOOD)
    assert report["passed"] and (report["tests"], report["cases"], report["hidden"], report["differs"]) == (3, len(CASES), len(HIDDEN), []), report
    assert report["module_sha256"] == hashlib.sha256(module).hexdigest()
    again, same = check(GOOD)
    assert (again, same) == (report, module), "the same question has another answer"
    other, _ = check(change("(if (<= $1 (@free $0 $2)) $1 0)", "(let ((f (@free $0 $2))) (if (> $1 f) 0 $1))"))
    assert other["passed"] and other["policy_sha256"] == report["policy_sha256"] and other["module_sha256"] != report["module_sha256"], "the requirement's digest depends on the body that is open"
    more, _ = check(GOOD, cases=CASES[:1])
    assert more["policy_sha256"] == report["policy_sha256"]
    must = change("(<= $ret $0))):0", "(< $ret 9))):0", MUST)
    with_, _ = check(change("(<= $ret $0)))\n", "(< $ret 9)))\n"), must=must, cases=[], hidden=[])
    assert not with_["passed"] and with_["stage"] == "proof", with_


def test_the_requirement_stays_as_it_is():
    cond = "(& (>= $0 0) (& (>= $1 0) (>= $2 0)))"
    refused("promises", "another condition for its callers", change(cond, "(& (> $0 0) (& (>= $1 0) (>= $2 0)))"))
    refused("promises", "another promise", change("(& (<= $ret $1) (& (>= $ret 0) (<= $ret $0)))", "(>= $ret 0)"))
    refused("promises", "another promise", change(" ! (& (<= $ret $1) (& (>= $ret 0) (<= $ret $0)))", ""))
    refused("promises", "it is not the same", change("(if (> $0 $1) (- $0 $1) 0)", "(if (>= $0 $1) (- $0 $1) 0)"))
    refused("promises", "it is missing", change("test short:(assert (== (@allocate 5 4 2) 0))\n", ""))
    refused("promises", "it is not the same", change("(@allocate 5 4 2) 0)", "(@allocate 5 2 2) 2)"))
    refused("promises", "it has effects", GOOD + "fn x()->I eff(clock):(clock_now)\n")
    refused("promises", "leaves it open and does not have it", GOOD, open_=("allocate", "other"))
    refused("requirement", "E_", GOOD, must=MUST + "fn x(")


def judge(function: str, arguments: list, result, source: str = "") -> dict:
    f = answer({"!": b"judge", "source": (source or GOOD).encode(), "function": function.encode(), "arguments": json.dumps(arguments).encode(), "result": json.dumps(result).encode(), "steps": struct.pack("<I", 100000)})
    return {"valid": True} if f.get("valid") == b"true" else json.loads(f["why"])


def test_a_value_is_judged_by_type_and_promise() -> None:
    assert judge("allocate", [5, 3, 2], 3) == {"valid": True}
    assert judge("allocate", [5, 3, 2], 0) == {"valid": True}           # allowed by the promise, though not what the function returns: the judge says no more than that
    assert judge("allocate", [5, 3, 2], 4)["code"] == "E_POSTCONDITION"  # more than was asked for
    assert judge("allocate", [5, 3, 2], -1)["code"] == "E_POSTCONDITION"
    assert judge("allocate", [-5, 3, 2], 0)["code"] == "E_PRECONDITION"
    for other in ("3", True, None, [3], {"tuple": [3]}, 3.5):
        assert "valid" not in judge("allocate", [5, 3, 2], other), other
    assert "valid" not in judge("allocate", [5, 3], 3)                  # an argument is missing
    pairs = """!bf2 pairs
fn split(I [I])->(* I [I]) ! (& (== (.0 $ret) $0) (== (list_len (.1 $ret)) (list_len $1))):(tup $0 $1)
fn free(I)->I:(+ $0 1)
fn twice([(* I S)] [(* I S)])->[(* I S)] ! (== (list_len $ret) (list_len $0)):$0
"""
    assert judge("split", [7, [1, 2]], [7, [3, 4]], pairs) == {"valid": True}
    assert judge("split", [7, [1, 2]], [7, [3]], pairs)["code"] == "E_POSTCONDITION"
    assert "valid" not in judge("split", [7, [1, 2]], [7, 3], pairs)
    assert judge("free", [7], 99, pairs) == {"valid": True}             # no promise, so only the type counts
    assert "valid" not in judge("free", [7], "8", pairs)
    assert judge("twice", [[[1, "a"]], []], [[2, "$ret"]], pairs) == {"valid": True}
    assert "valid" not in judge("twice", [[[1, "a"]], []], [[2, 3]], pairs)


def test_types_are_compared_and_not_their_numbers():
    """A type that occurs often is a number in the wire form: here number 0 is a pair in the requirement and three numbers in the source."""
    must = "!bf2 pair\nfn swap((* I I))->(* I I) ! (== (.0 $ret) (.1 $0)):$0\n"
    good = must.replace(":$0", ":(tup (.1 $0) (.0 $0))")
    more = dict(must=must, cases=[], hidden=[], open_=("swap",))
    report, _ = check(good, **more)
    assert report["passed"], report
    refused("promises", "another type of result", "!bf2 pair\nfn swap((* I I I))->(* I I I) ! (== (.0 $ret) (.1 $0)):(tup (.1 $0) (.0 $0) 7)\n", **more)
    # and the same type under another number, or under none, is still the same type
    report, _ = check(good.replace("(tup (.1 $0) (.0 $0))", "(@turn (tup $0 1))") + "fn turn((* (* I I) I))->(* I I) ! (== (.0 $ret) (.1 (.0 $0))):(let ((p (.0 $0))) (tup (.1 p) (.0 p)))\n", **more)
    assert report["passed"], report


def test_what_is_wrong_with_the_code():
    refused("tests", '"alias": "short"', MUST.replace(":0\ntest", ":$1\ntest", 1).replace("(<= $ret $0)", "true"), must=MUST.replace("(<= $ret $0)", "true"))
    refused("tests", '"alias": "enough"', MUST)
    refused("proof", "", change("$1 0)\ntest", "$1 $0)\ntest"))
    refused("build", "E_DIVERGE", GOOD + "fn x(I)->I:(@x $0)\n")
    refused("proof", "", GOOD + "fn x(I)->I ~ (clamp $0 0 9):(if (> $0 9) 0 (@x $0))\n")
    refused("build", "E_COMPACT_SYNTAX", GOOD + "fn x(")
    refused("build", "E_SOURCE", '{"declarations":[]}')
    refused("build", "E_", change("(@free $0 $2)", "(@nothing $0 $2)"))
    short = "test short:(assert (== (@allocate 5 4 2) 0))\n"
    r = refused("cases", '"got": 1', change("(<= $1 (@free $0 $2))", "(<= $1 $0)").replace(short, ""), must=MUST.replace(short, ""))
    assert r["why"]["case"] == CASES[2], r
    # of a hidden case nothing but the number comes out
    r = refused("hidden", "", change("(if (<= $1", "(if (== $1 71) 1 (if (<= $1").replace("$1 0)\ntest", "$1 0))\ntest").replace("(== $1 71) 1", "(== $1 71) (if (> $0 0) 1 0)"))
    assert r["why"] == {"failed": 1, "of": 2}, r
    refused("tests", "", GOOD, steps=3)


def test_against_the_last_one():
    _, last = check(GOOD)
    one = [{"call": "allocate", "with": [8, 5, 3], "gives": 0}]
    other = lambda s: change("(@allocate 5 3 2) 3)", "(@allocate 5 2 2) 2)", s)
    report, _ = check(other(change("(if (<=", "(if (<")), last=last, cases=one, hidden=[], must=other(MUST))
    assert report["passed"] and report["differs"] == [{"case": one[0], "before": 5, "now": 0}], report


def test_links():
    _, module = check(GOOD)
    must = '!bf2 basket\nfn basket(I I I)->I ? (& (>= $0 0) (& (>= $1 0) (>= $2 0))) ! (>= $ret 0):0\ntest two:(assert (== (@basket 9 2 3) 5))\n'
    src = must.replace(":0\ntest", ":(let ((a (@allocate $0 $1 0))) (+ (/ a 1) (@allocate (- $0 a) $2 0)))\ntest", 1).replace("(+ (/ a 1)", "(+ a") + '!use "allocate.bf" (@allocate)\n'
    refused("build", "", src, must=must, cases=[], hidden=[], open_=("basket",))
    report, linked = check(src, must=must, cases=[{"call": "basket", "with": [9, 9, 1], "gives": 9}], hidden=[], open_=("basket",), allocate=module)
    assert report["passed"], report
    got = answer({"!": b"run", "module": linked, "function": b"basket", "arguments": b"[10,4,5]", "steps": struct.pack("<I", 1000)})
    assert got["result"] == b"9", got


def test_run():
    _, module = check(GOOD)
    run = lambda args, steps=1000, f=b"allocate": ask({"!": b"run", "module": module, "function": f, "arguments": args, "steps": struct.pack("<I", steps)})
    assert unpack(run(b"[7,3,2]")[1:])["result"] == b"3"
    for no in (run(b"[-1,3,2]"), run(b"[1]"), run(b"[7,3,2]", 1), run(b"[7,3,2]", 1000, b"nothing"), run(b"{"), ask({"!": b"other"}), ask({"!": b"run", "module": module[:-9], "function": b"allocate", "arguments": b"[1,1,1]", "steps": b"\1\1\0\0"})):
        assert no[:1] == b"\1" and "code" in json.loads(no[1:]), no


def test_a_refusal_is_short():
    deep = "!bf2 deep\nfn deep(I)->I ~ $0 ? (& (>= $0 0) (<= $0 100000)):(if (<= $0 0) 0 (@deep (- $0 1)))\n"
    report, module = check(deep, must=deep, cases=[], hidden=[], open_=("deep",))
    assert report["passed"], report
    out = ask({"!": b"run", "module": module, "function": b"deep", "arguments": b"[5000]", "steps": struct.pack("<I", 100000)})
    why = json.loads(out[1:])
    assert why["code"] == "E_RESOURCE" and why["depth"] == 1000 and len(out) < 700, (len(out), out[:900])
    ends = deep.replace(" (>= $0 0) (<=", " true (<=").replace("(if (<= $0 0)", "(if (== $0 0)")
    r = refused("proof", "", ends, must=ends, cases=[], hidden=[], open_=("deep",))
    assert "counterexample" in json.dumps(r["why"]) and len(json.dumps(r)) < 1500, r


def test_find():
    lib = '!bf2 lib\n; Sum of a list\n; (nothing else)\nfn total([I])->I:(fold $0 0 @add2)\nfn add2(I I)->I:(w+ $0 $1)\n\ntype Two = (* I I)\ntest sums:(assert (== (@total (list I 1 2)) 3))\nfn now()->I eff(clock):(clock_now)\n'
    files = {"allocate.bfc": GOOD.encode(), "lib/a.bfc": lib.encode(), "lib/a.txt": b"fn not_this()->I:0\n"}
    find = lambda **q: json.loads(answer({"!": b"find", **{f"q.{k}": v.encode() for k, v in q.items()}, **files})["found"])
    names = lambda r: [x["name"] for x in r["found"]]
    assert find()["of"] == 5 + 5, find()
    first = find(text="sum list")["found"][0]
    assert (first["name"], first["module"], first["head"], first["about"]) == ("total", "lib/a.bfc", "fn total([I])->I", "; Sum of a list\n; (nothing else)"), first
    assert first["id"] == hashlib.sha256(b"fn total([I])->I:(fold $0 0 @add2)").hexdigest()
    assert names(find(uses="add2")) == ["total"] and names(find(uses="add")) == []
    assert names(find(effects="clock")) == ["now"] and "now" not in names(find(effects="none", module="lib/"))
    assert names(find(type="(I I I) -> I")) == ["allocate"] and names(find(name="TWO")) == ["Two"] and find(text="nothing_at_all") == {"found": [], "of": 0}
    show = json.loads(answer({"!": b"show", "q.name": b"allocate", **files})["found"])
    assert show["source"] in GOOD and show["source"].startswith("fn allocate(") and [u["name"] for u in show["uses"]] == ["free"], show
    assert sorted(u["name"] for u in show["used_by"]) == ["enough", "short", "zero"], show
    assert json.loads(ask({"!": b"show", "q.name": b"nobody", **files})[1:])["code"] == "E_UNKNOWN_NAME"


def main() -> int:
    global BOX
    BOX = Path(sys.argv[1]).read_bytes()
    only = sys.argv[2:]
    for name, f in list(globals().items()):
        if name.startswith("test_") and (not only or any(o in name for o in only)):
            t = time.time()
            f()
            print(f"ok {time.time() - t:6.2f}s {name}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
