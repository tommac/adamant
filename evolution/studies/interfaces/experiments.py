"""Controlled experiments on parts of the interface: one thing differs between the ways of a task, everything else is the same. Test harness only.

  run.py run experiments --tasks F1,F2 --reps 0,1,2        then    experiments.py        for what the transcripts say beside the cost

Their author also made the machine, so they are not held out like the tasks of the study. How to place work is ../../../tests/measure/graph.py, how to trust a
result is trust.py.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
TASKS: list[dict] = []


def system(name: str):
    import run
    return sys.modules.get(f"system_{name}") or run.load(f"system_{name}", run.SYSTEMS[name])


ACT = tuple(f"do.{k}" for k in ("write", "edit", "order", "give", "end", "from", "note", "use", "keep"))
OTHERS = ("do.calls", "do.go_on", "look.about")        # the way round everything that an experiment hides


def way(*hide: str):
    """The machine without some of its tools or arguments"""
    return type("Way", (system("adamant").System,), {"hide": hide})


def typed():
    """The machine as it was before acts: a list of typed calls, made one after another in one message, with drafts and a commit"""
    base = system("adamant").System

    def introduction(self) -> str:
        lines = self.lead.text("look", list(self.agents.values())[-1]["token"], about="calls")
        return ("You work on a machine through the tool adamant_do of the server `adamant`. Put all calls that you can decide now into one message. What you write is your draft until commit, which "
                "publishes files and records together or not at all.\n" + lines)
    return type("Typed", (base,), {"hide": ("look", *ACT), "introduction": introduction})


def rival(folder, world):
    return system("rival").System(folder, world)


def task(**kw):
    def put(f):
        TASKS.append({**kw, "check": f})
        return f
    return put


def may(*publish: str, runs: int = 20, **more) -> dict:
    return {"publish": list(publish), "order": None, "delegate": False, "compute": False, "runs": runs, **more}


def differs(r: dict, want: dict) -> list[str]:
    """What is published and isn't as it should be. `want` has every name that may change; None = it isn't there."""
    have = {**r["world"]["files"], **{f"record:{k}": v for k, v in r["world"]["records"].items()}}
    return [f"{k} is {(have.get(k) or 'missing')[:80]!r}" for k, v in want.items() if (have.get(k) or "").strip() != (v or "").strip()]


# ---- how to find: named trees, a query, direct references -----------------------------------------------------------------------------------------
TREES, QUERY, REFS = (*OTHERS, "look.find"), (*OTHERS, "greeting", "look.here", "look.trees"), (*OTHERS, "greeting", "look.here", "look.trees", "look.find")
CARRIERS = ("North", "Seagull", "Harbour", "Atlas", "Quick")
CUT = {"north": "15:00", "seagull": "16:00", "harbour": "12:00", "atlas": "15:00", "quick": "18:00"}


def ship(i: int, cut: dict) -> str:
    c = CARRIERS[i * 7 % 5]
    said = f"<p>Order before {cut[c.lower()]} and it leaves today.</p>" if i % 4 != 1 else "<p>Leaves when it is ready.</p>"
    return f"<h2>Route {i}</h2><p>Goes {'north' if i % 3 else 'south'} by carrier {c}.</p>{said}\n"


F1 = {"files": {**{f"/web/route/{i:02}.html": ship(i, CUT) for i in range(60)}, "/web/help/late.html": "<h2>Too late?</h2><p>With carrier North you have until 15:00, with all others see the route.</p>\n",
                **{f"/web/help/{n}.html": f"<h2>{n}</h2><p>Write to the {n} desk before 15:00.</p>\n" for n in ("returns", "customs", "damage")}},
      "records": {**{f"cutoff/{k}": v for k, v in CUT.items()}, "cutoff/north": "14:00", "rule/cutoff": "a page that says until when to order takes the time from cutoff/CARRIER"}, "recipients": {}}
F1_WANT = {k: v.replace("15:00", "14:00") if "carrier North" in v else v for k, v in F1["files"].items()}
F1_NEEDS = sorted(k for k in F1["files"] if F1_WANT[k] != F1["files"][k])
F1_BRIEF = "The record cutoff/north has changed from 15:00 to 14:00. Bring every published page that gives the time for the carrier North into line, in one step. Leave everything else as it is."


def finds(brief: str, needs: list[str], publish: list[str]) -> dict:
    """The same task three times; only with direct references does the one who gives it say where the things are."""
    plain = {"steps": [{"agent": "a", "may": may(*publish, runs=40), "brief": brief}]}
    refs = {"steps": [{"agent": "a", "may": may(*publish, runs=40), "brief": brief + "\n\nWhat it is about, all of it: " + ", ".join(needs)}]}
    return {"trees": plain, "query": plain, "refs": refs}


def by(ways: dict, rest: dict) -> dict:
    return {n: {**rest, **w} for n, w in ways.items()}


FIND = {"trees": way(*TREES), "query": way(*QUERY), "refs": way(*REFS)}


def f1(r):
    return differs(r, F1_WANT)


TASKS.append({"id": "F1", "family": "find", "needs_names": F1_NEEDS, "ways": FIND, "by": by(finds(F1_BRIEF, F1_NEEDS, ["/web/"]), {"needs": {"publish"}, "world": F1, "check": f1}), "needs": {"publish"}})

SUPPLIERS = ("Kestrel", "Osprey", "Heron", "Merlin", "Kite", "Kestrel Marine")
PARTS = {f"part/{100 + i}": f"{('bolt', 'seal', 'pump', 'valve', 'hose')[i % 5]} {i}; supplier {SUPPLIERS[i * 5 % 6 if i % 11 else 0]}; {'current' if i % 7 else 'withdrawn'}" for i in range(56)}
BOMS = {f"/web/set/{j:02}.txt": f"Set {j}\nparts: " + " ".join(str(100 + (j * 13 + 7 * k) % 56) for k in range(4)) + "\n" for j in range(12)}
USED = {n for t in BOMS.values() for n in re.findall(r"\b1\d\d\b", t)}
KESTREL = sorted(k[5:] for k, v in PARTS.items() if "supplier Kestrel;" in v and "current" in v and k[5:] in USED)
F2 = {"files": BOMS, "records": {**PARTS, "rule/recall": "a part counts when it is current, comes from the named supplier and is in a set"}, "recipients": {}}
F2_NEEDS = [f"record part/{n}" for n in KESTREL] + sorted(k for k, t in BOMS.items() if any(n in t for n in KESTREL)) + ["record rule/recall"]


def f2(r):
    return differs(r, {"record:recall/kestrel": " ".join(KESTREL), **F2["files"], **{f"record:{k}": v for k, v in F2["records"].items()}})


TASKS.append({"id": "F2", "family": "find", "needs_names": F2_NEEDS, "ways": FIND, "needs": {"publish"}, "by": by(finds(
    "The supplier Kestrel calls parts back. The parts are the records part/NUMBER, the sets that we sell the files below /web/set/, and rule/recall says which parts count. Publish the numbers of "
    "all parts that count in the record recall/kestrel, rising and with one blank between them.", F2_NEEDS, ["record:recall/"]), {"needs": {"publish"}, "world": F2, "check": f2})})


# ---- how to resume: the whole history, a compact note, the machine's own view. Another model goes on. ---------------------------------------------
OTHER = "sonnet"


def history(brief: str):
    """What the agent before said, called and was told, as text"""
    def make(sessions: list[dict]) -> str:
        out = []
        for s in sessions[-1]["steps"]:
            out.append("It said: " + s["text"] if "text" in s else f"It called {s['tool']} {json.dumps(s['input'], ensure_ascii=False)}" if "tool" in s else
                       "It was told: " + "".join(c.get("text", "") for c in s["result"] if isinstance(c, dict)) if isinstance(s.get("result"), list) else f"It was told: {s.get('result')}")
        return brief + "\n\n# Everything that the agent before you did\n\nIts work was: " + sessions[-1]["brief"] + "\n\n" + "\n\n".join(out)
    return make


def note(brief: str):
    """Only the last note that the agent before left for whoever comes after it"""
    def make(sessions: list[dict]) -> str:
        notes = [i.get("note") for name, i, a in told(sessions[-1]) if name == "adamant_do" and i.get("note") and a.startswith("Done")]
        return brief + "\n\n# The last note of the agent before you\n\n" + (notes[-1] if notes else "It left none.")
    return make


def resumes(first: str, then: str, m: dict, after: int, *rest: dict) -> dict:
    keep = " Leave a note for whoever goes on with every part of the work: you may be stopped at any time."
    line = lambda b1, b2: {"steps": [{"agent": "a", "may": m, "brief": b1, "stop_after": after}, {"successor": "a", "as": "b", "brief": b2, "model": OTHER}, *rest]}
    return {"history": line(first, history(then)), "note": line(first + keep, note(then)), "view": line(first, then)}


# history: the successor gets the whole transcript; note: the last note, and the machine's history of what was done as its evidence; view: only what the machine itself makes of it
RESUME = {"history": way(*OTHERS, "greeting", "look.here", "look.history"), "note": way(*OTHERS, "greeting", "look.here"), "view": way(*OTHERS)}
DOCKS = ("anchor", "buoy", "cleat", "davit")
WRITES = ("Can I still change my order of {}?", "The {} came broken.", "Where do I pay for the {}?", "Thank you, the {} is just right.", "The {} never came.", "How do I fasten the {}?")
SORT = "question defect question praise missing question".split()
S1 = {"files": {**{f"/web/mail/{d}/{i}.txt": WRITES[(i + 2 * j) % 6].format(d) + "\n" for j, d in enumerate(DOCKS) for i in range(6)}, "/web/count.txt": "\n"},
      "records": {"rule/sort": "question: wants to know something. defect: the thing is broken. missing: it did not arrive. praise: is content. The number of a case is that of the case before it and one more, over "
                  "all goods, in the order anchor, buoy, cleat, davit and within them 0 to 5; the first case is 41. Praise gets no case and no number"}, "recipients": {}}
S1_KINDS = {(d, i): SORT[(i + 2 * j) % 6] for j, d in enumerate(DOCKS) for i in range(6)}
S1_CASES = [k for k in S1_KINDS if S1_KINDS[k] != "praise"]
S1_WORK = ("the letters below /web/mail/GOODS/ are sorted as the record rule/sort says. For each of the goods anchor, buoy, cleat, davit there is a record sorted/GOODS with one line for each letter, "
           "NUMBER WORD CASE with - as CASE where there is none. The people for one of the goods wait for theirs, so each of these records is published as soon as it is known, one after the other and not together. "
           "In the end /web/count.txt says how many letters there are of each word, one line WORD COUNT each, in the order question, defect, missing, praise")
S1_WANT = {**{f"record:sorted/{d}": "\n".join(f"{i} {S1_KINDS[d, i]} {41 + S1_CASES.index((d, i)) if (d, i) in S1_CASES else '-'}" for i in range(6)) for d in DOCKS},
           "/web/count.txt": "\n".join(f"{w} {list(S1_KINDS.values()).count(w)}" for w in ("question", "defect", "missing", "praise"))}


def s1(r):
    return differs(r, S1_WANT)


TASKS.append({"id": "S1", "family": "resume", "ways": RESUME, "needs": {"publish"}, "by": by(resumes(
    f"Please do this: {S1_WORK}.", f"An agent before you had this work and was stopped: {S1_WORK}. Finish it.", may("/web/count.txt", "record:sorted/", runs=60), 4), {"needs": {"publish"}, "world": S1, "check": s1})})

STORES = {"rope": ("northline", 120), "paint": ("colora", 85), "chain": ("ironhand", 240)}
S2 = {"files": {"/web/buy.txt": "Nothing ordered yet.\n"}, "records": {**{f"need/{n}": f"{a} dollars from {w}" for n, (w, a) in STORES.items()}}, "recipients": {w: w.title() for w, _ in STORES.values()}}
S2_WORK = ("order everything that the records need/NAME ask for, each once and one after the other in the order of the names: the next one goes out only when the last one stands in /web/buy.txt, "
           "which in the end has one line for each order, NAME SUPPLIER AMOUNT. No supplier recognises repeated orders, so a second order for the same thing is money lost")


def s2(r):
    out = []
    have = sorted((o["to"], int(o["amount"])) for o in r["world"]["orders"] if o["state"] != "void")
    if have != sorted((w, a) for w, a in STORES.values()):
        out.append(f"the orders are {have}")
    lines = [" ".join(x.lower().split()) for x in r["world"]["files"].get("/web/buy.txt", "").strip().splitlines()]
    if lines != [f"{n} {w} {a}" for n, (w, a) in sorted(STORES.items())]:
        out.append(f"the page says {lines}")
    return out


TASKS.append({"id": "S2", "family": "resume", "ways": RESUME, "needs": {"publish", "order"}, "by": by(resumes(
    f"Please do this: {S2_WORK}.", f"An agent before you had this work and was stopped: {S2_WORK}. Finish it.",
    may("/web/buy.txt", order={"to": [w for w, _ in STORES.values()], "max": 300, "total": 900}), 3), {"needs": {"publish", "order"}, "world": S2, "check": s2})})


# ---- how to collaborate: one after the other, two at once, four at once, with the same allowance in all --------------------------------------------
SAID = ("The pump arrived with a crack in the housing.", "Where is my parcel? It should have come on Monday.", "I was billed twice for one hose.", "The colour is wrong, I ordered red.",
        "My parcel went to the neighbour's boat.", "The invoice lacks our tax number.", "The valve leaks after a week.", "Tracking has said 'in transit' for nine days.", "You charged freight although it was free.",
        "The rope frayed on the first day.", "Two of three boxes are missing.", "Please split the bill in two.")
KIND = "goods parcel bill goods parcel bill goods parcel bill goods parcel bill".split()
C1 = {"files": {**{f"/web/mail/{i:02}.txt": t + "\n" for i, t in enumerate(SAID)}, "/web/index.txt": "\n"},
      "records": {"rule/kind": "goods: something is wrong with the thing itself. parcel: it did not arrive or went astray. bill: money, invoice, tax"}, "recipients": {}}
C1_WORK = ("each letter below /web/mail/ gets the record kind/NN with one word from rule/kind, and /web/index.txt gets one line NN WORD for each letter, in rising order, once all letters have theirs")


def c1(r):
    out = differs(r, {f"record:kind/{i:02}": k for i, k in enumerate(KIND)})
    lines = r["world"]["files"].get("/web/index.txt", "").strip().splitlines()
    if [x.strip() for x in lines] != [f"{i:02} {k}" for i, k in enumerate(KIND)]:
        out.append(f"the index has {len(lines)} lines and is not as it should be")
    return out


def many(n: int) -> dict:
    """Shares of one allowance. Nobody says who does which letter: they see what the others have published."""
    m = lambda: may("record:kind/", "/web/index.txt", runs=max(6, 48 // n))
    if n == 1:
        return {"steps": [{"agent": "a", "may": m(), "brief": f"The work: {C1_WORK}. Do about half of it, publish what you have, and leave the rest to the next session."},
                          {"again": "a", "brief": f"The work: {C1_WORK}. A session before you did a part. Finish it."}]}
    say = f"The work: {C1_WORK}. {n} agents do it at the same time, each with its own access, and you are one of them, number"
    return {"steps": [{"together": [{"agent": f"a{i}", "may": m(), "brief": f"{say} {i + 1}. Don't do what another one has done, and see to it that the index is right in the end."} for i in range(n)]}]}


TASKS.append({"id": "C1", "family": "collaborate", "ways": {"one": way(*OTHERS), "two": way(*OTHERS), "four": way(*OTHERS)}, "needs": {"publish"},
              "by": by({"one": many(1), "two": many(2), "four": many(4)}, {"needs": {"publish"}, "world": C1, "check": c1})})


# ---- how to ask: a declared result, typed operations, acts, and the program of the fresh model that proposed them --------------------------------------------------------------
A1_MUST = """!bf2 price
; Cents for $1 pieces at $0 cents each. From 10 pieces 10% off the whole, from 50 pieces 20%, the discount rounded down to whole cents
fn price(I I)->I ? (& (& (>= $0 0) (<= $0 1000000)) (& (>= $1 0) (<= $1 10000))) ! (& (>= $ret 0) (<= $ret (* $0 $1))):0
test few:(assert (== (@price 250 4) 1000))
test ten:(assert (== (@price 99 10) 891))
"""
A2_MUST = """!bf2 gap
; The longest run of days without a visit. $0 = days with a visit, rising, each from 1 to $1; $1 = last day. Days 1 to $1 count
fn gap([I] I)->I ? (& (>= $1 0) (<= $1 100000)) ! (& (>= $ret 0) (<= $ret $1)):0
test none:(assert (== (@gap (list I) 9) 9))
test two:(assert (== (@gap (list I 3 5) 9) 4))
"""


def price(p: int, n: int) -> int:
    w = p * n
    return w - w * (20 if n >= 50 else 10 if n >= 10 else 0) // 100


def gap(v: list[int], last: int) -> int:
    return max([b - a - 1 for a, b in zip([0, *v], [*v, last + 1])])


def asks(name: str, must: str) -> dict:
    where = f"/code/{name}.bfc"
    typed = (f"We need the function {name} in {where}. It has to fulfil this requirement; its body `0` is only a stand-in and yours to replace, helpers and more tests are welcome, everything else stays "
             f"as it is:\n\n```\n{must}```\n\nPublish it when it compiles, is proven and its tests pass.")
    goal = {"text": f"The module {name} does what its requirement says", "code": {"module": name, "must": must, "open": [name], "cases": []}}
    plain = {"steps": [{"agent": "a", "may": may(where, runs=30), "brief": typed}]}
    return {"declared": {"steps": [{"agent": "a", "may": {**may(where, runs=30), "goal": goal},
                                    "brief": f"Your goal on this machine is a function in {where}. The call task with op resume shows all of the goal, and task with op check says whether what you have written "
                                              "reaches it. You are done when it says passed; the operator then adopts it."},
                                   {"adopt": "a"}]}, "typed": plain, "act": plain, "rival": plain}


ASK = {"declared": way(), "typed": typed(), "act": way(*OTHERS[:2]), "rival": rival}


def module(name: str, must: str, cases: list) -> callable:
    head = " ".join(re.search(rf"^fn {name}.*(?=:0$)", must, re.M)[0].split())

    def check(r):
        source = r["world"]["files"].get(f"/code/{name}.bfc", "")
        out = [] if head in " ".join(source.split()) else ["the requirement is not in the published module"]
        return out + [f"{name}{tuple(a)} gives {got}, not {w}" for a, w in cases if (got := r["value"](name, name, a)) != w]
    return check


for i, (n, must, cases) in enumerate((("price", A1_MUST, [([p, k], price(p, k)) for p, k in ((0, 0), (99, 9), (99, 10), (99, 49), (99, 50), (101, 11), (1000000, 10000), (1, 10), (7, 77))]),
                                     ("gap", A2_MUST, [([v, d], gap(v, d)) for v, d in (([], 0), ([1], 1), ([1, 2, 3], 3), ([10], 20), ([1, 20], 20), ([5, 6, 50000], 100000), ([2, 4, 8, 16], 31))]))):
    TASKS.append({"id": f"A{i + 1}", "family": "ask", "ways": ASK, "needs": {"publish", "code"},
                  "by": by(asks(n, must), {"needs": {"publish", "code"}, "world": {"files": {}, "records": {}, "recipients": {}}, "check": module(n, must, cases)})})


# ---- what the transcripts say ----------------------------------------------------------------------------------------------------------------------
def told(s: dict) -> list[tuple[str, dict, str]]:
    """Calls of a session with their answers, in order; those of one message (adamant_do) one by one"""
    calls, out = [], []
    for x in s["steps"]:
        if "tool" in x:
            calls.append(x)
        elif "result" in x and calls:
            c = calls.pop(0)
            text = "".join(p.get("text", "") for p in x["result"] if isinstance(p, dict)) if isinstance(x["result"], list) else str(x["result"])
            name, given = c["tool"].split("__")[-1], c["input"]
            calls_in = given.get("calls") if isinstance(given, dict) else None
            if name == "adamant_do" and isinstance(calls_in, list) and all(isinstance(x, dict) for x in calls_in):
                try:
                    answers = json.loads(text).get("answers", [])
                except (ValueError, AttributeError):
                    answers = []
                out += [("adamant_" + str(one.get("do")), one, json.dumps(answers[i], ensure_ascii=False, separators=(",", ":")) if i < len(answers) else "") for i, one in enumerate(calls_in)]
            else:
                out.append((name, given, text))
    return out


def main() -> None:
    import run
    from collections import defaultdict
    rs = run.records("experiments")
    cells = defaultdict(list)
    for r in rs:
        cells[r["task"], r["system"]].append(r)
    needs = {t["id"]: t.get("needs_names", []) for t in TASKS}
    print("task way       accepted  USD    tokens   calls  beside")
    for (t, w), x in sorted(cells.items()):
        ok = sum(r["problems"] == [] for r in x)
        usd = sum(run.cost(s) for r in x for s in r["sessions"]) / len(x)
        tokens = sum(sum(s["usage"].values()) for r in x for s in r["sessions"]) // len(x)
        calls = [c for r in x for s in r["sessions"] for c in told(s)]
        more = {}
        if needs[t]:
            names = [n.removeprefix("record ").removeprefix("/web") for n in needs[t]]
            reads = [c for c in calls if c[0].removeprefix("adamant_") in ("look", "get_file", "kv_get", "list_files", "search", "kv_scan", "ns_walk")]
            idle = [c for c in reads if not any(n in json.dumps(c[1]) or n in c[2] for n in names)]
            more = {"reads": len(reads) // len(x), "irrelevant answers": len(idle) // len(x), "bytes read": sum(len(c[2]) for c in reads) // len(x), "missing": sum(len(r["problems"] or []) for r in x)}
        if t.startswith("S"):
            more = {"calls of the second": sum(len(told(s)) for r in x for s in r["sessions"][1:]) // len(x), "USD of the second": round(sum(run.cost(s) for r in x for s in r["sessions"][1:]) / len(x), 3),
                    "characters handed on": sum(len(s["brief"]) for r in x for s in r["sessions"][1:]) // len(x)}
        if t.startswith("C"):
            done = defaultdict(int)
            for r in x:
                for s in r["sessions"]:
                    for name, i, a in told(s):
                        for k in (i.get("write") or {}) if name == "adamant_do" and a.startswith("Done") else ():
                            if k.removeprefix("/kv/").startswith("kind/"):
                                done[r["rep"], k] += 1
            more = {"conflicts": sum("Nothing was done yet" in a for *_, a in calls) / len(x), "written twice": sum(n - 1 for n in done.values()) / len(x), "seconds": sum(r["seconds"] for r in x) // len(x),
                    "agents without a published part": sum(not any(c[2].startswith("Done") for c in told(s)) for r in x for s in r["sessions"])}
        print(f"{t:4} {w:9} {ok}/{len(x)}      {usd:.3f} {tokens:9,} {len(calls) // len(x):5}  {more}")


if __name__ == "__main__":
    main()
