#!/usr/bin/env python3
"""Check that the port and Parley are refused when a privileged action loses its check.

The variants are made from the sources, one change each:
  - an action whose precondition lacks one of its conditions, and a rule that accepts everything;
  - a caller of an action that lacks one of its own conditions;
  - a caller that skips a question to authz, asks it about operation 7 (get_file, which every
    reader may use), or asks it about the owner instead of the caller;
  - a caller that names operation 7 to the action;
  - a caller that does not compare a name with the path that limits the seal, compares it for
    the wrong tree, or for the owner;
  - a caller that ends a task without asking whether it governs that one, or makes a task that the kernel did not admit;
  - a caller that writes where the conditions of the seal do not let it, or compares the name for the wrong tree or for the owner;
  - a caller that writes a step down without asking whether the task can pay, asks about a step without cost, or about the owner;
    that gives a task what its maker has not, conditions that do not fit, or more to a task that is not its own;
  - a caller that looks into a task that is neither its own nor below it, that takes any task for a branch, or that adopts a branch
    without asking whether it is the version and generation that were checked, whether every name may be written, or whether its checks pass;
  - a promise of authz, az or az_if that is not kept;
  - a function that makes something last and does not write it down in the journal;
  - in a router, each arm alone, reached with operation 7.
Each router arm is also proven unchanged, so a refusal is not an effect of cutting it out.
All variants compile in an ordinary build: only the strict gate objects. Parley uses effects
that the pinned compiler does not know, so its variants are compiled when BAIFAI's own compiler
is built, as for `make parley`.

The canaries use an unknown value as if it were a permission. If the stand-ins of gate.py
said more than they should, a canary would be accepted.

NOT_COVERED lists the questions that no precondition depends on. Those variants have to be
accepted, so the list cannot become wrong without notice.
"""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import copy
import json
import os
from pathlib import Path
import re
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import build  # noqa: E402
import gate  # noqa: E402

ROUTERS = ("tool", "tool_more", "tool_sys", "adm_do", "acp_op")
READ, OWNER = "7", '(tup -1 5 0 0 b"")'
# A question, and what the code would hold if nobody had written it; %s = the state.
ASKS = {"@authz": '(tup %s 200 b"" 0)', "@az": '(tup %s 200 b"")', "@az_if": '(tup %s 200 b"")'}
# (function, operation): the plumber's rule that the sender needs the service's rights to its key; the refusal of ACP frames
# with a limited seal, which only keeps such a seal from reading other keys (what it writes is compared in op_kv).
# A question by name only chooses the words of a refusal: br_store asks again whether the task is a branch and goal_set who may give a
# goal, and a check or a look at a task that is no branch shows the machine as that task may see it.
NOT_COVERED = {("svc_plumb", "15"), ("svc_plumb", "16"), ("acp_ask", "56"),
               ("t_rebase", "@br_is"), ("t_drop", "@br_is"), ("t_check", "@br_is"), ("br_eye", "@br_is"), ("t_goal", "@feeds"),
               ("code_good", "@br_is"),      # without a branch there are no changes, so nothing that passed
               ("t_publish", "@br_is"), ("act_store", "@br_is")}     # on the machine itself the word of a branch gives no right at all (br_word), so rows 8 and 11 refuse it
# These questions choose the words of a refusal, and @may_mods asks them again.
SAID_BEFORE = {"t_publish"}
PROMISES = {
    "authz": ("(@may $1 $2)", "200"),
    "az": ("(@authz $0 $1 $2)", f"(@authz $0 {READ} $2)"),
    "az_if": ("(if $2 ", "(if (! $2) "),
}
DEL = "(.0 (@snap_create $0 13 $3))"
ASK = "(let ((z (@az $0 13 %s))) (if %s " + DEL + " $0))"
CANARIES = {
    "bool": f"fn canary_bool(Os Bytes I Au)->Os:(if (@is2xx $2) {DEL} $0)",
    "number": f"fn canary_number(Os Bytes I Au)->Os:(if (== (@ino_find (.1 $0) $1) (@ino_find (.2 $0) $1)) $0 {DEL})",
    "pair": f"fn canary_pair(Os Bytes I Au)->Os:(if (== (.0 (@jstr $1 $1 $2)) 0) $0 {DEL})",
    "literal": f'fn canary_literal(Os Bytes I Au)->Os:(if (== "a" "b") $0 {DEL})',
    "length": f"fn canary_length(Os Bytes I Au)->Os:(if (== (bytes_len $1) (bytes_len (.2 $0))) $0 {DEL})",
    "join": f"fn canary_join(Os Bytes I Au)->Os:(if (== (bytes_concat $1 $1) $1) $0 {DEL})",
    "item": "fn canary_item(Os [Bytes] I Au)->Os:(match (list_get $1 0) ((_) $0) ((p) " + DEL + "))",
    "other_caller": "fn canary_other_caller(Os Bytes Au Au)->Os:" + ASK % ("$2", "(== (.1 z) 200)"),
    "other_status": "fn canary_other_status(Os Bytes I Au)->Os:" + ASK % ("$3", "(!= (.1 z) 401)"),
    "refusal_text": "fn canary_refusal_text(Os Bytes I Au)->Os:" + ASK % ("$3", "(== (bytes_len (.2 z)) 0)"),
}
# The same for names and principals: another key than the one compared, a key that is only as long, a principal of unknown origin.
KEY = "(.0 (@kv_tx $0 $1 $1 0 0 $3 $4))"
MAY_WRITE = "(@writes_to $0 $4 2 $1)"
PATHS = {
    "other_key": f"fn canary_other_key(Os Bytes Bytes I Au)->Os ? (@allowed 16 $3 $4):(if (@reaches $4 2 $2) (if {MAY_WRITE} {KEY} $0) $0)",
    "same_length": f"fn canary_same_length(Os Bytes Bytes I Au)->Os ? (@allowed 16 $3 $4):(if (@reaches $4 2 $2) (if (== (bytes_len $1) (bytes_len $2)) (if {MAY_WRITE} {KEY} $0) $0) $0)",
    "other_write_key": f"fn canary_other_write_key(Os Bytes Bytes I Au)->Os ? (@allowed 16 $3 $4):(if (@reaches $4 2 $1) (if (@writes_to $0 $4 2 $2) {KEY} $0) $0)",
    "write_path_before": f"fn canary_write_path_before(Os Os Bytes I Au)->Os ? (@allowed 16 $3 $4):(if (@reaches $4 2 $2) (if (@writes_to $1 $4 2 $2) (.0 (@kv_tx $0 $2 $2 0 0 $3 $4)) $0) $0)",
}
# What a task has left counts in the state that the step is written into, and for the cost that is written down.
SPEND = {
    "paid_before": "fn canary_paid_before(Os Os I Bytes)->Os:(if (@pays $1 $2 $3) (@jot $0 $2 11 0 $3 $3) $0)",
    "other_cost": "fn canary_other_cost(Os I Bytes Bytes)->Os:(if (@pays $0 $1 $2) (@jot $0 $1 11 0 $3 $2) $0)",
    "other_payer": "fn canary_other_payer(Os I I Bytes)->Os:(if (@pays $0 $1 $3) (@jot $0 $2 11 0 $3 $3) $0)",
}
DROP = "(.0 (@draft_drop $0 $2 (tup 0 b\"\") 12 $3))"
OTHERS = {
    "any_principal": f"fn canary_any_principal(Os Bytes I Au)->Os ? (== (@may 12 $3) 200):{DROP}",
    "some_draft": f"fn canary_some_draft(Os Bytes I Au)->Os ? (== (@may 12 $3) 200):(if (> (@drafts_own $0 $2) 0) {DROP} $0)",
}
CONTROLS = {
    "control": "fn control(Os Bytes I Au)->Os:" + ASK % ("$3", "(== (.1 z) 200)"),
    "control_key": f"fn control_key(Os Bytes Bytes I Au)->Os ? (@allowed 16 $3 $4):(if (@reaches $4 2 $1) (if {MAY_WRITE} {KEY} $0) $0)",
    "control_pay": "fn control_pay(Os I Bytes)->Os:(if (@pays $0 $1 $2) (@jot $0 $1 11 0 $2 $2) $0)",
    "control_own": f"fn control_own(Os Bytes I Au)->Os ? (== (@may 12 $3) 200):(if (== $2 (.2 $3)) {DROP} $0)",
}


def text(t) -> str:
    return t if isinstance(t, str) else t[0] + " ".join(map(text, t[1:])) + {"(": ")", "[": "]", "{": "}"}[t[0]]


def whole(ts: list) -> str:
    return re.sub(r"\beff \(", "eff(", " ".join(map(text, ts)))


def places(t, at, path=()) -> list[tuple]:
    """Where in the tree `at` holds."""
    here = [path] if at(t) else []
    return here if isinstance(t, str) else here + [p for i, x in enumerate(t) for p in places(x, at, (*path, i))]


def put(t: list, path: tuple, to):
    """The tree with `to` applied at one place."""
    return to(t) if not path else t[:path[0]] + [put(t[path[0]], path[1:], to)] + t[path[0] + 1:]


def call(names):
    return lambda t: isinstance(t, list) and len(t) > 1 and t[0] == "(" and isinstance(t[1], str) and t[1] in names


def conditions(t: list) -> list[list]:
    """The function without each condition of its precondition in turn."""
    at = t.index("?")

    def less(c) -> list:
        if c[:2] != ["(", "&"]:
            return [None]
        return [c[3] if x is None else ["(", "&", x, c[3]] for x in less(c[2])] + [c[2] if x is None else ["(", "&", c[2], x] for x in less(c[3])]
    return [t[:at] + ([] if c is None else ["?", c]) + t[at + 2:] for c in less(t[at + 1])]


def arms(t: list, guarded: set[str]) -> list[tuple[str, list, tuple, set[str]]]:
    """(operation, router with this arm and the default, place of the operation, action called)"""
    case = next(p for p in places(t, lambda x: isinstance(x, list) and x[:2] == ["(", "case"]))
    out = []
    node = t
    for i in case:
        node = node[i]
    for arm in node[3:]:
        used = {a for a in guarded if places(arm, lambda x, a=a: x == "@" + a)}
        for key in (arm[1:2] if isinstance(arm[1], str) else arm[1][1:]):       # an arm with several keys, each alone
            if key.isdigit() and used:
                out.append((key, put(t, case, lambda c, arm=["(", key, *arm[2:]]: c[:3] + [arm] + [a for a in c[3:] if a[1] == "_"]), (*case, 3, 1), used))
    return out


def variants(src: gate.Source, names: list[str]) -> list[tuple[str, str, str, set[str]]]:
    """(what changed, function, new text, actions that may be named as reached; none = must be accepted)"""
    out = []
    guarded = {n for n, f in src.fns.items() if f.pre}
    for name in names:
        f = src.fns[name]
        t, used = gate.tree(f.raw), f.calls & guarded
        if name in PROMISES:
            old, new = PROMISES[name]
            assert old in f.raw.split(":", 1)[1], name
            head, body = f.raw.split(":", 1)
            out.append((f"{name} breaks its promise", name, head + ":" + body.replace(old, new, 1), {name}))
        if not used:
            continue
        if f.pre and name not in gate.ACTIONS:
            out += [(f"{name} without condition {i + 1}", name, whole(v), used) for i, v in enumerate(conditions(t))]
        body = t.index("?") + 2 if f.pre else 0
        for p in places(t, call(ASKS)):
            ask = t
            for i in p:
                ask = ask[i]
            op, au = text(ask[3]), len(ask) - 1
            reached = set() if (name, op) in NOT_COVERED else used
            out += [(f"{name} does not ask about {op}", name, whole(put(t, p, lambda x: ASKS[x[1]] % text(x[2]))), reached),
                    (f"{name} asks about get_file, not {op}", name, whole(put(t, (*p, 3), lambda _: READ)), reached),
                    (f"{name} asks about {op} for the owner", name, whole(put(t, (*p, au), lambda _: OWNER)), reached)]
        for p in places(t, call({"@may_mods"})):
            if p[0] < body:
                continue
            out += [(f"{name} does not ask who may write the modules", name, whole(put(t, p, lambda _: "true")), used),
                    (f"{name} asks whether the owner may write the modules", name, whole(put(t, (*p, 3), lambda _: OWNER)), used),
                    (f"{name} asks only about the modules after the first", name, whole(put(t, (*p, 5), lambda _: "1")), used)]
        for p in places(t, call({"@reaches"})):
            if p[0] < body or name in SAID_BEFORE:
                continue
            out += [(f"{name} does not compare the name", name, whole(put(t, p, lambda _: "true")), used),
                    (f"{name} compares the name for another tree", name, whole(put(t, (*p, 3), lambda x: "2" if x == "1" else "1")), used),
                    (f"{name} compares the name for the owner", name, whole(put(t, (*p, 2), lambda _: OWNER)), used)]
        for p in places(t, call({"@governs"})):
            if p[0] < body:
                continue
            out += [(f"{name} does not ask who made the task", name, whole(put(t, p, lambda _: "true")), used),
                    (f"{name} asks who made another task", name, whole(put(t, (*p, 3), lambda _: "16")), used),
                    (f"{name} asks who made the task for the owner", name, whole(put(t, (*p, 2), lambda _: OWNER)), used)]
        for p in places(t, call({"@admits"})):
            if p[0] < body:
                continue
            out += [(f"{name} does not ask whether the task is admitted", name, whole(put(t, p, lambda _: "200")), used),
                    (f"{name} asks about a task without rights", name, whole(put(t, (*p, 3), lambda _: "0")), used),
                    (f"{name} asks about a task that never ends", name, whole(put(t, (*p, 4), lambda _: "0")), used),
                    (f"{name} asks whether the owner's task is admitted", name, whole(put(t, (*p, 5), lambda _: OWNER)), used)]
        for p in places(t, call({"@writes_to"})):
            if p[0] < body or name in SAID_BEFORE:
                continue
            out += [(f"{name} does not ask about the seal's write path", name, whole(put(t, p, lambda _: "true")), used),
                    (f"{name} asks about the write path for another tree", name, whole(put(t, (*p, 4), lambda x: "2" if x == "1" else "1")), used),
                    (f"{name} asks about the write path for the owner", name, whole(put(t, (*p, 3), lambda _: OWNER)), used)]
        for p in places(t, call({"@pays", "@affords"})):
            if p[0] < body:
                continue
            out += [(f"{name} does not ask whether the task can pay", name, whole(put(t, p, lambda _: "true")), used),
                    (f"{name} asks about a step without cost", name, whole(put(t, (*p, 4), lambda _: "(@zeros 48)")), used),
                    (f"{name} asks whether the owner can pay", name, whole(put(t, (*p, 3), lambda _: "1")), used)]
        for p in places(t, call({"@terms_fit"})):
            if p[0] < body:
                continue
            out += [(f"{name} does not compare the conditions", name, whole(put(t, p, lambda _: "true")), used),
                    (f"{name} compares the conditions with the owner's", name, whole(put(t, (*p, 3), lambda _: "1")), used),
                    (f"{name} compares other conditions", name, whole(put(t, (*p, 5), lambda _: 'b""')), used)]
        for p in places(t, call({"@feeds"})):
            if p[0] < body:
                continue
            reached = set() if (name, "@feeds") in NOT_COVERED else used
            out += [(f"{name} does not ask who may add to the task", name, whole(put(t, p, lambda _: "true")), reached),
                    (f"{name} asks who may add to another task", name, whole(put(t, (*p, 3), lambda _: "16")), reached),
                    (f"{name} asks who may add to the task for the owner", name, whole(put(t, (*p, 2), lambda _: OWNER)), reached)]
        for p in places(t, call({"@orders_to"})):
            if p[0] < body:
                continue
            out += [(f"{name} does not ask about the order", name, whole(put(t, p, lambda _: "200")), used),
                    (f"{name} asks about an order of nothing", name, whole(put(t, (*p, 6), lambda _: "1")), used),
                    (f"{name} asks about an order that has just ended", name, whole(put(t, (*p, 7), lambda _: "1")), used),
                    (f"{name} asks about a recipient that nobody named", name, whole(put(t, (*p, 5), lambda _: 'b""')), used),
                    (f"{name} asks about an order of the owner", name, whole(put(t, (*p, 3), lambda _: OWNER)), used)]
        for p in places(t, call({"@unplaced"})):
            if p[0] < body:
                continue
            out += [(f"{name} does not ask whether the id was used", name, whole(put(t, p, lambda _: "true")), used),
                    (f"{name} asks whether another task used the id", name, whole(put(t, (*p, 3), lambda _: "1")), used),
                    (f"{name} asks whether another id was used", name, whole(put(t, (*p, 4), lambda _: 'b""')), used)]
        for p in places(t, call({"@receipt_good", "@decides"})):
            if p[0] < body:
                continue
            out += [(f"{name} does not ask who says how the order ended", name, whole(put(t, p, lambda _: "true")), used),
                    (f"{name} asks who says how another order ended", name, whole(put(t, (*p, 3), lambda _: "1")), used),
                    (f"{name} asks about another end", name, whole(put(t, (*p, 4), lambda _: "3")), used),
                    (f"{name} asks about an end that costs nothing", name, whole(put(t, (*p, 5), lambda _: "0")), used),
                    (f"{name} asks about somebody else's word", name, whole(put(t, (*p, 6), lambda x: OWNER.replace("5 0", "5 1") if x == "$3" else 'b""')), used)]
        for p in places(t, call({"@tends"})):
            if p[0] < body:
                continue
            out += [(f"{name} does not ask whose task it is", name, whole(put(t, p, lambda _: "true")), used),
                    (f"{name} asks whose another task is", name, whole(put(t, (*p, 3), lambda _: "16")), used),
                    (f"{name} asks whether the task is the owner's to know", name, whole(put(t, (*p, 4), lambda _: OWNER)), used)]
        for p in places(t, call({"@br_is"})):
            if p[0] < body:
                continue
            reached = set() if (name, "@br_is") in NOT_COVERED else used
            out += [(f"{name} does not ask whether that is a branch", name, whole(put(t, p, lambda _: "true")), reached),
                    (f"{name} asks whether another one is a branch", name, whole(put(t, (*p, 3), lambda _: "16")), reached)]
        for p in places(t, call({"@plan_status"})):
            if p[0] < body:
                continue
            out += [(f"{name} does not ask about the plan", name, whole(put(t, p, lambda _: "200")), used),
                    (f"{name} asks about a plan in another state", name, whole(put(t, (*p, 2), lambda _: "$0")), used),
                    (f"{name} asks about a plan of the owner", name, whole(put(t, (*p, 3), lambda _: OWNER)), used),
                    (f"{name} asks about another plan", name, whole(put(t, (*p, 4), lambda _: '(tup 1 b"" b"" 1 b"" 0)')), used),
                    (f"{name} asks about a recipient that nobody named", name, whole(put(t, (*p, 5), lambda _: 'b""')), used)]
        for p in places(t, call({"@adoptable"})):
            if p[0] < body:
                continue
            out += [(f"{name} does not ask whether the branch can be adopted", name, whole(put(t, p, lambda _: "true")), used),
                    (f"{name} asks whether another branch can be adopted", name, whole(put(t, (*p, 3), lambda _: "16")), used),
                    (f"{name} asks about another version", name, whole(put(t, (*p, 4), lambda _: "(@br_ver $0 $1)")), used),
                    (f"{name} asks about another generation", name, whole(put(t, (*p, 5), lambda _: "(@br_gen $0 $1)")), used),
                    (f"{name} asks whether the owner can adopt", name, whole(put(t, (*p, 6), lambda _: OWNER)), used)]
        for p in places(t, call({"@barred"})):
            if p[0] < body:
                continue
            out += [(f"{name} does not ask whether every name may be written", name, whole(put(t, p, lambda _: "-1")), used),
                    (f"{name} asks about no names", name, whole(put(t, (*p, 2), lambda _: 'b""')), used),
                    (f"{name} asks only about the last names", name, whole(put(t, (*p, 3), lambda _: "96")), used),
                    (f"{name} asks whether the owner may write every name", name, whole(put(t, (*p, 5), lambda _: OWNER)), used)]
        for p in places(t, call({"@meets"})):
            if p[0] < body:
                continue
            out += [(f"{name} does not ask whether the checks pass", name, whole(put(t, p, lambda _: "true")), used),
                    (f"{name} asks whether the checks of another branch pass", name, whole(put(t, (*p, 3), lambda _: "16")), used),
                    (f"{name} asks whether the checks pass for the owner", name, whole(put(t, (*p, 4), lambda _: OWNER)), used)]
        for p in places(t, call({"@" + a for a in used})):
            if p[0] < body:
                continue
            node = t
            for i in p:
                node = node[i]
            callee = src.fns[node[1][1:]]
            for k, kind in enumerate(callee.args):
                if callee.args[k:k + 2] == ["I", "Au"] and isinstance(node[k + 2], str) and node[k + 2].isdigit():
                    out.append((f"{name} names get_file to {callee.name}", name, whole(put(t, (*p, k + 2), lambda _: READ)), {callee.name}))
                if kind == "Au" and node[k + 2][:2] == ["(", "@" + gate.GRANT]:
                    out.append((f"{name} without {gate.GRANT}", name, whole(put(t, (*p, k + 2), lambda _: '(tup 0 0 0 0 b"")')), {callee.name}))
        if name in ROUTERS:
            for op, alone, at, reached in arms(t, guarded):
                out += [(f"{name}, arm {op} unchanged", name, whole(alone), set()),
                        (f"{name}, arm {op} reached with get_file", name, whole(put(alone, at, lambda _: READ)), reached)]
    return out


def with_fn(src: gate.Source, name: str, new: str) -> gate.Source:
    """The sources with one function replaced or added."""
    out = copy.copy(src)
    f = gate.Fn(name, new)
    out.fns = {**src.fns, name: f}
    f.calls &= out.fns.keys()
    return out


def renamed(new: str, name: str, t: str) -> str:
    """A variant under a name of its own. What it calls is the function it was made from, never itself, so it has no measure."""
    dec = gate.Fn(name, t).dec
    return t.replace(f"fn {name}", f"fn {new}", 1).replace(f" ~ {dec}" if dec else "\0", "", 1)


def compiles(paths: list[Path], compiler: Path, extra: list[str]) -> None:
    """An ordinary guest build of a program with every variant added under a name of its own."""
    host = os.environ.get("BAIFAI_BIN", build.BAIFAI / "target/release/baifai")
    with tempfile.TemporaryDirectory() as tmp:
        bfc = Path(tmp) / "variants.bfc"
        bfc.write_text("\n".join(["!bf2 adamant_variants", *(p.read_text(encoding="utf-8") for p in paths), build.which_program(b""), *extra]) + "\n", encoding="utf-8")
        rep = json.loads(build.run([host, "--json", "self-build", "--compiler", compiler, "--cross-check", "--max-steps", build.COMPILE_STEPS, bfc, Path(tmp) / "variants.bf"]))
        if not (rep.get("success") and rep.get("cross_checked")) or rep.get("partial"):
            raise SystemExit(f"the variants do not compile: {json.dumps(rep)[:2000]}")


def read_off(src: gate.Source) -> list[str]:
    """What gate.py reads off the text: the wording of preconditions and rules, and who calls what."""
    bad = [f"the sources themselves are refused: {f.__name__} {f(src)}" for f in (gate.missing, gate.around, gate.made_up, gate.untold) if f(src)]
    for a in gate.ACTIONS:
        for i, v in enumerate(conditions(gate.tree(src.fns[a].raw))):
            if gate.missing(with_fn(src, a, whole(v))) != [a]:
                bad.append(f"{a} without condition {i + 1} is accepted")
    for r in (*gate.RULES, *gate.WORDS):
        head = src.fns[r].raw.split(":", 1)[0]
        if gate.missing(with_fn(src, r, head + {"B": ":true", "Bytes": ":$2"}.get(src.fns[r].ret, ":200"))) != [r]:
            bad.append(f"the rule {r} may accept everything")
    for raw in gate.ONLY:
        if gate.around(with_fn(src, "around", f"fn around()->I:(let ((x (@{raw}))) 0)")) != ["around"]:
            bad.append(f"{raw} may be called from anywhere")
    for name, by in gate.LASTS.items():
        if gate.untold(with_fn(src, name, src.fns[name].raw.replace(f"(@{by} ", "(@unsaid "))) != [name]:
            bad.append(f"{name} may leave out its journal entry")
    for how, value in {"written out": OWNER, "changed": "(tup (.0 $3) 5 (.2 $3) 0 b\"\")", "from a call": "(@other $3)", "named": "x"}.items():
        if gate.made_up(with_fn(src, "forger", f"fn forger(Os Bytes I Au)->Os:(let ((x {OWNER})) (.0 (@snap_create $0 13 {value})))")) != ["forger"]:
            bad.append(f"a caller value may be made up: {how}")
    if gate.made_up(with_fn(src, "reader", "fn reader(Os Bytes)->Os:(let ((x (@asker $0))) (.0 (@snap_create $0 13 x)))")):
        bad.append("a caller value that was read from the state is refused")
    return bad


def main() -> None:
    (port, names), (parley, own), (image, img) = gate.programs()
    bad = read_off(port)
    todo = [(port, *v) for v in variants(port, names)]
    for kind, reached in ((CANARIES, "snap_create"), (PATHS, "kv_tx"), (OTHERS, "draft_drop"), (SPEND, "jot")):
        todo += [(port, f"canary {n}", f"canary_{n}", t, {reached}) for n, t in kind.items()]
    todo += [(port, n, n, t, set()) for n, t in CONTROLS.items()]
    todo += [(parley, *v) for v in variants(parley, own)] + [(image, *v) for v in variants(image, img)]

    def judge(v) -> str:
        """A refusal names the action that was reached, or the function whose proof failed."""
        src, what, name, new, reached = v
        got = gate.prove(with_fn(src, name, new).module(name))
        fine = {("E_TOTAL_UNPROVEN", name), *(("E_COUNTEREXAMPLE", a) for a in reached)}
        ok = got and set(got) <= fine if reached else not got
        return "" if ok else f"{what}: expected {'a refusal' if reached else 'acceptance'}, got {got or 'acceptance'}"

    own_compiler = build.BAIFAI / "target/baifai/rebuilt.bf"
    programs = [(port, gate.sources(), build.ROOT / "toolchain/rebuilt.bf")] + [(parley, gate.parley(), own_compiler), (image, gate.image(), own_compiler)] * own_compiler.exists()
    with ThreadPoolExecutor(gate.jobs()) as pool:
        # At most 200 to a file: with all of them in one, the compiler ran out of the steps that a build may take.
        texts = {id(src): [renamed(f"v{i}_{n}", n, t) for i, (s, _, n, t, _) in enumerate(todo) if s is src] for src, _, _ in programs}
        built = [pool.submit(compiles, paths, compiler, texts[id(src)][k:k + 200])
                 for src, paths, compiler in programs for k in range(0, len(texts[id(src)]), 200)]
        bad += filter(None, pool.map(judge, todo))
        for b in built:
            b.result()
    if bad:
        raise SystemExit("authorization tests failed:\n  " + "\n  ".join(bad))
    refused = sum(bool(v[4]) for v in todo)
    if "-v" in sys.argv:
        print("\n".join(("refused  " if v[4] else "accepted ") + v[1] for v in todo))
    print(f"authorization: {len(gate.ACTIONS)} actions need their precondition; {refused} variants refused, {len(todo) - refused} controls accepted"
          + ("" if len(programs) == 3 else "; the variants of Parley and the image were not compiled, because target/baifai/rebuilt.bf is missing"))


if __name__ == "__main__":
    main()
