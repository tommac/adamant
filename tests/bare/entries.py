#!/usr/bin/env python3
"""The same calls through the other entry: the sessions of parley/check.bfc, which Parley answers over a pipe, over HTTP and MCP on the image's program.

  entries.py IMAGE [NAME...]    IMAGE = the image's program as it is (target/bare/adamant.img)

Every step has to have in its answer what Parley's has. What a pipe has and HTTP hasn't is in ELSE, with the reason.
"""
from __future__ import annotations

import json
import re
import sys
import time
from pathlib import Path

sys.path[:0] = [str(Path(__file__).resolve().parents[2] / "tools"), str(Path(__file__).resolve().parent)]
import restarts  # noqa: E402
from transcripts import flat, quoted, scripts  # noqa: E402

TOOLS = "the machine has tools, texts and values that Parley hasn't"
OWN = "what nobody has committed belongs to a process of Parley; on a machine everybody sees it, and it lasts until somebody commits"
CLAIM = "a machine is claimed with a commit, which reserves versions of records: one generation more or less than in Parley"
OFF = "a machine that is off answers nothing; a process goes on and says so"
SERVICE = "a service that nobody has committed belongs to a process of Parley, whose rollback drops it; on a machine it is there for everybody until somebody commits"
SKIPPED = {"SESSIONS": "several processes with one credential; on a machine these are one principal with one draft: tests/security/test_drafts.py"}
# session: {number of the line: (its start, what the answer has here or None for a call that isn't made, why)}
ELSE: dict[str, dict[int, tuple[str, str | None, str]]] = {
    "CALLS": {8: ("A do {'calls':[{'do':'tls_cert'}]}", "invalid_arguments", TOOLS), 9: ("A do {'calls':[{'do':'code','op':'find'}]}", "no_workbench", TOOLS),
              10: ("A do {}", "/404.html>n<!doctype html>", "a machine begins with the pages of its image, and they come first"),
              18: ("A do {'calls':[{'do':'kv_get','key':'a'},{'do':'rollback'}]}", "'rolled_back':true,'dropped':1", SERVICE)},
    "TASKS": {46: ("A system_power", "drafts_of_others", "the other sessions are processes of their own in Parley; here their drafts are on the machine that is to restart")},
    "MAIL": {39: ("D node", "'error':'not_found'", TOOLS)},
    "MESSAGES": {26: ("A nothing", "'error':{'code':-32601", "the machine's words for a tool that it doesn't know, as in version 1.2"),
                 27: ("A configure", "'isError':false", TOOLS), 28: ("A firewall_rule", "firewall_rule_rejected", TOOLS), 29: ("A tls_cert", "invalid_arguments", TOOLS),
                 32: ("A about {}", "'topic':'overview'", TOOLS), 33: ("A about {'topic':'rights'}", "'topic':'rights'", TOOLS), 34: ("A about {'topic':'aws'}", "'topic':'aws'", TOOLS),
                 47: ("A status {'full':true}", "'http_port':80", TOOLS), 48: ("A status {}", "'files':4", TOOLS)},
    "DRAFTS": {26: ("A commit {'principal':1}", "'published':1", TOOLS), 41: ("B search", "'count':3,'more':false}", OWN)},
    "POWER": {12: ("A get_file", None, OFF), 13: ("A status", None, OFF)},
    "JOURNAL": {17: ("A factotum", "'written':8,", CLAIM), 22: ("B factotum", "!kv:reserve_versions", CLAIM),
                23: ("B factotum", "'principal':17,'root':16,'did':'mcp:adamant_kv_put /kv/c','result':4,'writes':1,'bytes':6", CLAIM)},
    "BRANCHES": {101: ("A service_deploy", None, SERVICE), 102: ("A task {'op':'adopt'", None, SERVICE)},        # there: test_parts.py, test_r07
    "SERVES": {35: ("A plumb", None, OWN), 36: ("A rollback {}", None, OWN)},
}

# session: {generation in Parley: it and later ones are lower here by so many}. A process of Parley reserves versions of records when it writes the first one,
# and that takes a generation; the machine has reserved them already.
SHIFT: dict[str, dict[int, int]] = {"BRANCHES": {7: 1, 11: 2}, "SHOP2": {6: 1}}


def play(name: str, lines: list[str]) -> tuple[int, int, list[str]]:
    b, who_is, seal, wrong, steps, pipe = restarts.Box().claim(), {}, "", [], 0, 0
    other = ELSE.get(name, {})
    for i, line in enumerate(lines):
        if not line.strip():
            continue
        if i in other and not line.startswith(other[i][0]):
            wrong.append(f"line {i} is another one: {line[:100]}")
        if i in other and other[i][1] is None:
            continue
        who, rest = line[0], line[2:]
        if who == "-":
            b.up += int(float(rest) * 1_000_000)
            continue
        if "|" not in rest:
            who_is[who] = {"new": restarts.OWNER, "seal": seal, "none": "", "torn": seal[:-1] + ("1" if seal[-1:] == "0" else "0")}[rest.strip()]
            continue
        less = lambda g: g - next((n for k, n in reversed(SHIFT.get(name, {}).items()) if g >= k), 0)
        rest = re.sub(r"('(?:generation|published)':)(\d+)", lambda m: m[1] + str(less(int(m[2]))), rest)
        ask, want = rest.split("|", 1)
        tool, _, args = ask.partition(" ")
        if tool == ">":
            pipe += 1
            continue
        steps += 1
        body = '{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{"name":"adamant_%s","arguments":%s}}' % (tool, quoted(args) or "{}")
        status, got = b.http("POST", "/mcp", body.encode(), who_is[who])
        if b.power:
            b.start()
        f = flat(got)
        if m := re.search(r"cap_[0-9a-f]{32}_[0-9a-f]{32}[^']*", f):
            seal = m[0]
        want = other[i][1] if i in other else want
        if status == 401:
            b.up += 4_000_000           # until an address may try another credential
        no, w = want.startswith("!"), want.removeprefix("!").replace("\\", "")
        said = status == 401 and "'code':-32001" in f if w == "unauthorized" else w in f          # HTTP has a status for that
        if said == no or not isinstance(json.loads(got), dict):
            wrong.append(f"{i}: {line[:240]}\n   got {status} {f[:500]}")
    b.close()
    return steps, pipe, wrong


def main() -> None:
    restarts.IMAGE, only, bad = Path(sys.argv[1]).read_bytes(), sys.argv[2:], 0
    for name, lines in scripts().items():
        if only and name not in only:
            continue
        if name in SKIPPED:
            print(f"skip {name}: {SKIPPED[name]}")
            continue
        t = time.time()
        steps, pipe, wrong = play(name, lines)
        bad += len(wrong)
        print(f"{'FAIL' if wrong else 'ok  '} {name}: {steps} calls, {len(wrong)} answered otherwise, {pipe} lines only for a pipe, {time.time() - t:.0f} s", flush=True)
        for w in wrong[:40 if only else 3]:
            print("  ", w)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
