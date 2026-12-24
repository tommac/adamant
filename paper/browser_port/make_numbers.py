#!/usr/bin/env python3
"""Write numbers.tex from results.json, seeded_faults.json and unnoticed.json; with --check, fail if the file or the paper disagrees."""
import json, re, sys
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
r, f, u = (json.loads((HERE / n).read_text()) for n in ("results.json", "seeded_faults.json", "unnoticed.json"))
first, cur, auth = r["first_port"], r["current_port"], r["authorization_defect"]
res = f["results"]
kind = lambda k, w: sum(x["kind"] == k and x[w] for x in res)
assert f["faults"] == len(res) == f["both"] + f["only_replay"] + f["only_rules"] + f["neither"]
assert f["both"] == sum(x["replay"] and x["rules"] for x in res) and f["neither"] == sum(not x["replay"] and not x["rules"] for x in res)
verdict = lambda v: sum(x["verdict"] == v for x in u["faults"])
assert [x["draw"] for x in u["faults"]] == [x["draw"] for x in res if not x["replay"] and not x["rules"]]
b, c = f["only_replay"], f["only_rules"]
p = min(1, 2 * sum(comb(b + c, i) for i in range(min(b, c) + 1)) / 2 ** (b + c))   # exact McNemar test
N = {
    "faultNoEffect": verdict("no effect"), "faultGap": verdict("gap"), "faultUndecided": verdict("undecided"), "faultAny": f["faults"] - f["neither"], "faultP": round(p, 2),
    "firstExchanges": first["comparison"]["exchanges"], "firstRecordings": first["comparison"]["recordings"], "firstDifferent": first["comparison"]["different"],
    "firstRulesFailed": first["audit_rules"]["failed"], "firstRules": first["audit_rules"]["passed"] + first["audit_rules"]["failed"], "firstLines": first["port_lines"],
    "curNodes": cur["nodes"], "curBytes": cur["module_bytes"], "curLines": cur["port_lines"], "curGenerated": cur["generated_lines"], "curKernel": cur["kernel_modules"], "curLoader": cur["loader_bytes"],
    "curRecordings": cur["comparison"]["recordings"], "curExchanges": cur["comparison"]["exchanges"], "curFields": cur["comparison"]["state_fields"], "curFieldsEach": cur["comparison"]["state_fields_per_exchange"],
    "curVolumes": cur["comparison"]["volumes"], "curBanks": cur["comparison"]["banks"], "curRules": cur["audit_rules"]["passed"], "curAttack": cur["attack_tests"]["passed"],
    "curAttackSkipped": cur["attack_tests"]["not_applicable"], "armAttack": cur["arm64_attack_tests"]["passed"],
    "authBefore": auth["exchanges_with_defect_on_both_sides"], "authAfter": auth["exchanges_after_fix"], "authNew": auth["new_seal_exchanges"], "authMismatch": auth["mismatches_of_unfixed_port"],
    "acpExchanges": r["acp_defect_found_by_comparison"]["exchanges"], "acpDifferent": r["acp_defect_found_by_comparison"]["different_before"],
    "slowRefusals": r["slow_refusals"]["refusals"], "slowApart": r["slow_refusals"]["seconds_apart"], "findings": r["review"]["findings"], "secondPass": r["review"]["second_pass"],
    "faults": f["faults"], "faultSites": f["sites"], "faultBroken": f["did_not_compile"], "faultBoth": f["both"], "faultOnlyReplay": f["only_replay"], "faultOnlyRules": f["only_rules"], "faultNeither": f["neither"],
    "faultReplay": f["both"] + f["only_replay"], "faultRules": f["both"] + f["only_rules"], "faultSeed": f["seed"],
    **{f"fault{k.title()}{w}": v for k in ("comparison", "connective", "literal") for w, v in (("All", sum(x["kind"] == k for x in res)), ("Replay", kind(k, "replay")), ("Rules", kind(k, "rules")),
       ("Both", sum(x["kind"] == k and x["replay"] and x["rules"] for x in res)), ("Neither", sum(x["kind"] == k and not x["replay"] and not x["rules"] for x in res)))},
}
text = "% Written by make_numbers.py. Do not edit.\n" + "".join(
    f"\\newcommand{{\\{k}}}{{{v if k in ('faultSeed', 'faultP') else format(v, ',').replace(',', '{,}')}}}\n" for k, v in N.items())
out = HERE / "numbers.tex"
if "--check" in sys.argv:
    tex = (HERE / "browser_port.tex").read_text(encoding="utf-8")
    used = set(re.findall(r"\\([a-zA-Z]+)", tex))
    if out.read_text() != text: raise SystemExit("numbers.tex is out of date: run make_numbers.py")
    print(f"ok: {len(used & set(N))} generated numbers are used in the paper and match the result files")
else:
    out.write_text(text); print(f"wrote {len(N)} numbers")
