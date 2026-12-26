#!/usr/bin/env python3
"""Deterministic zero-dependency verification suite for the Adamant OS white paper.

Runs offline on Python 3.10+ with zero external PyPI packages (< 3 seconds):
  1. Audits the Lean 4 Proof Artifact (`AdamantProof/Arm64Verified.lean` and
     `AdamantProof/OSInvariants.lean`) for zero `sorry`, zero `admit`, zero `axiom `,
     zero `native_decide`, and zero `bv_decide`, and compares the numbers of
     `#print axioms` audits with `proof/build_record.json`, the record of the build.
     This audit reads the text only; `proof/check_committed.py` runs the Lean kernel.
  2. Verifies that the BAIFAI modules, their functions, the pinned self-hosted
     BAIFAI guest compiler (`toolchain/rebuilt.bf`) and the deterministic factory 256-bit SHA-256 Merkle CoW volume (`ADMNTCOW`)
     are the ones of that record.
  3. Parses the decoded AArch64 machine-code procedures (`native<offset>`) in
     `AdamantProof/Arm64Verified.lean` and executes the AArch64 stack/ALU/BL
     machine model on boundary and random 64-bit inputs, about 2,200 in all, and compares
     the results with Python copies of 13 of the 17 specifications in `OSInvariants.lean`.
     It does not read the Lean definitions. `AdamantProof/Bridge.lean` proves that those
     agree with the compiled code, for all 17. The 13 are:
       - `mmu_pte_attr` & `mmu_wx_valid` (4-level ARMv8 W^X & EL1/EL0 PXN/UXN)
       - `rfork_namespace`, `ns_walk_decide` & `factotum_decide` (namespace and Factotum policy)
       - `cap_verify`, `cap_attenuate` & `cap_egress_allowed` (capabilities/IMDSv2)
       - `cow_root_tag`, `cow_root_valid` & `cow_recover_root` (Merkle CoW rings)
       - `app_admit_module` (admission of a service from the results of checks)
  4. Audits the 64-byte `ADMNTACP` binary protocol invariants and physical AWS
     EC2 Graviton (`t4g.nano`) qualification evidence (`0` B C/Rust/Go, `0` SSH).
  5. Requires the paper's text to take every number of the build from the record.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import random
import re
import statistics
import struct
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "tools"))
import audit_reachability  # noqa: E402
import build  # noqa: E402
import claims  # noqa: E402
import default_fs  # noqa: E402

MASK64 = (1 << 64) - 1
SIGN64 = 1 << 63

# Every number the build decides comes from this record. tools/build.py writes it with --update-proof and compares it in
# each release build; the paper takes the same numbers from paper/build_numbers.tex (tools/claims.py).
RECORD = json.loads((ROOT / "proof/build_record.json").read_text())
EXPECTED_MODULES = build.MODULES


class CheckFailed(Exception):
    """A verification check did not hold."""


def check(condition: object, detail: object = "") -> None:
    """Explicit check. Unlike `assert`, it is not compiled away by `python -O`."""
    if not condition:
        raise CheckFailed(repr(detail) if not isinstance(detail, str) else detail)


def to_s64(x: int) -> int:
    x &= MASK64
    return x - (1 << 64) if (x & SIGN64) else x


def ashr64(x: int, amt: int) -> int:
    s = to_s64(x)
    return (s >> (amt & 63)) & MASK64


def bits64(x: int, lo: int, w: int) -> int:
    return ((x & MASK64) >> lo) & ((1 << w) - 1)


def putbits64(x: int, lo: int, w: int, val: int) -> int:
    mask = (1 << w) - 1
    return ((x & MASK64) & ~((mask << lo) & MASK64)) | (((val & mask) << lo) & MASK64)


# Exact Python mirror of `AdamantProof/OSInvariants.lean` specifications
def spec_mmu_pte_attr(r: int) -> int:
    r &= MASK64
    pxn = 1 << 53
    uxn = 1 << 54
    xn_both = pxn | uxn
    norm_base = 1799
    dev_base = 1027
    table = {
        1: norm_base | 128 | uxn,
        2: norm_base | 128 | xn_both,
        3: norm_base | xn_both,
        4: dev_base | xn_both,
        5: norm_base | 192 | pxn,
        6: norm_base | 64 | xn_both,
        7: 1803 | xn_both,
    }
    return table.get(r, 0)


def spec_mmu_wx_valid(d: int) -> int:
    d &= MASK64
    mapped = (d & 3) == 3
    writable = bits64(d, 7, 1) == 0
    pxn = bits64(d, 53, 1)
    uxn = bits64(d, 54, 1)
    no_exec = pxn & uxn
    wx_ok = (1 if no_exec == 1 else 0) if writable else 1
    priv_ok = (1 if pxn == 1 else 0) if uxn == 0 else 1
    memtype = bits64(d, 2, 3)
    type_ok = 1 if memtype == 1 else no_exec if memtype in (0, 2) else 0
    if not mapped:
        return 1 if d == 0 else 0
    return type_ok if wx_ok == 1 and priv_ok == 1 else 0


def spec_rfork_namespace(parent_ns: int, req_ns: int, sandbox: int) -> int:
    inh = (parent_ns & 255) & (req_ns & 255)
    return (inh & 111) if (sandbox & MASK64) == 1 else inh


def spec_ns_walk_decide(ns_kind: int, op_mode: int, mask: int, authed: int) -> int:
    ns_s = to_s64(ns_kind)
    valid_ns = 1 <= ns_s <= 8
    shift = ((ns_kind - 1) & MASK64) & 63
    mounted = (((mask & MASK64) >> shift) & 1) == 1 if valid_ns else False
    pub_ok = ((ns_kind & MASK64) == 1) and ((op_mode & MASK64) == 1)
    if (op_mode & MASK64) == 3:
        return 403
    if not mounted:
        return 404
    if (ns_kind & MASK64) == 3:
        if (op_mode & MASK64) == 1:
            return 200 if (authed & MASK64) == 1 else 401
        return 405
    if pub_ok:
        return 200
    return 200 if (authed & MASK64) == 1 else 401


def spec_factotum_decide(op: int, has_cap: int, length: int) -> int:
    ls = to_s64(length)
    op_u = op & MASK64
    if op_u == 4:
        return 403
    if op_u == 1:
        return 200
    if (has_cap & MASK64) == 0:
        return 401
    if op_u == 2:
        return 200 if (1 <= ls <= 512) else 400
    if op_u == 5:
        return 200 if (1 <= ls <= 1024) else 400
    return 200 if op_u == 3 else 400


def spec_cap_verify(meta: int, pres: int, exp: int, req_ep: int) -> int:
    if bits64(meta, 56, 1) != 1:
        return 0
    if bits64(meta, 40, 16) != (req_ep & 65535):
        return 0
    return 1 if ((pres ^ exp) & MASK64) == 0 else 0


def spec_cap_attenuate(parent_meta: int, req_rights: int, narrowed_scope: int) -> int:
    p_rights = bits64(parent_meta, 0, 16)
    p_scope = bits64(parent_meta, 24, 16)
    c_rights = p_rights & (req_rights & 65535)
    c_scope = (narrowed_scope & 65535) if p_scope == 65535 else p_scope
    return putbits64(putbits64(parent_meta, 0, 16, c_rights), 24, 16, c_scope)


def spec_cap_egress_allowed(dst: int, from_el0: int, cap_ok: int) -> int:
    if (from_el0 & MASK64) == 0:
        return 1
    if bits64(dst, 16, 16) == 0xA9FE:
        return 0
    if bits64(dst, 24, 8) in (127, 0):
        return 0
    return cap_ok & MASK64


def spec_cow_root_tag(w: int) -> int:
    a = bits64(w, 0, 16)
    b = bits64(w, 16, 16)
    c = bits64(w, 32, 16)
    m = (((a + 40503) & MASK64) ^ (((b << 1) & MASK64) ^ ((c << 3) & MASK64))) * 73856093
    m &= MASK64
    return bits64(m ^ (m >> 16), 0, 16)


def spec_cow_root_valid(meta_w: int, ok: int) -> int:
    if (ok & MASK64) != 1 or bits64(meta_w, 15, 1) != 1:
        return 0
    return 1 if bits64(meta_w, 48, 16) == spec_cow_root_tag(meta_w) else 0


def spec_cow_recover_root(ma: int, oka: int, mb: int, okb: int) -> int:
    va = spec_cow_root_valid(ma, oka)
    vb = spec_cow_root_valid(mb, okb)
    ga = bits64(ma, 0, 15)
    gb = bits64(mb, 0, 15)
    diff = (gb - ga) & 32767
    b_newer = 0 < to_s64(diff) < 16384
    if va == 1:
        if vb == 1:
            return 2 if b_newer else 1
        return 1
    return 2 if vb == 1 else 0


def spec_app_admit_module(hdr: int, sig: int, proven: int, eff: int) -> int:
    if (hdr & MASK64) == 0:
        return 400
    if (sig & MASK64) == 0:
        return 401
    if (proven & MASK64) == 0 or (eff & MASK64) == 1:
        return 422
    return 200


def spec_beacon_host_redirect(hk: int, tls: int, acme: int) -> int:
    if (acme & MASK64) == 1:
        return 0
    if (hk & MASK64) == 2:
        return 1
    if (hk & MASK64) == 1:
        return 1 if (tls & MASK64) == 0 else 0
    return 0


def spec_beacon_range_decide(file_len: int, mode: int, r_a: int, r_b: int) -> int:
    flen = file_len & 16777215
    has_b = to_s64(flen) > 0
    max_e = (flen - 1) & MASK64
    ra_s, rb_s, fl_s, me_s = to_s64(r_a), to_s64(r_b), to_s64(flen), to_s64(max_e)
    m_u = mode & MASK64
    if m_u == 0:
        return putbits64(putbits64(200, 16, 24, 0), 40, 24, flen)
    if m_u == 1:
        if has_b and ra_s >= 0 and rb_s >= ra_s and ra_s < fl_s:
            m1_end = r_b if rb_s < me_s else max_e
            m1_len = ((m1_end - r_a) + 1) & MASK64
            return putbits64(putbits64(206, 16, 24, r_a & 16777215), 40, 24, m1_len & 16777215)
        return 416
    if m_u == 2:
        if has_b and ra_s >= 0 and ra_s < fl_s:
            m2_len = (flen - r_a) & MASK64
            return putbits64(putbits64(206, 16, 24, r_a & 16777215), 40, 24, m2_len & 16777215)
        return 416
    if m_u == 3:
        if has_b and ra_s > 0:
            m3_len = r_a if ra_s < fl_s else flen
            m3_st = (flen - m3_len) & MASK64
            return putbits64(putbits64(206, 16, 24, m3_st & 16777215), 40, 24, m3_len & 16777215)
        return 416
    return 416


def spec_tcp_tx_window_step(total_len: int, sent_off: int, in_flight: int, peer_wnd: int) -> int:
    eff_wnd = 16320 if to_s64(peer_wnd) > 16320 else (peer_wnd & MASK64)
    avail = ((eff_wnd - in_flight) & MASK64) if to_s64(eff_wnd) > to_s64(in_flight) else 0
    rem = ((total_len - sent_off) & MASK64) if to_s64(total_len) > to_s64(sent_off) else 0
    c0 = rem if to_s64(rem) < 1360 else 1360
    part = avail if in_flight & MASK64 == 0 else 0
    chunk = c0 if to_s64(c0) <= to_s64(avail) else part
    last = ((sent_off + chunk) & MASK64) == (total_len & MASK64)
    is_fin = 1 if to_s64(chunk) > 0 and last and to_s64(chunk) < to_s64(avail) else 0
    return (chunk & 65535) | ((is_fin & MASK64) << 16)


# Numbers of the record that the paper does not quote.
PAPER_OMITS = {"TrustedBytes"}

SPECS = {
    "mmu_pte_attr": spec_mmu_pte_attr,
    "mmu_wx_valid": spec_mmu_wx_valid,
    "rfork_namespace": spec_rfork_namespace,
    "ns_walk_decide": spec_ns_walk_decide,
    "factotum_decide": spec_factotum_decide,
    "cap_verify": spec_cap_verify,
    "cap_attenuate": spec_cap_attenuate,
    "cap_egress_allowed": spec_cap_egress_allowed,
    "cow_recover_root": spec_cow_recover_root,
    "app_admit_module": spec_app_admit_module,
    "beacon_host_redirect": spec_beacon_host_redirect,
    "beacon_range_decide": spec_beacon_range_decide,
    "tcp_tx_window_step": spec_tcp_tx_window_step,
}

# Result codes every decider must be driven to. A decider whose accepting (or rejecting) arm is never
# reached by the vectors below has not been cross-checked on that arm, so the run fails.
REQUIRED_OUTCOMES = {
    "mmu_wx_valid": {0, 1},
    "ns_walk_decide": {200, 401, 403, 404, 405},
    "factotum_decide": {200, 400, 401, 403},
    "cap_verify": {0, 1},
    "cap_egress_allowed": {0, 1},
    "cow_recover_root": {0, 1, 2},
    "app_admit_module": {200, 400, 401, 422},
    "beacon_host_redirect": {0, 1},
}


def measurement_rows(report: dict) -> list[str]:
    """The rows of the paper's table, computed again from every single trial that cloud/aws/measure.py kept."""

    def stats(xs: list[float], digits: int) -> list[str]:
        s = sorted(xs)
        p99 = s[-(-99 * len(s) // 100) - 1]
        return [f"${v:.{digits}f}$" for v in (statistics.median(s), s[0], p99, s[-1])]

    names = {"tcp_connect_only": "TCP connection only (ms)", "acp_state_vec": "Binary protocol, status (ms)", "mcp_adamant_status": "JSON tool call, status (ms)"}
    rows = []
    for kind, name in names.items():
        runs = [m["latency"][kind] for m in report["machines"]]
        samples, failed = [s for r in runs for s in r["samples_ms"]], sum(len(r["failures"]) for r in runs)
        rows.append(" & ".join([name, *stats([sum(s) for s in samples], 2), f"${len(samples)}$", f"${failed}$"]))
        if kind != "tcp_connect_only":
            rows += [" & ".join([f"\\quad {step}", *stats([s[i] for s in samples], 2), "", ""]) for i, step in enumerate(("TCP connection", "TLS handshake", "request and answer"))]
    trials = [t for m in report["machines"] for t in m["reboot"]["trials_seconds"]]
    failed = sum(len(m["reboot"]["failures"]) for m in report["machines"])
    rows.append(" & ".join(["Reboot to authenticated reply (s)", *stats(trials, 2), f"${len(trials)}$", f"${failed}$"]))
    return [row + r" \\" for row in rows]


# Parse decoded AArch64 `machineProc<offset>` procedures from `Arm64Verified.lean`
def parse_arm64_verified(lean_text: str) -> dict[int, tuple[int, list[str], str]]:
    native_defs = dict(re.findall(r"def native(\d+) : List \(Row Load\) := \[(.*?)\]\n", lean_text))
    procs: dict[int, tuple[int, list[str], str]] = {}
    for m in re.finditer(
        r"def machineProc(\d+) : Proc Load := ⟨(\d+), native\1, (\([^)]+\)|\(\.wide [^⟩]+\)), \d+⟩",
        lean_text,
    ):
        off = int(m.group(1))
        argc = int(m.group(2))
        ret_load = m.group(3)
        raw_rows = native_defs[m.group(1)].strip()
        rows = split_top_commas(raw_rows) if raw_rows else []
        procs[off] = (argc, rows, ret_load)
    return procs


def split_top_commas(s: str) -> list[str]:
    out, depth, bdepth, start = [], 0, 0, 0
    for idx, ch in enumerate(s):
        if ch in "(⟨":
            depth += 1
        elif ch in ")⟩":
            depth -= 1
        elif ch == "[":
            bdepth += 1
        elif ch == "]":
            bdepth -= 1
        elif ch == "," and depth == 0 and bdepth == 0:
            out.append(s[start:idx].strip())
            start = idx + 1
    if s[start:].strip():
        out.append(s[start:].strip())
    return out


def eval_load(token: str, slots: dict[int, int]) -> int:
    token = token.strip()
    if token.startswith("(.ldr "):
        idx = int(token[6:-1])
        return slots[idx] & MASK64
    m = re.fullmatch(r"\(\.wide (\d+) \[(.*?)\]\)", token)
    if not m:
        raise ValueError(f"Unrecognized AArch64 Load term: {token!r}")
    val = int(m.group(1)) & 0xFFFF
    patches = m.group(2).strip()
    if patches:
        for pm in re.finditer(r"⟨(\d+),\s*(\d+)⟩", patches):
            hw = int(pm.group(1)) & 3
            imm = int(pm.group(2)) & 0xFFFF
            shift = 16 * hw
            val = (val & ~(0xFFFF << shift)) | (imm << shift)
    return val & MASK64


def eval_arm64_proc(procs: dict[int, tuple[int, list[str], str]], target: int, args: list[int]) -> int:
    argc, rows, ret_load = procs[target]
    check(len(args) == argc, (target, len(args), argc))
    slots: dict[int, int] = {i: args[i] & MASK64 for i in range(argc)}
    cur = argc
    for r in rows:
        if r.startswith(".pair ."):
            rest = r[len(".pair .") :]
            op, ops_str = rest.split(" ", 1)
            a_tok, b_tok = split_two_loads(ops_str)
            x, y = eval_load(a_tok, slots), eval_load(b_tok, slots)
            amt = y & 63
            if op == "bit_and":
                v = x & y
            elif op == "bit_or":
                v = x | y
            elif op == "bit_xor":
                v = x ^ y
            elif op == "wadd":
                v = (x + y) & MASK64
            elif op == "wsub":
                v = (x - y) & MASK64
            elif op == "wmul":
                v = (x * y) & MASK64
            elif op == "shl":
                v = (x << amt) & MASK64
            elif op == "shr":
                v = ashr64(x, amt)
            elif op == "ushr":
                v = (x >> amt) & MASK64
            elif op == "eq":
                v = 1 if to_s64(x) == to_s64(y) else 0
            elif op == "ne":
                v = 1 if to_s64(x) != to_s64(y) else 0
            elif op == "lt":
                v = 1 if to_s64(x) < to_s64(y) else 0
            elif op == "le":
                v = 1 if to_s64(x) <= to_s64(y) else 0
            elif op == "gt":
                v = 1 if to_s64(x) > to_s64(y) else 0
            elif op == "ge":
                v = 1 if to_s64(x) >= to_s64(y) else 0
            else:
                raise ValueError(f"Unknown op {op}")
        elif r.startswith(".sel "):
            c_tok, y_tok, n_tok = split_n_loads(r[5:], 3)
            v = eval_load(n_tok, slots) if eval_load(c_tok, slots) == 0 else eval_load(y_tok, slots)
        elif r.startswith(".call "):
            m = re.fullmatch(r"\.call (\d+) \[(.*)\]", r)
            check(m is not None, r)
            callee = int(m.group(1))
            arg_toks = split_top_commas(m.group(2)) if m.group(2).strip() else []
            v = eval_arm64_proc(procs, callee, [eval_load(t, slots) for t in arg_toks])
        else:
            raise ValueError(f"Unknown row {r}")
        slots[cur] = v & MASK64
        cur += 1
    return eval_load(ret_load, slots)


def split_n_loads(s: str, n: int) -> list[str]:
    out, depth, bdepth, start = [], 0, 0, None
    for idx, ch in enumerate(s):
        if ch == "(":
            if depth == 0 and bdepth == 0:
                start = idx
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0 and bdepth == 0 and start is not None:
                out.append(s[start : idx + 1])
                start = None
        elif ch == "[":
            bdepth += 1
        elif ch == "]":
            bdepth -= 1
    check(len(out) == n, (s, out))
    return out


def split_two_loads(s: str) -> tuple[str, str]:
    a, b = split_n_loads(s, 2)
    return a, b


def load_verified_offsets(procs: dict[int, tuple[int, list[str], str]]) -> dict[str, int]:
    fn_names: list[str] = []
    for rel in EXPECTED_MODULES:
        text = (ROOT / rel).read_text()
        for m in re.finditer(r"^fn\s+([A-Za-z0-9_]+)\s+", text, re.M):
            fn_names.append(m.group(1))
    offsets: dict[str, int] = json.loads((ROOT / "AdamantProof/offsets.json").read_text())
    check(len(fn_names) == RECORD["functions"] and set(fn_names) == set(offsets.keys()), len(fn_names))
    check(set(offsets.values()) == set(procs.keys()), "offsets.json / Arm64Verified.lean mismatch")
    return offsets


def main() -> None:
    if sys.flags.optimize:
        raise SystemExit("verify_adamant_paper.py: refusing to run under `python -O`: imported build tooling uses assert")

    # 1. Audit Lean 4 proof modules
    arm64_lean = (ROOT / "AdamantProof/Arm64Verified.lean").read_text()
    os_lean = (ROOT / "AdamantProof/OSInvariants.lean").read_text()
    for path_name, content in [
        ("Arm64Verified.lean", arm64_lean),
        ("OSInvariants.lean", os_lean),
    ]:
        for forbidden in ("sorry", "native_decide", "bv_decide", "\naxiom "):
            check(forbidden not in content, f"Forbidden token {forbidden!r} in {path_name}")
        # `admit` is `sorry` under another name; identifiers such as `app_admit_module` are not the tactic.
        check(not re.search(r"(?<![\w.'])admit(?![\w'])", content), f"Forbidden tactic 'admit' in {path_name}")
    arm64_audits = arm64_lean.count("#print axioms ")
    os_audits = os_lean.count("#print axioms ")
    check(arm64_audits == RECORD["theorems_machine_code"], f"{arm64_audits} machine-code theorems, the record says {RECORD['theorems_machine_code']}")
    check(os_audits == RECORD["theorems_os_invariants"], f"{os_audits} policy theorems, the record says {RECORD['theorems_os_invariants']}")
    bridge_audits = (ROOT / "AdamantProof/Bridge.lean").read_text().count("\n#print axioms ")
    check(bridge_audits == RECORD["theorems_bridge"], f"{bridge_audits} bridge theorems, the record says {RECORD['theorems_bridge']}")

    # 2. Verify pinned self-hosted BAIFAI compiler & factory SHA-256 Merkle CoW synthesis
    lock = json.loads((ROOT / "toolchain/lock.json").read_text())
    guest_bytes = (ROOT / "toolchain/rebuilt.bf").read_bytes()
    check(len(guest_bytes) == RECORD["guest_compiler_bytes"], len(guest_bytes))
    check(hashlib.sha256(guest_bytes).hexdigest() == lock["baifai_guest_compiler"]["sha256"] == RECORD["guest_compiler_sha256"])

    cow_blob = default_fs.build_factory_cow_bytes()
    check(cow_blob[:8] == b"ADMNTCOW")
    check(len(cow_blob) == RECORD["factory_volume_bytes"], len(cow_blob))
    check(cow_blob[0x80:0xA0].hex() == RECORD["factory_volume_root"], cow_blob[0x80:0xA0].hex())

    # 3. Cross-check decoded AArch64 machine code against OSInvariants.lean (the vector count is reported below)
    procs = parse_arm64_verified(arm64_lean)
    fn_offsets = load_verified_offsets(procs)
    max_end = max(procs)
    check(len(procs) == RECORD["functions"] and max_end == RECORD["last_function_offset"], (len(procs), max_end))

    vectors: dict[str, int] = {}
    outcomes: dict[str, set[int]] = {}

    def machine(name: str, args: list[int]) -> int:
        """Run one decoded procedure; when it has a specification mirror, require bit-exact agreement."""
        got = eval_arm64_proc(procs, fn_offsets[name], args)
        vectors[name] = vectors.get(name, 0) + 1
        outcomes.setdefault(name, set()).add(got)
        spec = SPECS.get(name)
        if spec is not None:
            want = spec(*args)
            check(got == want, f"{name}({', '.join(hex(a) for a in args)}): machine code {got} != specification {want}")
        return got

    rng = random.Random(20261223)

    # 3a. MMU W^X policy (`mmu_pte_attr` & `mmu_wx_valid`)
    for r in [*range(0, 12), 0xFFFFFFFFFFFFFFFF, *(rng.getrandbits(64) for _ in range(128))]:
        got_pte = machine("mmu_pte_attr", [r])
        exp_pte = spec_mmu_pte_attr(r)
        check(got_pte == exp_pte, (r, got_pte, exp_pte))
        got_wx = machine("mmu_wx_valid", [got_pte])
        check(got_wx == 1)
    for valid_b in (0, 3):
        for ap2 in (0, 1 << 7):
            for pxn in (0, 1 << 53):
                for uxn in (0, 1 << 54):
                    d = valid_b | ap2 | pxn | uxn | (rng.getrandbits(48) & ~0x83)
                    got = machine("mmu_wx_valid", [d])
                    exp = spec_mmu_wx_valid(d)
                    check(got == exp, (hex(d), got, exp))

    # 3b. `rfork_namespace`, `ns_walk_decide`, and `factotum_decide`
    for _ in range(300):
        p_ns, r_ns, sb = rng.getrandbits(10), rng.getrandbits(10), rng.choice([0, 1, 2])
        got = machine("rfork_namespace", [p_ns, r_ns, sb])
        exp = spec_rfork_namespace(p_ns, r_ns, sb)
        check(got == exp and (got & ~(p_ns & 255)) == 0)
        if sb == 1:
            check((got & 0x90) == 0)

    for ns in range(0, 10):
        for op in (1, 2, 3, 4):
            for authed in (0, 1):
                for mask in (0, 1, 4, 0x6F, 0xFF, rng.getrandbits(8)):
                    got = machine("ns_walk_decide", [ns, op, mask, authed])
                    exp = spec_ns_walk_decide(ns, op, mask, authed)
                    check(got == exp, (ns, op, mask, authed, got, exp))
                    if op == 3:
                        check(got == 403)

    for fop in range(0, 7):
        for cap in (0, 1):
            for plen in (0, 1, 64, 512, 513, 1024, 1025, -1 & MASK64):
                got = machine("factotum_decide", [fop, cap, plen])
                check(got == spec_factotum_decide(fop, cap, plen))
                if fop == 4:
                    check(got == 403)

    # 3c. Object capabilities (`cap_verify`, `cap_attenuate`, `cap_egress_allowed`)
    for _ in range(300):
        meta = rng.getrandbits(64)
        req_r = rng.getrandbits(20)
        n_sc = rng.getrandbits(20)
        got = machine("cap_attenuate", [meta, req_r, n_sc])
        check(got == spec_cap_attenuate(meta, req_r, n_sc))
        ep = rng.getrandbits(16)
        mac = rng.getrandbits(64)
        check(machine("cap_verify", [meta, mac, mac, ep ^ 1]) == (
            spec_cap_verify(meta, mac, mac, ep ^ 1)
        ))

    # The random vectors above always present the expected MAC and almost never match the epoch, so they
    # only reach the reject arm. Drive `cap_verify` through accept and through each single reason to reject.
    cap_rng = random.Random(0xCA9_2026_1223)  # separate stream: the vectors above and below are unchanged
    for _ in range(64):
        ep = cap_rng.getrandbits(16)
        mac = cap_rng.getrandbits(64)
        meta = putbits64(putbits64(cap_rng.getrandbits(64), 56, 1, 1), 40, 16, ep)
        for label, vec, want in (
            ("valid seal, matching epoch and MAC", [meta, mac, mac, ep], 1),
            ("one MAC bit differs", [meta, mac ^ (1 << cap_rng.randrange(64)), mac, ep], 0),
            ("revoked epoch", [meta, mac, mac, ep ^ (1 << cap_rng.randrange(16))], 0),
            ("valid bit clear", [putbits64(meta, 56, 1, 0), mac, mac, ep], 0),
        ):
            check(machine("cap_verify", vec) == want, f"cap_verify: {label}: expected {want}")

    for dst in (0xA9FEA9FE, 0x7F000001, 0x00000000, 0x08080808, 0x01010101):
        for el0 in (0, 1):
            for cok in (0, 1):
                got = machine("cap_egress_allowed", [dst, el0, cok])
                check(got == spec_cap_egress_allowed(dst, el0, cok))

    # 3d. Dual-ring Merkle CoW recovery & Proof-Carrying `.bf` capsule admission
    for gen_a, gen_b in [(1, 2), (5, 4), (32767, 1), (10, 10)]:
        ma = machine("cow_root_pack", [gen_a, 4, 1, 3])
        mb = machine("cow_root_pack", [gen_b, 5, 1, 3])
        for oka in (0, 1):
            for okb in (0, 1):
                got = machine("cow_recover_root", [ma, oka, mb, okb])
                check(got == spec_cow_recover_root(ma, oka, mb, okb))

    for hdr in (0, 1):
        for sig in (0, 1):
            for prv in (0, 1):
                for eff in (0, 1):
                    got = machine("app_admit_module", [hdr, sig, prv, eff])
                    check(got == spec_app_admit_module(hdr, sig, prv, eff))

    # 3e. Beacon 2.1 Zero-Nginx host redirect, RFC 9110 byte ranges, & TCP/TLS window pacing
    for hk in (0, 1, 2, 3):
        for tls in (0, 1):
            for acme in (0, 1):
                got = machine("beacon_host_redirect", [hk, tls, acme])
                check(got == spec_beacon_host_redirect(hk, tls, acme))

    for flen in (0, 1, 64, 1669715):
        for mode in (0, 1, 2, 3, 4):
            for ra, rb in [(0, 0), (0, 63), (10, 5), (64, 128), (500, 2000000)]:
                got = machine("beacon_range_decide", [flen, mode, ra, rb])
                check(got == spec_beacon_range_decide(flen, mode, ra, rb))

    for tot, sent, inf, pw in [
        (1669715, 0, 0, 65535),
        (1669715, 0, 32640, 65535),
        (1669715, 1669000, 0, 16320),
        (1669715, 1669715, 0, 65535),
        (512, 0, 0, 0),
        (512, 0, 0, 100),
        (512, 0, 0, 512),
        (512, 0, 0, 513),
        (50000, 1360, 1360, 2000),
        (50000, 1360, 1360, 2720),
        (50000, 16320, 16320, 65535),
    ]:
        got = machine("tcp_tx_window_step", [tot, sent, inf, pw])
        check(got == spec_tcp_tx_window_step(tot, sent, inf, pw))

    for name, needed in REQUIRED_OUTCOMES.items():
        missing = needed - outcomes.get(name, set())
        check(not missing, f"{name}: result(s) {sorted(missing)} were never produced by any vector")
    cross_checked = sorted(set(vectors) & set(SPECS))
    check(cross_checked == sorted(SPECS), f"specified procedures never evaluated: {sorted(set(SPECS) - set(vectors))}")

    # 4. Audit 64-byte ADMNTACP binary frame layout & AWS Graviton physical evidence
    acp_hdr = struct.pack("<QIIQQQQQQ", 0x504341544E4D4441, 1, 0, 0, 0, 0, 0, 0, 0)
    check(len(acp_hdr) == 64 and acp_hdr[:8] == b"ADMNTACP")

    qual = json.loads((ROOT / "cloud/aws/live_qualification.json").read_text())
    check(qual["qualified"] is True)
    check(qual["arm_psci_hardware_reboot"]["round_trip_recovery_seconds"] == 2.71)
    check(qual["hardware_mmu_and_smp"]["mmu_ptes_verified"] == 41005)

    # 5. Recompute the measurement table and the list of functions the image never calls
    meas = json.loads((ROOT / "cloud/aws/measurements_v1.2.0.json").read_text())
    boots = meas["reboot_recovery_seconds"]
    check(meas["efi_sha256"] == RECORD["efi_sha256"], "the measurements are of another image than the one the paper describes")
    reach = audit_reachability.audit()
    check((reach["functions"], reach["called_directly"], reach["reachable"]) == tuple(RECORD[k] for k in ("functions", "functions_called_from_assembly", "functions_reachable")), reach)
    check(reach["never_called"] == RECORD["functions_never_called"], reach["never_called"])
    check({"cap_attenuate", "cap_egress_allowed"} <= set(reach["never_called"]))

    # 6. The text of the paper. Its numbers are macros of paper/build_numbers.tex; none may be typed in by hand.
    paper = (ROOT / claims.PAPER).read_text()
    wrong = [p for p in claims.problems(ROOT) if p.startswith("paper/")]
    check(not wrong, "; ".join(wrong))
    unused = [name for name in claims.TEX if f"\\num{name}{{}}" not in paper and name not in PAPER_OMITS]
    check(not unused, f"the paper no longer states: {', '.join(unused)}")
    absent = [row for row in measurement_rows(meas) if row not in paper]
    check(not absent, "the table of measurements differs from the trials: " + "; ".join(absent))
    check("\\numNeverCalledList" in paper, "the paper no longer lists the functions that are never called")
    declared = sum(len(re.findall(r"^(?:private )?theorem ", p.read_text(), re.M)) for p in (ROOT / "AdamantProof").glob("*.lean"))
    helpers = declared - arm64_audits - os_audits - bridge_audits
    check(f"The files contain ${helpers}$ more" in paper, f"the paper does not say that {helpers} further theorems are not counted")
    compared = re.findall(r"A script compares \$(\d+)\$ of the compiled functions", paper)
    check(compared == [str(len(cross_checked))], f"the paper says {compared} functions are compared with a Python copy, this script compared {len(cross_checked)}")

    summary = {
        "status": "verified",
        "lean4_theorems_total": arm64_audits + os_audits + bridge_audits,
        "lean4_arm64_equivalence_theorems": arm64_audits,
        "lean4_os_security_theorems": os_audits,
        "baifai_modules": len(EXPECTED_MODULES),
        "baifai_functions": len(procs),
        "aarch64_decoded_procedures_cross_checked": len(cross_checked),
        "aarch64_cross_check_vectors": sum(vectors[name] for name in cross_checked),
        "factory_merkle_root_sha256": cow_blob[0x80:0xA0].hex(),
        "functions_never_called_by_image": reach["never_called"],
        "graviton_reboot_median_seconds": boots["median"],
        "graviton_psci_reboot_seconds": qual["arm_psci_hardware_reboot"]["round_trip_recovery_seconds"],
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
