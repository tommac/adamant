"""Failed commits, audit records and signatures (H-07, H-09, L-04)."""
from __future__ import annotations

import struct

from harness import *
from sim import verify_ed25519_openssl
from test_authz_matrix import ALL_NS, ALL_RIGHTS, SPEC, Op, forge, part, prepare, word

WRITE_FAILS = lambda opcode, slba, blocks: 0x0281 if opcode == 1 else 0


def entries(m: Machine) -> list[dict]:
    """The audit log as the owner reads it. Reading it records nothing."""
    r = m.mcp("audit_logs", token=m.token)
    check(not r.error, f"audit_logs: {r}")
    return r.data["entries"]


def last(m: Machine) -> dict:
    return max(entries(m), key=lambda e: e["seq"])


# --- H-09: a commit that fails
COMMITTING = {
    "mcp put_file": lambda m: m.mcp("put_file", {"path": "/c.txt", "content": "c", "commit": True}, token=m.token).status,
    "mcp delete_file": lambda m: m.mcp("delete_file", {"path": "/404.html", "commit": True}, token=m.token).status,
    "mcp configure": lambda m: m.mcp("configure", {"cache_mode": 2, "commit": True}, token=m.token).status,
    "mcp commit": lambda m: m.mcp("commit", token=m.token).status,
    "mcp snapshot_create": lambda m: m.mcp("snapshot_create", token=m.token).status,
    "mcp snapshot_restore": lambda m: m.mcp("snapshot_restore", {"slot": 0}, token=m.token).status,
    "mcp kv_put": lambda m: m.mcp("kv_put", {"key": "c", "value": "1", "commit": True}, token=m.token).status,
    "mcp deploy": lambda m: m.deploy("/api/c", 3, commit=True).status,
    "mcp firewall_rule": lambda m: m.mcp("firewall_rule", {"syn_burst_cap": 200, "commit": True}, token=m.token).status,
    "mcp tls_cert": lambda m: m.mcp("tls_cert", {"cert_list_hex": m.cert, "cert_count": 1, "commit": True}, token=m.token).status,
    "mcp power": lambda m: m.mcp("system_power", {"action": "reboot"}, token=m.token).status,
    "rest commit": lambda m: m.http("POST", "/_adamant/commit", {}, token=m.token)[0],
    "rest config": lambda m: m.http("POST", "/_adamant/config", {"cache_mode": 1, "commit": True}, token=m.token)[0],
    "rest power": lambda m: m.http("POST", "/_adamant/power", {"action": "shutdown"}, token=m.token)[0],
    "acp kv_put": lambda m: m.acp(3, flags=1, arg0=1, payload=b"c1", token=m.token)[0],
    "acp commit": lambda m: m.acp(6, token=m.token)[0],
}


def test_h09_a_failed_commit_is_an_error_everywhere():
    m = prepare()
    disk, commits = bytes(m.disk), m.state("ST_NVME_COMMITS", 8)
    bad = []
    for name, call in COMMITTING.items():
        m.sim.nvme_io_fault = WRITE_FAILS
        st = call(m)
        m.sim.nvme_io_fault = None
        if st not in (503, 507):
            bad.append(f"{name}: {st}")
        if m.state("ST_NVME_COMMITS", 8) != commits:
            bad.append(f"{name}: counted as a commit")
            commits = m.state("ST_NVME_COMMITS", 8)
        check(not m.sim.psci_calls and m.state("ST_PENDING_POWER_OP") == 0, f"{name}: the machine goes down although nothing was stored")
        if last(m)["status"] not in (503, 507):
            bad.append(f"{name}: the log ends with {last(m)}")
    check(not bad, "answers to a commit that failed:\n" + "\n".join(bad))
    check(bytes(m.disk) == disk, "something was written")
    check(m.http("GET", "/_adamant/status", token=m.token)[0] == 200, "the machine no longer answers")
    st = COMMITTING["mcp commit"](m)
    check(st == 200, f"once the device works again a commit succeeds: {st}")
    m.reboot()
    check(m.http("GET", "/_adamant/status", token=m.token)[0] == 200, "the owner token after the reboot")


def test_h09_what_was_not_asked_for_is_not_committed():
    """No tool, opcode or route commits on its own: only the commit operations and an explicit flag do."""
    m = prepare()
    commits = lambda: m.state("ST_NVME_COMMITS", 8)
    may = {"mcp commit", "mcp commit other", "rest commit other", "mcp snapshot_create", "mcp snapshot_restore", "rest commit", "acp commit"}
    for op in SPEC:
        if op.last or op.owner or 32 in op.rows or op.name in may:
            continue
        before = commits()
        st = op.call(m, token=m.token)
        check(st in op.ok, f"{op.name}: {st}")
        check(commits() == before, f"{op.name} committed")
    m.mcp("rollback", token=m.token)
    before = commits()
    for op in part("mcp") + part("rest") + part("acp"):
        if 32 in op.rows and not op.last:
            st = op.call(m, token=m.token)
            check(st in op.ok and commits() == before + 1, f"{op.name}: {st}, {commits() - before} commits")
            before = commits()


def test_h09_power_waits_for_the_commit():
    m = prepare()
    check(not m.mcp("kv_put", {"key": "p", "value": "7"}, token=m.token).error, "staging")
    st = m.mcp("system_power", {"action": "reboot"}, token=m.token).status
    m.sim.step_os(30_000_000)
    check(st == 200 and m.sim.psci_calls, f"the reboot: {st} {m.sim.psci_calls}")
    m.reboot()
    check(m.mcp("kv_get", {"key": "p"}, token=m.token).data.get("value") == "7", "what was staged before the reboot was lost")


def test_h09_snapshots_and_records_report_what_happened():
    m = prepare()
    for slot, want in ((7, 404), (8, 400), (-1, 400), ("0", 400), (0.0, 400), (None, 400)):
        r = m.mcp("snapshot_restore", {"slot": slot}, token=m.token)
        check(r.error and r.status == want, f"restoring slot {slot!r}: {r}")
    check(m.mcp("snapshot_restore", {}, token=m.token).status == 400, "restoring without a slot")
    while (r := m.mcp("snapshot_create", token=m.token)).error is False:
        check(r.data["slot"] < 8, f"{r}")
    check(r.status in (503, 507), f"a ninth snapshot: {r}")
    for args, want in (({"key": "k", "value": "x", "cas_mode": 1, "expected_version": 99}, 409), ({"key": "k", "value": "x", "cas_mode": 2}, 409), ({"key": "k", "value": "x", "cas_mode": 3}, 400),
                       ({"key": "k", "value": "x", "cas_mode": 1, "expected_version": 1 << 32}, 400), ({"key": "", "value": "x"}, 400), ({"key": "k" * 65, "value": "x"}, 400), ({"key": "k", "value": 5}, 400)):
        r = m.mcp("kv_put", args, token=m.token)
        check(r.error and r.status in (want, 400), f"kv_put {args}: {r}")
    check(m.mcp("kv_get", {"key": "k"}, token=m.token).data["value"] == "41", "the record changed")


# --- L-04: who did it
def test_l04_every_change_names_its_actor():
    m = prepare()
    seen_requests = set()
    for op in SPEC:
        flags = P_audit(op)
        if op.last or not flags:
            continue
        m.mcp("rollback", token=m.token)
        ns = op.ns or (op.any_ns & -op.any_ns)
        m.mcp("commit", token=m.token)
        cap = forge(m, word(op.rights, ns))
        who, before = int(cap[20:28], 16), last(m)["seq"]
        st = op.call(m, token=cap)
        new = [e for e in entries(m) if e["seq"] > before]
        check(st in op.ok and new, f"{op.name}: {st}, recorded {new}")
        check(all(e["principal"] == who for e in new), f"{op.name} by {who} was recorded as {new}")
        requests = {e["request"] for e in new}
        check(len(requests) == 1 and not requests & seen_requests, f"{op.name}: request ids {requests}")
        seen_requests |= requests
    check(m.http("POST", "/_adamant/config", {"cache_mode": 1}, token=m.token)[0] == 200 and last(m)["principal"] == 1, "the owner is principal 1")


def P_audit(op: Op) -> bool:
    from policy import Policy

    p = Policy()
    return any(p.authz_audited(p.authz_row(r)) for r in op.rows) and not op.name.startswith("call") and op.name not in QUESTIONS


# Allowed by the row of the changes, but these only read, so an accepted one leaves nothing in the log
QUESTIONS = {"mcp node nodes", "mcp node work", "mcp node outbox"}


def refusals(m) -> dict:
    log = m.mcp("audit_logs", token=m.token).data
    return {**log, "refusals": log["refusals"]["entries"]}


def test_l04_every_refused_change_names_its_actor():
    m = prepare()
    cap, n = forge(m, word(0, ALL_NS)), 0
    who = int(cap[20:28], 16)
    for op in SPEC:
        if not P_audit(op) or op.owner:
            continue
        before = refusals(m)
        st = op.call(m, token=cap)
        after = refusals(m)
        new = [e for e in after["refusals"] if e["seq"] > max((x["seq"] for x in before["refusals"]), default=0)]
        check(st == 403 and [(e["status"], e["principal"]) for e in new] == [(403, who)], f"{op.name}: {st}, recorded {new}")
        check(after["entries"] == before["entries"], f"{op.name}: a refusal reached the ring of changes")
        n += 1
    check(n > 30, f"only {n} operations")
    check(m.mcp("put_file", {"path": "/x", "content": "x"}).status == 401, "an anonymous change")
    new = max(refusals(m)["refusals"], key=lambda e: e["seq"])
    check((new["principal"], new["status"]) == (0, 401), f"recorded as {new}")


def test_l04_a_refused_power_request_is_recorded():
    m = prepare()
    for args in ({"action": "explode"}, {}, {"action": 1}, {"action": "reboot", "commit": "maybe"}, {"action": "reboot", "sig_valid": True}):
        for name, call in (("mcp", lambda: m.mcp("system_power", args, token=m.token).status), ("rest", lambda: m.http("POST", "/_adamant/power", args, token=m.token)[0])):
            if name == "mcp" and args.get("commit") == "maybe":
                continue                    # refused for every tool alike, before one is called
            before = last(m)["seq"]
            st, new = call(), last(m)
            check(st == 400 and new["seq"] == before + 1 and new["status"] == 400 and "power" in json.dumps(new), f"{name} {args}: {st}, the log ends with {new}")
            check(m.state("ST_PENDING_POWER_OP") == 0 and not m.sim.psci_calls, f"{name} {args}: the machine goes down")


def test_l04_refusals_cannot_push_out_the_log():
    m = prepare()
    check(not m.mcp("put_file", {"path": "/evidence.txt", "content": "x"}, token=m.token).error, "the change to be remembered")
    before = refusals(m)
    first = max((e["seq"] for e in before["refusals"]), default=0)
    for _ in range(100):
        check(m.mcp("put_file", {"path": "/x", "content": "x"}).status == 401, "an anonymous change")
    log = refusals(m)
    check(log["entries"] == before["entries"], "refusals changed the record of the changes")
    check(sorted(e["seq"] for e in log["refusals"]) == list(range(first + 85, first + 101)), "not the sixteen newest refusals")
    check(log["denials_not_recorded"] == 0, "every refusal is recorded")


def test_l04_slow_refusals_cannot_push_out_the_log():
    """One anonymous change every nine seconds for ten minutes, too slow for any limit on their rate. Release 1.2.1 counted those that found no room; now each has one."""
    m = prepare()
    check(not m.mcp("put_file", {"path": "/evidence.txt", "content": "x"}, token=m.token).error, "the change to be remembered")
    before, hz = refusals(m), m.state("ST_TIMER_HZ", 8)
    kept, first = [e for e in before["entries"] if e["status"] < 400], max((e["seq"] for e in before["refusals"]), default=0)
    check(any("/evidence.txt" in e["event"] for e in kept), f"the change is not in the log: {kept}")
    for _ in range(70):
        check(m.mcp("put_file", {"path": "/x", "content": "x"}).status == 401, "an anonymous change")
        m.poke_state("ST_BOOT_TICKS", struct.pack("<Q", (m.state("ST_BOOT_TICKS", 8) - 9 * hz) & (1 << 64) - 1))
    log = refusals(m)
    check([e for e in log["entries"] if e["status"] < 400] == kept, "slow refusals pushed out the record of a change")
    check([(e["seq"], e["status"]) for e in sorted(log["refusals"], key=lambda e: e["seq"])] == [(n, 401) for n in range(first + 55, first + 71)] and log["denials_not_recorded"] == 0,
          f"recorded or counted wrongly: {log['refusals']}, {log['denials_not_recorded']}")
    for i in range(64):
        check(not m.mcp("kv_put", {"key": "k", "value": str(i)}, token=m.token).error, "kv_put")
    check(m.mcp("put_file", {"path": "/x", "content": "x"}).status == 401 and max(e["seq"] for e in refusals(m)["refusals"]) == first + 71, "refusals are not recorded any more once changes have replaced the old ones")


def test_l04_a_restore_keeps_the_whole_story():
    """Change, snapshot, delete, restore, power cut: no record is missing, the restore's own included."""
    m = Machine()
    m.claim()
    for tool, args in (("put_file", {"path": "/a.html", "content": "one", "commit": True}), ("snapshot_create", {}), ("delete_file", {"path": "/a.html", "commit": True}),
                       ("kv_put", {"key": "k", "value": "v"}), ("snapshot_restore", {"slot": 0}), ("get_file", {"path": "/a.html"})):
        check(not m.mcp(tool, args, token=m.token).error, tool)
    for when in ("after the restore", "after a power cut"):
        log = m.mcp("audit_logs", token=m.token).data
        es = sorted(log["entries"], key=lambda e: e["seq"])
        check([e["seq"] for e in es] == list(range(1, log["total_entries"] + 1)), f"{when}: {[e['seq'] for e in es]} of {log['total_entries']}")
        check([e["event"] for e in es if e["event"][4:].startswith(("adamant_delete_file", "adamant_kv_put", "adamant_snapshot_restore"))][-3:] ==
              ["mcp:adamant_delete_file /web/a.html", "mcp:adamant_kv_put /kv/k", "mcp:adamant_snapshot_restore"], f"{when}: {[e['event'] for e in es]}")
        m.reboot()


# --- H-07: signatures
def test_h07_signatures_are_separated_from_tls():
    m = prepare()
    pub = bytes.fromhex(m.mcp("factotum", {"op": "pubkeys"}, token=m.token).data["ed25519_pub"])
    check(pub == m.state_bytes("ST_ATT_PUB", 32), "the published key is not the attestation key")
    check("ST_TLS_ED25519_PUB" not in EQU, "TLS has an Ed25519 key again: it must not be the attestation key")
    check(pub not in m.state_bytes("ST_TLS_P256_PUB", 65), "the attestation key is a TLS key")
    tls_input = "\x20" * 64 + "TLS 1.3, server CertificateVerify" + "\x01" + "h" * 32       # what a server signs in a handshake
    for sign in (lambda t: bytes.fromhex(m.mcp("factotum", {"op": "sign", "challenge": t}, token=m.token).data["signature"]),
                 lambda t: m.acp(5, payload=t.encode(), token=m.token)[4]):
        for text in (tls_input, "x", "y" * 512):
            sig = sign(text)
            check(len(sig) == 64, f"no signature over {len(text)} bytes")
            bound = b"ADAMANT-ATTEST-v1\0" + struct.pack("<I", len(text)) + text.encode()
            check(verify_ed25519_openssl(pub, bound, sig), "the signature is not over the prefixed message")
            check(not verify_ed25519_openssl(pub, text.encode(), sig), "the signature is valid for the bare message")
    for text in ("", "z" * 513):
        check(m.mcp("factotum", {"op": "sign", "challenge": text}, token=m.token).status == 400, f"{len(text)} bytes over MCP")
        check(m.acp(5, payload=text.encode(), token=m.token)[0] == 400, f"{len(text)} bytes over ACP")
    for op in ("sign_ed25519", "raw_sign", "SIGN", "", "export"):
        r = m.mcp("factotum", {"op": op, "challenge": "x"}, token=m.token)
        check(r.error and r.status == 400, f"op {op!r}: {r}")


def test_h07_the_tls_key_signs_only_certificate_requests():
    m = prepare()
    tls_input = b"\x20" * 64 + b"TLS 1.3, server CertificateVerify\0" + b"h" * 32
    good = bytes.fromhex(m.csr)
    check(not m.mcp("factotum", {"op": "sign_p256_csr", "data_hex": m.csr}, token=m.token).error, "the machine's own certificate request")
    for name, text in (("a CertificateVerify input", tls_input), ("any text", b"x" * 100), ("a request with a byte behind it", good + b"\0"), ("a request cut short", good[:-1]), ("nothing", b"")):
        r = m.mcp("factotum", {"op": "sign_p256_csr", "data_hex": text.hex()}, token=m.token)
        check(r.error and "signature_der" not in r.data, f"{name} was signed: {r}")


def test_h07_a_namespace_without_rights_signs_nothing():
    m = prepare()
    before = m.digest()
    for rights in (0, READ, WRITE, ALL_RIGHTS & ~SIGN):
        cap = forge(m, word(rights, NS_FACTOTUM))
        for name, st in (("mcp sign", m.mcp("factotum", {"op": "sign", "challenge": "x"}, token=cap).status),
                         ("mcp csr", m.mcp("factotum", {"op": "sign_p256_csr", "data_hex": m.csr}, token=cap).status),
                         ("mcp sign_p256", m.mcp("factotum", {"op": "sign_p256", "data_hex": m.csr}, token=cap).status),
                         ("acp header", m.acp(5, payload=b"x", token=cap)[0]), ("acp frame", m.acp(5, payload=b"x", seal=cap)[0])):
            check(st == 403, f"{name} with rights {rights}: {st}")
    check(m.mcp("factotum", {"op": "pubkeys"}, token=forge(m, word(0, NS_FACTOTUM))).status == 403, "public keys with no right at all")
    check(m.digest() == before, "something changed")


# --- ACP frames
def test_m04_acp_frames_are_exact():
    m = prepare()
    before = m.digest()
    cap = m.seal(NS_KV, READ | WRITE)
    base = lambda **kw: struct.pack("<QIIQQQQQQ", *({"magic": ACP_MAGIC, "op": 2, "flags": 0, "word": 0, "ext": 0, "a0": 0, "a1": 0, "z": 0, "plen": 1} | kw).values())
    post = lambda frame, token=None: m.http("POST", "/_acp", frame, token)[0]
    for name, frame, want in (
        ("no frame", b"", 400), ("a short frame", base()[:40], 400), ("another magic", base(magic=1) + b"k", 400), ("opcode 0", base(op=0) + b"k", 400), ("opcode 7", base(op=7) + b"k", 400),
        ("a missing payload", base(), 400), ("a longer payload", base() + b"kk", 400), ("a length of 2^32 + 1", base(plen=(1 << 32) + 1) + b"k", 413), ("a length of 2^63", base(plen=1 << 63) + b"k", 413),
        ("a length of 16385", base(plen=16385) + b"k" * 16385, 413), ("a seal without its tag", base(word=1) + b"k", 400), ("unknown put flags", base(op=3, flags=8, a0=1, plen=2) + b"kv", 400),
        ("cas mode 3", base(op=3, flags=6, a0=1, plen=2) + b"kv", 400), ("a key longer than the payload", base(op=3, a0=3, plen=2) + b"kv", 400), ("a version above 32 bits", base(op=3, a0=1, a1=1 << 32, plen=2) + b"kv", 400),
        ("rcpu 0", base(op=4, a0=0, plen=0), 400), ("rcpu 8", base(op=4, a0=8, plen=0), 400), ("rcpu 2^32 + 1", base(op=4, a0=(1 << 32) + 1, plen=0), 400), ("rcpu with half a value", base(op=4, a0=1, plen=4) + b"abcd", 400),
    ):
        st = post(frame, m.token)
        check(st == want, f"{name}: {st}, expected {want}")
        check(m.digest() == before, f"{name} changed something")
    check(m.acp(2, payload=b"k", seal=cap)[4] == b"41", "a seal inside the frame")
    check(m.acp(2, payload=b"k", token=m.token, seal=cap)[0] == 400, "two credentials in one request")
    check(m.acp(1)[0] == 200, "STATE_VEC is public over TLS")
    check(m.acp(1, tls=False)[0] == 403, "nothing under /_acp on port 80")


# --- MCP requests
def test_m14_only_the_right_object_is_read():
    """A member of another object, a second member of the same name or a string that looks like one changes nothing."""
    m = prepare()
    before = m.digest()
    call = lambda params, extra="": m.http("POST", "/mcp", ('{"jsonrpc":"2.0","id":1,"method":"tools/call","params":' + params + extra + "}").encode(), m.token)
    put = '"name":"adamant_put_file","arguments":'
    for params in ('{' + put + '{"path":"/z.txt"},"content":"x"}', '{' + put + '{"path":"/z.txt","x":{"content":"x"}}}', '{' + put + '{"path":"/z.txt","content":"a","content":"b"}}',
                   '{' + put + '{"path":"/z.txt","a":"\\"content\\":\\"x\\""}}', '{' + put + '[]}', '{' + put + '"{}"}', '{"arguments":{"name":"adamant_put_file","path":"/z.txt","content":"x"}}', "[]", '"x"', "null"):
        st, _, body = call(params)
        check((st == 400 or b'"isError":true' in body or b'"error"' in body) and m.digest() == before, f"{params}: {st} {body[:120]!r}")
    st, _, body = m.http("POST", "/mcp", b'{"jsonrpc":"2.0","id":1,"method":"tools/call","name":"adamant_commit","params":{"name":"adamant_kv_scan","arguments":{}}}', m.token)
    check(st == 200 and b"tuples" in body and m.digest() == before, f"the outer name was used: {body[:100]!r}")
    for name in ("put_file", "adamant_", "adamant_put_filex", "adamant_put_file ", "ADAMANT_PUT_FILE", "x_adamant_put_file", ""):
        st, _, body = call('{"name":"%s","arguments":{"path":"/z.txt","content":"x"}}' % name)
        check(m.digest() == before, f"{name!r} is taken for a tool that writes: {st} {body[:100]!r}")


def test_r3_results_of_services_are_uncommitted_and_block_nobody():
    """Anyone may call a public service, so what it stores must neither pass as committed nor stop a commit elsewhere."""
    m = Machine()
    m.claim()
    m.deploy("/api/count", 2, public=True, kv_key="hits", kv_read=True, kv_write=True)
    m.mcp("commit", token=m.token)
    web, kv, kvr = m.seal(NS_WEB, WRITE | COMMIT), m.seal(NS_KV, COMMIT), m.seal(NS_KV, READ)
    dirty = lambda: (m.state("SVP_DIRTY") & 0xFF, m.mcp("status").data["staged_dirty"])  # noqa: E731
    check(dirty() == (0, False), f"after a commit: {dirty()}")
    check(m.http("GET", "/api/count")[0] == 200 and dirty() == (0, True), f"after a call: {dirty()}")
    check(not m.mcp("rollback", token=web).error and dirty() == (0, True), "a rollback keeps the record and calls it committed")
    check(m.mcp("kv_get", {"key": "hits"}, token=m.token).data["value"] == "1", "the record")
    check(not m.mcp("commit", token=web).error and dirty() == (0, False), "a seal for /web may commit")
    m.http("GET", "/api/count")
    m.mcp("kv_put", {"key": "x", "value": "1"}, token=m.token)
    for seal in (web, kv):
        check(not m.mcp("commit", token=seal).error and m.mcp("kv_get", {"key": "x"}, token=kvr).data["found"] is False, "a commit elsewhere published the draft of a caller")
    m.reboot()
    check(m.mcp("kv_get", {"key": "hits"}, token=m.token).data["value"] == "2", "the committed record is lost")
    check(m.mcp("kv_get", {"key": "x"}, token=m.token).data["found"] is False, "a draft outlived the restart")


def test_r6_a_restart_without_a_commit_is_a_rollback():
    """A record that somebody has not committed is their draft, and a restart would drop it: whoever restarts has to say so and may do it only with COMMIT and ADMIN."""
    for commit in (False, True):
        m = Machine()
        m.claim()
        power, both = m.seal(NS_SYS, UPGRADE), m.seal(NS_SYS | NS_KV | NS_WEB, UPGRADE | COMMIT | ADMIN)
        m.mcp("kv_put", {"key": "draft", "value": "x"}, token=m.token)
        for token in (power, m.seal(NS_SYS, UPGRADE | COMMIT), m.seal(NS_SYS | NS_KV, UPGRADE | COMMIT), both):
            for drop in (False, True):
                if drop and token is both:
                    continue
                args = {"action": "reboot", "commit": commit, **({"discard_drafts": True} if drop else {})}
                want = (403, 404) if drop or commit and token is power else (409,)         # 404: the seal has no part in /web or /kv
                got = m.mcp("system_power", args, token=token).status, m.http("POST", "/_adamant/power", args, token=token)[0]
                check(got[0] in want and got[1] == got[0], f"commit={commit}, discard={drop}: {got} instead of {want}: dropped the changes of others")
        m.sim.step_os(2_000_000)
        check(not m.sim.psci_calls, "it went down")
        check(m.mcp("kv_get", {"key": "draft"}, token=m.token).data["value"] == "x", "the draft is gone")
        check(not m.mcp("system_power", {"action": "reboot", "commit": commit, "discard_drafts": True}, token=both).error, "a seal that covers the change")
    m = Machine()
    m.claim()
    m.mcp("commit", token=m.token)
    check(not m.mcp("system_power", {"action": "reboot", "commit": False}, token=m.seal(NS_SYS, UPGRADE)).error, "nothing is lost: UPGRADE is enough")


def test_r5_every_way_to_store_a_record_takes_text_only():
    m = Machine()
    m.claim()
    for payload, klen in ((b"a\xff", 1), (b"a\xc3", 1), (b"a\xed\xa0\x80", 1), (b"\xffv", 1), (b"a\xc3\xa9", 2)):
        check(m.acp(3, arg0=klen, payload=payload, token=m.token)[0] == 400, f"{payload} with a key of {klen} bytes was stored")
    for value in (b"\xff", b"\xc3", b"\xed\xa0\x80", b"cut \xf0\x9f\x99", b"\xc0\x80"):
        check(m.http("PUT", "/_adamant/kv/r", value, m.token)[0] == 400, f"REST: {value} was stored")
    check(m.acp(3, arg0=1, payload="a\u00e9\U0001f642".encode(), token=m.token)[0] in (200, 201), "UTF-8 was refused")
    r = m.mcp("kv_scan", {"prefix": ""}, token=m.token)
    check([t["value"] for t in r.data["tuples"]] == ["\u00e9\U0001f642"], f"scan: {r}")
    for value in (b"", "\u00e9\U0001f642 \"q\" \\ \n".encode()):
        check(m.http("PUT", "/_adamant/kv/r", value, m.token)[0] in (200, 201), f"REST: {value} was refused")
        st, _, body = m.http("GET", "/_adamant/kv/r", token=m.token)
        check(st == 200 and json.loads(body)["value"].encode() == value, f"REST: {body}")


def test_r5_a_binary_file_is_not_shown_as_text():
    m = Machine()
    m.claim()
    text = "tab\t, line\r\n, \"quoted\" \\ \u00e9 \U0001f642 \x7f"
    for name, data, ok in (("t.txt", text.encode(), True), ("nul.bin", b"a\0b", False), ("esc.bin", b"\x1b[0m", False), ("ff.bin", b"\xff", False), ("cut.bin", b"\xf0\x9f\x99", False), ("none.txt", b"", True)):
        check(m.http("PUT", f"/_adamant/site/{name}", data, m.token)[0] in (200, 201), f"put {name}")
        staged = m.mcp("get_file", {"path": f"/{name}", "source": "staged"}, token=m.token)
        m.mcp("commit", token=m.token)
        for r in (staged, m.mcp("get_file", {"path": f"/{name}"}, token=m.token), m.mcp("ns_walk", {"path": f"/web/{name}"}, token=m.token)):
            check(r.data["content"] == data.decode() if ok else r.status == 415, f"{name}: {r}")
        check(m.http("GET", f"/{name}")[2] == data, f"GET {name}")
