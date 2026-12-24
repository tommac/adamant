"""Where two areas meet: storage state in the answers of the control plane, certificates and commits, removed options."""
from __future__ import annotations

import struct

from harness import *
import cow_format as cf

OWNER = "owner-token-for-the-suites-0001"
LIVE, STAGE = EQU["WS_LIVE_COW_OFF"], EQU["WS_STAGE_COW_OFF"]


def status(m: Machine) -> dict:
    r = m.mcp("status", {"full": True})                 # public: an operator without a credential has to see why there is none
    check(not r.error, f"status: {r}")
    return r.data


def owned(**kw) -> Machine:
    m = Machine(**kw)
    m.claim(OWNER)
    return m


def test_m15_every_answer_says_whether_the_commit_is_durable():
    for nvram, durable, where in ((True, True, "disk"), (None, False, "memory")):
        m = owned(nvram=nvram)
        s = status(m)
        check((s["durable"], s["storage"], s["storage_reason"], s["rollback_floor_pending"]) == (durable, where, 0, False), f"status: {s}")
        for tool, args in (("put_file", {"path": "/a.html", "content": "x"}), ("kv_put", {"key": "a", "value": "1"}),
                           ("service_deploy", {"route": "/api/n", "handler_op": 1, "module_sha256": m.handler_digest(1)})):
            writes = len([1 for op, _, _ in m.sim.nvme_log if op == 1])
            r = m.mcp(tool, args, token=OWNER)
            check(r.data["committed"] is False and r.data["durable"] is False, f"{tool} without a commit: {r}")
            check(len([1 for op, _, _ in m.sim.nvme_log if op == 1]) == writes, f"{tool} without a commit wrote to the disk")
            r = m.mcp(tool, {**args, "commit": True}, token=OWNER)
            check(r.data["committed"] is True and r.data["durable"] is durable, f"{tool} with a commit, storage {where}: {r}")
            check((len([1 for op, _, _ in m.sim.nvme_log if op == 1]) > writes) is durable, f"{tool}: {where}, but the disk says otherwise")
        r = m.mcp("commit", token=OWNER)
        check(r.data["durable"] is durable, f"commit: {r}")
        st, _, body = m.http("POST", "/_adamant/commit", {}, token=OWNER)
        check(st == 200 and json.loads(body)["durable"] is durable, f"REST commit: {st} {body[:200]!r}")


def test_c01_a_refused_volume_is_reported_and_leaves_no_way_in():
    m = owned()
    check(not m.mcp("commit", token=OWNER).error, "commit")
    lba = cf.BANK_LBA[max((cf.BANK_RING_A, cf.BANK_RING_B), key=lambda b: struct.unpack_from("<Q", m.disk, cf.BANK_LBA[b] * 512 + 0x18)[0])]
    m.disk[lba * 512 + 0x80] ^= 1
    m.reboot()
    s = status(m)
    check(s["storage"] == "rejected" and s["storage_reason"] != 0 and s["durable"] is False, f"status hides it: {s}")
    check(m.bootstrap_token() is None and m.state("ST_AUTH_MODE") == 0 and not any(m.state_bytes("ST_ROOT_VERIFIER", 32)), "a refused volume opens the machine to whoever reads the console")
    for token in (OWNER, "A" * 43, ""):
        check(m.http("POST", "/_adamant/commit", {}, token=token)[0] in (401, 403, 429), f"token {token!r} works on a refused volume")


def test_h01_disk_enc_is_refused_not_ignored():
    m = owned()
    before = m.digest()
    for value in (True, False, 1, None):
        for body in ({"disk_enc": value}, {"disk_enc": value, "cache_mode": 2, "commit": True}):
            r = m.mcp("configure", body, token=OWNER)
            check(r.error and r.status == 400 and r.data["argument"] == "disk_enc", f"{body}: {r}")
            st, _, text = m.http("POST", "/_adamant/config", body, token=OWNER)
            check(st == 400 and json.loads(text) == r.data, f"REST {body}: {st} {text}")
    check(m.digest() == before, "a refused request changed something")
    check(not m.mcp("configure", {"cache_mode": 2}, token=OWNER).error, "the same request without disk_enc")


def test_m16_a_certificate_reaches_the_volume_only_with_a_commit():
    from cryptolib import leaf, spki
    m = owned()
    key = spki(m.state_bytes("ST_TLS_P256_PUB", 65))
    der = leaf(key)
    chain = len(der).to_bytes(3, "big") + der + b"\0\0"
    part = lambda bank: m.workspace(bank + EQU["COW_TLS_OFF"], 0x1010)  # noqa: E731
    live = part(LIVE)
    r = m.mcp("tls_cert", {"cert_list_hex": chain.hex(), "cert_count": 1}, token=OWNER)
    check(not r.error and r.data["committed"] is False and r.data["durable"] is False, f"{r}")
    check(part(LIVE) == live, "the committed volume was changed without a commit")
    check(m.state_bytes("ST_TLS_CERT_LIST", len(chain)) == chain and status(m)["staged_dirty"] is True, "the new certificate is not in force, or not shown as uncommitted")
    m.sim.nvme_io_fault = lambda op, lba, n: 0x281 if op == 1 else 0
    r = m.mcp("commit", token=OWNER)
    check(r.error and r.status == 507 and part(LIVE) == live, f"a failed commit: {r}")
    m.sim.nvme_io_fault = None
    check(not m.mcp("commit", token=OWNER).error and chain in part(LIVE), "the commit does not hold the certificate")
    m.reboot()
    check(m.state("ST_TLS_CERT_CUSTOM") == 1 and m.state_bytes("ST_TLS_CERT_LIST", len(chain)) == chain, "the certificate did not survive the reboot")


def test_m16_the_client_takes_its_acme_answer_back():
    """adamantctl acme-issue ends with two empty strings. It does not look at the answer, so the machine has to do it."""
    m = owned()
    asks = lambda: m.http("GET", "/.well-known/acme-challenge/tok", tls=False)
    for request in (lambda a: m.mcp("configure", a, token=OWNER).status, lambda a: m.http("POST", "/_adamant/config", a, token=OWNER)[0]):
        check(request({"acme_token": "tok", "acme_key_auth": "tok.key"}) == 200 and asks()[2] == b"tok.key", "the answer is not served")
        for half in ({"acme_token": ""}, {"acme_token": "", "acme_key_auth": "x"}, {"acme_token": "x", "acme_key_auth": ""}):
            check(request(half) == 422 and asks()[2] == b"tok.key", f"{half} was taken")
        check(request({"acme_token": "", "acme_key_auth": ""}) == 200, "the answer cannot be taken back")
        check(asks()[0] == 404 and m.http("GET", "/.well-known/acme-challenge/", tls=False)[0] == 404, "it is still served")


def test_m17_versions_go_on_after_a_rollback():
    m = owned()
    put = lambda v: m.mcp("kv_put", {"key": "n", "value": v}, token=OWNER).data["version"]  # noqa: E731
    seen = [put("a")]
    check(not m.mcp("commit", token=OWNER).error, "commit")
    for undo in (lambda: m.mcp("rollback", token=OWNER), lambda: m.http("POST", "/_adamant/rollback", {}, token=OWNER)):
        seen.append(put("b"))
        undo()
        seen.append(put("c"))
    check(len(set(seen)) == len(seen) and seen == sorted(seen), f"a version was issued twice: {seen}")


def test_c01_a_snapshot_is_shown_only_when_it_verifies():
    m = owned()
    m.mcp("put_file", {"path": "/s.txt", "content": "from the snapshot", "commit": True}, token=OWNER)
    check(not m.mcp("snapshot_create", token=OWNER).error, "snapshot")
    look = lambda: m.mcp("ns_walk", {"path": "/dump/0/web/s.txt"}, token=OWNER)  # noqa: E731
    r = look()
    check(not r.error and "from the snapshot" in str(r.doc), f"/dump: {r}")
    at = cf.BANK_LBA[cf.BANK_SNAP0] * 512
    i = m.disk.index(b"from the snapshot", at)
    m.disk[i] ^= 1
    m.reboot()                          # nothing of it is in memory any more
    r = look()
    check(r.error and r.status == 404 and "rom the snapshot" not in str(r.doc), f"a damaged snapshot was shown: {r}")
