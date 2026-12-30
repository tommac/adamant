"""Bootstrap token, owner token and capability seals (H-03, H-05, M-07, M-08, M-10, L-03)."""
from __future__ import annotations

import hashlib
import hmac
import importlib.util
import random
import re
import struct

from harness import *
import sim as sim_module
from test_authz_matrix import SPEC, forge, part, prepare, word

OWNER = "owner-token-for-the-suites-0001"
OTHER = "another-owner-token-for-the-suites-2"
WRITE_FAILS = lambda opcode, slba, blocks: 0x0281 if opcode == 1 else 0


def works(m: Machine, token: str | None) -> int:
    return m.http("GET", "/_adamant/status", token=token)[0]


def forget_failures(m: Machine) -> None:
    """Let the time pass that a peer needs before it may try credentials again."""
    ticks, hz = m.state("ST_BOOT_TICKS", 8), m.state("ST_TIMER_HZ", 8)
    m.poke_state("ST_BOOT_TICKS", struct.pack("<q", (ticks - 120 * hz + (1 << 63)) % (1 << 64) - (1 << 63)))


# --- H-03: what authenticates, and what never does
def test_h03_the_instance_id_and_user_data_are_no_credentials():
    planted = "ADAMANT_TOKEN=user-data-token-0123456789\nBAIFAI_TOKEN=user-data-token-0123456789"
    m = Machine(user_data=planted.encode())
    names = (INSTANCE_ID, "user-data-token-0123456789", planted.split()[0], "0" * 32, "ami-id")
    for stage in ("before", "after"):
        for name in names:
            check(works(m, name) == 401, f"{name!r} authenticated {stage} the claim")
            check(m.mcp("list_files", token=name).status == 401, f"{name!r} listed files {stage} the claim")
            check(m.acp(6, token=name)[0] == 401, f"{name!r} committed over ACP {stage} the claim")
            forget_failures(m)
        if stage == "before":
            m.claim()
    m.reboot()
    for name in names:
        check(works(m, name) == 401, f"{name!r} authenticated after a reboot")
        forget_failures(m)
    check(works(m, OWNER) == 200, "the owner token was lost")


def test_h03_the_bootstrap_token_is_random_and_printed_with_the_key_hash():
    seen = set()
    for _ in range(3):
        m = Machine()
        lines = re.findall(r"\[BOOTSTRAP\] token=([A-Za-z0-9_-]{43}) spki-sha256=([0-9a-f]{64})\r?\n", m.uart)
        check(len(lines) == 1, f"bootstrap lines on the console: {lines}")
        token, spki = lines[0]
        seen.add(token)
        want = hashlib.sha256(m.state_bytes("ST_ROOT_VERIFIER", 32)).digest()
        check(m.state_bytes("ST_ROOT_VERIFIER", 32) == hashlib.sha256(b"ADAMANT-ROOT-v1\0" + token.encode()).digest(), "the verifier is not the hash of the token")
        check(want and token.encode() not in m.state_bytes("ST_SVC_PRIV", 256), "the token itself stayed in memory")
        check(len(spki) == 64 and spki != "0" * 64, "no key hash")
    check(len(seen) == 3, "two boots printed the same bootstrap token")


def test_h03_the_bootstrap_token_only_rotates():
    m = prepare_unclaimed()
    token, before = m.bootstrap_token(), m.digest()
    bad = []
    for op in SPEC:
        got = op.call(m, token=token)
        if got not in ((401, 404) if op.name.startswith("call") else (401,)) or m.digest() != before:      # no service is deployed yet
            bad.append(f"{op.name}: {got}, unchanged: {m.digest() == before}")
    check(not bad, "the bootstrap token did more than rotate:\n" + "\n".join(bad))
    st, _, body = m.http("GET", "/_adamant/health", token=token)
    check(st == 200 and INSTANCE_ID.encode() not in body, f"public health with the bootstrap token: {st}")
    for more in ({"cache_mode": 1}, {"csp_strict": False}, {"firewall_enabled": False}, {"acme_token": "a", "acme_key_auth": "a.b"}, {"unknown": 1}):
        st, _, body = m.rotate(OWNER, token, **more)
        check(st == (400 if "unknown" in more else 401) and m.digest() == before, f"rotation together with {more}: {st} {body[:120]!r}")
    check(not m.sim.psci_calls, "the bootstrap token reached the power interface")
    check(m.claim() and works(m, OWNER) == 200, "the claim no longer works")


def prepare_unclaimed() -> Machine:
    m = Machine()
    from test_authz_matrix import csr, own_certificate
    m.digests = m.mcp("status", {"full": True}).data["service_handlers"]
    m.cert, m.csr = own_certificate(m), csr(m)
    return m


def test_h03_the_bootstrap_token_works_once():
    m = Machine()
    first = m.bootstrap_token()
    m.claim()
    check(works(m, first) == 401, "the bootstrap token still authenticates after the claim")
    st, _, _ = m.rotate(OTHER, first)
    check(st == 401 and works(m, OWNER) == 200, f"the bootstrap token rotated a second time: {st}")
    m.reboot()
    check(m.bootstrap_token() is None, "a claimed machine printed another bootstrap token")
    check(works(m, OWNER) == 200 and works(m, first) == 401, "credentials after the reboot")


def test_h03_the_claim_may_say_commit_on_every_interface():
    """The refusal of the bootstrap token itself says "optionally commit"."""
    for commit in (True, False):
        for name in ("rest", "mcp"):
            m = Machine()
            args = {"rotate_token": OWNER, "rotate_token_confirm": OWNER, "commit": commit}
            first = m.bootstrap_token()
            st = m.http("POST", "/_adamant/config", args, token=first)[0] if name == "rest" else m.mcp("configure", args, token=first).status
            check(st == 200 and works(m, OWNER) == 200 and works(m, first) == 401, f"claim over {name} with commit={commit}: {st}")


def test_h03_a_failed_commit_leaves_the_bootstrap_token_in_force():
    m = Machine()
    first = m.bootstrap_token()
    for request in (lambda: m.rotate(OWNER, first)[0],
                    lambda: m.mcp("configure", {"rotate_token": OWNER, "rotate_token_confirm": OWNER}, token=first).status):
        m.sim.nvme_io_fault = WRITE_FAILS
        st = request()
        check(st in (503, 507), f"a rotation that could not be stored answered {st}")
        check(works(m, OWNER) == 401, "a token is in force that no disk knows")
        m.sim.nvme_io_fault = None
        check(m.state("ST_AUTH_MODE") == 1, "the bootstrap mode ended")
    m.reboot()
    check(m.bootstrap_token() not in (None, first), "after the reboot the machine should be unclaimed, with a new token")
    check(works(m, OWNER) == 401, "the unstored token works after a reboot")
    m.claim()
    m.reboot()
    check(works(m, OWNER) == 200, "the claim was not durable")


def test_h03_an_acknowledged_claim_survives_a_power_cut():
    m = Machine()
    first = m.bootstrap_token()
    m.claim()
    m.reboot(power_cut=True)
    check(works(m, OWNER) == 200 and works(m, first) == 401 and m.bootstrap_token() is None, "the acknowledged owner token was lost")


def test_h03_a_failed_owner_rotation_keeps_the_old_token():
    m = Machine()
    m.claim()
    m.sim.nvme_io_fault = WRITE_FAILS
    st = m.rotate(OTHER, OWNER)[0]
    check(st in (503, 507), f"a rotation that could not be stored answered {st}")
    m.sim.nvme_io_fault = None
    check(works(m, OWNER) == 200 and works(m, OTHER) == 401, "which token is in force after the failure")
    st = m.rotate(OTHER, OWNER)[0]
    check(st == 200 and works(m, OTHER) == 200 and works(m, OWNER) == 401, f"the second attempt: {st}")
    m.reboot()
    check(works(m, OTHER) == 200 and works(m, OWNER) == 401, "after the reboot")


def tries(m: Machine, n: int, attempt) -> tuple[list[int], int]:
    """The answers to n attempts, and how many attempts the bucket got back meanwhile (one every 4 seconds of uptime)."""
    start = m.sim.call("uptime_s")
    got = [attempt(i) for i in range(n)]
    return got, (m.sim.call("uptime_s") - start) // 4 + 1


def limited(result: tuple[list[int], int], n: int) -> bool:
    """Ten attempts are looked at, then only as many as were refilled; the last one of a fast series is not."""
    got, refilled = result
    return got[:10] == [401] * 10 and set(got) <= {401, 429} and got.count(401) <= 10 + refilled and (429 in got or refilled > n - 10)


def test_h03_failed_attempts_are_limited_per_peer():
    m = Machine()
    m.claim()
    got = tries(m, 14, lambda i: works(m, f"wrong-token-number-{i:04}"))
    check(limited(got, 14), f"answers to fourteen wrong tokens: {got}")
    check(works(m, OWNER) == 429, "a peer that has failed too often is still looked at")
    check(m.http("GET", "/")[0] == 200, "public pages are not limited")
    home = sim_module.CLIENT_IP
    try:
        sim_module.CLIENT_IP = home + 1
        check(works(m, OWNER) == 200, "another peer is locked out as well")
    finally:
        sim_module.CLIENT_IP = home
    forget_failures(m)
    check(works(m, OWNER) == 200, "the limit never ends")
    inline = "cap_" + "0" * 32 + "_" + "0" * 32
    got = tries(m, 12, lambda i: m.acp(1, seal=inline.replace("0", f"{i % 9 + 1}"))[0])
    check(limited(got, 12), f"seals inside ACP frames are not limited: {got}")


def test_h03_a_refused_seal_in_a_frame_is_recorded():
    m = Machine()
    m.claim()
    wrong = "cap_" + "1" * 32 + "_" + "1" * 32

    def logged() -> list:
        log = m.mcp("audit_logs", token=m.token).data
        return [e for e in log["entries"] + log.get("refusals", {}).get("entries", []) if "denied" in json.dumps(e)]    # the browser port lists refusals apart

    for op, args, recorded in ((3, (0, 1, 0, b"kvalue"), 1), (6, (), 1), (1, (), 0)):       # KV_PUT_CAS, COMMIT, STATE_VEC
        before = len(logged())
        check(m.acp(op, *args, seal=wrong)[0] == 401, f"operation {op} with a wrong seal")
        check(len(logged()) == before + recorded, f"operation {op}: the refusal is {'not recorded' if recorded else 'recorded although it changes nothing'}")


# --- M-10: which text may become the owner token
def test_m10_owner_token_grammar():
    m = Machine()
    first = m.bootstrap_token()
    seal_like = "cap_" + "0" * 32 + "_" + "0" * 32
    refused = ["", "short", "x" * 19, "x" * 96, "x" * 400, "has a space in the middle", " leading-space-token-01", "trailing-space-token-01 ",
               "tab\tinside-the-token-01", "newline\ninside-the-token", "nul\0inside-the-token-01", "umlaut-ä-inside-the-token", "delete-\x7f-inside-token",
               seal_like, "cap_0123456789abcdef_0123456789abcdef", "cap_is-just-a-prefix-here", "A" * 43, first]
    before = m.digest()
    for text in refused:
        st, _, body = m.rotate(text, first)
        check(st in (400, 422), f"{text!r} was answered {st} {body[:120]!r}")
        check(m.digest() == before and m.state("ST_AUTH_MODE") == 1, f"{text!r} changed something")
    for wrong in ({"rotate_token": OWNER}, {"rotate_token_confirm": OWNER}, {"rotate_token": OWNER, "rotate_token_confirm": OWNER + "x"},
                  {"rotate_token": OWNER, "rotate_token_confirm": OWNER[:-1]}, {"rotate_token": 1, "rotate_token_confirm": 1},
                  {"rotate_token": OWNER, "rotate_token_confirm": None}, {"rotate_token": [OWNER], "rotate_token_confirm": [OWNER]}):
        st, _, body = m.http("POST", "/_adamant/config", wrong, token=first)
        check(st in (400, 401, 422) and m.digest() == before, f"{wrong} was answered {st} {body[:120]!r}")
    current = first
    for good in ("x" * 20, "y" * 95, "B" * 42 + "!", "A" * 44, "!\"#$%&'()*+,-./:;<=>?@[\\]^_`{|}~"):
        st, _, body = m.rotate(good, current)
        check(st == 200, f"{good!r} was refused: {st} {body[:160]!r}")
        check(works(m, good) == 200 and works(m, current) == 401, f"{good!r}: which token is in force")
        current = good
    check(m.rotate(current, current)[0] == 422, "a rotation to the same token was acknowledged")


# --- M-08, L-03: seals
def tag_of(m: Machine, w: int, ext: int, epoch: int) -> bytes:
    return hmac.new(m.state_bytes("ST_CAP_KEY", 32), b"ADAMANT-CAP-v1\0\0" + struct.pack("<QQQ", w, ext, epoch), hashlib.sha256).digest()[:16]


def test_m08_the_tag_is_hmac_sha256_with_128_bits():
    m = Machine()
    m.claim()
    cap = m.seal(NS_WEB, READ)
    check(re.fullmatch(r"cap_[0-9a-f]{32}_[0-9a-f]{32}", cap), f"unexpected form {cap}")
    w, ext = int(cap[4:20], 16), int(cap[20:36], 16)
    check(bytes.fromhex(cap[37:]) == tag_of(m, w, ext, 1), "the tag is not HMAC-SHA-256 over word, extension and epoch")
    check(m.state_bytes("ST_CAP_KEY", 32) != bytes(32), "the key is zero")
    old_form = [f"cap_{w:016x}_{cap[37:53]}", f"cap_{w:016x}_{cap[37:]}", cap[:-2], cap + "00", cap.upper().replace("CAP", "cap"), cap[:-1] + "g", cap.replace("_", "-")]
    for text in old_form:
        check(works(m, text) == 401, f"{text} authenticated")
        forget_failures(m)
    check(works(m, cap) == 200, "the seal itself")


def test_m08_no_flipped_bit_is_accepted():
    m = Machine()
    m.claim()
    cap = m.seal(NS_WEB, READ)
    w, ext, tag = int(cap[4:20], 16), int(cap[20:36], 16), int(cap[37:], 16)
    at = WS_ALLOC_BASE + EQU["WS_HTTP_PLAIN_OFF"]

    def accept(w, ext, tag):
        m.sim.cpu.mem_write(at, tag.to_bytes(16, "big"))
        return m.sim.call("seal_accept", w, ext, at, 0, 0) & 0xFFFFFFFF

    check(accept(w, ext, tag) == 1, "the seal itself is refused")
    for bit in range(64):
        check(accept(w ^ 1 << bit, ext, tag) == 0, f"word bit {bit} may be changed")
        check(accept(w, ext ^ 1 << bit, tag) == 0, f"extension bit {bit} may be changed")
    for bit in range(128):
        check(accept(w, ext, tag ^ 1 << bit) == 0, f"tag bit {bit} may be changed")
    rng = random.Random(8)
    for _ in range(200):
        check(accept(w, ext, rng.getrandbits(128)) == 0, "a random tag was accepted")
        check(accept(rng.getrandbits(64), rng.getrandbits(64), tag) == 0, "a random word was accepted")


def test_m07_kind_and_scope_are_checked_on_every_use():
    """A word with the right tag that is not an agent seal, whatever rights it names, opens nothing."""
    m = prepare()
    before = m.digest()
    for kind in range(0, 256, 5):
        if kind != 9:
            st = works(m, forge(m, word(511, 255, kind=kind)))
            check(st in (401, 403), f"kind {kind} was accepted: {st}")
            forget_failures(m)
    for high in (1, 2, 128, 255):
        for op in (part("mcp put_file")[0], part("acp sign")[0], part("rest put kv")[0], part("walk /web")[0]):
            st = op.call(m, token=forge(m, word(511, 255, scope_high=high)))
            check(st in (401, 403), f"scope {high:#x}ff was accepted by {op.name}: {st}")
            forget_failures(m)
    invalid = word(511, 255) & ~(1 << 56)
    check(works(m, forge(m, invalid)) in (401, 403), "a word without its valid bit was accepted")
    check(m.digest() == before, "something changed")


def test_m08_logs_show_no_seal():
    spec = importlib.util.spec_from_file_location("aws_policy", ROOT / "cloud/aws/policy.py")
    aws = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(aws)
    m = Machine()
    m.claim()
    seal = m.seal(NS_WEB, READ)
    shown = aws.redact(f"sent {seal} and token={m.token} to it")
    check(shown == "sent cap_<redacted> and token=<redacted> to it", f"a log shows {shown!r}")


def test_l03_revocation_moves_a_64_bit_epoch():
    m = Machine()
    m.claim()
    old = m.seal(NS_WEB, READ)
    r = m.mcp("factotum", {"op": "revoke_all"}, token=m.token)
    check(not r.error and r.data["new_epoch"] == 2, f"revoke_all: {r}")
    check(works(m, old) == 401, "a revoked seal still works")
    new = m.seal(NS_WEB, READ)
    check(works(m, new) == 200, "a seal of the new epoch")
    # one full turn of the old 16-bit counter later
    m.poke_state("ST_CAP_EPOCH64", struct.pack("<Q", 2 + (1 << 16)))
    check(works(m, new) == 401, "a seal came back to life after 65536 revocations")
    m.poke_state("ST_CAP_EPOCH64", struct.pack("<Q", (1 << 63) - 1))
    r = m.mcp("factotum", {"op": "revoke_all"}, token=m.token)
    check(r.error and m.state("ST_CAP_EPOCH64", 8) == (1 << 63) - 1, f"the last epoch wrapped: {r}")


def test_m08_expiry_and_attenuation_only_shrink():
    m = Machine()
    m.claim()
    mint = lambda token, **a: m.mcp("factotum", {"op": "mint_cap", **a}, token=token)
    parent = mint(m.token, ns_mask=NS_WEB | NS_FACTOTUM, rights=READ | WRITE | ADMIN, ttl_s=1000)
    child = mint(parent.data["token"], ns_mask=255, rights=511, ttl_s=100000)
    check(child.data["ns_mask"] == NS_WEB | NS_FACTOTUM and child.data["rights"] == READ | WRITE | ADMIN, f"a child outgrew its parent: {child}")
    check(child.data["expires_uptime_s"] == parent.data["expires_uptime_s"], "a child outlives its parent")
    forever = mint(parent.data["token"], ns_mask=1, rights=1)
    check(forever.data["expires_uptime_s"] == parent.data["expires_uptime_s"], "a child without ttl_s outlives its parent")
    sooner = mint(parent.data["token"], ns_mask=1, rights=1, ttl_s=10)
    check(sooner.data["expires_uptime_s"] < parent.data["expires_uptime_s"], "ttl_s had no effect")
    check(len({parent.data["id"], child.data["id"], forever.data["id"], sooner.data["id"]}) == 4, "two seals share an id")
    grandchild = mint(sooner.data["token"], ns_mask=1, rights=1)
    check(grandchild.error, "a seal without ADMIN minted another")
    check(works(m, sooner.data["token"]) == 200, "a fresh seal is refused")
    forget_failures(m)          # two minutes pass
    check(works(m, sooner.data["token"]) == 401, "an expired seal still works")
    check(works(m, parent.data["token"]) == 200, "the parent has time left")
    for bad in ({"ns_mask": 256}, {"rights": 512}, {"ttl_s": 0}, {"ttl_s": -1}, {"ttl_s": (1 << 31) + 1}, {"rights": -1}, {"ns_mask": "1"}, {"rights": 1.5}, {"ttl_s": "10"}, {"rights": True}):
        r = mint(m.token, **{"ns_mask": 1, "rights": 1, **bad})
        check(r.error and r.status == 400, f"mint_cap with {bad}: {r}")
    m.reboot()
    if getattr(m, "keeps_seals", False):            # a task outlives a restart, and so does its seal, for the time it was given and no longer
        check(works(m, parent.data["token"]) == 200, "the task of this seal is still there")
        for _ in range(9):
            forget_failures(m)
    check(works(m, parent.data["token"]) == 401, "a seal outlived the reboot or its time")


def test_m08_mint_cap_refuses_a_limit_it_does_not_know():
    """A limit that is ignored is a seal with more than was asked for: the caller has to hear about it."""
    m = Machine()
    m.claim()
    mint = lambda **a: m.mcp("factotum", {"op": "mint_cap", "ns_mask": NS_KV, "rights": READ, **a}, token=m.token)
    first = mint(ttl_s=60)
    for more in ({"prefix": "orders/"}, {"paths": ["/kv/orders"]}, {"ttl": 60}, {"expires": 1}, {"readonly": True}, {"TTL_S": 60}, {"ttl_s ": 60}, {"": 1},
                 {"uses": None}, {"commit": True}, {"commit": False}, {"ttl_s": 60, "prefix": "orders/"}, {"limits": {"ttl_s": 60}}):
        r = mint(**more)
        check(r.error and r.status == 400 and r.data.get("error") == "unknown_argument" and "token" not in r.data, f"mint_cap with {more}: {r}")
    check("ttl_s" in r.data["accepted"] and r.data["argument"] == "limits", f"the refusal does not say what mint_cap takes: {r}")
    # The other fields of the tool are no limits: older clients send all of them
    last = mint(challenge="adamant-attestation", data_hex="")
    check(not last.error and last.data["id"] == first.data["id"] + 1, f"the refused calls used up numbers of seals, or this one was refused: {last}")


# --- H-05: a credential seen in cleartext
def test_h05_a_cleartext_credential_is_refused_unseen():
    m = Machine()
    m.claim()
    cap = m.seal(NS_WEB, READ)
    st_wrong = []
    for path in ("/", "/index.html", "/mcp", "/_acp", "/_adamant/status", "/_adamant/health", "/_adamant", "/_baifai/status", "/api/n", "/llms.txt"):
        for token in (m.token, cap, "wrong", INSTANCE_ID):
            st, head, body = m.http("GET", path, token=token, tls=False)
            if st != 403 or b"tls_required" not in body or head.get("connection") != "close":
                st_wrong.append(f"{path} with {token[:12]}: {st} {head.get('connection')} {body[:60]!r}")
    check(not st_wrong, "a request with a credential on port 80:\n" + "\n".join(st_wrong))
    check(works(m, "wrong") == 401, "the cleartext attempts were counted, so they were looked at")
    for path in ("/_acp", "/_acp/x", "/_adamant/health", "/_adamant/config", "/_adamantx", "/_baifai/status"):
        for method in ("GET", "POST", "PUT"):
            st, _, body = m.http(method, path, b"{}" if method != "GET" else b"", tls=False)
            check(st == 403 and b"tls_required" in body, f"{method} {path} on port 80: {st} {body[:80]!r}")


def test_h05_port_80_serves_only_what_is_public():
    m = Machine()
    m.claim()
    check(not m.mcp("configure", {"acme_token": "tok", "acme_key_auth": "tok.key"}, token=m.token).error, "setting the ACME answer")
    for path in ("/", "/index.html", "/llms.txt", "/.well-known/adamant.json", "/.well-known/acme-challenge/tok"):
        check(m.http("GET", path, tls=False)[0] == 200, f"{path} is not served on port 80")
    rpc = lambda method, params=None: json.loads(m.http("POST", "/mcp", {"jsonrpc": "2.0", "id": 1, "method": method, "params": params or {}}, tls=False)[2])
    tools = [t["name"] for t in rpc("tools/list")["result"]["tools"]]
    check(tools == ["adamant_about"], f"tools offered on port 80: {tools}")
    check(not m.mcp("about", {"topic": "aws"}, tls=False).error, "adamant_about on port 80")
    check(m.mcp("status", tls=False).http == 403, "adamant_status on port 80")
    over_tls = json.loads(m.http("POST", "/mcp", {"jsonrpc": "2.0", "id": 1, "method": "tools/list"})[2])
    check([t["name"] for t in over_tls["result"]["tools"]] == ["adamant_about", "adamant_status"], "tools offered to strangers over TLS")
