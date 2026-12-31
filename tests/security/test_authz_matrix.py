"""The authorization matrix over every protocol (H-05, H-07, H-08, H-09, M-06, M-07).

SPEC says by hand which rights and namespaces each request needs, over which protocol it is made, and which rows of
bf_authz_row stand behind it. Three things are compared for every request and every caller: SPEC, the rows as the kernel's
own policy evaluates them (policy.py), and what the machine answers. A refusal has to leave Machine.digest() unchanged.
"""
from __future__ import annotations

from dataclasses import dataclass, field
import json
import struct
from typing import Callable

from harness import *
from policy import Policy

ALL_NS, ALL_RIGHTS = 255, 511
OK = (200, 201)
P = Policy()


@dataclass
class Op:
    name: str
    call: Callable            # (machine, **credential and transport) -> status
    rights: int
    ns: int
    rows: tuple[int, ...]
    owner: bool = False       # no seal is enough
    any_ns: int = 0           # one of these namespaces is enough (commit, rollback)
    hidden: int = 404         # what a caller without one of the namespaces is told
    ok: tuple[int, ...] = OK
    last: bool = False        # changes so much that its positive case runs on a machine of its own


def mcp(tool, **args):
    return lambda m, **kw: m.mcp(tool, args, **kw).status


def rest(method, path, body=b""):
    return lambda m, **kw: m.http(method, "/_adamant" + path, body, **kw)[0]


def acp(op, **frame):
    return lambda m, **kw: m.acp(op, **frame, **kw)[0]


def own_certificate(m) -> str:
    """The certificate_list entry of the machine's own certificate: the one chain that is certainly for its key."""
    n = m.state("ST_TLS_CERT_LEN")
    der = m.state_bytes("ST_TLS_CERT_DER", n)
    return (n.to_bytes(3, "big") + der + b"\0\0").hex()


def csr(m) -> str:
    """CertificationRequestInfo for the machine's own P-256 key."""
    pub = m.state_bytes("ST_TLS_P256_PUB", 65)
    tlv = lambda t, v: bytes([t]) + (bytes([len(v)]) if len(v) < 128 else bytes([0x81, len(v)])) + v
    name = tlv(0x30, tlv(0x31, tlv(0x30, bytes.fromhex("0603550403") + tlv(0x0C, b"adamant.test"))))
    spki = bytes.fromhex("3059301306072a8648ce3d020106082a8648ce3d030107034200") + pub
    san = tlv(0x30, bytes.fromhex("0603551d11") + tlv(0x04, tlv(0x30, tlv(0x82, b"adamant.test"))))
    attrs = tlv(0xA0, tlv(0x30, bytes.fromhex("06092a864886f70d01090e") + tlv(0x31, tlv(0x30, san))))
    return tlv(0x30, b"\x02\x01\x00" + name + spki + attrs).hex()


def deploy(**flags):
    def call(m, **kw):
        args = {"route": "/api/probe", "handler_op": 1, "module_sha256": m.digests[0], **flags}
        return m.mcp("service_deploy", args, **kw).status
    return call


def service(path):
    return lambda m, **kw: m.http("GET", path, **kw)[0]


W, K, D, F, N, S, L, Y = NS_WEB, NS_KV, NS_DUMP, NS_FACTOTUM, NS_NET, NS_SRV, NS_PLUMB, NS_SYS
STAGED = W | K | S | Y

SPEC = [
    # MCP tools
    Op("mcp list_files", mcp("list_files"), READ, W, (6,)),
    Op("mcp list_files staged", mcp("list_files", source="staged"), READ, W, (6,)),
    Op("mcp get_file", mcp("get_file", path="/index.html"), READ, W, (7,)),
    Op("mcp get_file staged", mcp("get_file", path="/index.html", source="staged"), READ, W, (7,)),
    Op("mcp search", mcp("search", text="html"), READ, W, (57,)),
    Op("mcp search staged", mcp("search", text="html", source="staged"), READ, W, (57,)),
    Op("mcp put_file", mcp("put_file", path="/m.txt", content="m"), WRITE, W, (8,)),
    Op("mcp put_file commit", mcp("put_file", path="/m.txt", content="m", commit=True), WRITE | COMMIT, W, (8, 32)),
    Op("mcp delete_file", mcp("delete_file", path="/404.html"), WRITE, W, (9,)),
    Op("mcp delete_file commit", mcp("delete_file", path="/docs/index.html", commit=True), WRITE | COMMIT, W, (9, 32)),
    Op("mcp edit_file", mcp("edit_file", path="/index.html", old="<html", new="<html "), READ | WRITE, W, (39,)),
    Op("mcp edit_file commit", mcp("edit_file", path="/index.html", old="<html", new="<html ", commit=True), READ | WRITE | COMMIT, W, (39, 32)),
    Op("mcp configure", mcp("configure", cache_mode=1), ADMIN, Y, (10,)),
    Op("mcp configure acme", mcp("configure", acme_token="tok", acme_key_auth="tok.key"), ADMIN, Y, (10,)),
    Op("mcp configure commit", mcp("configure", csp_strict=True, commit=True), ADMIN | COMMIT, Y, (10, 32)),
    Op("mcp configure firewall", mcp("configure", firewall_enabled=True), ADMIN, Y | N, (10, 38)),
    Op("mcp commit", mcp("commit"), COMMIT, 0, (11,), any_ns=STAGED | F | N),
    Op("mcp commit other", mcp("commit", principal=999), COMMIT | ADMIN, W | K, (11, 55)),
    Op("mcp rollback", mcp("rollback"), WRITE, 0, (12,), any_ns=W | K),
    Op("mcp rollback other", mcp("rollback", principal=999), WRITE | COMMIT | ADMIN, W | K, (12, 55)),
    Op("mcp snapshot_create", mcp("snapshot_create"), COMMIT, D, (13,)),
    Op("mcp snapshot_restore", mcp("snapshot_restore", slot=0), COMMIT | ADMIN, W | K | D | S, (14,), last=True),
    Op("mcp kv_get", mcp("kv_get", key="k"), READ, K, (15,)),
    Op("mcp kv_put", mcp("kv_put", key="m", value="1"), WRITE, K, (16,)),
    Op("mcp kv_put commit", mcp("kv_put", key="m", value="1", commit=True), WRITE | COMMIT, K, (16, 32)),
    Op("mcp kv_scan", mcp("kv_scan"), READ, K, (25,)),
    Op("mcp deploy", deploy(), EXEC, S, (17,)),
    Op("mcp deploy commit", deploy(commit=True), EXEC | COMMIT, S, (17, 32)),
    Op("mcp deploy public", deploy(public=True), EXEC | ADMIN, S, (17, 53)),
    Op("mcp deploy plumb", deploy(plumb=True), EXEC, S | L, (17, 54)),
    Op("mcp deploy kv_read", deploy(kv_key="k", kv_read=True), EXEC | READ, S | K, (17, 15)),
    Op("mcp deploy kv_write", deploy(kv_key="k", kv_write=True), EXEC | WRITE, S | K, (17, 16)),
    Op("mcp firewall_rule", mcp("firewall_rule", syn_burst_cap=200), ADMIN, N, (18,)),
    Op("mcp firewall_rule commit", mcp("firewall_rule", syn_burst_cap=200, commit=True), ADMIN | COMMIT, N, (18, 32)),
    Op("mcp audit_logs", mcp("audit_logs"), READ, Y, (19,)),
    Op("mcp power", mcp("system_power", action="reboot", commit=False), UPGRADE, Y, (20,), last=True),
    Op("mcp power commit", mcp("system_power", action="shutdown"), UPGRADE | COMMIT, Y, (20, 32), last=True),
    Op("mcp factotum pubkeys", mcp("factotum", op="pubkeys"), READ, F, (22,)),
    Op("mcp factotum sign", mcp("factotum", op="sign", challenge="c"), SIGN, F, (33,)),
    Op("mcp factotum csr", lambda m, **kw: m.mcp("factotum", {"op": "sign_p256_csr", "data_hex": m.csr}, **kw).status, SIGN, F, (34,)),
    Op("mcp factotum mint", mcp("factotum", op="mint_cap", ns_mask=1, rights=1), ADMIN, F, (35,)),
    Op("mcp factotum revoke", mcp("factotum", op="revoke_all"), 0, 0, (36,), owner=True, last=True),
    Op("mcp rcpu", mcp("rcpu_eval", handler_op=3, param=2), EXEC, S, (23,)),
    Op("mcp rcpu kv read", mcp("rcpu_eval", handler_op=3, param=2, kv_key="k"), EXEC | READ, S | K, (23, 15)),
    Op("mcp rcpu kv write", mcp("rcpu_eval", handler_op=1, param=2, kv_key="k"), EXEC | READ | WRITE, S | K, (23, 15, 16)),
    Op("mcp plumb", mcp("plumb", dst_port=2, param=1), WRITE, L, (24,)),
    # the sender may not see /kv: the Plumber says that the service would use a right it lacks
    Op("mcp plumb kv", mcp("plumb", dst_port=3, param=1), WRITE | READ, L | K, (24, 15, 16), hidden=403),
    Op("mcp tls_cert", lambda m, **kw: m.mcp("tls_cert", {"cert_list_hex": m.cert, "cert_count": 1}, **kw).status, WRITE | ADMIN, F, (26,)),
    Op("mcp tls_cert commit", lambda m, **kw: m.mcp("tls_cert", {"cert_list_hex": m.cert, "cert_count": 1, "commit": True}, **kw).status,
       WRITE | ADMIN | COMMIT, F, (26, 32)),
    *((Op("mcp node nodes", mcp("node", op="nodes"), CONNECT, N, (62,)), Op("mcp node work", mcp("node", op="work"), CONNECT, N, (62,)), Op("mcp node outbox", mcp("node", op="outbox"), CONNECT, N, (62,)),
       Op("mcp node admit", mcp("node", op="admit", name="m", public_key="11" * 32, image_sha256="22" * 32, roles=["gives"]), ADMIN, N, (63,))) if "node" in Machine.OWN_TOOLS else ()),
    # namespace walks: every tree, and what a snapshot contains
    *(Op(f"walk {path}", mcp("ns_walk", path=path), READ, ns, (row,)) for path, ns, row in (
        ("/web", W, 40), ("/web/index.html", W, 40), ("/kv", K, 41), ("/kv/k", K, 41), ("/factotum/pub", F, 43), ("/factotum", F, 43),
        ("/net", N, 44), ("/net/status", N, 44), ("/srv", S, 45), ("/plumb", L, 46), ("/sys", Y, 47), ("/sys/status", Y, 47), ("/sys/audit", Y, 47),
        ("/dump", D, 42), ("/dump/0", D, 42), ("/dump/0/web", D | W, 48), ("/dump/0/web/index.html", D | W, 48), ("/dump/0/kv", D | K, 49), ("/dump/0/kv/k", D | K, 49))),
    Op("walk /", mcp("ns_walk", path="/"), READ, 0, (21,), any_ns=ALL_NS),
    # REST
    Op("rest status", rest("GET", "/status"), READ, W, (6,)),
    Op("rest get site", rest("GET", "/site/index.html"), READ, W, (7,)),
    Op("rest put site", rest("PUT", "/site/r.txt", b"r"), WRITE, W, (8,)),
    Op("rest delete site", rest("DELETE", "/site/assets/adamant.css"), WRITE, W, (9,)),
    Op("rest config", rest("POST", "/config", {"cache_mode": 2}), ADMIN, Y, (10,)),
    Op("rest config commit", rest("POST", "/config", {"cache_mode": 2, "commit": True}), ADMIN | COMMIT, Y, (10, 32)),
    Op("rest config firewall", rest("POST", "/config", {"firewall_enabled": True}), ADMIN, Y | N, (10, 38)),
    Op("rest commit", rest("POST", "/commit", {}), COMMIT, 0, (11,), any_ns=STAGED | F | N),
    Op("rest commit other", rest("POST", "/commit", {"principal": 999}), COMMIT | ADMIN, W | K, (11, 55)),
    Op("rest rollback", rest("POST", "/rollback", {}), WRITE, 0, (12,), any_ns=W | K),
    Op("rest rollback other", rest("POST", "/rollback", {"principal": 999}), WRITE | COMMIT | ADMIN, W | K, (12, 55)),
    Op("rest put kv", rest("PUT", "/kv/r", b"5"), WRITE, K, (16,)),
    Op("rest get kv", rest("GET", "/kv/k"), READ, K, (15,)),
    Op("rest power", rest("POST", "/power", {"action": "reboot", "commit": False}), UPGRADE, Y, (20,), last=True),
    Op("rest power commit", rest("POST", "/power", {"action": "shutdown"}), UPGRADE | COMMIT, Y, (20, 32), last=True),
    # ACP
    Op("acp kv_get", acp(2, payload=b"k"), READ, K, (15,)),
    Op("acp kv_put", acp(3, arg0=1, payload=b"a7"), WRITE, K, (16,)),
    Op("acp kv_put commit", acp(3, flags=1, arg0=1, payload=b"a7"), WRITE | COMMIT, K, (16, 32)),
    Op("acp rcpu", acp(4, arg0=3, arg1=5), EXEC, S, (23,)),
    Op("acp sign", acp(5, payload=b"challenge"), SIGN, F, (33,)),
    Op("acp commit", acp(6), COMMIT, 0, (11,), any_ns=STAGED | F | N),
    # services
    Op("call private", service("/api/private?param=1"), EXEC, S, (51,)),
    Op("call public fault probe", service("/api/public?param=1&fault=1"), EXEC, S, (52, 23), ok=(500,)),
]


def prepare() -> Machine:
    """Two services and a record for the operations to find, a snapshot, nothing staged."""
    m = Machine()
    m.claim()
    m.digests = m.mcp("status", {"full": True}).data["service_handlers"]
    m.cert, m.csr = own_certificate(m), csr(m)
    steps = [
        m.mcp("kv_put", {"key": "k", "value": "41"}, token=m.token),
        m.deploy("/api/public", 3, public=True),
        m.deploy("/api/private", 3),
        m.deploy("/api/plumbed", 3, plumb=True),
        m.deploy("/api/plumbed-kv", 1, plumb=True, kv_key="k", kv_read=True, kv_write=True),
        m.mcp("commit", token=m.token),
        m.mcp("snapshot_create", token=m.token),
    ]
    check(not any(r.error for r in steps), f"preparing the machine failed: {steps}")
    return m


SCRATCH = "WS_HTTP_PLAIN_OFF"


LIMITED = 1 << 57                    # the word of a seal for one path


def forge(m: Machine, word: int, expiry: int = 0, path: str = "") -> str:
    """A seal over any word and path, with the machine's own key: what the protocols would never mint."""
    at = WS_ALLOC_BASE + EQU[SCRATCH]
    m.sim.cpu.mem_write(at + 0x100, path.encode() + b"\0")
    m.sim.call("seal_mint", word, expiry, at, at + 0x100, len(path))
    return bytes(m.sim.cpu.mem_read(at, 69 + len(path))).decode()


def word(rights: int, ns: int, kind: int = 9, scope_high: int = 0) -> int:
    return P.cap_pack(rights, kind, ns | scope_high << 8, 1)


def policy_status(op: Op, w: int, who: int, tls: bool, dirty: int) -> int:
    """What the kernel's rows say about this caller: the first refusal, else 200."""
    for row in op.rows:
        st = P.authz_decide(P.authz_row(row), w, who | tls << 2 | dirty << 8) & 0xFFFF
        if st != 200:
            return st
    return 200


def callers(op: Op) -> list[tuple[str, int, int, int]]:
    """(description, word, who, status the text of SPEC asks for)"""
    out = [("nobody", 0, 0, 401)]
    if op.owner:
        return out + [("a seal with everything", word(ALL_RIGHTS, ALL_NS), 2, 403)]
    ns = op.ns or (op.any_ns & -op.any_ns)
    for bit in range(9):
        if op.rights >> bit & 1:
            out.append((f"everything but right {1 << bit}", word(ALL_RIGHTS & ~(1 << bit), ALL_NS), 2, 403))
            out.append((f"the minimum without right {1 << bit}", word(op.rights & ~(1 << bit), ns), 2, 403))
    for bit in range(8):
        if op.ns >> bit & 1:
            out.append((f"everything but namespace {1 << bit}", word(ALL_RIGHTS, ALL_NS & ~(1 << bit)), 2, 404))
    if op.any_ns:
        out.append(("every namespace but those", word(ALL_RIGHTS, ALL_NS & ~op.any_ns), 2, 404))
    out += [
        ("no rights at all", word(0, ALL_NS), 2, 403),
        ("no namespace at all", word(ALL_RIGHTS, 0), 2, 404),
        ("another capability kind", word(ALL_RIGHTS, ALL_NS, kind=1), 2, 403),
        ("a scope with an upper byte", word(ALL_RIGHTS, ALL_NS, scope_high=1), 2, 403),
        ("the wildcard scope", word(ALL_RIGHTS, 255, scope_high=255), 2, 403),
    ]
    return out


def refusals(ops: list[Op]) -> None:
    m = prepare()
    before = m.digest()
    bad = []
    for op in ops:
        for text, w, who, want in callers(op):
            cred = {"token": forge(m, w)} if who else {}
            rule = policy_status(op, w, who, True, 0)
            got = op.call(m, **cred)
            if rule != want:
                bad.append(f"{op.name}: {text}: the matrix says {rule}, SPEC {want}")
            if got != want and not (want == 404 and got == op.hidden):
                bad.append(f"{op.name}: {text}: answered {got}, expected {want}")
            if m.digest() != before:
                bad.append(f"{op.name}: {text}: changed state")
                before = m.digest()
    check(not m.sim.psci_calls, "a refused request reached the power interface")
    check(not bad, f"{len(bad)} deviations:\n" + "\n".join(bad[:60]))


def grants(ops: list[Op]) -> None:
    m = None
    bad = []
    for op in ops:
        if m is None or op.last:
            m = prepare()
        ns = op.ns or (op.any_ns & -op.any_ns)
        w = word(op.rights, ns)
        cred = {"token": m.token if op.owner else forge(m, w)}
        rule = policy_status(op, -1 if op.owner else w, 1 if op.owner else 2, True, 0)
        clean = m.mcp("rollback", token=m.token)
        committed = m.mcp("commit", token=m.token)
        check(not clean.error and not committed.error, f"{clean} {committed}")
        got = op.call(m, **cred)
        if rule != 200 or got not in op.ok:
            bad.append(f"{op.name} with exactly rights {op.rights} on {ns}: answered {got}, the matrix says {rule}")
        if op.last:
            m = None
    check(not bad, f"{len(bad)} deviations:\n" + "\n".join(bad))


def cleartext(ops: list[Op]) -> None:
    m = prepare()
    before = m.digest()
    bad = []
    for op in ops:
        for text, cred in (("nobody", {}), ("the owner", {"token": m.token}), ("a seal with everything", {"token": forge(m, word(ALL_RIGHTS, ALL_NS))})):
            got = op.call(m, tls=False, **cred)
            if got != 403 and not (text == "nobody" and op.name.startswith("call") and got in (401, 403)):
                bad.append(f"{op.name}: {text} on port 80: answered {got}")
            if m.digest() != before:
                bad.append(f"{op.name}: {text} on port 80: changed state")
                before = m.digest()
    check(not m.sim.psci_calls, "a cleartext request reached the power interface")
    check(not bad, f"{len(bad)} deviations:\n" + "\n".join(bad))


def part(prefix: str) -> list[Op]:
    return [op for op in SPEC if op.name.startswith(prefix)]


def test_h09_matrix_refusals_mcp_files_and_commit():
    refusals(part("mcp")[:23])


def test_h09_matrix_refusals_mcp_services_and_power():
    refusals(part("mcp")[23:37])


def test_h07_matrix_refusals_mcp_keys_rcpu_and_plumber():
    refusals(part("mcp")[37:])


def test_m06_matrix_refusals_walks():
    refusals(part("walk"))


def test_h09_matrix_refusals_rest():
    refusals(part("rest"))


def test_h07_matrix_refusals_acp_and_services():
    refusals(part("acp") + part("call"))


def test_h09_matrix_grants_mcp():
    grants(part("mcp"))


def test_h09_matrix_grants_walks_rest_acp_services():
    grants(part("walk") + part("rest") + part("acp") + part("call"))


def test_h05_matrix_cleartext_mcp():
    cleartext(part("mcp"))


def test_h05_matrix_cleartext_walks_rest_acp_services():
    cleartext(part("walk") + part("rest") + part("acp") + part("call"))


def test_h09_every_row_of_the_matrix_has_a_request():
    """A row nobody tests, or a tool that no row describes, is a hole in the table above."""
    open_rows = {1, 2, 3, 4, 5, 27, 28, 29, 30, 31, 52}
    elsewhere = {37, 50, 56, 58, 60, 61, 64} | (set() if "node" in Machine.OWN_TOOLS else {62, 63})     # test_h09_rows_with_their_own_tests, test_credentials.py, test_drafts.py, test_parts.py, test_act.py
    rows = {n for n in range(256) if P.authz_row(n)}
    tested = {r for op in SPEC for r in op.rows} | open_rows | elsewhere
    check(rows == tested, f"untested rows {sorted(rows - tested)}, rows that do not exist {sorted(tested - rows)}")
    for n in rows:
        flags = P.authz_row(n) >> 24 & 255
        check(bool(flags & 2) == (n in open_rows), f"row {n}: open without a credential: {bool(flags & 2)}")
        if not flags & 2 and not flags & 1 and n not in (56, 60, 61, 64):  # 64 is only asked about a task that has places for others, and costs one; 56 is only asked about a seal for one path, and refuses each; 60 is about the seal itself, and 61 reads what the seal may read
            check(P.authz_row(n) & 0x1FF, f"row {n} asks for no right")
    m = Machine()
    m.claim()
    tools = set(listed(m, token=m.token))
    named = {op.name.split()[1] for op in part("mcp")}
    check(tools == {TOOL.get(n, n) for n in named} | {"about", "status", "ns_walk"} | Machine.MORE_TOOLS, f"tools and SPEC differ: {sorted(tools)}")


def test_h09_rows_with_their_own_tests():
    m = prepare()
    check(m.mcp("put_file", {"path": "/code/hidden.bfc", "content": "!bf2 hidden\nfn hidden(I)->I:$0\n", "commit": True}, token=m.token).status == 200, "a module")
    before = m.digest()
    seal = lambda r, n: forge(m, word(r, n))
    walk = lambda path, op=None, **kw: m.mcp("ns_walk", {"path": path, **({"op": op} if op else {})}, **kw)
    # 21: a path that names no tree
    for path in ("/nothing", "/webx/index.html", "/kvx", "web/index.html", "//", "", "/dumpx/0/web/index.html", "/factotumx", "/net/tcp", "/srv/0", "/plumb/rules", "/sys/x", "/factotum/pub/x"):
        check(walk(path, token=m.token).status == 404, f"{path} was found")
        check(walk(path, token=seal(0, 255)).status == 403, f"{path} without READ")
        check(walk(path).status == 401, f"{path} without a credential")
    # 50: writing through a walk
    for path in ("/web/index.html", "/kv/k", "/dump/0/web/index.html"):
        r = walk(path, "write", token=seal(READ, ALL_NS))
        check(r.error and r.status == 403, f"op=write with READ only on {path}: {r}")
    check(walk("/dump/0/web/index.html", "write", token=m.token).status == 405, "a snapshot could be written")
    for op in ("Read", "", "writes", "export"):
        check(walk("/web/index.html", op, token=m.token).status == (400 if op else 200), f"op={op!r}")
    for path in ("/factotum/priv", "/factotum/priv/ed25519", "/factotum/pub"):
        r = walk(path, "export_secret", token=m.token)
        check(r.error and r.status == 403, f"export of {path}: {r}")
    check(walk("/factotum/priv", token=m.token).status == 403, "a private key was named")
    check(m.mcp("factotum", {"op": "export_private_key"}, token=m.token).status == 403, "export_private_key")
    # 60: what a seal does about itself. Only Parley has that tool (parley/check.bfc, branches and handoff); here nobody has it, not even the owner.
    for token in (None, seal(READ, ALL_NS), m.token):
        for op in ("resume", "handoff", "adopt", "goal"):
            r = m.mcp("task", {"op": op, "principal": 1}, token=token)
            check(r.error and "cap_" not in str(r), f"adamant_task {op}: {r}")
    # 61: a module that the seal may not read is like one that is not there. A browser tab has no such tool.
    if "code" not in m.MORE_TOOLS:
        check(m.mcp("code", {"op": "check"}, token=m.token).error and m.digest() == before, "a tool that is not there")
        return
    look = lambda token, name: m.mcp("code", {"op": "check", "code": {"module": name, "must": f"!bf2 {name}\nfn {name}(I)->I:0\n"}}, token=token)
    for token in (seal(0, ALL_NS), seal(READ, ALL_NS & ~1), seal(ALL_RIGHTS & ~READ, 1)):
        a, b = look(token, "hidden"), look(token, "nobody")
        check(a.error and a.status == 404 and json.dumps(a.data).replace("hidden", "nobody") == json.dumps(b.data), f"adamant_code tells of a module that the seal may not read: {a}, {b}")
    check(look(None, "hidden").status == 401, "adamant_code without a credential")
    check(look(seal(READ, 1), "hidden").status != 404 and look(m.token, "hidden").status != 404 and look(m.token, "nobody").status == 404, "adamant_code for those who may read it")
    check(m.digest() == before, "a refused walk changed state")


def answer(m: Machine, method: str, path: str, body=b"", **kw) -> tuple:
    """Everything a caller can see of an answer, apart from the time."""
    st, headers, text = m.http(method, path, body, **kw)
    return st, {k: v for k, v in headers.items() if k != "date"}, text


def test_m06_a_hidden_tree_answers_like_a_missing_path():
    """What a seal does not cover, it cannot tell from what is not there: the whole answer is the same, not only the status."""
    m = prepare()
    call = lambda name, args, token: answer(m, "POST", "/mcp", {"jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": {"name": "adamant_" + name, "arguments": args}}, token=token)
    bad = []
    for tree, inside in (("/web", "/web/index.html"), ("/kv", "/kv/k"), ("/dump", "/dump/0/web/index.html"), ("/factotum", "/factotum/pub"),
                         ("/net", "/net/tcp"), ("/srv", "/srv/0"), ("/plumb", "/plumb/rules"), ("/sys", "/sys/status")):
        ns = {"/web": W, "/kv": K, "/dump": D, "/factotum": F, "/net": N, "/srv": S, "/plumb": L, "/sys": Y}[tree]
        seal = forge(m, word(ALL_RIGHTS, ALL_NS & ~ns))
        missing = call("ns_walk", {"path": "/nothing"}, seal)
        check(missing[0] == 200 and b"not_found" in missing[2] and b"404" in missing[2], f"a path that names nothing: {missing}")
        for path in (tree, inside):
            for op in ({}, {"op": "write"}):
                if (got := call("ns_walk", {"path": path, **op}, seal)) != missing:
                    bad.append(f"{path} {op}: {got[2]!r}, a missing path: {missing[2]!r}")
        check(not m.mcp("ns_walk", {"path": tree if tree != "/dump" else inside}, token=m.token).error, f"{tree} is there for the owner")
    # inside a snapshot: a tree the seal does not cover, a name that is no tree, a slot that is empty
    for ns, path in ((D | W, "/dump/0/kv/k"), (D | K, "/dump/0/web/index.html")):
        seal = forge(m, word(ALL_RIGHTS, ns))
        seen = {p: call("ns_walk", {"path": p}, seal) for p in (path, "/dump/0/nothing/k", "/dump/0/nothing", "/dump/0/net/k", "/dump/5" + path[7:], "/dump/9" + path[7:], "/dump/10" + path[7:], "/nothing")}
        bad += [f"{p}: {got[2]!r}, a missing path: {seen['/nothing'][2]!r}" for p, got in seen.items() if got != seen["/nothing"]]
    # tools and REST: a record that exists behind the view, and one that does not exist inside it
    blind, sees = forge(m, word(ALL_RIGHTS, ALL_NS & ~K)), forge(m, word(ALL_RIGHTS, ALL_NS))
    if (a := answer(m, "GET", "/_adamant/kv/k", token=blind)) != (b := answer(m, "GET", "/_adamant/kv/none", token=sees)):
        bad.append(f"REST: {a} for a hidden record, {b} for a missing one")
    blind = forge(m, word(ALL_RIGHTS, ALL_NS & ~W))
    if (a := answer(m, "GET", "/_adamant/site/index.html", token=blind)) != (b := answer(m, "GET", "/_adamant/site/none.html", token=sees)):
        bad.append(f"REST: {a} for a hidden file, {b} for a missing one")
    if (a := call("get_file", {"path": "/index.html"}, blind)) != (b := call("get_file", {"path": "/none.html"}, sees)):
        bad.append(f"get_file: {a} for a hidden file, {b} for a missing one")
    check(not bad, f"{len(bad)} differences:\n" + "\n".join(bad))
    # The owner still reads in the audit log why something was refused
    check(m.mcp("kv_put", {"key": "x", "value": "1"}, token=forge(m, word(ALL_RIGHTS, ALL_NS & ~K))).status == 404, "a hidden record was written")
    check("namespace" in str(m.mcp("audit_logs", token=m.token).doc), "the audit log does not name the reason")


TOOL = {"deploy": "service_deploy", "power": "system_power", "rcpu": "rcpu_eval"}


def listed(m: Machine, **kw) -> list[str]:
    st, _, body = m.http("POST", "/mcp", {"jsonrpc": "2.0", "id": 1, "method": "tools/list"}, **kw)
    tools = json.loads(body)["result"]["tools"]
    names = [t["name"].removeprefix("adamant_") for t in tools]
    if names[:2] != ["look", "do"]:
        return names
    # A seal is shown the tools for agents, and one line for each way to call another tool when it asks for them
    lines = m.mcp("look", {"about": "calls"}, **kw).data["text"].split("all of its arguments.\n")[1].split("\n")
    return ["about", "look", "do", "run"] + list(dict.fromkeys(line.split()[0] for line in lines))


def usable(rights: int, ns: int) -> set[str]:
    """The tools of which SPEC lets a seal use at least one operation."""
    out = {"about", "status"} | Machine.MORE_TOOLS | ({"ns_walk"} if rights & READ and ns else set())
    for op in part("mcp"):
        if not op.owner and op.rights & ~rights == 0 and op.ns & ~ns == 0 and (not op.any_ns or op.any_ns & ns):
            out.add(TOOL.get(op.name.split()[1], op.name.split()[1]))
    return out


def test_h09_tools_list_shows_what_the_seal_can_use():
    m = prepare()
    full = listed(m, token=m.token)
    check(len(full) == 25 + len(m.MORE_TOOLS | m.OWN_TOOLS) and set(full) == usable(ALL_RIGHTS, ALL_NS), f"the owner sees {full}")
    seal = m.seal(ALL_NS, ALL_RIGHTS)  # first, because a machine with a table of tasks makes no more while 64 are live
    pairs = {(0, 0), (0, ALL_NS), (ALL_RIGHTS, 0), (ALL_RIGHTS, ALL_NS)}
    pairs |= {(1 << r, ALL_NS) for r in range(9)} | {(ALL_RIGHTS & ~(1 << r), ALL_NS) for r in range(9)}
    pairs |= {(ALL_RIGHTS, 1 << n) for n in range(8)} | {(ALL_RIGHTS, ALL_NS & ~(1 << n)) for n in range(8)}
    pairs |= {(op.rights, op.ns or op.any_ns) for op in part("mcp") + part("walk") if not op.owner}
    bad = []
    for rights, ns in sorted(pairs):
        got = listed(m, token=forge(m, word(rights, ns)))
        if set(got) != usable(rights, ns) or got != [t for t in full if t in got]:
            bad.append(f"rights {rights} on {ns}: too many {sorted(set(got) - usable(rights, ns))}, missing {sorted(usable(rights, ns) - set(got))}")
    check(not bad, f"{len(bad)} lists differ from SPEC:\n" + "\n".join(bad[:30]))
    # What others have staged stops a commit for a while; the tool stays in the list
    committer = forge(m, word(WRITE | COMMIT, W))
    before = listed(m, token=committer)
    check(not m.mcp("configure", {"cache_mode": 1}, token=m.token).error, "changing a setting")
    check(m.mcp("commit", token=committer).status == 403 and listed(m, token=committer) == before and "commit" in before, "the list follows what is staged")
    # No seal: the public tools, also for one that is over
    check(len(listed(m, token=seal)) == 25 + len(m.MORE_TOOLS | m.OWN_TOOLS), "a seal with everything")
    check(not m.mcp("factotum", {"op": "revoke_all"}, token=m.token).error, "revoke_all")
    for cred in ({}, {"token": seal}):
        check(listed(m, **cred) == ["about", "status"], f"without a valid credential: {listed(m, **cred)}")


def test_h09_whoever_staged_a_change_may_commit_it():
    """adamant_commit needs COMMIT and every tree with staged changes, and nothing else."""
    m = prepare()
    bad = []
    for op in part("mcp"):
        if op.name.split()[1] in ("put_file", "edit_file", "kv_put", "deploy", "configure", "firewall_rule", "tls_cert") and len(op.rows) == 1:
            seal = forge(m, word(op.rights | COMMIT, op.ns))
            got = op.call(m, token=seal), m.mcp("commit", token=seal).status
            if got[0] not in OK or got[1] != 200:
                bad.append(f"{op.name} with rights {op.rights | COMMIT} on {op.ns}: {got[0]}, then adamant_commit {got[1]}")
                m.mcp("commit", token=m.token)
    check(not bad, "\n".join(bad))


def test_h09_commit_needs_every_namespace_that_is_staged():
    """A seal commits what its own namespaces cover, never services or settings outside them. A record that somebody else has not
    committed is their draft: it neither stands in the way nor gets published. A rollback concerns nothing but the caller's own drafts."""
    m = prepare()
    web, both = forge(m, word(WRITE | COMMIT, W)), forge(m, word(WRITE | COMMIT, W | Y))
    ways = {
        "mcp commit": lambda t: m.mcp("commit", token=t).status,
        "mcp flag": lambda t: m.mcp("put_file", {"path": "/own.txt", "content": "x", "commit": True}, token=t).status,
        "rest commit": lambda t: m.http("POST", "/_adamant/commit", {}, token=t)[0],
        "acp commit": lambda t: m.acp(6, token=t)[0],
    }
    check(not m.mcp("kv_put", {"key": "other", "value": "1"}, token=forge(m, word(WRITE, K))).error, "a draft of another agent")
    check(ways["mcp commit"](web) == 200 and not m.mcp("kv_get", {"key": "other"}, token=m.token).data["found"], "the draft of another agent stood in the way, or got published")
    check(not m.mcp("configure", {"cache_mode": 1}, token=forge(m, word(ADMIN, Y))).error, "changing a setting")
    before, gen = m.digest(), m.state("ST_NVME_COMMITS", 8)
    for name, way in ways.items():
        check(way(web) == 403, f"{name} by a /web seal went through with a change of /sys that nobody has committed")
        check(m.digest() == before and m.state("ST_NVME_COMMITS", 8) == gen, f"{name}: refused, but it had an effect")
    for name, st in (("mcp", m.mcp("rollback", token=web).status), ("rest", m.http("POST", "/_adamant/rollback", {}, token=web)[0])):
        check(st == 200 and m.digest() == before, f"{name} rollback: {st}, or it touched the setting")
    for name in ("mcp flag", "mcp commit", "rest commit", "acp commit"):
        check(ways[name](both) == 200, f"{name} by a seal that covers both was refused")
    check(ways["mcp commit"](web) == 200, "nothing foreign is staged any more")
