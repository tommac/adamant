"""Deployed services, their code, their key and the Plumber (H-08, H-13, M-14)."""
from __future__ import annotations

import hashlib
import re
import struct

from harness import *
from test_authz_matrix import forge, prepare, word

SVC_OFF, SVC_STRIDE = EQU["COW_SVC_OFF"], EQU["COW_SVC_STRIDE"]


def kv(m: Machine, key: str) -> str | None:
    r = m.mcp("kv_get", {"key": key}, token=m.token)
    return r.data.get("value") if r.data.get("found") else None


def get(m: Machine, path: str, token: str | None = None, **kw) -> tuple[int, dict]:
    st, _, body = m.http("GET", path, token=token, **kw)
    try:
        return st, json.loads(body)
    except ValueError:
        return st, {}


def entry(m: Machine, route: str) -> int:
    """Address of the live entry of a service."""
    base = WS_ALLOC_BASE + EQU["WS_LIVE_COW_OFF"] + SVC_OFF
    for i in range(EQU["COW_SVC_MAX"]):
        raw = bytes(m.sim.cpu.mem_read(base + i * SVC_STRIDE, SVC_STRIDE))
        if raw[:4] != bytes(4) and raw[0x20:].split(b"\0")[0] == route.encode():
            return base + i * SVC_STRIDE
    raise AssertionError(f"no entry for {route}")


# --- H-08: who may call what
def test_h08_services_are_private_unless_deployed_public():
    m = prepare()
    check(get(m, "/api/private?param=1")[0] == 401, "a stranger called a private service")
    check(get(m, "/api/plumbed?param=1")[0] == 401, "a stranger called a service that only takes plumbed events")
    check(get(m, "/api/public?param=1")[0] == 200, "a public service is not public")
    check(get(m, "/api/private?param=1", tls=False)[0] == 403, "a private service on port 80")
    check(get(m, "/api/public?param=1", tls=False)[0] == 403, "a service over cleartext")
    check(get(m, "/api/private?param=1", forge(m, word(EXEC, NS_SRV)))[0] == 200, "EXEC on /srv calls a private service")
    check(get(m, "/api/private?param=1", forge(m, word(READ | WRITE, NS_SRV)))[0] == 403, "without EXEC")
    check(get(m, "/api/absent?param=1")[0] == 404 and get(m, "/api/absent", m.token)[0] == 404, "a service that does not exist")
    # deploying again without the flag closes it
    check(not m.deploy("/api/public", 3).error, "redeploying")
    check(get(m, "/api/public?param=1")[0] == 401, "the old public flag stayed")


def test_h08_the_fault_probe_is_no_public_switch():
    m = prepare()
    faults = m.state("ST_FAULT_ISOLATIONS", 8)
    check(get(m, "/api/public?param=1&fault=1")[0] == 401, "a stranger made a service fault")
    check(get(m, "/api/public?param=1&fault=0")[0] == 200, "fault=0 is an ordinary call")
    check(m.state("ST_FAULT_ISOLATIONS", 8) == faults, "a fault was counted")
    check(get(m, "/api/public?fault=1", m.token)[0] == 500, "the owner's probe")
    check(m.state("ST_FAULT_ISOLATIONS", 8) == faults + 1, "the probe was not counted")


def test_h08_a_service_touches_its_key_only_as_far_as_it_was_granted():
    m = prepare()
    cases = (
        # op 1 adds to the stored value and stores the sum
        ("/api/none", {}, 5, "41"),
        ("/api/read", {"kv_key": "k", "kv_read": True}, 46, "41"),
        ("/api/write", {"kv_key": "k", "kv_write": True}, 5, "5"),
        ("/api/both", {"kv_key": "k", "kv_read": True, "kv_write": True}, 46, "46"),
    )
    for route, grants, result, stored in cases:
        check(not m.mcp("kv_put", {"key": "k", "value": "41", "commit": True}, token=m.token).error, "resetting the record")
        r = m.deploy(route, 1, **grants)
        check(not r.error, f"deploying {route}: {r}")
        st, out = get(m, route + "?param=5", m.token)
        check(st == 200 and out["result"] == result, f"{route}: {st} {out}")
        check(kv(m, "k") == stored, f"{route}: the record is {kv(m, 'k')}, expected {stored}")


def test_h08_a_deployer_cannot_grant_what_it_lacks():
    m = prepare()
    before = m.digest()
    dig = m.digests[0]
    full = {"route": "/api/x", "handler_op": 1, "module_sha256": dig, "kv_key": "k"}
    for rights, ns, grants in ((EXEC, NS_SRV, {"kv_read": True}), (EXEC | WRITE, NS_SRV | NS_KV, {"kv_read": True}), (EXEC | READ, NS_SRV | NS_KV, {"kv_write": True}),
                               (EXEC | READ | WRITE, NS_SRV | NS_KV, {"kv_read": True, "public": True}), (EXEC | READ, NS_SRV | NS_KV, {"kv_read": True, "plumb": True}),
                               (READ | WRITE | ADMIN, NS_SRV | NS_KV, {"kv_read": True})):
        r = m.mcp("service_deploy", {**full, **grants}, token=forge(m, word(rights, ns)))
        check(r.error and r.status in (403, 404), f"rights {rights} on {ns} granted {grants}: {r}")
        check(m.digest() == before, f"rights {rights} on {ns} with {grants} changed something")


def test_h08_plumbing_needs_the_flag_and_the_senders_rights():
    m = prepare()
    ports = {s["route"]: s["port"] for s in m.mcp("ns_walk", {"path": "/srv"}, token=m.token).data["services"]}
    send = lambda port, token: m.mcp("plumb", {"dst_port": port, "param": 2}, token=token)
    plumb = forge(m, word(WRITE, NS_PLUMB))
    check(not send(ports["/api/plumbed"], plumb).error, "a service with the plumb flag")
    for route in ("/api/public", "/api/private"):
        for token in (plumb, m.token):
            r = send(ports[route], token)
            check(r.error and r.status == 403, f"{route} took an event it was not deployed for: {r}")
    for rights, ns in ((WRITE, NS_PLUMB), (WRITE, NS_PLUMB | NS_KV), (WRITE | READ, NS_PLUMB)):
        r = send(ports["/api/plumbed-kv"], forge(m, word(rights, ns)))
        check(r.error and r.status == 403, f"rights {rights} on {ns} wrote /kv through a service: {r}")
        check(kv(m, "k") == "41", "the record changed")
    check(not send(ports["/api/plumbed-kv"], forge(m, word(READ | WRITE, NS_PLUMB | NS_KV))).error, "a sender with the rights")
    check(kv(m, "k") == "43", f"the event had no effect: {kv(m, 'k')}")
    for port in (9, 15, 16, 65535):
        check(send(port, m.token).status == 404, f"port {port} exists")


# --- H-13: the code a deployment names
def test_h13_the_digest_is_that_of_the_running_code():
    """A handler is a function of services/runtime/app_vm.bfc: the digest is that of its text and the number of the operation."""
    m = Machine()
    src = (ROOT / "services/runtime/app_vm.bfc").read_text()
    code = hashlib.sha256(re.search(r"^fn app_exec_node .*?(?=\n(?:;|fn |\n))", src, re.S | re.M).group(0).encode()).digest()
    want = [hashlib.sha256(code + struct.pack("<I", op)).hexdigest() for op in range(1, 8)]
    got = m.mcp("status", {"full": True}).data["service_handlers"]
    check(got == want, f"published digests {got[:2]}..., the source says {want[:2]}...")


def test_h13_a_deployment_must_name_the_right_code():
    m = prepare()
    before = m.digest()
    good = m.digests[0]
    base = {"route": "/api/x", "handler_op": 1}
    for value, want in ((m.digests[1], 422), ("0" * 64, 422), (good[:-1] + ("0" if good[-1] != "0" else "1"), 422), (good[:62], 400), (good + "00", 400),
                        ("", 400), ("g" * 64, 400), (None, 400), (1, 400), ([good], 400), (True, 400)):
        r = m.mcp("service_deploy", {**base, "module_sha256": value}, token=m.token)
        check(r.error and r.status == want, f"module_sha256 {value!r}: {r}")
    r = m.mcp("service_deploy", base, token=m.token)
    check(r.error and r.status == 400, f"no module_sha256: {r}")
    r = m.mcp("rcpu_eval", {"handler_op": 1, "module_sha256": m.digests[1]}, token=m.token)
    check(r.error and r.status == 422, f"rcpu with the digest of other code: {r}")
    check(m.digest() == before, "a refused deployment changed something")
    check(not m.mcp("rcpu_eval", {"handler_op": 1, "param": 1, "module_sha256": good}, token=m.token).error, "rcpu with the right digest")


def test_h13_code_and_entry_are_checked_again_before_every_run():
    m = prepare()
    call = lambda: get(m, "/api/public?param=3")[0]
    check(call() == 200, "the service works")
    at = entry(m, "/api/public")
    for off, data, what in ((0xA0, bytes(1), "digest"), (0xBF, bytes([int(m.digests[2][-2:], 16) ^ 1]), "last digest byte"), (0x04, struct.pack("<I", 1), "operation"), (0x04, struct.pack("<I", 99), "unknown operation"),
                            (0x14, struct.pack("<I", 200), "route length"), (0x18, struct.pack("<I", 64), "key length"), (0x1C, struct.pack("<I", 1 | 16), "flags"),
                            (0x1C, struct.pack("<I", 1 | 4), "a KV flag without a key")):
        old = bytes(m.sim.cpu.mem_read(at + off, len(data)))
        m.sim.cpu.mem_write(at + off, data)
        st = call()
        m.sim.cpu.mem_write(at + off, old)
        check(st in (404, 422), f"an entry with a changed {what} ran: {st}")
        check(call() == 200, f"after restoring the {what}")


def test_h13_self_declared_verdicts_are_refused():
    m = prepare()
    before = m.digest()
    for claim in ("bf2_valid", "proven_total", "forbidden_effect", "sig_valid"):
        for value in (True, False, None, 1, "true"):
            r = m.deploy("/api/x", 1, **{claim: value})
            check(r.error and r.status == 400, f"deploy with {claim}={value}: {r}")
            r = m.mcp("rcpu_eval", {"handler_op": 1, "param": 1, claim: value}, token=m.token)
            check(r.error and r.status == 400, f"rcpu with {claim}={value}: {r}")
            r = m.mcp("system_power", {"action": "ab_upgrade", claim: value}, token=m.token)
            check(r.error and r.status == 400, f"ab_upgrade with {claim}={value}: {r}")
    for args, want in (({"action": "ab_upgrade"}, 501), ({"action": "ab_upgrade", "version": 2}, 400)):
        check(m.mcp("system_power", args, token=m.token).status == want, f"{args} was accepted")
        check(m.http("POST", "/_adamant/power", args, token=m.token)[0] == want, f"{args} was accepted over REST")
    check(m.digest() == before and not m.sim.psci_calls, "a refused request changed something")


# --- M-14: flags are true or false, numbers are numbers
def test_m14_only_true_and_false_are_flags():
    m = prepare()
    before = m.digest()
    dig = m.digests[0]
    wrong = ("true", "false", 1, 0, "", None, [], {}, [True], {"a": True}, 1.0)
    deploy = {"route": "/api/x", "handler_op": 1, "module_sha256": dig, "kv_key": "k", "kv_read": True}
    calls = [("service_deploy", deploy, f) for f in ("public", "plumb", "kv_read", "kv_write", "commit")]
    calls += [(tool, args, "commit") for tool, args in (
        ("put_file", {"path": "/x.txt", "content": "x"}), ("delete_file", {"path": "/index.html"}), ("kv_put", {"key": "k", "value": "1"}),
        ("configure", {"cache_mode": 1}), ("firewall_rule", {"syn_burst_cap": 99}), ("system_power", {"action": "reboot"}), ("tls_cert", {"cert_list_hex": m.cert}))]
    calls += [("configure", {}, f) for f in ("csp_strict", "firewall_enabled")]
    for tool, args, flag in calls:
        for value in wrong:
            r = m.mcp(tool, {**args, flag: value}, token=m.token)
            check(r.error and r.status == 400, f"{tool} with {flag}={value!r}: {r}")
            check(m.digest() == before, f"{tool} with {flag}={value!r} changed something")
    for body in (b'{"cache_mode":1,"commit":TRUE}', b'{"cache_mode":1,"commit":tru}', b'{"cache_mode":1,"commit":truex}', b'{"cache_mode":1,"commit":true,"commit":false}',
                 b'{"cache_mode":1,"c\\u006fmmit":true}', b'{"cache_mode":01}', b'{"cache_mode":1e0}', b'{"cache_mode":-1}', b'{"cache_mode":4}', b'{"cache_mode":4294967297}'):
        st, _, out = m.http("POST", "/_adamant/config", body, token=m.token)
        check(st in (400, 422) and m.digest() == before, f"REST config {body}: {st} {out[:100]!r}")
    check(not m.sim.psci_calls, "a malformed request reached the power interface")


def test_m14_malformed_deployments():
    m = prepare()
    before = m.digest()
    good = {"route": "/api/x", "handler_op": 1, "module_sha256": m.digests[0]}
    for change in ({"route": "/api/"}, {"route": "/apix/n"}, {"route": "api/n"}, {"route": "/api/" + "r" * 60}, {"route": 5}, {"route": None}, {"handler_op": 0}, {"handler_op": 8},
                   {"handler_op": -1}, {"handler_op": 257}, {"handler_op": "1"}, {"handler_op": 1.5}, {"handler_op": 1 << 32 | 1}, {"kv_key": "k"}, {"kv_key": "", "kv_read": True},
                   {"kv_read": True}, {"kv_key": "k" * 64, "kv_read": True}, {"kv_key": 3, "kv_read": True}, {"kv_key": None, "kv_read": True}):
        r = m.mcp("service_deploy", {**good, **change}, token=m.token)
        check(r.error and r.status in (400, 422), f"deployment with {change}: {r}")
        check(m.digest() == before, f"deployment with {change} changed something")
    for missing in good:
        r = m.mcp("service_deploy", {k: v for k, v in good.items() if k != missing}, token=m.token)
        check(r.error and r.status == 400, f"deployment without {missing}: {r}")


def test_m14_service_parameters():
    m = prepare()
    for q in ("param=", "param=-1", "param=+1", "param=1x", "param=0x10", "param=1234567890123456789", "param=1&param=2", "fault=2", "fault=1&fault=0", "fault=", "param=1&fault=true",
              "param=%31", "a=" + "b" * 600 + "&param=1"):
        st, _ = get(m, "/api/public?" + q, m.token)
        check(st in (400, 414), f"query {q[:40]!r}: {st}")
    for q, want in (("param=7", 7), ("param=123456789012345678", 123456789012345678), ("x=1&param=7", 7), ("params=9&param=7", 7), ("param=7&", 7), ("", 0), ("xparam=3", 0)):
        st, out = get(m, "/api/none7?" + q, m.token)
        check(st == 404, "no such service yet")
    check(not m.deploy("/api/none7", 6, public=True).error, "deploying")
    for q, want in (("param=7", 7), ("param=123456789012345678", 123456789012345678), ("x=1&param=7", 7), ("params=9&param=7", 7), ("param=7&", 7), ("", 0), ("xparam=3", 0)):
        st, out = get(m, "/api/none7?" + q)
        check(st == 200 and out["result"] == want, f"query {q!r}: {st} {out}")
    for body, want in ((b'{"param":7}', 200), (b'{}', 200), (b'{"param":"7"}', 400), (b'{"param":7.0}', 400), (b'{"param":7,"param":8}', 400), (b'[7]', 400), (b'param=7', 400), (b'{"param":7}x', 400)):
        st, _, out = m.http("POST", "/api/none7", body)
        check(st == want, f"POST {body!r}: {st} {out[:80]!r}")
    check(m.http("POST", "/api/none7?param=1", b'{"param":7}')[0] == 400, "param in the query and in the body")


# --- execution reports
def test_h08_fuel_and_isolation_failures_are_reported():
    m = prepare()
    if PROGRAM:                     # services are part of it, and none of it runs without isolation
        m.poke_state("CPU_EL0_READY", bytes(4))
        for ask in (lambda: get(m, "/api/public?param=1")[0], lambda: m.mcp("rcpu_eval", {"handler_op": 1, "param": 1}, token=m.token).http):
            check(ask() == 500, "a service ran without isolation")
        return
    m.poke_state("CPU_EL0_READY", bytes(4))
    check(get(m, "/api/public?param=1")[0] == 503, "a service ran without isolation")
    r = m.mcp("rcpu_eval", {"handler_op": 1, "param": 1}, token=m.token)
    check(r.error and r.status == 503, f"rcpu without isolation: {r}")
    check(m.acp(4, arg0=1, arg1=1, token=m.token)[0] == 503, "ACP RCPU without isolation")
    r = m.mcp("plumb", {"dst_port": 2, "param": 1}, token=m.token)
    check(r.error and r.status == 503, f"plumb without isolation: {r}")


def test_h08_a_result_that_cannot_be_stored_is_an_error():
    m = prepare()
    check(not m.deploy("/api/count", 2, kv_key="count", kv_read=True, kv_write=True).error, "deploying")
    n = 0
    while not m.mcp("kv_put", {"key": f"fill{n}", "value": "x", "commit": True}, token=m.token).error:
        n += 1
        check(n < 100, "the KV table never fills up")
    st, out = get(m, "/api/count", m.token)
    check(st == 507 and out["ok"] is False, f"a counter that was not stored: {st} {out}")
    r = m.mcp("rcpu_eval", {"handler_op": 2, "kv_key": "count"}, token=m.token)
    check(r.error and r.status == 507, f"rcpu result that was not stored: {r}")
