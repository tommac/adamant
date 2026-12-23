"""The three findings that were fixed before this review closed (F-01, F-02, F-03) stay fixed."""
from harness import *


def test_f01_status_hides_the_instance_id_from_seals():
    m = Machine()
    m.claim()
    cap = m.seal(NS_WEB, READ)
    for path in ("/_adamant/health", "/_adamant/status", "/_baifai/status"):
        st, _, body = m.http("GET", path, token=cap)
        check(INSTANCE_ID.encode() not in body, f"{path} disclosed the instance id to a seal ({st})")


def test_f02_rest_checks_the_right_of_each_operation():
    m = Machine()
    m.claim()
    cap = m.seal(NS_WEB, READ)
    before = m.digest()
    for method, sub, body in (("POST", "/commit", b"{}"), ("POST", "/rollback", b"{}"), ("PUT", "/kv/x", b"1"), ("GET", "/kv/x", b""),
                              ("POST", "/power", b'{"action":"shutdown"}'), ("PUT", "/site/x.html", b"x"), ("DELETE", "/site/index.html", b"")):
        st, _, out = m.http(method, "/_adamant" + sub, body, token=cap)
        check(st in (403, 404), f"{method} {sub} answered {st} to a read-only /web seal: {out[:120]!r}")
    check(m.digest() == before, "a refused request changed state")
    check(not m.sim.psci_calls, "a refused request reached PSCI")


def test_f03_a_delegated_admin_cannot_rotate_the_root_token():
    m = Machine()
    owner = m.claim()
    cap = m.seal(255, 255)
    st, _, _ = m.http("POST", "/_adamant/config", {"rotate_token": "stolen-owner-token-0001"}, token=cap)
    check(st == 403, f"a seal rotated the owner token: {st}")
    st, _, _ = m.http("GET", "/_adamant/status", token=owner)
    check(st == 200, f"the owner token no longer works: {st}")
