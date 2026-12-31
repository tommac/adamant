"""The network from the attacker's side: metadata client, TCP, ARP, DHCP, checksums and a lying ENA device
(H-04, H-10, H-16, M-01, M-02, M-03, M-13, L-01)."""
import hashlib
import random
import time

from harness import *

GET = b"GET / HTTP/1.1\r\nHost: adamant.local\r\n\r\n"
FIN, SYN, RST, PSH, ACK, URG = (1 << i for i in range(6))
EVIL_MAC = bytes.fromhex("0200000000ee")
M32 = 0xFFFFFFFF


# --- frames
def seg(src=CLIENT_IP, sport=5555, dport=80, seq=1000, ack=0, flags=SYN, data=b"", window=65535, dst=OUR_IP, src_mac=GW_MAC, dst_mac=OUR_MAC):
    return build_tcp_pkt(src_mac, dst_mac, src, dst, sport, dport, seq, ack, flags, data, window)


def ip4(proto: int, payload: bytes, frag: int = 0x4000, src=CLIENT_IP, dst=OUR_IP, dst_mac=OUR_MAC, bad_header=False) -> bytes:
    h = struct.pack(">BBHHHBBHII", 0x45, 0, 20 + len(payload), 7, frag, 64, proto, 0, src, dst)
    c = inet_checksum(h) ^ (0x0101 if bad_header else 0)
    return dst_mac + GW_MAC + b"\x08\x00" + h[:10] + struct.pack(">H", c) + h[12:] + payload


def echo(data: bytes = b"adamant ping", kind: int = 8, code: int = 0, bad=0) -> bytes:
    p = struct.pack(">BBHHH", kind, code, 0, 0x77, 1) + data
    return p[:2] + struct.pack(">H", inet_checksum(p) ^ bad) + p[4:]


def edit(frame: bytes, off: int, data: bytes) -> bytes:
    return frame[:off] + data + frame[off + len(data) :]


def refit(frame: bytes) -> bytes:
    """Correct IPv4 and TCP checksums after an edit."""
    f = bytearray(frame)
    f[24:26] = b"\0\0"
    f[24:26] = struct.pack(">H", inet_checksum(bytes(f[14:34])))
    f[50:52] = b"\0\0"
    pseudo = bytes(f[26:34]) + struct.pack(">HH", 6, len(f) - 34)
    f[50:52] = struct.pack(">H", inet_checksum(pseudo + bytes(f[34:])))
    return bytes(f)


def arp(oper: int, sha: bytes, spa: int, tha: bytes, tpa: int, dst: bytes = OUR_MAC, src: bytes | None = None) -> bytes:
    return dst + (src or sha) + b"\x08\x06" + struct.pack(">HHBBH", 1, 0x0800, 6, 4, oper) + sha + struct.pack(">I", spa) + tha + struct.pack(">I", tpa)


def tcp_out(sent: list[bytes], dport: int | None = None) -> list[Seg]:
    out = [Seg(f) for f in sent if len(f) >= 54 and f[12:14] == b"\x08\x00" and f[23] == 6]
    return [s for s in out if dport is None or s.dport == dport]


def pings(m: Machine) -> bool:
    return any(f[12:14] == b"\x08\x00" and f[23] == 1 and f[34] == 0 for f in m.exchange(ip4(1, echo())))


def answers(m: Machine) -> None:
    st, _, body = m.http("GET", "/", tls=False)
    check(st == 200 and body, f"the machine no longer serves requests: {st}")
    check(not m.sim.cpu.halted, "the kernel halted")


def credential(m: Machine) -> bytes:
    """Every place where a root credential can live."""
    parts = [("ST_AUTH_READY", 4), ("ST_TOK_LO", 8), ("ST_TOK_HI", 8), ("ST_ROOT_VERIFIER", 32), ("ST_AUTH_MODE", 4)]
    return b"".join(m.state_bytes(n, k) for n, k in parts if n in EQU)


def iid(m: Machine) -> bytes:
    return m.state_bytes("ST_IID_STR", 64).split(b"\0")[0][: m.state("ST_IID_LEN")]


def with_imds(fault, **kw) -> Machine:
    m = Machine(boot=False, **kw)
    m.boot(lambda sim: setattr(sim, "imds_fault", fault))
    return m


def http_reply(m_or_reply, raw: bytes) -> bytes:
    """The metadata service's reply frame with another HTTP message in it."""
    f = m_or_reply
    ip = f[14:34]
    g = f[:14] + ip[:2] + struct.pack(">H", 40 + len(raw)) + ip[4:] + f[34:54] + raw
    return refit(g)


def ok_body(body: bytes, extra: bytes = b"") -> bytes:
    return b"HTTP/1.1 200 OK\r\nContent-Length: %d\r\n%s\r\n" % (len(body), extra) + body


# ============================================================ H-04: metadata never makes a credential
def test_h04_metadata_never_creates_a_credential():
    evil = "attacker-chosen-token-000001"
    asked = []
    m = Machine(boot=False, user_data=f"#!/bin/sh\nADAMANT_TOKEN={evil}\nBAIFAI_TOKEN={evil}\n".encode())
    m.boot(lambda sim: setattr(sim, "imds_fault", lambda what, reply: asked.append(what) and None))
    check(iid(m) == INSTANCE_ID.encode(), f"the instance id is not shown: {iid(m)!r}")
    check(not any("user-data" in a for a in asked), "the kernel fetched user data")
    check(m.only_console_credential(), "bring-up installed a credential")
    for tls in (True, False):
        st, _, _ = m.http("GET", "/_adamant/status", token=evil, tls=tls)
        check(st in (401, 403), f"a token from user data was accepted: {st}")
        st, _, _ = m.http("POST", "/_adamant/config", {"rotate_token": "attacker-owner-token-0001"}, token=evil, tls=tls)
        check(st in (401, 403), f"a token from user data rotated the root token: {st}")


FORGED_ID = b"i-0bad0bad0bad0bad0"


def forgeries(reply: bytes, payload: bytes) -> dict[str, bytes]:
    """What an attacker who misses one fact can send in place of `reply`."""
    s = Seg(reply)
    raw = {k: v for k, v in dict(src=IMDS_IP, sport=80, dport=s.dport, seq=s.seq, ack=s.ack, flags=s.flags, data=payload).items()}

    def but(**kw):
        return seg(**{**raw, **kw})

    good = but()
    out = {
        "source port": but(sport=81), "our port": but(dport=(s.dport + 1) & 0xFFFF), "source address": but(src=IMDS_IP - 1),
        "ack - 1": but(ack=s.ack - 1), "ack + 1": but(ack=s.ack + 1), "ack 0": but(ack=0), "no ACK flag": but(flags=s.flags & ~ACK),
        "RST with a wrong ack": but(flags=RST | ACK, ack=s.ack + 7, seq=s.seq + 9, data=b""),
        "TCP checksum": edit(good, 50, bytes([good[50] ^ 0x55])), "IP checksum": edit(good, 24, bytes([good[24] ^ 0x55])),
        "a fragment": refit(edit(good, 20, b"\x20\x00")), "our own MAC as the source": but(src_mac=OUR_MAC),
        "another destination": but(dst=OUR_IP + 1), "another MAC": but(dst_mac=EVIL_MAC),
    }
    return out


def test_h04_a_forged_syn_ack_does_not_win_the_race():
    names = list(forgeries(seg(), b""))
    names += ["SYN|ACK|FIN", "SYN|ACK with data", "SYN only"]
    for name in names:
        seen = []

        def fault(what, reply, name=name):
            if what != "SYN":
                return None
            s = Seg(reply)
            f = {**forgeries(reply, b""), "SYN|ACK|FIN": seg(IMDS_IP, 80, s.dport, 5, s.ack, SYN | ACK | FIN),
                 "SYN|ACK with data": seg(IMDS_IP, 80, s.dport, 5, s.ack, SYN | ACK, b"x" * 9), "SYN only": seg(IMDS_IP, 80, s.dport, 5, s.ack, SYN)}[name]
            seen.append(1)
            follow = seg(IMDS_IP, 80, s.dport, 6, s.ack, PSH | ACK | FIN, ok_body(FORGED_ID))
            return [f, follow, reply]

        m = with_imds(fault)
        check(seen, "the metadata client never connected")
        check(iid(m) == INSTANCE_ID.encode(), f"forged SYN-ACK ({name}): the instance id became {iid(m)!r}")
        check(m.only_console_credential(), f"forged SYN-ACK ({name}) left a credential")


def test_h04_a_forged_response_does_not_win_the_race():
    names = [n for n in forgeries(seg(), b"")] + ["seq - 1", "seq + 1", "seq far away", "SYN set"]
    for name in names:
        def fault(what, reply, name=name):
            if what == "SYN":
                return None
            s = Seg(reply)
            body = b"FORGEDFORGEDFORGEDFORGED" if what.startswith("PUT") else FORGED_ID
            base = dict(src=IMDS_IP, sport=80, dport=s.dport, seq=s.seq, ack=s.ack, flags=s.flags, data=ok_body(body))
            extra = {"seq - 1": {"seq": s.seq - 1}, "seq + 1": {"seq": s.seq + 1}, "seq far away": {"seq": s.seq + 0x40000000}, "SYN set": {"flags": s.flags | SYN}}
            f = seg(**{**base, **extra[name]}) if name in extra else forgeries(reply, ok_body(body))[name]
            return [f, reply]

        m = with_imds(fault)            # the simulated service insists on its own token in the second request
        check(iid(m) == INSTANCE_ID.encode(), f"forged response ({name}): the instance id became {iid(m)!r}")


def test_h04_answers_after_the_first_change_nothing():
    late = []

    def fault(what, reply):
        s = Seg(reply)
        nxt = s.seq + len(s.data) + (s.flags & 1)
        if what != "SYN":
            late.append(seg(IMDS_IP, 80, s.dport, s.seq, s.ack, PSH | ACK | FIN, ok_body(FORGED_ID)))
            late.append(seg(IMDS_IP, 80, s.dport, nxt, s.ack, PSH | ACK, ok_body(FORGED_ID)))
        return [reply, *late]           # everything said so far again, on this and on every earlier connection

    m = with_imds(fault)
    check(iid(m) == INSTANCE_ID.encode(), f"a second response replaced the id: {iid(m)!r}")
    before = credential(m), iid(m), m.state_bytes("ST_IMDS_TOK_STR", 64)
    sent = m.exchange(*late)
    check((credential(m), iid(m), m.state_bytes("ST_IMDS_TOK_STR", 64)) == before, "a response after bring-up changed state")
    check(not sent, f"a response after bring-up was answered: {tcp_out(sent)}")


BAD_HTTP = {
    "404": b"HTTP/1.1 404 Not Found\r\nContent-Length: %d\r\n\r\n%s", "201": b"HTTP/1.1 201 Created\r\nContent-Length: %d\r\n\r\n%s",
    "200 in the reason of an error": b"HTTP/1.1 500 200 OK\r\nContent-Length: %d\r\n\r\n%s", "HTTP/1.0": b"HTTP/1.0 200 OK\r\nContent-Length: %d\r\n\r\n%s",
    "no status line": b"Content-Length: %d\r\n\r\n%s", "2000": b"HTTP/1.1 2000 OK\r\nContent-Length: %d\r\n\r\n%s",
    "a repeated length": b"HTTP/1.1 200 OK\r\nContent-Length: %d\r\nContent-Length: 19\r\n\r\n%s",
    "a list of lengths": b"HTTP/1.1 200 OK\r\nContent-Length: %d, 19\r\n\r\n%s", "a sign": b"HTTP/1.1 200 OK\r\nContent-Length: +%d\r\n\r\n%s",
    "hex": b"HTTP/1.1 200 OK\r\nContent-Length: 0x%x\r\n\r\n%s", "chunked": b"HTTP/1.1 200 OK\r\nContent-Length: %d\r\nTransfer-Encoding: chunked\r\n\r\n%s",
    "a folded line": b"HTTP/1.1 200 OK\r\nContent-Length: %d\r\n x: y\r\n\r\n%s", "a bare LF": b"HTTP/1.1 200 OK\nContent-Length: %d\n\n%s",
    "a header without a name": b"HTTP/1.1 200 OK\r\nContent-Length: %d\r\n: x\r\n\r\n%s", "a space before the colon": b"HTTP/1.1 200 OK\r\nContent-Length : %d\r\n\r\n%s",
    "a control byte": b"HTTP/1.1 200 OK\r\nContent-Length: %d\r\nA: \x01\r\n\r\n%s",
}


def test_h04_malformed_responses_fail_the_step():
    def run(step, name, raw):
        tried = []

        def fault(what, reply):
            if not what.startswith(step):
                return None
            tried.append(1)
            return [http_reply(reply, raw)]

        m = with_imds(fault)
        check(tried, f"{name}: the step was never reached")
        check(iid(m) == b"", f"{name} was accepted: instance id {iid(m)!r}")
        check(len(tried) == 1, f"{name}: a malformed answer was asked for {len(tried)} times")
        check(m.only_console_credential(), f"{name} left a credential")

    good_id, good_token = INSTANCE_ID.encode(), IMDS_TOKEN.encode()
    for name, tpl in BAD_HTTP.items():
        run("GET", name, tpl % (len(good_id), good_id))
    run("GET", "no length", b"HTTP/1.1 200 OK\r\nConnection: close\r\n\r\n" + good_id)
    run("GET", "a body shorter than announced", b"HTTP/1.1 200 OK\r\nContent-Length: 19\r\n\r\n" + good_id[:-1])
    run("GET", "a body longer than announced", b"HTTP/1.1 200 OK\r\nContent-Length: 19\r\n\r\n" + good_id + b"0")
    for body in (b"", b"i-", b"i-0ad4a2027beac0ef", b"i-0ad4a2027beac0ef12", b"i-0AD4A2027BEAC0EF1", b"i-0ad4a2027beac0ef\n", b"x-0ad4a2027beac0ef1",
                 b"i-<b>ad4a2027be</b>", b"i-0ad4a2027beac0\"}x"):
        run("GET", f"the id {body!r}", ok_body(body))
    for body in (b"", b"short", b"A" * 15, b"A" * 121, b"A" * 1000, b"AAAAAAAAAAAAAAAAAAAA\r\nX: y", b"AAAAAAAAAAAAAAAA AAAA", b"AAAAAAAAAAAAAAAA\0AAA", b"AAAAAAAAAAAAAAAA\xffAAA"):
        run("PUT", f"the token {body[:24]!r} of {len(body)} bytes", ok_body(body))


def test_h04_a_correct_response_is_read_however_it_is_cut():
    def cut(sizes, head):
        def fault(what, reply):
            if what == "SYN":
                return None
            s = Seg(reply)
            raw = head % len(s.data.split(b"\r\n\r\n", 1)[1]) + s.data.split(b"\r\n\r\n", 1)[1]
            out, off, n = [], 0, 0
            while off < len(raw):
                k = sizes[n % len(sizes)]
                last = off + k >= len(raw)
                out.append(seg(IMDS_IP, 80, s.dport, s.seq + off, s.ack, PSH | ACK | (FIN if last else 0), raw[off : off + k]))
                off, n = off + k, n + 1
            return out
        return fault

    for sizes in ((1,), (7, 1, 30), (1400,)):
        for head in (b"HTTP/1.1 200 OK\r\nContent-Length: %d\r\n\r\n", b"HTTP/1.1 200 OK\r\nServer: EC2ws\r\ncontent-length:%d\r\nX: \r\nConnection: close\r\n\r\n"):
            m = with_imds(cut(sizes, head))
            check(iid(m) == INSTANCE_ID.encode(), f"segments of {sizes} bytes: instance id {iid(m)!r}")


def test_h04_ports_and_sequence_numbers_are_unpredictable():
    ports, isns = [], []
    for _ in range(8):
        m = Machine(boot=False)

        def prep(sim):
            sim.tx_log = []

        m.boot(prep)
        syns = [s for s in tcp_out(m.sim.tx_log) if s.dst == IMDS_IP and s.flags == SYN][:2]
        ports += [s.sport for s in syns]
        isns += [s.seq for s in syns]
    check(len(isns) == 16, f"expected two connections per boot, saw {len(isns)}")
    check(all(p >= 49152 for p in ports) and len(set(ports)) >= 14, f"source ports repeat: {ports}")
    gaps = [min((a - b) & M32, (b - a) & M32) for i, a in enumerate(isns) for b in isns[:i]]
    check(len(set(isns)) == len(isns) and sum(g > 1 << 26 for g in gaps) > 0.9 * len(gaps), f"sequence numbers lie close together: {[hex(i) for i in isns]}")


def late_service(down, seconds: float, arp: bool = False) -> tuple[Machine, list[float]]:
    """A machine whose metadata service (or gateway) answers with down(request, reply) for `seconds` after it was first asked, and when
    the machine opened its connections. Returns once the id is known, or after 12 s without it."""
    first, syns = [], []

    def fault(what, reply):
        now = time.monotonic()
        first.append(now)
        if what == "SYN":
            syns.append(now)
        return down(what, reply) if now - first[0] < seconds else None

    m = Machine(boot=False)
    m.boot(lambda sim: setattr(sim, "vpc_fault" if arp else "imds_fault", fault))
    answers(m)                      # it serves, whether the id is known or not
    end = time.monotonic() + 12
    while not iid(m) and time.monotonic() < end:
        m.sim.run_for(0.2)
    return m, syns


def knows_its_id(m: Machine, name: str) -> None:
    check(iid(m) == INSTANCE_ID.encode(), f"{name}: the instance id is {iid(m)!r}")
    console = m.sim.uart_out.decode("latin-1")
    check(console.count(" iid=" + INSTANCE_ID + "\r\n") == 1, f"{name}: the console does not show the id once:\n{console}")
    check(not any(m.state_bytes("ST_IMDS_TOK_STR", 128)) and not any(m.state_bytes("ST_IMDS_BUF", 128)), f"{name}: the session token was kept")
    check(m.only_console_credential(), f"{name} left a credential")
    m.claim()
    st, _, body = m.http("GET", "/_adamant/status", token=m.token)
    check(st == 200 and json.loads(body)["instance_id"] == INSTANCE_ID, f"{name}: the owner does not see the id: {st} {body[:300]!r}")


def refused(reply: bytes) -> list[bytes]:
    s = Seg(reply)
    return [seg(IMDS_IP, 80, s.dport, 0, s.ack, RST | ACK)]


def test_h04_a_service_that_is_not_up_yet_is_asked_again():
    """On EC2 the first questions of a start can fail (25 December 2026, twice). The machine then had no id until its next start."""
    for name, down, seconds, arp in (
        ("refused for 1 s", lambda what, reply: refused(reply), 1, False), ("refused for 2 s", lambda what, reply: refused(reply), 2, False),
        ("silent for 2 s", lambda what, reply: [], 2, False), ("no gateway for 2 s", lambda what, reply: [], 2, True),
    ):
        m, _ = late_service(down, seconds, arp)
        knows_its_id(m, name)


def test_h04_an_error_answer_is_not_the_last_word():
    empty = b"HTTP/1.1 %s\r\nContent-Length: 0\r\n\r\n"
    for name, step, raw in (("503 for the token", "PUT", empty % b"503 Service Unavailable"), ("404 for the id", "GET", empty % b"404 Not Found")):
        m, syns = late_service(lambda what, reply: [http_reply(reply, raw)] if what.startswith(step) else None, 1)
        knows_its_id(m, name)
        gaps = [b - a for a, b in zip(syns, syns[1:])]
        check(max(gaps) > 3, f"{name}: asked again after {max(gaps):.2f} s")


def test_h04_a_silent_metadata_service_does_not_hold_the_boot():
    asked = []
    m = with_imds(lambda what, reply: asked.append(what) or [])
    check(iid(m) == b"" and m.only_console_credential(), "an id or a credential appeared without an answer")
    check(len(asked) <= 2, f"the boot waited for {len(asked)} connections of 0.8 s")
    answers(m)
    m.scale_clock(100)              # two minutes in a little more than one second
    end = time.monotonic() + 60
    while m.state("ST_IMDS_TRIES") and time.monotonic() < end:
        m.sim.run_for(0.2)
    m.sim.run_for(0.5)
    total = len(asked)
    m.sim.run_for(1)
    check(12 < total <= 40 and len(asked) == total, f"{total} connections, then {len(asked) - total} more")
    check(iid(m) == b"" and m.only_console_credential(), "an id or a credential appeared without an answer")
    check(m.state("ST_IMDS_CONN_ST") == 0, "a connection is still open")
    answers(m)


def test_h04_the_metadata_address_never_reaches_the_server():
    m = Machine()
    for dport in (80, 443, 8080):
        for flags in (SYN, SYN | ACK, ACK, PSH | ACK, FIN | ACK, RST, 0):
            sent = m.exchange(seg(IMDS_IP, 80, dport, 1000, 2000, flags, GET if flags & PSH else b""))
            check(not sent, f"169.254.169.254 got an answer to flags {flags:#x} on port {dport}: {tcp_out(sent)}")
            check(not m.slots(), f"169.254.169.254 opened a slot with flags {flags:#x}")


# ============================================================ H-10: blind TCP
def test_h10_blind_requests_never_reach_http():
    m = Machine()
    owner = m.claim()
    evil = b'POST /_adamant/kv/blind HTTP/1.1\r\nHost: x\r\nAuthorization: Bearer ' + owner.encode() + b"\r\nContent-Length: 1\r\n\r\n1"
    before, rng = m.digest(), random.Random(4)
    for n, guess in enumerate(("zero", "iss", "iss+2", "iss+1-65536", "iss+0x80000000", *["random"] * 20)):
        c = m.tcp(80, src_ip=0x0B000001 + n)
        sa = tcp_out(m.exchange(c.frame(SYN, ack=0)), c.sport)
        check(len(sa) == 1 and sa[0].flags == SYN | ACK, f"no SYN-ACK: {sa}")
        iss = sa[0].seq
        ack = {"zero": 0, "iss": iss, "iss+2": iss + 2, "iss+1-65536": iss - 65535, "iss+0x80000000": iss + 0x80000000}.get(guess, rng.getrandbits(32)) & M32
        sent = m.exchange(c.frame(ACK, seq=c.seq + 1, ack=ack), c.frame(PSH | ACK, evil, seq=c.seq + 1, ack=ack), c.frame(PSH | ACK | FIN, evil, seq=c.seq + 1, ack=ack))
        check(not any(s.data for s in tcp_out(sent)), f"the request was answered with ACK {guess}")
        check(all(s.flags & RST for s in tcp_out(sent)), f"the forged ACK {guess} drew {tcp_out(sent)}")
        check([s["state"] for s in m.slots() if s["port"] == c.sport] in ([1], []), f"ACK {guess} finished the handshake")
        c.send(RST, seq=c.seq + 1)      # frees the slot: the next SYN does not replace a handshake under way
    check(m.digest() == before, "a blind request changed state")
    r = m.mcp("kv", {"op": "get", "key": "blind"}, token=owner)
    check("1" != r.data.get("value") if isinstance(r.data, dict) else True, f"the blind write arrived: {r}")
    answers(m)


def test_h10_no_ack_flag_no_data():
    m = Machine()
    c = m.tcp(80)
    sa = c.send(SYN, ack=0)[0]
    for flags in (PSH, 0, FIN, URG):
        sent = m.exchange(c.frame(flags, GET, seq=c.seq + 1, ack=sa.seq + 1))
        check(not any(s.data for s in tcp_out(sent)), f"data without ACK (flags {flags:#x}) was answered")
    check([s["state"] for s in m.slots()] == [1], f"data without ACK changed the connection: {m.slots()}")


def test_h10_server_sequence_numbers_are_unpredictable():
    isns = []
    for boot in range(3):
        m = Machine()
        for n in range(48):
            c = m.tcp(80 if n % 2 else 443, sport=20000 + n)
            isns.append(c.send(SYN, ack=0)[0].seq)
            c.send(RST, seq=c.seq + 1)
        check(not m.slots(), f"the resets did not free the slots: {len(m.slots())}")
    check(len(set(isns)) == len(isns), "a sequence number was used twice")
    near = [min((a - b) & M32, (b - a) & M32) for a, b in zip(isns, isns[1:])]
    # random numbers give 1.1 on average and more than 10 once in 30 million runs; a counter gives all 143
    check(sum(g < 1 << 24 for g in near) <= 10, f"neighbours differ by little: {sorted(near)[:8]}")
    check(len({i >> 24 for i in isns}) > 80, f"the high byte takes only {len({i >> 24 for i in isns})} values")
    bits = [sum(i >> b & 1 for i in isns) / len(isns) for b in range(32)]
    check(all(0.3 < b < 0.7 for b in bits), f"biased bits: {[round(b, 2) for b in bits]}")
    # the difference of two connections' numbers must not carry over to the next boot
    a, b = isns[:48], isns[48:96]
    check(len({(x - y) & M32 for x, y in zip(a, b)}) > 40, "two boots give the same sequence numbers up to an offset")


def in_state(m: Machine, state: int, port: int = 80) -> "Tcp":
    c = m.tcp(port)
    if state == 1:
        sa = c.send(SYN, ack=0)[0]
        c.seq, c.ack = c.seq + 1, (sa.seq + 1) & M32
        return c
    c.connect()
    if state == 3:
        c.window = 0                    # nothing may be sent, so the response and our FIN stay pending ...
        got = c.push(GET)
        c.window = 65535                # ... until the window opens; everything is sent and never acknowledged
        c.ack = got[0].seq if got else c.ack
        first = c.send(ACK)
        for _ in range(8):
            if [s for s in m.slots() if s["port"] == c.sport and s["state"] == 3]:
                break
            data = [s for s in first if s.data]
            c.ack = (c.ack + sum(len(s.data) for s in data)) & M32
            first = c.send(ACK)
    now = [s["state"] for s in m.slots() if s["port"] == c.sport]
    check(now == [state], f"the test could not reach state {state}: {now}")
    return c


def test_h10_rst_matrix():
    m = Machine()
    for state in (1, 2, 3):
        for name, off, alive, challenge in (("exact", 0, False, False), ("+1", 1, True, True), ("inside the window", 30000, True, True),
                                            ("the last byte of the window", 65534, True, True), ("just past the window", 65535, True, False),
                                            ("-1", -1, True, False), ("far away", 0x50000000, True, False)):
            for flags in (RST, RST | ACK):
                c = in_state(m, state)
                nxt = [s for s in m.slots() if s["port"] == c.sport][0]
                got = c.send(flags, seq=(c.seq + off) & M32)
                live = [s for s in m.slots() if s["port"] == c.sport]
                check(bool(live) == alive, f"state {state}, RST {name}: the connection is {'alive' if live else 'gone'}")
                acks = [s for s in got if s.flags == ACK and not s.data]
                check(bool(acks) == challenge, f"state {state}, RST {name}: {got}")
                check(not any(s.flags & RST for s in got), "a reset was answered with a reset")
                if live:
                    check((live[0]["state"], live[0]["rcv"]) == (nxt["state"], nxt["rcv"]), f"RST {name} changed the connection: {nxt} -> {live[0]}")
                    if acks:
                        check(acks[0].seq == nxt["nxt"] and acks[0].ack == nxt["rcv"], f"the challenge ACK is wrong: {acks[0]} for {nxt}")
                    c.send(RST)
                check(not m.slots(), f"slots leak: {m.slots()}")


def test_h10_syn_on_a_live_connection_draws_one_challenge_ack():
    m = Machine()
    for flags in (SYN, SYN | ACK, SYN | FIN, SYN | PSH | ACK):
        for off in (0, 5, 70000, -9):
            c = in_state(m, 2)
            nxt = [s for s in m.slots() if s["port"] == c.sport][0]
            sent = tcp_out(m.exchange(*[c.frame(flags, GET if flags & PSH else b"", seq=(c.seq + off) & M32)] * 10), c.sport)
            check(len(sent) == 1 and sent[0].flags == ACK and sent[0].ack == nxt["rcv"], f"flags {flags:#x} at {off:+}: {sent}")
            check(c.alive(), f"a SYN (flags {flags:#x}) broke the connection")
    check(not m.slots(), f"slots leak: {m.slots()}")


def test_h10_ack_numbers_outside_what_was_sent_are_refused():
    m = Machine()
    for off, ok in ((1, False), (100, False), (0x7FFFFFFF, False), (0x80000000, False), (-65536, False), (-70000, False), (0, True), (-1, True), (-65535, True)):
        c = in_state(m, 2)
        real = c.ack
        got = c.send(PSH | ACK, GET, ack=(real + off) & M32)
        served = any(s.data for s in got)
        check(served == ok, f"data with ACK {off:+} from SND.NXT was {'accepted' if served else 'refused'}: {got}")
        if not ok:
            check(all(s.flags == ACK for s in got) and got, f"ACK {off:+} drew {got} instead of an ACK")
            check(c.alive(), f"ACK {off:+} broke the connection")
        else:
            c.send(RST, seq=c.seq + len(GET))
        check(not m.slots(), f"slots leak: {m.slots()}")


def test_h10_another_address_with_the_same_ports_is_another_connection():
    m = Machine()
    c = in_state(m, 2)
    thief = Tcp(m.sim, c.sport, 80, src_ip=ATTACKER_IP, seq=c.seq)
    thief.ack = c.ack
    before = m.slots()
    got = thief.send(PSH | ACK, GET)
    check(got and all(s.flags & RST for s in got), f"a foreign address joined the connection: {got}")
    check(m.slots() == before, "a foreign address changed the connection")
    check(c.alive(), "the connection did not survive")


# ============================================================ M-02: slots and the bucket
def test_m02_only_a_pure_syn_opens_a_slot_and_every_syn_is_charged():
    m = Machine()
    m.scale_clock(1 / 50)               # hardly any refill between two readings
    for port in (80, 443):
        for flags in range(64):
            for _ in range(20):
                c = m.tcp(port)
                tokens, tick = m.state("ST_FW_SYN_TOKENS"), m.state_bytes("ST_NET_TICK", 8)
                sent = tcp_out(m.exchange(c.frame(flags, ack=77)), c.sport)
                left, refilled = m.state("ST_FW_SYN_TOKENS"), m.state_bytes("ST_NET_TICK", 8) != tick
                opened = [s for s in m.slots() if s["port"] == c.sport]
                pure = flags & (SYN | ACK | RST | FIN) == SYN
                check(bool(opened) == pure, f"flags {flags:#04x} on port {port} {'opened' if opened else 'did not open'} a slot")
                check(not (flags & RST and sent), f"a reset was answered: {sent}")
                if not pure:
                    check(all(s.flags & RST for s in sent), f"flags {flags:#04x} drew {sent}")
                if opened:
                    c.send(RST, seq=c.seq + 1)
                check(not m.slots(), "slots leak")
                if not refilled:
                    break
            check(not refilled, "the bucket was refilled between the readings, 20 times in a row")
            check(left == tokens - (1 if flags & SYN else 0), f"flags {flags:#04x}: {tokens} tokens before, {left} after")


def test_m02_syn_ack_and_ack_floods_allocate_nothing():
    m = Machine()
    before = m.state("ST_FW_SYN_TOKENS")
    frames = [seg(0x0C000000 + n, 1000 + n, 80, n, n, fl) for n in range(100) for fl in (SYN | ACK, ACK, PSH | ACK, FIN | ACK)]
    sent = tcp_out(m.exchange(*frames, step=300_000_000))
    check(not m.slots(), f"{len(m.slots())} slots without a SYN")
    check(all(s.flags & RST for s in sent), "something other than a reset was sent")
    check(len(sent) < 200, f"{len(sent)} resets for 400 segments: the reflection is not limited")
    check(m.state("ST_FW_SYN_TOKENS") <= before, "SYN+ACK segments were not charged")
    answers(m)


def test_m02_a_syn_flood_is_limited_and_passes():
    m = Machine()
    friend = in_state(m, 2)
    hz = m.state("ST_TIMER_HZ", 8)
    m.scale_clock(1 / 50)               # hardly any refill while the burst lasts
    sent = []
    for burst in range(10):
        frames = [seg(0x0C000000 + burst * 100 + n, 1000 + n, 80, 7, 0, SYN) for n in range(100)]
        sent += tcp_out(m.exchange(*frames, step=300_000_000))
    answered = sum(s.flags == SYN | ACK for s in sent)
    check(15 <= answered < 320, f"{answered} of 1000 SYNs were answered, the bucket holds 256")
    check(m.state("ST_FW_SYN_TOKENS") < 64, "the flood was not charged to the bucket")
    m.poke_state("ST_TIMER_HZ", struct.pack("<Q", hz))
    check(sum(s["state"] == 1 for s in m.slots()) <= 16, "too many half-open slots")
    check(friend.alive(), "the flood cost an established connection")
    m.scale_clock(50)
    m.sim.run_for(0.5)
    check(not m.slots(), f"half-open slots do not expire: {m.slots()}")
    m2 = m.tcp(80)
    m2.connect()
    check(m2.alive(), "no new connection after the flood")


def grow_old(m: Machine, seconds: float) -> None:
    """Move every clock reading the slots hold back, as if nothing had happened for so long."""
    state, back = m.sim.state_at, int(seconds * m.state("ST_TIMER_HZ", 8))
    for n in range(EQU["TCP_MAX_SLOTS"]):
        slot = state + EQU["ST_TCP_TABLE"] + n * EQU["TCP_SLOT_SIZE"]
        ext = state + (EQU["ST_TCP_TABLE"] + n * EQU["TCP_SLOT_SIZE"]) // 2
        for at in (slot + EQU["TCS_LAST_TICK"], ext + EQU["TCX_SINCE"], ext + EQU["TCX_HEARD"]):
            tick = struct.unpack("<Q", m.sim.cpu.mem_read(at, 8))[0]
            if tick:
                m.sim.cpu.mem_write(at, struct.pack("<Q", tick - back))


def test_m02_parallel_handshakes_do_not_reset_each_other():
    """A browser opens six connections at once. With no free slot left, a SYN takes an idle connection's place or waits
    for its repetition; it never takes the slot of a handshake that is under way."""
    for idle, seconds, at_once in ((15, 0, 1), (16, 8.5, 6), (0, 0, 16)):
        m = Machine()
        m.scale_clock(1 / 10)           # a loaded host needs longer than 125 ms for so many frames
        for n in range(idle):
            m.tcp(80, src_ip=0x0D000000 + n).connect()
        grow_old(m, seconds)
        clients = [m.tcp(80, src_ip=0x0E000000 + n) for n in range(6 if idle else 18)]
        opened = []
        for c in clients:               # all SYNs arrive before the first answer has reached its client
            got = c.send(SYN, ack=0)
            if got:
                opened.append((c, got[0]))
        check(len(opened) == at_once, f"{idle} connections idle for {seconds} s: {len(opened)} of {len(clients)} SYNs were answered")
        for c, sa in opened:
            c.seq, c.ack = c.seq + 1, (sa.seq + 1) & M32
            check(not c.send(ACK) and c.alive(), f"{idle} connections idle for {seconds} s: a handshake under way was reset by the next SYN")
        for c in clients:               # the rest is served when its SYN comes again
            if all(c is not x for x, _ in opened):
                c.connect()
                check(c.alive(), "a client whose first SYN was dropped is not served")


def test_m02_a_peer_that_never_acknowledges_loses_its_slot():
    m = Machine()
    for kind in ("silent after the SYN-ACK", "silent after the handshake", "half a request", "never acknowledges the response", "window closed for good", "TLS hello only"):
        for n in range(EQU["TCP_MAX_SLOTS"]):
            c = m.tcp(443 if kind.startswith("TLS") else 80, src_ip=0x0D000000 + n)
            if kind == "silent after the SYN-ACK":
                c.send(SYN, ack=0)
                continue
            c.connect()
            if kind == "half a request":
                c.push(GET[:20])
            elif kind == "TLS hello only":
                c.push(b"\x16\x03\x01\x02\x00\x01\x00\x01\xfc\x03\x03")
            elif kind == "window closed for good":
                c.window = 0
                c.push(GET)
            elif kind == "never acknowledges the response":
                c.push(GET)
        check(len(m.slots()) == 16, f"{kind}: only {len(m.slots())} slots taken, the test shows nothing")
        hz = m.state("ST_TIMER_HZ", 8)
        m.scale_clock(100)
        m.sim.run_for(1.2)
        check(not m.slots(), f"{kind}: {len(m.slots())} slots are still held after 120 s: {m.slots()[:2]}")
        m.poke_state("ST_TIMER_HZ", struct.pack("<Q", hz))
        answers(m)


def test_m02_a_slow_request_ends():
    """One byte every half "second": never silent for 10, but ended after 40 in all."""
    m = Machine()
    hz = m.state("ST_TIMER_HZ", 8)
    for _ in range(8):
        m.poke_state("ST_TIMER_HZ", struct.pack("<Q", hz))
        c = in_state(m, 2)
        m.scale_clock(20)
        c.push(b"GET / HTTP/1.1\r\nX: ")
        ended, longest, last = None, 0.0, time.monotonic()
        for n in range(200):
            m.sim.run_for(0.03)
            now = time.monotonic()
            longest, last = max(longest, now - last), now
            if not [s for s in m.slots() if s["port"] == c.sport]:
                ended = n
                break
            c.push(b"a")
        if longest < 0.4:
            break
        # The host stood still for about as long as the machine tolerates silence (0.5 s here): that says nothing about a slow request.
    else:
        check(False, "this host stops too often to judge a deadline")
    check(ended is not None and ended > 5, f"a request of one byte at a time lived on (ended after {ended}, longest silence {longest:.2f} s)")
    m.poke_state("ST_TIMER_HZ", struct.pack("<Q", hz))
    answers(m)


def test_m02_closing_connections_release_their_slot():
    m = Machine()
    c = in_state(m, 2)                  # the peer closes without a request
    got = c.send(FIN | ACK)
    check(got and got[-1].flags & FIN and got[-1].ack == c.seq + 1, f"a FIN drew {got}")
    c.send(ACK, seq=c.seq + 1, ack=got[-1].seq + 1)
    check(not m.slots(), f"after a close: {m.slots()}")
    c = in_state(m, 2)                  # request and FIN in one segment
    got = c.send(PSH | ACK | FIN, GET)
    total = sum(len(s.data) + (s.flags & FIN) for s in got)
    check(b"</html>" in b"".join(s.data for s in got) and got[-1].flags & FIN, f"a half-closed request was not answered: {got}")
    c.send(ACK, seq=c.seq + len(GET) + 1, ack=c.ack + total)
    check(not m.slots(), f"after a half-closed request: {m.slots()}")
    c = in_state(m, 2)                  # half a request and FIN: it can never be completed
    got = c.send(PSH | ACK | FIN, GET[:12])
    check(got and got[-1].flags & FIN, f"half a request and a FIN drew {got}")
    c.send(ACK, seq=c.seq + 13, ack=got[-1].seq + 1)
    check(not m.slots(), f"after half a request: {m.slots()}")
    c = in_state(m, 3)                  # the peer closes while the response is under way, then acknowledges everything
    c.send(FIN | ACK)
    now = m.slots()[0]
    check(now["rcv"] == c.seq + 1, "the peer's FIN was not taken")
    c.send(ACK, seq=c.seq + 1, ack=now["nxt"])
    check(not m.slots(), f"after a close during the response: {m.slots()}")
    c = in_state(m, 2)                  # we closed, the peer never answers
    c.send(FIN | ACK)
    m.scale_clock(100)
    m.sim.run_for(0.6)
    check(not m.slots(), f"a connection that is closing for 60 s is still held: {m.slots()}")


def test_m02_a_counter_without_a_frequency_still_has_deadlines():
    """CNTFRQ_EL0 is what the firmware wrote. With 0 there every wait of the boot would have no length, and no slot an end."""
    m = Machine(boot=False)

    def unset(sim):
        word = lambda at: struct.unpack_from("<I", m.efi, at)[0]  # noqa: E731
        there = [at for at in range(m.syms["metal_blob"], m.syms["metal_table"], 4) if word(at) & ~31 == 0xD53BE000]      # mrs x?, cntfrq_el0
        check(len(there) == 1, "the kernel reads the frequency elsewhere")
        sim.cpu.mem_write(sim_module.EFI_LOAD_BASE + there[0], struct.pack("<I", 0xD2800000 | word(there[0]) & 31))     # mov x?, #0

    m.boot(unset)
    check(m.state("ST_TIMER_HZ", 8) > 0, "the kernel has no clock")
    check(m.state("ST_OUR_IP") == OUR_IP, "no address: the wait for the DHCP server had no length")


def test_m02_deadlines_run_under_load():
    m = Machine()
    for n in range(8):
        m.tcp(80, src_ip=0x0D000000 + n).connect()
    m.scale_clock(500)
    junk = [ip4(6, b"\0" * 40, bad_header=True)] * 40
    end = time.monotonic() + 1.0
    while time.monotonic() < end and m.slots():
        m.exchange(*junk)               # the kernel is never idle: it always has a next frame
    check(not m.slots(), "no slot expires while frames keep coming")


def test_m02_one_source_cannot_fill_the_table():
    m = Machine()
    for n in range(60):
        c = m.tcp(80, src_ip=ATTACKER_IP)
        got = c.send(SYN, ack=0)
        if got and got[0].flags == SYN | ACK:
            c.seq, c.ack = c.seq + 1, (got[0].seq + 1) & M32
            c.send(ACK)
            c.push(GET[:9])
    held = sum(s["ip"] == ATTACKER_IP for s in m.slots())
    check(held <= 12, f"one address holds {held} of 16 slots")
    for n in range(4):
        c = m.tcp(80, src_ip=CLIENT_IP)
        c.connect()
        check(c.alive(), f"client {n} was shut out by one busy address")


# ============================================================ M-03: fragments
def test_m03_fragments_are_dropped_before_any_port_is_read():
    m = Machine()
    tcp_syn = seg()[34:]
    for name, frag in (("more fragments", 0x2000), ("offset 8", 0x0001), ("offset 8 and more", 0x2001), ("the largest offset", 0x1FFF), ("DF and an offset", 0x4001), ("DF and MF", 0x6000)):
        for proto, payload in ((6, tcp_syn), (1, echo()), (17, b"\0" * 300)):
            sent = m.exchange(ip4(proto, payload, frag))
            check(not sent and not m.slots(), f"a fragment ({name}, protocol {proto}) was processed: {sent}")
    check(m.exchange(ip4(6, tcp_syn, 0)) and m.slots(), "the same segment unfragmented is not answered: the test shows nothing")


def v6(payload: bytes, nh: int = 58, src: bytes | None = None, dst: bytes | None = None, hop: int = 255, dst_mac: bytes = OUR_MAC, plen: int | None = None) -> bytes:
    src = src or PEER6
    return dst_mac + GW_MAC + b"\x86\xdd" + struct.pack(">IHBB", 6 << 28, len(payload) if plen is None else plen, nh, hop) + src + (dst or OUR6) + payload


def icmp6(kind: int, code: int, body: bytes, src: bytes | None = None, dst: bytes | None = None, bad: int = 0) -> bytes:
    p = struct.pack(">BBH", kind, code, 0) + body
    c = inet_checksum((src or PEER6) + (dst or OUR6) + struct.pack(">II", len(p), 58) + p) ^ bad
    return p[:2] + struct.pack(">H", c) + p[4:]


OUR6 = bytes.fromhex("fe80000000000000") + bytes([OUR_MAC[0] ^ 2]) + OUR_MAC[1:3] + b"\xff\xfe" + OUR_MAC[3:]
PEER6 = bytes.fromhex("fe8000000000000000000000000000aa")
SOL6 = bytes.fromhex("ff0200000000000000000001ff") + OUR6[13:]
SOL_MAC = b"\x33\x33\xff" + OUR6[13:]
PING6 = b"\0\x01\0\x01ping"


def test_m03_ipv6_extension_headers_are_dropped():
    m = Machine()
    ping = icmp6(128, 0, PING6)
    check(m.exchange(v6(ping)), "a plain ICMPv6 echo is not answered: the test shows nothing")
    for name, nh, header in (("fragment", 44, bytes([58, 0, 0, 0, 0, 0, 0, 9])), ("fragment with MF", 44, bytes([58, 0, 0, 1, 0, 0, 0, 9])), ("hop-by-hop", 0, bytes([58, 0, 1, 4, 0, 0, 0, 0])),
                             ("destination options", 60, bytes([58, 0, 1, 4, 0, 0, 0, 0])), ("routing", 43, bytes([58, 0, 0, 0, 0, 0, 0, 0]))):
        check(not m.exchange(v6(header + ping, nh)), f"an IPv6 packet with a {name} header was answered")
        check(not m.exchange(v6(ping, nh)), f"a message announced as a {name} header was read as ICMPv6")


# ============================================================ M-13: the peer's window
def windowed(m: Machine, w: int, grow: int = 0) -> tuple[int, int]:
    """Request a page with receive window w. Returns (most bytes ever beyond the last ACK, FIN included; page bytes)."""
    c = m.tcp(80)
    c.window = w
    c.connect()
    got, most, total = c.push(GET), 0, 0
    for _ in range(60):
        flight = 0
        for s in got:
            if s.data or s.flags & FIN:
                end = (s.seq + len(s.data) + (s.flags & FIN) - c.ack) & M32
                flight = max(flight, end)
        most = max(most, flight)
        if not flight:
            break
        fin = any(s.flags & FIN for s in got)
        total += flight - fin
        c.ack = (c.ack + flight) & M32
        c.window = w = min(65535, w + grow)
        got = c.send(ACK)
        if fin:
            return most, total
    c.send(RST)
    return most, total


def test_m13_every_window_up_to_one_segment_is_honoured():
    m = Machine()
    c = m.tcp(80)
    c.connect()
    whole = len(c.request() or b"")
    check(whole > 1500, f"the page is too small to show anything: {whole}")
    for w in range(1361):
        m.poke_state("ST_FW_SYN_TOKENS", struct.pack("<I", 200))
        c = m.tcp(80)
        c.window = w
        c.connect()
        got = c.push(GET)
        flight = max([(s.seq + len(s.data) + (s.flags & FIN) - c.ack) & M32 for s in got if s.data or s.flags & FIN], default=0)
        check(flight <= w, f"{flight} bytes were sent into a window of {w}")
        check(flight == min(w, EQU["TCP_SEG_BYTES"]) or w > whole, f"a window of {w} got only {flight} bytes")
        c.send(RST)
        check(not m.slots(), f"slots leak at window {w}: {m.slots()}")


def test_m13_whole_responses_through_small_and_odd_windows():
    m = Machine()
    c = m.tcp(80)
    c.connect()
    whole = len(c.request() or b"")
    for w in (whole // 40 + 1, 100, 536, 1359, 1360, 1361, 1460, whole - 1, whole, whole + 1, 2719, 2720, 2721, 5000, 16319, 16320, 16321, 65535):
        most, total = windowed(m, w)
        check(most <= w, f"window {w}: {most} bytes in flight")
        check(total == whole, f"window {w}: {total} of {whole} bytes arrived")
        check(not m.slots(), f"window {w}: the slot was not released: {m.slots()}")


def test_m13_every_segment_fits_a_path_of_1280_bytes():
    """Tunnels and VPNs carry 1280 bytes and more. DF is set and the peer's MSS is not read, so nothing may be larger."""
    m = Machine()
    for port in (80, 443):
        m.sim.tx_log = []
        if port == 80:
            c = m.tcp(80)
            c.connect()
            check(len(c.request() or b"") > 1500, "the page is too small to show anything")
        else:
            check(len(m.http("GET", "/", tls=True)[2]) > 1500, "the page is too small to show anything")
        largest, m.sim.tx_log = max(len(f) - 14 for f in m.sim.tx_log), None
        check(1000 < largest <= 1280, f"port {port}: a packet of {largest} bytes")


def test_m13_the_policy_never_exceeds_any_window():
    m = Machine()
    rng = random.Random(13)
    for _ in range(20000 if pick_backend() == "hvf" else 1500):
        w = rng.choice((rng.randrange(0, 1500), rng.randrange(0, 65536)))
        total = rng.choice((rng.randrange(0, 3000), rng.randrange(0, 4 << 20)))
        sent = rng.randrange(0, total + 1)
        flight = min(sent, rng.choice((0, 0, rng.randrange(0, 2000), rng.randrange(0, 40000))))
        r = m.sim.call("bf_tcp_tx_window_step", total, sent, flight, w)
        chunk, fin = r & 0xFFFF, r >> 16
        check(chunk == 0 and fin == 0 or flight + chunk + fin <= w and chunk <= min(1360, total - sent), f"step({total}, {sent}, {flight}, {w}) = {chunk}, FIN {fin}")
        check(not fin or sent + chunk == total, "a FIN before the last byte")


def wait_for_segments(m: Machine, c) -> list:
    """What the kernel's timers send next. On a loaded host they may have run already and doubled their wait, 8 s at most."""
    m.scale_clock(10)
    m.sim.client_rx_frames.clear()
    got, end = [], time.monotonic() + 5
    while not got and time.monotonic() < end:
        m.sim.run_for(0.02)
        got = c.take()
    return got


def test_m13_a_closed_window_is_probed_and_the_response_resumes():
    m = Machine()
    c = m.tcp(80)
    c.connect()
    c.window = 0
    got = c.push(GET)
    check(not any(s.data or s.flags & FIN for s in got), f"data went into a closed window: {got}")
    probes = wait_for_segments(m, c)
    check(1 <= len(probes) <= 8, f"expected a few window probes, saw {probes}")
    check(all(not s.data and s.flags == ACK and s.seq == (c.ack - 1) & M32 for s in probes), f"not a probe: {probes}")
    c.window = 65535
    got, page = c.send(ACK), b""
    for _ in range(40):
        page += b"".join(s.data for s in got)
        c.ack = (c.ack + sum(len(s.data) + (s.flags & FIN) for s in got)) & M32
        if any(s.flags & FIN for s in got) or not got:
            break
        got = c.send(ACK)
    check(page.startswith(b"HTTP/1.1 200") and page.rstrip().endswith(b"</html>"), f"the response did not resume: {page[:60]!r} ... {page[-60:]!r}")


def later(m: Machine, seconds: float) -> None:
    """Let the kernel's timers run as if so much time had passed since everything it remembers."""
    state, back = m.sim.state_at, int(seconds * m.state("ST_TIMER_HZ", 8))
    ticks = [state + EQU["ST_NET_TICK"]]
    for n in range(EQU["TCP_MAX_SLOTS"]):
        slot = EQU["ST_TCP_TABLE"] + n * EQU["TCP_SLOT_SIZE"]
        ticks += [state + slot + EQU["TCS_LAST_TICK"], state + slot // 2 + EQU["TCX_SINCE"], state + slot // 2 + EQU["TCX_HEARD"]]
    for at in ticks:
        tick = struct.unpack("<Q", m.sim.cpu.mem_read(at, 8))[0]
        if tick:
            m.sim.cpu.mem_write(at, struct.pack("<Q", tick - back))
    m.sim.call("tcp_periodic_tick")


def test_m13_a_response_survives_a_path_that_is_down_for_20_seconds():
    m = Machine()
    c = m.tcp(80)
    c.connect()
    c.push(GET)                         # this and everything sent in the next 20 s is lost
    for _ in range(80):
        later(m, 0.25)
        check(not any(s.flags & RST for s in c.take()), "the connection was given up while the path was down")
    got = []
    for _ in range(40):                 # the path is back: the next repetition must come before the response's deadline
        later(m, 0.25)
        got = c.take()
        if got:
            break
    check(got and not got[0].flags & RST and got[0].seq == c.ack, f"after the outage came {got[:1]}")
    page, fin = b"", False
    while got and not fin:
        for s in got:
            if s.seq == c.ack:
                page += s.data
                c.ack = (c.ack + len(s.data) + (s.flags & FIN)) & M32
                fin = bool(s.flags & FIN)
        got = c.send(ACK)
    check(fin and page.startswith(b"HTTP/1.1 200") and len(page) > 1000, f"{len(page)} bytes arrived after the outage")


def test_m13_a_window_that_shrinks_stops_the_sender():
    m = Machine()
    c = m.tcp(80)
    c.window = first = EQU["TCP_SEG_BYTES"]
    c.connect()
    got = c.push(GET)
    check(sum(len(s.data) for s in got) == first, f"unexpected first flight: {got}")
    c.ack = (c.ack + first) & M32
    c.window = 10
    got = c.send(ACK)
    check(sum(len(s.data) + (s.flags & FIN) for s in got) <= 10, f"more than 10 bytes after the window shrank: {got}")


def test_m13_a_long_response_survives_loss_and_changing_windows():
    """100 KB through a lossy client whose window is mostly small or closed; not one byte beyond its right edge."""
    m = Machine()
    owner = m.claim()
    rng = random.Random(1313)
    page = bytes(rng.randrange(97, 123) for _ in range(100_000))
    st, _, out = m.http("PUT", "/_adamant/site/long.txt", page, token=owner)
    check(st in (200, 201), f"could not store the page: {st} {out[:200]!r}")
    st, _, out = m.http("POST", "/_adamant/commit", b"{}", token=owner)
    check(st == 200, f"could not commit: {st} {out[:200]!r}")
    m.scale_clock(20)
    seg = EQU["TCP_SEG_BYTES"]
    for loss in (0.0, 0.15):
        c = m.tcp(80)
        c.window = 3000
        c.connect()
        edge = (c.ack + c.window) & M32
        got = c.push(b"GET /long.txt HTTP/1.1\r\nHost: adamant.local\r\n\r\n")
        body, done, quiet, small, closed, updates = b"", False, 0, 0, 0, 0
        for _ in range(4000):
            for s in got:
                check(not s.flags & RST, f"reset after {len(body)} bytes")
                end = (s.seq + len(s.data) + (s.flags & FIN)) & M32
                check((edge - end) & M32 < 0x80000000, f"{(end - edge) & M32} bytes beyond the window after {len(body)} bytes")
                if rng.random() < loss:
                    continue
                if s.seq == c.ack and (s.data or s.flags & FIN):
                    body += s.data
                    c.ack = end
                    done = bool(s.flags & FIN)
            if done:
                break
            left = (edge - c.ack) & M32         # the right edge only ever moves on, and only when little is left
            if left >= seg:
                c.window = left
            else:                               # every eighth time not at all: how often a window closes must not depend on the host's timing
                updates += 1
                c.window = left + (0 if updates % 8 == 0 else rng.choice((0, 0, 1, 100, 700, seg, 3000, 9000)))
            edge = (c.ack + c.window) & M32
            small += 0 < c.window < seg
            closed += c.window == 0
            quiet = 0 if got else quiet + 1
            check(quiet < 60, f"the sender stopped after {len(body)} bytes with a window of {c.window}: {m.slots()}")
            if not got:
                m.sim.client_rx_frames.clear()
                m.sim.run_for(0.02)
                got = c.take()
                if got:
                    continue
            got = c.send(ACK)
        check(done and body.split(b"\r\n\r\n", 1)[1] == page, f"loss {loss}: {len(body)} bytes arrived, complete: {done}")
        check(small >= 10 and closed >= 3, f"only {small} small and {closed} closed windows: the test shows little")
        c.send(ACK)
        check(not m.slots(), f"the slot was not released: {m.slots()}")


def test_m13_long_answers_share_six_buffers():
    """Six connections that don't read hold every long buffer. A seventh long answer is refused in words, a short one isn't, and
    each connection still gets its own bytes."""
    free = lambda used: next((i for i in range(6) if not used >> i & 1), 6)
    from policy import Policy
    rule = Policy()
    check(all(rule.tcp_long_free(used) == free(used) for used in range(64)), "tcp_long_free")
    m = Machine()
    owner = m.claim()
    pages = [bytes([97 + i]) * (200_000 + i) for i in range(6)]
    for i, page in enumerate(pages):
        r = m.mcp("put_file", {"path": f"/long{i}.txt", "content": page[:100_000].decode() + "."}, token=owner)
        check(not r.error, f"could not store the page: {r!r}")
        for at in range(100_000, len(page), 50_000):
            last = at + 50_000 >= len(page)
            r = m.mcp("edit_file", {"path": f"/long{i}.txt", "old": ".", "new": page[at:at + 50_000].decode() + "." * (not last)}, token=owner)
            check(not r.error, f"could not store the rest of the page: {r!r}")
    r = m.mcp("commit", {}, token=owner)
    check(not r.error, f"could not commit: {r!r}")
    ask = lambda i: f"GET /long{i}.txt HTTP/1.1\r\nHost: adamant.local\r\n\r\n".encode()
    held = []
    for i in range(6):
        c = m.tcp(80)
        c.window = 0
        c.connect()
        c.push(ask(i))
        held.append(c)
    low = WS_ALLOC_BASE + EQU["WS_TX_LONG_OFF"]
    for tls in (True, False):
        st, head, out = m.sim.tls13_exchange(ask(0), 40001)[:3] if tls else m.sim.http_exchange(ask(0), 40002)
        check(st == 503 and json.loads(out)["error"] == "too_many_long_answers" and head.get("retry-after") == "1", f"tls {tls}: {st} {out[:200]!r}")
        check(int(head["content-length"]) == len(out), f"length {head} {len(out)}")
    check(m.http("GET", "/", tls=False)[0] == 200, "a short answer needs no long buffer")
    check(low + 6 * 0x400000 == WS_ALLOC_BASE + EQU["WS_KERNEL_END"], "six buffers and nothing behind them")
    held[2].send(RST)
    for tls in (True, False):
        st, _, out = m.sim.tls13_exchange(ask(3), 40003)[:3] if tls else m.sim.http_exchange(ask(3), 40004)
        check(st == 200 and out == pages[3], f"tls {tls}: the buffer that became free wasn't used: {st} {len(out)}")
    for i, c in enumerate(held):
        if i == 2:
            continue
        c.window = 65535
        got, body = c.send(ACK), b""
        for _ in range(400):
            body += b"".join(s.data for s in got)
            c.ack = (c.ack + sum(len(s.data) + (s.flags & FIN) for s in got)) & M32
            if any(s.flags & FIN for s in got):
                c.send(ACK)
                break
            got = c.send(ACK)
        check(body.split(b"\r\n\r\n", 1)[-1] == pages[i], f"connection {i} got {len(body)} bytes that aren't its page")


def test_m13_lost_segments_are_sent_again():
    m = Machine()
    c = m.tcp(80)
    c.connect()
    first = [s for s in c.push(GET) if s.data]
    check(len(first) >= 2, "the page fits one segment: the test shows nothing")
    dup = [c.send(ACK) for _ in range(4)]
    again = [s for got in dup for s in got if s.data]
    check(len(again) == 1 and (again[0].seq, again[0].data) == (first[0].seq, first[0].data), f"three duplicate ACKs drew {again}")
    late = [s for s in wait_for_segments(m, c) if s.data]
    check(late and late[0].seq == first[0].seq and late[-1].flags & FIN, f"the timer did not send the response again: {late}")


# ============================================================ M-01: ARP and DHCP
def test_m01_arp_learns_nothing_it_did_not_ask_for():
    m = Machine()
    known = m.state_bytes("ST_GW_MAC_BYTES", 6)
    check(known == GW_MAC, f"the gateway was not learned: {known.hex()}")
    for name, f in {
        "gratuitous reply": arp(2, EVIL_MAC, GW_IP, b"\xff" * 6, GW_IP, b"\xff" * 6), "gratuitous request": arp(1, EVIL_MAC, GW_IP, b"\0" * 6, GW_IP, b"\xff" * 6),
        "a reply to us": arp(2, EVIL_MAC, GW_IP, OUR_MAC, OUR_IP), "a request from the gateway's address": arp(1, EVIL_MAC, GW_IP, b"\0" * 6, OUR_IP),
        "a reply for our own address": arp(2, EVIL_MAC, OUR_IP, OUR_MAC, OUR_IP),
    }.items():
        m.exchange(f)
        check(m.state_bytes("ST_GW_MAC_BYTES", 6) == known, f"{name} replaced the gateway's MAC")
    c = m.tcp(80)
    sa = m.exchange(c.frame(SYN, ack=0))
    check(sa and sa[0][:6] == GW_MAC, "traffic left for another MAC")


def with_vpc(fault, prepare=None) -> Machine:
    m = Machine(boot=False)

    def prep(sim):
        sim.vpc_fault = fault
        if prepare:
            prepare(sim)

    m.boot(prep)
    return m


def test_m01_arp_poisoning_during_bring_up():
    """Before the request, and forged answers racing the real one."""
    early = [arp(2, EVIL_MAC, GW_IP, OUR_MAC, OUR_IP), arp(2, EVIL_MAC, GW_IP, b"\xff" * 6, GW_IP, b"\xff" * 6), arp(1, EVIL_MAC, GW_IP, b"\0" * 6, GW_IP, b"\xff" * 6)]
    m = with_vpc(None, lambda sim: [sim.inject_rx_frame(f) for f in early])
    check(m.state_bytes("ST_GW_MAC_BYTES", 6) == GW_MAC, "an answer that came before the question was learned")
    racers = {
        "for the broadcast address": arp(2, EVIL_MAC, GW_IP, OUR_MAC, OUR_IP, b"\xff" * 6), "with another target MAC": arp(2, EVIL_MAC, GW_IP, EVIL_MAC, OUR_IP),
        "with another target address": arp(2, EVIL_MAC, GW_IP, OUR_MAC, OUR_IP + 1), "from another address": arp(2, EVIL_MAC, GW_IP + 1, OUR_MAC, OUR_IP),
        "a request": arp(1, EVIL_MAC, GW_IP, OUR_MAC, OUR_IP), "with a group address as the sender": arp(2, b"\x01" + EVIL_MAC[1:], GW_IP, OUR_MAC, OUR_IP),
        "with our own MAC as the sender": arp(2, OUR_MAC, GW_IP, OUR_MAC, OUR_IP), "with a broadcast sender": arp(2, b"\xff" * 6, GW_IP, OUR_MAC, OUR_IP),
        "with another hardware type": edit(arp(2, EVIL_MAC, GW_IP, OUR_MAC, OUR_IP), 14, b"\0\x06"), "with other address lengths": edit(arp(2, EVIL_MAC, GW_IP, OUR_MAC, OUR_IP), 18, b"\x08\x04"),
        "cut short": arp(2, EVIL_MAC, GW_IP, OUR_MAC, OUR_IP)[:40],
    }
    for name, f in racers.items():
        m = with_vpc(lambda what, reply: [f, reply] if what == "arp" else None)
        check(m.state_bytes("ST_GW_MAC_BYTES", 6) == GW_MAC, f"a forged ARP answer {name} was learned")
        m = with_vpc(lambda what, reply: [reply, arp(2, EVIL_MAC, GW_IP, OUR_MAC, OUR_IP)] if what == "arp" else None)
        check(m.state_bytes("ST_GW_MAC_BYTES", 6) == GW_MAC, "a later answer replaced the first")


def dhcp(reply: bytes, *, xid=None, mac=None, ports=None, op=None, htype=None, yiaddr=None, src=None, dst=None, cookie=None, options=None, bad_csum=False, csum=False, drop_end=False) -> bytes:
    """The server's message `reply` with some facts changed."""
    b = bytearray(reply[42:])
    if op is not None:
        b[0] = op
    if htype is not None:
        b[1] = htype
    if xid is not None:
        struct.pack_into(">I", b, 4, xid & M32)
    if yiaddr is not None:
        struct.pack_into(">I", b, 16, yiaddr)
    if mac is not None:
        b[28:34] = mac
    if cookie is not None:
        b[236:240] = cookie
    if options is not None:
        o = {}
        i = 240
        while b[i] != 255:
            o[b[i]] = bytes(b[i + 2 : i + 2 + b[i + 1]])
            i += 2 + b[i + 1]
        o = options(o)
        b[240:] = b"".join(bytes([k, len(v)]) + v for k, v in (o.items() if isinstance(o, dict) else o)) + b"\xff"
    if drop_end:
        b = b[:-1]
    sip, dip = struct.unpack_from(">II", reply, 26)
    sip, dip = sip if src is None else src, dip if dst is None else dst
    u = struct.pack(">HHHH", *(ports or (67, 68)), 8 + len(b), 0) + bytes(b)
    if csum or bad_csum:
        c = inet_checksum(struct.pack(">IIHH", sip, dip, 17, len(u)) + u) or 0xFFFF
        u = u[:6] + struct.pack(">H", c ^ (0x1111 if bad_csum else 0)) + u[8:]
    return ip4(17, u, src=sip, dst=dip)


BE = struct.Struct(">I")
EVIL_GW = OUR_IP + 9


def lease(m: Machine) -> tuple[int, int, int]:
    return m.state("ST_OUR_IP"), m.state("ST_SUBNET_MASK"), m.state("ST_GW_IP")


def test_m01_forged_dhcp_messages_lose_the_race():
    good = (OUR_IP, SUBNET_MASK, GW_IP)

    def evil(o):
        return {**o, 3: BE.pack(EVIL_GW)}

    def twice(o):
        return [*evil(o).items(), (3, BE.pack(EVIL_GW))]

    cases = {
        "another transaction": dict(xid=0x12345678), "another client": dict(mac=EVIL_MAC), "other ports": dict(ports=(68, 67)), "server port 1067": dict(ports=(1067, 68)),
        "BOOTREQUEST": dict(op=1), "another hardware type": dict(htype=6), "no cookie": dict(cookie=b"\0\0\0\0"), "a bad UDP checksum": dict(bad_csum=True),
        "for another address": dict(dst=OUR_IP + 5), "no end option": dict(drop_end=True), "the router twice": dict(options=twice),
        "no server identifier": dict(options=lambda o: {k: v for k, v in evil(o).items() if k != 54}), "no mask": dict(options=lambda o: {k: v for k, v in evil(o).items() if k != 1}),
        "a router outside the subnet": dict(options=lambda o: {**o, 3: BE.pack(0x08080808)}), "a mask with holes": dict(options=lambda o: {**evil(o), 1: BE.pack(0xFF00FF00)}),
        "a /32": dict(options=lambda o: {**evil(o), 1: b"\xff" * 4}), "a mask of 0": dict(options=lambda o: {**evil(o), 1: b"\0" * 4}),
        "ourselves as the router": dict(options=lambda o: {**o, 3: BE.pack(OUR_IP)}), "the network as the router": dict(options=lambda o: {**o, 3: BE.pack(OUR_IP & SUBNET_MASK)}),
        "a multicast address": dict(yiaddr=0xE0000005), "a loopback address": dict(yiaddr=0x7F000005), "a mask of 3 bytes": dict(options=lambda o: {**evil(o), 1: b"\xff\xff\xff"}),
        "a router of 5 bytes": dict(options=lambda o: {**o, 3: BE.pack(EVIL_GW) + b"\0"}),
    }
    for name, change in cases.items():
        change = {"options": evil, **change}
        for stage in ("offer", "ack"):
            m = with_vpc(lambda what, reply: [dhcp(reply, **change), reply] if what == stage else None)
            check(lease(m) == good, f"a forged {stage} ({name}) was accepted: {[hex(x) for x in lease(m)]}")
            check(m.state_bytes("ST_GW_MAC_BYTES", 6) == GW_MAC, f"no gateway after a forged {stage} ({name})")


def test_m01_the_ack_must_continue_the_chosen_offer():
    good = (OUR_IP, SUBNET_MASK, GW_IP)
    evil = lambda o: {**o, 3: BE.pack(EVIL_GW)}  # noqa: E731
    for name, change in {"another server": dict(options=lambda o: {**evil(o), 54: BE.pack(EVIL_GW)}), "another source": dict(options=evil, src=EVIL_GW),
                         "another address": dict(options=evil, yiaddr=OUR_IP + 3)}.items():
        m = with_vpc(lambda what, reply: [dhcp(reply, **change), reply] if what == "ack" else None)
        check(lease(m) == good, f"an ACK with {name} was accepted: {[hex(x) for x in lease(m)]}")
    first = with_vpc(lambda what, reply: [dhcp(reply, options=lambda o: {**evil(o), 53: b"\x05"}), reply] if what == "offer" else None)
    check(lease(first) == good, "an ACK without a request was accepted")
    nak = with_vpc(lambda what, reply: [dhcp(reply, options=lambda o: {**o, 53: b"\x06"}), reply] if what == "ack" else None)
    check(lease(nak) == good, "a forged NAK ended the exchange")


def test_m01_a_lease_is_never_learned_twice():
    seen = []
    m = with_vpc(lambda what, reply: seen.append((what, reply)) and None)
    before = m.state_bytes("ST_OUR_IP", 4), lease(m), m.state("ST_DHCP_STATE")
    evil = lambda o: {**o, 3: BE.pack(EVIL_GW)}  # noqa: E731
    for what, reply in seen:
        if what != "arp":
            for late in (dhcp(reply, options=evil), dhcp(reply, options=evil, yiaddr=OUR_IP + 3), reply):
                check(not m.exchange(late), f"a late {what} was answered")
                check((m.state_bytes("ST_OUR_IP", 4), lease(m), m.state("ST_DHCP_STATE")) == before, f"a late {what} changed the lease")
    answers(m)


def test_m01_transaction_ids_are_random_and_a_checksummed_server_is_accepted():
    ids = set()
    for _ in range(4):
        m = with_vpc(lambda what, reply: (ids.add(reply[46:50]), [dhcp(reply, csum=True)])[1] if what in ("offer", "ack") else None)
        check(lease(m) == (OUR_IP, SUBNET_MASK, GW_IP), "a server that computes UDP checksums is refused")
    check(len(ids) == 4, f"transaction ids repeat: {ids}")
    values = [int.from_bytes(i, "big") for i in ids]
    check(max(values) - min(values) > 1 << 24, f"transaction ids lie close together: {[hex(v) for v in values]}")


# ============================================================ L-01: checksums and NDP
def test_l01_ipv4_checksums():
    m = Machine()
    good = seg()
    check(m.exchange(ip4(1, echo())), "a correct echo request is not answered: the test shows nothing")
    for bit in range(16):
        flip = 1 << bit
        check(not m.exchange(ip4(1, echo(bad=flip))), f"a wrong ICMP checksum (bit {bit}) was accepted")
        f = edit(good, 50, struct.pack(">H", struct.unpack_from(">H", good, 50)[0] ^ flip))
        check(not m.exchange(f) and not m.slots(), f"a wrong TCP checksum (bit {bit}) was accepted")
        f = edit(good, 24, struct.pack(">H", struct.unpack_from(">H", good, 24)[0] ^ flip))
        check(not m.exchange(f) and not m.slots(), f"a wrong IPv4 header checksum (bit {bit}) was accepted")
    odd = m.exchange(ip4(1, echo(b"seven b")))
    check(odd and inet_checksum(odd[0][34 : 14 + struct.unpack_from(">H", odd[0], 16)[0]]) == 0, "the reply to an odd-length echo is wrong")
    for tot in (0, 19, 27, 1400):
        f = bytearray(ip4(1, echo()))
        struct.pack_into(">HHHBBH", f, 16, tot, 7, 0x4000, 64, 1, 0)
        struct.pack_into(">H", f, 24, inet_checksum(bytes(f[14:34])))
        check(not m.exchange(bytes(f)), f"a total length of {tot} in a frame of {len(f)} was accepted")
    check(m.exchange(good) and m.slots(), "the correct segment is not answered: the test shows nothing")


def test_l01_icmpv6_checksums():
    m = Machine()
    for bit in range(16):
        check(not m.exchange(v6(icmp6(128, 0, PING6, bad=1 << bit))), f"a wrong ICMPv6 checksum (bit {bit}) was accepted")
        check(not m.exchange(v6(icmp6(135, 0, b"\0" * 4 + OUR6, bad=1 << bit))), f"a wrong checksum of a solicitation (bit {bit}) was accepted")
    check(not m.exchange(v6(icmp6(128, 1, PING6))), "an echo with code 1 was answered")
    check(m.exchange(v6(icmp6(128, 0, PING6))), "a correct echo is not answered: the test shows nothing")


def test_l01_neighbor_solicitations():
    m = Machine()
    slla, body = b"\x01\x01" + GW_MAC, b"\0" * 4 + OUR6

    def ns(body=body + slla, kind=135, code=0, hop=255, src=PEER6, dst=OUR6, mac=OUR_MAC):
        return m.exchange(v6(icmp6(kind, code, body, src, dst), hop=hop, src=src, dst=dst, dst_mac=mac))

    for ok in (ns(), ns(body), ns(dst=SOL6, mac=SOL_MAC), ns(body + b"\x0e\x01" + b"\0" * 6 + slla)):
        check(len(ok) == 1 and ok[0][54] == 136 and ok[0][62:78] == OUR6 and ok[0][21] == 255 and ok[0][38:54] == PEER6, f"a correct solicitation got {ok}")
    zero, all6 = b"\0" * 16, bytes.fromhex("ff020000000000000000000000000001")
    dad = ns(body, src=zero, dst=SOL6, mac=SOL_MAC)
    check(len(dad) == 1 and dad[0][38:54] == all6 and dad[0][:6] == bytes.fromhex("333300000001") and dad[0][58] == 0x20, f"address probe: {dad}")
    for hop in (0, 1, 64, 254):
        check(not ns(hop=hop), f"a solicitation with hop limit {hop} was answered: it came from beyond the link")
    bad = {
        "code 1": ns(code=1), "another target": ns(b"\0" * 4 + PEER6 + slla), "a group as the target": ns(b"\0" * 4 + SOL6 + slla), "an option of length 0": ns(body + b"\x01\x00" + GW_MAC),
        "an option past the end": ns(body + b"\x01\x02" + GW_MAC), "half an option": ns(body + b"\x01\x01\x02"), "no target": ns(b"\0" * 8), "a group as the source": ns(src=all6),
        "our own address as the source": ns(src=OUR6), "all nodes as the destination": ns(dst=all6, mac=bytes.fromhex("333300000001")),
        "a probe with a link address": ns(src=zero, dst=SOL6, mac=SOL_MAC), "a probe to our address": ns(body, src=zero), "an advertisement": ns(kind=136), "a router advertisement": ns(kind=134),
    }
    for name, sent in bad.items():
        check(not sent, f"{name}: answered with {[f.hex() for f in sent]}")


# ============================================================ H-16: the ENA device lies
def device(prepare=None, **kw) -> Machine:
    m = Machine(boot=False, **kw)
    m.boot(prepare)
    return m


def nic_is_down(m: Machine, why: str) -> None:
    check(not m.sim.cpu.halted, f"{why}: the kernel halted")
    check(m.state("ST_ENA_REGS", 8) == 0, f"{why}: the driver still uses the device")
    check(m.sim.ena_ctrl & 1, f"{why}: the device was not left in reset")
    check(not m.sim.ena_errors, f"{why}: {m.sim.ena_errors[:3]}")
    m.sim.tx_log = []
    m.sim.step_os(5_000_000)
    check(not m.sim.tx_log, f"{why}: frames were still sent")


def nic_works(m: Machine, why: str) -> None:
    answers(m)
    check(not m.sim.ena_errors, f"{why}: {m.sim.ena_errors[:3]}")


def test_h16_doorbell_offsets_are_checked():
    size = 0x4000
    for name, off in (("a register", 0x2C), ("the reset register", 0x54), ("the last register", 0x68), ("offset 0", 0), ("an unaligned offset", 0x202), ("the end of the BAR", size), ("the last three bytes", size - 3),
                      ("beyond the BAR", size + 0x200), ("beyond what is mapped", 0x10000), ("the largest offset", 0xFFFFFFFC), ("a wrap", 0xFFFFFFFF)):
        for which in ("tx_db", "rx_db"):
            m = device(ena={which: off}, bar_len={"ena": size})
            nic_is_down(m, f"{which} at {name}")
    nic_is_down(device(ena={"tx_db": 0x300, "rx_db": 0x300}), "one register for both doorbells")
    for tx, rx in ((0x6C, 0x70), (0x1000, 0x200), (size - 4, size - 8)):
        nic_works(device(ena={"tx_db": tx, "rx_db": rx}, bar_len={"ena": size}), f"doorbells at {tx:#x} and {rx:#x}")


def test_h16_an_unknown_or_short_register_bar_is_refused():
    for size in (0, 4, 0x58, 0x6B):
        m = device(bar_len={"ena": size})
        check(m.state("ST_ENA_REGS", 8) == 0 and not m.sim.cpu.halted, f"a register BAR of {size} bytes is used")
        check(not m.sim.ena_admin_log, f"commands went to a device with a register BAR of {size} bytes")


def test_h16_a_bar_without_a_length_does_not_stop_the_boot():
    """The firmware knows where a BAR is but not how long it is: that device, or that part of it, is not used."""
    m = device(bar_silent=(("ena", 2),), bar_len={"ena_mem": 0x20000})
    check(m.state("ST_ENA_USE_LLQ") == 0, "a memory BAR of unknown length is used")
    nic_works(m, "a memory BAR of unknown length")
    m = device(bar_silent=(("nvme", 0),))
    check(m.state("ST_NVME_READY") == 0 and not m.sim.nvme_log, "NVMe registers of unknown length are used")
    nic_works(m, "NVMe registers of unknown length")
    m = device(bar_silent=(("ena", 0),))
    check(m.state("ST_ENA_REGS", 8) == 0 and not m.sim.ena_admin_log and not m.sim.cpu.halted, "NIC registers of unknown length are used")


LLQ = (8, 1024, 1, 1, 2, 1 << 7, 0, 0)


def test_h16_the_low_latency_queue_works_and_its_offset_is_checked():
    mem = 0x20000
    for off in (0, 0x1000, mem - 4096):
        m = device(ena={"llq_off": off}, bar_len={"ena_mem": mem})
        check(m.state("ST_ENA_USE_LLQ") == 1, "the low-latency queue is not used: the test shows nothing")
        nic_works(m, f"a queue at {off:#x}")
        st, _, _ = m.http("GET", "/")
        check(st == 200, f"TLS over the low-latency queue: {st}")
    for name, off in (("one byte too far", mem - 4095), ("8 bytes too far", mem - 4088), ("the end", mem), ("an unaligned offset", 4), ("beyond what is mapped", 0x100000), ("a wrap", 0xFFFFFFF8), ("a wrap of the sum", 0xFFFFF000)):
        nic_is_down(device(ena={"llq_off": off}, bar_len={"ena_mem": mem}), f"a queue at {name}")


def test_h16_low_latency_queue_parameters_are_checked():
    for name, llq in {"no queues": (0, *LLQ[1:]), "a depth of 16": (8, 16, *LLQ[2:]), "no inline header": (8, 1024, 2, *LLQ[3:]), "no 128-byte entries": (*LLQ[:3], 4, *LLQ[4:]),
                      "no room for two descriptors": (*LLQ[:4], 1, *LLQ[5:]), "no stride": (*LLQ[:5], 0, 0, 0), "a burst below one entry": (*LLQ[:6], 2, 64)}.items():
        m = device(ena={"llq": llq}, bar_len={"ena_mem": 0x20000})
        check(m.state("ST_ENA_USE_LLQ") == 0, f"{name}: the low-latency queue is used")
        nic_works(m, f"{name}: falls back to host memory")
    m = device(bar_len={"ena_mem": 0x800})
    check(m.state("ST_ENA_USE_LLQ") == 0, "a memory BAR of 2 KiB cannot hold the queue")
    nic_works(m, "a small memory BAR")


def test_h16_what_the_device_says_about_itself_is_checked():
    for which in ("tx_cq_depth", "rx_cq_depth"):
        for depth in (0, 1, 16, 31, 33, 64, 0xFFFF):
            nic_is_down(device(ena={which: depth}), f"{which} {depth}")
    for mac in (b"\0" * 6, b"\xff" * 6, b"\x01\0\x5e\0\0\x01", b"\x33\x33\0\0\0\x01"):
        nic_is_down(device(ena={"mac": mac}), f"MAC {mac.hex()}")


ADMIN = ((8, 1), (3, 0), (1, 1), (1, 2))    # device attributes, completion queues, TX and RX submission queue


def test_h16_admin_completions_must_match_the_command():
    def rsp_with(r, **kw):
        r = bytearray(r)
        cid = struct.unpack_from("<H", r)[0]
        struct.pack_into("<H", r, 0, kw.get("cid", lambda c: c)(cid) & 0xFFFF)
        r[2] = kw.get("status", r[2])
        r[3] ^= kw.get("phase", 0)
        return r

    cases = {
        "another command id": lambda r: [rsp_with(r, cid=lambda c: c ^ 1)], "the id of the command before": lambda r: [rsp_with(r, cid=lambda c: c - 1)],
        "an id out of range": lambda r: [rsp_with(r, cid=lambda c: c ^ 0x800)], "an error status": lambda r: [rsp_with(r, status=1)], "an unknown status": lambda r: [rsp_with(r, status=0xFF)],
    }
    for name, make in cases.items():
        for want in ADMIN:
            hit = []

            def fault(op, feat, r):
                if (op, feat) != want or hit:
                    return None
                hit.append(1)
                return make(r)

            m = device(lambda sim: setattr(sim, "ena_admin_fault", fault))
            check(hit, f"command {want} was never sent")
            nic_is_down(m, f"command {want}: {name}")


def test_h16_an_admin_timeout_gives_the_device_up():
    for want in ADMIN:
        after = []

        def fault(op, feat, r, want=want):
            if after or (op, feat) == want:
                after.append((op, feat))
                return []
            return None

        m = device(lambda sim: setattr(sim, "ena_admin_fault", fault))
        check(len(after) == 1, f"after the timeout of {want} the driver sent more commands: {after}")
        nic_is_down(m, f"no completion for {want}")


def test_h16_a_late_or_doubled_admin_completion_is_not_the_next_answer():
    """The completion of one command, posted twice, must not be read as the answer to the next."""
    for want in ADMIN[:3]:
        hit = []

        def fault(op, feat, r, want=want):
            if (op, feat) == want and not hit:
                hit.append(1)
                twin = bytearray(r)             # the next slot of the ring, same phase
                return [r, twin]
            return None

        m = device(lambda sim: setattr(sim, "ena_admin_fault", fault))
        nic_is_down(m, f"the completion of {want} came twice")


def test_h16_tx_completions_must_name_an_outstanding_buffer():
    m = Machine()
    sim = m.sim
    for name, make in {"twice": lambda c: [c, c], "an id out of range": lambda c: [{**c, "req_id": 16}, c], "id 65535": lambda c: [{**c, "req_id": 65535}, c], "id 32 + n": lambda c: [{**c, "req_id": c["req_id"] + 32}, c],
                       "one that is not outstanding": lambda c: [{**c, "req_id": (c["req_id"] + 5) % 16}, c], "an error status": lambda c: [{**c, "status": 7}]}.items():
        before = m.state("ST_ENA_BAD_CQE") if "ST_ENA_BAD_CQE" in EQU else None
        sim.ena_tx_fault = make
        for _ in range(40):
            check(pings(m), f"{name}: the machine went silent")
        sim.ena_tx_fault = None
        check(not sim.ena_errors, f"{name}: {sim.ena_errors[:3]}")
        if name != "an error status":
            check(before is None or m.state("ST_ENA_BAD_CQE") > before, f"{name}: not counted")
    nic_works(m, "after the faults")


def test_h16_without_tx_completions_no_buffer_is_used_twice():
    m = Machine()
    sim, held = m.sim, []
    sim.ena_tx_fault = lambda c: held.append(c) or []
    replies = sum(pings(m) for _ in range(60))
    check(not sim.ena_errors, f"a buffer the device still reads was filled again: {sim.ena_errors[:3]}")
    check(len(held) == replies and 8 <= replies <= 16, f"{replies} frames left without a completion")
    sim.ena_tx_fault = None
    for c in reversed(held):            # they come at last, in another order
        sim.ena_post_tx(**c)
    for _ in range(40):
        check(pings(m), "the machine does not send again after the completions came")
    nic_works(m, "after late completions")


def test_h16_rx_completions_are_checked_field_by_field():
    m = Machine()
    sim, both = m.sim, (1 << 26) | (1 << 27)
    frame = ip4(1, echo(b"x" * 200))
    cases = {
        "an id out of range": lambda c: [{**c, "req_id": 32}], "id 65535": lambda c: [{**c, "req_id": 65535}], "id n + 32": lambda c: [{**c, "req_id": c["req_id"] + 32}],
        "no length": lambda c: [{**c, "len": 0}], "13 bytes": lambda c: [{**c, "len": 13}], "one byte more than posted": lambda c: [{**c, "len": 1601}], "65535 bytes": lambda c: [{**c, "len": 65535}],
        "an offset past the end": lambda c: [{**c, "len": 1400, "offset": 255}], "not the last buffer": lambda c: [{**c, "flags": c["flags"] & ~(1 << 27)}],
        "not the first buffer": lambda c: [{**c, "flags": c["flags"] & ~(1 << 26)}], "neither": lambda c: [{**c, "flags": c["flags"] & ~both}],
    }
    for name, make in cases.items():
        sim.ena_rx_fault = make
        for _ in range(3):
            sent = m.exchange(frame)
            check(not sent, f"{name}: a frame was taken from the completion")
        sim.ena_rx_fault = None
        check(not sim.cpu.halted, f"{name}: the kernel halted")
        check(not sim.ena_errors, f"{name}: {sim.ena_errors[:3]}")
        check(pings(m), f"{name}: the next good frame is not answered")
    # the same buffer completed twice: the second one names a buffer the device no longer holds
    sim.ena_rx_fault = lambda c: [c, c]
    for _ in range(20):
        sent = m.exchange(frame)
        check(len(sent) == 1, f"a doubled completion was processed {len(sent)} times")
    sim.ena_rx_fault = None
    # a completion for a buffer still in the queue: the device says 9 while it wrote elsewhere
    nic_works(m, "after the faults")


def test_h16_a_full_frame_at_an_offset_is_read_where_it_is():
    m = Machine()
    frame = ip4(1, echo(b"y" * 100))

    def shifted(c):
        base = EQU["WS_ENA_OFF"] + EQU["ENA_RX_BUFS_OFF"] + c["req_id"] * 2048
        m.sim.cpu.mem_write(WS_ALLOC_BASE + base, b"\0" * 10 + frame)
        return [{**c, "offset": 10}]

    m.sim.ena_rx_fault = shifted
    sent = m.exchange(frame)
    check(sent and sent[0][34] == 0 and b"y" * 100 in sent[0], f"the frame at offset 10 was not read: {sent}")


def test_h16_a_boot_without_an_address_says_why():
    """Only a boot on the real device shows whether it marks every frame as first and last and fills in every checksum."""
    def bad_checksum(what, reply):
        return [reply[:40] + bytes([reply[40] ^ 1 or 1, reply[41]]) + reply[42:]] if what in ("offer", "ack") else None

    for name, rx, vpc, line in (
        ("a device that never sets `first`", lambda c: [{**c, "flags": c["flags"] & ~(1 << 26)}], None, "[NET] no address: frames=0 refused=5 bad_checksum=0"),
        ("replies with a wrong UDP checksum", None, bad_checksum, "[NET] no address: frames=5 refused=0 bad_checksum=5"),
        ("a network that never answers", None, lambda what, reply: [], "[NET] no address: frames=0 refused=0 bad_checksum=0"),
        ("a normal boot", None, None, None)):
        m = Machine(boot=False)

        def prep(sim):
            sim.ena_rx_fault, sim.vpc_fault = rx, vpc

        m.boot(prep, expect_ready=False)
        said = [ln.strip() for ln in m.uart.splitlines() if "no address" in ln]
        check(said == ([line] if line else []), f"{name}: the console says {said}")


def test_h16_queue_indexes_wrap():
    m = Machine()
    sim = m.sim
    skip = 65536 - 64                   # whole rings, so descriptors and phases stay where they are
    for name, attr in (("ST_ENA_RX_PROD", "ena_rx_sq_tail"), ("ST_ENA_RX_CONS", None), ("ST_ENA_TX_PROD", "ena_tx_sq_head"), ("ST_ENA_TX_CONS", None)):
        m.poke_state(name, struct.pack("<I", m.state(name) + skip))
        if attr:
            setattr(sim, attr, (getattr(sim, attr) + skip) & 0xFFFF)
    sim.ena_rx_sq_head = (sim.ena_rx_sq_head + skip) & 0xFFFF
    for n in range(200):
        check(pings(m), f"the machine went silent {n} frames after the jump")
    check(not sim.ena_errors, f"{sim.ena_errors[:3]}")
    nic_works(m, "past the wrap")


def test_h16_dma_stays_in_the_device_window():
    m = Machine(boot=False, bar_len={"ena_mem": 0x20000})
    m.boot(lambda sim: setattr(sim, "dma_log", set()))
    m.http("GET", "/")
    base = (WS_ALLOC_BASE + EQU["WS_ENA_OFF"]) >> 12
    pages = {p >> 12 if p > 1 << 24 else p for p in m.sim.dma_log}
    nvme = (WS_ALLOC_BASE + EQU["WS_NVME_OFF"]) >> 12
    stray = {p for p in pages if not base <= p < base + 32 and not nvme <= p < base}
    check(not stray, f"the ENA device was given pages outside its window: {[hex(p) for p in sorted(stray)[:4]]}")


# ============================================================ everything at once
def fuzz(m: Machine, rng: random.Random, make, seconds: float, each=None) -> int:
    end, n = time.monotonic() + seconds, 0
    while time.monotonic() < end:
        for _ in range(24):
            m.sim.inject_rx_frame(make())
            n += 1
        m.sim.client_rx_frames.clear()
        m.sim.step_os(60_000_000)
        check(not m.sim.cpu.halted, f"the kernel halted after {n} frames: {m.sim.uart_out.decode('latin-1')[-200:]}")
        check(not m.sim.ena_errors, f"after {n} frames: {m.sim.ena_errors[:3]}")
        if each:
            each(n)
    return n


def mutate(rng: random.Random, f: bytes) -> bytes:
    b = bytearray(f)
    for _ in range(rng.choice((1, 1, 2, 3, 8))):
        kind = rng.randrange(5)
        if kind == 0 and b:
            b[rng.randrange(len(b))] ^= 1 << rng.randrange(8)
        elif kind == 1 and b:
            b[rng.randrange(len(b))] = rng.choice((0, 1, 0x7F, 0x80, 0xFF, rng.randrange(256)))
        elif kind == 2:
            del b[rng.randrange(len(b) + 1) :]
        elif kind == 3:
            b += rng.randbytes(rng.choice((1, 7, 40, 600)))
        elif len(b) > 20:
            i = rng.randrange(12, len(b) - 1)
            b[i : i + 2] = struct.pack(">H", rng.choice((0, 1, 19, 20, 0xFFFF, rng.randrange(65536))))
    b = b[:1514]
    if rng.random() < 0.7 and len(b) >= 54 and b[12:14] == b"\x08\x00":     # most of them with checksums that hold
        b[14] = 0x45 if rng.random() < 0.95 else b[14]
        tot = struct.unpack_from(">H", b, 16)[0]
        if rng.random() < 0.9:
            struct.pack_into(">H", b, 16, len(b) - 14)
            tot = len(b) - 14
        struct.pack_into(">H", b, 24, 0)
        struct.pack_into(">H", b, 24, inet_checksum(bytes(b[14:34])))
        if b[23] == 6 and 40 <= tot <= len(b) - 14:
            struct.pack_into(">H", b, 50, 0)
            pseudo = bytes(b[26:34]) + struct.pack(">HH", 6, tot - 20)
            struct.pack_into(">H", b, 50, inet_checksum(pseudo + bytes(b[34 : 14 + tot])))
        elif b[23] == 1 and 28 <= tot <= len(b) - 14:
            struct.pack_into(">H", b, 36, 0)
            struct.pack_into(">H", b, 36, inet_checksum(bytes(b[34 : 14 + tot])))
    elif rng.random() < 0.7 and len(b) >= 62 and b[12:14] == b"\x86\xdd":
        struct.pack_into(">H", b, 18, len(b) - 54)
        struct.pack_into(">H", b, 56, 0)
        struct.pack_into(">H", b, 56, inet_checksum(bytes(b[22:54]) + struct.pack(">II", len(b) - 54, 58) + bytes(b[54:])))
    return bytes(b)


def foreign_ranges(end: int = 0xE000) -> list[tuple[int, int]]:
    """STATE without the fields a frame may change: counters, ENA indexes, the firewall bucket, TCP slots and the network's section."""
    own = [(EQU["ST_PROGRAM"], EQU["ST_PROGRAM"] + 0x594), (EQU["CPU_SAVED_SP"], EQU["CPU_ELR"] + 8)] if PROGRAM else []       # its registers, after a question of the test itself
    own += [(EQU["ST_REST_NEXT"], EQU["ST_REST_NEXT"] + 8),          # when it looks again for requests that wait; that none of them does stays checked
            (EQU["ST_NET_PRIV"], EQU["ST_NET_PRIV"] + 0x100), (EQU["ST_TCP_TABLE"], EQU["ST_TCP_TABLE"] + 0x400), (0x0C00, 0x0E00),
            (EQU["ST_OS_WORD"] + 2, EQU["ST_OS_WORD"] + 3)]        # whose turn it is next (bf_sched_next_cursor)
    for name, off in EQU.items():
        if name.startswith("ST_ENA_") or name in ("ST_IPV6_PKTS", "ST_RX_PKTS", "ST_TX_PKTS", "ST_FW_DROPS", "ST_FW_SYN_TOKENS", "ST_SCHED_CURSOR", "ST_IP_ID"):
            own.append((off, off + 8))
    out, at = [], 0
    for a, b in sorted(own):
        if a > at:
            out.append((at, a))
        at = max(at, b)
    return [*out, (at, end)]


def test_fuzz_random_and_mutated_frames():
    """About 30 s, seeded. Nothing here completes a request, so nothing outside the network's own state may change."""
    m = Machine()
    seed = int(os.environ.get("ADAMANT_FUZZ_SEED", "20261223"))
    rng = random.Random(seed)
    c = in_state(m, 2)
    offer = with_dhcp_frames()
    corpus = [seg(), seg(flags=ACK), seg(flags=PSH | ACK, data=b"GET /", sport=c.sport, seq=c.seq, ack=c.ack), seg(flags=RST, sport=c.sport, seq=c.seq + 9), seg(dport=443), seg(IMDS_IP, 80, 50000, 1, 2, SYN | ACK),
              ip4(1, echo()), ip4(1, echo(b"z" * 1400)), arp(1, GW_MAC, GW_IP, b"\0" * 6, OUR_IP), arp(2, EVIL_MAC, GW_IP, OUR_MAC, OUR_IP), v6(icmp6(128, 0, PING6)),
              v6(icmp6(135, 0, b"\0" * 4 + OUR6 + b"\x01\x01" + GW_MAC)), v6(icmp6(135, 0, b"\0" * 4 + OUR6, dst=SOL6), dst=SOL6, dst_mac=SOL_MAC), *offer]
    foreign = foreign_ranges()

    def foreign_state() -> bytes:
        page = bytes(m.sim.cpu.mem_read(m.sim.state_at, 0xE000))
        return b"".join(page[a:b] for a, b in foreign)

    before, disk, kept = foreign_state(), m.digest(), (lease(m), m.state_bytes("ST_GW_MAC_BYTES", 6), iid(m), credential(m))

    def make() -> bytes:
        if rng.random() < 0.1:
            head = OUR_MAC + GW_MAC + rng.choice((b"\x08\x00", b"\x08\x06", b"\x86\xdd", rng.randbytes(2)))
            return (head if rng.random() < 0.8 else rng.randbytes(14)) + rng.randbytes(rng.choice((0, 1, 27, 28, 46, 60, 300, 1500)))
        return mutate(rng, rng.choice(corpus))

    def each(n: int) -> None:
        now = foreign_state()
        if now != before:
            flat = [i for a, b in foreign for i in range(a, b)]
            where = [hex(flat[i]) for i in range(len(now)) if now[i] != before[i]]
            raise AssertionError(f"seed {seed}: state outside the network changed after {n} frames at {where[:8]}")
        check((lease(m), m.state_bytes("ST_GW_MAC_BYTES", 6), iid(m), credential(m)) == kept, f"seed {seed}: configuration changed after {n} frames")

    n = fuzz(m, rng, make, 25 if pick_backend() == "hvf" else 40, each)
    check(n > 200, f"only {n} frames")
    check(m.digest() == disk, f"seed {seed}: the volumes changed")
    m.scale_clock(100)
    m.sim.run_for(0.6)
    check(not m.slots(), f"seed {seed}: slots are held for good: {m.slots()}")
    answers(m)
    print(f"{n} frames")


def with_dhcp_frames() -> list[bytes]:
    got = []
    with_vpc(lambda what, reply: got.append(reply) and None)
    return got[:2]


def emptied(m: Machine) -> bool:
    """Whether every slot is free within 120 "seconds" of a clock that runs 100 times too fast. In short rounds: freeing a slot takes
    several steps, and a host that stands still lets the seconds pass without any of them."""
    for _ in range(40):
        if not m.slots():
            break
        m.sim.run_for(0.03)
    return not m.slots()


def test_fuzz_segments_of_a_live_connection():
    """Mutated segments of connections that carry requests; the volumes and the credential must stay as they are."""
    m = Machine()
    m.claim()
    rng = random.Random(0xADA)
    disk, cred = m.digest(), credential(m)
    end, n = time.monotonic() + (8 if pick_backend() == "hvf" else 20), 0
    while time.monotonic() < end:
        m.poke_state("ST_FW_SYN_TOKENS", struct.pack("<I", 200))
        c = m.tcp(rng.choice((80, 443)), src_ip=0x0E000000 + n)
        sa = tcp_out(m.exchange(c.frame(SYN, ack=0)), c.sport)
        n += 1
        if not sa or sa[0].flags != SYN | ACK:
            m.scale_clock(100)
            check(emptied(m), f"no slot is ever free again: {m.slots()}")
            m.poke_state("ST_TIMER_HZ", struct.pack("<Q", m.state("ST_TIMER_HZ", 8) * 100))
            continue
        c.seq, c.ack = c.seq + 1, (sa[0].seq + 1) & M32
        frames = [c.frame(ACK), c.frame(PSH | ACK, GET), c.frame(PSH | ACK, b"\x16\x03\x01\x00\x40" + rng.randbytes(64)), c.frame(FIN | ACK, seq=c.seq + len(GET))]
        c.window = rng.choice((0, 1, 500, 1360, 65535))
        m.exchange(*[mutate(rng, f) if rng.random() < 0.6 else f for f in frames], *[mutate(rng, rng.choice(frames)) for _ in range(6)], step=200_000_000)
        check(not m.sim.cpu.halted, f"the kernel halted after {n} connections: {m.sim.uart_out.decode('latin-1')[-200:]}")
        check(not m.sim.ena_errors, f"{m.sim.ena_errors[:3]}")
    check(m.digest() == disk and credential(m) == cred, "stored state changed")
    m.scale_clock(100)
    check(emptied(m), f"slots are held for good: {m.slots()}")
    print(f"{n} connections")


def test_fw_a_new_burst_cap_keeps_the_address_rule_of_an_older_volume():
    """Changing only the burst cap neither touches nor judges the address rule: a mask that would be refused today stays in force."""
    m = Machine()
    owner = m.claim()
    rule = lambda: (m.state("ST_FW_DENY_IP"), m.state("ST_FW_DENY_MASK"), m.state("ST_FW_SYN_CAP"))  # noqa: E731
    check(not m.mcp("firewall_rule", {"deny_ipv4": 0xCB007109, "deny_mask": 0xFFFFFFFF}, token=owner).error, "a rule")
    m.poke_state("ST_FW_DENY_MASK", struct.pack("<I", 0xFE000000))
    r = m.mcp("firewall_rule", {"deny_ipv4": None, "syn_burst_cap": 512}, token=owner)
    check(not r.error and rule() == (0xCB007109, 0xFE000000, 512), f"{r} {rule()}")
    r = m.mcp("firewall_rule", {"deny_ipv4": 0xCB007109, "deny_mask": 0xFE000000}, token=owner)
    check(r.error and r.data["status"] == 422 and rule() == (0xCB007109, 0xFE000000, 512), f"asked for, such a mask is refused: {r} {rule()}")
