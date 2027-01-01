"""TLS 1.3 on :443 against a scripted client that says exactly what it is told to, and against OpenSSL (L-05, L-06, H-18)."""
from __future__ import annotations

import os
import random
import shutil
import socket
import subprocess
import threading
import time

from cryptolib import aead_open, aead_seal, expand_label, hmac256, p256_pub, p256_verify, x25519
from harness import *  # noqa: F403
import hashlib

EMPTY = hashlib.sha256(b"").digest()
HRR = hashlib.sha256(b"HelloRetryRequest").digest()
CERT_VERIFY = b" " * 64 + b"TLS 1.3, server CertificateVerify\0"
GET = b"GET /.well-known/adamant.json HTTP/1.1\r\nHost: a\r\n\r\n"
CCS = b"\x14\3\3\0\1\1"
UNEXPECTED, BAD_MAC, OVERFLOW, HANDSHAKE, ILLEGAL, DECODE, DECRYPT, VERSION, MISSING, NO_ALPN = 10, 20, 22, 40, 47, 50, 51, 70, 109, 120


def v8(b: bytes) -> bytes:
    return bytes([len(b)]) + b


def v16(b: bytes) -> bytes:
    return struct.pack(">H", len(b)) + b


def u16s(*v: int) -> bytes:
    return b"".join(struct.pack(">H", x) for x in v)


def record(kind: int, body: bytes, version: int = 0x0303) -> bytes:
    return struct.pack(">BHH", kind, version, len(body)) + body


def message(kind: int, body: bytes) -> bytes:
    return struct.pack(">I", kind << 24 | len(body)) + body


def share(group: int, key: bytes) -> bytes:
    return u16s(group) + v16(key)


class Keys:
    def __init__(self, secret: bytes):
        self.secret, self.seq = secret, 0
        self.key, self.iv = expand_label(secret, b"key", b"", 32), expand_label(secret, b"iv", b"", 12)

    def nonce(self) -> bytes:
        n = (int.from_bytes(self.iv, "big") ^ self.seq).to_bytes(12, "big")
        self.seq += 1
        return n

    def next(self) -> "Keys":
        return Keys(expand_label(self.secret, b"traffic upd", b"", 32))


class Client:
    """One connection. `alert` is the last alert the server sent, `closed` whether it has sent its FIN."""

    def __init__(self, m, seed: int = 1, sid: bytes = b"\x77" * 32, src: int | None = None):
        self.m, self.sid = m, sid
        self.priv = hashlib.sha256(b"client %d" % seed).digest()
        self.pub = x25519(self.priv, (9).to_bytes(32, "little"))
        self.random = hashlib.sha256(b"random %d" % seed).digest()
        self.tcp = m.tcp(443, **({"src_ip": src} if src else {}))
        self.tcp.connect()
        self.wire = b""
        self.rx: Keys | None = None
        self.tx: Keys | None = None
        self.closed = False
        self.alert: int | None = None
        self.protected_alert = False
        self.transcript = b""
        self.msgs: list[bytes] = []
        self.data = b""
        self.records: list[int] = []
        self.finished = b""
        self.blind = False              # look at record framing and plaintext alerts only

    # --- wire
    def push(self, data: bytes) -> "Client":
        """One segment, then everything the server has to say to it."""
        segs = self.tcp.send(0x18, data, step=150_000_000)      # room for a whole handshake on the slow backend
        self.tcp.seq = (self.tcp.seq + len(data)) & 0xFFFFFFFF
        while segs:
            fresh = False
            for s in segs:
                if s.data and s.seq == self.tcp.ack:
                    self.wire += s.data
                    self.tcp.ack = (self.tcp.ack + len(s.data)) & 0xFFFFFFFF
                    fresh = True
                if s.flags & 5 and not self.closed:
                    self.closed = True
                    self.tcp.ack = (self.tcp.ack + 1) & 0xFFFFFFFF
                    self.tcp.send(0x11)                 # our FIN frees the server's slot
            segs = self.tcp.send(0x10) if fresh and not self.closed else []
        self.parse()
        return self

    def send(self, data: bytes, size: int = 1200) -> "Client":
        for i in range(0, len(data), size):
            self.push(data[i : i + size])
        return self

    def drop(self) -> None:
        if not self.closed:
            self.tcp.send(0x04)

    def parse(self) -> None:
        while len(self.wire) >= 5 and len(self.wire) >= 5 + int.from_bytes(self.wire[3:5], "big"):
            n = int.from_bytes(self.wire[3:5], "big")
            head, body, self.wire = self.wire[:5], self.wire[5 : 5 + n], self.wire[5 + n :]
            kind = head[0]
            self.records.append(kind)
            check(head[1:3] == b"\3\3" and 0 < n <= 16640, f"malformed record header {head.hex()}")
            if kind == 20:
                check(body == b"\1", "malformed change_cipher_spec")
                continue
            if self.blind:
                if kind == 21:
                    self.alert = body[1]
                continue
            inside = False
            if kind == 23:
                check(self.rx is not None, "protected record before the keys")
                plain = aead_open(self.rx.key, self.rx.nonce(), head, body)
                check(plain is not None, "the server's record does not open")
                plain = plain.rstrip(b"\0")
                kind, body, inside = plain[-1], plain[:-1], True
            if kind == 21:
                check(len(body) == 2 and body[0] == (1 if body[1] == 0 else 2), f"malformed alert {body.hex()}")
                self.alert, self.protected_alert = body[1], inside
            elif kind == 22:
                self.handshake(body)
            else:
                check(kind == 23 and self.tx is not None, f"record of type {kind}")
                self.data += body

    def handshake(self, body: bytes) -> None:
        while body:
            n = 4 + int.from_bytes(body[1:4], "big")
            msg, body = body[:n], body[n:]
            self.msgs.append(msg)
            kind = msg[0]
            if kind == 24:
                check(msg == b"\x18\0\0\1\0", f"KeyUpdate {msg.hex()}")
                self.rx = self.rx.next()
                continue
            if kind == 2:
                self.server_hello(msg)
                continue
            if kind == 15:
                self.cert_verify_hash = hashlib.sha256(self.transcript).digest()
            if kind == 20:
                want = hmac256(expand_label(self.s_hs, b"finished", b"", 32), hashlib.sha256(self.transcript).digest())
                check(msg[4:] == want, "the server's Finished is wrong")
            self.transcript += msg
            if kind == 20:
                h = hashlib.sha256(self.transcript).digest()
                self.finished = message(20, hmac256(expand_label(self.c_hs, b"finished", b"", 32), h))
                self.c_ap = expand_label(self.master, b"c ap traffic", h, 32)
                self.rx = Keys(expand_label(self.master, b"s ap traffic", h, 32))

    def server_hello(self, msg: bytes) -> None:
        self.server_random = msg[6:38]
        check(msg[4:6] == b"\3\3" and msg[38:39 + len(self.sid)] == v8(self.sid), "ServerHello version or session id")
        rest = msg[39 + len(self.sid) :]
        check(rest[:3] == b"\x13\3\0" and int.from_bytes(rest[3:5], "big") == len(rest) - 5, "ServerHello suite")
        exts, at = {}, 5
        while at < len(rest):
            t, n = struct.unpack_from(">HH", rest, at)
            exts[t] = rest[at + 4 : at + 4 + n]
            at += 4 + n
        check(exts.get(43) == b"\3\4" and set(exts) == {43, 51}, f"ServerHello extensions {exts}")
        if self.server_random == HRR:
            check(exts[51] == b"\0\x1d", "the HelloRetryRequest names another group")
            self.transcript = message(254, hashlib.sha256(self.transcript).digest()) + msg
            return
        check(exts[51][:4] == b"\0\x1d\0\x20", "ServerHello share")
        self.server_share = exts[51][4:]
        self.transcript += msg
        h = hashlib.sha256(self.transcript).digest()
        early = hmac256(b"\0" * 32, b"\0" * 32)
        hs = hmac256(expand_label(early, b"derived", EMPTY, 32), x25519(self.priv, self.server_share))
        self.c_hs, self.s_hs = expand_label(hs, b"c hs traffic", h, 32), expand_label(hs, b"s hs traffic", h, 32)
        self.master = hmac256(expand_label(hs, b"derived", EMPTY, 32), b"\0" * 32)
        self.rx, self.tx = Keys(self.s_hs), Keys(self.c_hs)

    # --- what a client says
    def exts(self) -> dict[int, bytes]:
        return {
            0: v16(b"\0" + v16(b"adamant.local")),
            10: v16(u16s(0x001D)),
            13: v16(u16s(0x0403, 0x0804)),
            16: v16(v8(b"h2") + v8(b"http/1.1")),
            43: v8(u16s(0x0304)),
            51: v16(share(0x1D, self.pub)),
        }

    def hello(self, change: dict | None = None, *, suites: bytes = u16s(0x1303), comp: bytes = b"\1\0", sid: bytes | None = None,
              tail: bytes = b"", raw_exts: bytes | None = None, version: int = 0x0303) -> bytes:
        """ClientHello message. `change` maps an extension type to new contents, or to None to leave it out."""
        e = {**self.exts(), **(change or {})}
        body = raw_exts if raw_exts is not None else b"".join(u16s(t) + v16(b) for t, b in e.items() if b is not None)
        return message(1, u16s(version) + self.random + v8(self.sid if sid is None else sid) + v16(suites) + comp + v16(body) + tail)

    def start(self, change: dict | None = None, size: int = 1200, **kw) -> "Client":
        msg = self.hello(change, **kw)
        self.transcript += msg
        return self.send(record(22, msg, 0x0301), size)

    def seal(self, kind: int, body: bytes, pad: int = 0, keys: Keys | None = None) -> bytes:
        k = keys or self.tx
        n = len(body) + 1 + pad + 16
        head = struct.pack(">BHH", 23, 0x0303, n)
        return head + aead_seal(k.key, k.nonce(), head, body + bytes([kind]) + b"\0" * pad)

    def finish(self) -> "Client":
        self.push(CCS + self.seal(22, self.finished))
        self.tx = Keys(self.c_ap)
        return self

    def open(self, change: dict | None = None) -> "Client":
        self.start(change)
        check(self.finished, f"no server flight: alert {self.alert}")
        return self.finish()

    def request(self) -> "Client":
        return self.send(self.seal(23, GET))

    # --- verdicts
    def served(self, what: str = "") -> None:
        check(b" 200 " in self.data[:20], f"{what}: no answer (alert {self.alert}, closed {self.closed}, {self.data[:60]!r})")
        check(self.alert == 0 and self.protected_alert and self.closed, f"{what}: the answer does not end with close_notify")

    def refused(self, alert: int, what: str) -> None:
        check(self.alert == alert and self.closed, f"{what}: alert {self.alert} instead of {alert}, closed {self.closed}")
        check(not self.data, f"{what}: data was served")


def alive(m) -> None:
    st, _, _ = m.http("GET", "/.well-known/adamant.json")
    check(st == 200 and not m.sim.cpu.halted, f"the machine no longer serves: {st}")


def handshakes(m) -> int:
    return m.state("ST_TLS_HANDSHAKES", 8)


def session(m, field: str) -> int:
    """Offset in the workspace of a TLSS_ field of the newest live session (states 1 and 2)."""
    for slot in range(16):
        at = EQU["WS_TLS_SESS_OFF"] + slot * 0x8000
        if int.from_bytes(m.workspace(at, 4), "little") in (1, 2):
            return at + EQU[field]
    raise AssertionError("no live session")


def poke(m, off: int, data: bytes) -> None:
    m.sim.cpu.mem_write(WS_ALLOC_BASE + off, data)  # noqa: F405


# --- the good cases -------------------------------------------------------------------------------------------------

def test_l06_handshake_is_what_rfc8446_says():
    m = Machine()
    c = Client(m).open()
    check([x[0] for x in c.msgs] == [2, 8, 11, 15, 20], f"flight {[x[0] for x in c.msgs]}")
    check(c.records[:2] == [22, 20], "ServerHello, then change_cipher_spec")
    check(c.msgs[1] == message(8, v16(u16s(16) + v16(v16(v8(b"http/1.1"))))), "EncryptedExtensions")
    pub = m.state_bytes("ST_TLS_P256_PUB", 65)
    check(pub[1:] in c.msgs[2], "the certificate does not carry the TLS key")
    cv = c.msgs[3]
    check(cv[4:6] == b"\4\3" and p256_verify(pub, CERT_VERIFY + c.cert_verify_hash, cv[8:]), "CertificateVerify")
    c.request().served("plain client")
    # without a session id there is no compatibility change_cipher_spec, without ALPN no ALPN answer
    c = Client(m, sid=b"").start({16: None, 0: None})
    check(20 not in c.records and c.msgs[1] == message(8, b"\0\0"), "EncryptedExtensions without ALPN")
    c.push(c.seal(22, c.finished))
    c.tx = Keys(c.c_ap)
    c.request().served("minimal client")


def test_l06_key_schedule_rfc8448():
    from cryptolib import Bare

    x = bytes.fromhex
    b = Bare()
    out = b.buf(32)
    shared = x("8bd4054fb55b9d63fdfbacf9f04b9f0d35e6d63f537563efd46272900f89492d")
    derived = x("6f2615a108c702c5678f54fc9dbab69716c076189c48250cebeac3576c3611ba")
    hs = x("1dc826e93606aa6fdc0aadc12f741b01046aa6b99f691ed221a9f0ca043fbeac")
    th = x("860c06edc07858ee8e78f0e7428c58edd6b43f2ca3e6e95f02ed063cf0e1cad8")
    check(hmac256(derived, shared) == hs, "the vectors themselves")
    b.call("crypto_hkdf_extract", b.data(derived), b.data(shared), 32, out.addr)
    check(out.get() == hs, "handshake secret")
    shs = "b67b7d690cc16c4e75e54213cb2d37b4e9c912bcded9105d42befd59d391ad38"
    master = "18df06843d13a08bf2a449844c5f8a478001bc4d4c627984d5a41da8d0402919"
    for secret, label, ctx, want in (
        (hs.hex(), b"derived", EMPTY, "43de77e0c77713859a944db9db2590b53190a65b3ee2e4f12dd7a0bb7ce254b4"),
        (hs.hex(), b"c hs traffic", th, "b3eddb126e067f35a780b3abf45e2d8f3b1a950738f52e9600746a0e27a55a21"),
        (hs.hex(), b"s hs traffic", th, shs),
        (shs, b"iv", b"", "5d313eb2671276ee13000b30"),
    ):
        n = len(want) // 2
        check(b.call("crypto_hkdf_expand_label", b.data(x(secret)), b.data(label), len(label), b.data(ctx), len(ctx), n, out.addr) == 1, "refused")
        check(out.get(n) == x(want) == expand_label(x(secret), label, ctx, n), f"{label}")
    b.call("crypto_hkdf_extract", b.data(x("43de77e0c77713859a944db9db2590b53190a65b3ee2e4f12dd7a0bb7ce254b4")), b.data(b"\0" * 32), 32, out.addr)
    check(out.get() == x(master), "master secret")


def test_l06_messages_in_any_number_of_pieces():
    m = Machine()
    for size in (1, 7, 64):
        c = Client(m).start(size=size)
        check(c.finished, f"ClientHello in {size}-byte segments: alert {c.alert}")
        c.drop()
    # the ClientHello over many records, the Finished over several records and segments, two records in one segment
    c = Client(m)
    msg = c.hello()
    c.transcript = msg
    c.send(b"".join(record(22, msg[i : i + 9]) for i in range(0, len(msg), 9)), 100)
    check(c.finished, f"ClientHello in 9-byte records: alert {c.alert}")
    n = handshakes(m)
    parts = [c.finished[:1], c.finished[1:4], c.finished[4:20], c.finished[20:]]
    c.push(CCS + c.seal(22, parts[0]))
    c.push(c.seal(22, parts[1], pad=50))
    c.push(c.seal(22, parts[2]) )
    check(handshakes(m) == n, "a partial Finished was accepted")
    last = c.seal(22, parts[3])
    c.tx = Keys(c.c_ap)
    c.send(last + c.seal(23, GET[:10]) + c.seal(23, b"") + c.seal(23, GET[10:], pad=300), 37)
    c.served("fragmented Finished, coalesced request")
    # a large ClientHello
    c = Client(m).start({21: b"\0" * 9000})
    check(c.finished, f"9000 bytes of padding: alert {c.alert}")
    c.drop()
    alive(m)


def test_l06_hello_retry_request():
    m = Machine()
    p256 = share(0x17, b"\4" + b"\1" * 64)
    c = Client(m).start({10: v16(u16s(0x17, 0x1D)), 51: v16(p256)})
    check(c.server_random == HRR and c.records == [22, 20] and not c.closed, f"no HelloRetryRequest: alert {c.alert}")
    c.records.clear()
    c.push(CCS)
    c.start({10: v16(u16s(0x17, 0x1D))})
    check(c.finished and c.records[0] == 22 and 20 not in c.records, f"second ClientHello: alert {c.alert}")
    c.finish().request().served("after HelloRetryRequest")
    c = Client(m).start({51: v16(b"")})
    check(c.server_random == HRR, "empty key_share")
    c.start({51: v16(b"")})
    c.refused(ILLEGAL, "a second ClientHello without the share")


# --- negotiation ----------------------------------------------------------------------------------------------------

def test_l06_negotiation_refusals_name_the_reason():
    m = Machine()
    c = Client(m)
    x = share(0x1D, c.pub)
    psk = v16(v16(b"ticket") + b"\0" * 4) + v16(v8(b"\1" * 32))
    e = c.exts()
    c.drop()
    raw = lambda *p: b"".join(u16s(t) + v16(b) for t, b in p)  # noqa: E731
    cases = [
        ("no supported_versions", VERSION, {43: None}, {}),
        ("TLS 1.2 only", VERSION, {43: v8(u16s(0x0303))}, {}),
        ("no extensions", VERSION, None, {"raw_exts": b""}),
        ("AES suites only", HANDSHAKE, {}, {"suites": u16s(0x1301, 0x1302)}),
        ("no signature_algorithms", MISSING, {13: None}, {}),
        ("no supported_groups", MISSING, {10: None}, {}),
        ("no key_share", MISSING, {51: None}, {}),
        ("Ed25519 and RSA-PSS only", HANDSHAKE, {13: v16(u16s(0x0807, 0x0804))}, {}),
        ("P-256 only", HANDSHAKE, {10: v16(u16s(0x17)), 51: v16(share(0x17, b"\4" + b"\1" * 64))}, {}),
        ("a share for a group not offered", ILLEGAL, {10: v16(u16s(0x17))}, {}),
        ("ALPN h2 only", NO_ALPN, {16: v16(v8(b"h2"))}, {}),
        ("ALPN near miss", NO_ALPN, {16: v16(v8(b"http/1.10") + v8(b"http/1."))}, {}),
        ("compression", ILLEGAL, {}, {"comp": b"\2\1\0"}),
        ("31-byte share", ILLEGAL, {51: v16(share(0x1D, c.pub[:31]))}, {}),
        ("33-byte share", ILLEGAL, {51: v16(share(0x1D, c.pub + b"\0"))}, {}),
        ("two X25519 shares", ILLEGAL, {51: v16(x + x)}, {}),
        ("zero share", ILLEGAL, {51: v16(share(0x1D, b"\0" * 32))}, {}),
        ("small-order share", ILLEGAL, {51: v16(share(0x1D, b"\1" + b"\0" * 31))}, {}),
        ("duplicate extension", ILLEGAL, None, {"raw_exts": raw(*e.items(), (43, e[43]))}),
        ("PSK without modes", MISSING, {41: psk}, {}),
        ("PSK not last", ILLEGAL, None, {"raw_exts": raw((41, psk), *e.items(), (45, v8(b"\1")))}),
        ("33-byte session id", DECODE, {}, {"sid": b"\1" * 33}),
        ("odd suites", DECODE, {}, {"suites": b"\x13\3\0"}),
        ("empty suites", DECODE, {}, {"suites": b""}),
        ("trailing bytes", DECODE, {}, {"tail": b"\0"}),
        ("empty ALPN name", DECODE, {16: v16(v8(b"") + v8(b"http/1.1"))}, {}),
        ("ALPN name past its list", DECODE, {16: v16(b"\xffhttp/1.1")}, {}),
        ("ALPN list past its extension", DECODE, {16: u16s(200) + v8(b"http/1.1")}, {}),
        ("SNI past its extension", DECODE, {0: v16(b"\0" + u16s(900) + b"a")}, {}),
        ("empty SNI name", DECODE, {0: v16(b"\0\0\0")}, {}),
        ("two SNI host names", DECODE, {0: v16(b"\0" + v16(b"a") + b"\0" + v16(b"b"))}, {}),
        ("odd groups", DECODE, {10: v16(b"\0\x1d\0")}, {}),
        ("empty signature list", DECODE, {13: v16(b"")}, {}),
        ("share past its list", DECODE, {51: v16(u16s(0x1D, 64) + c.pub)}, {}),
        ("early_data with contents", DECODE, {42: b"\0"}, {}),
        ("extension header cut", DECODE, None, {"raw_exts": raw(*e.items()) + b"\0\x15\0"}),
    ]
    for what, alert, change, kw in cases:
        c = Client(m).start(change, **kw)
        c.refused(alert, what)
        check(not c.protected_alert and c.records == [21], f"{what}: {c.records}")
    c = Client(m).start({41: None, 45: v8(b"\1"), 0x1A1A: b"", 0xFF01: b"\0"})
    check(c.finished, "GREASE and unknown extensions are ignored")
    c.drop()
    c = Client(m).start({45: v8(b"\1"), 41: psk})
    check(c.finished, f"an unknown PSK falls back to a full handshake, not alert {c.alert}")
    c.drop()
    alive(m)


# --- alerts and change_cipher_spec -----------------------------------------------------------------------------------

def test_l05_plaintext_alerts_cannot_close_a_session():
    m = Machine()
    for body in (b"\2\x28", b"\1\0", b"\2\0", b"\1\x5a"):
        c = Client(m).start()
        c.push(record(21, body))
        check(not c.closed and c.alert is None, f"alert {body.hex()} before Finished closed the session")
        c.finish()
        c.push(record(21, body))
        check(not c.closed and c.alert is None, f"alert {body.hex()} closed the session")
        c.request().served(f"after a forged alert {body.hex()}")
    # they are not free either: an endless stream ends the session
    c = Client(m).open()
    c.send(record(21, b"\2\x28") * 40)
    c.refused(UNEXPECTED, "40 forged alerts")
    # before any key exists there is nothing to protect
    c = Client(m)
    c.push(record(21, b"\2\x28"))
    check(c.closed and not c.records, "an alert instead of a ClientHello")


def test_l05_authenticated_alerts_close():
    m = Machine()
    c = Client(m).open()
    c.push(c.seal(21, b"\1\0"))
    check(c.closed and c.alert == 0 and c.protected_alert, "close_notify is answered with close_notify")
    c = Client(m).open()
    c.push(c.seal(21, b"\2\x50"))
    check(c.closed and c.alert is None, "a fatal alert closes without an answer")
    c = Client(m).open()
    c.push(c.seal(21, b"\1\x5a"))
    check(not c.closed, "user_canceled alone does not close")
    c.request().served("after user_canceled")
    for body, want in ((b"\1", DECODE), (b"\1\0\1\0", DECODE), (b"", UNEXPECTED)):
        c = Client(m).open()
        c.push(c.seal(21, body))
        c.refused(want, f"alert of {len(body)} bytes")
    # a request and close_notify in one segment still gets its answer
    c = Client(m).open()
    c.push(c.seal(23, GET) + c.seal(21, b"\1\0"))
    c.served("request followed by close_notify")


def test_l05_change_cipher_spec_exactly_where_allowed():
    m = Machine()
    c = Client(m)
    c.push(CCS)
    c.refused(UNEXPECTED, "before the ClientHello")
    for body in (b"\0", b"\2", b"\1\1"):
        c = Client(m).start()
        c.push(record(20, body))
        c.refused(UNEXPECTED, f"with body {body.hex()}")
        check(c.protected_alert, "the alert is protected once keys exist")
    c = Client(m).open()
    c.push(CCS)
    c.refused(UNEXPECTED, "after Finished")
    c = Client(m).start()
    c.push(c.seal(20, b"\1"))
    c.refused(UNEXPECTED, "inside a protected record")
    c = Client(m).start()
    c.push(c.seal(22, c.finished[:9]) + CCS)
    c.refused(UNEXPECTED, "inside a fragmented Finished")


# --- records ----------------------------------------------------------------------------------------------------------

def test_l06_bad_records():
    m = Machine()
    big = b"\0" * 16384
    est = [
        ("wrong tag", BAD_MAC, lambda c: c.seal(23, GET)[:-1] + b"\0"),
        ("shorter than a tag", BAD_MAC, lambda c: record(23, b"\0" * 12)),
        ("empty record", UNEXPECTED, lambda c: record(23, b"")),
        ("16641 bytes", OVERFLOW, lambda c: struct.pack(">BHH", 23, 0x0303, 16641)),
        ("65535 bytes", OVERFLOW, lambda c: b"\x17\3\3\xff\xff"),
        ("2^14 + 1 bytes of content", OVERFLOW, lambda c: c.seal(23, big + b"\0x"[:1] + b"")),
        ("only zeros inside", UNEXPECTED, lambda c: c.seal(0, b"", pad=40)),
        ("inner type 24", UNEXPECTED, lambda c: c.seal(24, b"abc")),
        ("plaintext handshake", UNEXPECTED, lambda c: record(22, c.hello())),
        ("plaintext data type 99", UNEXPECTED, lambda c: record(99, b"x")),
        ("empty handshake fragment", UNEXPECTED, lambda c: c.seal(22, b"")),
        ("second ClientHello", UNEXPECTED, lambda c: c.seal(22, c.hello())),
        ("second Finished", UNEXPECTED, lambda c: c.seal(22, c.finished)),
        ("NewSessionTicket from a client", UNEXPECTED, lambda c: c.seal(22, message(4, b"\0" * 20))),
        ("data inside a fragmented KeyUpdate", UNEXPECTED, lambda c: c.seal(22, b"\x18\0") + c.seal(23, GET)),
        ("KeyUpdate with something after it", UNEXPECTED, lambda c: c.seal(22, b"\x18\0\0\1\0\x18")),
        ("KeyUpdate of 2 bytes", DECODE, lambda c: c.seal(22, b"\x18\0\0\2\0\0")),
        ("KeyUpdate value 2", ILLEGAL, lambda c: c.seal(22, b"\x18\0\0\1\2")),
    ]
    for what, alert, make in est:
        c = Client(m).open()
        c.send(make(c))
        c.refused(alert, what)
        check(c.protected_alert, f"{what}: plaintext alert")
    pre = [
        ("application data before Finished", UNEXPECTED, lambda c: c.seal(23, GET)),
        ("wrong Finished", DECRYPT, lambda c: c.seal(22, c.finished[:-1] + bytes([c.finished[-1] ^ 1]))),
        ("Finished of 31 bytes", DECODE, lambda c: c.seal(22, message(20, b"\0" * 31))),
        ("Finished with data after it", UNEXPECTED, lambda c: c.seal(22, c.finished + b"\0")),
        ("KeyUpdate before Finished", UNEXPECTED, lambda c: c.seal(22, b"\x18\0\0\1\0")),
        ("client certificate", UNEXPECTED, lambda c: c.seal(22, message(11, b"\0\0\0\0"))),
    ]
    n = handshakes(m)
    for what, alert, make in pre:
        c = Client(m).start()
        c.send(make(c))
        c.refused(alert, what)
    check(handshakes(m) == n, "a failed handshake was counted")
    first = [
        ("application data", UNEXPECTED, lambda c: record(23, b"\0" * 64)),
        ("HTTP", UNEXPECTED, lambda c: GET),
        ("2^14 + 1 bytes", OVERFLOW, lambda c: struct.pack(">BHH", 22, 0x0303, 16385)),
        ("empty handshake record", UNEXPECTED, lambda c: record(22, b"")),
        ("ServerHello", UNEXPECTED, lambda c: record(22, message(2, b"\0" * 40))),
        ("a 16 MB ClientHello", ILLEGAL, lambda c: record(22, b"\1\xff\xff\xff" + b"\0" * 40)),
        ("ClientHello and a byte", UNEXPECTED, lambda c: record(22, c.hello() + b"\1")),
    ]
    for what, alert, make in first:
        c = Client(m)
        c.send(make(c))
        c.refused(alert, what)
    # the largest legal record
    c = Client(m).open()
    c.send(c.seal(23, GET, pad=16384 - len(GET)))
    c.served("2^14 bytes with padding")
    alive(m)


def test_l06_empty_records_are_bounded():
    m = Machine()
    c = Client(m).open()
    c.send(b"".join(c.seal(23, b"") for _ in range(30)))
    check(not c.closed, "30 empty records are tolerated")
    c.send(c.seal(23, GET[:5]) + b"".join(c.seal(23, b"") for _ in range(30)) + c.seal(23, GET[5:]))
    c.served("empty records between data")
    c = Client(m).open()
    c.send(b"".join(c.seal(23, b"") for _ in range(40)))
    c.refused(UNEXPECTED, "40 empty records")


def test_l06_early_data_is_refused_and_skipped():
    m = Machine()
    junk = b"".join(record(23, bytes([i]) * 500) for i in range(4))
    c = Client(m).start({42: b""})
    check(c.finished and len(c.msgs[1]) == len(message(8, v16(u16s(16) + v16(v16(v8(b"http/1.1")))))), "early data must not be accepted")
    c.send(junk)
    check(not c.closed, f"early data was not skipped: {c.alert}")
    c.finish().request().served("after skipped early data")
    c = Client(m).start({42: b""})
    c.send(b"".join(record(23, b"\1" * 16000) for _ in range(2)))
    c.refused(BAD_MAC, "more early data than the budget")
    c = Client(m).start()
    c.send(junk)
    c.refused(BAD_MAC, "undecryptable records without early_data")
    # with a HelloRetryRequest in between
    c = Client(m).start({42: b"", 51: v16(b"")})
    c.send(junk)
    check(not c.closed, "early data after HelloRetryRequest")
    c.start()
    c.finish().request().served("early data, HelloRetryRequest")
    c = Client(m).start({51: v16(b"")})
    c.start({42: b""})
    c.refused(ILLEGAL, "early_data in the second ClientHello")


# --- keys and counters -------------------------------------------------------------------------------------------------

def test_l06_key_update_both_ways():
    m = Machine()
    c = Client(m).open()
    old = c.tx
    c.push(c.seal(22, b"\x18\0\0\1\0"))
    c.tx = c.tx.next()
    check(not c.closed and [x[0] for x in c.msgs].count(24) == 0, "update_not_requested needs no answer")
    c.push(c.seal(22, b"\x18\0\0\1\1"))
    c.tx = c.tx.next()
    check(not c.closed and [x[0] for x in c.msgs].count(24) == 1, "update_requested is answered once")
    c.request().served("after two KeyUpdates")
    c = Client(m).open()
    old = c.tx
    c.push(c.seal(22, b"\x18\0\0\1\0"))
    c.push(c.seal(23, GET, keys=old))
    c.refused(BAD_MAC, "a record under the old keys")
    c = Client(m).open()
    for _ in range(40):
        if c.closed:
            break
        c.push(c.seal(22, b"\x18\0\0\1\1"))
        c.tx = c.tx.next()
    c.refused(UNEXPECTED, "a flood of KeyUpdates")


def test_l06_sequence_numbers_never_wrap():
    m = Machine()
    # receiving: a record at the last allowed number opens, the next one is refused before any use of its nonce
    c = Client(m).open()
    c.tx.seq = (1 << 63) - 1
    poke(m, session(m, "TLSS_CLI_SEQ"), struct.pack("<Q", c.tx.seq))
    c.push(c.seal(23, GET[:4]))
    check(not c.closed, f"the last sequence number: alert {c.alert}")
    c.push(c.seal(23, GET[4:]))
    c.refused(80, "sequence number 2^63")
    # sending: from 2^32 on the server changes its keys first
    c = Client(m).open()
    c.rx.seq = 1 << 32
    poke(m, session(m, "TLSS_SRV_SEQ"), struct.pack("<Q", 1 << 32))
    c.request().served("rekeyed response")
    check([x[0] for x in c.msgs].count(24) == 1, "no KeyUpdate at the limit")
    # sending: with an exhausted counter nothing is sealed any more
    c = Client(m).open()
    poke(m, session(m, "TLSS_SRV_SEQ"), b"\xff" * 8)
    c.request()
    check(c.closed and not c.data and c.alert is None and not c.wire, "a record was sent past the end of the counter")
    alive(m)


def test_h18_every_handshake_has_its_own_keys():
    m = Machine()
    randoms, shares, sigs = set(), set(), set()
    for i in range(12):
        c = Client(m, seed=1).start()               # the same client bytes every time
        randoms.add(c.server_random)
        shares.add(c.server_share)
        sigs.add(c.msgs[3])
        c.drop()
    check(len(randoms) == len(shares) == len(sigs) == 12, f"repeated: {len(randoms)} randoms, {len(shares)} shares, {len(sigs)} signatures")
    for a in randoms:
        check(len(set(a)) > 12, f"server random {a.hex()}")


def test_h18_boots_of_one_image_share_no_secret():
    seen: dict[str, set] = {}
    disk = factory_disk()
    names = (("ST_ATT_PUB", 32), ("ST_TLS_P256_PRIV", 32), ("ST_CAP_KEY", 32))
    for _ in range(6):
        m = Machine(disk=bytearray(disk))
        for name, size in names:
            seen.setdefault(name, set()).add(m.state_bytes(name, size))
        c = Client(m, seed=1).start()
        seen.setdefault("share", set()).add(c.server_share)
        seen.setdefault("random", set()).add(c.server_random)
        check(m.state_bytes("ST_ENTROPY_POOL", 32) == b"\0" * 32, "the entropy pool is still there")
    for name, values in seen.items():
        check(len(values) == 6 and b"\0" * 32 not in values, f"{name} repeats across boots")
        for other, more in seen.items():
            check(name == other or not values & more, f"{name} equals {other}")


def test_h18_broken_firmware_rng_stops_the_boot():
    for rng in ("absent", "error", "constant"):
        m = Machine(boot=False, rng=rng)
        uart = m.boot(expect_ready=False)
        has_rndr = subprocess.run(["sysctl", "-n", "hw.optional.arm.FEAT_RNG"], capture_output=True, text=True).stdout.strip() == "1"
        if m.sim.ready_reached and m.sim.backend == "hvf" and has_rndr:
            raise Skip("this processor has RNDR")  # noqa: F405
        check(not m.sim.ready_reached and "LIVE" not in uart, f"rng={rng}: the machine came up without entropy")
        check(m.sim.uefi_out[-1].startswith("[ENTROPY]"), f"rng={rng}: it does not say why: {m.sim.uefi_out[-1]!r}")


def test_h18_session_secrets_are_wiped_at_the_end():
    m = Machine()
    c = Client(m).open()
    at = session(m, "TLSS_STATE")
    keys = [c.tx.secret, c.tx.key, c.rx.secret, c.rx.key]
    live = m.workspace(at, 0x8000)
    check(all(k in live for k in keys), "the test looks in the wrong place")
    c.request().served()
    ws = m.workspace(at, 0x8000)
    for k in keys + [c.c_hs, c.s_hs, c.master, GET]:
        check(k not in ws, "a session secret is left after the connection")


def test_h18_session_secrets_are_wiped_when_the_client_is_gone():
    for how in ("a reset", "silence"):
        m = Machine()
        c = Client(m).open()
        at = session(m, "TLSS_STATE")
        keys = [c.tx.secret, c.tx.key, c.rx.secret, c.rx.key]
        live = m.workspace(at, 0x8000)
        check(all(k in live for k in keys), "the test looks in the wrong place")
        if how == "a reset":
            c.drop()
        else:
            m.scale_clock(100)
        m.sim.run_for(1)
        check(not m.slots(), f"{how} did not end the connection")
        ws = m.workspace(at, 0x8000)
        check(not any(k in ws for k in keys), f"a session secret is left after {how}")


# --- several requests on one connection ---------------------------------------------------------------------------------

def ask(c: Client, path: str = "/.well-known/adamant.json", token: str | None = None, body: dict | None = None, stay: str | None = "keep-alive", cut: int = 0) -> tuple[int, dict[str, str], bytes]:
    """One request on this connection and its answer. `cut` bytes of it stay behind."""
    data = json.dumps(body).encode() if body is not None else b""
    lines = [f"{'POST' if body is not None else 'GET'} {path} HTTP/1.1", "Host: adamant.local"]
    lines += [f"Authorization: Bearer {token}"] if token else []
    lines += [f"Connection: {stay}"] if stay else []
    lines += ["Content-Type: application/json", f"Content-Length: {len(data)}"] if body is not None else []
    raw = ("\r\n".join(lines) + "\r\n\r\n").encode() + data
    c.data = b""
    c.send(c.seal(23, raw[: len(raw) - cut]))
    if not c.data:
        return 0, {}, b""
    head, _, rest = c.data.partition(b"\r\n\r\n")
    first, *fields = head.decode().split("\r\n")
    said = {k.lower(): v.strip() for k, _, v in (f.partition(":") for f in fields)}
    check(len(rest) == int(said["content-length"]), "the answer is not whole")
    return int(first.split()[1]), said, rest


def test_n01_a_connection_stays_open_when_the_client_asks():
    m = Machine()
    c, before = Client(m).open(), handshakes(m)
    for i in range(5):
        st, head, _ = ask(c)
        check(st == 200 and head["connection"] == "keep-alive" and head["keep-alive"] == "timeout=5", f"answer {i}: {st} {head}")
        check(not c.closed and c.alert is None, "it says goodbye all the same")
    check(handshakes(m) == before and len(m.slots()) == 1, "another connection or handshake")
    for stay in (None, "close", "keep-alive, x", "Keep-Alivex"):
        st, head, _ = ask(c, stay=stay)
        check(st == 200 and head["connection"] == "close" and "keep-alive" not in head, f"{stay}: {st} {head}")
        c.served(f"Connection: {stay}")
        c = Client(m, 2).open()
    c.drop()
    m.sim.run_for(0.2)
    st, head, _ = m.http("GET", "/", tls=False, headers={"Connection": "keep-alive"})
    check(head["connection"] == "close", "a connection without TLS stays open")


def test_n02_every_request_shows_its_right_again():
    m = Machine()
    owner = m.claim()
    seal = m.seal(2, 1)
    call = {"jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": {"name": "adamant_kv_scan", "arguments": {"prefix": ""}}}
    c = Client(m).open()
    st, head, body = ask(c, "/mcp", seal, call)
    check(st == 200 and b'"isError":true' not in body.replace(b" ", b"") and head["connection"] == "keep-alive", f"with the seal: {st} {head} {body[:200]}")
    st, _, body = ask(c, "/mcp", None, call)            # what the last request showed counts for nothing
    check(st == 401 or b'"isError":true' in body.replace(b" ", b""), f"without a credential on the same connection: {st} {body[:300]}")
    c = c if not c.closed else Client(m, 2).open()
    check(ask(c, "/mcp", seal, call)[0] == 200, "with it once more")
    check(not m.mcp("factotum", {"op": "revoke_all"}, owner).error, "revoke_all")
    st, _, body = ask(c, "/mcp", seal, call)
    check(st == 401 or b'"isError":true' in body.replace(b" ", b""), f"a revoked seal works on a connection that was open: {st} {body[:300]}")


def test_n03_a_refused_request_ends_the_connection():
    m = Machine()
    m.claim()
    for path, body, st in (("/nowhere/at/all", None, 404), ("/_adamant/commit", {}, 401)):
        c = Client(m).open()
        check(ask(c)[1]["connection"] == "keep-alive", "the first one")
        got, head, _ = ask(c, path, None, body)
        check(got == st and head["connection"] == "close" and c.closed and c.alert == 0, f"{path}: {got} {head} closed {c.closed}")
    c = Client(m, 3).open()
    c.data = b""
    c.send(c.seal(23, GET + GET))                       # two at once: the second would be read as a body
    check(b" 400 " in c.data[:20] and c.closed, f"two requests in one: {c.data[:60]!r}")


def test_n04_it_ends_after_a_while_and_says_so():
    m = Machine()
    c = Client(m).open()
    at = session(m, "TLSS_STATE")
    check(ask(c)[1]["connection"] == "keep-alive", "the first one")
    keys = [c.tx.secret, c.tx.key, c.rx.secret, c.rx.key]
    check(all(k in m.workspace(at, 0x8000) for k in keys), "the test looks in the wrong place")
    m.scale_clock(20)
    c.tcp.take()
    m.sim.run_for(0.15)                                 # 3 s of the machine
    check(len(m.slots()) == 1 and not c.tcp.take(), "it ends before its time")
    m.sim.run_for(0.4)
    said = c.tcp.take()
    check(said and any(s.flags & 1 for s in said) and not any(s.flags & 4 for s in said), f"no FIN but {said}")
    c.wire += b"".join(dict((s.seq, s.data) for s in said if s.data).values())
    c.parse()
    check(c.alert == 0 and c.protected_alert, "it does not say goodbye")
    check(not any(k in m.workspace(at, 0x8000) for k in keys), "keys are left")
    # a request that was begun gets the time that every request gets
    m = Machine()
    c = Client(m).open()
    check(ask(c)[0] == 200, "the first one")
    ask(c, cut=10)
    m.scale_clock(20)
    m.sim.run_for(0.4)                                  # 8 s
    check(len(m.slots()) == 1, "a request that has begun is cut off after 6 s")
    m.sim.run_for(0.3)
    check(not m.slots(), "a request that never ends holds the connection")


def capacity_burst(m):
    # A slow emulated handshake can consume another client's six idle seconds.
    # Only the two simultaneous-load trials use a slower guest clock. N04 still
    # checks expiry independently and the first 100 replies use the normal clock.
    if m.sim.backend == "unicorn":
        m.scale_clock(1 / 32)


def check_kept(m, clients):
    # No two clients in this trial use the same source port. Verify that each
    # promised connection is still established, even if the reply count matches.
    ports = sorted(c.tcp.sport for c in clients)
    live = sorted(s["port"] for s in m.slots() if s["state"] == 2 and s["local"] == 443)
    check(live == ports, f"expected concurrent TLS ports {ports}, established {live}")


def test_n05_a_hundred_answers_six_connections_for_one_source_nine_in_all():
    m = Machine()
    c = Client(m).open()
    for i in range(100):
        st, head, _ = ask(c)
        check(st == 200 and head["connection"] == ("keep-alive" if i < 99 else "close"), f"answer {i + 1}: {head}")
    c.served("the last one")
    m.sim.run_for(0.1)
    capacity_burst(m)
    promised = []
    kept = []
    for i in range(12):
        c = Client(m, 10 + i, src=0x0A000005 if i < 8 else 0x0A000006 + i).open()
        if ask(c)[1]["connection"] == "keep-alive":
            kept.append(i)
            promised.append(c)
            check(not c.closed, "it says that it stays")
        else:
            check(c.closed, "it says close and stays")
        check_kept(m, promised)
    check(kept == [0, 1, 2, 3, 4, 5, 8, 9, 10], f"these stay open: {kept}")       # six of one source, and nine in all
    alive(m)
    m = Machine()
    capacity_burst(m)
    all_ = [Client(m, 30 + i, src=0x0A000030 + i).open() for i in range(16)]         # every slot is taken when the first one asks
    check_kept(m, all_)
    said = [ask(c)[1]["connection"] for c in all_]
    check_kept(m, all_[:9])
    check(said == ["keep-alive"] * 9 + ["close"] * 7, f"with all slots taken: {said}")
    for i in range(20):                                                             # seven slots go round among the others
        check(ask(Client(m, 60 + i, src=0x0A000060 + i).open())[0] == 200, f"new client {i}")
        check(ask(all_[i % 9])[1]["connection"] == "keep-alive", "one that stayed")
        check_kept(m, all_[:9])


def test_n06_a_client_that_says_goodbye_with_its_request():
    m = Machine()
    c = Client(m).open()
    raw = b"GET /.well-known/adamant.json HTTP/1.1\r\nHost: adamant.local\r\nConnection: keep-alive\r\n\r\n"
    c.send(c.seal(23, raw) + c.seal(21, b"\1\0"))
    check(b" 200 " in c.data[:20] and c.closed, "close_notify behind the request")
    c = Client(m, 2).open()
    check(ask(c)[1]["connection"] == "keep-alive", "the first one")
    c.send(c.seal(21, b"\1\0"))
    check(c.closed and c.alert == 0, "close_notify between two requests")
    m.sim.run_for(0.1)
    check(not m.slots(), "a slot is left")
    alive(m)


# --- robustness --------------------------------------------------------------------------------------------------------

def test_l06_fuzz_client_hello_and_records():
    """Seeded mutations for about half a minute; whatever they do, the machine answers the next honest client."""
    m = Machine()
    rng = random.Random(int(os.environ.get("ADAMANT_FUZZ_SEED", "20261223")))
    end = time.monotonic() + float(os.environ.get("ADAMANT_FUZZ_SECONDS", "30"))
    seen: dict[object, int] = {}
    n = 0
    tokens = m.state_bytes("ST_FW_SYN_TOKENS", 4)

    def mutate(b: bytes) -> bytes:
        d = bytearray(b)
        for _ in range(rng.choice((1, 1, 1, 2, 4))):
            if not d:
                break
            op, at = rng.randrange(7), rng.randrange(len(d))
            if op == 0:
                d[at] ^= 1 << rng.randrange(8)
            elif op == 1:
                d[at] = rng.choice((0, 1, 0x7F, 0x80, 0xFF, rng.randrange(256)))
            elif op == 2:
                del d[at : at + rng.randrange(1, 40)]
            elif op == 3:
                d[at:at] = rng.randbytes(rng.randrange(1, 40))
            elif op == 4:
                d[at:at] = d[at : at + rng.randrange(1, 200)]
            elif op == 5 and at + 2 <= len(d):
                struct.pack_into(">H", d, at, rng.choice((0, 1, 2, 0x7FFF, 0xFFFF, len(d))))
            else:
                del d[at:]
        return bytes(d)

    while time.monotonic() < end:
        n += 1
        m.poke_state("ST_FW_SYN_TOKENS", tokens)        # the SYN rate limit is not what is tested here
        where = rng.randrange(4)
        c = Client(m, seed=n)
        c.blind = where < 2
        try:
            if where == 0:                      # a mutated ClientHello with a correct frame around it
                body = mutate(c.hello()[4:])[:12000]
                c.send(record(22, message(1, body)), rng.choice((1200, 1200, 300)))
            elif where == 1:                    # mutated bytes on the wire
                c.send(mutate(record(22, c.hello())))
            elif where == 2:                    # mutated contents under valid protection, before Finished
                c.start()
                c.send(c.seal(rng.choice((20, 21, 22, 22, 23, rng.randrange(256))), mutate(c.finished), pad=rng.randrange(3)))
            else:                               # the same on an open session, then raw junk
                c.open()
                c.send(c.seal(rng.choice((21, 22, 23)), mutate(rng.choice((GET, b"\x18\0\0\1\1", b"\1\0")))))
                if not c.closed:
                    c.send(mutate(c.seal(23, GET)))
        finally:
            seen[c.alert] = seen.get(c.alert, 0) + 1
            c.drop()
        check(not m.sim.cpu.halted, f"halted in case {n}, kind {where}")
        if n % 25 == 0:
            Client(m, seed=n).open().request().served(f"honest client after case {n}")
    alive(m)
    check(n > (100 if m.sim.backend == "hvf" else 3), f"only {n} cases")
    print(f"      {n} cases, alerts {dict(sorted(seen.items(), key=str))}")


# --- OpenSSL -----------------------------------------------------------------------------------------------------------

def openssl_client(m, *args: str, script: list[tuple[bytes, bytes]]) -> str:
    """Run `openssl s_client` against the machine through a loopback socket and return what it printed.

    `script` is (output to wait for, line to type): s_client takes a command only when it arrives in a read of its own."""
    exe = shutil.which("openssl", path="/opt/homebrew/bin:/usr/local/bin:/usr/bin")
    if not exe:
        raise Skip("no openssl command")  # noqa: F405
    srv = socket.create_server(("127.0.0.1", 0))
    srv.settimeout(20)
    p = subprocess.Popen([exe, "s_client", "-connect", f"127.0.0.1:{srv.getsockname()[1]}", "-tls1_3", *args],
                         stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    out = bytearray()

    def listen() -> None:
        while part := os.read(p.stdout.fileno(), 65536):
            out.extend(part)

    reader = threading.Thread(target=listen, daemon=True)
    reader.start()

    def talk() -> None:
        for marker, line in script:
            while marker not in out:
                if p.poll() is not None:
                    return
                time.sleep(0.02)
            time.sleep(0.2)
            try:
                p.stdin.write(line)
                p.stdin.flush()
            except OSError:
                return

    conn, _ = srv.accept()
    conn.settimeout(0.05)
    tcp = m.tcp(443)
    tcp.connect()
    talker = threading.Thread(target=talk, daemon=True)
    talker.start()
    closed, stop = False, time.monotonic() + 90
    try:
        while not closed and time.monotonic() < stop:
            try:
                data = conn.recv(1200)
            except TimeoutError:
                continue
            except ConnectionError:
                break
            if not data:
                break
            segs = tcp.send(0x18, data, step=150_000_000)
            tcp.seq = (tcp.seq + len(data)) & 0xFFFFFFFF
            while segs:
                fresh = b""
                for s in segs:
                    if s.data and s.seq == tcp.ack:
                        fresh += s.data
                        tcp.ack = (tcp.ack + len(s.data)) & 0xFFFFFFFF
                    closed = closed or bool(s.flags & 5)
                if fresh:
                    conn.sendall(fresh)
                segs = tcp.send(0x10) if fresh and not closed else []
    finally:
        conn.close()
        srv.close()
        try:
            p.wait(5)
        except subprocess.TimeoutExpired:
            p.kill()
        reader.join(5)
    return out.decode("latin-1")


def test_l06_openssl_interoperates():
    m = Machine()
    st, _, body = m.http("GET", "/.well-known/adamant.json")
    check(st == 200, f"ssl module: {st}")
    req, up = GET, b"Verify return code"
    out = openssl_client(m, "-alpn", "http/1.1", "-servername", "adamant.local", script=[(up, req)])
    check("HTTP/1.1 200" in out and "TLS_CHACHA20_POLY1305_SHA256" in out and "ALPN protocol: http/1.1" in out, out[-1500:])
    # P-256 share first: only a HelloRetryRequest gets this client through
    out = openssl_client(m, "-groups", "P-256:X25519", "-msg", script=[(up, req)])
    check("HTTP/1.1 200" in out and out.count("ClientHello") == 2, out[-1500:])
    # KeyUpdate with an answer asked for, then the request
    out = openssl_client(m, script=[(up, b"K\n"), (b"KEYUPDATE", req)])
    check("KEYUPDATE" in out and "HTTP/1.1 200" in out, out[-1500:])
    # nothing in common
    out = openssl_client(m, "-groups", "P-256", script=[])
    check("handshake failure" in out.lower(), out[-1500:])
    out = openssl_client(m, "-ciphersuites", "TLS_AES_128_GCM_SHA256", script=[])
    check("handshake failure" in out.lower(), out[-1500:])
    alive(m)


# --- the same keys behind the management interfaces ---------------------------------------------------------------------

def tls_key(m) -> bytes:
    return bytes.fromhex(m.mcp("factotum", {"op": "pubkeys"}, token=m.token).data["p256_pub"])


def test_h07_no_interface_signs_a_handshake():
    from cryptolib import csr_info

    m = Machine()
    m.claim()
    pub = tls_key(m)
    att = m.mcp("factotum", {"op": "pubkeys"}, token=m.token).data["ed25519_pub"]
    evil = CERT_VERIFY + b"\x42" * 32
    for what, body in (("CertificateVerify contents", evil), ("text", b"hello"), ("a request for another key", csr_info(p256_pub(9))),
                       ("a request and more", csr_info(pub) + b"\0"), ("a request with CertificateVerify in front", evil + csr_info(pub))):
        r = m.mcp("factotum", {"op": "sign_p256", "data_hex": body.hex()}, token=m.token)
        check(r.error and "signature_der" not in str(r.doc), f"the TLS key signed {what}: {r}")
    r = m.mcp("factotum", {"op": "sign_p256", "data_hex": csr_info(pub).hex()}, token=m.token)
    check(not r.error and p256_verify(pub, csr_info(pub), bytes.fromhex(r.data["signature_der"])), f"a real request: {r}")
    # what the shipped client asks for when it orders a certificate, with several names
    import adamantctl

    class Cli:
        call_tool = staticmethod(lambda tool, args: m.mcp(tool.removeprefix("adamant_"), args, token=m.token).data)

    csr, _ = adamantctl.build_factotum_csr_der(Cli, "adamant.example", ["www.adamant.example", "a" * 60 + ".example"])
    check(len(csr) > 300, "adamantctl's own request")     # it verifies the signature itself
    # what the attestation key signs is prefixed, whatever the caller sends
    text = "TLS 1.3, server CertificateVerify"
    r = m.mcp("factotum", {"op": "sign", "challenge": text}, token=m.token)
    sig = bytes.fromhex(r.data["signature"])
    msg = b"ADAMANT-ATTEST-v1\0" + struct.pack("<I", len(text)) + text.encode()
    check(ed25519_ok(bytes.fromhex(att), msg, sig) and not ed25519_ok(bytes.fromhex(att), text.encode(), sig), "MCP attestation")
    st, _, _, _, out = m.acp(5, payload=evil, token=m.token)
    msg = b"ADAMANT-ATTEST-v1\0" + struct.pack("<I", len(evil)) + evil
    check(st == 200 and ed25519_ok(bytes.fromhex(att), msg, out[:64]) and not ed25519_ok(bytes.fromhex(att), evil, out[:64]), f"ACP attestation {st}")


def test_m09_only_a_chain_for_this_key_can_be_installed():
    from cryptolib import leaf, spki, tlv, seq, ext, SAN

    m = Machine()
    m.claim()
    pub = tls_key(m)
    key, other = spki(pub), spki(p256_pub(7))
    entry = lambda der: len(der).to_bytes(3, "big") + der + b"\0\0"  # noqa: E731

    def install(chain: bytes, count: int, alg: int = 0):
        return m.mcp("tls_cert", {"cert_list_hex": chain.hex(), "cert_count": count, "cert_alg": alg, "commit": True}, token=m.token)

    before = m.state_bytes("ST_TLS_CERT_LIST", 2048), m.state("ST_TLS_CERT_LIST_LEN")
    ours_inside = leaf(other, tlv(0xA3, seq(SAN, ext(bytes.fromhex("06032a0304"), key))))
    for what, chain, count, alg in (
        ("another key", entry(leaf(other)), 1, 0), ("our key only in an extension", entry(ours_inside), 1, 0),
        ("the leaf second", entry(leaf(other)) + entry(leaf(key)), 2, 0), ("Ed25519 algorithm", entry(leaf(key)), 1, 1),
        ("a P-384 curve", entry(leaf(spki(pub, curve=bytes.fromhex("06052b81040022")))), 1, 0), ("junk with our key", entry(b"\x30\x80" + key), 1, 0),
        ("junk after the leaf", entry(leaf(key)) + entry(b"junk"), 2, 0),
    ):
        r = install(chain, count, alg)
        check(r.error, f"installed: {what}")
        check((m.state_bytes("ST_TLS_CERT_LIST", 2048), m.state("ST_TLS_CERT_LIST_LEN")) == before, f"refused but changed: {what}")
    good = leaf(key)
    r = install(entry(good) + entry(leaf(other)), 2)
    check(not r.error, f"refused a good chain: {r}")
    c = Client(m).open()
    check(good in c.msgs[2] and p256_verify(pub, CERT_VERIFY + c.cert_verify_hash, c.msgs[3][8:]), "the new leaf is not served")
    c.request().served("with the new chain")


def ed25519_ok(pub: bytes, msg: bytes, sig: bytes) -> bool:
    return verify_ed25519_openssl(pub, msg, sig)  # noqa: F405
