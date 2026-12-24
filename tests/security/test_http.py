"""HTTP framing, Host and JSON bodies (M-04, L-02, M-05, M-14)."""
from __future__ import annotations

import random
import re
import struct
import time

from harness import *

HEAD_MAX, RX_MAX = 16384, 0x20000 - 16
H = b"Host: adamant.local\r\n"
GET = b"GET / HTTP/1.1\r\n"
TOKEN_CHARS = set(b"!#$%&'*+-.^_`|~0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz")


def host_ok(v: bytes) -> bool:
    """uri-host [":" port], with a name of up to 253 characters, an IPv4 address or an IPv6 literal in brackets."""
    m = re.fullmatch(rb"(\[[0-9A-Fa-f:.]{2,45}\]|[A-Za-z0-9.-]{1,253})(?::([0-9]{1,18}))?", v)
    return bool(m) and not m[1].startswith(b".") and b".." not in m[1] and (m[2] is None or 1 <= int(m[2]) <= 65535)


def reference(raw: bytes) -> tuple:
    """(status, method, target, content length, Authorization value) of a request head by the rules of M-04.
    Status 0 = more bytes needed. Written from RFC 9110/9112, not from the assembly."""
    end, line = None, 0
    i = 0
    while i < min(len(raw), HEAD_MAX):
        c = raw[i]
        if c in (0, 10):
            return (400,)
        if c == 13:
            if i + 1 >= min(len(raw), HEAD_MAX):
                break
            if raw[i + 1] != 10:
                return (400,)
            if i == line:
                end = i + 2
                break
            i = line = i + 2
            continue
        i += 1
    if end is None:
        return (431,) if len(raw) >= HEAD_MAX else (0,)
    lines = raw[: end - 4].split(b"\r\n") if end > 2 else [b""]
    m = re.fullmatch(rb"([^ ]+) ([^ ]+) HTTP/([0-9])\.([0-9])", lines[0], re.S)
    if not m or not set(m[1]) <= TOKEN_CHARS or any(c < 33 or c > 126 or c == 35 for c in m[2]):
        return (400,)
    fields: dict[bytes, list[bytes]] = {}
    for ln in lines[1:]:
        name, colon, value = ln.partition(b":")
        if not colon or not name or not set(name) <= TOKEN_CHARS or any((c < 32 and c != 9) or c == 127 for c in value):
            return (400,)
        fields.setdefault(name.lower(), []).append(value.strip(b" \t"))
    if (m[3], m[4]) != (b"1", b"1"):
        return (505,)
    hosts, lengths, auth = (fields.get(n, []) for n in (b"host", b"content-length", b"authorization"))
    if not m[2].startswith(b"/") or len(hosts) != 1 or not host_ok(hosts[0]) or len(lengths) > 1 or len(auth) > 1 or b"transfer-encoding" in fields:
        return (400,)
    n = 0
    if lengths:
        if not re.fullmatch(rb"[0-9]+", lengths[0]):
            return (400,)
        n = int(lengths[0])
        if n >= 10**12:             # the machine stops counting there and calls it malformed
            return (400,)
        if n > RX_MAX - end:
            return (413,)
    methods = [b"GET", b"HEAD", b"POST", b"PUT", b"DELETE", b"OPTIONS"]
    return (200, methods.index(m[1]) + 1 if m[1] in methods else 0, m[2], n, auth[0] if auth else None)


BAD_REQUESTS = [
    # Content-Length
    ("two equal lengths", b"POST /mcp HTTP/1.1\r\n" + H + b"Content-Length: 2\r\nContent-Length: 2\r\n\r\n{}"),
    ("two different lengths", b"POST /mcp HTTP/1.1\r\n" + H + b"Content-Length: 2\r\nContent-Length: 3\r\n\r\n{} "),
    ("a list of lengths", b"POST /mcp HTTP/1.1\r\n" + H + b"Content-Length: 2, 2\r\n\r\n{}"),
    ("a negative length", b"POST /mcp HTTP/1.1\r\n" + H + b"Content-Length: -2\r\n\r\n{}"),
    ("a signed length", b"POST /mcp HTTP/1.1\r\n" + H + b"Content-Length: +2\r\n\r\n{}"),
    ("a length in hex", b"POST /mcp HTTP/1.1\r\n" + H + b"Content-Length: 0x2\r\n\r\n{}"),
    ("an empty length", b"POST /mcp HTTP/1.1\r\n" + H + b"Content-Length: \r\n\r\n{}"),
    ("a length with a space", b"POST /mcp HTTP/1.1\r\n" + H + b"Content-Length: 1 0\r\n\r\n{}"),
    ("a length of 2^32 + 2", b"POST /mcp HTTP/1.1\r\n" + H + b"Content-Length: 4294967298\r\n\r\n{}"),
    ("a length of 2^64 + 2", b"POST /mcp HTTP/1.1\r\n" + H + b"Content-Length: 18446744073709551618\r\n\r\n{}"),
    ("a length of forty digits", b"POST /mcp HTTP/1.1\r\n" + H + b"Content-Length: " + b"9" * 40 + b"\r\n\r\n{}"),
    ("bytes behind the body", b"POST /mcp HTTP/1.1\r\n" + H + b"Content-Length: 2\r\n\r\n{}GET / HTTP/1.1\r\n" + H + b"\r\n"),
    ("a second request", GET + H + b"\r\n" + GET + H + b"\r\n"),
    ("a body without a length", b"POST /mcp HTTP/1.1\r\n" + H + b"\r\n{}"),
    # Transfer-Encoding
    ("chunked", b"POST /mcp HTTP/1.1\r\n" + H + b"Transfer-Encoding: chunked\r\n\r\n2\r\n{}\r\n0\r\n\r\n"),
    ("chunked and a length", b"POST /mcp HTTP/1.1\r\n" + H + b"Content-Length: 2\r\nTransfer-Encoding: chunked\r\n\r\n{}"),
    ("identity coding", b"POST /mcp HTTP/1.1\r\n" + H + b"tRANSFER-eNCODING: identity\r\nContent-Length: 2\r\n\r\n{}"),
    ("an empty coding", b"POST /mcp HTTP/1.1\r\n" + H + b"Transfer-Encoding:\r\nContent-Length: 2\r\n\r\n{}"),
    # lines and fields
    ("a folded line", GET + H + b"X-A: b\r\n c\r\n\r\n"),
    ("a folded line with a tab", GET + H + b"X-A: b\r\n\tc: d\r\n\r\n"),
    ("a space before the colon", GET + H + b"Content-Length : 0\r\n\r\n"),
    ("a tab before the colon", GET + b"Host\t: adamant.local\r\n\r\n"),
    ("a line without a colon", GET + H + b"nonsense\r\n\r\n"),
    ("a field without a name", GET + H + b": x\r\n\r\n"),
    ("a bare LF", b"GET / HTTP/1.1\nHost: adamant.local\n\n"),
    ("a bare LF in a value", GET + H + b"X-A: b\nX-B: c\r\n\r\n"),
    ("a bare CR", GET + H + b"X-A: b\rX-B: c\r\n\r\n"),
    ("a NUL in a value", GET + H + b"X-A: b\0c\r\n\r\n"),
    ("a NUL in the target", b"GET /\0 HTTP/1.1\r\n" + H + b"\r\n"),
    ("a control character", GET + H + b"X-A: \x01\r\n\r\n"),
    ("a DEL", GET + H + b"X-A: \x7f\r\n\r\n"),
    ("a leading empty line", b"\r\n" + GET + H + b"\r\n"),
    ("a space in a name", GET + H + b"X A: b\r\n\r\n"),
    ("two credentials", GET + H + b"Authorization: Bearer a\r\nAuthorization: Bearer b\r\n\r\n"),
    # request line
    ("two spaces", b"GET  / HTTP/1.1\r\n" + H + b"\r\n"),
    ("no version", b"GET /\r\n" + H + b"\r\n"),
    ("a lower-case version", b"GET / http/1.1\r\n" + H + b"\r\n"),
    ("a trailing space", b"GET / HTTP/1.1 \r\n" + H + b"\r\n"),
    ("a leading space", b" GET / HTTP/1.1\r\n" + H + b"\r\n"),
    ("an absolute target", b"GET http://adamant.local/ HTTP/1.1\r\n" + H + b"\r\n"),
    ("an authority target", b"CONNECT adamant.local:443 HTTP/1.1\r\n" + H + b"\r\n"),
    ("an asterisk target", b"OPTIONS * HTTP/1.1\r\n" + H + b"\r\n"),
    ("a fragment", b"GET /#x HTTP/1.1\r\n" + H + b"\r\n"),
    ("a raw UTF-8 target", b"GET /\xc3\xa4 HTTP/1.1\r\n" + H + b"\r\n"),
    ("a tab in the request line", b"GET\t/ HTTP/1.1\r\n" + H + b"\r\n"),
    # Host (L-02)
    ("no Host", GET + b"\r\n"),
    ("two Hosts", GET + H + H + b"\r\n"),
    *((f"Host {v!r}", GET + b"Host: " + v + b"\r\n\r\n") for v in (
        b"", b"a b", b"a/b", b"a@b", b"user:pw@host", b"host:", b"host:x", b"host:0", b"host:65536", b"host:99999999999999999999", b"[::1", b"::1", b"[gg::1]", b"[]", b"a,b", b"a\"b",
        b"<script>", b"a%00b", b"a\\b", b"h\xc3\xb6st", b"x" * 254, b"host:80:80", b"[::1]x", b"a?b", b"a#b", b"a_b", b".a", b"a..b")),
]
GOOD_REQUESTS = [
    ("plain", GET + H + b"\r\n"),
    ("no space after the colon", GET + b"Host:adamant.local\r\n\r\n"),
    ("white space around a value", GET + b"Host: \t adamant.local \t\r\n\r\n"),
    ("an empty value", GET + H + b"X-A:\r\n\r\n"),
    ("a length of zero", GET + H + b"Content-Length: 0\r\n\r\n"),
    ("a length with leading zeros", b"GET / HTTP/1.1\r\n" + H + b"Content-Length: 000\r\n\r\n"),
    ("bytes above 0x7f in a value", GET + H + b"X-A: \xc3\xa4\r\n\r\n"),
    *((f"Host {v!r}", GET + b"hOST: " + v + b"\r\n\r\n") for v in (b"adamant.local:443", b"10.0.0.1", b"[::1]", b"[fe80::1]:443", b"a-b.c.example", b"x" * 253, b"host:65535", b"HOST")),
]
# Well-formed names of somebody else. An image with a site of its own has no page for them.
FOREIGN = {f"Host {v!r}" for v in (b"a-b.c.example", b"x" * 253, b"host:65535", b"HOST")}


def test_m04_ambiguous_requests_are_refused():
    m = Machine()
    bad = []
    for tls in (False, True):
        for name, raw in BAD_REQUESTS:
            want = {413} if "2^32" in name else {400, 413} if ("2^64" in name or "forty" in name) else {400}
            st, head, body = m.raw(raw, tls)
            if st not in want or head.get("connection") != "close":
                bad.append(f"{name} ({'TLS' if tls else 'cleartext'}): {st}, connection {head.get('connection')}, {body[:60]!r}")
            check(reference(raw)[0] in want | {200}, f"the reference takes {name} as {reference(raw)}")
        for name, raw in GOOD_REQUESTS:
            st, _, body = m.raw(raw, tls)
            if st != (404 if SITE_IMAGE and name in FOREIGN else 200):
                bad.append(f"{name} ({'TLS' if tls else 'cleartext'}): {st} {body[:60]!r}")
            check(reference(raw)[0] == 200, f"the reference refuses {name}")
        for version, want in ((b"HTTP/1.0", 505), (b"HTTP/2.0", 505), (b"HTTP/0.9", 505), (b"HTTP/1.2", 505)):
            st = m.raw(b"GET / " + version + b"\r\n" + H + b"\r\n", tls)[0]
            if st != want:
                bad.append(f"{version}: {st}")
    check(not bad, f"{len(bad)} deviations:\n" + "\n".join(bad))


def test_m04_a_smuggled_request_has_no_effect():
    m = Machine()
    m.claim()
    before = m.digest()
    inner = (f"PUT /_adamant/site/smuggled.html HTTP/1.1\r\nHost: adamant.local\r\nAuthorization: Bearer {m.token}\r\nContent-Length: 1\r\n\r\nx").encode()
    for outer in (GET + H + b"\r\n" + inner,
                  b"POST /mcp HTTP/1.1\r\n" + H + b"Content-Length: 2\r\n\r\n{}" + inner,
                  b"POST /mcp HTTP/1.1\r\n" + H + b"Content-Length: 0\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n" + inner,
                  b"POST /mcp HTTP/1.1\r\n" + H + b"Content-Length: 0\r\nContent-Length: " + str(len(inner)).encode() + b"\r\n\r\n" + inner):
        st = m.raw(outer)[0]
        check(st == 400 and m.digest() == before, f"{outer[:60]!r}: {st}")


def test_m04_large_heads_and_bodies():
    m = Machine()
    m.claim()
    auth = f"Authorization: Bearer {m.token}\r\n".encode()
    for tls in (False, True):
        st = m.raw(GET + H + b"X-A: " + b"a" * 17000 + b"\r\n\r\n", tls)[0]
        check(st == 431, f"a head of 17000 bytes: {st}")
        st = m.raw(GET + H + b"X-A: " + b"a" * 15000 + b"\r\n\r\n", tls)[0]
        check(st == 200, f"a head of 15000 bytes: {st}")
    head = b"PUT /_adamant/site/big.bin HTTP/1.1\r\n" + H + auth + b"Content-Length: "
    st, _, _ = m.raw(head + b"200000\r\n\r\n" + b"x" * 100)
    check(st == 413, f"a body that cannot fit is refused from its head: {st}")
    st, _, body = m.raw(head + b"100000\r\n\r\n" + b"x" * 100000)
    check(st in (200, 201), f"a body of 100000 bytes: {st} {body[:80]!r}")
    st, _, body = m.http("GET", "/_adamant/site/big.bin", token=m.token)
    check(st == 200 and body == b"x" * 100000, f"reading it back: {st}, {len(body)} bytes")


def test_m04_a_request_may_arrive_in_pieces():
    m = Machine()
    raw = GET + H + b"X-A: b\r\n\r\n"
    for cuts in ([1], [15, 16], [len(raw) - 3], [len(raw) - 1], list(range(1, len(raw), 7))):
        c = m.tcp()
        c.connect()
        got = b""
        last = 0
        for cut in [*cuts, len(raw)]:
            segs = c.push(raw[last:cut])
            got += b"".join(s.data for s in segs)
            if cut != len(raw):
                check(not got, f"an answer after {cut} of {len(raw)} bytes: {got[:60]!r}")
            last = cut
        check(got.startswith(b"HTTP/1.1 200 "), f"cut at {cuts}: {got[:60]!r}")


def test_m05_a_reply_never_outgrows_its_buffer():
    """The largest file and value come back whole or not at all; the space behind the transmit buffer stays as it was."""
    m = Machine()
    m.claim()
    big = b'"\\\n' * 40000            # every byte of it needs an escape in JSON
    st, _, body = m.http("PUT", "/_adamant/site/big.txt", big, token=m.token)
    check(st in (200, 201), f"storing the file: {st} {body[:80]!r}")
    check(not m.mcp("commit", token=m.token).error, "committing it")
    st, _, body = m.http("GET", "/big.txt")
    check(st == 200 and body == big, f"the file over HTTP: {st}, {len(body)} bytes")
    r = m.mcp("get_file", {"path": "/big.txt"}, token=m.token)
    check((not r.error and r.data["content"].encode() == big) or r.status == 507, f"the file over MCP: {r}")
    # No upload can make a file near the size of the buffer, so its length is set in memory: at the limit it is served
    # whole, one byte more is refused before a byte is copied.
    at = WS_ALLOC_BASE + EQU["WS_LIVE_COW_OFF"] + EQU["COW_INODE_OFF"]
    table = bytes(m.sim.cpu.mem_read(at, EQU["COW_INODE_MAX"] * EQU["COW_INODE_STRIDE"]))
    slot = next(i for i in range(EQU["COW_INODE_MAX"]) if b"/big.txt\0" in table[i * EQU["COW_INODE_STRIDE"] :][: EQU["COW_INODE_STRIDE"]])
    inode = table[slot * EQU["COW_INODE_STRIDE"] :][: EQU["COW_INODE_STRIDE"]]
    where = [i for i in range(0, len(inode), 4) if struct.unpack_from("<I", inode, i)[0] == len(big)]
    check(len(where) == 1, f"the length of the file is not where the test looks: {where}")
    size_at = at + slot * EQU["COW_INODE_STRIDE"] + where[0]
    for size, want in ((EQU["HTTP_FILE_MAX"], 200), (EQU["HTTP_FILE_MAX"] + 1, 507), (EQU["HTTP_RESP_MAX"], 507), (4 << 20, 507), (0xFFFFFFFF, 507)):
        m.sim.cpu.mem_write(size_at, struct.pack("<I", size))
        for tls in (False, True):
            st, head, body = m.http("GET", "/big.txt", tls=tls)
            check(st == want and (want != 200 or len(body) == size), f"a file of {size} bytes ({'TLS' if tls else 'cleartext'}): {st}, {len(body)} bytes")
        if want != 200:
            r = m.mcp("get_file", {"path": "/big.txt"}, token=m.token)
            check(r.error and len(r.body) < 1000 and (r.status == 507 or size <= EQU["HTTP_RESP_MAX"]), f"a file of {size} bytes over MCP: {r}")
    m.sim.cpu.mem_write(size_at, struct.pack("<I", len(big)))
    check(m.http("GET", "/big.txt")[2] == big, "the file is unharmed")
    limit = EQU["HTTP_RESP_MAX"]
    check(m.sim.call("file_fits", limit - 0x10000) & 1 == 1, "the largest file")
    for size in (limit - 0x10000 + 1, limit, limit + 1, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0xFFFF0000):
        check(m.sim.call("file_fits", size) & 0xFFFFFFFF == 0, f"a file of {size} bytes")


# --- fuzzing: the machine's parsers against the references above, seeded, bounded in time
def scratch(m: Machine) -> int:
    return WS_ALLOC_BASE + EQU["WS_HTTP_PLAIN_OFF"]


def mutate(rng: random.Random, raw: bytes, parts: list[bytes]) -> bytes:
    b = bytearray(raw)
    for _ in range(rng.choice((1, 1, 2, 3, 5))):
        at = rng.randrange(len(b) + 1)
        kind = rng.randrange(6)
        if kind == 0 and b:
            b[at % len(b)] = rng.randrange(256)
        elif kind == 1:
            b[at:at] = rng.choice(parts)
        elif kind == 2:
            del b[at : at + rng.randrange(1, 8)]
        elif kind == 3:
            end = min(len(b), at + rng.randrange(1, 40))
            b[at:at] = b[at:end]
        elif kind == 4:
            b[at:at] = bytes([rng.choice((0, 9, 10, 13, 32, 34, 58, 92, 127, 128, 255))])
        elif b:
            b[at % len(b)] ^= 1 << rng.randrange(8)
    return bytes(b)


def fuzz_seconds() -> float:
    return 12.0


def test_m04_fuzz_heads_against_the_reference():
    m = Machine()
    at, head = scratch(m), EQU["SVP_HEAD"]
    rng = random.Random(4)
    seeds = [raw for _, raw in BAD_REQUESTS + GOOD_REQUESTS if len(raw) < 1000]
    seeds.append(b"PUT /_adamant/kv/x?a=b HTTP/1.1\r\n" + H + b"Authorization: Bearer abc\r\nContent-Length: 12\r\nAccept: */*\r\n\r\n")
    parts = [b"\r\n", b"\r\n\r\n", b" ", b":", b"Host: a\r\n", b"Content-Length: 1\r\n", b"Transfer-Encoding: chunked\r\n", b"Authorization: x\r\n", b"HTTP/1.1", b"\t", b"\r", b"\n", b"[::1]", b":80", b"99999999999"]
    stop, n, seen = time.monotonic() + fuzz_seconds(), 0, {}
    while time.monotonic() < stop:
        raw = mutate(rng, rng.choice(seeds), parts)[:4000]
        m.sim.cpu.mem_write(at, raw + b"\xaa" * 16)
        got = m.sim.call("http_parse_head", at, len(raw)) & 0xFFFFFFFF
        want = reference(raw)
        check(got == want[0] or got in want[:2] and want[0] == 400, f"{raw!r}\nmachine {got}, reference {want}")
        if got == 200:
            h = struct.unpack("<IIqIIIIIII", m.state_bytes("SVP_HEAD", 44))
            auth = raw[h[6] : h[6] + h[7]] if h[6] else None
            facts = (200, h[3], raw[h[4] : h[4] + h[5]], h[2], auth)
            check(facts == want, f"{raw!r}\nmachine {facts}\nreference {want}")
        seen[got] = seen.get(got, 0) + 1
        n += 1
    print(f"{n} heads: {seen}")
    check(n > 200 and seen.get(200, 0) > n // 50, f"the fuzzer did not reach both outcomes: {seen}")


class Refused(Exception):
    pass


def json_reference(raw: bytes):
    """The object in `raw`, by the rules of json_check, or Refused."""
    def pairs(items):
        names = [k for k, _ in items]
        if len(set(names)) != len(names) or len(names) > 64:
            raise Refused("names")
        return dict(items)

    def no(x):
        raise Refused(x)

    try:
        text = raw.decode("utf-8")
        doc = json.loads(text, object_pairs_hook=pairs, parse_constant=no, parse_int=str, parse_float=str)
    except (ValueError, RecursionError) as e:
        raise Refused(str(e))
    if not isinstance(doc, dict):
        raise Refused("not an object")
    # Python takes half surrogates and escapes in names; the machine refuses both, and U+0000
    depth = names = 0
    stack: list[int] = []
    i = 0
    while i < len(text):
        c = text[i]
        if c == '"':
            j = i + 1
            esc = False
            while text[j] != '"':
                if text[j] == "\\":
                    esc = True
                    if text[j + 1] == "u":
                        u = int(text[j + 2 : j + 6], 16)
                        if u == 0 or 0xDC00 <= u < 0xE000:
                            raise Refused("escape")
                        if 0xD800 <= u < 0xDC00:
                            if text[j + 6 : j + 8] != "\\u" or not 0xDC00 <= int(text[j + 8 : j + 12], 16) < 0xE000:
                                raise Refused("half a pair")
                            j += 6
                        j += 4
                    j += 1
                j += 1
            k = j + 1
            while k < len(text) and text[k] in " \t\r\n":
                k += 1
            if k < len(text) and text[k] == ":":
                if esc:
                    raise Refused("escape in a name")
                stack[-1] += 1
                if sum(stack) > 256:
                    raise Refused("too many names")
            i = j
        elif c in "{[":
            depth += 1
            stack.append(0)
            if depth > 16:
                raise Refused("depth")
        elif c in "}]":
            depth -= 1
            stack.pop()
        i += 1
    return doc


def random_json(rng: random.Random, depth: int = 0) -> str:
    kind = rng.randrange(9 if depth < 4 else 6)
    ws = lambda: rng.choice(("", "", "", " ", "\n", "\t \r"))
    if kind == 0:
        return rng.choice(("true", "false", "null", "True", "nul", "truex"[: rng.choice((4, 4, 5))]))
    if kind in (1, 2):
        return rng.choice(("0", "-0", "1", "-17", "3.25", "1e5", "1E+5", "-2.5e-7", "18446744073709551616", "01", "1.", ".5", "+1", "-", "1e", "0x1"[: rng.choice((1, 1, 3))]))
    if kind in (3, 4, 5):
        return '"' + "".join(rng.choice(("a", "param", "{", "}", ":", ",", "\\n", '\\"', "\\\\", "\\/", "\\u0041", "\\ud83d\\ude00", "\u00e4", "\U0001f600", "\\ud83d", "\\u0000", "\\x", " "))
                             if rng.random() < 0.9 or True else "" for _ in range(rng.randrange(4))) + '"'
    if kind in (6, 7):
        items = [f'{ws()}"{rng.choice(("a", "b", "c", "param", "commit", "x" * rng.randrange(1, 9)))}"{ws()}:{ws()}{random_json(rng, depth + 1)}' for _ in range(rng.randrange(5))]
        return "{" + ",".join(items) + ws() + "}"
    return "[" + ",".join(random_json(rng, depth + 1) for _ in range(rng.randrange(4))) + "]"


def test_m04_fuzz_json_against_the_reference():
    m = Machine()
    at = scratch(m)
    key_at = at + 0x8000
    rng = random.Random(14)
    fixed = ["{}", " {} ", "{}x", "", " ", "[]", "1", '{"a":1,"a":2}', '{"\\u0061":1}', "{" * 17, '{"a":' * 16 + "1" + "}" * 16, '{"a":' * 17 + "1" + "}" * 17, '{"a":' + "[" * 15 + "]" * 15 + "}", '{"a":' + "[" * 16 + "]" * 16 + "}",
             "{" + ",".join(f'"k{i}":{i}' for i in range(64)) + "}", "{" + ",".join(f'"k{i}":{i}' for i in range(65)) + "}", '{"a":[' + ",".join("{" + ",".join(f'"k{i}":{i}' for i in range(60)) + "}" for _ in range(6)) + "]}",
             "{" + ",".join(f'"o{j}":{{' + ",".join(f'"k{i}":{i}' for i in range(60)) + "}" for j in range(5)) + "}", '{"a":"\t"}', '{"a":1,}', '{,}', '{"a"}', '{"a":}', "{'a':1}", '{"a":1}{"b":2}', '{"a":NaN}', '{"a":Infinity}', '{"a":-Infinity}', "\ufeff{}"]
    raws = [f.encode() for f in fixed] + [b'{"a":"\xff"}', b'{"a":"\xc0\xa2"}', b'{"a":"\xed\xa0\x80"}', b'{"a":"\xf4\x90\x80\x80"}', b'{"a":"\xe0\x80\xaf"}', b'{"a":"\xc3"}', b'{"\xff":1}', b'{"a":1}\0', b'{"a":"\0"}']
    stop, n, seen = time.monotonic() + fuzz_seconds(), 0, {True: 0, False: 0}
    while raws or time.monotonic() < stop:
        if raws:
            raw = raws.pop()
        else:
            raw = ("{" + ",".join(f'"{k}":{random_json(rng, 1)}' for k in rng.sample(["param", "commit", "a", "b"], rng.randrange(4))) + "}").encode("utf-8", "surrogatepass")
            if rng.random() < 0.5:
                raw = mutate(rng, raw, [b'"', b"{", b"}", b"[", b"]", b",", b":", b"\\", b'"a":1,', b"\xc3", b"\xf0\x9f", b"true", b"e", b"-"])
        try:
            want = json_reference(raw)
        except Refused:
            want = None
        m.sim.cpu.mem_write(at, raw + b'"param":1}' * 2)
        got = m.sim.call("json_check", at, len(raw)) & 0xFFFFFFFF
        check(got == (want is not None), f"{raw!r}: machine {got}, reference {want}")
        seen[bool(got)] += 1
        n += 1
        if got:                     # every member the readers find is one of the outer object
            check(m.sim.call("json_count_members", at, len(raw)) & 0xFFFFFFFF == len(want), f"members of {raw!r}")
            for name in ("param", "commit", "a"):
                m.sim.cpu.mem_write(key_at, f'"{name}"'.encode() + b"\0")
                found = m.sim.call("find_json_key", at, len(raw), key_at, len(name) + 2)
                check(bool(found) == (name in want), f"{name} in {raw!r}: {found:#x}")
                if found and isinstance(want[name], bool):
                    v = m.sim.call("json_member_bool", at, len(raw), key_at, len(name) + 2) & 0xFFFFFFFF
                    check(m.sim.call_x1 & 0xFFFFFFFF == 1 and v == want[name], f"{name} of {raw!r}: {v}")
                elif found:
                    m.sim.call("json_member_bool", at, len(raw), key_at, len(name) + 2)
                    check(m.sim.call_x1 & 0xFFFFFFFF == 2, f"{name} of {raw!r} is no flag")
    print(f"{n} bodies: {seen}")
    check(n > 100 and min(seen.values()) > n // 50, f"the fuzzer did not reach both outcomes: {seen}")


def test_m04_fuzz_over_the_wire_leaves_the_machine_alive():
    m = Machine()
    m.claim()
    before = m.digest()
    rng = random.Random(40)
    rpc = b'{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"adamant_put_file","arguments":{"path":"/f.txt","content":"x"}}}'
    seeds = [GET + H + b"\r\n", b"POST /mcp HTTP/1.1\r\n" + H + b"Content-Type: application/json\r\nContent-Length: " + str(len(rpc)).encode() + b"\r\n\r\n" + rpc,
             b"POST /_acp HTTP/1.1\r\n" + H + b"Content-Length: 64\r\n\r\n" + struct.pack("<QIIQQQQQQ", ACP_MAGIC, 1, 0, 0, 0, 0, 0, 0, 0),
             b"PUT /_adamant/kv/x HTTP/1.1\r\n" + H + b"Authorization: Bearer wrong\r\nContent-Length: 1\r\n\r\n1", b"GET /api/x?param=1&fault=1 HTTP/1.1\r\n" + H + b"\r\n"]
    stop, n = time.monotonic() + fuzz_seconds(), 0
    while time.monotonic() < stop:
        raw = mutate(rng, rng.choice(seeds), [b"\r\n", b"{", b"}", b'"', b":", b"\\", b"1", b"\0"])
        m.poke_state("ST_FW_SYN_TOKENS", struct.pack("<I", 256))        # the SYN limit is not what is tested here
        c = m.tcp()
        c.connect()
        out = b"".join(s.data for s in c.push(raw))
        check(not out or out.startswith(b"HTTP/1.1 "), f"{raw!r} was answered {out[:80]!r}")
        c.send(0x14)                # RST: the next one needs the slot
        n += 1
    check(m.digest() == before, "a request without a credential changed state")
    check(m.http("GET", "/")[0] == 200, "the machine no longer answers")
    print(f"{n} requests")


def test_r7_range_numbers_do_not_wrap():
    """2^64 + n is a number beyond every file, not n."""
    m = Machine()
    size = len(m.http("GET", "/index.html")[2])
    big = 1 << 64
    for spec, want in ((f"bytes={big}-", 416), (f"bytes={big + 5}-{big + 9}", 416), (f"bytes={big}-{big + 9}", 416), (f"bytes={10 * big}-", 416), ("bytes=" + "9" * 200 + "-", 416),
                       (f"bytes=0-{big + 3}", size), (f"bytes=5-{big}", size - 5), (f"bytes=-{big + 3}", size), (f"bytes=-{big}", size), ("bytes=0-3", 4), ("bytes=-3", 3)):
        st, _, body = m.http("GET", "/index.html", headers={"Range": spec})
        check((st, len(body)) == (206, want) if want != 416 else st == 416, f"{spec[:60]}: {st}, {len(body)} bytes instead of {want}")
