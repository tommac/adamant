"""Shared harness of the adversarial suites: one machine, its protocols, and raw TCP.

A test is a function test_<finding>_<what> in tests/security/test_*.py. It raises (use `check`) to fail.
Every test runs in its own process, see run.py.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import struct
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))

import artifacts  # noqa: E402
import sim as sim_module  # noqa: E402
import site_files  # noqa: E402
from sim import *  # noqa: E402,F401,F403
from sim import AdamantGravitonSimulator, UC_ARM64_REG_X19, OUT  # noqa: E402

READ, WRITE, EXEC, COMMIT, BIND, CONNECT, ADMIN, UPGRADE, SIGN = (1 << i for i in range(9))
NS_WEB, NS_KV, NS_DUMP, NS_FACTOTUM, NS_NET, NS_SRV, NS_PLUMB, NS_SYS = (1 << i for i in range(8))


class Skip(Exception):
    """The backend cannot show this (say why)."""


def check(cond, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def equates() -> dict[str, int]:
    """Every .equ of state.inc by name."""
    out: dict[str, int] = {}
    for name, expr in re.findall(r"^\.equ\s+(\w+),\s*([^/\n]+)", (ROOT / "hal/arm64/state.inc").read_text(), re.M):
        try:
            out[name] = int(eval(expr, {"__builtins__": {}}, out))  # noqa: S307 - our own constants file
        except (NameError, SyntaxError):
            pass
    return out


EQU = equates()


def image() -> tuple[bytes, dict[str, int]]:
    return artifacts.efi_path()[0].read_bytes(), parse_elf_symbols((OUT / "adamant.elf").read_bytes())


def _site_image() -> bool:
    """Was the image built with ADAMANT_SITE_DIR and a document catalog? Its /mcp then answers strangers as the documentation
    server, and it serves its pages under its own names only (tools/check_baifai_site_emulation.py checks both)."""
    path = OUT / "build_manifest.json"
    return path.is_file() and json.loads(path.read_text()).get("mcp_docs", {}).get("mcp_docs_count", 0) > 0


def _short_page() -> str:
    """A page of several segments that fits into one flight. The home page of a site may be larger."""
    if not SITE_IMAGE:
        return "/"
    files = site_files.read_site(os.environ["ADAMANT_SITE_DIR"]).files
    path = min((p for p in files if p.endswith("/index.html")), key=lambda p: len(files[p]))
    check(3000 < len(files[path]) < 15000, f"{path} has {len(files[path])} bytes: the network tests need another page")
    return path.removesuffix("index.html")


SITE_IMAGE = _site_image()
SHORT_PAGE = _short_page()
STYLE_SHEET = "/assets/site.css" if SITE_IMAGE else "/assets/adamant.css"      # a file that may be deleted


def factory_disk() -> bytearray:
    return bytearray(artifacts.disk_path()[0].read_bytes())


class Machine:
    """A booted instance. `disk` and `nvram` persist across reboot(); everything else is the current boot."""

    def __init__(self, disk: bytearray | None = None, nvram: dict | None | bool = True, boot: bool = True, **sim_args):
        self.efi, self.syms = image()
        self.disk = factory_disk() if disk is None else disk
        self.nvram = {} if nvram is True else nvram
        self.sim_args = sim_args
        self.port = 40000
        self.token: str | None = None
        self.sim: AdamantGravitonSimulator
        if boot:
            self.boot()

    # --- lifecycle
    def boot(self, prepare=None, expect_ready: bool = True, **over) -> str:
        self.sim = AdamantGravitonSimulator(self.efi, self.syms, self.disk, nvram=self.nvram, **{**self.sim_args, **over})
        if prepare:
            prepare(self.sim)
        self.uart = self.sim.boot()
        self.handshakes = 0
        if expect_ready:
            check(self.sim.ready_reached, f"the machine did not come up:\n{self.uart}")
            self.sim.enforce_4level_mmu_tables()
        return self.uart

    def reboot(self, power_cut: bool = True, prepare=None, expect_ready: bool = True, **over) -> str:
        if power_cut:
            self.sim.power_cut()
        else:
            self.sim._nvme_flush(list(self.sim.nvme_cache))
        return self.boot(prepare, expect_ready, **over)

    # --- credentials
    def bootstrap_token(self) -> str | None:
        """The one-time token this boot printed on its serial console."""
        m = re.search(r"\[BOOTSTRAP\] token=(\S+)", self.uart)
        return m.group(1) if m else None

    def only_console_credential(self) -> bool:
        """The one-time token printed on the serial console before the network came up is the only credential there is."""
        want = hashlib.sha256(b"ADAMANT-ROOT-v1\0" + (self.bootstrap_token() or "").encode()).digest()
        return self.state("ST_AUTH_MODE") == 1 and self.state_bytes("ST_ROOT_VERIFIER", 32) == want and self.uart.index("[BOOTSTRAP]") < self.uart.index("[ENA]")

    def claim(self, token: str = "owner-token-for-the-suites-0001") -> str:
        """Replace the one-time bootstrap token by an owner token, as an operator does first."""
        first = self.bootstrap_token()
        check(first, "this boot printed no bootstrap token")
        st, _, body = self.rotate(token, first)
        check(st == 200, f"rotating the bootstrap credential was refused: {st} {body[:200]!r}")
        self.token = token
        return token

    def rotate(self, new: str, token: str | None, **more):
        """Ask for `new` as owner token over REST, with the credential `token`."""
        return self.http("POST", "/_adamant/config", {"rotate_token": new, "rotate_token_confirm": new, **more}, token=token)

    def seal(self, ns_mask: int, rights: int, token: str | None = None, **more) -> str:
        r = self.mcp("factotum", {"op": "mint_cap", "ns_mask": ns_mask, "rights": rights, **more}, token=token or self.token)
        check(not r.error, f"could not mint a seal: {r}")
        return r.data["token"]

    def handler_digest(self, op: int) -> str:
        """The module_sha256 the machine publishes for a built-in handler."""
        return self.public_status()["service_handlers"][op - 1]

    def public_status(self) -> dict:
        """The status a stranger gets over HTTPS: from the open MCP tool, on a site image from the health endpoint."""
        if SITE_IMAGE:
            st, _, body = self.http("GET", "/_adamant/health")
            check(st == 200, f"health: {st} {body[:200]!r}")
            return json.loads(body)
        r = self.mcp("status")
        check(not r.error, f"status: {r}")
        return r.data

    def anonymous_change(self) -> int:
        """The answer to a change without a credential: over MCP, on a site image (whose open /mcp has no such tool) over REST."""
        if SITE_IMAGE:
            return self.http("PUT", "/_adamant/site/x", b"x")[0]
        return self.mcp("put_file", {"path": "/x", "content": "x"}).status

    def deploy(self, route: str, op: int, token: str | None = None, **args) -> "McpResult":
        """Deploy handler `op` under `route`, naming its code by the digest the machine publishes."""
        args = {"route": route, "handler_op": op, "module_sha256": self.handler_digest(op), **args}
        return self.mcp("service_deploy", args, token=token or self.token)

    # --- protocols
    def raw(self, request: bytes, tls: bool = True) -> tuple[int, dict[str, str], bytes]:
        self.port += 1
        if tls:
            self.handshakes += 1
            if self.sim.backend == "unicorn" and self.handshakes > 2 and len(request) < 0x1F000:
                return self.handled(request)
            return self.sim.tls13_exchange(request, self.port)[:3]
        return self.sim.http_exchange(request, self.port)

    def handled(self, request: bytes) -> tuple[int, dict[str, str], bytes]:
        """An HTTPS request given to the handler as the TLS layer gives it, without a handshake: that takes seconds of
        emulation on Unicorn. The first two requests of a boot, and all of them on HVF, are real TLS."""
        rx = WS_ALLOC_BASE + EQU["WS_TCP_RX_OFF"] + 15 * 0x20000
        peer = self.sim.cpu.reg_read(UC_ARM64_REG_X19) + EQU["ST_TCP_TABLE"] + 15 * 64 + EQU["TCS_PEER_IP"]
        before = self.sim.cpu.mem_read(peer, 4)
        self.sim.cpu.mem_write(peer, struct.pack("<I", sim_module.CLIENT_IP))
        out = WS_ALLOC_BASE + EQU["WS_HTTP_PLAIN_OFF"]
        self.sim.cpu.mem_write(rx, request)
        check(self.sim.call("http_check_complete", rx, len(request)) & 0xFFFFFFFF, "the machine waits for more of the request")
        size = self.sim.call("beacon_handle_http", rx, len(request), out, 1, count=4_000_000_000) & 0xFFFFFFFF
        self.sim.cpu.mem_write(peer, bytes(before))
        check(0 < size <= EQU["HTTP_RESP_MAX"], f"a reply of {size} bytes")
        head, body = bytes(self.sim.cpu.mem_read(out, size)).split(b"\r\n\r\n", 1)
        self.sim.step_os(400_000)
        lines = head.decode("latin-1").split("\r\n")
        return int(lines[0].split()[1]), {k.strip().lower(): v.strip() for k, v in (ln.split(":", 1) for ln in lines[1:])}, body

    def http(self, method: str, path: str, body=b"", token: str | None = None, tls: bool = True, headers: dict | None = None):
        if isinstance(body, (dict, list)):
            body = json.dumps(body).encode()
        lines = [f"{method} {path} HTTP/1.1", "Host: adamant.local"]
        if token:
            lines.append(f"Authorization: Bearer {token}")
        lines += [f"{k}: {v}" for k, v in (headers or {}).items()]
        if body or method in ("POST", "PUT"):
            lines.append(f"Content-Length: {len(body)}")
        return self.raw(("\r\n".join(lines) + "\r\n\r\n").encode() + body, tls)

    def mcp(self, tool: str, args: dict | None = None, token: str | None = None, tls: bool = True, prefix: str = "adamant_") -> "McpResult":
        rpc = {"jsonrpc": "2.0", "id": self.port, "method": "tools/call", "params": {"name": prefix + tool, "arguments": args or {}}}
        st, _, body = self.http("POST", "/mcp", rpc, token, tls, {"Content-Type": "application/json"})
        return McpResult(st, body)

    def acp(self, op: int, flags: int = 0, arg0: int = 0, arg1: int = 0, payload: bytes = b"", token: str | None = None, tls: bool = True,
            seal: str | None = None):
        """(status, exec_state, result_u64, merkle32, payload); (http_status, None, None, b'', body) if it was not ACP.
        `seal` travels inside the frame, `token` in the Authorization header."""
        word = ext = 0
        tag = b""
        if seal:
            word, ext, tag = int(seal[4:20], 16), int(seal[20:36], 16), bytes.fromhex(seal[37:])
        frame = struct.pack("<QIIQQQQQQ", ACP_MAGIC, op, flags, word, ext, arg0, arg1, 0, len(payload)) + payload + tag
        st, _, body = self.http("POST", "/_acp", frame, token, tls, {"Content-Type": "application/octet-stream"})
        if len(body) < 64 or struct.unpack_from("<Q", body)[0] != ACP_MAGIC:
            return st, None, None, b"", body
        _, status, rlen, ex, res = struct.unpack_from("<QIIQQ", body)
        return status, ex, res, body[32:64], body[64 : 64 + rlen]

    # --- memory
    def state(self, name: str, size: int = 4) -> int:
        return int.from_bytes(self.state_bytes(name, size), "little")

    def state_bytes(self, name: str, size: int) -> bytes:
        return bytes(self.sim.cpu.mem_read(self.sim.cpu.reg_read(UC_ARM64_REG_X19) + EQU[name], size))

    def poke_state(self, name: str, data: bytes) -> None:
        self.sim.cpu.mem_write(self.sim.cpu.reg_read(UC_ARM64_REG_X19) + EQU[name], data)

    def workspace(self, off: int, size: int) -> bytes:
        return bytes(self.sim.cpu.mem_read(WS_ALLOC_BASE + off, size))

    def slots(self) -> list[dict[str, int]]:
        """The TCP slots in use."""
        base, size = EQU["ST_TCP_TABLE"], 64
        raw = bytes(self.sim.cpu.mem_read(self.sim.cpu.reg_read(UC_ARM64_REG_X19) + base, EQU["TCP_MAX_SLOTS"] * size))
        out = []
        for i in range(EQU["TCP_MAX_SLOTS"]):
            r = raw[i * size : (i + 1) * size]
            state, ip, port, local, una, nxt, rcv, rx, tx = struct.unpack_from("<IIHHIIIII", r)
            if state:
                out.append({"n": i, "state": state, "ip": ip, "port": port, "local": local, "una": una, "nxt": nxt, "rcv": rcv,
                            "rx": rx, "tx": tx, "wnd": struct.unpack_from("<H", r, EQU["TCS_PEER_WND"])[0]})
        return out

    def scale_clock(self, factor: float) -> None:
        """Make the kernel's seconds shorter: its deadlines are multiples of ST_TIMER_HZ."""
        hz = self.state("ST_TIMER_HZ", 8)
        self.poke_state("ST_TIMER_HZ", struct.pack("<Q", int(hz / factor)))

    def exchange(self, *frames: bytes, step: int = 30_000_000) -> list[bytes]:
        """Put frames on the wire and return everything the machine sent, to anyone."""
        self.sim.tx_log = []
        for f in frames:
            self.sim.inject_rx_frame(f)
        self.sim.step_os(step)
        sent, self.sim.tx_log = self.sim.tx_log, None
        return sent

    def digest(self) -> bytes:
        """Everything a refused request must leave alone: both volumes and the executive state.
        The audit log is left out: it grows with every refusal, and test_control_plane checks it."""
        import hashlib

        h = hashlib.sha256()
        log = EQU["COW_AUDIT_OFF"]
        for off in ("WS_LIVE_COW_OFF", "WS_STAGE_COW_OFF"):
            volume = bytearray(self.workspace(EQU[off], EQU["COW_DATA_OFF"] + 0x10000))
            volume[log : log + EQU["COW_AUDIT_MAX"] * 128] = b""
            h.update(volume)
        for name, size in (("ST_ROOT_VERIFIER", 32), ("ST_AUTH_MODE", 4), ("ST_FW_DENY_IP", 4), ("ST_FW_DENY_MASK", 4),
                           ("ST_CAP_EPOCH64", 8), ("ST_SNAP_MASK", 4), ("ST_TLS_CERT_CUSTOM", 4), ("ST_PENDING_POWER_OP", 4)):
            h.update(self.state_bytes(name, size))
        return h.digest()

    # --- raw TCP
    def tcp(self, port: int = 80, sport: int | None = None, **kw) -> "Tcp":
        self.port += 1
        return Tcp(self.sim, sport or self.port, port, **kw)


class McpResult:
    def __init__(self, status: int, body: bytes):
        self.http = status
        self.body = body
        try:
            doc = json.loads(body)
        except ValueError:
            doc = {}
        self.doc = doc if isinstance(doc, dict) else {}
        res = self.doc.get("result")
        if isinstance(res, dict) and res.get("content"):
            self.error = bool(res.get("isError"))
            text = res["content"][0]["text"]
            try:
                self.data = json.loads(text)
            except ValueError:
                self.data = {"text": text}
        else:
            self.error, self.data = True, self.doc.get("error", {})
        if SITE_IMAGE and self.error and self.data == {"code": -32602, "message": "Unknown tool"}:
            self.status = 401           # the caller was taken for a stranger, for whom a site image has no control tool at all
            return
        self.status = self.data.get("status") if isinstance(self.data, dict) and isinstance(self.data.get("status"), int) else (self.http if self.error else 200)

    def __repr__(self) -> str:
        return f"<{self.http} error={self.error} {self.body[:300]!r}>"


class Seg:
    """One TCP segment the machine sent."""

    def __init__(self, frame: bytes):
        self.frame = frame
        ihl = (frame[14] & 15) * 4
        tot = struct.unpack_from(">H", frame, 16)[0]
        self.src, self.dst = struct.unpack_from(">II", frame, 26)
        t = frame[14 + ihl : 14 + tot]
        self.sport, self.dport, self.seq, self.ack = struct.unpack_from(">HHII", t)
        self.flags, self.window = t[13], struct.unpack_from(">H", t, 14)[0]
        self.data = t[(t[12] >> 4) * 4 :]

    def __repr__(self) -> str:
        names = "".join(c for i, c in enumerate("FSRPAU") if self.flags >> i & 1)
        return f"<{names} seq={self.seq} ack={self.ack} win={self.window} len={len(self.data)}>"


class Tcp:
    """A client that says exactly what it is told to."""

    def __init__(self, sim, sport: int, dport: int, src_ip: int = CLIENT_IP, seq: int = 0x11110000, src_mac: bytes = GW_MAC):
        self.sim, self.sport, self.dport, self.src_ip, self.src_mac = sim, sport, dport, src_ip, src_mac
        self.seq, self.ack = seq, 0
        self.window = 65535

    def frame(self, flags: int, data: bytes = b"", seq: int | None = None, ack: int | None = None) -> bytes:
        return build_tcp_pkt(self.src_mac, OUR_MAC, self.src_ip, OUR_IP, self.sport, self.dport,
                             self.seq if seq is None else seq, self.ack if ack is None else ack, flags, data, self.window)

    def send(self, flags: int, data: bytes = b"", seq: int | None = None, ack: int | None = None, step: int = 30_000_000) -> list[Seg]:
        self.sim.client_rx_frames.clear()
        self.sim.inject_rx_frame(self.frame(flags, data, seq, ack))
        self.sim.step_os(step)
        return self.take()

    def take(self) -> list[Seg]:
        frames, self.sim.client_rx_frames[:] = list(self.sim.client_rx_frames), []
        out = []
        for f in frames:
            if len(f) >= 54 and f[12:14] == b"\x08\x00" and f[23] == 6:
                s = Seg(f)
                if s.dport == self.sport and s.sport == self.dport and s.dst == self.src_ip:
                    out.append(s)
        return out

    def connect(self) -> Seg:
        got = self.send(0x02, ack=0)
        check(got and got[0].flags & 0x12 == 0x12, f"no SYN-ACK: {got}")
        self.seq = (self.seq + 1) & 0xFFFFFFFF
        self.ack = (got[0].seq + 1) & 0xFFFFFFFF
        self.send(0x10)
        return got[0]

    def push(self, data: bytes) -> list[Seg]:
        got = self.send(0x18, data)
        self.seq = (self.seq + len(data)) & 0xFFFFFFFF
        return got

    def alive(self) -> bool:
        """Does the machine still hold this connection?"""
        return self.request() is not None

    def request(self, path: str = "/") -> bytes | None:
        """One whole HTTP exchange on the open connection, or None if nothing sensible comes back."""
        got = self.push(f"GET {path} HTTP/1.1\r\nHost: adamant.local\r\n\r\n".encode())
        body = b""
        for _ in range(400):
            fin = False
            for s in got:
                if s.flags & 4:
                    return None
                if s.seq == self.ack and (s.data or s.flags & 1):
                    body += s.data
                    self.ack = (self.ack + len(s.data) + (s.flags & 1)) & 0xFFFFFFFF
                    fin = bool(s.flags & 1)
            if fin:
                self.send(0x10)
                return body
            if not got:
                return None
            got = self.send(0x10)
        return None
