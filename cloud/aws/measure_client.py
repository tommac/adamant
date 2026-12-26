#!/usr/bin/env python3
"""Time requests to one Adamant machine and its reboots. measure.py runs this on an EC2 instance in the machine's subnet.

Reads one JSON object from standard input (ip, pin, token, requests, reboots) and writes one to standard output. Every
request uses a new connection, because the server takes one request per connection. A sample is [connect, handshake,
reply] in milliseconds: until TCP is connected, until TLS 1.3 is established, and until the whole answer has arrived. The
check of the server's key lies between the second and the third and is not counted. Every trial is kept, a failed one with
the step it failed in. Needs nothing but Python 3.9 and the modules of tools/ beside it.
"""
from __future__ import annotations

import http.client
import json
import platform
import random
import socket
import ssl
import struct
import sys
import time

import adamantctl

TIMEOUT = 5.0
PROBE_TIMEOUT = 0.02
ANSWER_TIMEOUT = 0.1  # an answer takes less than 0.01 s; a longer wait on a machine that is going down would hide its return
ACP_STATUS = struct.pack("<QIIQQQQQQ", adamantctl.ACP_MAGIC, 1, 0, 0, 0, 0, 0, 0, 0)


class Step(Exception):
    """A trial that failed: the step it was in, what went wrong, and when (milliseconds after the start)."""


def tool(name: str, **arguments: object) -> bytes:
    return json.dumps({"jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": {"name": name, "arguments": arguments}}).encode()


class Target:
    def __init__(self, ip: str, pin: str, token: str | None):
        self.ip, self.pin, self.token = ip, pin.removeprefix("sha256:"), token
        self.tls = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT)
        self.tls.check_hostname, self.tls.verify_mode = False, ssl.CERT_NONE  # the key is compared with the pin below
        self.tls.minimum_version = ssl.TLSVersion.TLSv1_3

    def trial(self, path: str | None, body: bytes = b"", timeout: float = TIMEOUT) -> tuple[list[float], bytes]:
        """One connection. Without a path it ends when TCP is connected."""
        times, step, sock = [], "connect", None
        start = mark = time.perf_counter()
        try:
            sock = socket.create_connection((self.ip, 443), timeout=timeout)
            times.append(time.perf_counter() - mark)
            if path is None:
                return [round(t * 1000, 3) for t in times], b""
            step, mark = "handshake", time.perf_counter()
            sock = self.tls.wrap_socket(sock)
            times.append(time.perf_counter() - mark)
            if adamantctl.cert_spki_sha256(sock.getpeercert(binary_form=True)) != self.pin:
                raise SystemExit("the server has another key than the pinned one: nothing was sent")
            step, mark = "reply", time.perf_counter()
            http_conn = http.client.HTTPConnection(self.ip)
            http_conn.sock = sock
            headers = {"Content-Type": "application/json" if body[:1] == b"{" else "application/octet-stream"}
            if self.token:
                headers["Authorization"] = f"Bearer {self.token}"
            http_conn.request("POST", path, body, headers)
            reply = http_conn.getresponse()
            data = reply.read()
            times.append(time.perf_counter() - mark)
            if reply.status != 200:
                raise ValueError(f"status {reply.status}")
            return [round(t * 1000, 3) for t in times], data
        except (OSError, ValueError, http.client.HTTPException) as exc:
            what = str(exc) if isinstance(exc, ValueError) else type(exc).__name__
            raise Step(step, what, round((time.perf_counter() - start) * 1000, 1)) from None
        finally:
            if sock is not None:
                sock.close()

    def status(self, timeout: float = TIMEOUT, **arguments: object) -> dict:
        _, raw = self.trial("/mcp", tool("adamant_status", **arguments), timeout)
        return json.loads(json.loads(raw)["result"]["content"][0]["text"])


KINDS = {
    "tcp_connect_only": (None, b""),
    "acp_state_vec": ("/_acp", ACP_STATUS),
    "mcp_adamant_status": ("/mcp", tool("adamant_status")),
}


def latency(target: Target, requests: int) -> dict:
    out: dict = {kind: {"samples_ms": [], "failures": []} for kind in KINDS}
    for n in range(requests):  # in rotation, so that a drift of the network affects each kind alike
        for kind, (path, body) in KINDS.items():
            try:
                out[kind]["samples_ms"].append(target.trial(path, body)[0])
            except Step as exc:
                out[kind]["failures"].append([n, *exc.args])
    return out


def reboots(target: Target, count: int) -> dict:
    """Seconds from the accepted power call to the first authenticated answer whose handshake counter has restarted.

    Until port 443 accepts a connection, a new one is tried every 0.02 s, so that a result is not rounded to the length of
    a timeout. `attempts` keeps for each trial what was tried: [start in seconds, duration in ms, outcome], where equal
    outcomes in a row are one entry with their number. `uptime_s` is what the machine says of itself in the first answer.
    """
    trials, failures, attempts, uptime = [], [], [], []
    for n in range(count):
        try:
            # An answer sent before the reset does not count: its counter has not gone down.
            before = max(target.status(full=True)["tls13_handshakes"] for _ in range(6))
            time.sleep(random.uniform(0, 0.5))
            target.trial("/mcp", tool("adamant_system_power", action="reboot"))
        except Step as exc:
            failures.append([n, "before the reboot", *exc.args])
            continue
        start, log = time.perf_counter(), []

        def note(begin: float, outcome: str) -> None:
            took = round((time.perf_counter() - begin) * 1000, 1)
            if log and log[-1][2] == outcome:
                log[-1][3] += 1
            else:
                log.append([round(begin - start, 4), took, outcome, 1])

        while (begin := time.perf_counter()) - start < 60:
            try:
                target.trial(None, timeout=PROBE_TIMEOUT)
            except Step as exc:
                note(begin, f"connect: {exc.args[1]}")
                time.sleep(max(0.0, begin + PROBE_TIMEOUT - time.perf_counter()))
                continue
            note(begin, "connected")
            begin = time.perf_counter()
            try:
                status = target.status(ANSWER_TIMEOUT, full=True)
            except (Step, KeyError, ValueError) as exc:
                note(begin, " ".join(map(str, exc.args[:2])) or type(exc).__name__)
                continue
            if status["tls13_handshakes"] < before:
                trials.append(round(time.perf_counter() - start, 4))
                note(begin, "answer after the reboot")
                uptime.append((status.get("you") or {}).get("uptime_s"))
                break
            note(begin, "answer from before the reboot")
        else:
            failures.append([n, "no answer within 60 s"])
        attempts.append(log)
    return {"trials_seconds": trials, "failures": failures, "attempts": attempts, "uptime_s": uptime}


def main() -> None:
    a = json.load(sys.stdin)
    target = Target(a["ip"], a["pin"], a["token"])
    keep = ("version", "tls13_handshakes", "firewall_drops", "faults", "generation")
    before = target.status(full=True)
    out = {
        "client": {"python": platform.python_version(), "openssl": ssl.OPENSSL_VERSION, "system": platform.platform()},
        "latency": latency(target, a["requests"]),
    }
    after = target.status(full=True)
    out["machine_before"], out["machine_after"] = ({k: s[k] for k in s if k in keep or "drop" in k or "fault" in k} for s in (before, after))
    out["reboot"] = reboots(target, a["reboots"])
    json.dump(out, sys.stdout)


if __name__ == "__main__":
    main()
