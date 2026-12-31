"""One Adamant image on the processor of this Mac, in a process of its own, behind a Unix socket. Test harness only.

    python machine.py SOCKET

One JSON object a line, one line back: {"mcp": a JSON-RPC message, "token": t} goes over TLS to /mcp, {"get": path} asks as anybody on the web would, {"cut": true}
takes the power away and starts the machine again. Between two of them the machine goes on with its own work.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import selectors
import socket
import sys

ROOT = Path(__file__).resolve().parents[4]
sys.path[:0] = [str(ROOT / p) for p in ("tests/security", "tests/bare", "tests", "tools")]


def main() -> None:
    from test_code import OWNER, Machine
    at = Path(sys.argv[1])
    m = Machine(jobs=1024)            # MiB for the workbench, what the image takes for itself on a machine with 2 GiB or more
    listener = socket.socket(socket.AF_UNIX)
    at.unlink(missing_ok=True)
    listener.bind(str(at))
    listener.listen(64)
    look = selectors.DefaultSelector()
    look.register(listener, selectors.EVENT_READ, None)

    def answer(q: dict) -> dict:
        if "mcp" in q:
            st, _, body = m.http("POST", "/mcp", q["mcp"], token=q.get("token") or OWNER)
            return {"status": st, "body": body.decode("utf-8", "replace")}
        if "get" in q:
            st, _, body = m.http("GET", q["get"])
            return {"status": st, "body": body.decode("utf-8", "replace")}
        if q.get("cut"):
            m.reboot()
            return {"status": 200, "body": ""}
        os._exit(0)

    idle = 0
    while True:
        events = look.select(0 if idle < 50 else 0.02)      # a machine that nobody asks anything still works on jobs, and its clock goes on
        idle = 0 if events else idle + 1
        for key, _ in events:
            if key.data is None:
                conn, _ = listener.accept()
                look.register(conn, selectors.EVENT_READ, bytearray())
                continue
            data = key.fileobj.recv(1 << 20)
            if not data:
                look.unregister(key.fileobj)
                key.fileobj.close()
                continue
            key.data.extend(data)
            while (end := key.data.find(b"\n")) >= 0:
                line = bytes(key.data[:end])
                del key.data[:end + 1]
                try:
                    out = answer(json.loads(line))
                except Exception as e:      # noqa: BLE001 - whoever asked has to hear of it
                    out = {"status": 0, "body": f"{type(e).__name__}: {e}"}
                try:
                    key.fileobj.sendall(json.dumps(out).encode() + b"\n")
                except OSError:
                    pass
        m.sim.run_for(0.003)


if __name__ == "__main__":
    main()
