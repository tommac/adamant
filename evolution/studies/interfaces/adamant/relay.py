"""Between an agent's MCP client, which speaks over pipes, and a machine: python relay.py SOCKET, with the credential in ADAMANT_TOKEN. Test harness only.

It hands on what both say, unchanged. It does one thing by itself: while the answer to a call says that the machine is still working on it, it sends the same call
again, as the machine asks, for up to 50 seconds, so that an agent doesn't pay for waiting.
"""
import json
import os
import socket
import sys
import time


class Line:
    def __init__(self, at: str):
        self.s = socket.socket(socket.AF_UNIX)
        self.s.connect(at)
        self.f = self.s.makefile("rwb")

    def ask(self, q: dict) -> dict:
        self.f.write(json.dumps(q).encode() + b"\n")
        self.f.flush()
        line = self.f.readline()
        if not line:
            raise ConnectionError("the machine is gone")
        return json.loads(line)


def working(body: str) -> bool:
    try:
        said = json.loads(body)["result"]["content"][0]["text"]
        return json.loads(said).get("state") == "working"
    except (ValueError, KeyError, IndexError, TypeError, AttributeError):
        return False


def call(line: Line, message: dict, token: str, seconds: float = 50) -> dict:
    end = time.monotonic() + seconds
    while True:
        r = line.ask({"mcp": message, "token": token})
        if message.get("method") != "tools/call" or not working(r["body"]) or time.monotonic() > end:
            return r
        time.sleep(0.02)


def main() -> None:
    line, token = Line(sys.argv[1]), os.environ["ADAMANT_TOKEN"]
    for text in sys.stdin:
        if not text.strip():
            continue
        message = json.loads(text)
        r = call(line, message, token)
        if "id" not in message:
            continue
        try:
            said = json.loads(r["body"])
        except ValueError:
            said = {"jsonrpc": "2.0", "id": message["id"], "error": {"code": -32000, "message": f"HTTP {r['status']}: {r['body'][:500]}"}}
        sys.stdout.write(json.dumps(said) + "\n")
        sys.stdout.flush()


if __name__ == "__main__":
    main()
