"""Between an agent's MCP client, which speaks over pipes, and a machine: python relay.py SOCKET, with the credential in ADAMANT_TOKEN. Test harness only.

It hands on what both say, unchanged. It does one thing by itself: while the answer to a call says that the machine is still working on it, it sends the same call
again, as the machine asks, for up to 50 seconds, so that an agent doesn't pay for waiting. Of a message with several calls (adamant_do) it sends only the rest again,
as the machine asks too, and puts the answers together in their order. ADAMANT_HIDE names tools that the list leaves out and a call doesn't
reach, for the experiments that compare parts of the interface (../experiments.py); it is empty in the study of the systems.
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


def working(body: str) -> dict | None:
    """What an answer says that is not the last one"""
    try:
        said = json.loads(json.loads(body)["result"]["content"][0]["text"])
        return said if said.get("state") == "working" else None
    except (ValueError, KeyError, IndexError, TypeError, AttributeError):
        return None


def call(line: Line, message: dict, token: str, seconds: float = 50) -> dict:
    end, before = time.monotonic() + seconds, []
    while True:
        r = line.ask({"mcp": message, "token": token})
        at_work = working(r["body"]) if message.get("method") == "tools/call" else None
        if not at_work or time.monotonic() > end:
            return whole(r, before) if before else r
        if "done" in at_work:
            before += at_work["answers"][: at_work["done"]]
            p = message["params"]
            message = {**message, "params": {**p, "arguments": {**p["arguments"], "calls": p["arguments"]["calls"][at_work["done"]:]}}}
        time.sleep(0.02)


def whole(r: dict, before: list) -> dict:
    """The answer to the last part of a message with the answers to the parts before it"""
    try:
        body = json.loads(r["body"])
        said = json.loads(body["result"]["content"][0]["text"])
        said["answers"], said["done"] = before + said["answers"], len(before) + said["done"]
        body["result"]["content"][0]["text"] = json.dumps(said, ensure_ascii=False, separators=(",", ":"))
        return {**r, "body": json.dumps(body, ensure_ascii=False)}
    except (ValueError, KeyError, IndexError, TypeError):
        return r


def main() -> None:
    line, token = Line(sys.argv[1]), os.environ["ADAMANT_TOKEN"]
    hidden = {"adamant_" + n for n in os.environ.get("ADAMANT_HIDE", "").split(",") if n}
    for text in sys.stdin:
        if not text.strip():
            continue
        message = json.loads(text)
        if message.get("method") == "tools/call" and message.get("params", {}).get("name") in hidden:
            r = {"status": 404, "body": "no such tool"}
        else:
            r = call(line, message, token)
        if "id" not in message:
            continue
        try:
            said = json.loads(r["body"])
        except ValueError:
            said = {"jsonrpc": "2.0", "id": message["id"], "error": {"code": -32000, "message": f"HTTP {r['status']}: {r['body'][:500]}"}}
        if hidden and "tools" in (said.get("result") or {}):
            said["result"]["tools"] = [t for t in said["result"]["tools"] if t["name"] not in hidden]
        sys.stdout.write(json.dumps(said) + "\n")
        sys.stdout.flush()


if __name__ == "__main__":
    main()
