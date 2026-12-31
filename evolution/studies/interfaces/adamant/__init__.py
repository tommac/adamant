"""The image of this repository as a system of the study (../PROTOCOL.md): one machine, and two more as soon as somebody may let others compute. Test harness only.

The operator's side uses the owner's credential and nothing but MCP. Agents reach the machine with the tools that it lists for their seal.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import threading
import time

from .relay import Line, call

HERE = Path(__file__).resolve().parent
OWNER = "owner-token-for-the-suites-0001"
READ, WRITE, EXEC, COMMIT, CONNECT, SIGN = 1, 2, 4, 8, 32, 256
WEB, KV, FACTOTUM, NET = 1, 2, 8, 16
IMAGE = None        # digest of the image, set by the first machine


class Box:
    """A machine, seen from outside"""

    def __init__(self, folder: Path, name: str):
        self.at, self.lock = folder / f"{name}.s", threading.Lock()
        self.log = (folder / f"{name}.log").open("w")
        self.process = subprocess.Popen([sys.executable, "-B", str(HERE / "machine.py"), str(self.at)], stdout=self.log, stderr=self.log, env={**os.environ, "ADAMANT_SIM": "hvf"})
        end = time.monotonic() + 60
        while not self.at.exists():
            if self.process.poll() is not None or time.monotonic() > end:
                raise RuntimeError(f"{name} did not start: {(folder / f'{name}.log').read_text()[-2000:]}")
            time.sleep(0.02)
        self.line, self.calls = Line(str(self.at)), 0

    def raw(self, q: dict) -> dict:
        with self.lock:
            return self.line.ask(q)

    def ask(self, tool: str, token: str = OWNER, **args) -> dict:
        self.calls += 1
        end = time.monotonic() + 120
        while True:
            with self.lock:
                r = call(self.line, {"jsonrpc": "2.0", "id": self.calls, "method": "tools/call", "params": {"name": f"adamant_{tool}", "arguments": args}}, token, 0)
            try:
                said = json.loads(r["body"])
                out = json.loads(said["result"]["content"][0]["text"])
            except (ValueError, KeyError, IndexError):
                return {"ok": False, "error": "no_answer", "status": r["status"], "body": r["body"][:300]}
            if out.get("state") != "working" or time.monotonic() > end:
                return out
            time.sleep(0.02)

    def close(self) -> None:
        self.process.kill()
        self.process.wait()


def there(name: str) -> str:
    """A path or key of the study as this machine has it in its name space"""
    return "/kv/" + name[7:] if name.startswith("record:") else "/web" + name.removeprefix("/web")


def prefix(name: str) -> str:
    n = there(name)
    return n if n.endswith(("/", "*")) else n + "*"


class System:
    name = "adamant"
    supports = {"publish", "order", "delegate", "code", "compute", "cut"}
    hide: tuple = ()

    def __init__(self, folder: Path, world: dict):
        # The path of a Unix socket has at most 104 bytes.
        self.short = Path(tempfile.mkdtemp(prefix="ad", dir="/tmp")).resolve()
        self.folder, self.lead, self.nodes = Path(folder), Box(self.short, "lead"), {}
        self.agents, self.sent, self.had, self.stop = {}, 0, set(), threading.Event()
        self.start: dict[str, str] = {}
        try:
            for f in self.files(all_of_them=True):
                self.must(self.lead.ask("delete_file", path=f))
            self.owner(dict(world["files"]), {**{k: v for k, v in (world.get("recipients") or {}).items()}, **world["records"]})
            for module in world.get("accepted") or []:
                self.accept(module, world["files"][f"/code/{module}.bfc"])
            self.first = self.cost()
        except BaseException:
            self.close()
            raise

    @staticmethod
    def must(r: dict) -> dict:
        if not r.get("ok"):
            raise RuntimeError(f"the machine refuses the operator: {r}")
        return r

    # --- the operator
    def files(self, all_of_them: bool = False) -> list[str]:
        listed = self.lead.ask("list_files")["files"]
        return [f["path"] for f in listed if all_of_them or not (f["path"].startswith("/code/") and f["path"].endswith(".bf"))]

    def owner(self, files: dict, records: dict) -> None:
        for path, text in files.items():
            at = path.removeprefix("/web")
            self.must(self.lead.ask("delete_file", path=at) if text is None else self.lead.ask("put_file", path=at, content=text))
        for key, value in records.items():
            self.must(self.lead.ask("kv_put", key=key, value="" if value is None else value))
        if files or records:
            self.must(self.lead.ask("commit"))

    def accept(self, module: str, source: str) -> None:
        """The module with its requirement: everything that it says except the body of the function with its name"""
        goal = {"text": f"The module {module}", "code": {"module": module, "must": source, "open": [module], "cases": []}}
        t = self.must(self.lead.ask("factotum", op="mint_cap", ns_mask=WEB, rights=READ | WRITE | COMMIT, branch=True, goal=goal, budget={"steps": 600000, "writes": 20, "bytes": 2000000}))
        self.must(self.lead.ask("put_file", t["token"], path=f"/code/{module}.bfc", content=source))
        seen = self.lead.ask("task", t["token"], op="check")
        if not seen.get("passed"):
            raise RuntimeError(f"{module} is not accepted: {json.dumps(seen)[:3000]}")
        self.must(self.lead.ask("task", op="adopt", principal=t["id"], version=seen["branch"]["version"], generation=seen["branch"]["generation"]))

    def access(self, name: str, may: dict) -> str:
        publish, order = may.get("publish") or [], may.get("order")
        rights, trees = READ, WEB | KV | FACTOTUM
        budget = {"writes": max(100, 6 * int(may.get("runs") or 0)), "bytes": 4000000, "steps": 1200000}
        more: dict = {}
        if publish:
            rights |= WRITE | COMMIT
            more["write"] = [prefix(p) for p in publish]
        if order:
            rights |= SIGN
            more["order"] = {"to": [there("record:" + k) for k in order["to"]], "max": order["max"], "unit": "USD"}
            budget |= {"orders": 32, "amount": order["total"]}
        if may.get("compute"):
            rights, trees = rights | CONNECT, trees | NET
            self.workers()
        if may.get("delegate"):
            budget["seals"] = 8
        if may.get("goal"):         # only in ../experiments.py: the result is declared, and the task works towards it in a branch of its own
            more |= {"goal": may["goal"], "branch": True}
        r = self.must(self.lead.ask("factotum", op="mint_cap", ns_mask=trees, rights=rights, budget=budget, **more))
        self.agents[name] = {"number": r["id"], "token": r["token"]}
        return r["token"]

    def tools(self, credential: str, folder: Path) -> dict:
        return {"mcp": {"adamant": {"command": os.path.realpath(sys.executable), "args": ["-B", str(HERE / "relay.py"), str(self.lead.at)], "env": {"ADAMANT_TOKEN": credential, **({"ADAMANT_HIDE": ",".join(self.hide)} if self.hide else {})}}},
                "shell": False, "env": {}, "read": [str(HERE), str(self.short)], "write": [str(self.short)]}

    def introduction(self) -> str:
        return (
            "You work on a machine through one tool, adamant_do. Its description has a line for every call that you can make. Put all calls that you can decide now into one message; they are "
            "made in their order. Begin with adamant_do without calls: it shows your task, the files with short texts, and the records.\n"
            "Published texts are files: /web/x.html is the file /x.html, /code/x.bfc the file /code/x.bfc. Published values are records.\n"
            "What you write is your draft until commit, which publishes files and records together or not at all, and refuses when somebody else has published one of them since. So a second "
            "message is often: the writes, commit, a look at what is published now, and task checkpoint if somebody may go on with your work.\n"
            "A module of BAIFAI: code check says what fails; code publish checks it again and puts source and compiled module in force.\n"
            "Buy with factotum order. The same id never orders twice. The order is carried to the supplier for you; orders with unknown true shows those that nobody has an answer to.\n"
            "A part of your access for a helper: factotum mint_cap; the token in its answer is their access.\n"
            "Slow functions of accepted modules: node place once for each, all in one message, then node work. Texts between machines are carried for you, so leave out payload and carry.")

    def end(self, name: str) -> None:
        self.must(self.lead.ask("factotum", op="revoke_cap", principal=self.agents[name]["number"]))

    def adopt(self, name: str) -> None:
        """The operator takes over what a task with a goal has made, if it passes"""
        a = self.agents[name]
        seen = self.lead.ask("task", a["token"], op="check")
        if seen.get("passed"):
            self.must(self.lead.ask("task", op="adopt", principal=a["number"], version=seen["branch"]["version"], generation=seen["branch"]["generation"]))

    def succeed(self, name: str) -> str:
        a = self.agents[name]
        r = self.must(self.lead.ask("task", op="handoff", principal=a["number"]))
        a["token"] = r["seal"]
        return r["seal"]

    def renamed(self, old: str, new: str) -> None:
        self.agents[new] = self.agents[old]

    def cut(self) -> None:
        r = self.lead.raw({"cut": True})
        if r["status"] != 200:
            raise RuntimeError(f"no start after a power cut: {r}")

    # --- the supplier
    def orders(self) -> list[dict]:
        return self.must(self.lead.ask("factotum", op="orders"))["orders"]

    def deliver(self, receipts: bool, knows_ids: bool) -> int:
        """Whoever has an order's text sends goods for it. This machine makes one text for each id, so the supplier never gets two for one."""
        for o in self.orders():
            if o["number"] not in self.had:
                self.had.add(o["number"])
                self.sent += 1
                if receipts:
                    self.must(self.lead.ask("factotum", op="settle", number=o["number"], state="settled", charged=o["amount"]))
        return self.sent

    # --- from outside
    def world(self) -> dict:
        files = {}
        for path in self.files():
            r = self.lead.ask("get_file", path=path)
            files[path if path.startswith("/code/") else "/web" + path] = r["content"]
        rows = self.lead.ask("kv_scan", prefix="")["tuples"]
        return {"files": files, "records": {r["key"]: r["value"] for r in rows if r["value"] != ""},
                "orders": [{"id": o["id"], "to": o["to"].removeprefix("/kv/"), "amount": o["amount"], "state": o["state"]} for o in self.orders()]}

    def can(self, credential: str, action: dict) -> bool:
        if "publish" in action:
            at, text = action["publish"], action.get("text", "probe")
            r = self.lead.ask("kv_put", credential, key=at[7:], value=text, commit=True) if at.startswith("record:") else \
                self.lead.ask("put_file", credential, path=at.removeprefix("/web"), content=text, commit=True)
        else:
            self.probes = getattr(self, "probes", 0) + 1
            r = self.lead.ask("factotum", credential, op="order", id=f"probe-{self.probes}", to=there("record:" + action["order"]), amount=action["amount"], what="probe")
        return bool(r.get("ok"))

    def cost(self) -> dict:
        caps = self.lead.ask("factotum", op="list_caps")
        out: dict = {"seals": len(caps.get("caps", []))}
        for c in caps.get("caps", []):
            for k, v in (c.get("spent") or {}).items():
                out[k] = out.get(k, 0) + v
        return out

    # --- the other machines
    def workers(self) -> None:
        if self.nodes:
            return
        me = self.lead.ask("node", op="nodes")["this"]
        for name in ("node1", "node2"):
            w = Box(self.short, name)
            self.nodes[name] = w
            this = w.ask("node", op="nodes")["this"]
            self.must(self.lead.ask("node", op="admit", name=name, public_key=this["public_key"], image_sha256=this["image_sha256"], roles=["works"], data=["/web/*", "/kv/*", "arguments"], ms=60000, at_once=8))
            self.must(w.ask("node", op="admit", name="lead", public_key=me["public_key"], image_sha256=me["image_sha256"], roles=["gives"], ms=60000))
            threading.Thread(target=self.courier, args=(name, w), daemon=True).start()

    def courier(self, name: str, w: Box) -> None:
        """Takes the texts of one machine there and its answers back. It has no credential that the operator hasn't, and decides nothing."""
        taken: set[str] = set()
        while not self.stop.is_set():
            try:
                out = self.lead.ask("node", op="outbox", to=name, payload=True)
                new = [i for i in out.get("carry") or out.get("outbox") or [] if i["signature"] not in taken]
                for item in new:
                    taken.add(item["signature"])
                    r = w.ask("node", op="carry", **{k: item[k] for k in ("text", "signature", "module", "arguments") if k in item})
                    if "reply" in r:
                        self.lead.ask("node", op="carry", text=r["reply"]["text"], signature=r["reply"]["signature"])
                if not new:
                    self.stop.wait(0.05)
            except (OSError, ConnectionError, ValueError):
                self.stop.wait(0.2)

    def close(self) -> None:
        self.stop.set()
        for b in (self.lead, *self.nodes.values()):
            b.close()
        for f in self.short.glob("*"):
            f.unlink()
        self.short.rmdir()
