"""Machines that work together (wasm/nodes.bfc, kernel/nodes.bfc): one has the tasks and decides, two work for it.

No machine opens a connection. The courier here is this file: it carries signed texts from one machine to the other and may lose them, bring them late, twice, to the
wrong machine or changed. Nothing that it does may change more than whether an answer arrives.
"""
from __future__ import annotations

import base64
import hashlib
import json

import box
from cryptolib import ed25519_sign
from harness import check
from sim import verify_ed25519_openssl
from test_code import ALLOCATE, OWNER, Machine

SLOW = {"module": "slow", "open": [], "cases": [], "must": "!bf2 slow\nfn slow(I)->I ! (>= $ret 0):(band (fold (range 0 (clamp $0 0 100000)) 0 @thousand) 1023)\nfn thousand(I I)->I:(band (w+ $1 (fold (range 0 1000) $0 @step)) 1023)\nfn step(I I)->I:(band (w+ $0 $1) 1023)\n"}
DATA = ["/kv/stock/*", "/web/code/*", "arguments"]
COUNT: list = []


class Key:
    """A key that only this file has"""

    def __init__(self, name: str):
        self.seed = hashlib.sha256(name.encode()).digest()
        self.public = ed25519_sign(self.seed, b"")[0].hex()

    def sign(self, m: bytes) -> str:
        return ed25519_sign(self.seed, m)[1].hex()


def message(text: str) -> bytes:
    b = text.encode()
    return b"ADAMANT-NODE-v1\0" + len(b).to_bytes(4, "little") + b


class Net:
    """The authority and the machines that work for it"""

    def __init__(self, workers: int = 2, data=DATA, ms: int = 60000, at_once: int = 4, module: dict = ALLOCATE, source: str = box.GOOD):
        self.lead = Machine()
        self.lead.accept(module, source)
        self.names = [f"node{i + 1}" for i in range(workers)]
        self.nodes = {n: Machine() for n in self.names}
        self.me = self.lead.ask("node", op="nodes")["this"]
        for n, m in self.nodes.items():
            this = m.ask("node", op="nodes")["this"]
            r = self.lead.ask("node", op="admit", name=n, public_key=this["public_key"], image_sha256=this["image_sha256"], roles=["works"], data=data, ms=ms, at_once=at_once)
            check(r.get("ok") and n in [x["name"] for x in r["machines"]], f"{n} was not admitted: {r}")
            r = m.ask("node", op="admit", name="lead", public_key=self.me["public_key"], image_sha256=self.me["image_sha256"], roles=["gives"], ms=ms)
            check(r.get("ok"), f"the authority was not admitted at {n}: {r}")

    def place(self, *arguments, token: str = OWNER, module: str = "allocate", **more) -> dict:
        return self.lead.ask("node", token, op="place", module=module, arguments=list(arguments), **{"where": "away", "payload": True, **more})

    def carry(self, item: dict, to=None, wait: bool = True, **over) -> dict:
        """One text to its machine, or to `to`: what that says"""
        m = to or (self.lead if item["to"] == "lead" else self.nodes[item["to"]])
        return m.ask("node", wait=wait, op="carry", **{k: item[k] for k in ("text", "signature", "module", "arguments") if k in item}, **over)

    def round(self, item: dict) -> dict:
        """There and back: what the authority says to the answer"""
        r = self.carry(item)
        check(r.get("state") == "answered", f"no answer: {r}")
        return self.carry(r["reply"])

    def work(self, number: int, token: str = OWNER) -> dict:
        return self.lead.ask("node", token, op="work", number=number)

    def settle(self, number: int) -> dict:
        """The piece after the authority has looked at its answer"""
        for _ in range(200):
            w = self.work(number)
            if w.get("state") != "received":
                return w
            self.lead.sim.run_for(0.01)
        raise AssertionError(f"the answer is never looked at: {w}")


def test_n01_work_goes_out_and_comes_back():
    n = Net()
    lead = n.lead
    lead.ask("kv_put", key="stock/a", value="10", commit=True)
    r = n.place({"read": "/kv/stock/a"}, 4, 3)
    check(r["state"] == "given" and r["where"] in n.names and len(r["carry"]) == 1 and r["read"][0]["at"] == "/kv/stock/a" and r["changed_since"] == [], f"not placed: {r}")
    item, number = r["carry"][0], r["number"]
    said = json.loads(item["text"])
    check(verify_ed25519_openssl(bytes.fromhex(n.me["public_key"]), message(item["text"]), bytes.fromhex(item["signature"])), "OpenSSL does not accept the signature")
    check(said["arguments"] == hashlib.sha256(item["arguments"].encode()).hexdigest() == hashlib.sha256(b"[10,4,3]").hexdigest(), f"the text names other arguments: {said}")
    check(said["module"] == hashlib.sha256(base64.b64decode(item["module"])).hexdigest() == r["module_sha256"], "the text names another module")
    back = n.carry(item)
    check(back["state"] == "answered" and back["reply"]["to"] == "lead", f"no answer: {back}")
    answer = json.loads(back["reply"]["text"])
    check(answer["value"] == 4 and answer["number"] == number and answer["work"] == hashlib.sha256(item["text"].encode()).hexdigest(), f"the answer is about something else: {answer}")
    check(n.carry(back["reply"])["state"] in ("received", "done"), "the answer was not taken")
    w = n.settle(number)
    check(w["state"] == "done" and w["result"] == 4 and w["took_ms"] >= 1 and w["changed_since"] == [], f"no result: {w}")
    # the same question again is answered at once, and what it was read from can be told apart from what is there now
    again = n.place({"read": "/kv/stock/a"}, 4, 3)
    check(again.get("reused") and again["number"] == number and again["result"] == 4, f"worked out twice: {again}")
    lead.ask("kv_put", key="stock/a", value="9", commit=True)
    check(n.work(number)["changed_since"] == ["/kv/stock/a"], "a value rests on something that has changed, and nobody says so")
    new = n.place({"read": "/kv/stock/a"}, 4, 3)
    check(new["number"] != number and not new.get("reused"), "an answer about the old stock was taken for the new one")
    # all of this outlives a restart
    lead.reboot()
    check(n.work(number)["result"] == 4 and n.work(new["number"])["state"] == "given", "pieces of work are gone with a restart")
    check(n.round(new["carry"][0])["state"] in ("received", "done") and n.settle(new["number"])["result"] == 4, "an answer after a restart was not taken")
    machines = lead.ask("node", op="nodes")["machines"]
    check(sum(m["answers"] for m in machines) == 2 and all(m["public_key"] == n.nodes[m["name"]].ask("node", op="nodes")["this"]["public_key"] for m in machines), f"what is known of the machines: {machines}")


def test_n02_only_what_its_machine_signed_counts():
    n = Net()
    one, two = (n.nodes[x] for x in n.names)
    r = n.place(10, 4, 3, where="node1")
    item, number = r["carry"][0], r["number"]
    stranger = Key("stranger")

    def signed(text: dict, key=stranger) -> dict:
        t = json.dumps(text, separators=(",", ":"))
        return {"text": t, "signature": key.sign(message(t))}
    said = json.loads(item["text"])
    # work: nobody but the authority, whole, and only for the machine that it names
    check(n.carry({**item, **signed({**said, "from": stranger.public})}, one)["error"] == "not_admitted", "a stranger gave work")
    check(n.carry({**item, **signed(said)}, one)["error"] == "not_signed", "work with somebody else's signature")
    check(n.carry({**item, "text": item["text"].replace('"ms":2000', '"ms":9000')}, one)["error"] == "not_signed", "work that was changed on the way")
    check(n.carry(item, two)["error"] == "for_another_machine", "work for another machine")
    check(n.lead.ask("node", op="carry", text=item["text"], signature=item["signature"])["error"] == "not_admitted", "the authority works for itself")
    bad = {"module": base64.b64encode(b"BF" + bytes(99)).decode(), "arguments": "[10,9,3]"}
    check(n.carry({**item, **bad}, one)["expected"] == ["module", "arguments"], "another module and other arguments than the text names")
    check(n.carry({**item, "module": bad["module"]}, one)["expected"] == ["module"], "another module than the text names")
    # it has the true arguments now, and works with those, whatever comes along
    check(json.loads(n.carry({**item, "arguments": bad["arguments"]}, one)["reply"]["text"])["value"] == 4, "it has worked with other arguments than the text names")
    answer = n.carry(item)["reply"]
    text = json.loads(answer["text"])
    # answers: only from the machine that has the piece, about these bytes, and unchanged
    check(n.carry(signed({**text, "value": 3}), n.lead)["error"] == "not_signed", "an answer with somebody else's signature")
    check(n.carry({**answer, "text": answer["text"].replace('"value":4', '"value":3')})["error"] == "not_signed", "an answer that was changed on the way")
    r2 = n.place(9, 4, 3, where="node2")
    other = n.carry(r2["carry"][0])["reply"]
    check(n.carry(other, one)["error"] == "not_admitted", "an answer for the authority at another machine")
    check(n.work(number)["state"] == "given", "a refused text has changed the piece")
    check(n.carry(answer)["state"] in ("received", "done"), "the true answer does not count after the false ones")
    check(n.settle(number)["result"] == 4, "the true value is not there")
    # twice, and after it is done: nothing happens again
    left = [e["did"] for e in n.lead.ask("factotum", op="journal", limit=50).get("entries", [])]
    for _ in range(3):
        check(n.carry(answer)["state"] == "done", "a repeated answer is not recognised")
    check([e["did"] for e in n.lead.ask("factotum", op="journal", limit=50).get("entries", [])] == left, "a repeated answer was booked again")


def test_n03_a_wrong_value_with_a_good_signature():
    """An admitted machine that lies, or is broken: this file has its key. The authority looks at the value itself."""
    n = Net(workers=1)
    liar = Key("liar")
    r = n.lead.ask("node", op="admit", name="liar", public_key=liar.public, image_sha256=n.me["image_sha256"], roles=["works"], data=DATA)
    check(r.get("ok"), f"not admitted: {r}")

    def answer(item: dict, **more) -> dict:
        s = json.loads(item["text"])
        t = json.dumps({"adamant": "answer", "from": liar.public, "to": s["from"], "number": s["number"], "generation": s["generation"], "work": hashlib.sha256(item["text"].encode()).hexdigest(),
                        "image": s["image"], "ms": 1, "steps": 1, **more}, separators=(",", ":"))
        return n.lead.ask("node", op="carry", text=t, signature=liar.sign(message(t)))
    for value, code in ((5, "E_POSTCONDITION"), (-1, "E_POSTCONDITION"), ("4", ""), ([4], ""), (None, "")):
        r = n.place(10, 4, 3, where="liar")
        check(answer(r["carry"][0], value=value)["state"] in ("received", "failed"), "the answer was not looked at")
        w = n.settle(r["number"])
        check(w["state"] == "failed" and "result" not in w and w["why"]["stopped"] == "not_a_valid_value" and code in json.dumps(w["why"]), f"{value!r} counts: {w}")
    r = n.place(10, 4, 3, where="liar")
    item = r["carry"][0]
    for wrong in ({"image": "00" * 32}, {"work": "11" * 32}):
        check(answer(item, value=4, **wrong)["error"] == "about_something_else", f"an answer about {wrong} counts")
    check(answer(item, value=4, generation=0)["error"] == "nobody_waits_for_it", "an answer of another generation counts")
    check(answer(item, value=4, ms=10 ** 15)["state"] in ("received", "done") and n.settle(r["number"])["result"] == 4, "a good value of the same machine")
    # The promise allows less than was asked for: that is what the check can say and no more. It is written in the documentation.
    r = n.place(10, 4, 2, where="liar")
    check(answer(r["carry"][0], value=0)["state"] in ("received", "done") and n.settle(r["number"])["result"] == 0, "the check says more than the promise")


def test_n04_lost_late_and_given_out_again():
    n = Net()
    r = n.place(10, 4, 3, where="node1")
    number, first = r["number"], r["carry"][0]
    late = n.carry(first)["reply"]                                    # worked out, and the answer got lost
    again = n.place(10, 4, 3, where="node2", again=number)
    check(again["number"] == number and again["generation"] == r["generation"] + 1 and again["where"] == "node2", f"not given out again: {again}")
    check(n.carry(late)["error"] in ("not_its_piece", "nobody_waits_for_it"), "an answer of the generation before counts")
    check(n.round(again["carry"][0])["state"] in ("received", "done") and n.settle(number)["result"] == 4, "the second generation has no result")
    check(n.carry(late)["error"] in ("not_its_piece", "nobody_waits_for_it") and n.work(number)["result"] == 4, "a late answer has changed what is done")
    check(n.lead.ask("node", op="place", again=number)["error"] == "it_has_an_answer", "done and given out again")
    # over its time
    r = n.place(11, 4, 3, where="node1", ttl_s=1)
    n.nodes["node1"].sim.run_for(1.2)
    n.lead.sim.run_for(1.2)
    check(n.carry(r["carry"][0])["error"] == "too_late", "work that nobody waits for any more was done")
    check(n.work(r["number"])["state"] == "expired", f"it does not say that its time is over: {n.work(r['number'])}")
    again = n.place(where="node1", again=r["number"])
    check(again["generation"] == 2 and n.round(again["carry"][0])["state"] in ("received", "done"), f"an expired piece can't go out again: {again}")


def test_n05_a_partition():
    """The authority is cut off from one machine. That one may finish what it has; nothing new gets there, and the other one goes on."""
    n = Net(at_once=2)
    held = [n.place(10 + i, 4, 3, where="node1") for i in range(2)]
    check(n.place(30, 4, 3, where="node1")["error"] == "no_machine_can", "more pieces than the operator allows at a time")
    free = n.place(31, 4, 3)
    check(free["where"] == "node2", f"the machine that is full got it: {free}")
    check(n.round(free["carry"][0])["state"] in ("received", "done") and n.settle(free["number"])["result"] == 4, "the other machine does not go on")
    replies = [n.carry(r["carry"][0]) for r in held]                  # it works on without the authority
    n.nodes["node1"].reboot()
    check(n.carry(held[0]["carry"][0])["state"] == "answered", "it can't answer again after a restart")
    check(n.lead.ask("node", op="remove", name="node1").get("ok"), "the operator takes it out")
    for r, reply in zip(held, replies):
        check(n.carry(reply["reply"], n.lead)["error"] == "not_admitted", "a machine that was taken out still counts")
        check(n.work(r["number"])["state"] == "given", "its text has changed something")
    check(n.place(40, 4, 3, where="node1")["error"] == "no_such_machine", "it gets new work")
    moved = n.place(again=held[0]["number"])
    check(moved["where"] == "node2" and n.round(moved["carry"][0])["state"] in ("received", "done") and n.settle(held[0]["number"])["result"] == 4, f"its work can't go elsewhere: {moved}")


def test_n06_what_may_go_there():
    n = Net(workers=1, data=["/kv/stock/*", "/web/code/allocate.bf"])
    lead = n.lead
    for key, value in (("stock/a", "10"), ("secret/a", "11")):
        lead.ask("kv_put", key=key, value=value, commit=True)
    r = n.place({"read": "/kv/secret/a"}, 4, 3)
    check(r["error"] == "no_machine_can" and "may not go there" in r["observed"]["machines"]["node1"], f"a record went where it may not go: {r}")
    check("may not go there" in n.place({"read": "/kv/stock/a"}, 4, 3)["observed"]["machines"]["node1"], "values that an agent writes went where only records may go")
    check(lead.ask("node", op="outbox")["carry"] == [], "a refused piece is in the outbox")
    n = Net(workers=1)
    lead = n.lead
    lead.ask("kv_put", key="stock/a", value="10", commit=True)
    lead.ask("kv_put", key="stock/b", value="not a number", commit=True)
    # who may not read it can't send it either, and does not learn whether it is there
    seal = lead.seal(ns_mask=17, rights=33)                           # reads files, connects; no records
    r = lead.ask("node", seal, op="place", module="allocate", arguments=[{"read": "/kv/stock/a"}, 4, 3])
    check(r["error"] == "nothing_to_read", f"placed what it can't read: {r}")
    reader = lead.seal(ns_mask=19, rights=33)
    check(lead.ask("node", reader, op="place", module="allocate", arguments=[{"read": "/kv/stock/a"}, 4, 3], where="away").get("ok"), "a seal that reads it can't send it")
    r = n.place({"read": "/kv/stock/b"}, 4, 3)
    check(json.loads(r["carry"][0]["arguments"])[0] == "not a number", f"text of a record: {r}")
    check(n.round(r["carry"][0])["state"] == "failed" and n.work(r["number"])["why"]["code"], f"a type that does not fit: {n.work(r['number'])}")
    for seal, op in ((lead.seal(ns_mask=1, rights=1), "nodes"), (lead.seal(ns_mask=16, rights=1), "place"), (reader, "admit"), (reader, "remove")):
        r = lead.mcp("node", {"op": op, "name": "node1"}, seal)
        check(r.error, f"{op} without the right for it: {r}")


def test_n07_taken_back():
    n = Net(module=SLOW, source=SLOW["must"], workers=1, ms=60000)
    node = n.nodes["node1"]
    budget = {"steps": 100000, "writes": 60, "bytes": 100000}
    task = n.lead.ask("factotum", op="mint_cap", ns_mask=17, rights=33, budget=budget)
    seal = task["token"]

    def left() -> int:
        return n.lead.mcp("status", {}, seal).data["you"]["left"]["steps"]
    start = left()
    r = n.place(100000, module="slow", steps=100000000, ms=20000, token=seal)
    check(start - left() == 21000, f"a piece is not paid for in full before it goes: {start - left()}")
    item = r["carry"][0]
    check(n.carry(item, wait=False)["state"] == "working", "it does not start")
    back = n.lead.ask("node", seal, op="cancel", number=r["number"])
    check(back["state"] == "taken_back" and "module" not in back["carry"][0], f"not taken back: {back}")
    check(start - left() == 21000, "paid back before anybody knows what it took")
    off = n.carry(back["carry"][0])
    check(off["state"] == "answered", f"it does not stop: {off}")
    said = json.loads(off["reply"]["text"])
    check(said["refused"]["stopped"] == "taken_back", f"what it says: {said}")
    check(n.carry(item)["reply"]["text"].count("taken_back") == 1, "work that was taken back is done when its text comes late")
    check(n.carry(off["reply"])["state"] == "taken_back", "the authority does not take the reply")
    check(start - left() == said["ms"], f"what was not used did not come back: {start - left()} and {said['ms']}")
    for _ in range(2):
        n.carry(off["reply"])
    check(start - left() == said["ms"], "it came back more than once")
    # the machine is free again, at once
    r = n.place(1, module="slow", token=seal)
    check(n.round(r["carry"][0])["state"] in ("received", "done") and n.settle(r["number"])["state"] == "done", "the machine does not work any more")
    # the text that takes a piece back comes first
    r = n.place(2, module="slow", token=seal)
    n.carry(n.lead.ask("node", seal, op="cancel", number=r["number"])["carry"][0])
    check("taken_back" in n.carry(r["carry"][0])["reply"]["text"], "work that was taken back before it came is done")
    check(node.ask("status")["os"], "the machine is gone")


def test_n08_two_copies():
    n = Net()
    r = n.place(10, 4, 3, copies=2)
    check(len(r["carry"]) == 2 and {c["to"] for c in r["carry"]} == set(n.names), f"not two machines: {r}")
    a, b = r["carry"]
    slow = n.carry(b)
    check(n.round(a)["state"] in ("received", "done") and n.settle(a["number"])["result"] == 4, "the first answer does not count")
    check(n.work(b["number"])["state"] == "taken_back", "somebody still waits for the second one")
    check([c["number"] for c in n.lead.ask("node", op="outbox")["carry"]] == [b["number"]], "nothing tells the other machine to stop")
    check(n.carry(slow["reply"])["state"] == "taken_back", "what the second one did not use does not come back")
    check(n.lead.ask("node", op="outbox")["carry"] == [], "still something to carry")
    check(n.work(a["number"])["result"] == 4, "the second answer has changed the first")


def test_n09_limits_and_errors():
    n = Net(workers=1, at_once=32)
    lead = n.lead
    this = n.nodes["node1"].ask("node", op="nodes")["this"]
    good = {"op": "admit", "name": "x", "public_key": Key(f"{len(COUNT)}{COUNT.append(0)}").public, "image_sha256": this["image_sha256"], "roles": ["works"], "data": DATA}
    for wrong in ({"public_key": "zz"}, {"public_key": good["public_key"][:62]}, {"image_sha256": ""}, {"roles": []}, {"roles": ["owns"]}, {"data": []}, {"data": ["/etc/x"]}, {"ms": 0}, {"ms": 60001}, {"at_once": 33}, {"name": "A b"}):
        check(not lead.ask("node", **{**good, **wrong}).get("ok"), f"admitted with {wrong}")
    check(lead.ask("node", **{**good, "public_key": this["public_key"]})["error"] == "key_in_use", "one key under two names")
    check(lead.ask("node", **{**good, "public_key": n.me["public_key"]})["error"] == "key_in_use", "this machine as another one")
    r = lead.ask("node", **{**good, "name": "old", "image_sha256": "22" * 32})
    check("another image" in n.place(1, 1, 1, where="old")["observed"]["machines"]["old"], "work for a machine with another image")
    for i in range(14):
        check(lead.ask("node", **{**good, "name": f"m{i}", "public_key": Key(f"{len(COUNT)}{COUNT.append(0)}").public}).get("ok"), f"machine {i}")
    check(lead.ask("node", **{**good, "name": "last", "public_key": Key(f"{len(COUNT)}{COUNT.append(0)}").public})["error"] == "too_many_machines", "more than 16")
    for i in range(8):
        check(n.place(100 + i, 4, 3, where="node1").get("ok"), f"piece {i}")
    check(n.place(200, 4, 3, where="node1")["error"] == "too_much_out", "more than 8 of one task")
    for wrong in ({"arguments": "x"}, {"copies": 3}, {"ms": 60001}, {"ttl_s": 0}, {"module": "nothing"}, {"function": "nothing_like_it"}, {"where": "nowhere"}, {"again": 99999}, {"wrong": 1}):
        r = lead.ask("node", **{"op": "place", "module": "allocate", "arguments": [1, 1, 1], "where": "here", **wrong})
        check(not r.get("ok") or r.get("refused"), f"{wrong}: {r}")
    r = lead.ask("node", op="place", module="allocate", arguments=[10, 4, 3], where="here")
    check(r["where"] == "here" and r["result"] == 4, f"on this machine: {r}")
    check(lead.ask("node", op="place", module="allocate", arguments=[10, 4, 3])["where"] == "here", "the shortest way is this machine")
    check(lead.ask("node", op="work", number=5)["error"] == "no_such_piece" and len(lead.ask("node", op="work")["pieces"]) == 8, "the list of pieces")


def test_n10_a_power_cut_at_any_step():
    n = Net(workers=1)
    r = n.place(10, 4, 3, where="node1")
    n.lead.reboot()
    out = n.lead.ask("node", op="outbox", payload=True)["carry"]
    check(len(out) == 1 and out[0] == r["carry"][0] and n.lead.ask("node", op="nodes")["this"]["public_key"] == n.me["public_key"], "after a restart the authority does not know what is out, or says it differently")
    reply = n.carry(out[0])["reply"]
    n.nodes["node1"].reboot()
    check(n.carry(out[0])["reply"] == reply or json.loads(n.carry(out[0])["reply"]["text"])["value"] == 4, "the machine that works can't say it again")
    check(n.lead.ask("node", wait=False, op="carry", **{k: reply[k] for k in ("text", "signature")})["state"] in ("received", "done"), "not taken")
    n.lead.reboot()
    check(n.settle(r["number"])["result"] == 4, "an answer that was received is gone with a restart")
    n.lead.reboot()
    check(n.work(r["number"])["result"] == 4 and n.carry(reply)["state"] == "done", "what was done is gone with a restart")
