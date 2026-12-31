"""Messages between tasks, on one machine and between two (wasm/mail.bfc, kernel/nodes.bfc)."""
from __future__ import annotations

import json

from harness import check
from test_code import OWNER, Machine
from test_nodes import Key, Net, message


def seal(m: Machine, token: str = OWNER, **more) -> tuple[str, int]:
    r = m.ask("factotum", token, op="mint_cap", **{"ns_mask": 3, "rights": 3, "budget": {"writes": 200, "bytes": 1000000}, **more})
    check(r.get("ok"), f"no seal: {r}")
    return r["token"], r["id"]


def team(m: Machine, n: int = 2) -> tuple[str, list]:
    """A seal and n that were made from it"""
    lead, _ = seal(m, ns_mask=11, rights=67, budget={"seals": 40, "writes": 500, "bytes": 4000000})
    return lead, [seal(m, lead, budget={"writes": 40, "bytes": 100000}) for _ in range(n)]


def states(m: Machine, token: str) -> list:
    return [x["state"] for x in m.task("sent", token)["sent"]]


def test_o01_queued_received_applied():
    m = Machine()
    _, ((a, na), (b, nb)) = team(m)
    m.ask("kv_put", key="note/1", value="a finding", commit=True)
    r = m.task("send", a, to=nb, text="Look at the note", schema="hint/1", ref="/kv/note/1")
    check(r.get("ok") and [x["to"] for x in r["sent"]] == [nb] and r["sent"][0]["seq"] == 1, f"not sent: {r}")
    number = r["sent"][0]["number"]
    check(states(m, a) == ["queued"] and m.task("resume", b)["messages"] == 1, "a message that nobody has read is not shown as waiting")
    got = m.task("inbox", b)["messages"]
    check(len(got) == 1 and got[0]["from"] == na and got[0]["text"] == "Look at the note" and got[0]["schema"] == "hint/1" and got[0]["ref"]["at"] == "/kv/note/1" and len(got[0]["ref"]["sha256"]) == 64, f"what arrived: {got}")
    check(states(m, a) == ["received"], "a message that was read is not shown as received")
    m.reboot()
    check(states(m, a) == ["received"] and m.task("inbox", b)["messages"][0]["number"] == number, "a message is gone with a restart")
    check(m.task("ack", b, number=number)["state"] == "applied" and m.task("ack", b, number=number).get("ok"), "it can't be acknowledged, or not twice")
    check(states(m, a) == ["applied"] and m.task("inbox", b)["messages"] == [], "it still waits after ack")
    check(m.task("ack", a, number=number)["error"] == "no_such_message", "a sender acknowledges in place of the recipient")
    # an answer names what it is about
    r = m.task("send", b, to=na, text="Seen", about=number)
    check(m.task("inbox", a)["messages"][0]["about"] == number, "an answer does not say what it is about")


def test_o02_who_may_write_to_whom():
    m = Machine()
    lead, ((a, na), (b, nb)) = team(m)
    other, no = seal(m)
    for to in (no, na, 0, 9999, -1, "1", "x1", [-1], ["1"], [1.5], [[1]], {"a": 1}, True, None, 1.0, 10 ** 30, 2 ** 64 + 1, [2 ** 64 + 1]):
        r = m.task("send", a, to=to, text="hello")
        check(not r.get("ok") and m.task("inbox")["messages"] == [], f"{a} wrote to {to}: {r}")
    check(m.task("send", a, to=1, text="to the owner").get("ok") and m.task("inbox")["messages"][0]["from"] == na, "nobody can write to the owner")
    check(m.task("send", to=no, text="from the owner").get("ok") and m.task("inbox", other)["messages"][0]["from"] == 1, "the owner can't write")
    # one that can't be reached: nobody gets it
    check(m.task("send", a, to=[nb, no], text="both")["error"] == "no_such_recipient" and m.task("inbox", b)["messages"] == [], "a part of the recipients got a message that was refused")
    r = m.task("send", a, to=[nb, 1], text="both")
    check(len(r["sent"]) == 2 and len({x["number"] for x in r["sent"]}) == 1, f"to two at once: {r}")
    check(not m.task("send", a, to=[nb] * 9, text="many").get("ok") and not m.task("send", a, to=[], text="none").get("ok"), "nine recipients, or none")
    # a message gives no right, and holds no secret
    for text in (f"use {b}", "-----BEGIN PRIVATE KEY-----"):
        check(m.task("send", a, to=nb, text=text)["error"] == "secret_in_text", "a seal went into a message")
    narrow, nn = seal(m, lead, ns_mask=1, rights=1, budget={"writes": 9, "bytes": 9000})
    m.ask("kv_put", key="secret/1", value="x", commit=True)
    check(m.task("send", narrow, to=nb, text="see", ref="/kv/secret/1")["error"] == "nothing_to_read", "a message shows the digest of something that its sender can't read")
    # and the end of a task ends what waits for it
    check(m.ask("factotum", op="revoke_cap", principal=nb).get("ok"), "not revoked")
    check(m.task("send", a, to=nb, text="hello")["error"] == "no_such_recipient", "a message to a task that has ended")


def test_o03_order_repetition_and_credit():
    m = Machine()
    _, ((a, na), (b, nb)) = team(m)
    check(m.task("listen", b, **{"from": na}, credit=2)["credit"] == 2, "listen was refused")
    check(m.task("send", a, to=nb, text="1", seq=1).get("ok"), "the first")
    check(m.task("send", a, to=nb, text="1", seq=1)["error"] == "sent_already", "the same number twice")
    check(m.task("send", a, to=nb, text="3", seq=3)["error"] == "earlier_ones_first", "a number was left out")
    check(m.task("send", a, to=nb, text="2", seq=2).get("ok"), "the second")
    before = m.task("resume", a)["task"]["left"]
    check(m.task("send", a, to=nb, text="3")["error"] == "no_credit" and m.task("resume", a)["task"]["left"] == before, "more waits than the recipient allows, or a refusal costs something")
    got = m.task("inbox", b)["messages"]
    check([(x["seq"], x["text"]) for x in got] == [(1, "1"), (2, "2")], f"order: {got}")
    check(m.task("send", a, to=nb, text="3")["error"] == "no_credit", "reading alone made room")
    m.task("ack", b, number=got[0]["number"])
    check(m.task("send", a, to=nb, text="3")["sent"][0]["seq"] == 3, "ack made no room")
    check([x["seq"] for x in m.task("inbox", b, after=got[1]["number"])["messages"]] == [3], "after does not skip what was read")
    check(m.task("listen", b, **{"from": na}, credit=0).get("ok") and m.task("send", a, to=nb, text="4")["error"] == "no_credit", "credit 0 lets something in")
    m.reboot()
    check(m.task("send", a, to=nb, text="4")["error"] == "no_credit" and m.task("listen", b, **{"from": na}, credit=8)["last"] == 3, "numbers or credit are gone with a restart")
    check(m.task("send", a, to=nb, text="4")["sent"][0]["seq"] == 4, "it does not go on after a restart")


def test_o04_taken_back_and_out_of_time():
    m = Machine()
    _, ((a, na), (b, nb), (c, nc)) = team(m, 3)
    n = m.task("send", a, to=[nb, nc], text="stop")["sent"][0]["number"]
    m.task("inbox", b)
    r = m.task("recall", a, number=n)
    check((r["taken_back"], r["seen_already"]) == (1, 1), f"recall: {r}")
    check(m.task("inbox", c)["messages"] == [] and len(m.task("inbox", b)["messages"]) == 1, "the wrong one was taken back")
    check(m.task("recall", b, number=n)["error"] == "no_such_message", "somebody else takes it back")
    m.task("send", a, to=nc, text="soon over", ttl_s=2)
    m.sim.run_for(3)
    check(m.task("inbox", c)["messages"] == [] and states(m, a)[-1] == "expired", "a message outlives its time")
    # answers to answers end
    token, to, about, sent = a, nb, None, 0
    for i in range(12):
        r = m.task("send", token, to=to, text=f"{i}", **({"about": about} if about else {}))
        if not r.get("ok"):
            check(r["error"] == "too_many_answers", f"why not: {r}")
            break
        sent += 1
        about = r["sent"][0]["number"]
        token, to = (b, na) if token == a else (a, nb)
    check(sent == 9, f"{sent} messages of a talk that nobody started again")


def test_o05_paid_and_bounded():
    m = Machine()
    lead, ((a, na), (b, nb)) = team(m)
    left = m.task("resume", a)["task"]["left"]
    m.task("send", a, to=nb, text="x" * 1000)
    now = m.task("resume", a)["task"]["left"]
    check(left["writes"] - now["writes"] == 1 and 1000 <= left["bytes"] - now["bytes"] < 1100, f"what it costs: {left} {now}")
    poor, np = seal(m, lead, budget={"writes": 2, "bytes": 100})
    check(m.task("send", poor, to=nb, text="y" * 200).get("status") == 402 or m.task("send", poor, to=nb, text="y" * 200).get("error") == "budget", "a message that the budget does not cover")
    for bad in ({"to": nb}, {"to": nb, "text": "z" * 2049}, {"to": "x", "text": "t"}, {"to": nb, "text": "t", "ttl_s": 0}, {"text": "t"}, {"to": nb, "text": "t", "about": 4711}, {"to": nb, "text": "t", "about": "x"}):
        r = m.task("send", a, **bad)
        check(not r.get("ok"), f"accepted: {bad} {r}")
    # the machine keeps 128; those that nobody waits for make room
    full = 0
    for i in range(20):
        t, k = seal(m, lead, budget={"writes": 1, "bytes": 1000})
        for j in range(8):
            r = m.task("send", lead, to=k, text=f"{i} {j}")
            full += r.get("error") == "no_room"
    check(0 < full < 160 - 100, f"{full} of 160 refused")
    check(m.task("ack", b, number=m.task("inbox", b)["messages"][0]["number"]).get("ok") and m.task("send", lead, to=nb, text="room").get("ok"), "a finished one makes no room")


def far(n: Net, credit: int = 4) -> tuple:
    """A task at the authority and one at node1 that listens to it"""
    one = n.nodes["node1"]
    you, me = one.ask("node", op="nodes")["this"], n.me
    n.lead.ask("node", op="admit", name="node1", public_key=you["public_key"], image_sha256=you["image_sha256"], roles=["works", "talks"], data=["arguments"])
    one.ask("node", op="admit", name="lead", public_key=me["public_key"], image_sha256=me["image_sha256"], roles=["gives", "talks"])
    a, na = seal(n.lead, ns_mask=19, rights=35)
    b, nb = seal(one, ns_mask=19, rights=35)
    if credit:
        check(one.task("listen", b, **{"from": na}, machine="lead", credit=credit).get("ok"), "listen was refused")
    return one, a, na, b, nb


def out(m: Machine, token: str = OWNER) -> list:
    return m.ask("node", token, op="outbox")["carry"]


def test_o06_between_two_machines():
    n = Net(1)
    one, a, na, b, nb = far(n)
    r = n.lead.ask("node", a, op="send", to="node1", task=nb, text="from afar", schema="hint/1")
    check(r.get("ok") and r["sent"][0]["to"] == {"machine": "node1", "task": nb}, f"not sent: {r}")
    item = out(n.lead, a)[0]
    check(item["to"] == "node1" and json.loads(item["text"])["text"] == "from afar", f"what is to be carried: {item}")
    r = n.carry(item)
    check(r["state"] == "queued" and one.task("resume", b)["messages"] == 1, f"it did not arrive: {r}")
    check(n.lead.ask("node", op="carry", **{k: r["reply"][k] for k in ("text", "signature")})["state"] == "queued" and states(n.lead, a) == ["queued"], "the receipt")
    # carried twice, it is there once
    check(n.carry(item)["state"] == "queued" and len(one.task("inbox", b)["messages"]) == 1, "carried twice, there twice")
    got = one.task("inbox", b)["messages"][0]
    check(got["from"] == {"machine": "lead", "task": na} and got["seq"] == 1 and got["schema"] == "hint/1", f"what arrived: {got}")
    late = n.carry(item)["reply"]
    one.task("ack", b, number=got["number"])
    last = n.carry(item)["reply"]
    n.carry(last)
    check(states(n.lead, a) == ["applied"], "applied is not known")
    n.carry(late)
    check(states(n.lead, a) == ["applied"], "an older receipt takes it back")
    n.lead.reboot()
    one.reboot()
    check(states(n.lead, a) == ["applied"] and n.carry(item)["state"] == "applied", "forgotten with a restart")
    # and an answer back
    check(n.lead.task("listen", a, **{"from": nb}, machine="node1").get("ok"), "listen at the authority")
    check(one.ask("node", b, op="send", to="lead", task=na, text="and back", about=got["number"]).get("ok"), "no answer")
    back = out(one, b)[0]
    check(n.carry(back)["state"] == "queued" and n.lead.task("inbox", a)["messages"][0]["text"] == "and back", "the answer did not arrive")


def test_o07_a_message_that_should_not_arrive():
    n = Net(1)
    one, a, na, b, nb = far(n, credit=0)
    n.lead.ask("node", a, op="send", to="node1", task=nb, text="first")
    item = out(n.lead, a)[0]
    check(n.carry(item)["error"] == "not_listened_to", "a message to somebody who does not listen")
    one.task("listen", b, **{"from": na}, machine="lead", credit=2)
    said = json.loads(item["text"])
    for change in ({"text": "changed"}, {"task": 1}, {"sender": na + 1}, {"seq": 7}, {"until": said["until"] + 1000}):
        t = json.dumps({**said, **change}, separators=(",", ":"))
        check(n.carry({**item, "text": t})["error"] == "not_signed", f"changed on the way: {change}")
        k = Key("stranger")
        check(not n.carry({**item, "text": t, "signature": k.sign(message(t))}).get("ok"), "signed by somebody else")
    check(n.lead.ask("node", op="carry", text=item["text"], signature=item["signature"])["error"] == "not_admitted", "a message back to its own machine")
    check(one.task("inbox", b)["messages"] == [], "one of these arrived")
    # order and credit
    for i in ("second", "third"):
        n.lead.ask("node", a, op="send", to="node1", task=nb, text=i)
    items = sorted(out(n.lead, a), key=lambda x: json.loads(x["text"])["seq"])
    check(len(items) == 3 and n.carry(items[1])["error"] == "earlier_ones_first", "the second arrives before the first")
    check(n.carry(items[0]).get("ok") and n.carry(items[1]).get("ok") and n.carry(items[2])["error"] == "no_credit", "credit is not kept")
    for x in one.task("inbox", b)["messages"]:
        one.task("ack", b, number=x["number"])
    check(n.carry(items[2]).get("ok") and [x["seq"] for x in one.task("inbox", b)["messages"]] == [3], "the third does not arrive after ack")
    # the machine is not admitted any more
    one.ask("node", op="remove", name="lead")
    n.lead.ask("node", a, op="send", to="node1", task=nb, text="fourth")
    check(n.carry(out(n.lead, a)[-1])["error"] == "not_admitted", "a message of a machine that was removed")


def test_o08_a_gap_is_named():
    n = Net(1)
    one, a, na, b, nb = far(n)
    for i, ttl in (("one", 600), ("two", 2), ("three", 600)):
        n.lead.ask("node", a, op="send", to="node1", task=nb, text=i, ttl_s=ttl)
    first = [x for x in out(n.lead, a) if json.loads(x["text"])["seq"] == 1][0]
    late = [x for x in out(n.lead, a) if json.loads(x["text"])["seq"] == 2][0]
    check(n.carry(first).get("ok"), "the first")
    for m in (n.lead, one):
        m.sim.run_for(3)
    check(n.carry(late)["error"] in ("too_late", "expired"), f"its time is over: {n.carry(late)}")
    items = [json.loads(x["text"])["seq"] for x in out(n.lead, a)]
    check(2 not in items, "it is still to be carried")
    third = [x for x in out(n.lead, a) if json.loads(x["text"])["seq"] == 3][0]
    check(n.carry(third).get("ok"), "the third does not arrive, although the second never will")
    got = one.task("inbox", b)["messages"]
    check([(x["seq"], x.get("missing_before", 0)) for x in got] == [(1, 0), (3, 1)], f"nobody says that one is missing: {got}")
