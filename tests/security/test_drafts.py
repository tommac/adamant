"""Several agents on one machine: whose change is published, what a seal for one path reaches, and requests that say something
nobody understands. The policy is in kernel/capabilities.bfc and fs/merkle_cow.bfc, the bookkeeping in wasm/hal.bfc."""
import json
import random
import time

from harness import *
from policy import Policy
from test_authz_matrix import ALL_NS, ALL_RIGHTS, LIMITED, SPEC, answer, forge, part, prepare, word
from test_credentials import forget_failures

P = Policy()
RWC = READ | WRITE | COMMIT


# --- helpers
def two(ns: int = NS_WEB) -> tuple[Machine, str, str]:
    m = Machine()
    m.claim()
    return m, m.seal(ns, RWC), m.seal(ns, RWC)


def ok(r, what: str = ""):
    check(not r.error, f"{what}: {r}")
    return r.data


def put(m, token, path, content, **more):
    return ok(m.mcp("put_file", {"path": path, "content": content, **more}, token=token), f"put {path}")


def live(m, path) -> bytes | None:
    st, _, body = m.http("GET", path)
    return body if st == 200 else None


def drafts(m, token=None) -> list[tuple]:
    return sorted((f["path"], f["change"], f["principal"], f["conflict"]) for f in ok(m.mcp("list_files", {"source": "staged"}, token=token or m.token))["files"])


def disk_fails(m, on: bool) -> None:
    m.sim.nvme_io_fault = (lambda op, lba, n: 0x281 if op == 1 else 0) if on else None


def who(token: str) -> int:
    return int(token[20:28], 16)


# --- whose change is published
def test_d01_a_commit_publishes_only_the_callers_drafts():
    ways = {
        "mcp commit": lambda m, t: m.mcp("commit", token=t).status,
        "mcp flag put": lambda m, t: m.mcp("put_file", {"path": "/own2.txt", "content": "x", "commit": True}, token=t).status,
        "mcp flag kv": lambda m, t: m.mcp("kv_put", {"key": "own", "value": "x", "commit": True}, token=t).status,
        "rest commit": lambda m, t: m.http("POST", "/_adamant/commit", {}, token=t)[0],
        "rest commit without a body": lambda m, t: m.http("POST", "/_adamant/commit", token=t)[0],
        "acp commit": lambda m, t: m.acp(6, token=t)[0],
    }
    m, mine, other = two(NS_WEB | NS_KV)
    put(m, other, "/404.html", "the draft of another agent")
    put(m, other, "/other.txt", "the draft of another agent")
    ok(m.mcp("delete_file", {"path": "/index.html"}, token=other))
    theirs = drafts(m)
    page = live(m, "/index.html")
    for n, (name, way) in enumerate(ways.items()):
        put(m, mine, "/own.txt", f"{n}")
        check(way(m, mine) == 200, f"{name} was refused")
        check(live(m, "/own.txt") == f"{n}".encode(), f"{name}: the caller's draft was not published")
        check(live(m, "/other.txt") is None and live(m, "/index.html") == page and drafts(m) == theirs, f"{name} touched the drafts of another agent: {drafts(m)}")
    m.reboot()
    check(live(m, "/own.txt") == b"5" and live(m, "/other.txt") is None and live(m, "/index.html") == page, "after a restart")


def test_d01_a_draft_is_private_until_then():
    """Nobody is served a draft, its author reads it with source staged, others read it only by naming the author."""
    m, mine, other = two()
    blind = m.seal(ALL_NS & ~NS_WEB, READ)
    put(m, mine, "/index.html", "a draft")
    get = lambda t, **a: m.mcp("get_file", {"path": "/index.html", **a}, token=t)
    check(live(m, "/index.html") != b"a draft" and get(mine).data["content"] != "a draft", "the draft is served")
    check(get(mine, source="staged").data["content"] == "a draft" and get(other, source="staged").data["content"] != "a draft", "whose draft is it?")
    check(get(other, source="staged", principal=who(mine)).data["content"] == "a draft", "a reader of /web may look at the work of another agent")
    check(get(other, source="staged", principal=who(other)).status == 404 and get(other, source="live", principal=who(mine)).status == 400, "a draft that is none")
    check(get(blind, source="staged", principal=who(mine)).status == 404 and m.mcp("list_files", {"source": "staged"}, token=blind).status == 404, "without /web")
    for token, want in ((mine, b"a draft"), (other, live(m, "/index.html"))):
        st, _, body = m.http("GET", "/_adamant/site/index.html", token=token)
        check(st == 200 and body == want, f"REST: {st} {body[:60]!r}")
    # A rollback concerns the caller alone
    check(ok(m.mcp("rollback", token=other))["dropped"] == 0 and drafts(m) == [("/index.html", "edit", who(mine), False)], "a rollback of another agent")
    check(ok(m.mcp("rollback", {"path": "/index.html"}, token=mine))["dropped"] == 1 and drafts(m) == [], "rollback of one path")
    check(m.mcp("rollback", {"path": "/index.html"}, token=mine).status == 404, "rollback of a draft that is not there")


def test_d02_a_commit_never_overwrites_a_change_its_author_has_not_seen():
    """Every pair of (what my draft does) x (what somebody publishes meanwhile), against the rule in plain words."""
    def do(m, t, what, text):
        return m.mcp("delete_file", {"path": "/f.txt"}, token=t) if what == "delete" else m.mcp("put_file", {"path": "/f.txt", "content": text}, token=t)
    bad = []
    m, mine, other = two()
    for exists in (True, False):
        for my in ("write", "delete"):
            for their in ("write", "same", "delete", "nothing", "again"):
                if not exists and "delete" in (my, their):
                    continue
                ok(m.mcp("rollback", token=mine))
                if exists:
                    put(m, m.token, "/f.txt", "before", commit=True)
                elif live(m, "/f.txt") is not None:
                    ok(m.mcp("delete_file", {"path": "/f.txt", "commit": True}, token=m.token))
                put(m, mine, "/beside.txt", f"{exists} {my} {their}")
                ok(do(m, mine, my, "mine"))
                if their in ("write", "same", "again"):
                    ok(do(m, other, "write", {"write": "theirs", "same": "mine", "again": "before"}[their]))
                elif their == "delete":
                    ok(do(m, other, "delete", ""))
                ok(m.mcp("commit", token=other))
                now = live(m, "/f.txt")
                wanted = None if my == "delete" else b"mine"
                conflict = now != (b"before" if exists else None) and now != wanted
                check(drafts(m, mine)[1][3] == conflict, f"list_files says {drafts(m, mine)}, exists={exists} {my} {their}")
                r = m.mcp("commit", token=mine)
                if conflict:
                    good = r.status == 409 and r.data["path"] == "/f.txt" and live(m, "/f.txt") == now and live(m, "/beside.txt") != f"{exists} {my} {their}".encode() and len(drafts(m)) == 2
                else:
                    good = r.status == 200 and live(m, "/f.txt") == wanted and live(m, "/beside.txt") == f"{exists} {my} {their}".encode() and not drafts(m)
                if not good:
                    bad.append(f"exists={exists} I {my}, they {their}: {r.status} {r.data}, now {live(m, '/f.txt')!r}")
    check(not bad, "\n".join(bad))


def test_d02_a_conflict_is_resolved_by_reading():
    m, mine, other = two()
    put(m, mine, "/f.txt", "mine")
    put(m, other, "/f.txt", "theirs", commit=True)
    check(m.mcp("commit", token=mine).status == 409, "the conflict")
    check(m.mcp("put_file", {"path": "/f.txt", "content": "mine again"}, token=mine).status == 200 and m.mcp("commit", token=mine).status == 409, "writing again without reading is no answer")
    seen = m.mcp("get_file", {"path": "/f.txt"}, token=mine).data
    check(seen["content"] == "theirs", "the live file")
    put(m, mine, "/f.txt", "theirs and mine", if_etag=seen["etag"])
    ok(m.mcp("commit", token=mine))
    check(live(m, "/f.txt") == b"theirs and mine", "the merged file")
    # The caller's own chain of drafts: the ETag of the draft is fine too, one that nobody ever had is not
    first = put(m, mine, "/f.txt", "1")["etag"]
    second = put(m, mine, "/f.txt", "2", if_etag=first)["etag"]
    before = m.digest()
    for etag, st in ((first, 409), ("0" * 16, 409), (second.upper(), 400 if second.upper() != second else 200), (second[:15], 400), ("", 400), (7, 400), (None, 400)):
        for tool, more in (("put_file", {"content": "3"}), ("delete_file", {}), ("edit_file", {"old": "2", "new": "3"})):
            if st != 200:
                r = m.mcp(tool, {"path": "/f.txt", "if_etag": etag, **more}, token=mine)
                check(r.error and r.status == st, f"{tool} with if_etag {etag!r}: {r}")
    check(m.digest() == before, "a refused write left something")
    check(m.mcp("put_file", {"path": "/new.txt", "content": "x", "if_etag": first}, token=mine).status == 409, "if_etag for a file that does not exist")


def test_d03_a_commit_that_fails_keeps_every_draft():
    m, mine, other = two()
    put(m, mine, "/a.txt", "a")
    put(m, other, "/b.txt", "b")
    ok(m.mcp("delete_file", {"path": "/docs/index.html"}, token=mine))
    before, gone = m.digest(), live(m, "/docs/index.html")
    disk_fails(m, True)
    check(m.mcp("commit", token=mine).status == 507 and m.mcp("put_file", {"path": "/c.txt", "content": "c", "commit": True}, token=other).status == 507, "a commit without a disk")
    ok(m.mcp("rollback", {"path": "/c.txt"}, token=other))
    check(m.digest() == before and live(m, "/docs/index.html") == gone and live(m, "/a.txt") is None, "the failed commit left something behind")
    disk_fails(m, False)
    check(ok(m.mcp("commit", token=mine))["published"] == 2 and live(m, "/a.txt") == b"a" and live(m, "/docs/index.html") != gone, "the same commit with a disk")
    check(drafts(m) == [("/b.txt", "add", who(other), False)], f"{drafts(m)}")


def test_d04_one_agent_cannot_take_the_room_of_the_others():
    m, mine, other = two()
    for n in range(64):
        put(m, mine, f"/{n}.txt", "x")
    r = m.mcp("put_file", {"path": "/65.txt", "content": "x"}, token=mine)
    check(r.status == 507 and m.mcp("put_file", {"path": "/63.txt", "content": "y"}, token=mine).status == 200, f"the 65th draft: {r}")
    for n in range(8):
        put(m, other, f"/o{n}.txt", "x")
    ok(m.mcp("rollback", token=mine))
    st = []
    for n in range(4):                                                   # 1 MiB each, more than one request may carry
        put(m, mine, f"/big{n}.txt", "a" * 1024)
        st.append(m.mcp("edit_file", {"path": f"/big{n}.txt", "old": "a", "new": "b" * 1020, "all": True}, token=mine).status)
    check(st == [200, 200, 200, 507], f"four files of 1020 KiB: {st}")
    check(m.mcp("edit_file", {"path": "/big1.txt", "old": "b" * 1020, "new": "c" * 1020, "all": True}, token=mine).status == 200, "replacing one of them")
    put(m, other, "/room.txt", "still room")


def test_d04_a_volume_without_room_publishes_nothing():
    """128 files fit into a volume. A commit that needs one more is refused whole."""
    m, mine, other = two()
    have = len(ok(m.mcp("list_files", token=m.token))["files"])
    for n in range(129 - have):
        put(m, m.token, f"/n{n}.txt", str(n))
    before = m.digest()
    r = m.mcp("commit", token=m.token)
    check(r.status == 507 and m.digest() == before, f"129 files: {r}")
    ok(m.mcp("delete_file", {"path": "/404.html"}, token=m.token))       # a removal in the same commit makes room
    check(ok(m.mcp("commit", token=m.token))["published"] == 130 - have and live(m, "/n0.txt") == b"0", "128 files")
    check(m.mcp("put_file", {"path": "/x.txt", "content": "x", "commit": True}, token=mine).status == 507 and live(m, "/x.txt") is None, "the 129th file of another agent")


def test_d05_only_who_may_administer_the_site_decides_about_the_drafts_of_others():
    m, mine, other = two(NS_WEB | NS_KV)
    keeper = m.seal(NS_WEB | NS_KV, RWC | ADMIN)
    half = m.seal(NS_WEB, RWC | ADMIN)
    put(m, other, "/a.txt", "a")
    put(m, other, "/b.txt", "b")
    before = m.digest()
    for args in ({"principal": who(other)}, {"principal": who(other), "path": "/a.txt"}):
        check(m.mcp("rollback", args, token=mine).status == 403, f"rollback {args}")
        check(m.http("POST", "/_adamant/rollback", args, token=mine)[0] == 403, f"REST rollback {args}")
    check(m.mcp("commit", {"principal": who(other)}, token=mine).status == 403 and m.http("POST", "/_adamant/commit", {"principal": who(other)}, token=mine)[0] == 403, "commit")
    check(m.mcp("commit", {"principal": who(other)}, token=half).status == 404 and m.mcp("rollback", {"principal": who(other)}, token=half).status == 404, "their drafts may be records too, which this seal does not reach")
    for args in ({"principal": "16"}, {"principal": -1}, {"principal": True}, {"principal": 1.5}):
        check(m.mcp("commit", args, token=keeper).status == 400 and m.mcp("rollback", args, token=keeper).status == 400, f"{args}")
    check(m.digest() == before, "a refused request changed something")
    check(ok(m.mcp("rollback", {"principal": who(other), "path": "/a.txt"}, token=keeper))["dropped"] == 1, "the keeper drops one")
    check(ok(m.mcp("commit", {"principal": who(other)}, token=keeper))["published"] == 1 and live(m, "/b.txt") == b"b" and live(m, "/a.txt") is None, "and publishes the other")
    last = ok(m.mcp("audit_logs", token=m.token))["entries"][-1]
    check(last["principal"] == who(keeper), f"recorded as {last}")


def test_d06_a_restart_does_not_drop_the_work_of_others_silently():
    for commit in (False, True):
        m, mine, other = two(NS_WEB | NS_SYS)
        power = m.seal(NS_SYS | NS_WEB | NS_KV, UPGRADE | COMMIT)
        put(m, other, "/b.txt", "b")
        for token in (power, m.token):
            for name, r in (("mcp", m.mcp("system_power", {"action": "reboot", "commit": commit}, token=token).status),
                            ("rest", m.http("POST", "/_adamant/power", {"action": "reboot", "commit": commit}, token=token)[0])):
                check(r == 409, f"{name}, commit={commit}: {r}")
        check(m.mcp("system_power", {"action": "reboot", "commit": commit, "discard_drafts": True}, token=power).status == 403, "without ADMIN on /web and /kv")
        check(m.mcp("system_power", {"action": "reboot", "discard_drafts": 1}, token=m.token).status == 400, "discard_drafts is true or false")
        m.sim.step_os(2_000_000)
        check(not m.sim.psci_calls and len(drafts(m)) == 1, "it went down, or the draft is gone")
        put(m, m.token, "/own.txt", "own")
        ok(m.mcp("system_power", {"action": "reboot", "commit": commit, "discard_drafts": True}, token=m.token))
        m.sim.step_os(2_000_000)
        check(bool(m.sim.psci_calls), "it did not go down")
        m.reboot()
        check(live(m, "/own.txt") == (b"own" if commit else None) and live(m, "/b.txt") is None and drafts(m) == [], f"commit={commit}: after the restart")


def test_d06_snapshots_leave_drafts_alone_and_say_so():
    m, mine, other = two()
    put(m, m.token, "/index.html", "one", commit=True)
    put(m, mine, "/index.html", "a draft")
    put(m, m.token, "/x.txt", "of the owner")
    check(ok(m.mcp("snapshot_create", token=m.token))["slot"] == 0 and live(m, "/index.html") == b"one" and live(m, "/x.txt") is None, "a snapshot published drafts")
    walk = lambda p: m.mcp("ns_walk", {"path": p}, token=m.token)
    check(walk("/dump/0/web/index.html").data["content"] == "one" and walk("/dump/0/web/x.txt").status == 404, "a draft is in the snapshot")
    put(m, other, "/index.html", "two", commit=True)
    check([d[3] for d in drafts(m)] == [True, False], "somebody else published another version")
    before = [d[:3] for d in drafts(m)]
    r = ok(m.mcp("snapshot_restore", {"slot": 0}, token=m.token))
    check(r["your_drafts"] == 1 and [d[:3] for d in drafts(m)] == before and live(m, "/index.html") == b"one", f"{r}")
    check([d[3] for d in drafts(m)] == [False, False], "the file is again what the draft was made from")
    ok(m.mcp("commit", token=mine))
    check(live(m, "/index.html") == b"a draft" and live(m, "/x.txt") is None, "each publishes its own")
    ok(m.mcp("rollback", token=m.token))
    check(ok(m.mcp("snapshot_restore", {"slot": 0}, token=m.token))["your_drafts"] == 0 and live(m, "/index.html") == b"one", "without drafts")


def test_d07_replacing_text_is_what_python_does():
    m = Machine()
    m.claim()
    rng = random.Random(7)
    bad = []
    for n in range(160):
        alphabet = rng.choice(["ab", "abc", "a\n", "aé€😀", 'a"\\/'])
        rand = lambda lo, hi: "".join(rng.choice(alphabet) for _ in range(rng.randint(lo, hi)))
        text, old, new, every = rand(0, 40), rand(1, rng.choice([1, 2, 3, 12, 60])), rand(0, 9), rng.random() < 0.5
        put(m, m.token, "/t.txt", text)
        before, count = m.digest(), text.count(old)
        r = m.mcp("edit_file", {"path": "/t.txt", "old": old, "new": new, "all": every}, token=m.token)
        now = m.mcp("get_file", {"path": "/t.txt", "source": "staged"}, token=m.token).data["content"]
        if count == 1 or (count and every):
            good = r.status == 200 and now == text.replace(old, new) and r.data["replaced"] == count and r.data["bytes"] == len(now.encode())
        else:
            good = r.status == 409 and now == text and m.digest() == before and r.data["error"] == ("old_text_not_unique" if count else "old_text_not_found") and r.data.get("places", 0) == count
        if not good:
            bad.append(f"{text!r} {old!r} -> {new!r} all={every}: {r.data}, now {now!r}")
    check(not bad, f"{len(bad)} differences:\n" + "\n".join(bad[:10]))
    for args, st in (({"old": "", "new": "x"}, 400), ({"old": "x"}, 400), ({"new": "x"}, 400), ({"old": "x", "new": 1}, 400), ({"old": "x", "new": "y", "all": "yes"}, 400)):
        check(m.mcp("edit_file", {"path": "/t.txt", **args}, token=m.token).status == st, f"{args}")
    check(m.mcp("edit_file", {"path": "/none.txt", "old": "x", "new": "y"}, token=m.token).status == 404, "a file that is not there")


def test_d07_an_edit_cannot_grow_past_a_file():
    m = Machine()
    m.claim()
    check(m.http("PUT", "/_adamant/site/grow.txt", b"a" * 50000, token=m.token)[0] == 201, "a file of 50000 times a")
    before = m.digest()
    r = m.mcp("edit_file", {"path": "/grow.txt", "old": "a", "new": "b" * 90000, "all": True}, token=m.token)
    check(r.error and r.status == 413 and m.digest() == before, f"4.5 GB: {r}")
    ok(m.mcp("edit_file", {"path": "/grow.txt", "old": "a", "new": "b" * 60, "all": True, "commit": True}, token=m.token))
    check(live(m, "/grow.txt") == b"b" * 3_000_000, "3 MB")


def test_d07_no_text_makes_the_search_slow():
    """A text that almost matches everywhere: byte by byte that is 3 MB times 90 KB, minutes in which nobody is served."""
    m = Machine()
    m.claim()
    check(m.http("PUT", "/_adamant/site/a.txt", b"a" * 50000, token=m.token)[0] == 201, "a file of 50000 times a")
    ok(m.mcp("edit_file", {"path": "/a.txt", "old": "a", "new": "a" * 60, "all": True, "commit": True}, token=m.token))
    for old, st, error in (("a" * 89_999 + "b", 409, "old_text_not_found"), ("b" + "a" * 89_999, 409, "old_text_not_found"), ("a" * 45_000 + "b" + "a" * 44_999, 409, "old_text_not_found"),
                           ("a" * 90_000, 409, "old_text_not_unique")):
        began = time.monotonic()
        r = m.mcp("edit_file", {"path": "/a.txt", "old": old, "new": "x"}, token=m.token)
        check(r.status == st and r.data["error"] == error and time.monotonic() - began < 60, f"{old[:3]}...{old[-3:]}: {time.monotonic() - began:.0f} s, {r}")
    check(r.data["places"] == 33, f"{r}")
    check(ok(m.mcp("search", {"text": "a" * 127 + "b"}, token=m.token))["count"] == 0, "the same for a search")
    r = ok(m.mcp("search", {"text": "a" * 128, "prefix": "/a"}, token=m.token))
    check([(x["path"], x["line"], len(x["text"])) for x in r["matches"]] == [("/a.txt", 1, 200)], f"one line of 3 MB: {r}")


# --- finding text
def found(files: dict, text: str, prefix: str = "") -> tuple[list, bool]:
    """What a search has to answer, in Python: every line in which the text starts, 200 bytes of it at most, 100 lines."""
    out = []
    for path, content in files.items():
        raw, want, at, done = content.encode(), text.encode(), 0, 0
        if not path.startswith(prefix) or any(b < 32 and b not in b"\t\n\r" for b in raw):
            continue
        while (at := raw.find(want, done)) >= 0:
            start, end = raw.rfind(b"\n", 0, at) + 1, raw.find(b"\n", at)
            end = done = len(raw) if end < 0 else end
            done += 1
            if end - start > 200:
                start = max(start, at - 60)
                while raw[start] & 0xC0 == 0x80:
                    start += 1
                if end > start + 200:
                    end = start + 200
                    while raw[end] & 0xC0 == 0x80:
                        end -= 1
            out.append((path, raw.count(b"\n", 0, at) + 1, raw[start:end].decode()))
    return out[:100], len(out) > 100


def test_s01_a_search_finds_what_python_finds():
    m = prepare()
    ok(m.mcp("rollback", token=m.token))
    for f in ok(m.mcp("list_files", token=m.token))["files"]:
        ok(m.mcp("delete_file", {"path": f["path"]}, token=m.token))
    ok(m.mcp("commit", token=m.token))
    rng = random.Random(11)
    bad = []
    for n in range(60):
        alphabet = rng.choice(["ab\n", "abc \n", "aé€😀\n", 'a"\\/\n\r\t', "aab"])
        rand = lambda lo, hi: "".join(rng.choice(alphabet) for _ in range(rng.randint(lo, hi)))
        files = {f"/{rng.choice(['x', 'y', 'docs/'])}{n}-{i}.txt": rand(0, rng.choice([5, 60, 900])) for i in range(4)}
        if n % 5 == 0:
            files[f"/x{n}.bin"] = "ab\0ab a\n"
        for path, content in files.items():
            check(m.http("PUT", "/_adamant/site" + path, content.encode(), token=m.token)[0] == 201, f"PUT {path}")
        text, prefix = rand(1, rng.choice([1, 2, 4, 30])), rng.choice(["", "", "/x", "/docs/", "/none", f"/y{n}-1.txt"])
        for source in ("staged", "live"):
            r = m.mcp("search", {"text": text, "source": source, **({"prefix": prefix} if prefix or n % 2 else {})}, token=m.token)
            now = {f["path"]: files[f["path"]] for f in ok(m.mcp("list_files", {"source": source}, token=m.token))["files"]}
            want, more = found(now, text, prefix) if source == "staged" else ([], False)
            got = [(x["path"], x["line"], x["text"]) for x in r.data["matches"]]
            if r.error or got != want or r.data["more"] != more or r.data["count"] != len(want) or r.data["source"] != source:
                bad.append(f"{text!r} in {now} {prefix!r}: {got}, {r.data['more']}, not {want}, {more}")
        if n % 3 == 0:                      # the same files, published
            ok(m.mcp("commit", token=m.token))
            r = ok(m.mcp("search", {"text": text, "prefix": prefix}, token=m.token))
            if [(x["path"], x["line"], x["text"]) for x in r["matches"]] != found(files, text, prefix)[0]:
                bad.append(f"live {text!r}: {r}")
            for path in files:
                ok(m.mcp("delete_file", {"path": path}, token=m.token))
            ok(m.mcp("commit", token=m.token))
        else:
            ok(m.mcp("rollback", token=m.token))
    check(not bad, f"{len(bad)} differences:\n" + "\n".join(b[:600] for b in bad[:5]))
    for args, st in (({}, 400), ({"text": ""}, 400), ({"text": 1}, 400), ({"text": "x" * 129}, 400), ({"text": "é" * 65}, 400), ({"text": "a", "source": "both"}, 400), ({"text": "a", "prefix": 1}, 400),
                     ({"text": "a", "prefix": "/" * 200}, 400)):
        check(m.mcp("search", args, token=m.token).status == st, f"{str(args)[:60]}")
    check(ok(m.mcp("search", {"text": "é" * 64}, token=m.token))["count"] == 0, "128 bytes")


def test_s02_a_search_shows_what_its_caller_may_read():
    """The published files, or the caller's own view of them; never a draft of somebody else, never what is outside the path."""
    m, mine, other = two()
    put(m, m.token, "/area/a.txt", "one word\nanother word", commit=True)
    put(m, m.token, "/b.txt", "a word", commit=True)
    put(m, mine, "/b.txt", "my word\nand a second word")
    put(m, mine, "/new.txt", "a new word")
    ok(m.mcp("delete_file", {"path": "/area/a.txt"}, token=mine))
    put(m, other, "/secret.txt", "a secret word")
    hits = lambda t, **a: sorted((x["path"], x["line"]) for x in ok(m.mcp("search", {"text": "word", **a}, token=t))["matches"])
    published = [("/area/a.txt", 1), ("/area/a.txt", 2), ("/b.txt", 1)]
    for t in (m.token, mine, other):
        check(hits(t) == published, f"live: {hits(t)}")
    check(hits(mine, source="staged") == [("/b.txt", 1), ("/b.txt", 2), ("/new.txt", 1)], f"{hits(mine, source='staged')}")
    check(hits(other, source="staged") == published + [("/secret.txt", 1)] and hits(m.token, source="staged") == published, "whose drafts are these?")
    for path, names in (("/web/area/", published[:2]), ("/web/b.txt", published[2:]), ("/web/*", published), ("/web/none", [])):
        cap = limited(m, path, READ)
        check(hits(cap) == names and hits(cap, source="staged") == names and hits(cap, prefix="/b") == [n for n in names if n[0] == "/b.txt"], f"{path}: {hits(cap)}")
    for ns, rights, st in ((NS_KV, ALL_RIGHTS, 404), (NS_WEB, ALL_RIGHTS & ~READ, 403), (NS_WEB, READ, 200)):
        r = m.mcp("search", {"text": "word"}, token=forge(m, word(rights, ns)))
        check((200 if not r.error else r.status) == st, f"rights {rights} on {ns}: {r}")
    check(m.mcp("search", {"text": "word"}).status == 401, "nobody")


# --- whose record is not durable yet
def test_k01_an_uncommitted_record_names_its_author():
    """Since records are drafts of their authors, everybody is told whose they are, and the values only to the author."""
    m, mine, other = two(NS_WEB | NS_KV)
    author = lambda k, t: ok(m.mcp("kv_get", {"key": k}, token=t)).get("uncommitted_by")
    drafts = lambda t=None: sorted((r["key"], r["uncommitted_by"]) for r in ok(m.mcp("kv_scan", {"source": "staged"}, token=t or m.token))["tuples"])
    write = lambda k, t, v="1", **a: ok(m.mcp("kv_put", {"key": k, "value": v, **a}, token=t))
    check(drafts() == [], f"after a start: {drafts()}")
    write("a", mine), write("b", other), write("c", m.token)
    check(m.http("PUT", "/_adamant/kv/d", b"1", token=other)[0] == 201 and m.acp(3, arg0=1, payload=b"e1", token=mine)[0] in (200, 201), "REST and ACP")
    want = {"a": who(mine), "b": who(other), "c": 1, "d": who(other), "e": who(mine)}
    check(drafts() == drafts(mine) == drafts(other) == sorted(want.items()), f"{drafts()}")
    check(all(author(k, {who(mine): mine, who(other): other, 1: m.token}[n]) == n for k, n in want.items()), "the author itself")
    check(json.loads(m.http("GET", "/_adamant/kv/b", token=other)[2])["uncommitted_by"] == who(other), "over REST")
    write("a", other, "2")
    both = sorted([*want.items(), ("a", who(other))])
    check(drafts() == both and author("a", other) == who(other) and author("a", mine) == who(mine), "two authors of one key")
    check(m.mcp("kv_put", {"key": "a", "value": "3", "cas_mode": 1, "expected_version": 77}, token=mine).status == 409 and drafts() == both, "a refused write")
    disk_fails(m, True)
    check(m.mcp("commit", token=mine).error and drafts() == both, "a commit that failed")
    disk_fails(m, False)
    put(m, mine, "/x.txt", "x"), put(m, mine, "/404.html", "x"), put(m, other, "/y.txt", "y")
    ok(m.mcp("delete_file", {"path": "/index.html"}, token=mine))
    r = ok(m.mcp("commit", token=mine))
    check(r["published"] == 3 and sorted(r["files"]) == ["/404.html", "/index.html", "/x.txt"] and {x["key"]: x["principal"] for x in r["records"]} == {"a": who(mine), "e": who(mine)}, f"{r}")
    check(drafts() == [("a", who(other)), ("b", who(other)), ("c", 1), ("d", who(other))] and author("a", mine) is None and author("e", m.token) is None, f"committed: {drafts()}")
    r = ok(m.mcp("commit", token=mine))
    check(r["published"] == 0 and r["files"] == [] and r["records"] == [], f"nothing to commit: {r}")
    # what is not in a snapshot still names its author, and what is in it has none
    write("a", mine, "4")
    r = ok(m.mcp("snapshot_create", token=m.token))
    check(r.get("records", []) == [] and "files" not in r and author("a", mine) == who(mine) and author("a", m.token) is None, f"{r}")


def test_k01_a_record_is_a_draft_until_its_author_commits():
    """One agent never sees or publishes what another one has half finished, whichever way it was written."""
    m, mine, other = two(NS_WEB | NS_KV)
    get = lambda k, t: ok(m.mcp("kv_get", {"key": k}, token=t))
    seen = lambda k, t: (lambda d: (d["value"], d.get("uncommitted_by")) if d["found"] else None)(get(k, t))
    scan = lambda t, **a: {r["key"]: r.get("uncommitted_by") for r in ok(m.mcp("kv_scan", a, token=t))["tuples"]}
    write = lambda k, t, v="1", **a: ok(m.mcp("kv_put", {"key": k, "value": v, **a}, token=t))
    old = scan(m.token)
    check(set(old.values()) <= {None}, f"after a start: {old}")
    write("a", mine), write("b", other), write("c", m.token)
    check(m.http("PUT", "/_adamant/kv/d", b"1", token=other)[0] == 201 and m.acp(3, arg0=1, payload=b"e1", token=mine)[0] in (200, 201), "REST and ACP")
    want = {"a": who(mine), "b": who(other), "c": 1, "d": who(other), "e": who(mine)}
    check(scan(m.token, source="staged") == want == scan(mine, source="staged"), "everybody sees that there are drafts, and whose")
    for token in (mine, other, m.token):
        n = who(token) if token != m.token else 1
        own = {k: v for k, v in want.items() if v == n}
        check(scan(token) == {**old, **own} and all((seen(k, token) is not None) == (k in own) for k in want), f"{n} sees {scan(token)}")
        check(all((m.http("GET", f"/_adamant/kv/{k}", token=token)[0] == 200) == (k in own) and (m.acp(2, payload=k.encode(), token=token)[0] == 200) == (k in own) for k in want), f"{n}: over REST and ACP")
        check({t["key"] for t in ok(m.mcp("ns_walk", {"path": "/kv"}, token=m.token))["tuples"]} == {*old, "c"}, "a walk")
    write("a", other, "2")
    check(seen("a", mine) == ("1", who(mine)) and seen("a", other) == ("2", who(other)) and seen("a", m.token) is None, "one key, two drafts")
    check(m.mcp("kv_put", {"key": "a", "value": "3", "cas_mode": 1, "expected_version": 77}, token=mine).status == 409 and seen("a", mine) == ("1", who(mine)), "a refused write")
    disk_fails(m, True)
    before = m.digest()
    check(m.mcp("commit", token=mine).error and seen("a", mine) == ("1", who(mine)) and seen("a", m.token) is None, "a commit that failed")
    disk_fails(m, False)
    put(m, mine, "/x.txt", "x"), put(m, mine, "/404.html", "x"), put(m, other, "/y.txt", "y")
    ok(m.mcp("delete_file", {"path": "/index.html"}, token=mine))
    r = ok(m.mcp("commit", token=mine))
    check(r["published"] == 3 and sorted(r["files"]) == ["/404.html", "/index.html", "/x.txt"] and {x["key"]: x["principal"] for x in r["records"]} == {"a": who(mine), "e": who(mine)}, f"{r}")
    check(seen("a", m.token) == ("1", None) == seen("a", mine) and seen("a", other) == ("2", who(other)) and seen("b", m.token) is None and live(m, "/y.txt") is None, "exactly those of one agent")
    r = ok(m.mcp("commit", token=mine))
    check(r["published"] == 0 and r["files"] == [] and r["records"] == [], f"nothing to commit: {r}")
    r = ok(m.mcp("snapshot_create", token=m.token))
    check(r.get("records", []) == [] and seen("c", m.token) == ("1", 1), f"a snapshot leaves drafts alone: {r}")
    walk = lambda p: ok(m.mcp("ns_walk", {"path": p}, token=m.token))
    check(walk("/dump/0/kv/a").get("value") == "1" and {t["key"] for t in walk("/dump/0/kv")["tuples"]} == {*old, "a", "e"}, "nor does it contain any")
    write("a", mine, "5", commit=True)
    ok(m.mcp("snapshot_restore", {"slot": 0}, token=m.token))
    check(seen("a", m.token) == ("1", None) and seen("a", other) == ("2", who(other)), "after a restore")
    write("f", mine, "6", commit=True), write("f", mine, "7")
    check(seen("f", mine) == ("7", who(mine)) and seen("f", other) == ("6", None), "a change of one's own")
    m.reboot()
    if not getattr(m, "keeps_seals", False):        # a browser tab
        check(m.mcp("kv_get", {"key": "f"}, token=mine).status == 401, "a seal outlived the tab")
        mine = m.seal(NS_KV, RWC)
    check(seen("f", mine) == ("6", None) and scan(m.token, source="staged") == {}, "after a restart")


def test_k03_a_commit_never_overwrites_a_record_its_author_has_not_seen():
    m, mine, other = two(NS_WEB | NS_KV)
    write = lambda k, t, v, **a: m.mcp("kv_put", {"key": k, "value": v, **a}, token=t)
    value = lambda k, t=None: ok(m.mcp("kv_get", {"key": k}, token=t or m.token)).get("value")
    conflict = lambda: {r["key"]: r["conflict"] for r in ok(m.mcp("kv_scan", {"source": "staged"}, token=m.token))["tuples"]}
    ok(write("stock", m.token, "10", commit=True))
    ok(write("stock", mine, "9")), ok(write("note", mine, "one sold")), put(m, mine, "/shop.html", "9 left")
    ok(write("stock", other, "8", commit=True))
    check(conflict() == {"stock": True, "note": False}, f"{conflict()}")
    before = m.digest()
    r = m.mcp("commit", token=mine)
    check(r.status == 409 and r.data["error"] == "draft_conflict" and r.data["key"] == "stock" and "path" not in r.data, f"{r}")
    check(m.digest() == before and value("stock") == "8" and value("note") is None and live(m, "/shop.html") is None and value("stock", mine) == "9", "all of it or nothing")
    check(m.mcp("rollback", {"key": "stock", "path": "/shop.html"}, token=mine).status == 400 and m.mcp("rollback", {"key": "none"}, token=mine).status == 404, "one of the two, and one that is there")
    check(ok(m.mcp("rollback", {"key": "stock"}, token=mine))["dropped"] == 1 and value("stock", mine) == "8" and value("note", mine) == "one sold", "only that one is dropped")
    ok(write("stock", mine, "7"))
    r = ok(m.mcp("commit", token=mine))
    check(value("stock") == "7" and value("note") == "one sold" and live(m, "/shop.html") == b"9 left" and r["published"] == 1, f"after reading it again: {r}")
    # the same value is no conflict; a version that was read is one that has to hold
    ok(write("stock", mine, "6")), ok(write("stock", other, "6", commit=True))
    check(conflict() == {"stock": False} and not m.mcp("commit", token=mine).error, "both wanted the same")
    v = ok(m.mcp("kv_get", {"key": "stock"}, token=mine))["version"]
    ok(write("stock", other, "5", commit=True))
    r = write("stock", mine, "5", cas_mode=1, expected_version=v)
    check(r.status == 409 and value("stock", mine) == "5", f"an old version: {r}")
    check(write("new", mine, "1", cas_mode=2).status in (200, 201) and write("new", mine, "2", cas_mode=2).error and write("new", other, "2", cas_mode=2).status in (200, 201), "only if there is none: one's own draft counts, that of others does not")
    ok(m.mcp("commit", token=other))
    check(m.mcp("commit", token=mine).status == 409 and value("new") == "2", "whoever commits first")
    ok(m.mcp("rollback", token=mine))
    check(m.mcp("commit", token=mine).data["published"] == 0, "nothing is left")


def test_k08_two_clients_with_one_key_do_not_overwrite_each_other():
    """Both have read the same version. The first one drafts; the second one, who expects what it has read, is refused, as it was when records had no drafts."""
    m, mine, other = two(NS_KV)
    write = lambda k, t, v, **a: m.mcp("kv_put", {"key": k, "value": v, **a}, token=t)
    read = lambda k, t: ok(m.mcp("kv_get", {"key": k}, token=t))
    for token in (m.token, mine):
        n = ok(write("n", token, "10", commit=True))["version"]
        first = ok(write("n", token, "9", cas_mode=1, expected_version=n))["version"]
        r = write("n", token, "5", cas_mode=1, expected_version=n)
        check(r.status == 409 and read("n", token)["value"] == "9", f"the draft of the other client is gone: {r}")
        check(m.acp(3, flags=1 << 1, arg0=1, arg1=n, payload=b"n5", token=token)[0] == 409 and read("n", token)["value"] == "9", "over ACP")
        second = ok(write("n", token, "8", cas_mode=1, expected_version=first))["version"]
        check(second > first and read("n", token)["value"] == "8", "whoever names the draft may replace it")
        # somebody else publishes: the draft can't be committed, and its author resolves that by naming what is published now
        now = ok(write("n", other, "7", commit=True))["version"]
        check(m.mcp("commit", token=token).status == 409 and write("n", token, "6", cas_mode=1, expected_version=n).status == 409, "the version from before")
        r = ok(write("n", token, "6", cas_mode=1, expected_version=now))
        check(write("n", token, "4", cas_mode=1, expected_version=now).status == 409, "and only once")
        ok(m.mcp("commit", token=token))
        check(read("n", other)["value"] == "6" and read("n", other)["version"] == r["version"], "published")


def test_k04_a_version_names_one_value():
    """Whatever is dropped, replaced or restarted: a version that a reader has seen never stands for another value."""
    m, mine, other = two(NS_KV)
    rng, seen = random.Random(11), {}
    def look(t):
        for r in ok(m.mcp("kv_scan", token=t))["tuples"]:
            if r["key"] in "ab":
                check(seen.setdefault((r["key"], r["version"]), r["value"]) == r["value"], f"{r}: version {r['version']} was {seen[r['key'], r['version']]}")
    for n in range(150):
        t = rng.choice([mine, other])
        what = rng.random()
        if what < 0.55:
            ok(m.mcp("kv_put", {"key": rng.choice("ab"), "value": str(n)}, token=t))
        elif what < 0.75:
            m.mcp("rollback", {"key": rng.choice("ab")} if rng.random() < 0.5 else {}, token=t)
        elif what < 0.97:
            if m.mcp("commit", token=t).status == 409:
                ok(m.mcp("rollback", token=t))
        else:
            m.reboot()
            if not getattr(m, "keeps_seals", False):            # a browser tab: its seals end with it, and what they wrote and did not commit is gone
                check(m.mcp("kv_scan", token=mine).status == 401, "a seal outlived the tab")
                mine, other = m.seal(NS_KV, RWC), m.seal(NS_KV, RWC)
        look(mine), look(other)
    check(len(seen) > 40, f"only {len(seen)} versions")


def test_k05_one_agent_cannot_take_the_room_of_the_others():
    m, mine, other = two(NS_KV)
    n = 0
    while not (r := m.mcp("kv_put", {"key": f"m{n}", "value": "x"}, token=mine)).error:
        n += 1
        check(n <= 32, "more than half of the places")
    check(n == 32 and r.status == 507, f"after {n}: {r}")
    check(not m.mcp("kv_put", {"key": "m3", "value": "y"}, token=mine).error, "one of their own can still change")
    check(not m.mcp("kv_put", {"key": "o", "value": "x"}, token=other).error and not m.mcp("kv_put", {"key": "p", "value": "x"}, token=m.token).error, "there is room for others")
    check(not m.mcp("commit", token=mine).error, "and they can be published")


def test_k06_who_writes_records_only_can_drop_them():
    m = prepare()
    keys = m.seal(NS_KV, RWC)
    ok(m.mcp("kv_put", {"key": "q", "value": "1"}, token=keys)), put(m, m.token, "/q.txt", "of the owner")
    check(m.mcp("rollback", {"path": "/q.txt"}, token=keys).status == 404 and m.mcp("rollback", {"key": "z"}, token=keys).status == 404, "nothing of theirs")
    check(ok(m.mcp("rollback", {"key": "q"}, token=keys))["dropped"] == 1 and not ok(m.mcp("kv_get", {"key": "q"}, token=keys))["found"] and len(drafts(m)) == 1, "their own")
    one = limited(m, "/kv/area/", RWC)
    ok(m.mcp("kv_put", {"key": "area/x", "value": "1"}, token=one)), ok(m.mcp("kv_put", {"key": "far", "value": "1"}, token=keys))
    check([t["key"] for t in ok(m.mcp("kv_scan", {"source": "staged"}, token=one))["tuples"]] == ["area/x"], "a seal for one path sees no other drafts")
    check(ok(m.mcp("rollback", token=one))["dropped"] == 1 and ok(m.mcp("kv_get", {"key": "far"}, token=keys))["found"], "and drops no others")


def test_k07_a_value_comes_back_as_it_was_written():
    """Characters without a short form in JSON used to come back as blanks: whoever read a record and wrote it back had changed it."""
    m = Machine()
    m.claim()
    odd = "".join(map(chr, range(1, 32))) + ' "\\/\x7f\u00e9\u2028\U0001f600'
    ok(m.mcp("kv_put", {"key": "odd", "value": odd, "commit": True}, token=m.token))
    check(ok(m.mcp("kv_get", {"key": "odd"}, token=m.token))["value"] == odd, "kv_get")
    check([t["value"] for t in ok(m.mcp("kv_scan", {"prefix": "odd"}, token=m.token))["tuples"]] == [odd], "kv_scan")
    r = ok(m.mcp("do", {"calls": [{"do": "kv_get", "key": "odd"}]}, token=m.token))
    check(r["answers"][0]["value"] == odd, f"adamant_do: {r}")
    check(m.mcp("kv_put", {"key": "nul", "value": "a\0b"}, token=m.token).error, "U+0000 in a string")


def test_k02_a_commit_names_only_what_its_caller_may_read():
    m = prepare()
    ok(m.mcp("commit", token=m.token))
    def names(token, principal=None):
        r = ok(m.mcp("commit", {"principal": principal} if principal else {}, token=token))
        return r["published"], r.get("files"), None if "records" not in r else [x["key"] for x in r["records"]]
    write = lambda k, t: ok(m.mcp("kv_put", {"key": k, "value": "1"}, token=t))
    cap = limited(m, "/kv/area/", RWC)
    write("area/x", cap)
    check(names(cap) == (0, None, ["area/x"]), "a seal for one path")
    blind = forge(m, word(WRITE | COMMIT, NS_WEB | NS_KV))
    write("k", blind)
    put(m, blind, "/z.txt", "z")
    check(names(blind) == (1, None, None), "without READ")
    web = forge(m, word(RWC, NS_WEB))
    put(m, web, "/w.txt", "w")
    check(names(web) == (1, ["/w.txt"], None), "without /kv")
    # A service writes for nobody, and whoever may commit may commit that: also without /kv, but then without the name
    check(not m.deploy("/api/count", 2, kv_key="count/x", kv_read=True, kv_write=True, public=True, commit=True).error, "deploying")
    check(m.http("GET", "/api/count?param=1")[0] == 200, "calling")
    check(ok(m.mcp("kv_get", {"key": "count/x"}, token=m.token))["uncommitted_by"] == 0, "nobody wrote it")
    put(m, web, "/w.txt", "w2")
    check(names(web) == (1, ["/w.txt"], None), "a record of a service")
    put(m, web, "/w.txt", "w3")
    check(names(m.token, who(web)) == (1, ["/w.txt"], []), "the owner publishes for somebody else")


def test_t01_the_status_is_short_unless_asked():
    m = prepare()
    for kw in ({}, {"token": m.token}, {"token": m.seal(NS_KV, READ)}):
        short, full = ok(m.mcp("status", **kw)), ok(m.mcp("status", {"full": True}, **kw))
        check(ok(m.mcp("status", {"full": False}, **kw)).keys() == short.keys() and set(short) < set(full), f"{sorted(set(short) - set(full))}")
        same = {k: v for k, v in short.items() if k != "you"}
        check(same == {k: full[k] for k in same} and short.get("you", {}).get("principal") == full.get("you", {}).get("principal"), f"{short} {full}")
        check(len(json.dumps(same)) < 300 and "service_handlers" in full and "service_handlers" not in short, f"{len(json.dumps(same))} bytes")
        check(list(full) == list(ok(m.mcp("ns_walk", {"path": "/sys/status"}, token=m.token))) or not kw or "you" in full, "a walk shows everything")
    check(m.mcp("status", {"full": 1}).status == 400, "full is true or false")


# --- a seal for one path
def limited(m, path: str, rights: int = ALL_RIGHTS) -> str:
    return forge(m, word(rights, NS_WEB if path.startswith("/web") else NS_KV) | LIMITED, path=path)


def test_p01_a_seal_for_one_path_reaches_nothing_else():
    """Every operation of the matrix with a seal that has every right and covers a path where nothing is."""
    m = prepare()
    put(m, m.token, "/secret-draft.html", "secret-draft")
    may = {"list_files", "search", "commit", "rollback", "kv_get", "kv_scan", "/web", "/kv", "/kv/k", "/", "status"}     # these answer, and name nothing that exists
    before, bad = m.digest(), []
    for path in ("/web/nowhere/", "/kv/nowhere/"):
        cap = limited(m, path)
        for op in SPEC:
            if op.last:
                continue
            calls: list = []
            real, m.http = m.http, lambda *a, **k: calls.append(real(*a, **k)) or calls[-1]
            st = op.call(m, token=cap)
            m.http = real
            body = calls[0][2] if calls else b""
            word_ = op.name.split()[1]
            if st in op.ok and word_ not in may and op.name not in ("call private", "rest get kv"):
                bad.append(f"{path}: {op.name}: {st}")
            if any(name in body for name in (b"index.html", b"secret-draft", b"404.html", b'\\"k\\"', b'"41"')):
                bad.append(f"{path}: {op.name} names what is there: {body[:200]!r}")
            if "commit" not in op.name and m.digest() != before:
                bad.append(f"{path}: {op.name} changed state")
            before = m.digest()
    check(not bad, f"{len(bad)} deviations:\n" + "\n".join(bad))
    check(drafts(m)[0][0] == "/secret-draft.html", "the owner's draft")


def test_p02_what_lies_outside_the_path_is_not_there():
    """The whole answer is that of a name which does not exist, over MCP, walks and REST, for reading and for writing."""
    m = prepare()
    put(m, m.token, "/area/in.txt", "in", commit=True)
    ok(m.mcp("kv_put", {"key": "area/in", "value": "in", "commit": True}, token=m.token))
    rpc = lambda t, name, args: answer(m, "POST", "/mcp", {"jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": {"name": "adamant_" + name, "arguments": args}}, token=t)
    web, kv = limited(m, "/web/area/", RWC), limited(m, "/kv/area/", RWC)
    pairs = [
        (web, "get_file", {"path": "/index.html"}, {"path": "/area/none"}), (web, "get_file", {"path": "/index.html", "source": "staged"}, {"path": "/area/none", "source": "staged"}),
        (web, "get_file", {"path": "/index.html", "source": "staged", "principal": 1}, {"path": "/area/none", "source": "staged", "principal": 1}),
        (web, "edit_file", {"path": "/index.html", "old": "a", "new": "b"}, {"path": "/area/none", "old": "a", "new": "b"}),
        (web, "search", {"text": "html", "prefix": "/index"}, {"text": "html", "prefix": "/area/none"}), (web, "search", {"text": "html"}, {"text": "no such text"}),
        (kv, "search", {"text": "in"}, {"text": "none"}),
        (web, "delete_file", {"path": "/index.html"}, {"path": "/area/none"}), (web, "rollback", {"path": "/index.html"}, {"path": "/area/none"}),
        (web, "ns_walk", {"path": "/web/index.html"}, {"path": "/web/area/none"}), (web, "ns_walk", {"path": "/kv/area/in"}, {"path": "/nothing"}),
        (web, "ns_walk", {"path": "/dump/0/web/index.html"}, {"path": "/nothing"}), (web, "kv_get", {"key": "area/in"}, {"key": "none"}),
        (kv, "kv_get", {"key": "k"}, {"key": "area/none"}), (kv, "kv_scan", {"prefix": "k"}, {"prefix": "area/none"}), (kv, "ns_walk", {"path": "/kv/k"}, {"path": "/kv/area/none"}),
        (kv, "get_file", {"path": "/area/in.txt"}, {"path": "/none"}),
    ]
    bad = [f"{name} {there}: {a[2]!r}, missing: {b[2]!r}" for t, name, there, none in pairs if (a := rpc(t, name, there)) != (b := rpc(t, name, none))]
    for t, there, none in ((web, "/site/index.html", "/site/area/none"), (kv, "/kv/k", "/kv/area/none")):
        if (a := answer(m, "GET", "/_adamant" + there, token=t)) != (b := answer(m, "GET", "/_adamant" + none, token=t)):
            bad.append(f"GET {there}: {a}, missing: {b}")
    check(not bad, f"{len(bad)} differences:\n" + "\n".join(bad))
    before = m.digest()
    refused = [m.mcp("put_file", {"path": p, "content": "x"}, token=web).status for p in ("/x.txt", "/area", "/areas/x", "/AREA/x")]
    refused += [m.mcp("kv_put", {"key": k, "value": "x"}, token=kv).status for k in ("k", "x", "area", "areas/x", "AREA/x", "")]
    refused += [m.http("PUT", "/_adamant/site/x.txt", b"x", token=web)[0], m.http("DELETE", "/_adamant/site/index.html", token=web)[0], m.http("PUT", "/_adamant/kv/k", b"1", token=kv)[0]]
    check(set(refused) <= {404, 400} and m.digest() == before, f"writes outside: {refused}")
    # and inside everything works, for these names only
    put(m, web, "/area/new.txt", "new", commit=True)
    ok(m.mcp("edit_file", {"path": "/area/in.txt", "old": "in", "new": "IN", "commit": True}, token=web))
    ok(m.mcp("kv_put", {"key": "area/new", "value": "new", "commit": True}, token=kv))
    check(live(m, "/area/in.txt") == b"IN" and live(m, "/area/new.txt") == b"new", "inside the path")
    check([f["path"] for f in ok(m.mcp("list_files", token=web))["files"]] == ["/area/in.txt", "/area/new.txt"], "list_files")
    check([t["key"] for t in ok(m.mcp("kv_scan", token=kv))["tuples"]] == ["area/in", "area/new"], "kv_scan")
    st, _, body = m.http("GET", "/_adamant/status", token=web)
    check(st == 200 and [f["path"] for f in json.loads(body)["catalog"]] == ["/area/in.txt", "/area/new.txt"], "the catalog of REST")


def covers(limit: str, name: str) -> bool:
    """The rule in plain words. `name` with its tree in front."""
    if limit.endswith("/"):
        return name.startswith(limit)
    if limit.endswith("*"):
        return name.startswith(limit[:-1])
    return name == limit


def test_p03_the_rule_for_names():
    m = prepare()
    rng = random.Random(3)
    names = ["a", "ab", "a/b", "a/", "ab/c", "b", "a*", "a/bc", "a-1", "A"]
    for n in names:
        ok(m.mcp("kv_put", {"key": n, "value": "1"}, token=m.token))
    ok(m.mcp("commit", token=m.token))
    keys = [t["key"] for t in ok(m.mcp("kv_scan", token=m.token))["tuples"]]
    bad = []
    for limit in ("/kv/", "/kv/*", "/kv/a", "/kv/a/", "/kv/a*", "/kv/a/*", "/kv/ab", "/kv/a**", "/kv//", "/kv/a/b", "/kv/A*"):
        cap = limited(m, limit, READ) if len(limit) > 4 else None
        if cap is None:
            check(m.mcp("factotum", {"op": "mint_cap", "path": limit, "rights": 1}, token=m.token).status == 400, f"a seal for {limit}")
            continue
        got = [t["key"] for t in ok(m.mcp("kv_scan", token=cap))["tuples"]]
        want = [k for k in keys if covers(limit, "/kv/" + k)]
        one = [k for k in keys if m.mcp("kv_get", {"key": k}, token=cap).data["found"]]
        if not got == one == want:
            bad.append(f"{limit}: scan {got}, get {one}, expected {want}")
    check(not bad, "\n".join(bad))
    for _ in range(20000):                                               # the policy function for every pair of short texts
        rand = lambda: "/kv/" + "".join(rng.choice("ab/*") for _ in range(rng.randint(1, 4)))
        limit, name = rand(), rand()
        common = next((i for i, (x, y) in enumerate(zip(limit, name)) if x != y), min(len(limit), len(name)))
        check(P.cap_covers(common, len(limit), len(name), ord(limit[-1])) == covers(limit, name), f"{limit} and {name}")


def test_p04_the_path_is_under_the_tag():
    m = prepare()
    before = m.digest()

    def works(t):
        forget_failures(m)
        return m.mcp("list_files", token=t).status

    cap = ok(m.mcp("factotum", {"op": "mint_cap", "path": "/web/area/", "rights": READ}, token=m.token))["token"]
    check(cap[69:] == "/web/area/" and works(cap) == 200, f"the seal itself: {cap[69:]}")
    plain = m.seal(NS_WEB, READ)
    bare, w = cap[:69], int(cap[4:20], 16)
    forged = [bare, bare + "/web/", bare + "/web/a", bare + "/web/area", bare + "/web/areas", bare + "/web/area/x", bare + "/web/*", bare + "/kv/area/", bare + "/", bare + "\t", cap + "/",
              cap + "*", cap[:-1], cap[:-2] + "/", cap[:-1] + "*", plain + "/web/area/", plain + "/web/index.html", plain + "/", plain[:37] + cap[37:], cap[:37] + plain[37:] + "/web/area/",
              f"cap_{w ^ LIMITED:016x}{cap[20:]}", f"cap_{w ^ LIMITED:016x}{cap[20:69]}", bare + "/web/" + "a" * 43, bare + "/web/" + "a" * 44, bare + "a" * 500]
    bad = [f for f in forged if f != cap and works(f) != 401]
    check(not bad, f"accepted: {bad}")
    # with the right tag, but a word and a path that do not belong together
    odd = [forge(m, word(READ, NS_WEB) | LIMITED), forge(m, word(READ, NS_WEB), path="/web/area/"), forge(m, word(READ, NS_KV) | LIMITED, path="/web/area/"),
           forge(m, word(READ, NS_WEB | NS_KV) | LIMITED, path="/web/area/"), forge(m, word(READ, ALL_NS) | LIMITED, path="/web/area/"), forge(m, word(READ, NS_SYS) | LIMITED, path="/sys/audit"),
           forge(m, word(READ, NS_WEB) | LIMITED, path="/web"), forge(m, word(READ, NS_WEB) | LIMITED, path="/webx/")]
    got = [works(t) for t in odd]
    check(got == [401] * len(odd), f"{got}")
    rng = random.Random(4)
    for _ in range(300):                                                 # and nothing that somebody may send takes the machine down
        n = rng.randint(0, 130)
        t = rng.choice([cap, plain])[: rng.randint(0, 80)] + "".join(chr(rng.randint(33, 126)) for _ in range(n))
        if t != cap and t != plain:
            check(works(t) == 401, f"{t!r}")
    check(works(cap) == 200 and m.digest() == before, "something changed")


def test_p05_a_limited_seal_makes_no_others_and_is_never_more_than_its_minter():
    m = prepare()
    mint = lambda t, **a: m.mcp("factotum", {"op": "mint_cap", **a}, token=t)
    minter = m.seal(NS_WEB | NS_FACTOTUM, READ | WRITE | ADMIN)
    r = ok(mint(minter, path="/web/area/", rights=ALL_RIGHTS, ttl_s=60))
    check(r["ns_mask"] == NS_WEB and r["rights"] == READ | WRITE | ADMIN and r["path"] == "/web/area/", f"{r}")
    check(mint(minter, path="/kv/area/", rights=1).status == 403, "a tree that the minter does not have")
    check(mint(r["token"], path="/web/area/x", rights=1).status in (403, 404) and mint(r["token"], ns_mask=1, rights=1).status in (403, 404), "a limited seal minted another")
    strange = forge(m, word(ALL_RIGHTS, NS_WEB | NS_FACTOTUM) | LIMITED, path="/web/area/")
    check(mint(strange, ns_mask=1, rights=1).status == 401, "a limited seal with /factotum")
    before = m.digest()
    for path in ("", "/", "/web", "/kv", "web/", "/web x/", "/web/ ", '/web/"', "/web/\\", "/web/é", "/sys/audit", "/factotum/", "/dump/0/", "/webs/x", "/WEB/x", "/web/" + "a" * 44, 7, None, ["/web/"]):
        r = mint(m.token, path=path, rights=1)
        check(r.error and r.status == 400, f"path {path!r}: {r}")
    for ns in (2, 3, 255, 0):
        check(mint(m.token, path="/web/x", ns_mask=ns, rights=1).status == 400, f"path /web/x with ns_mask {ns}")
    check(not mint(m.token, path="/web/x", ns_mask=1, rights=1).error and m.digest() == before, "path with its own ns_mask")
    you = ok(m.mcp("status", token=r["token"] if not r.error else mint(m.token, path="/web/x", rights=1).data["token"]))["you"]
    check(you["path"] == "/web/x" and you["trees"] == ["/web"] and you["credential"] == "seal", f"{you}")
    ok(m.mcp("factotum", {"op": "revoke_all"}, token=m.token))
    check(m.mcp("list_files", token=mint(minter, path="/web/x", rights=1).data.get("token", minter)).status == 401, "after revoke_all")


def test_p06_acp_compares_no_names_and_refuses_limited_seals():
    m = prepare()
    before = m.digest()
    for path in ("/kv/k", "/kv/k*", "/web/index.html", "/kv/*"):
        cap = limited(m, path)
        forget_failures(m)
        for op, frame in ((2, {"payload": b"k"}), (3, {"arg0": 1, "payload": b"k7"}), (4, {"arg0": 3, "arg1": 5}), (5, {"payload": b"c"}), (6, {})):
            check(m.acp(op, **frame, token=cap)[0] == 403, f"opcode {op} with a seal for {path}")
            check(m.acp(op, **frame, seal=cap)[0] in (400, 401), f"opcode {op} with that seal in the frame")
        check(m.acp(1, token=cap)[0] == 200, "STATE_VEC, which is public")
    check(m.digest() == before, "something changed")


def test_p07_the_audit_log_names_only_what_its_reader_may_see():
    m = prepare()
    put(m, m.token, "/hidden.html", "x")
    ok(m.mcp("kv_put", {"key": "hidden-key", "value": "x"}, token=m.token))
    m.mcp("put_file", {"path": "/refused.html", "content": "x"}, token=m.seal(NS_WEB, READ))
    log = lambda t: m.mcp("audit_logs", token=t).body + m.mcp("ns_walk", {"path": "/sys/audit"}, token=t).body
    for ns, web, kv in ((0, False, False), (NS_WEB, True, False), (NS_KV, False, True), (NS_WEB | NS_KV, True, True)):
        text = log(m.seal(NS_SYS | ns, READ))
        check((b"/hidden.html" in text) == web and (b"hidden-key" in text) == kv, f"a reader of /sys with trees {ns}")
        check(text.count(b"mcp:adamant_put_file") >= 2 and text.count(b"mcp:adamant_kv_put") >= 2, "the event itself")


# --- nothing is ignored
def test_u01_a_tool_refuses_what_it_does_not_know():
    m = prepare()
    st, _, body = m.http("POST", "/mcp", {"jsonrpc": "2.0", "id": 1, "method": "tools/list"}, token=m.token)
    tools = {t["name"].removeprefix("adamant_"): list(t["inputSchema"]["properties"]) for t in json.loads(body)["result"]["tools"]}
    check(len(tools) == 25 + len(m.MORE_TOOLS | m.OWN_TOOLS), f"{len(tools)} tools")
    before = m.digest()
    commits = m.state("ST_NVME_COMMITS", 8)
    calls = {op.name.split()[1]: op for op in part("mcp")}
    for name, takes in tools.items():
        some = {"path": "/x.txt", "content": "x", "old": "x", "new": "y", "key": "x", "value": "x", "text": "x", "commit": True, "action": "reboot", "op": "revoke_all", "slot": 0, "rotate_token": "n" * 40,
                "rotate_token_confirm": "n" * 40}
        good = {k: v for k, v in some.items() if k in takes}
        for more in ("dry_run", "Path", "", "path ", "commit_", "p", "a" * 300, "inputSchema", "type", "string", "description", "é"):
            if more in takes:
                continue
            raw = json.dumps({"jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": {"name": "adamant_" + name, "arguments": {**good, more: True}}}, ensure_ascii=False)
            st, _, body = m.http("POST", "/mcp", raw.encode(), token=m.token)
            r = McpResult(st, body)
            check(r.error and r.data.get("error") == "unknown_argument" and r.data["accepted"] == takes, f"{name} with {more!r}: {r}")
            check(r.data["argument"] == (more if len(json.dumps(more, ensure_ascii=False).encode()) <= 64 else ""), f"{name} names {r.data['argument']!r}, not {more!r}")
        for raw_name in ('p\\u0061th', 'q\\"', "x\\\\"):                     # a name with an escape is no request at all
            raw = '{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"adamant_%s","arguments":{%s"%s":true}}}' % (name, json.dumps(good)[1:-1] + ("," if good else ""), raw_name)
            check(m.http("POST", "/mcp", raw.encode(), token=m.token)[0] == 400, f"{name} with {raw_name}")
    check(m.digest() == before and m.state("ST_NVME_COMMITS", 8) == commits and not m.sim.psci_calls, "a refused call had an effect")
    check(set(calls) - {"deploy", "power", "rcpu"} <= set(tools), "SPEC names other tools")
    # A name inside a value is text
    ok(m.mcp("put_file", {"path": "/x.json", "content": '{"dry_run": true, "nested": {"commit": 1}}'}, token=m.token))
    for path, body in (("config", {"cache_mode": 1, "disk_enc": True}), ("commit", {"force": True}), ("rollback", {"all": True}), ("power", {"action": "reboot", "delay": 5})):
        st, _, text = m.http("POST", "/_adamant/" + path, body, token=m.token)
        check(st == 400 and json.loads(text)["error"] == "unknown_argument", f"REST {path}: {st} {text}")
        check(m.http("POST", "/_adamant/" + path, b"[1]", token=m.token)[0] == 400, f"REST {path} with a list")


def test_u02_the_machine_says_what_there_is():
    """What an agent needs to find its way: who it is, the trees it has, what is in them, and the topics that exist."""
    m = Machine()

    def says(token):
        return json.loads(m.http("POST", "/mcp", {"jsonrpc": "2.0", "id": 1, "method": "initialize"}, token=token)[2])["result"]["instructions"]

    check("owner, principal" not in says(m.bootstrap_token()), "the bootstrap token is called the owner")
    m = prepare()
    check("You are the owner, principal 1" in says(m.token), "the owner is not told")
    cap = m.seal(2, 1)
    check(f"You are seal {who(cap)}." in says(cap) and "You are" not in says(None), "a seal, or nobody")
    tools = json.loads(m.http("POST", "/mcp", {"jsonrpc": "2.0", "id": 1, "method": "tools/list"}, token=m.token)[2])["result"]["tools"]
    check(json.loads(m.http("GET", "/.well-known/adamant.json")[2])["mcp"]["tools"] == len(tools), "the discovery document counts other tools")
    walk = lambda t, p: m.mcp("ns_walk", {"path": p}, token=t)
    trees = ["/web", "/kv", "/dump", "/factotum", "/net", "/srv", "/plumb", "/sys"]
    names = ["READ", "WRITE", "EXEC", "COMMIT", "BIND", "CONNECT", "ADMIN", "UPGRADE", "SIGN"]
    check(walk(m.token, "/").data["entries"] == trees, "the owner's trees")
    for ns in (1, 2, 5, 128, 170, 255):
        for rights in (1, 11, 257, 511):
            cap = m.seal(ns, rights, ttl_s=600)
            you = ok(m.mcp("status", token=cap))["you"]
            have = [t for i, t in enumerate(trees) if ns >> i & 1]
            check(you["trees"] == have and you["ns_mask"] == ns and you["rights"] == rights and you["may"] == [n for i, n in enumerate(names) if rights >> i & 1], f"{ns} {rights}: {you}")
            check(you["principal"] == who(cap) and 0 < you["expires_uptime_s"] - you["uptime_s"] <= 600 and walk(cap, "/").data["entries"] == have, f"{you}")
    check("you" not in ok(m.mcp("status")) and "drafts_of_others" not in ok(m.mcp("status")), "nobody is told about nobody")
    seen, todo = set(), ["/"]
    while todo:
        path = todo.pop()
        r = walk(m.token, path)
        check(not r.error, f"{path} is listed and cannot be read: {r}")
        seen.add(path)
        todo += [e for e in r.data.get("entries", []) if isinstance(e, str) and e not in seen]
    check({"/net/status", "/sys/audit", "/sys/status", "/dump/0", "/dump/0/web", "/dump/0/kv"} <= seen, f"{sorted(seen)}")
    check([f["path"] for f in walk(m.token, "/dump/0/web").data["files"]] == [f["path"] for f in walk(m.token, "/web").data["files"]], "the files of a snapshot")
    r = m.mcp("about", {"topic": "nothing"})
    check(r.status == 404 and all(not m.mcp("about", {"topic": t}).error for t in r.data["topics"]), f"{r}")
    entry = next(t for t in tools if t["name"] == "adamant_about")
    check(r.data["topics"] == entry["inputSchema"]["properties"]["topic"]["enum"], f"the topics of the refusal are not those of the catalog: {r.data['topics']}")
    for t in ("Rights", "rights ", "right", "awsx"):
        check(m.mcp("about", {"topic": t}).status == 404, f"topic {t!r}")
