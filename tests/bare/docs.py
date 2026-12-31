#!/usr/bin/env python3
"""The documentation server at /mcp of an image that carries a site (bare/docs.bfc), over the wire.

    docs.py --make-site DIR         writes a small site with sections that are hard to read and to rank
    docs.py BUILD SITE              tests the image in the folder BUILD, which was built with ADAMANT_SITE_DIR=SITE
    docs.py --build DIR             all of it: the small site, a development image with it (tools/build.py --skip-total) in DIR, and the test

What a search finds is compared with the same ranking written a second time here, with floating point.
"""
from __future__ import annotations

from collections import Counter
import json
import math
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
STOP = set("a an and are can do does for how i in is of on the to what where with".split())
WORDS = "typed holes proof Beacon server images budgets seals class classes gas process loops maps Strings bytes prover total effects ledger rings".split()


def make_site(at: Path) -> None:
    rng, docs = random.Random(7), []
    odd = ['quotes " and \\ and /', "tab\tline\nend\r", "Zażółć gęślą jaźń", "\U0001f600 emoji", "<b>&amp;</b>", "control \x01\x1f", "x" * 300, "BAIFAI", "a the of", ""]
    for i in range(60):
        title = " ".join(rng.choice(WORDS) for _ in range(rng.randrange(1, 4))) + rng.choice([" · BAIFAI", " — a page", "", " · one — two"])
        text = " ".join(rng.choice(WORDS + ["BAIFAI", "the", "and"]) for _ in range(rng.randrange(0, 200)))
        docs.append({"id": f"/s{i}/#{i}", "title": title, "url": f"https://baifai.dev/s{i}/#{i}", "text": text + odd[i % len(odd)]})
    docs.append({"id": "/ü/\"x\"", "title": "BAIFAI", "url": "https://baifai.dev/ü/", "text": "about it"})
    docs.append({"id": "/holes/", "title": "Typed Holes · BAIFAI", "url": "https://baifai.dev/holes/", "text": "what is missing"})
    (at / "agents").mkdir(parents=True, exist_ok=True)
    (at / "agents/catalog.json").write_text(json.dumps(docs, ensure_ascii=False, indent=1))
    (at / "index.html").write_text("<h1>A site of its own</h1>")
    (at / "404.html").write_text("<h1>not here</h1>")


def terms(text: str) -> list[str]:
    out = []
    for w in re.findall(r"[A-Za-z0-9]+", text):
        w = w.lower()[:64]
        out.append(w[:-1] if len(w) > 4 and w.endswith("s") and not w.endswith("ss") else w)
    return out


def keys(words: list[str]) -> list[str]:
    return [w for w in words if w not in STOP and w != "baifai"] or (["baifai"] if "baifai" in words else [])


class Index:
    def __init__(self, docs: list[dict]):
        self.docs, self.heads, self.posts = docs, [], {}
        for i, d in enumerate(docs):
            head = terms(d["title"].split(" · ", 1)[0].split(" — ", 1)[0])
            self.heads.append(keys(head))
            c = Counter(terms(d["text"]))
            c.update(head * 6)
            c.update(terms(d["id"]) * 2)
            for w, n in c.items():
                self.posts.setdefault(w, []).append((i, n))

    def scores(self, query: str) -> dict[int, float]:
        words, s = keys(list(dict.fromkeys(terms(query)))), Counter()      # question words score nothing, "baifai" only alone
        for w in words:
            p = self.posts.get(w, [])
            for i, n in p:
                s[i] += 10000 * math.log(1 + len(self.docs) / len(p)) * n / (n + 2)
        for i in s:
            h = self.heads[i]
            if h and all(w in words for w in h):
                s[i] += 80000 if len(h) == len(words) else 40000
        return s


def main() -> None:
    if sys.argv[1] == "--make-site":
        return make_site(Path(sys.argv[2]))
    if sys.argv[1] == "--build":
        out = Path(sys.argv[2]).resolve()
        make_site(out / "site")
        build = "import sys; from pathlib import Path; import artifacts; artifacts.OUT = Path(sys.argv[1]); import build; build.build_all(skip_total=True)"
        paths = os.pathsep.join([str(ROOT / "tools"), str(ROOT / "proof")])
        subprocess.run([sys.executable, "-B", "-c", build, str(out / "image")], cwd=ROOT, check=True, stdout=subprocess.DEVNULL, env={**os.environ, "PYTHONPATH": paths, "ADAMANT_SITE_DIR": str(out / "site")})
        sys.argv[1:] = [str(out / "image"), str(out / "site")]
    os.environ["ADAMANT_BUILD"] = str(Path(sys.argv[1]).resolve())
    site = Path(sys.argv[2])
    sys.path[:0] = [str(ROOT / "tests/security"), str(ROOT / "tools")]
    from harness import Machine, check

    docs = json.loads((site / "agents/catalog.json").read_text())
    index, m = Index(docs), Machine()

    def send(body, headers=(), path="/mcp", method="POST", host="baifai.dev", ctype="application/json", token=None, tls=True):
        raw = body if isinstance(body, bytes) else json.dumps(body).encode()
        lines = [f"{method} {path} HTTP/1.1", f"Host: {host}", *([f"Content-Type: {ctype}"] if ctype else []), f"Content-Length: {len(raw)}", *(f"{k}: {v}" for k, v in headers)]
        if token:
            lines.append(f"Authorization: Bearer {token}")
        return m.raw(("\r\n".join(lines) + "\r\n\r\n").encode() + raw, tls)

    def ask(method, params=None, id=1, headers=()):
        st, h, out = send({"jsonrpc": "2.0", "id": id, "method": method, **({} if params is None else {"params": params})}, headers)
        check(st == 200, f"{method} {params}: {st} {out[:200]!r}")
        doc = json.loads(out)
        check(doc["id"] == id and h["x-robots-tag"] == "noindex" and "no-store" in h["cache-control"], f"{method}: {h}")
        return doc

    def tool(name, args, headers=(), **more):
        return ask("tools/call", {"name": name, "arguments": args, **more}, headers=headers)

    # The site is that of the image, and no other host is served.
    page = (site / "index.html").read_bytes()
    st, h, out = m.raw(b"GET / HTTP/1.1\r\nHost: baifai.dev\r\n\r\n")
    check(st == 200 and out == page and "script-src" not in h["content-security-policy"] and "object-src 'none'" in h["content-security-policy"], f"the page: {st} {h}")
    for host, want in (("evil.example", 404), ("adamant.local", 200), ("ADAMANT.baifai.dev:443", 200), ("localhost", 200), ("10.0.0.5", 200), ("[::1]", 200), ("baifai.dev.evil", 404), ("www.baifai.dev", 301)):
        st = m.raw(f"GET / HTTP/1.1\r\nHost: {host}\r\n\r\n".encode())[0]
        check(st == want, f"host {host}: {st}")
    check(m.raw(b"GET /x HTTP/1.1\r\nHost: baifai.dev\r\n\r\n", tls=False)[0] == 301, "the site without TLS")

    # The protocol
    init = ask("initialize", {"protocolVersion": "2025-06-18"})["result"]
    check(init["serverInfo"]["name"] == "baifai-docs" and init["protocolVersion"] == "2025-06-18", f"{init}")
    check(ask("initialize")["result"]["protocolVersion"] == "2025-11-25", "a client that names no version")
    check(ask("ping", id="q")["result"] == {}, "ping")
    check([t["name"] for t in ask("tools/list")["result"]["tools"]] == ["fetch", "search"], "tools/list")
    res = ask("resources/list")["result"]["resources"]
    check(res == [{"mimeType": "text/plain", "name": d["id"], "size": len(d["text"].encode()), "title": d["title"], "uri": d["url"]} for d in docs], "resources/list")
    for d in docs:
        r = tool("fetch", {"id": d["id"]})["result"]
        check(r["structuredContent"] == d and json.loads(r["content"][0]["text"]) == d and "resultType" not in r, f"fetch {d['id']}")
    for d in docs[:: max(1, len(docs) // 25)]:
        check(ask("resources/read", {"uri": d["url"]})["result"]["contents"] == [{"mimeType": "text/plain", "text": d["text"], "uri": d["url"]}], f"read {d['url']}")
    check(ask("resources/read", {"uri": "https://baifai.dev/none"})["error"]["code"] == -32002, "a URL that does not exist")
    for name, args in (("fetch", {"id": "/none/"}), ("fetch", {}), ("fetch", {"id": 1}), ("search", {"query": ""}), ("search", {}), ("search", {"query": "x" * 513})):
        check(tool(name, args)["result"].get("isError") is True, f"{name} {args}")
    check(ask("tools/call", {"name": "adamant_status", "arguments": {}})["error"]["code"] == -32602, "a tool of the machine")
    check(ask("tools/uninstall")["error"]["code"] == -32601, "a method that does not exist")

    # Search
    rng, took = random.Random(3), []
    queries = ["typed holes", "Beacon", "baifai", "the", "what is BAIFAI", "How do I prove typed holes in BAIFAI?", "nothingatall", "typed nothingatall holes", "class classes", "???", "holes holes holes", "s" * 512]
    queries += [" ".join(rng.choice(WORDS + ["the", "xyzzy"]) for _ in range(rng.randrange(1, 9))) for _ in range(60)]
    for q in queries:
        t = time.perf_counter()
        r = tool("search", {"query": q, "limit": 5})["result"]
        took.append(time.perf_counter() - t)
        check(json.loads(r["content"][0]["text"]) == r["structuredContent"], f"{q}: text and structured content differ")
        got, s = r["structuredContent"]["results"], index.scores(q)
        want = sorted(s.values(), reverse=True)[:8]
        at = {d["id"]: i for i, d in enumerate(docs)}
        check(all(g == {k: docs[at[g["id"]]][k] for k in ("id", "title", "url")} for g in got), f"{q}: {got}")
        have = [s[at[g["id"]]] for g in got]
        # Each term is rounded to a whole number, so sections that are as good as equal may change places.
        check(len(got) == len(want) and all(abs(a - b) <= 24 for a, b in zip(have, want)), f"{q}: {[round(x) for x in have]}, expected {[round(x) for x in want]}")
    took.sort()
    ids = lambda q: [x["id"] for x in tool("search", {"query": q})["result"]["structuredContent"]["results"]]  # noqa: E731
    for q, same in (("How do I find the typed holes in BAIFAI?", "find typed holes"), ("What is BAIFAI?", "baifai")):
        check(ids(q) and ids(q) == ids(same), f"{q!r} finds {ids(q)}, {same!r} {ids(same)}")
    check(ids("how do I") == ids("what is the") == [], "question words alone find something")

    # A client of the protocol of 2026: fields and message have to agree.
    meta = {"_meta": {"io.modelcontextprotocol/protocolVersion": "2026-07-28"}}
    some = {"id": docs[0]["id"]}
    good = [("MCP-Protocol-Version", "2026-07-28"), ("MCP-Method", "tools/call"), ("MCP-Name", "fetch")]
    check(tool("fetch", some, good, **meta)["result"]["resultType"] == "complete", "the protocol of 2026")
    call = {"jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": {"name": "fetch", "arguments": some, **meta}}
    for bad in ([("MCP-Protocol-Version", "2025-11-25")], [("MCP-Method", "ping")], [("MCP-Name", "search")], [("MCP-Method", "tools/call"), ("MCP-Method", "tools/call")]):
        check(send(call, bad)[0] == 400, f"{bad} was accepted")

    ping = {"jsonrpc": "2.0", "id": 1, "method": "ping"}
    for what, got, want in (
        ("GET", send(b"", method="GET"), 405), ("OPTIONS", send(b"", method="OPTIONS"), 204), ("a query", send(ping, path="/mcp?x=1"), 404), ("a note", send({"jsonrpc": "2.0", "method": "notifications/initialized"}), 202),
        ("another origin", send(ping, [("Origin", "https://evil.example")]), 403), ("its own origin", send(ping, [("Origin", "https://baifai.dev")]), 200),
        ("another site", send(ping, [("Sec-Fetch-Site", "cross-site")]), 403), ("text", send(b"hello", ctype="text/plain"), 415), ("no type", send(ping, ctype=None), 415),
        ("a batch", send([ping]), 400), ("two methods", send(b'{"jsonrpc":"2.0","id":1,"method":"ping","method":"tools/list"}'), 400), ("an old version", send(ping, [("MCP-Protocol-Version", "1999-01-01")]), 400),
        ("params that are a list", send({**ping, "params": []}), 400), ("a large body", send(b" " * 65537), 413), ("a JSON type with a character set", send(ping, ctype="Application/JSON; charset=utf-8"), 200),
    ):
        check(got[0] == want, f"{what}: {got[0]} {got[2][:120]!r}, expected {want}")
    check(send(b"", method="GET")[1]["allow"] == "POST", "the methods that are allowed")

    # With a credential the same path is the machine's own; a wrong one opens nothing.
    m.claim()
    for token, own in ((m.token, True), ("i-0123456789abcdef0", False)):
        r = json.loads(send({"jsonrpc": "2.0", "id": 9, "method": "tools/call", "params": {"name": "adamant_status", "arguments": {}}}, token=token)[2])
        check(("result" in r) == own, f"{token}: {r}")

    # New documentation is a new file; a seal that writes files can't change who answers.
    text = json.dumps([{"id": "/new/", "title": "Entirely new", "url": "https://baifai.dev/new/", "text": "zeppelin"}])
    check(m.http("PUT", "/_adamant/site/agents/catalog.json", text.encode(), token=m.token, headers={"Content-Type": "application/json"})[0] in (200, 201), "the new file")
    r = m.mcp("commit", token=m.token)
    check(r.error is False, f"publishing it: {r.http} {r.data} {m.sim.uart_out[-300:]}")
    check([x["id"] for x in tool("search", {"query": "zeppelins"})["result"]["structuredContent"]["results"]] == ["/new/"], "the new section is not found")
    for broken in (b"", b"[", b"[{}]", b"{}", b'[{"id":"/a/","title":"x","url":"u"}]', b'[{"id":"/a/","title":"x","url":"u","text":"t"},7]', b"\xff\xfe"):
        m.http("PUT", "/_adamant/site/agents/catalog.json", broken, token=m.token, headers={"Content-Type": "application/json"})
        m.mcp("commit", token=m.token)
        check(len(ask("resources/list")["result"]["resources"]) == (1 if b"7" in broken else 0), f"catalog {broken!r}")
    m.mcp("delete_file", {"path": "/agents/catalog.json", "commit": True}, token=m.token)
    check(ask("resources/list")["result"]["resources"] == [] and ask("tools/list")["result"]["tools"], "without its catalog the server is empty, not another one")
    m.reboot()
    check(ask("ping")["result"] == {}, "after a reboot")
    print(json.dumps({"ok": True, "sections": len(docs), "queries": len(queries), "search_ms": {"median": round(took[len(took) // 2] * 1000, 2), "slowest": round(took[-1] * 1000, 2)}}))


if __name__ == "__main__":
    main()
