"""Compile an optional public documentation MCP catalog (`agents/catalog.json`) into `.rodata.mcpdocs`.

When `site_dir` contains `agents/catalog.json` (such as `baifai.dev`), precomputes immutable
read-only offset tables for `baifai-docs` Streamable HTTP MCP (`search`, `fetch`, `resources/list`,
and `resources/read`), scored at runtime via totality-proven BAIFAI `bf_mcp_doc_heading_bonus`.
When `site_dir` is omitted, emits an empty 16-byte `.rodata.mcpdocs` stub (`mcp_docs_count = 0`).
"""
from __future__ import annotations

from collections import Counter, defaultdict
import json
import math
from pathlib import Path
import re
import struct

import site_files

STOP = set("a an and are can do does for how i in is of on the to what where with".split())


def _encode_json(obj: object) -> str:
    text = json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    for ch in "<>&\u2028\u2029":
        text = text.replace(ch, f"\\u{ord(ch):04x}")
    return text


def _terms(text: str) -> list[str]:
    out: list[str] = []
    for word in re.findall(r"[A-Za-z0-9]+", text):
        w = word.lower()
        if len(w) > 4 and w.endswith("s") and not w.endswith("ss"):
            w = w[:-1]
        out.append(w)
    return out


def _tools_spec() -> list[dict]:
    def obj(**props):
        return {
            "type": "object",
            "properties": props,
            "required": list(props),
            "additionalProperties": False,
        }

    s = {"type": "string"}
    cit = {"id": s, "title": s, "url": s}
    arr = {"type": ["null", "array"], "items": obj(**cit)}
    flags = {
        "destructiveHint": False,
        "idempotentHint": True,
        "openWorldHint": False,
        "readOnlyHint": True,
    }
    return [
        {
            "name": "fetch",
            "title": "Fetch a BAIFAI section",
            "annotations": {**flags, "title": "Fetch a BAIFAI section"},
            "description": "Fetch the complete public BAIFAI section matching one search result ID, including its canonical URL.",
            "inputSchema": obj(id={"type": "string", "description": "Exact section ID returned by search"}),
            "outputSchema": obj(**cit, text=s),
        },
        {
            "name": "search",
            "title": "Search BAIFAI documentation",
            "annotations": {**flags, "title": "Search BAIFAI documentation"},
            "description": "Search public BAIFAI language, CLI, examples, benchmarks and Prover documentation. Returns up to eight section IDs, titles and citation URLs.",
            "inputSchema": obj(query={"type": "string", "description": "Words or a phrase to find in the BAIFAI documentation"}),
            "outputSchema": obj(results=arr),
        },
    ]


MAX_DOCS = 1024     # u32 scores[1024] of the search in services_http_mcp.S


def _emit_bytes(lines: list[str], label: str, data: bytes, align: int = 8) -> None:
    lines.append(f".balign {align}")
    lines.append(f".global {label}")
    lines.append(f"{label}:")
    if not data:
        lines.append("    .quad 0")
        return
    for i in range(0, len(data), 16):
        chunk = data[i : i + 16]
        lines.append("    .byte " + ", ".join(f"0x{b:02x}" for b in chunk))


def emit_mcp_docs_asm(out_asm: Path, site_dir: Path | None = None) -> dict[str, object]:
    lines = ['.section .rodata.mcpdocs,"a"']
    catalog = site_files.read_one(site_dir, "agents/catalog.json") if site_dir else None
    if catalog is None:
        lines.extend(
            [
                ".balign 8",
                ".global mcp_docs_count, mcp_docs_word_count, mcp_docs_tools_len, mcp_docs_resources_len",
                "mcp_docs_count: .word 0",
                "mcp_docs_word_count: .word 0",
                "mcp_docs_tools_len: .word 0",
                "mcp_docs_resources_len: .word 0",
                ".balign 8",
                ".global mcp_docs_tools_json, mcp_docs_resources_json, mcp_docs_entries, mcp_docs_words, mcp_docs_postings, mcp_docs_headings, mcp_docs_blob",
                "mcp_docs_tools_json: .quad 0",
                "mcp_docs_resources_json: .quad 0",
                "mcp_docs_entries: .quad 0",
                "mcp_docs_words: .quad 0",
                "mcp_docs_postings: .quad 0",
                "mcp_docs_headings: .quad 0",
                "mcp_docs_blob: .quad 0",
            ]
        )
        out_asm.write_text("\n".join(lines) + "\n")
        return {"mcp_docs_count": 0, "mcp_docs_bytes": 64}

    docs = sorted(json.loads(catalog.decode("utf-8")), key=lambda d: d["id"])
    if len(docs) > MAX_DOCS:
        raise ValueError(f"{len(docs)} documentation sections, but the search has scores for {MAX_DOCS}")
    blob = bytearray()

    def add_span(s: str) -> tuple[int, int]:
        raw = s.encode("utf-8")
        off = len(blob)
        blob.extend(raw)
        return off, len(raw)

    tools_bytes = _encode_json({"tools": _tools_spec()}).encode("utf-8")
    resources_list = [
        {
            "uri": d["url"],
            "mimeType": "text/plain",
            "name": d["id"],
            "title": d["title"],
            "size": len(d["text"].encode("utf-8")),
        }
        for d in docs
    ]
    resources_bytes = _encode_json({"resources": resources_list}).encode("utf-8")

    posts: dict[str, list[tuple[int, int]]] = defaultdict(list)
    doc_headings: list[list[str]] = []
    raw_rows: list[tuple[int, ...]] = []

    for i, d in enumerate(docs):
        heading = d["title"].split(" · ", 1)[0].split(" — ", 1)[0]
        title_terms = _terms(heading)
        keys = [w for w in title_terms if w not in STOP and w != "baifai"]
        doc_headings.append(keys or (["baifai"] if "baifai" in title_terms else []))

        counts = Counter(_terms(d["text"]))
        counts.update(title_terms * 6)
        counts.update(_terms(d["id"]) * 2)
        for word, cnt in counts.items():
            posts[word].append((i, cnt))

        cite_s = _encode_json({k: d[k] for k in ("id", "title", "url")})
        cite_esc_s = _encode_json(cite_s)[1:-1]
        doc_s = _encode_json(d)
        doc_esc_s = _encode_json(doc_s)[1:-1]
        read_s = _encode_json({"contents": [{"uri": d["url"], "mimeType": "text/plain", "text": d["text"]}]})

        id_o, id_l = add_span(d["id"])
        url_o, url_l = add_span(d["url"])
        doc_o, doc_l = add_span(doc_s)
        de_o, de_l = add_span(doc_esc_s)
        rd_o, rd_l = add_span(read_s)
        ct_o, ct_l = add_span(cite_s)
        ce_o, ce_l = add_span(cite_esc_s)
        raw_rows.append((id_o, id_l, url_o, url_l, doc_o, doc_l, de_o, de_l, rd_o, rd_l, ct_o, ct_l, ce_o, ce_l))

    vocab = sorted(set(posts) | STOP | {"baifai"})
    word_ids = {w: idx for idx, w in enumerate(vocab)}

    words_bin = bytearray()
    postings_bin = bytearray()
    for w in vocab:
        w_off, w_len = add_span(w)
        is_stop = 1 if w in STOP else 0
        # A question word gets no scores: "How do I install BAIFAI?" has to find what "install" finds.
        hits = [] if is_stop else posts[w]
        p_start = len(postings_bin) // 8
        p_cnt = len(hits)
        # 24B WordEntry: u32 w_off, u32 w_len, u32 p_start, u32 p_cnt, u32 is_stop, u32 pad
        words_bin.extend(struct.pack("<IIIIII", w_off, w_len, p_start, p_cnt, is_stop, 0))
        if hits:
            weight = math.log(1.0 + len(docs) / len(hits))
            for doc_idx, tf in hits:
                score_milli = max(1, int(round(10000.0 * weight * tf / (tf + 2.0))))
                postings_bin.extend(struct.pack("<II", doc_idx, score_milli))

    entries_bin = bytearray()
    headings_bin = bytearray()
    for row, hkeys in zip(raw_rows, doc_headings):
        h_start = len(headings_bin) // 4
        h_cnt = len(hkeys)
        for hk in hkeys:
            headings_bin.extend(struct.pack("<I", word_ids[hk]))
        # 64B DocEntry (16 x u32):
        # +0x00 id_off, +0x04 id_len, +0x08 url_off, +0x0C url_len,
        # +0x10 doc_off, +0x14 doc_len, +0x18 doc_esc_off, +0x1C doc_esc_len,
        # +0x20 read_off, +0x24 read_len, +0x28 cite_off, +0x2C cite_len,
        # +0x30 cite_esc_off, +0x34 cite_esc_len, +0x38 h_start, +0x3C h_cnt
        entries_bin.extend(struct.pack("<16I", *row, h_start, h_cnt))

    lines.extend(
        [
            ".balign 8",
            ".global mcp_docs_count, mcp_docs_word_count, mcp_docs_tools_len, mcp_docs_resources_len",
            f"mcp_docs_count: .word {len(docs)}",
            f"mcp_docs_word_count: .word {len(vocab)}",
            f"mcp_docs_tools_len: .word {len(tools_bytes)}",
            f"mcp_docs_resources_len: .word {len(resources_bytes)}",
        ]
    )
    _emit_bytes(lines, "mcp_docs_tools_json", tools_bytes)
    _emit_bytes(lines, "mcp_docs_resources_json", resources_bytes)
    _emit_bytes(lines, "mcp_docs_entries", bytes(entries_bin))
    _emit_bytes(lines, "mcp_docs_words", bytes(words_bin))
    _emit_bytes(lines, "mcp_docs_postings", bytes(postings_bin))
    _emit_bytes(lines, "mcp_docs_headings", bytes(headings_bin))
    _emit_bytes(lines, "mcp_docs_blob", bytes(blob))

    out_asm.write_text("\n".join(lines) + "\n")
    total_b = (
        len(tools_bytes)
        + len(resources_bytes)
        + len(entries_bin)
        + len(words_bin)
        + len(postings_bin)
        + len(headings_bin)
        + len(blob)
    )
    return {
        "mcp_docs_count": len(docs),
        "mcp_docs_words": len(vocab),
        "mcp_docs_bytes": total_b,
    }
