"""Check what the BAIFAI host hands over, instead of believing it.

`build-total` returns a binary module, one certificate per function and a report that says "proven". Here the module is
parsed from its bytes, every node id and the program id are recomputed, the source text is lowered a second time by
proof/bfc.py and compared row by row, and totality is derived again for the only shape of function Adamant uses:
straight-line rows of total operations and an acyclic call graph. The certificates must then name exactly these
functions. The result is a record that binds source, module, function list, machine code and image digests; the release
gate computes it again from the artifacts.
"""
from __future__ import annotations

import hashlib
import json
import re
import struct

import bfc

MAGIC = b"BAIFAI\0\x02"
HAS_CERTS, TOTAL_PROVEN = 2, 4
SCHEMA = 1
MAX_NODES = 256
MAX_ROWS = 256
# The host's complete methods. Its "native-adversary" searches for counterexamples, which proves nothing.
SOLVERS = re.compile(
    r"native-dbm-zone(\+tactic\.(tuple_scalarize|adt_scalarize|acyclic_select_join_coalescing))?"
    r"|native-total-ssa-composition|native-exhaustive\([0-9]+\)"
)

OPCODES = {
    0x16: "wadd", 0x17: "wsub", 0x18: "wmul", 0x19: "bit_and", 0x1A: "bit_or", 0x1B: "bit_xor", 0x1C: "shl", 0x1D: "shr",
    0x1E: "ushr", 0x20: "eq", 0x21: "ne", 0x22: "lt", 0x23: "le", 0x24: "gt", 0x25: "ge", 0x29: "sel",
}
# Defined for every operand value. div, mod and the checked add, sub, mul and neg can trap, so they are not here.
TOTAL_OPS = frozenset(OPCODES.values()) | {"call"}
_TYPES = {0: "unit", 1: "bool", 2: "i64"}


class EvidenceError(ValueError):
    """The module, its certificates or the report do not support the claim that is made about them."""


def require(ok: object, message: str) -> None:
    if not ok:
        raise EvidenceError(message)


class _Reader:
    def __init__(self, data: bytes):
        self.data, self.pos = data, 0

    def take(self, n: int) -> bytes:
        require(0 <= n <= len(self.data) - self.pos, "truncated module")
        self.pos += n
        return self.data[self.pos - n : self.pos]

    def u8(self) -> int:
        return self.take(1)[0]

    def u32(self) -> int:
        return struct.unpack("<I", self.take(4))[0]

    def uleb(self) -> int:
        value = shift = 0
        while True:
            b = self.u8()
            require(shift < 35, "oversized integer")
            value |= (b & 127) << shift
            shift += 7
            if not b & 128:
                require(b or shift == 7, "integer is not in its shortest form")
                require(value < 1 << 32, "oversized integer")
                return value

    def sleb(self) -> int:
        value = shift = 0
        while True:
            b = self.u8()
            require(shift < 70, "oversized integer")
            value |= (b & 127) << shift
            shift += 7
            if not b & 128:
                break
        if b & 64 and shift < 64:
            value -= 1 << shift
        return bfc._signed(value)

    def count(self) -> int:
        n = self.uleb()
        require(n <= len(self.data) - self.pos, "count exceeds the module")
        return n

    def blob(self) -> bytes:
        return self.take(self.count())

    def text(self) -> str:
        try:
            return self.blob().decode("utf-8")
        except UnicodeDecodeError:
            raise EvidenceError("text is not UTF-8") from None


def _operand(r: _Reader) -> object:
    tag = r.u8()
    if tag in (1, 2):
        return tag == 2
    if tag == 3:
        return r.sleb()
    if tag == 4:
        return f"${r.uleb()}"
    if tag == 7:
        return f"%{r.uleb()}"
    raise EvidenceError(f"unsupported operand tag {tag}")


def _body(data: bytes, types: list[str]) -> dict:
    r = _Reader(data)

    def type_() -> str:
        i = r.uleb()
        require(i < len(types), "bad type index")
        return types[i]

    require(r.u8() == 0, "a node is not a plain function")
    params = [type_() for _ in range(r.count())]
    out = type_()
    require(r.u8() == 0, "a function has effects")
    require(r.uleb() == 0, "a function is in a recursive group")
    require((r.u8(), r.u8(), r.u8()) == (0, 0, 0), "a function carries a decrease, pre- or postcondition")
    require(r.u8() == 1 and r.uleb() == 1, "a function is not one block")
    require(r.uleb() == 0 and r.u8() == 0, "a block has parameters or loops")
    rows: list[list] = []
    for i in range(r.count()):
        dst, op = r.uleb(), r.u8()
        require(dst == i, "rows are not numbered in order")
        if op == 0x60:
            require(r.u8() == 0, "a call is recursive")
            target = r.take(32).hex()
            rows.append([dst, "call", "#" + target, *(_operand(r) for _ in range(r.count()))])
        else:
            require(op in OPCODES, f"opcode 0x{op:02x} is not a total operation of the supported subset")
            rows.append([dst, OPCODES[op], *(_operand(r) for _ in range(3 if op == 0x29 else 2))])
    require(r.u8() == 0, "a function does not end in one return")
    value = _operand(r)
    require(r.u8() == 0, "a function carries test mocks")
    require(r.pos == len(data), "bytes after a function body")
    return {"in": params, "out": out, "rows": rows, "ret": value}


def _hash_operand(v: object) -> bytes:
    if type(v) is bool:
        return bytes((1, v))
    if type(v) is int:
        return b"\2" + struct.pack("<q", v)
    return (b"\3" if v[0] == "$" else b"\6") + struct.pack("<I", int(v[1:]))


_CODE = {name: code for code, name in OPCODES.items()}
_TYPE_CODE = {name: code for code, name in _TYPES.items()}


def node_id(fn: dict) -> str:
    """The content address of a function: SHA-256 over its canonical structure, callees by their own address."""
    u32 = lambda n: struct.pack("<I", n)  # noqa: E731
    out = [b"BAIFAI2:STRUCT\0\0", u32(len(fn["in"])), bytes(_TYPE_CODE[t] for t in fn["in"]), bytes((_TYPE_CODE[fn["out"]], 0))]
    out += [b"\0\0\0", b"\1", u32(1), u32(0), b"\0\0\0", u32(len(fn["rows"]))]
    for dst, op, *args in fn["rows"]:
        out.append(u32(dst))
        if op == "call":
            out += [b"\x60\0", bytes.fromhex(args[0][1:]), u32(len(args) - 1), *map(_hash_operand, args[1:])]
        else:
            out += [bytes((_CODE[op],)), *map(_hash_operand, args)]
    out += [b"\0", _hash_operand(fn["ret"]), b"\0\0", u32(0), u32(0)]
    return hashlib.sha256(b"BAIFAI2:NODE\0" + b"".join(out)).hexdigest()


def program_id(ids: list[str], aliases: dict[str, str]) -> str:
    out = [b"BAIFAI2:PROGRAM\0", struct.pack("<I", len(ids)), *(bytes.fromhex(i) for i in sorted(ids)), struct.pack("<I", len(aliases))]
    for alias, target in sorted(aliases.items(), key=lambda kv: kv[0].encode()):
        name = alias.encode()
        out += [struct.pack("<I", len(name)), name, bytes.fromhex(target)]
    return hashlib.sha256(b"".join(out)).hexdigest()


def read_module(data: bytes) -> dict:
    """Parse a proven module. Every id is recomputed; nothing in the file is taken on trust."""
    require(len(data) > 48 and data[:8] == MAGIC, "not a BAIFAI v2 module")
    flags, reserved, size = struct.unpack_from("<HHI", data, 8)
    require(flags == HAS_CERTS | TOTAL_PROVEN and reserved == 0, "the module is partial, or is not marked as proven")
    require(size == len(data) - 48 and hashlib.sha256(data[48:]).digest() == data[16:48], "the module's own digest is wrong")
    r = _Reader(data[48:])
    require(r.u32() == 2, "unsupported IR version")
    name = r.text()
    types = []
    for _ in range(r.count()):
        tag = r.u8()
        require(tag in _TYPES, f"unsupported type tag {tag}")
        types.append(_TYPES[tag])
    require(len(set(types)) == len(types), "duplicate types")
    strings = [r.text() for _ in range(r.count())]
    require(strings == sorted(set(strings)), "the string table is not sorted")
    require(r.count() == 0, "the module holds byte literals")
    nodes: dict[str, dict] = {}
    last = ""
    for _ in range(r.count()):
        claimed = r.take(32).hex()
        require(claimed > last, "nodes are not sorted")
        last = claimed
        fn = _body(r.take(r.u32()), types)
        require(node_id(fn) == claimed, f"node {claimed[:16]} does not have the content its id names")
        nodes[claimed] = fn
    require(1 <= len(nodes) <= MAX_NODES, "bad function count")
    aliases: dict[str, str] = {}
    order: list[bytes] = []
    for _ in range(r.count()):
        i = r.uleb()
        require(i < len(strings), "bad string index")
        target = r.take(32).hex()
        require(target in nodes and strings[i] not in aliases, "bad alias")
        aliases[strings[i]] = target
        order.append(strings[i].encode())
    require(order == sorted(order), "aliases are not sorted")
    guest_end = 48 + r.pos
    certificates: dict[str, dict] = {}
    last = ""
    for _ in range(r.count()):
        node = r.take(32).hex()
        require(node > last, "certificates are not sorted, or one is repeated")
        last = node
        certificates[node] = _json(r.blob())
    require(r.pos == len(r.data), "bytes after the certificates")
    payload = data[48:guest_end]
    guest = data[:8] + struct.pack("<II", 0, len(payload)) + hashlib.sha256(payload).digest() + payload
    return {
        "name": name, "nodes": nodes, "aliases": aliases, "certificates": certificates,
        "program_id": program_id(list(nodes), aliases), "guest_bytes": len(guest), "guest_sha256": hashlib.sha256(guest).hexdigest(),
        "sha256": hashlib.sha256(data).hexdigest(),
    }


def _json(raw: bytes | str) -> dict:
    def pairs(items):
        keys = [k for k, _ in items]
        require(len(set(keys)) == len(keys), "a JSON object repeats a key")
        return dict(items)

    try:
        value = json.loads(raw, object_pairs_hook=pairs, parse_constant=lambda c: require(False, f"{c} in JSON"))
    except (json.JSONDecodeError, UnicodeDecodeError):
        raise EvidenceError("malformed JSON") from None
    require(isinstance(value, dict), "expected a JSON object")
    return value


def check_certificate(cert: object, where: str) -> None:
    require(isinstance(cert, dict) and set(cert) == {"solver", "status", "tier"}, f"{where}: unexpected certificate fields")
    require(cert["status"] == "proven" and type(cert["status"]) is str, f"{where}: status is {cert['status']!r}, not proven")
    require(type(cert["tier"]) is int and cert["tier"] == 1, f"{where}: unexpected tier {cert['tier']!r}")
    require(isinstance(cert["solver"], str) and SOLVERS.fullmatch(cert["solver"]), f"{where}: unknown solver {cert['solver']!r}")


def check_total(fn: dict, nodes: dict[str, dict], where: str) -> set[str]:
    """Types, definition before use and total operations. Returns the callees."""
    require(len(fn["in"]) <= 4 and set(fn["in"]) <= {"i64"} and fn["out"] == "i64", f"{where}: unsupported signature")
    require(len(fn["rows"]) <= MAX_ROWS, f"{where}: more than {MAX_ROWS} rows")
    types: dict[str, str] = {f"${i}": "i64" for i in range(len(fn["in"]))}
    callees: set[str] = set()

    def kind(v: object) -> str:
        if isinstance(v, str):
            require(v in types, f"{where}: {v} is used before it is defined")
            return types[v]
        return "bool" if type(v) is bool else "i64"

    for dst, op, *args in fn["rows"]:
        require(op in TOTAL_OPS, f"{where}: {op} can trap")
        if op == "call":
            target = args.pop(0)[1:]
            require(target in nodes, f"{where}: call to a function that is not in the module")
            require([kind(a) for a in args] == nodes[target]["in"], f"{where}: bad call arguments")
            callees.add(target)
            result = "i64"
        else:
            kinds = [kind(a) for a in args]
            if op == "sel":
                require(kinds[0] == "bool" and kinds[1] == kinds[2], f"{where}: bad sel")
                result = kinds[1]
            elif op in ("eq", "ne"):
                require(kinds[0] == kinds[1], f"{where}: comparison of different types")
                result = "bool"
            else:
                require(kinds == ["i64", "i64"], f"{where}: {op} needs integers")
                result = "bool" if op in ("lt", "le", "gt", "ge") else "i64"
        types[f"%{dst}"] = result
    require(kind(fn["ret"]) == "i64", f"{where}: does not return an integer")
    return callees


def declarations(module: dict) -> tuple[dict[str, dict], dict[str, str]]:
    """Name every node by its (only) alias and return the lowering's input, in the shape of proof/bfc.py."""
    names: dict[str, str] = {}
    extra: dict[str, str] = {}
    for alias, target in sorted(module["aliases"].items()):
        require(re.fullmatch(r"[a-z][a-z0-9_]*", alias), f"unsupported name {alias!r}")
        if target in names:
            extra[alias] = "@" + names[target]
        else:
            names[target] = alias
    require(set(names) == set(module["nodes"]), "a function in the module has no name")
    out = {}
    for ident, fn in module["nodes"].items():
        rows = [[dst, op, "@" + names[args[0][1:]], *args[1:]] if op == "call" else [dst, op, *args] for dst, op, *args in fn["rows"]]
        out[names[ident]] = {
            "bind": names[ident], "k": "fn", "eff": [], "in": fn["in"], "out": fn["out"],
            "body": {"b": [{"p": [], "i": rows, "t": ["ret", fn["ret"]]}]},
        }
    return out, extra


def _same_program(compiled: dict[str, dict], extra: dict[str, str], source: str) -> None:
    ours, _ = bfc.lower(source)
    require(set(ours) == set(compiled) | set(extra), f"the module and the source define different functions: {sorted(set(ours) ^ (set(compiled) | set(extra)))[:6]}")
    canonical = {a: t[1:] for a, t in extra.items()}  # identical bodies share one node
    for name, fn in ours.items():
        body = [
            [d, op, "@" + canonical.get(args[0][1:], args[0][1:]), *args[1:]] if op == "call" else [d, op, *args]
            for d, op, *args in fn["body"]["b"][0]["i"]
        ]
        want = {**fn, "bind": canonical.get(name, name), "body": {"b": [{**fn["body"]["b"][0], "i": body}]}}
        got = compiled[canonical.get(name, name)]
        # bool is an int in Python: compare the text, where true and 1 differ
        require(json.dumps(want, sort_keys=True) == json.dumps(got, sort_keys=True), f"{name}: the compiled function is not what the source text says")


def check_report(report: dict, module: dict, *, fresh: bool = True, cacheless: bool = False) -> None:
    """The host's JSON must describe exactly this module, and must not rest on its cache.

    `cacheless`: the host is a listed program that keeps no proof cache (`proof_cache` in toolchain/lock.json), so a report
    without a cache is fresh. A cache that a report states must still have proven every function in this build."""
    guest = report.get("guest")
    require(isinstance(guest, dict), "the report has no guest build")
    for obj, key in ((report, "success"), (report, "total_proven"), (guest, "success"), (guest, "cross_checked")):
        require(obj.get(key) is True, f"the report does not state {key}")
    require(guest.get("partial") is False and report.get("status") == "complete", "the build is partial")
    require(report.get("holes") == [] and report.get("diagnostics") == [], "the report lists holes or diagnostics")
    n = len(module["nodes"])
    for value, what in ((report.get("nodes"), "nodes"), (guest.get("nodes"), "guest nodes")):
        require(type(value) is int and value == n, f"the report counts {value} {what}, the module has {n}")
    for value, want, what in (
        (report.get("program_id"), module["program_id"], "program id"),
        (guest.get("program_id"), module["program_id"], "guest program id"),
        (guest.get("sha256"), module["guest_sha256"], "guest module digest"),
        (guest.get("bf_bytes"), module["guest_bytes"], "guest module size"),
    ):
        require(value == want and type(value) is type(want), f"the report's {what} is not the module's")
    if fresh and not (cacheless and "cache" not in report):
        cache = report.get("cache")
        require(
            isinstance(cache, dict) and cache.get("hits") == 0 and cache.get("misses") == n and type(cache.get("misses")) is int,
            f"the proof came from a cache ({cache}); a release needs every function proven in this build",
        )
    rows = report.get("verification")
    require(isinstance(rows, list) and len(rows) == n, "the report does not list one certificate per function")
    seen: set[str] = set()
    for row in rows:
        require(isinstance(row, dict) and set(row) == {"alias", "certificate", "node_id", "smt2_available"}, "unexpected verification record")
        ident = row["node_id"]
        require(isinstance(ident, str) and ident in module["nodes"] and ident not in seen, f"certificate for an unknown or repeated function {ident!r}")
        seen.add(ident)
        require(module["aliases"].get(row["alias"]) == ident, f"{row['alias']}: the certificate belongs to another function")
        check_certificate(row["certificate"], row["alias"])
        require(row["certificate"] == module["certificates"].get(ident), f"{row['alias']}: the report and the module carry different certificates")


def check(source: str, module_bytes: bytes, report_raw: bytes | str, *, guest_compiler_sha256: str, fresh: bool = True,
          cacheless: bool = False) -> tuple[dict, dict]:
    """(IR module for the lowering, evidence record). Raises EvidenceError unless everything agrees.

    `fresh=False` (development builds only) lets the host answer from its proof cache."""
    module = read_module(module_bytes)
    report = _json(report_raw)
    require((report.get("guest") or {}).get("compiler_sha256") == guest_compiler_sha256, "build-total ran another guest compiler, not the pinned one")
    require(set(module["certificates"]) == set(module["nodes"]), "not every function has a certificate, or one names another function")
    names = {ident: alias for alias, ident in module["aliases"].items()}
    calls: dict[str, set[str]] = {}
    for ident, fn in module["nodes"].items():
        where = names.get(ident, ident[:16])
        check_certificate(module["certificates"][ident], where)
        calls[ident] = check_total(fn, module["nodes"], where)
    done: set[str] = set()
    while len(done) < len(calls):
        ready = {i for i, targets in calls.items() if i not in done and targets <= done}
        require(ready, "the call graph has a cycle, so termination is not established")
        done |= ready
    check_report(report, module, fresh=fresh, cacheless=cacheless)
    compiled, extra = declarations(module)
    _same_program(compiled, extra, source)
    ir = {"ir_version": 2, "name": module["name"], "declarations": [compiled[n] for n in _order(module, compiled)], "aliases": extra}
    functions = {name: ident for name, ident in sorted(module["aliases"].items())}
    record = {
        "schema": SCHEMA,
        "source_sha256": hashlib.sha256(source.encode()).hexdigest(),
        "module_sha256": module["sha256"],
        "guest_module_sha256": module["guest_sha256"],
        "guest_compiler_sha256": guest_compiler_sha256,
        "program_id": module["program_id"],
        "fresh_proof": fresh,
        "functions": len(module["nodes"]),
        "function_list_sha256": hashlib.sha256(json.dumps(functions, sort_keys=True).encode()).hexdigest(),
        "checked": "ids, certificates, types, total operations and acyclic calls recomputed; source lowered again and equal",
    }
    return ir, record


def _order(module: dict, compiled: dict[str, dict]) -> list[str]:
    """Nodes in the module's own order (by id), which is the order `baifai inspect` prints and the lowering uses."""
    names: dict[str, str] = {}
    for alias, target in sorted(module["aliases"].items()):
        names.setdefault(target, alias)
    return [names[i] for i in module["nodes"]]
