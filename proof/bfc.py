"""A second front end for the subset of `.bfc` that Adamant is written in.

The build trusts neither the guest compiler nor the host for the step from source text to IR: this module lowers the same
text independently, and proof/evidence.py requires both results to be equal, row for row. It also evaluates the IR, so the
BAIFAI tests can be run a second time without the host.

Anything outside the subset is an error, never a guess.
"""
from __future__ import annotations

from dataclasses import dataclass
import re

MASK = (1 << 64) - 1
MAX_DEPTH = 200

BINARY = {
    "w+": "wadd", "wadd": "wadd", "w-": "wsub", "wsub": "wsub", "w*": "wmul", "wmul": "wmul",
    "band": "bit_and", "bit_and": "bit_and", "bor": "bit_or", "bit_or": "bit_or", "bxor": "bit_xor", "bit_xor": "bit_xor",
    "<<": "shl", "shl": "shl", ">>": "shr", "shr": "shr", ">>>": "ushr", "ushr": "ushr",
}
# These stop on overflow. The kernel's functions have to be total, so only a test may use them.
CHECKED = {"+": "add", "-": "sub", "*": "mul"}
COMPARE = {
    "==": "eq", "eq": "eq", "!=": "ne", "ne": "ne", "<": "lt", "lt": "lt", "<=": "le", "le": "le",
    ">": "gt", "gt": "gt", ">=": "ge", "ge": "ge",
}
_TOKEN = re.compile(r"[ \t\r\n]+|;[^\n]*|[()]|[^\s();\"\[\]{}]+")
_HEADER = re.compile(r"(?:fn[ \t]+([a-z][a-z0-9_]*)[ \t]+([0-4])|test[ \t]+([a-z][a-z0-9_]*))[ \t]*:(.*)")


class SourceError(ValueError):
    pass


@dataclass
class Node:
    name: str
    kind: str  # "fn" or "test"
    argc: int
    form: object


def _signed(v: int) -> int:
    v &= MASK
    return v - (1 << 64) if v >> 63 else v


def parse(source: str) -> list[Node]:
    """Top-level nodes in source order. Each is a header and one parenthesised form or one atom."""
    nodes: list[Node] = []
    header: tuple | None = None
    body: list[str] = []

    def close() -> None:
        if header is None:
            if any(_strip(line) for line in body):
                raise SourceError(f"text before the first node: {next(x for x in body if _strip(x))[:60]!r}")
            return
        nodes.append(Node(*header, _form("\n".join(body), header[0])))

    for line in source.split("\n"):
        if line[:1] not in ("", " ", "\t", ";", ")", "("):
            m = _HEADER.fullmatch(line.rstrip())
            if not m:
                raise SourceError(f"unsupported declaration: {line[:80]!r}")
            close()
            header = (m[1], "fn", int(m[2])) if m[1] else (m[3], "test", 0)
            body = [m[4]]
        else:
            body.append(line)
    close()
    names = [n.name for n in nodes]
    if len(set(names)) != len(names):
        raise SourceError(f"declared twice: {sorted({n for n in names if names.count(n) > 1})}")
    return nodes


def _strip(line: str) -> str:
    return line.split(";", 1)[0].strip()


def _form(text: str, name: str) -> object:
    pos, stack, result = 0, [], []
    while pos < len(text):
        m = _TOKEN.match(text, pos)
        if not m:
            raise SourceError(f"{name}: unsupported character {text[pos]!r}")
        pos = m.end()
        tok = m[0]
        if tok[0] in " \t\r\n;":
            continue
        if tok == "(":
            stack.append([])
            if len(stack) > MAX_DEPTH:
                raise SourceError(f"{name}: nested too deeply")
        elif tok == ")":
            if not stack:
                raise SourceError(f"{name}: unbalanced parenthesis")
            done = stack.pop()
            (stack[-1] if stack else result).append(done)
        else:
            (stack[-1] if stack else result).append(tok)
    if stack or len(result) != 1:
        raise SourceError(f"{name}: expected exactly one expression")
    return result[0]


class _Lower:
    def __init__(self, node: Node, arity: dict[str, int]):
        self.node, self.arity = node, arity
        self.rows: list[list] = []
        self.types: dict[object, str] = {f"${i}": "i64" for i in range(node.argc)}

    def fail(self, why: str):
        raise SourceError(f"{self.node.name}: {why}")

    def emit(self, kind: str, *row: object) -> str:
        ref = f"%{len(self.rows)}"
        self.rows.append([len(self.rows), *row])
        self.types[ref] = kind
        return ref

    def type_of(self, value: object) -> str:
        return "bool" if type(value) is bool else "i64" if type(value) is int else self.types[value]

    def want(self, value: object, kind: str) -> object:
        if self.type_of(value) != kind:
            self.fail(f"expected {kind}, got {self.type_of(value)}")
        return value

    def atom(self, tok: str, env: dict[str, object]) -> object:
        if tok in env:
            return env[tok]
        if tok in ("true", "false"):
            return tok == "true"
        if re.fullmatch(r"-?[0-9]+", tok):
            v = int(tok)
            if not -(1 << 63) <= v < 1 << 63:
                self.fail(f"literal {tok} does not fit i64")
            return v
        if tok in self.types and tok[0] == "$":
            return tok
        self.fail(f"unknown name {tok!r}")

    def literal(self, tok: object, low: int, high: int) -> int:
        if not (isinstance(tok, str) and re.fullmatch(r"[0-9]+", tok) and low <= int(tok) <= high):
            self.fail(f"bit field bound {tok!r} is not a literal in {low}..{high}")
        return int(tok)

    def expr(self, f: object, env: dict[str, object]) -> object:
        if isinstance(f, str):
            return self.atom(f, env)
        if not f or not isinstance(f[0], str):
            self.fail("an expression needs a head")
        head, *args = f

        def exact(n: int) -> None:
            if len(args) != n:
                self.fail(f"{head} takes {n} arguments, got {len(args)}")

        if head[0] == "@":
            if self.arity.get(head[1:]) != len(args):
                self.fail(f"bad call {head}")
            ops = [self.want(self.expr(a, env), "i64") for a in args]
            return self.emit("i64", "call", head, *ops)
        if head == "let":
            if len(args) < 2 or not isinstance(args[0], list):
                self.fail("let needs bindings and a body")
            inner = dict(env)
            for b in args[0]:
                if not (isinstance(b, list) and len(b) == 2 and isinstance(b[0], str) and re.fullmatch(r"[a-z_][a-z0-9_]*", b[0])):
                    self.fail("bad let binding")
                inner[b[0]] = self.expr(b[1], inner)
            for body in args[1:]:
                last = self.expr(body, inner)
            return last
        if head == "do":
            last = None
            for body in args:
                last = self.expr(body, env)
            return last
        if head == "assert" and self.node.kind == "test":
            exact(1)
            self.emit("unit", "assert", self.want(self.expr(args[0], env), "bool"))
            return None
        if head == "sel":
            exact(3)
            c, t, e = (self.expr(a, env) for a in args)
            self.want(c, "bool")
            return self.emit(self.type_of(self.want(e, self.type_of(t))), "sel", c, t, e)
        if head in BINARY:
            exact(2)
            a, b = (self.want(self.expr(x, env), "i64") for x in args)
            return self.emit("i64", BINARY[head], a, b)
        if head in CHECKED and self.node.kind == "test":
            exact(2)
            a, b = (self.want(self.expr(x, env), "i64") for x in args)
            return self.emit("i64", CHECKED[head], a, b)
        if head in COMPARE:
            exact(2)
            a, b = (self.expr(x, env) for x in args)
            self.want(b, self.type_of(a) if COMPARE[head] in ("eq", "ne") else "i64")
            if COMPARE[head] not in ("eq", "ne"):
                self.want(a, "i64")
            return self.emit("bool", COMPARE[head], a, b)
        if head in ("bits", "putbits"):
            exact(3 if head == "bits" else 4)
            low = self.literal(args[1], 0, 63)
            mask = (1 << self.literal(args[2], 1, 64 - low)) - 1
            word = self.want(self.expr(args[0], env), "i64")
            if head == "bits":
                return self.emit("i64", "bit_and", self.emit("i64", "ushr", word, low), _signed(mask))
            value = self.want(self.expr(args[3], env), "i64")
            keep = self.emit("i64", "bit_and", word, _signed(~(mask << low)))
            put = self.emit("i64", "shl", self.emit("i64", "bit_and", value, _signed(mask)), low)
            return self.emit("i64", "bit_or", keep, put)
        if head == "b2i":
            exact(1)
            return self.emit("i64", "sel", self.want(self.expr(args[0], env), "bool"), 1, 0)
        if head == "clamp":
            exact(3)
            x, lo, hi = (self.want(self.expr(a, env), "i64") for a in args)
            low = self.emit("i64", "sel", self.emit("bool", "lt", x, lo), lo, x)
            return self.emit("i64", "sel", self.emit("bool", "gt", low, hi), hi, low)
        if head == "newer":
            exact(3)
            a, b = (self.want(self.expr(x, env), "i64") for x in args[:2])
            turn = 64 - self.literal(args[2], 1, 64)
            return self.emit("bool", "gt", self.emit("i64", "shl", self.emit("i64", "wsub", a, b), turn), 0)
        self.fail(f"unsupported form {head!r}")


def lower(source: str) -> tuple[dict[str, dict], dict[str, list]]:
    """({function: IR declaration}, {test: rows}). Declarations have the shape tools/build.py gives the lowering."""
    nodes = parse(source)
    arity = {n.name: n.argc for n in nodes if n.kind == "fn"}
    functions: dict[str, dict] = {}
    tests: dict[str, list] = {}
    for n in nodes:
        low = _Lower(n, arity)
        value = low.expr(n.form, {})
        if n.kind == "test":
            if not any(r[1] == "assert" for r in low.rows):
                raise SourceError(f"test {n.name} asserts nothing")
            tests[n.name] = low.rows
            continue
        low.want(value, "i64")
        functions[n.name] = {
            "bind": n.name, "k": "fn", "eff": [], "in": ["i64"] * n.argc, "out": "i64",
            "body": {"b": [{"p": [], "i": low.rows, "t": ["ret", value]}]},
        }
    return functions, tests


_OPS = {
    "wadd": lambda a, b: a + b, "wsub": lambda a, b: a - b, "wmul": lambda a, b: a * b,
    "bit_and": lambda a, b: a & b, "bit_or": lambda a, b: a | b, "bit_xor": lambda a, b: a ^ b,
    "shl": lambda a, b: a << (b & 63), "shr": lambda a, b: a >> (b & 63), "ushr": lambda a, b: (a & MASK) >> (b & 63),
    "eq": lambda a, b: a == b, "ne": lambda a, b: a != b, "lt": lambda a, b: a < b, "le": lambda a, b: a <= b,
    "gt": lambda a, b: a > b, "ge": lambda a, b: a >= b,
}


_EXACT = {"add": lambda a, b: a + b, "sub": lambda a, b: a - b, "mul": lambda a, b: a * b}
_OPS |= _EXACT


def evaluate(functions: dict[str, dict], rows: list, args: list[int], ret: object = None, depth: int = 0) -> object:
    """Run straight-line rows. A failed assertion raises AssertionError with its row number."""
    if depth > 64:
        raise SourceError("call depth exceeded")
    regs: dict[object, object] = {f"${i}": _signed(a) for i, a in enumerate(args)}

    def value(o: object) -> object:
        return regs[o] if isinstance(o, str) else o

    for dst, op, *ops in rows:
        if op == "call":
            callee = functions[ops[0][1:]]["body"]["b"][0]
            result = evaluate(functions, callee["i"], [value(o) for o in ops[1:]], callee["t"][1], depth + 1)
        elif op == "assert":
            if value(ops[0]) is not True:
                raise AssertionError(f"assertion at row {dst} failed")
            result = None
        elif op == "sel":
            result = value(ops[1]) if value(ops[0]) else value(ops[2])
        else:
            result = _OPS[op](value(ops[0]), value(ops[1]))
            if type(result) is int:
                result = _signed(result)
            if op in CHECKED.values() and result != _EXACT[op](value(ops[0]), value(ops[1])):
                raise AssertionError(f"overflow at row {dst}")
        regs[f"%{dst}"] = result
    return value(ret) if ret is not None else None


def call(functions: dict[str, dict], name: str, *args: int) -> int:
    block = functions[name]["body"]["b"][0]
    return evaluate(functions, block["i"], list(args), block["t"][1])


def run_tests(functions: dict[str, dict], tests: dict[str, list]) -> list[str]:
    """Names of the tests that passed, all of them. Any failure raises."""
    for name, rows in tests.items():
        try:
            evaluate(functions, rows, [])
        except AssertionError as exc:
            raise SourceError(f"test {name}: {exc}") from None
    return list(tests)
