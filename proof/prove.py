"""Generate and kernel-check Lean 4 machine-code equivalence theorems for Adamant OS."""
from __future__ import annotations

from pathlib import Path
import re
import struct
import subprocess
from typing import Iterable

import validate as v

MODEL = Path(__file__).with_name("Arm64.lean")
TOOLCHAIN = "leanprover/lean4:v4.37.1"


def items(values: Iterable[str]) -> str:
    return "[" + ", ".join(values) + "]"


def row(op: str, operands: list[str], target: int | None) -> str:
    if op == "call":
        return f".call {target} {items(operands)}"
    name = ".sel" if op == "sel" else f".pair .{op}"
    return name + " " + " ".join(operands)


class Witness(v.Decoder):
    def __init__(self, code: bytes, start: int, end: int, entries: dict[int, str]):
        super().__init__(code, start, end, entries)
        self.loads: list[str] = []
        self.rows: list[str] = []
        self.offsets = {name: offset for offset, name in entries.items()}

    def load(self, reg: int) -> object:
        start = self.pc
        value = super().load(reg)
        first, *more = (w for (w,) in struct.iter_unpack("<I", self.code[start : self.pc]))
        if (first >> 22) == (0xF94003E0 >> 22):
            slot = (first >> 10) & 4095
            v.require(slot > 0 and not more, "unexpected stack load")
            self.loads.append(f"(.ldr {slot - 1})")
        else:
            patches = items(f"⟨{(w >> 21) & 3}, {(w >> 5) & 65535}⟩" for w in more)
            self.loads.append(f"(.wide {(first >> 5) & 65535} {patches})")
        return value

    def operation(self) -> tuple:
        op, *args = super().operation()
        target = self.offsets[args[0]] if op == "call" else None
        self.rows.append(row(op, self.loads, target))
        self.loads.clear()
        return (op, *args)


def declaration(
    code: bytes,
    entries: dict[int, str],
    offsets: dict[str, int],
    start: int,
    end: int,
    rows: list[tuple],
    argc: int,
) -> str:
    def operand(x: object) -> str:
        if type(x) is int:
            return f"(.imm {x})"
        s = str(x)
        index = int(s[1:]) + (argc if s[0] == "%" else 0)
        return f"(.ref {index})"

    expected = []
    for op, *args_tup in rows[:-1]:
        args = list(args_tup)
        target = offsets[str(args.pop(0))] if op == "call" else None
        expected.append(row(op, [operand(x) for x in args], target))
    w = Witness(code, start, end, entries)
    size = w.check(argc, rows)
    (native_ret,) = w.loads
    source_ret = operand(rows[-1][1])
    return f"""
def native{start} : List (Row Load) := {items(w.rows)}
def source{start} : List (Row Arg) := {items(expected)}
def machineProc{start} : Proc Load := ⟨{argc}, native{start}, {native_ret}, {size}⟩
def vmProc{start} : Proc Arg := ⟨{argc}, source{start}, {source_ret}, {size}⟩
theorem checked{start} (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr {size} native{start} {native_ret} =
      (vm calls {source_ret} source{start} args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr {size} native{start} {native_ret}
    source{start} {source_ret} rfl rfl
#print axioms checked{start}
"""


def witness(module: dict, code: bytes, offsets: dict[str, int]) -> Iterable[str]:
    v.validate(module, code, offsets)
    nodes, symbols = v.source_functions(module)
    entries = {offsets[name]: name for name in nodes}
    starts = sorted(entries)
    yield MODEL.read_text()
    yield "\nnamespace BAIFAIProver.Arm64\nset_option maxRecDepth 16384\n"
    for word, op in {**v.BINARY, **v.COMPARE}.items():
        yield f"example : opcode .{op} = {word} := rfl\n"
    for start, end in zip(starts, starts[1:] + [len(code)]):
        fn = nodes[entries[start]]
        rows = v.source_rows(fn, nodes, symbols)
        yield declaration(code, entries, offsets, start, end, rows, len(fn["in"]))
    yield f"""
def compiled : Program Load := {items(f"({n},machineProc{n})" for n in starts)}
def expected : Program Arg := {items(f"({n},vmProc{n})" for n in starts)}
theorem checked_program (resume : Nat → Nat → Word) (depth : Nat) (sp lr : Word)
    (target : Nat) (args : List Word) :
    enter compiled resume depth sp lr target args =
      (invoke expected depth target args).map (fun v => (v,lr,sp)) :=
  linked_correct compiled resume depth sp lr target args
#print axioms checked_program
end BAIFAIProver.Arm64
"""


def prove(module: dict, code: bytes, offsets: dict[str, int], path: Path) -> dict:
    generated = "".join(witness(module, code, offsets))
    path.write_text(generated)
    result = subprocess.run(
        ["lean", "+" + TOOLCHAIN, str(path)],
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        timeout=240,
    )
    if result.returncode:
        raise ValueError(result.stdout)
    audited = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", result.stdout, re.M)
    v.require(len(audited) == generated.count("#print axioms "), "missing axiom audit")
    for name, deps in audited:
        v.require(
            set(deps.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"},
            f"unexpected axiom dependency in {name}: {deps}",
        )
    return {
        "lean": TOOLCHAIN,
        "sha256": v.digest(generated.encode()),
        "theorems": len(audited),
        "functions": len(module["declarations"]),
    }
