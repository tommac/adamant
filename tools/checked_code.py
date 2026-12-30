"""The kernel's checked machine code, for the program in the image (bare/README.md).

  tools/checked_code.py OUT     writes OUT/checked.txt, a line `NAME PLACE` for each function that the program calls instead of compiling it, and
                                OUT/checked.bin, that code, for harnesses that run the program without the kernel

The places are those of tools/backend.py, whose instructions proof/validate.py and Lean check in the linked image. tools/build.py does the same with
the module that the guest compiler made, and proof/coverage.py reads from the linked program which functions it calls and where.
"""
from __future__ import annotations

from pathlib import Path
import re
import struct
import sys

ROOT = Path(__file__).resolve().parents[1]
for p in ("tools", "proof"):
    if str(ROOT / p) not in sys.path:
        sys.path.insert(0, str(ROOT / p))

import backend  # noqa: E402
import coverage  # noqa: E402

# Everything that decides something. The arithmetic of ciphers and hashes stays out: it runs millions of times in one request, and the program has it from
# BAIFAI's native compiler, which nothing here checks.
POLICY = (
    "kernel/core.bfc", "kernel/capabilities.bfc", "kernel/supervisor.bfc", "kernel/plan9_ns.bfc", "fs/merkle_cow.bfc", "fs/snapshots.bfc", "db/kv_store.bfc",
    "crypto/tls13.bfc", "net/firewall.bfc", "services/beacon/server.bfc", "services/runtime/app_vm.bfc", "services/mcp/control_plane.bfc",
)
# Runs once for each character of a path or a credential, as a checksum: it decides nothing.
HOT = ("fnv64_step",)


def names(root: Path = ROOT) -> list[str]:
    out = [f for m in POLICY for f in re.findall(r"^fn ([a-z0-9_]+)", (root / m).read_text(encoding="utf-8"), re.M)]
    return [f for f in out if f not in HOT]


def listing(offsets: dict[str, int], root: Path = ROOT) -> str:
    return "".join(f"{n} {offsets[n]}\n" for n in names(root))


def machine_code(kernel_asm: str) -> bytes:
    """The instructions that the self-reassembly records of tools/backend.py stand for"""
    records = [int(w, 16) for w in re.findall(r"^\s*\.word 0x([0-9a-f]{8})$", kernel_asm[kernel_asm.index("ops_begin:\n"):], re.M)]
    return b"".join(struct.pack("<I", coverage.encode_record(r, i)) for i, r in enumerate(records))


def main() -> None:
    import bfc
    import build
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    functions, _ = bfc.lower(build.combined_source())
    asm, offsets = backend.lower({"ir_version": 2, "declarations": list(functions.values()), "aliases": {}})
    for name, data in (("checked.txt", listing(offsets).encode()), ("checked.bin", machine_code(asm))):
        path = out / name
        if not path.exists() or path.read_bytes() != data:      # what didn't change isn't built again
            path.write_bytes(data)


if __name__ == "__main__":
    main()
