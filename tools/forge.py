"""The image and the disk, made by a program written in BAIFAI (forge/*.bfc): the kernel's instructions, the assembler and linker for hal/arm64, the EFI file, the
first volume and the disk. No other assembler, linker or packager takes part.

The program is laid on BAIFAI's native compiler, whose reader of modules it uses, and runs as tools/el0_program.py runs that compiler: at EL0, with one message in and
one answer out, and nothing else in reach. tools/build.py compares every byte with what clang, lld, llvm-objcopy and the Python packager give for the same sources.
"""
from __future__ import annotations

from pathlib import Path
import struct

import el0_program as el0

ROOT = el0.ROOT
SOURCES = tuple(f"forge/{n}.bfc" for n in ("main", "asm", "arm64", "kernel", "disk"))
HAL = ("state.inc", "boot.S", "mmu.S", "exceptions_psci.S", "crypto_runtime.S", "p256.S", "tls13.S", "uefi_entropy.S", "uefi_seal.S", "nvme_cow.S", "el0.S", "ena.S", "net_dual.S", "timer.S", "program.S", "jobs.S")
NAME = "forge.img"      # in a build directory
UNITS = ("boot.S", "kernel.S", "default_site.S")


def pack(files: dict[str, bytes]) -> bytes:
    return b"".join(struct.pack("<I", len(n.encode())) + n.encode() + struct.pack("<I", len(b)) + b for n, b in files.items())


def unpack(data: bytes) -> dict[str, bytes]:
    out, i = {}, 0
    while i < len(data):
        n, = struct.unpack_from("<I", data, i)
        name, i = data[i + 4 : i + 4 + n].decode(), i + 4 + n
        k, = struct.unpack_from("<I", data, i)
        out[name], i = data[i + 4 : i + 4 + k], i + 4 + k
    return out


def make(compile_, root: Path = ROOT, extra: bytes = b"") -> bytes:
    """The program, compiled with the seeds, which tools/el0_program.py makes again from their sources in every build."""
    read = lambda p: (root / p).read_bytes()  # noqa: E731
    seed = read("toolchain/merge.img")
    base = el0.merge(seed, read("toolchain/native.bfc"), read("bare/target.bfc"))
    source = el0.merge(seed, base, b"\n".join(map(read, SOURCES)) + extra).replace(b"!bf2 native", b"!bf2 forge", 1)
    return el0.native(read("toolchain/native.img"), el0.TOOL_MAY, compile_("forge", source), el0.runtime(compile_, root))


def ask(tool: bytes, task: str, files: dict[str, bytes]) -> dict[str, bytes]:
    return unpack(el0.ask(tool, pack({**files, "!": task.encode()})))


def hal(root: Path = ROOT) -> dict[str, bytes]:
    return {n: (root / "hal/arm64" / n).read_bytes() for n in HAL}


def kernel(tool: bytes, module: bytes, source: bytes) -> tuple[bytes, dict[str, int]]:
    """(kernel.S, where each function starts) from the module of the guest compiler. The source gives the order."""
    out = ask(tool, "kernel", {"kernel.bf": module, "kernel.bfc": source})
    return out["kernel.S"], {n: int(at) for n, at in (line.split() for line in out["offsets"].decode().splitlines())}


def link(tool: bytes, files: dict[str, bytes], units: tuple[str, ...] = UNITS) -> tuple[bytes, dict[str, int]]:
    """(what the firmware loads at 0x1000, the address of each name)"""
    out = ask(tool, "link " + " ".join(f'"{u}"' for u in units), files)
    return out["image"], {n: int(at) for n, at in (line.split() for line in out["symbols"].decode().splitlines())}


def efi(tool: bytes, payload: bytes, kind: str) -> bytes:
    return ask(tool, f"efi {kind}", {"image": payload})["efi"]


def volume(tool: bytes, site: dict[str, bytes]) -> bytes:
    return ask(tool, "volume", site)["volume"]


def disk(tool: bytes, efi_: bytes, licence: bytes, first: bytes = b"", size: int = 256 << 20) -> bytes:
    """A disk of 256 MiB, or of 1 GiB for a snapshot at the cloud"""
    parts, whole = ask(tool, "disk" if size == 256 << 20 else "disk gigabyte", {"efi": efi_, "LICENSE": licence, "volume": first}), bytearray(size)
    for name, data in parts.items():
        at = int(name.removeprefix("@"))
        whole[at : at + len(data)] = data
    return bytes(whole)
