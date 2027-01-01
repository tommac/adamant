"""BAIFAI's own tools in the image, and what the image was made of.

box/main.bfc, box/make.bfc and box/find.bfc are one program: BAIFAI's compiler, frontend, prover and interpreters (toolchain/baifai, as they are in the release that
toolchain/lock.json names), its native compiler, and the image maker of forge/. The kernel runs it as a job (metal/jobs.bfc). On an image's own sources it makes
that image again. tools/build.py has it do that, and compares every byte with what the build has made.
"""
from __future__ import annotations

import hashlib
import os
from pathlib import Path
import platform

import artifacts
import checked_code
import el0_program as el0
import forge
import metal

ROOT = el0.ROOT
BAIFAI = tuple(f"toolchain/baifai/{n}" for n in ("compact.bfc", "bf2p.bfc", "verifier.bfc", "vm_host.bfc", "compiler.bf2.json"))
LINKS = {"compact": (), "vm_host": (), "bf2p": ("compact",), "verifier": ("vm_host",)}     # in this order; each needs what stands behind it
SOURCES = ("box/main.bfc", "box/make.bfc", "box/find.bfc")
FROM = ("toolchain/native.bfc", "toolchain/native_rt.bfc", "bare/merge.bfc", "bare/target.bfc", "bare/rt.bfc", *(p for p in metal.TARGET if p not in metal.SOURCES), *BAIFAI)
NAME, TOOLS, ARCHIVE = "box.img", "tools.img", "sources.img"      # in a build directory


def recipe(modules: list[str]) -> bytes:
    """What each source is for, one in a line. A file may have more than one use."""
    uses = [("kernel", modules), ("program", el0.SOURCES), ("policy", checked_code.POLICY), ("hot", checked_code.HOT), ("forge", forge.SOURCES), ("metal", metal.SOURCES), ("box", SOURCES),
            ("hal", [f"hal/arm64/{n}" for n in forge.HAL]), ("from", FROM)]
    return "".join(f"{use} {name}\n" for use, names in uses for name in names).encode()


def archive(modules: list[str], root: Path = ROOT) -> bytes:
    """The recipe, and each file of it once, in its order"""
    listed = recipe(modules)
    names = dict.fromkeys(line.split()[1] for line in listed.decode().splitlines() if not line.startswith("hot "))
    return forge.pack({"recipe": listed, **{n: (root / n).read_bytes() for n in names}})


def make(compile_, linked, maker: bytes, root: Path = ROOT) -> bytes:
    """The program, made by the host's compiler and the seeds. `linked(name, source, modules)` compiles a source that names modules with !use."""
    read = lambda p: (root / p).read_bytes()  # noqa: E731
    have = {"compiler": read("toolchain/rebuilt.bf")}
    for name, needs in LINKS.items():
        have[name] = linked(name, read(f"toolchain/baifai/{name}.bfc"), {n: have[n] for n in needs})
    have |= {"merge": compile_("merge", read("bare/merge.bfc")), "forge": maker, "metalc": metal.backend(compile_, root)}
    module = linked("box", b"\n".join(map(read, SOURCES)), have)
    return el0.native(read("toolchain/native.img"), el0.TOOL_MAY, module, el0.runtime(compile_, root))


def _kept(box: bytes, message: bytes) -> Path | None:
    """Where the answer to this very question stands, in the directory that ADAMANT_SELF_BUILDS names. Where every instruction is emulated one answer takes
    about an hour, and the checks of one build ask for the same one up to five times. An Apple silicon Mac takes half a minute and always asks."""
    place = os.environ.get("ADAMANT_SELF_BUILDS")
    if not place or (platform.system(), platform.machine()) == ("Darwin", "arm64"):
        return None
    return Path(place) / f"{hashlib.sha256(box).hexdigest()}.{hashlib.sha256(message).hexdigest()}"


def again(box: bytes, sources: bytes, kind: str, site: bytes = b"", give: tuple[str, ...] = ()) -> dict[str, bytes]:
    """What the program makes of the sources: "digests", a line `SHA-256 LENGTH NAME` for each of its results, and those in `give`"""
    task = {"!": b"make", "kind": kind.encode(), "site.img": site, "give": "".join(f"{n}\n" for n in give).encode()}
    message = sources + forge.pack(task)
    kept = _kept(box, message)
    if kept and kept.is_file():
        return forge.unpack(kept.read_bytes())
    answer = el0.ask(box, message)
    made = forge.unpack(answer)
    if kept:
        kept.parent.mkdir(parents=True, exist_ok=True)
        artifacts.write_atomic(kept, answer)
    return made


def digests(made: dict[str, bytes]) -> dict[str, str]:
    return {name: sha for sha, _, name in (line.split() for line in made["digests"].decode().splitlines())}
