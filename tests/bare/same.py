#!/usr/bin/env python3
"""The program of the image and the same sources as WebAssembly have to give the same bytes: same.py UNITS.img [SCENARIO[:PART] ...]

BAIFAI has two code generators here, one for ARM64 and one for WebAssembly, and the program calls the kernel's checked machine code where the module has
its own. Every scenario of wasm/tests/scenarios.py runs on both, with the same root key, random bytes and times. After every request the answer, the
registers, the live volume and the drafts must be equal, but for what the two hosts tell the program about themselves (HOSTS). Fuzz scenarios have no
end; FUZZ requests of each are played."""
from __future__ import annotations

from concurrent.futures import ProcessPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import struct
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.dont_write_bytecode = True
sys.path[:0] = [str(HERE), str(ROOT / "wasm"), str(ROOT / "wasm/tests"), str(ROOT / "tools"), str(ROOT / "tests/security")]
SCENARIOS = ["boot", "second", "says", "clear", "wrong", "owner", "snapx", "tail9", "fac", "acp", "admrw", "mcp2"] + [f"mcp1:{i}" for i in (0, 1, 2, 9)] + [
    f"{name}:{i}" for name, n in (("web", 5), ("admro", 3), ("seals", 4), ("drafts", 4), ("finds", 3), ("limited", 7), ("args", 3), ("walks", 3), ("power", 3)) for i in range(n)]
FUZZ, HZ = 1500, 1_000_000
HOSTS = {"supervisor's facts and slot": (2192, 2272)}      # registers
SEALS, NODE, SEED, KEY, IID = 1136, 2272, bytes(range(48)), hashlib.sha256(b"same").digest(), "i-0123456789abcdef0"


def module(out: Path) -> Path:
    import build
    kernel = [ROOT / f"{m}.bfc" for m in build.KERNEL]
    shim = out / "same_shim.bfc"
    out.mkdir(parents=True, exist_ok=True)
    text = (ROOT / "bare/machine.bfc").read_text(encoding="utf-8")
    shim.write_text("\n".join(re.search(rf"^fn {n}\(\).*$", text, re.M)[0] for n in ("keeps_orders", "has_bench", "uart_hello", "uart_live")) + "\n", encoding="utf-8")
    hal = [ROOT / f"wasm/{m}.bfc" for m in build.HAL if m not in ("tab", "site", "ui")]
    build.compile_module("same", kernel + hal + [ROOT / f for f in ("wasm/record.bfc", "wasm/catalog.bfc", "bare/text.bfc", "bare/site.bfc", "bare/tools.bfc")] + [shim], out)
    return out / "same.wasm"


def parts(state: bytes) -> list[bytes]:
    out, at = [], 88
    for n in struct.unpack_from("<20I", state, 8):
        out.append(state[at:at + n])
        at += n
    regs = bytearray(out[0])
    for a, b in HOSTS.values():
        regs[a:b] = bytes(b - a)
    return [bytes(regs), out[1], out[2]]


def play(job: tuple[str, str, str]) -> tuple[str, int, str]:
    name, wasm, image = job
    os.environ.setdefault("BARE_CPU", "hvf")
    import native
    import port
    import scenarios
    kind, _, part = name.partition(":")
    native.os.urandom = lambda n: SEED[:n]
    both = [port.WasmRpc(Path(wasm)), native.Rpc(Path(image))]
    sha = hashlib.sha256(Path(wasm).read_bytes()).digest()

    class Same:                 # both name the same image in what they store
        def __getattr__(self, k):
            return getattr(hashlib, k)

        @staticmethod
        def sha256(b=b""):
            return type("D", (), {"digest": staticmethod(lambda: sha)}) if len(b) > 100_000 else hashlib.sha256(b)

    native.hashlib = Same()
    disks = [b"", b""]
    for r in both:
        r("boot", b"", SEED, IID, "0", KEY + bytes(40))
    uart = [r("uart") for r in both]
    if uart[0] != uart[1]:
        return name, 0, f"console: {uart[0]!r} and {uart[1]!r}"
    a, b = (r("state") for r in both)       # seals of a machine with a disk outlive a restart, and so does the key by which others know it; those of a tab don't (km_seals): use the same ones
    both[0]("load", a[:88 + SEALS] + b[88 + SEALS:88 + SEALS + 32] + a[88 + SEALS + 32:88 + NODE] + b[88 + NODE:88 + NODE + 96] + a[88 + NODE + 96:])
    now, done, resp = HZ, 0, None
    token = re.search(r"token=(\S+)", uart[0])[1]

    def ask(req: bytes, tls: int) -> list[bytes]:
        return [r("ask", bytes(req), tls, str(now), 0)[0] for r in both]

    st = json.loads(json.loads(ask(scenarios.tool("status", {"full": True}, None), 1)[0].split(b"\r\n\r\n", 1)[1])["result"]["content"][0]["text"])
    pub = both[0]("state")[88 + 480:88 + 545]
    gen = scenarios.play(kind, int(part or 0), token, st["service_handlers"], pub)
    while done < (FUZZ if kind == "fuzz" else 1 << 30):
        try:
            req = gen.send(resp)
        except StopIteration:
            break
        now += int(getattr(req, "after", 0.01) * HZ)
        if isinstance(req, scenarios.UsedUp):
            for r in both:
                s = bytearray(r("state"))
                s[88 + 936:88 + 944] = s[88 + 944:88 + 952]
                r("load", bytes(s))
        got = ask(req, 0 if isinstance(req, scenarios.Clear) else 1)
        done += 1
        a, b = (parts(r("state")) for r in both)
        for what, x, y in [("answer", *got), *zip(("registers", "live volume", "drafts"), a, b)]:
            if x != y:
                i = next((i for i in range(min(len(x), len(y))) if x[i] != y[i]), min(len(x), len(y)))
                return name, done, f"{what} at {i} of {len(x)} and {len(y)} after {bytes(req)[:300]!r}:\n   wasm  {x[max(0, i - 80):i + 120]!r}\n   arm64 {y[max(0, i - 80):i + 120]!r}"
        resp = got[0]
    for r in both:
        r.close()
    return name, done, ""


def main() -> int:
    image, only = sys.argv[1], sys.argv[2:]
    wasm = module(ROOT / "target/bare/same")
    jobs = [n for n in SCENARIOS + [f"fuzz:{s}" for s in range(11, 17)] if not only or n in only or n.partition(":")[0] in only]
    bad = total = 0
    with ProcessPoolExecutor(4) as pool:
        for name, n, why in pool.map(play, [(j, str(wasm), image) for j in jobs]):
            total, bad = total + n, bad + bool(why)
            if why:
                print(f"FAIL {name} request {n}: {why}", flush=True)
    print(f"{len(jobs)} scenarios, {total} requests on ARM64 and as WebAssembly: {bad} differ")
    return bad > 0


if __name__ == "__main__":
    sys.exit(main())
