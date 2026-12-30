#!/usr/bin/env python3
"""Test harness: no arithmetic with a private key is compiled code in the image's program. Its time would depend on the key: it makes public keys and signatures by
asking the kernel, whose assembly does the same steps for every key (tests/security/test_crypto.py measures that and compares both with the references).

    signs.py NATIVE CHECKED.txt PROGRAM.bf RUNTIME.bf"""
from __future__ import annotations

from pathlib import Path
import subprocess
import sys
import tempfile

GIVEN = {"ed_base", "ed_sign", "p256_pub", "p256_sign"}
# All of P-256, which nothing else needs. The arithmetic of Ed25519 is there: receipts are verified with it, and all of that is public.
ARITHMETIC = {"pj_mulg", "pj_addg", "pj_dbl", "p_affine", "mpow_l", "k_loop"}


def main() -> None:
    native, checked, program, runtime = sys.argv[1:5]
    with tempfile.TemporaryDirectory() as d:
        out = Path(d) / "names"
        subprocess.run([native, "--checked", checked, "--names", "--allow", "fs.read,fs.write", program, runtime, str(out)], check=True)
        names = {line.split()[1] for line in out.read_text().splitlines() if line.strip()}
    short = {n.removeprefix("app.") for n in names}
    source = Path(program).with_suffix(".bfc").read_text()
    gone = [n for n in GIVEN | ARITHMETIC if f"\nfn {n}(" not in source]
    if gone:
        sys.exit(f"the program has no function of that name any more: {' '.join(sorted(gone))}")
    left = sorted(short & (GIVEN | ARITHMETIC))
    if left:
        sys.exit(f"compiled, although the kernel has to do it: {' '.join(left)}")
    missing = sorted(n for n in GIVEN if f"given.{n}" not in names)
    if missing:
        sys.exit(f"the kernel is never asked for: {' '.join(missing)}")
    print(f"ok   {len(names)} functions in the program, none of them works with a private key; the kernel does it for {', '.join(sorted(GIVEN))}")


if __name__ == "__main__":
    main()
