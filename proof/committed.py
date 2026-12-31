"""Fail-closed link between the proof a build checks and the proof the repository publishes.

`tools/build.py` proves `target/adamant/AdamantVerified.lean`. `lake build`,
`verify_adamant_paper.py` and every reader check the committed copies
`AdamantProof/Arm64Verified.lean` and `AdamantProof/offsets.json`. Unless they are
byte-identical to what the build generated, the published theorems describe a
different program from the one inside `BOOTAA64.EFI`.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

LEAN = "AdamantProof/Arm64Verified.lean"
OFFSETS = "AdamantProof/offsets.json"


def check(
    root: Path,
    generated_lean: bytes,
    offsets: dict[str, int],
    linked_offsets: dict[str, int],
    update: bool = False,
) -> dict:
    """Compare the committed proof artifacts with this build, or refresh them with `update`.

    `offsets` are the lowering offsets (`target/adamant/offsets.json`); `linked_offsets`
    are read back from the linked ELF and are the ones the generated Lean file uses.
    """
    if offsets != linked_offsets:
        raise ValueError("lowering offsets differ from the linked ELF symbol offsets")
    want = {
        LEAN: generated_lean,
        OFFSETS: (json.dumps(offsets, indent=2) + "\n").encode(),
    }
    stale = [
        rel
        for rel, data in want.items()
        if not (root / rel).is_file() or (root / rel).read_bytes() != data
    ]
    if stale and not update:
        raise ValueError(
            "committed proof artifacts differ from this build: "
            + ", ".join(stale)
            + "; `lake build` and verify_adamant_paper.py would check a different program."
            " Rerun tools/build.py with --update-proof and commit the refreshed files."
        )
    for rel in stale:
        (root / rel).write_bytes(want[rel])
    return {"committed_identical": True, "committed_refreshed": stale}


RECORD = "proof/build_record.json"


def build_record(root: Path, *, modules: list[str], cover: dict, offsets: dict, lean: dict, bridge: dict, efi: dict, site: dict, tests: list[str], max_stack: int) -> dict:
    """The numbers people quote. The paper and the documents take them from this file, never from memory."""
    guest = (root / "toolchain/rebuilt.bf").read_bytes()
    executable = cover["executable"]
    return {
        "schema": 1,
        "modules": len(modules),
        "assembly_files": len(list((root / "hal/arm64").glob("*.S"))),
        "functions": cover["baifai_functions"]["total"],
        "functions_called_from_assembly": cover["baifai_functions"]["called_from_assembly"],
        "functions_called_by_program": cover["baifai_functions"]["called_by_program"],
        "functions_reachable": cover["baifai_functions"]["reachable"],
        "functions_never_called": cover["baifai_functions"]["never_called"],
        "last_function_offset": max(offsets.values()),
        "instruction_words": executable["proven_bytes"] // 4,
        "max_stack_bytes": max_stack,
        "policy_functions": len(bridge["bridged"]),
        "theorems_machine_code": lean["theorems"],
        "theorems_os_invariants": bridge["os_invariant_theorems"],
        "theorems_bridge": bridge["bridge_theorems"],
        "baifai_tests": len(tests),
        "guest_compiler_bytes": len(guest),
        "guest_compiler_sha256": hashlib.sha256(guest).hexdigest(),
        "executable_bytes": executable["bytes"],
        "executable_bytes_proven": executable["proven_bytes"],
        "executable_bytes_proven_and_reachable": executable["proven_and_reachable_bytes"],
        "executable_bytes_trusted": executable["trusted_bytes"],
        "executable_bytes_program": executable["program_bytes"],
        "executable_bytes_supervisor": executable["supervisor_bytes"],
        "executable_bytes_assembly": executable["assembly_bytes"],
        "executable_permille_proven": executable["proven_permille"],
        "assembly_functions_trusted": cover["assembly_functions"],
        "data_bytes_trusted": cover["sections"][".rodata"]["trusted_bytes"],
        "code_sha256": cover["code_sha256"],
        "program_sha256": cover["program"]["sha256"],
        "coverage_sha256": hashlib.sha256(json.dumps(cover, sort_keys=True).encode()).hexdigest(),
        "payload_bytes": efi["payload_bytes"],
        "payload_sha256": efi["payload_sha256"],
        "efi_bytes": efi["efi_bytes"],
        "efi_sha256": efi["efi_sha256"],
        "factory_volume_bytes": site["factory_cow_bytes"],
        "factory_volume_root": site["merkle_root_sha256"],
    }


def check_record(root: Path, facts: dict, update: bool = False) -> dict:
    """The committed record must be this build's, or is refreshed with `update`."""
    path, text = root / RECORD, json.dumps(facts, indent=2) + "\n"
    current = path.is_file() and path.read_text() == text
    if not current and not update:
        raise ValueError(f"{RECORD} describes another build; rerun tools/build.py with --update-proof and commit the refreshed files")
    if not current:
        path.write_text(text)
    return {"path": RECORD, "sha256": hashlib.sha256(text.encode()).hexdigest(), "refreshed": not current}
