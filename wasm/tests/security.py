#!/usr/bin/env python3
"""Run the adversarial suites of the ARM64 kernel (tests/security) against the wasm module.

  security.py MODULE.wasm [-j N] [pattern ...]

MODULE is the module that check.py builds from tests/units.bfc. The suites run unchanged on port.py. What cannot apply to a
browser tab is listed below with the reason; what the port does differently has its own test here (port_*).
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import hmac
import importlib
from pathlib import Path
import random
import re
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SUITES = ("test_authz_matrix", "test_control_plane", "test_credentials", "test_drafts", "test_services", "test_http", "test_integration", "test_regressions", "test_storage", "test_crypto")
OTHER_SUITES = {
    "test_arch": "exception levels, page tables and image layout of the ARM64 build",
    "test_client": "tools/adamant_client.py talks TLS to a simulated network card",
    "test_network": "Ethernet, ARP, TCP",
    "test_tls": "TLS records and handshake; in a tab the browser or the relay ends TLS",
}
RING = "the port keeps refusals in a ring of their own, see port_l04_*"
DEVICE = "the NVMe controller, its queues, cache and power cuts; the page stores disk and floor in one IndexedDB transaction, see tests/page.mjs"
FIRMWARE = "UEFI variables; the page keeps root key and floor in one record"
PRIMITIVE = "calls a primitive or a calling convention the port does not have, see port_m12_*"
SKIP = {
    "test_l04_every_refused_change_names_its_actor": RING, "test_l04_refusals_cannot_push_out_the_log": RING, "test_l04_slow_refusals_cannot_push_out_the_log": RING,
    "test_h13_the_digest_is_that_of_the_running_code": "hashes ARM64 machine code; the port publishes the digest of the handler's source",
    "test_h08_fuel_and_isolation_failures_are_reported": "there is no EL0 to be missing",
    "test_h03_failed_attempts_are_limited_per_peer": "a tab has one peer, so one budget: port_h03_failed_attempts_are_limited",
    "test_m04_a_request_may_arrive_in_pieces": "TCP segments",
    "test_m04_fuzz_over_the_wire_leaves_the_machine_alive": "TCP segments",
    "test_c01_a_refused_volume_is_reported_and_leaves_no_way_in": "reads the raw disk with struct; port_c01_a_refused_volume_leaves_no_way_in does the same",
    **{f"test_h16_{n}": DEVICE for n in (
        "completions_must_match_the_command", "an_error_status_fails_the_command", "a_late_completion_is_not_the_next_answer",
        "no_answer_stops_the_controller_before_its_memory_is_reused", "capabilities_are_checked_before_use",
        "a_disk_that_disappears_does_not_free_the_machine", "small_queues_wrap", "command_ids_are_not_reused_soon",
        "a_controller_that_works_again_is_used_again", "one_failed_read_does_not_cost_the_volume")},
    **{f"test_m15_{n}": DEVICE for n in ("an_acknowledged_commit_survives_a_power_cut", "a_failed_flush_fails_the_commit", "a_write_the_device_dropped_is_noticed")},
    **{f"test_m16_{n}": DEVICE for n in (
        "power_cut_at_every_step_of_a_commit", "power_cut_at_every_step_of_the_first_commit", "power_cut_at_every_step_of_a_snapshot",
        "power_cut_at_every_step_of_a_restore", "power_cut_at_every_step_of_a_reservation", "a_failed_write_at_any_step_of_a_reservation", "a_failed_write_at_any_step_of_a_commit", "a_failed_write_at_any_step_of_a_snapshot",
        "a_failed_write_at_any_step_of_a_restore")},
    **{f"test_m18_{n}": "GPT and block addresses" for n in ("a_foreign_disk_is_not_written", "a_namespace_we_cannot_address_is_refused", "no_write_outside_our_partition")},
    "test_r4_a_failed_commit_cannot_come_back_under_the_number_of_a_later_one": "fails a flush of the NVMe controller; port_r4_* does the same with a volume the page could not store",
    "test_h02_floor_is_raised_at_the_next_boot_without_runtime_services": FIRMWARE, "test_h02_floor_is_raised_at_the_next_boot_without_an_attributes_table": FIRMWARE,
    "test_c01_an_unreadable_or_malformed_variable_is_not_a_first_boot": FIRMWARE, "test_c01_power_cut_between_the_two_variables_of_a_first_boot": FIRMWARE,
    "test_c01_a_variable_store_that_refuses_the_key": FIRMWARE,
    "test_h01_new_instance_clears_format_1_secrets": "the ARM64 disk layout; a disk image of format 1 is refused whole, see port_m20_*",
    "test_m20_the_factory_volume_is_what_the_format_says": "a new tab has no disk with a factory volume on it, see port_m20_*",
    "test_c01_the_image_names_itself_in_every_volume": "reads the EFI image, see port_c01_the_module_names_itself_in_every_volume",
    "test_h07_attestation_is_domain_separated_and_bounded": "boots the key schedule of the image; test_h07_signatures_are_separated_from_tls covers the prefix and the bounds",
    "test_h07_every_key_is_its_own": "boots the key schedule of the image, see port_h07_every_key_is_its_own",
    "test_h18_no_usable_source_means_no_boot": "UEFI and RNDR", "test_h18_either_source_seeds_and_nothing_is_left_behind": "UEFI and RNDR",
    "test_h18_generator_erases_its_key_and_matches_its_definition": "the generator of the image",
    "test_h18_ecdsa_nonce_is_fresh_and_verifies_elsewhere": "the port signs with the deterministic nonce of RFC 6979 alone, see port_m11_*",
    "test_m11_vectors_p256_rfc6979": PRIMITIVE, "test_m11_p256_matches_the_reference_on_random_and_edge_inputs": PRIMITIVE,
    "test_m12_vectors_hash_hmac_hkdf": PRIMITIVE, "test_m12_vectors_chacha20_poly1305": PRIMITIVE, "test_m12_vectors_x25519_ed25519": PRIMITIVE,
    "test_m12_every_length_around_every_block_boundary": PRIMITIVE, "test_m12_aead_refuses_changes_and_absurd_lengths_without_writing": PRIMITIVE,
    "test_m12_hkdf_label_bounds": PRIMITIVE, "test_m12_secrets_stay_on_the_stack": PRIMITIVE,
    **{f"test_m11_{n}": "traces ARM64 instructions; the port makes no claim of constant time" for n in (
        "data_independent_timing_survives_a_service", "p256_public_key_is_constant_time", "ecdsa_is_constant_time", "x25519_is_constant_time",
        "ed25519_is_constant_time", "symmetric_primitives_and_tag_checks_are_constant_time")},
}

TAB = ("test_h03_failed_attempts_are_limited_per_peer",)         # a reason that holds in a tab only: on the program of ../../bare these run


def refusals(m) -> dict:
    log = m.mcp("audit_logs", token=m.token).data
    return {**log, "refusals": log["refusals"]["entries"]}


# --- where the port differs on purpose
def port_l04_every_refused_change_names_its_actor():
    from test_control_plane import ALL_NS, P_audit, SPEC, check, forge, prepare, word
    m = prepare()
    cap, n = forge(m, word(0, ALL_NS)), 0
    who = int(cap[20:28], 16)
    for op in SPEC:
        if not P_audit(op) or op.owner:
            continue
        before = refusals(m)
        st = op.call(m, token=cap)
        after = refusals(m)
        new = [e for e in after["refusals"] if e["seq"] > max((x["seq"] for x in before["refusals"]), default=0)]
        check(st == 403 and [(e["status"], e["principal"]) for e in new] == [(403, who)], f"{op.name}: {st}, recorded {new}")
        check(after["entries"] == before["entries"], f"{op.name}: a refusal reached the ring of changes")
        n += 1
    check(n > 30, f"only {n} operations")
    check(m.mcp("put_file", {"path": "/x", "content": "x"}).status == 401, "an anonymous change")
    new = max(refusals(m)["refusals"], key=lambda e: e["seq"])
    check((new["principal"], new["status"]) == (0, 401), f"recorded as {new}")


def port_l04_refusals_cannot_push_out_the_log():
    from test_control_plane import check, prepare
    m = prepare()
    check(not m.mcp("put_file", {"path": "/evidence.txt", "content": "x"}, token=m.token).error, "the change to be remembered")
    before = refusals(m)
    first = max((e["seq"] for e in before["refusals"]), default=0)
    for _ in range(100):
        check(m.mcp("put_file", {"path": "/x", "content": "x"}).status == 401, "an anonymous change")
    log = refusals(m)
    check(log["entries"] == before["entries"], "refusals changed the record of the changes")
    check(sorted(e["seq"] for e in log["refusals"]) == list(range(first + 85, first + 101)), "not the sixteen newest refusals")
    check(log["denials_not_recorded"] == 0, "every refusal is recorded")


def port_r4_a_failed_commit_cannot_come_back_under_the_number_of_a_later_one():
    from test_storage import OWNER, check, cf, commit, expect_refused, keys, mode, newest, owned, page, put_bank, ring
    m = owned()
    target = 3 - newest(m)
    m.mcp("put_file", {"path": "/index.html", "content": "withdrawn"}, token=OWNER)
    before = m.packed                       # the module makes the volume, and the browser does not store it
    failed = m.rpc("bytes", "x_commit", before)[8:]
    m.rpc("load", failed)
    lost = m.packed[slice(*[(at, at + n) for at, n in m.parts()][6 + target])]
    m.rpc("load", before)
    m.mcp("put_file", {"path": "/index.html", "content": "good"}, token=OWNER)
    check(commit(m), "the next commit")
    good = bytes(ring(m, target))
    check(cf.parse_header(lost)["generation"] == cf.parse_header(good)["generation"] and lost != good[: len(lost)], "the two volumes have different numbers: nothing is tested")
    cf.check(lost, target, keys(m))         # sound in itself
    put_bank(m, target, lost)
    m.reboot()
    check(page(m) != b"withdrawn", "a commit that failed replaced the one that succeeded")
    expect_refused(m, cf.ROLLBACK)
    put_bank(m, target, good)
    m.reboot()
    check(page(m) == b"good" and mode(m) == (1, 0), "the real volume is refused")


def port_h03_failed_attempts_are_limited():
    from test_credentials import OWNER, check, forget_failures, limited, tries, works
    from harness import Machine
    m = Machine()
    m.claim()
    got = tries(m, 14, lambda i: works(m, f"wrong-token-number-{i:04}"))
    check(limited(got, 14), f"answers to fourteen wrong tokens: {got}")
    check(works(m, OWNER) == 429 and m.http("GET", "/")[0] == 200, "after too many failures")
    forget_failures(m)
    check(works(m, OWNER) == 200, "the limit never ends")
    inline = "cap_" + "0" * 32 + "_" + "0" * 32
    got = tries(m, 12, lambda i: m.acp(1, seal=inline.replace("0", f"{i % 9 + 1}"))[0])
    check(limited(got, 12), f"seals inside ACP frames are not limited: {got}")


def port_c01_a_refused_volume_leaves_no_way_in():
    import cow_format as cf
    from test_storage import OWNER, Machine, check, newest, owned, ring
    from port import FLOOR, Port
    m = owned()
    # Only the browser build keeps its banks in one image; on a disk they have their own blocks (tests/bare/disk.py).
    image = ("a disk image of format 1",) if Port.module.suffix == ".wasm" else ()
    good, at = bytes(m.disk), cf.BANK_LBA[newest(m)] * 512
    for what in ("a header byte", "a payload byte", "an audit record", "the sealed credentials", "a floor above the disk", *image):
        m.disk.load(good)
        floor = m.nvram[FLOOR]
        if what.startswith("a floor"):
            m.nvram[FLOOR] = (7, (int.from_bytes(floor[1][:8], "little") + 1).to_bytes(8, "little") + floor[1][8:])
        elif what.startswith("a disk"):
            m.disk = type("Old", (), {"__bytes__": lambda _: b"ADMNTDSK" + good[8:]})()
        else:
            m.disk[at + {"a header": 0x18, "a payload": cf.DATA_OFF + 5, "an audit": cf.AUDIT_OFF + 0x20, "the sealed": cf.SEAL_OFF + 0x40}[" ".join(what.split()[:2])]] ^= 1
        disk = bytes(m.disk)
        m.reboot()
        s = m.mcp("status", {"full": True}).data
        want = "bad-mac" if "header" in what else "bad-layout" if "format 1" in what else "rollback" if "floor" in what else "bad-digest"
        check(s["storage"] == "rejected" and cf.REASONS[s["storage_reason"]] == want and s["durable"] is False, f"{what}: {s['storage']}, {cf.REASONS[s['storage_reason']]}")
        check(m.bootstrap_token() is None and m.state("ST_AUTH_MODE") == 0 and not any(m.state_bytes("ST_ROOT_VERIFIER", 32)), f"{what}: the console opens the machine")
        for token in (OWNER, "A" * 43, ""):
            check(m.http("POST", "/_adamant/commit", {}, token=token)[0] in (401, 403, 429), f"{what}: token {token!r} works")
        check(m.http("GET", "/")[0] == 200 and bytes(m.disk) == disk, f"{what}: the refused disk was changed")
        m.nvram[FLOOR] = floor
        m.disk = type(owned().disk)(good)
    m.reboot()
    check(m.mcp("commit", token=OWNER).error is False and ring(m, newest(m))[:8] == cf.MAGIC, "the untouched disk is refused")


def port_c01_the_module_names_itself_in_every_volume():
    import cow_format as cf
    from port import Port
    from test_storage import OWNER, check, owned, ring
    m = owned()
    want = hashlib.sha256(Port.module.read_bytes()).digest()
    check(f"[IMAGE] sha256={want.hex()}" in m.uart, "the console does not name the module")
    check(not m.mcp("snapshot_create", token=OWNER).error, "snapshot")
    for bank in (cf.BANK_RING_A, cf.BANK_RING_B, cf.BANK_SNAP0):
        check(cf.parse_header(ring(m, bank))["image_sha256"] == want, f"bank {bank:#x} names another image")


def port_m20_the_shared_vectors_and_the_factory_volume():
    """The port writes what tools/cow_format.py writes, and starts from the factory volume that tools/default_fs.py builds."""
    import json
    import cow_format as cf
    import default_fs
    from harness import Machine, check
    from port import Port, Rpc
    rpc = Rpc(Port.module)
    factory = default_fs.build_factory_cow_bytes()
    for path, content in cf.files(factory).items():         # the port reads it
        check(rpc("bytes", "rec_data", factory, rpc("call", "ino_find", factory, path.encode())) == content, f"{path} in the factory volume")
    check(rpc("bytes", "vol_digest", factory) == cf.parse_header(factory)["digest"] and int(rpc("call", "vol_structure", bytes(32), factory, "1")) == 1, "digest and structure")
    built = rpc("bytes", "x_factory")                       # and builds the same from its own files: the start page of a tab has another text
    spec = cf.Spec({p: (default_fs.MIME_BY_EXT[Path(p).suffix], c, default_fs.fnv64(c)) for p, c in cf.files(built).items()})
    want = cf.build_portable(spec)
    check(built == want[: len(built)] and not any(want[len(built):]), "the factory volume of the port is not what the tools build from the same files")
    check(set(cf.files(built)) == set(cf.files(factory)), "other files than the ARM64 factory volume")
    v = json.loads((ROOT / "tests/cow_format_vectors.json").read_text())
    check(v == cf.vectors(), "the vectors are out of date")
    m, keys = Machine(boot=False), cf.derive_keys(bytes.fromhex(v["root_key"]))
    m.nvram[port_seal()] = (3, bytes([1, *bytes(7)]) + bytes.fromhex(v["root_key"]))
    m.boot()
    check((m.state_bytes("ST_SEAL_KMAC", 32), m.state_bytes("ST_SEAL_KENC", 32), m.state_bytes("ST_SEAL_KAUD", 32)) == (keys.mac, keys.enc, keys.aud) ==
          tuple(bytes.fromhex(v["keys"][k]) for k in ("mac", "enc", "aud")), "keys")
    check(int(rpc("call", "cow_root_pack", "1", "4", "0", "3")) & (1 << 64) - 1 == int(v["root_pack(gen=1,inodes=4,kvs=0,snaps=0,cfg=1)"], 16), "metadata word")
    record = struct.pack("<QQQII80sQQ", 1, 2, 0, 200, 5, b"hello", 1, 7)
    check(rpc("bytes", "aud_link", keys.aud, bytes(32), record).hex() == v["audit_link(zero, record)"], "audit chain")
    plain = struct.pack("<IIQ32s32s48x", 1, 3, 0, b"\x11" * 32, b"\x22" * 32)
    check(rpc("bytes", "seal_blk", keys.enc, b"\x33" * 32, plain, "1", "5").hex() == v["sealed_credentials"], "sealed credentials")
    spec = cf.Spec({"/a.txt": (9, b"hello", 0xA430D84680AABD0B)}, {"k": (3, b"v")}, generation=0x8001, kv_reserved=4099)
    snap = cf.build_portable(spec, cf.BANK_SNAP0 + 2, keys)
    check(hashlib.sha256(snap).hexdigest() == v["snapshot2_sha256"], "snapshot vector")
    verdict = lambda vol, bank: int(m.rpc("call", "x_bank", m.rpc("state"), vol, str(bank)))
    check(verdict(snap, cf.BANK_SNAP0 + 2) == cf.OK and verdict(snap, cf.BANK_SNAP0 + 1) == cf.BAD_MAC, "the port does not read a snapshot the tools wrote")
    m.disk[cf.BANK_LBA[cf.BANK_RING_A] * 512 : cf.BANK_LBA[cf.BANK_RING_A] * 512 + len(factory)] = factory
    m.reboot()                                              # a disk with nothing but the factory volume is a new machine
    check((m.state("ST_STORAGE_MODE"), m.state("ST_AUTH_MODE")) == (1, 1) and cf.files(m.volume(0)) == cf.files(built), "the factory volume does not start")
    m.claim()
    m.reboot()
    check(m.http("GET", "/_adamant/status", token=m.token)[0] == 200, "the first commit over a factory volume")


def port_seal():
    from port import SEAL
    return SEAL


def port_h07_every_key_is_its_own():
    from harness import Machine, check
    from cryptolib import P256_N, p256_pub
    seen = set()
    for _ in range(2):
        m = Machine()
        keys = [m.state_bytes(n, 32) for n in ("ST_CAP_KEY", "ST_ATT_EXP", "ST_ATT_PUB", "ST_TLS_P256_PRIV", "ST_SEAL_KMAC", "ST_SEAL_KENC", "ST_SEAL_KAUD")]
        check(all(map(any, keys)) and not seen & set(keys), "a key is missing or shared")
        seen |= set(keys)
        check(len(seen) % len(keys) == 0, "two keys are the same")
        d = int.from_bytes(m.state_bytes("ST_TLS_P256_PRIV", 32), "big")
        check(0 < d < P256_N and p256_pub(d) == m.state_bytes("ST_TLS_P256_PUB", 65), "P-256 key pair")


def port_m12_primitives_match_the_references():
    import cryptolib as C
    import port
    rpc, data = port.Rpc(port.Port.module), lambda n, s=1: random.Random(s * 1000003 + n).randbytes(n)
    fn = lambda name, *a: rpc("bytes", name, *a)
    for n in [*range(0, 200), 255, 256, 257, 1000, 4095, 4096, 4097]:
        m = data(n)
        C.check(fn("sha256", m) == hashlib.sha256(m).digest(), f"SHA-256 of {n} bytes")
        C.check(fn("sha512", m) == hashlib.sha512(m).digest(), f"SHA-512 of {n} bytes")
        C.check(fn("hmac", m, m) == hmac.digest(m, m, "sha256"), f"HMAC with key and message of {n} bytes")
    for n in [*range(0, 131), 1023, 1024, 1025]:                # the nonce is always 0: every key is used once
        k, aad, m = data(32, n + 5), data(n % 37, 2), data(n, 3)
        ct = fn("chacha", k, "1", m)
        C.check(ct + fn("aead_tag", k, aad, ct) == C.aead_seal(k, bytes(12), aad, m), f"AEAD of {n} bytes with {len(aad)} of additional data")
    ff = b"\xff" * 16
    for k, m, want in (                                         # RFC 8439 A.3 #7 - #11: carries and the final reduction
        (b"\2" + bytes(31), ff, "03" + "00" * 15), (b"\2" + bytes(15) + ff, b"\2" + bytes(15), "03" + "00" * 15),
        (b"\1" + bytes(31), ff + b"\xf0" + b"\xff" * 15 + b"\x11" + bytes(15), "05" + "00" * 15),
        (b"\1" + bytes(31), ff + b"\xfb" + b"\xfe" * 15 + b"\1" * 16, "00" * 16), (b"\2" + bytes(31), b"\xfd" + b"\xff" * 15, "fa" + "ff" * 15)):
        C.check(fn("poly1305", k, m).hex() == want, f"Poly1305 edge vector {want}")


def port_m11_p256_matches_the_reference():
    import cryptolib as C
    import port
    rpc, rnd = port.Rpc(port.Port.module), random.Random(6979)
    for k in (1, 2, 3, 4, 15, 16, 17, 2**64 - 1, 2**64, 2**64 + 1, 2**128, 2**192, 112233445566778899, C.P256_N - 1, C.P256_N - 2, C.P256_N // 2):
        C.check(rpc("bytes", "p256_pub", k.to_bytes(32, "big")) == C.p256_pub(k), f"[k]G for k = {k:x}")
    for i in range(12):
        d, msg = rnd.randrange(1, C.P256_N), rnd.randbytes(i * 17)
        sig = rpc("bytes", "p256_sign", d.to_bytes(32, "big"), msg)
        C.check(C.der_rs(sig) == C.rfc6979(d, msg) and C.p256_verify(C.p256_pub(d), msg, sig), f"signature {i}")


OWN = [n for n in list(globals()) if re.match(r"port_[a-z]\d\d_", n)]


def discover() -> list[tuple[str, str]]:
    return [(s, n) for s in SUITES for n in re.findall(r"^def (test_\w+)", (ROOT / f"tests/security/{s}.py").read_text(), re.M)] + [("security", n) for n in OWN]


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("module", type=Path)
    ap.add_argument("-j", type=int, default=3)
    ap.add_argument("--child", nargs=2, help=argparse.SUPPRESS)
    ap.add_argument("patterns", nargs="*")
    a = ap.parse_args()
    if a.child:
        sys.path.insert(0, str(HERE))
        import port
        port.install(a.module.resolve())
        suite, name = a.child
        (globals()[name] if suite == "security" else getattr(importlib.import_module(suite), name))()
        return 0
    found = {p.stem for p in (ROOT / "tests/security").glob("test_*.py")}
    if found != set(SUITES) | set(OTHER_SUITES):
        raise SystemExit(f"suites nobody decided about: {found ^ (set(SUITES) | set(OTHER_SUITES))}")
    tests = discover()
    if gone := set(SKIP) - {n for _, n in tests}:
        raise SystemExit(f"skipped tests that no longer exist: {gone}")
    if a.module.suffix != ".wasm":
        for name in TAB:
            del SKIP[name]
    tests = [t for t in tests if not a.patterns or any(p in "::".join(t) for p in a.patterns)]
    skipped = [t for t in tests if t[1] in SKIP]
    todo = [t for t in tests if t[1] not in SKIP]

    def run(t):
        try:
            p = subprocess.run([sys.executable, "-B", __file__, str(a.module), "--child", *t], text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=1800)
            return t, p.returncode, p.stdout
        except subprocess.TimeoutExpired:
            return t, 124, "no end after 1800 s"

    failed = 0
    with ThreadPoolExecutor(a.j) as pool:
        for (suite, name), rc, out in pool.map(run, todo):
            failed += rc != 0
            print(f"{'FAIL' if rc else 'ok  '} {suite}::{name}", flush=True)
            if rc:
                print("      " + "\n      ".join(out.strip()[-3000:].splitlines()[-12:]), flush=True)
    for suite, name in skipped:
        print(f"skip {suite}::{name}: {SKIP[name]}")
    print(f"security suites on the port: {len(todo) - failed} passed, {failed} failed, {len(skipped)} do not apply; whole suites that do not apply: {', '.join(OTHER_SUITES)}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
