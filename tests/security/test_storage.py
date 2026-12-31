"""Persistent storage against whoever can read or write the disk, a misbehaving NVMe device, and power cuts
(C-01, H-01, H-02, H-15, H-16, M-15, M-16, M-17, M-18, M-20, L-04)."""
import hashlib
import json
import struct
import zlib

from unicorn.arm64_const import UC_ARM64_REG_X21

from harness import *
import cow_format as cf
from sim import _guid

OWNER = "owner-token-for-the-storage-suite"
PAGE = b"<h1>the owner's page</h1>"
GUID = _guid(cf.VENDOR_GUID)
SEAL, FLOOR = (GUID, cf.SEAL_NAME), (GUID, cf.FLOOR_NAME)
SCRATCH = WS_ALLOC_BASE + EQU["WS_SCRATCH_COW_OFF"]
LIVE = EQU["WS_LIVE_COW_OFF"]
RINGS = (cf.BANK_RING_A, cf.BANK_RING_B)
MASK64 = (1 << 64) - 1


# --- helpers
def keys(m: Machine) -> cf.Keys:
    """The instance's own storage keys: no attacker has them. Tests use them to get past the MAC on purpose."""
    k = cf.derive_keys(m.nvram[SEAL][1][8:40])
    check(m.state_bytes("ST_SEAL_KMAC", 32) == k.mac, "the machine derives another MAC key than the format says")
    return k


def commit(m: Machine) -> bool:
    return not m.mcp("commit", token=OWNER).error


def owned(commits: int = 1, **sim_args) -> Machine:
    """A machine with an owner, a page and a record, committed. The first commit goes to ring B: ring A holds the factory volume."""
    m = Machine(**sim_args)
    m.claim(OWNER)
    check(not m.mcp("put_file", {"path": "/index.html", "content": PAGE.decode()}, token=OWNER).error, "put_file failed")
    check(not m.mcp("kv_put", {"key": "stock", "value": "41"}, token=OWNER).error, "kv_put failed")
    for _ in range(commits):
        check(commit(m), "the commit failed")
    return m


def newest(m: Machine) -> int:
    return m.state("ST_NVME_ACTIVE_RING")


def ring(m: Machine, bank: int) -> bytearray:
    return cf.read_bank(m.disk, bank, m.bank_at(bank))


def put_bank(m: Machine, bank: int, vol: bytes) -> None:
    at = m.bank_at(bank)
    m.disk[at : at + len(vol)] = vol
    m.adopted = False


def adopt(m: Machine, bank: int, vol: bytes) -> None:
    """Put it there as if this machine had written it, which needs its root key: so that only what stands in the volume can speak against it."""
    put_bank(m, bank, vol)
    m.adopted = True
    if hasattr(m, "name_volume"):
        m.name_volume(vol)


def floor_names_newest(m: Machine) -> bool:
    """Does the rollback floor name what was committed last? The head of the newest volume, or the volume itself on a machine without heads"""
    h = cf.parse_header(ring(m, newest(m)))
    want = m.floor_named() if hasattr(m, "floor_named") else struct.pack("<Q", h["generation"]) + h["mac"]
    return m.nvram[FLOOR][1] == want and m.state("ST_COW_GEN64", 8) == h["generation"]


def page(m: Machine) -> bytes:
    return m.http("GET", "/index.html")[2]


def is_owner(m: Machine, token: str) -> bool:
    return m.http("GET", "/_adamant/status", token=token)[0] == 200


def mode(m: Machine) -> tuple[int, int]:
    return m.state("ST_STORAGE_MODE"), m.state("ST_STORAGE_REASON")


def expect_refused(m: Machine, *reasons: int) -> None:
    """The volume was refused: factory content, no credential, no commit, and the disk is left alone."""
    if hasattr(m, "name_volume") and not getattr(m, "adopted", True) and {cf.BAD_MAC, cf.ROLLBACK} & set(reasons):
        reasons += (cf.BAD_DIGEST,)     # the head in force names one volume by its MAC: nobody even looks into another one
    check(m.state("ST_STORAGE_MODE") == 2, f"the volume was not refused: mode/reason {mode(m)}")
    check(m.state("ST_STORAGE_REASON") in reasons, f"refused as {cf.REASONS[m.state('ST_STORAGE_REASON')]}, expected {[cf.REASONS[r] for r in reasons]}")
    check(page(m) != PAGE, "content of the refused volume is served")
    for token in (OWNER, INSTANCE_ID, "attacker-token-0001"):
        check(not is_owner(m, token), f"a token works on a refused volume: {token}")
    log = len(m.sim.nvme_log)
    check(m.sim.call("storage_commit_staged") == 0, "a commit was accepted although the volume was refused")
    check(m.sim.call("cow_snapshot_create") == MASK64, "a snapshot was accepted although the volume was refused")
    check(not any(op == 1 for op, _, _ in m.sim.nvme_log[log:]), "a refused disk was written to")
    check(m.state("ST_FW_DENY_IP") == 0 and m.state("ST_SNAP_MASK") == 0, "state of the refused volume was restored")


def machine_verdict(m: Machine, vol: bytes, bank: int) -> int:
    """What the machine itself says about these bytes in this bank (floor and registry aside)."""
    at = m.bank_at(bank)
    size = max(len(vol), 4096)
    keep = bytes(m.disk[at : at + size])
    m.disk[at : at + len(vol)] = vol
    out = m.sim.call("cow_read_bank", cf.BANK_LBA[bank], SCRATCH, bank)
    m.disk[at : at + size] = keep
    return out


def model_verdict(vol: bytes, bank: int, k: cf.Keys) -> int:
    try:
        cf.check(vol, bank, k)
    except cf.FormatError as e:
        return e.reason
    return cf.OK


def world(m: Machine) -> tuple:
    """Everything a commit makes durable, read from the running volume and through the snapshot loader."""
    size = EQU["COW_DATA_OFF"] + 0x20000
    vol = m.workspace(LIVE, size)
    snaps = {}
    for slot in range(8):
        at = m.sim.call("cow_snapshot_load", slot)
        if at:
            bank = bytes(m.sim.cpu.mem_read(at, size))
            snaps[slot] = (cf.files(bank), cf.kvs(bank))
    return (cf.files(vol), {k: v for k, (_, v) in cf.kvs(vol).items()}, m.state("ST_SVC_COUNT"), m.state("ST_SNAP_MASK"), snaps,
            m.state("ST_FW_DENY_IP"), m.state_bytes("ST_ROOT_VERIFIER", 32), m.state("ST_AUTH_MODE"), m.state_bytes("ST_TLS_P256_PRIV", 32))


def every_power_cut(m: Machine, action, own_key: bool = True, commits: bool = True, after=None) -> tuple[tuple, tuple]:
    """Cut the power after every step of `action` and boot: the machine has to be in the old or the new state.

    A step is a write, a flush or a firmware variable. Of what was still in the volatile cache, nothing, everything,
    only the last write, or everything with just the first sector of the last write reaches the disk: a disk promises whole sectors of 512 bytes, not blocks. own_key=False: before its first commit an instance has a new
    TLS key and a new one-time token every boot. commits=False: the action writes a volume that commits nothing.
    `after` gets each machine that has started again, and whether the volume of the action was on its disk.
    """
    nvram0, before = dict(m.nvram), {}
    first = Machine(bytearray(m.disk), dict(nvram0))
    old = world(first)

    def remember(op, slba, n):
        if op == 1 and slba not in before:
            before[slba] = b"".join(m.sim._sector(slba + i) for i in range(8))

    m.sim.nvme_io_fault, m.sim.journal = remember, []
    check(action(), "the action itself failed")
    journal, m.sim.journal, m.sim.nvme_io_fault = m.sim.journal, None, None
    new, gen = world(m), m.state("ST_COW_GEN64", 8)
    check(new != old, "the action changed nothing" if commits else "nothing is uncommitted, so nothing is tested")
    check(len(journal) > (1 if after else 5) and journal[-1][0] != "write", f"it ended with a write that nobody flushed: {journal[-1][:2]}")
    known: dict[bytes, tuple] = {}
    outcomes = []
    step = 1 if m.sim.backend == "hvf" else 6
    for k in range(len(journal) + 1):
        if k % step and k < len(journal) - 5:
            continue
        for kept in ("none", "all", "last", "torn"):
            image, cache, nvram = dict(before), [], dict(nvram0)
            for ev in journal[:k]:
                if ev[0] == "write":
                    cache.append(ev[1:])
                elif ev[0] == "flush":
                    image.update(cache)
                    cache = []
                else:
                    nvram[ev[1]] = ev[2:]
            if kept == "torn" and cache:
                lba, data = cache[-1]
                image.update(cache[:-1])
                cache = [(lba, data[:512] + image[lba][512:])]
            image.update({"none": [], "all": cache, "last": cache[-1:], "torn": cache}[kept])
            key = hashlib.sha256(repr(sorted(nvram.items())).encode() + b"".join(image[lba] for lba in sorted(image))).digest()
            where = f"power cut after step {k} of {len(journal)}, {kept} of the cache kept"
            if key not in known:
                for lba, data in image.items():
                    m.disk[lba * 512 : lba * 512 + 4096] = data
                b = Machine(m.disk, nvram)
                check(mode(b) == (1, 0), f"{where}: storage {mode(b)}")
                check(not any(op == 1 for op, _, _ in b.sim.nvme_log), f"{where}: recovery wrote to the disk")
                known[key] = (world(b), b.state("ST_COW_GEN64", 8) == gen)
                if after:
                    after(b, where)
            got, written = known[key]
            if not commits:
                check(got == old, f"{where}: something was committed")
                outcomes.append(written)
                continue
            check(got == new or (got == old if own_key else got[:6] + got[7:8] == old[:6] + old[7:8]), f"{where}: neither the old nor the new state")
            outcomes.append(got == new)
    check((after and not commits) or not any(outcomes[:4]) and all(outcomes[-4:]), "an unmade change appeared, or an acknowledged one was lost")
    return old, new


# --- C-01: nobody but this machine decides who owns it
def replace_credentials(m: Machine, bank: int) -> bytearray:
    """The attack of the review on today's format: put the verifier of a known token where the machine looks for one."""
    vol = ring(m, bank)
    h = cf.parse_header(vol)
    own = cf.derive_keys(b"attacker".ljust(32, b"\0"))
    verifier = hashlib.sha256(b"ADAMANT-ROOT-v1\0attacker-token-0001").digest()
    vol[cf.SEAL_OFF : cf.SEAL_OFF + cf.SEAL_BYTES] = cf.seal({"auth_mode": 3, "verifier": verifier, "p256": b"\1" * 32}, bytes(32), bank, h["generation"], own)
    return cf.resign(vol)


def _ring_token_attack(commits: int, bank: int) -> None:
    m = owned(commits)
    check(newest(m) == bank, f"the newest ring is {newest(m)}")
    lo, hi = 0x1111, 0x2222
    good = ring(m, bank)
    for what in ("the bytes that held the verifier in format 1", "the sealed block", "the sealed block of an older commit"):
        vol = bytearray(good)
        if what.startswith("the bytes"):
            struct.pack_into("<QQ", vol, 0x18, lo, hi)
        elif what == "the sealed block":
            vol = replace_credentials(m, bank)
        else:
            other = ring(m, 3 - bank)
            vol[cf.SEAL_OFF : cf.SEAL_OFF + cf.SEAL_BYTES] = other[cf.SEAL_OFF : cf.SEAL_OFF + cf.SEAL_BYTES] if len(other) > cf.DATA_OFF else bytes(cf.SEAL_BYTES)
        put_bank(m, bank, vol)
        m.reboot()
        expect_refused(m, cf.BAD_MAC, cf.BAD_DIGEST)
    put_bank(m, bank, good)
    m.reboot()
    check(mode(m) == (1, 0) and is_owner(m, OWNER) and page(m) == PAGE, "the untouched volume no longer boots")


def test_c01_token_replaced_in_ring_a():
    _ring_token_attack(2, cf.BANK_RING_A)


def test_c01_token_replaced_in_ring_b():
    _ring_token_attack(1, cf.BANK_RING_B)


def test_c01_token_replaced_in_every_snapshot():
    m = owned()
    for _ in range(8):
        check(not m.mcp("snapshot_create", token=OWNER).error, "could not create the snapshot")
    check(m.mcp("snapshot_create", token=OWNER).error, "a ninth snapshot was accepted")
    for slot in range(8):
        vol = ring(m, cf.BANK_SNAP0 + slot)
        struct.pack_into("<QQ", vol, 0x18, 0x1111, 0x2222)
        put_bank(m, cf.BANK_SNAP0 + slot, vol)
    m.reboot()
    check(mode(m) == (1, 0) and m.state("ST_SNAP_MASK") == 255, "the running volume does not depend on snapshots")
    check(not m.mcp("put_file", {"path": "/index.html", "content": "new"}, token=OWNER).error and commit(m), "no commit")
    for slot in range(8):
        before = world(m)
        check(m.mcp("snapshot_restore", {"slot": slot}, token=OWNER).error, f"restored the changed snapshot {slot}")
        check(m.mcp("ns_walk", {"path": f"/dump/{slot}/web/index.html"}, token=OWNER).error, f"/dump read the changed snapshot {slot}")
        check(world(m) == before and is_owner(m, OWNER), f"refusing snapshot {slot} changed something")


def test_c01_every_superblock_field_is_authenticated():
    m = owned(2)
    k, bank = keys(m), newest(m)
    good = ring(m, bank)
    check(machine_verdict(m, good, bank) == cf.OK == model_verdict(good, bank, k), "the good volume is refused")
    for at in range(0, cf.HDR, 1 if m.sim.backend == "hvf" else 5):
        vol = bytearray(good)
        vol[at] ^= 0x10
        got = machine_verdict(m, vol, bank)
        check(got == cf.BAD_MAC, f"superblock byte {at:#x} changed: verdict {got}")


def test_c01_instance_firewall_audit_ab_key_and_certificate_fields():
    m = owned()
    check(not m.mcp("firewall_rule", {"deny_ipv4": 0x0A000001, "deny_mask": 0xFFFFFFFF}, token=OWNER).error and commit(m), "firewall rule")
    bank = newest(m)
    good = ring(m, bank)
    for what, at, data in (("instance area", cf.TLS_OFF, b"\1"), ("image identity", 0x38, b"\1"), ("firewall address", 0x5C, b"\0\0\0\0"), ("firewall mask", 0x78, b"\0\0\0\0"),
                           ("audit count", 0x58, b"\0\0\0\0"), ("audit head", 0xA0, bytes(32)), ("audit record", cf.AUDIT_OFF + 0x20, b"forged"), ("slot A", 0x68, b"\xff"),
                           ("slot B", 0x70, b"\2\0\x33"), ("private key", cf.SEAL_OFF + 0x30 + 48, bytes(32)), ("certificates", cf.TLS_OFF + 16, b"\x30\x82"),
                           ("snapshot registry", cf.SNAPREG_OFF, b"\1" * 32), ("snapshot mask", 0x0C, b"\xff")):
        vol = bytearray(good)
        vol[at : at + len(data)] = data
        check(vol != good, f"{what}: nothing was changed")
        put_bank(m, bank, cf.resign(vol))               # with a correct SHA-256: only the MAC is missing
        m.reboot()
        expect_refused(m, cf.BAD_MAC)
        check(m.state("ST_AB_SLOT_B_META", 8) == 0 and m.state("ST_TLS_CERT_CUSTOM") == 0, f"{what}: state was restored from it")


def test_c01_a_disk_of_another_machine_brings_no_owner():
    a, b = owned(), owned()
    put_bank(b, newest(b), ring(a, newest(a)))
    b.reboot()
    expect_refused(b, cf.BAD_MAC)
    fresh = Machine(a.disk)                             # a new instance started from a disk that has been used
    check(mode(fresh) == (1, 0) and fresh.state("ST_SEAL_MODE") == 1, f"a new instance: {mode(fresh)}")
    check(page(fresh) != PAGE and not is_owner(fresh, OWNER) and fresh.only_console_credential(), "a new instance took over someone's volume")
    fresh.claim("the-new-owner-token-0001")
    check(not fresh.mcp("commit", token="the-new-owner-token-0001").error, "the new instance cannot commit")
    fresh.reboot()
    check(is_owner(fresh, "the-new-owner-token-0001") and not is_owner(fresh, OWNER), "wrong owner after the reboot")


def test_c01_owner_and_keys_survive_a_reboot():
    m = owned()
    before, pub = world(m), m.state_bytes("ST_TLS_P256_PUB", 65)
    m.reboot()
    check(mode(m) == (1, 0) and m.state("ST_SEAL_MODE") == 2, f"second boot: {mode(m)}")
    check(world(m) == before and m.state_bytes("ST_TLS_P256_PUB", 65) == pub, "something else came back")
    check(is_owner(m, OWNER) and not is_owner(m, INSTANCE_ID), "wrong credential after the reboot")


# --- H-01: whoever reads the disk learns nothing they can use
def test_h01_no_secret_reaches_the_disk():
    m = owned(2)
    for _ in range(2):
        check(not m.mcp("snapshot_create", token=OWNER).error, "snapshot")
    k = keys(m)
    secrets = {"owner token": OWNER.encode(), "verifier": m.state_bytes("ST_ROOT_VERIFIER", 32), "P-256 key": m.state_bytes("ST_TLS_P256_PRIV", 32),
               "instance id": INSTANCE_ID.encode(), "root key": m.nvram[SEAL][1][8:40], "MAC key": k.mac, "encryption key": k.enc, "audit key": k.aud,
               "capability key": m.state_bytes("ST_CAP_KEY", 32),
               "expanded attestation key": m.state_bytes("ST_ATT_EXP", 64), "generator key": m.state_bytes("ST_DRBG_KEY", 32)}
    secrets["P-256 key, other byte order"] = secrets["P-256 key"][::-1]
    secrets["half of the verifier"] = secrets["verifier"][:16]
    m.sim._nvme_flush(list(m.sim.nvme_cache))
    disk = bytes(m.disk)
    for name, value in secrets.items():
        check(any(value), f"{name}: nothing to look for")
        check(value not in disk, f"{name} is on the disk at {disk.find(value):#x}")
    banks = m.workspace(EQU["WS_LIVE_COW_OFF"], 0xC00000) + m.workspace(EQU["WS_SNAP_BANKS_OFF"], 2 * EQU["COW_BANK_BYTES"])
    for name in ("owner token", "verifier", "P-256 key", "instance id"):
        check(secrets[name] not in banks, f"{name} is in a volume in memory")


def test_h01_sealed_block_is_bound_to_ring_and_generation():
    m = owned(3)
    k = keys(m)
    blocks = set()
    for bank in RINGS:
        vol = ring(m, bank)
        got = cf.unseal(vol, k)
        check(got["verifier"] == m.state_bytes("ST_ROOT_VERIFIER", 32) and got["p256"] == m.state_bytes("ST_TLS_P256_PRIV", 32), f"bank {bank}: sealed content")
        blocks.add(bytes(vol[cf.SEAL_OFF : cf.SEAL_OFF + cf.SEAL_BYTES]))
        blocks.add(bytes(vol[cf.SEAL_OFF + 16 : cf.SEAL_OFF + 48]))
    check(len(blocks) == 4, "the same salt or ciphertext twice")
    bank = newest(m)                                    # the other ring's block, signed with the right key: only the AEAD is left
    vol, other = ring(m, bank), ring(m, 3 - bank)
    vol[cf.SEAL_OFF : cf.SEAL_OFF + cf.SEAL_BYTES] = other[cf.SEAL_OFF : cf.SEAL_OFF + cf.SEAL_BYTES]
    m.nvram[FLOOR] = (7, m.nvram[FLOOR][1][:8] + cf.parse_header(cf.resign(vol, k))["mac"])     # and the floor does not stand in the way
    adopt(m, bank, vol)
    m.reboot()
    expect_refused(m, cf.BAD_MAC)


def test_h01_new_instance_clears_format_1_secrets():
    disk = factory_disk()
    for bank, at in cf.BANK_LBA.items():
        old = bytearray(b"\xAA" * 4096)
        old[:8] = b"ADMNCTOW"
        disk[at * 512 : at * 512 + 4096] = old
    Machine(disk)
    for bank, at in cf.BANK_LBA.items():
        head = disk[at * 512 : at * 512 + 0x100]
        check(not any(head[0x18:0x58]) and not any(head[0xA0:0x100]), f"bank {bank:#x} still holds the credentials of a format 1 volume")


# --- H-02: integrity and freshness
def test_h02_a_self_hashed_volume_is_refused():
    m = owned()
    bank = newest(m)
    vol = ring(m, bank)
    at = vol.index(PAGE)
    vol[at : at + 4] = b"evil"
    for signer in (None, cf.derive_keys(bytes(32))):    # recomputed SHA-256; and a MAC under a key of the attacker
        put_bank(m, bank, cf.resign(bytearray(vol), signer))
        m.reboot()
        expect_refused(m, cf.BAD_MAC)


def test_h02_a_changed_payload_is_refused():
    m = owned()
    bank = newest(m)
    k, good = keys(m), ring(m, bank)
    end = cf.DATA_OFF + cf.parse_header(good)["arena_bytes"]
    for at in (*range(cf.HDR, end, 4099 if m.sim.backend == "hvf" else 30011), end - 1):
        vol = bytearray(good)
        vol[at] ^= 1
        check(machine_verdict(m, vol, bank) == cf.BAD_DIGEST == model_verdict(vol, bank, k), f"byte {at:#x} is not covered")


def test_h02_replayed_old_rings_are_refused():
    m = owned()
    old, before = {b: ring(m, b) for b in RINGS}, bytes(m.disk)
    check(not m.mcp("configure", {"rotate_token": "the-second-token-0001", "rotate_token_confirm": "the-second-token-0001"}, token=OWNER).error, "rotation")
    check(not m.mcp("commit", token="the-second-token-0001").error, "commit")
    now, after = {b: ring(m, b) for b in RINGS}, bytes(m.disk)
    m.disk[:] = before                                  # the whole disk as it was before the rotation
    m.adopted = True
    m.reboot()
    expect_refused(m, cf.ROLLBACK)
    m.disk[:] = after
    for b in RINGS:                                     # or only both rings
        put_bank(m, b, old[b])
    m.reboot()
    expect_refused(m, cf.ROLLBACK)
    blank = bytes(4096)
    put_bank(m, newest_of(now), blank)                  # or just the newest ring destroyed
    put_bank(m, 3 - newest_of(now), now[3 - newest_of(now)])
    m.reboot()
    expect_refused(m, cf.ROLLBACK)
    for b in RINGS:
        put_bank(m, b, blank)
    m.reboot()                                          # or everything: still not a first boot
    check(mode(m)[0] == 2 and not is_owner(m, INSTANCE_ID), f"a wiped disk made the machine ownerless: {mode(m)}")
    for b in RINGS:
        put_bank(m, b, now[b])
    m.reboot()
    check(mode(m) == (1, 0) and is_owner(m, "the-second-token-0001"), "the current disk is refused")


def newest_of(rings: dict) -> int:
    return max((b for b in rings if rings[b][:8] == cf.MAGIC and cf.parse_header(rings[b])["bank"]), key=lambda b: cf.parse_header(rings[b])["generation"])


def test_h02_ring_a_copied_to_ring_b_is_refused():
    m = owned(2)
    a = ring(m, cf.BANK_RING_A)
    for src, dst in ((cf.BANK_RING_A, cf.BANK_RING_B), (cf.BANK_RING_B, cf.BANK_RING_A)):
        vol = ring(m, src)
        check(machine_verdict(m, vol, dst) == cf.BAD_MAC == model_verdict(vol, dst, keys(m)), f"bank {src} was accepted as bank {dst}")
    put_bank(m, cf.BANK_RING_B, a)
    m.reboot()
    check(mode(m) == (1, 0) and newest(m) == cf.BANK_RING_A, "the genuine ring A is enough")
    before = world(m)
    put_bank(m, cf.BANK_RING_A, bytes(4096))
    m.reboot()
    if hasattr(m, "name_volume"):                       # the volume in force is known by its MAC, wherever it lies: what comes back is what was committed last
        check(mode(m) == (1, 0) and world(m) == before and page(m) == PAGE, "the copy is another volume")
    else:
        expect_refused(m, cf.BAD_MAC)


def test_h02_snapshots_cannot_be_exchanged_or_replayed():
    m = owned()
    check(not m.mcp("snapshot_create", token=OWNER).error, "snapshot 0")
    first = ring(m, cf.BANK_SNAP0)
    m.mcp("put_file", {"path": "/index.html", "content": "second"}, token=OWNER)
    check(commit(m) and not m.mcp("snapshot_create", token=OWNER).error, "snapshot 1")
    k = keys(m)
    moved = bytearray(first)                            # slot 0 in slot 1, as it is and signed for slot 1
    signed = bytearray(first)
    struct.pack_into("<I", signed, 0x24, cf.BANK_SNAP0 + 1)
    other = owned()
    check(not other.mcp("snapshot_create", token=OWNER).error, "the other machine's snapshot")
    for what, slot, vol in (("moved to another slot", 1, moved), ("signed for another slot", 1, cf.resign(signed, k)), ("from another machine", 0, ring(other, cf.BANK_SNAP0)),
                            ("a ring as a snapshot", 0, ring(m, newest(m)))):
        keep = ring(m, cf.BANK_SNAP0 + slot)
        put_bank(m, cf.BANK_SNAP0 + slot, vol)
        m.reboot()
        before = world(m)
        check(m.mcp("snapshot_restore", {"slot": slot}, token=OWNER).error and world(m) == before, f"restored a snapshot {what}")
        put_bank(m, cf.BANK_SNAP0 + slot, keep)
    m.reboot()
    check(not m.mcp("snapshot_restore", {"slot": 0}, token=OWNER).error and page(m) == PAGE and is_owner(m, OWNER), "the genuine snapshot does not restore")


def test_h02_no_generation_after_the_last_one():
    m = owned()
    bank = newest(m)
    vol, k = ring(m, bank), keys(m)
    last = (1 << 63) - 1
    struct.pack_into("<Q", vol, 0x18, last)
    h = cf.parse_header(vol)
    vol[8:16] = struct.pack("<Q", cf.root_pack(last, h["meta"] >> 16 & 255, h["meta"] >> 24 & 255, 0, h["meta"] >> 40 & 7))
    vol[cf.SEAL_OFF : cf.SEAL_OFF + cf.SEAL_BYTES] = cf.seal(cf.unseal(ring(m, bank), k), b"\7" * 32, bank, last, k)
    adopt(m, bank, cf.resign(vol, k))
    m.reboot()
    check(mode(m) == (1, 0) and m.state("ST_COW_GEN64", 8) == last, f"the last generation: {mode(m)}")
    before = world(m)
    check(not commit(m), "a commit wrapped the generation")
    check(world(m) == before and m.state("ST_COW_GEN64", 8) == last, "the refused commit changed something")
    m.reboot()
    check(world(m) == before, "the refused commit reached the disk")


def test_h02_the_floor_follows_every_commit():
    m, before = owned(), b""
    for _ in range(3):
        check(commit(m), "commit")
        check(m.nvram[FLOOR][1] != before and floor_names_newest(m), f"the floor names something else: {m.nvram[FLOOR][1].hex()}")
        before = m.nvram[FLOOR][1]
        check(m.state("ST_FLOOR_PENDING") == 0, "still pending")
    check(m.nvram[FLOOR][0] == 7 and m.nvram[SEAL][0] == 3, "attributes of the variables")


def test_r4_a_failed_commit_cannot_come_back_under_the_number_of_a_later_one():
    m = owned()
    target, failed, whole, flushes = 3 - newest(m), [], [], [0]

    def fault(op, lba, blocks):
        if op == 0:
            flushes[0] += 1
            if flushes[0] == 2:             # the superblock is on the disk, and the device says that it is not
                m.sim._nvme_flush(list(m.sim.nvme_cache))
                failed.append(bytes(ring(m, target)))
                whole.append(bytes(m.disk))
                return 0x06
        return 0

    m.mcp("put_file", {"path": "/index.html", "content": "withdrawn"}, token=OWNER)
    m.sim.nvme_io_fault = fault
    check(not commit(m), "the commit did not fail")
    m.sim.nvme_io_fault = None
    m.mcp("put_file", {"path": "/index.html", "content": "good"}, token=OWNER)
    check(commit(m), "the next commit")
    good, last = bytes(ring(m, target)), bytes(m.disk)
    check(cf.parse_header(failed[0])["generation"] == cf.parse_header(good)["generation"], "the two volumes have different numbers: nothing is tested")
    cf.check(failed[0], target, keys(m))    # sound in itself
    other = bytes(ring(m, 3 - target))
    m.disk[:] = whole[0]                    # all that was on the disk when the first one failed
    m.adopted = True
    m.reboot()
    expect_refused(m, cf.ROLLBACK)
    m.disk[:] = last
    put_bank(m, target, failed[0])
    m.reboot()
    check(page(m) != b"withdrawn", "a commit that failed replaced the one that succeeded")
    expect_refused(m, cf.ROLLBACK)
    put_bank(m, target, good)
    m.reboot()
    check(page(m) == b"good" and mode(m) == (1, 0) and bytes(ring(m, 3 - target)) == other, "the real volume is refused")


def _floor_without_runtime_services(runtime: str) -> None:
    m = owned(runtime=runtime)
    old = {b: ring(m, b) for b in RINGS}
    check(commit(m), "a commit must not depend on the runtime variable service")
    check(m.state("ST_FLOOR_PENDING") == 1 and struct.unpack_from("<Q", m.nvram[FLOOR][1])[0] == 0, "the floor cannot have moved")
    gen = m.state("ST_COW_GEN64", 8)
    m.reboot()
    check(mode(m) == (1, 0) and m.state("ST_COW_GEN64", 8) == gen and floor_names_newest(m), "the next boot did not raise the floor")
    for b in RINGS:
        put_bank(m, b, old[b])
    m.reboot()
    expect_refused(m, cf.ROLLBACK)


def test_h02_floor_is_raised_at_the_next_boot_without_runtime_services():
    _floor_without_runtime_services("error")


def test_h02_floor_is_raised_at_the_next_boot_without_an_attributes_table():
    _floor_without_runtime_services("no-mat")


# --- firmware variables
def test_c01_without_a_variable_store_nothing_is_called_durable():
    m = Machine(nvram=None)
    check(m.state("ST_SEAL_MODE") == 0 and m.state("ST_STORAGE_MODE") == 0, f"no variable store: {mode(m)}")
    m.claim(OWNER)
    m.mcp("put_file", {"path": "/index.html", "content": PAGE.decode()}, token=OWNER)
    check(commit(m) and page(m) == PAGE, "memory-only commits work")
    check(not m.mcp("snapshot_create", token=OWNER).error, "memory-only snapshot")
    check(not any(op == 1 for op, _, _ in m.sim.nvme_log), "it wrote to a disk it cannot authenticate later")
    m.reboot()
    check(page(m) != PAGE and not is_owner(m, OWNER), "something survived without a key")


def _boot_must_stop(nvram: dict, why: str, **fault) -> None:
    m = Machine(nvram=nvram, boot=False)
    m.boot(lambda s: s.nvram_faults.update(fault), expect_ready=False)
    check(not m.sim.ready_reached and not m.sim.exited_boot_services, f"booted although {why}")
    check(not any(op == 1 for op, _, _ in m.sim.nvme_log), f"wrote to the disk although {why}")


def test_c01_an_unreadable_or_malformed_variable_is_not_a_first_boot():
    m = owned()
    seal, floor = m.nvram[SEAL], m.nvram[FLOOR]
    _boot_must_stop(dict(m.nvram), "the variable cannot be read", get=EFI_DEVICE_ERROR)
    for why, change in (("the key is short", {SEAL: (3, seal[1][:39])}), ("the key is long", {SEAL: (3, seal[1] + b"\0" * 24)}), ("the key is huge", {SEAL: (3, bytes(4096))}),
                        ("the version is unknown", {SEAL: (3, b"\2" + seal[1][1:])}), ("the key was readable at runtime", {SEAL: (7, seal[1])}),
                        ("the floor is gone", {FLOOR: None}), ("the floor is short", {FLOOR: (7, b"\1")}), ("the floor has other attributes", {FLOOR: (3, floor[1])}),
                        ("the floor is negative", {FLOOR: (7, b"\xff" * 40)}), ("the key is gone and the floor is not", {SEAL: None})):
        nv = {k: v for k, v in {**m.nvram, **change}.items() if v}
        _boot_must_stop(nv, why)
    # The floor is still 0 when the firmware could not raise it at runtime: the key alone has to stop the boot then.
    for why, bad in (("short", seal[1][:39]), ("of another version", b"\2" + seal[1][1:]), ("huge", bytes(4096))):
        _boot_must_stop({**m.nvram, SEAL: (3, bad), FLOOR: (7, bytes(40))}, f"the key is {why} and the floor is 0")


def test_c01_power_cut_between_the_two_variables_of_a_first_boot():
    m = Machine(nvram={FLOOR: (7, bytes(40))})
    check(mode(m) == (1, 0) and m.state("ST_SEAL_MODE") == 1 and SEAL in m.nvram, f"first boot not finished: {mode(m)}")


def test_c01_a_variable_store_that_refuses_the_key():
    m = Machine(boot=False)
    m.boot(lambda s: s.nvram_faults.update(set=EFI_DEVICE_ERROR))
    check(m.state("ST_SEAL_MODE") == 0 and mode(m)[0] == 0, "a key that was not stored counts as stored")
    check(m.sim.call("storage_commit_staged") == 1 and not any(op == 1 for op, _, _ in m.sim.nvme_log), "wrote what the next boot must refuse")


# --- H-15: the structure is checked even when the signature is right
def _edit(vol: bytearray, at: int, fmt: str, *v) -> bytearray:
    struct.pack_into(fmt, vol, at, *v)
    return vol


def malformed(good: bytes, ring_bank: bool) -> dict[str, bytearray]:
    """Volumes that carry a correct digest and MAC and are still nonsense."""
    ino, kv, svc = cf.INODE_OFF, cf.KV_OFF, cf.SVC_OFF
    h = cf.parse_header(good)
    arena, meta = h["arena_bytes"], h["meta"]
    e = lambda at, fmt, *v: _edit(bytearray(good), at, fmt, *v)  # noqa: E731
    word = lambda **c: struct.pack("<Q", cf.root_pack(**{**dict(gen=meta & 0x7FFF, inodes=meta >> 16 & 255, kvs=meta >> 24 & 255, snap_mask=meta >> 32 & 255, cfg=meta >> 40 & 255), **c}))  # noqa: E731
    first = struct.unpack_from("<II", good, ino + 8)
    out = {
        "file beyond the arena": e(ino + 8, "<I", arena + 8), "file longer than the arena": e(ino + 0xC, "<I", arena + 1), "file extent wraps 32 bits": e(ino + 8, "<II", 0xFFFFFFF8, 16),
        "file extent of 4 GiB": e(ino + 0xC, "<I", 0xFFFFFFFF), "unaligned file": e(ino + 8, "<I", first[0] + 4), "file at 2 GiB": e(ino + 8, "<I", 0x80000000),
        "value beyond the arena": e(kv + 8, "<I", arena), "value extent wraps": e(kv + 8, "<II", 0xFFFFFFF0, 0x20), "value too long": e(kv + 0xC, "<I", 16385),
        "two files share bytes": e(ino + cf.INODE_STRIDE + 8, "<I", first[0]), "a value inside a file": e(kv + 8, "<I", first[0]),
        "inode state 2": e(ino, "<I", 2), "path length 0": e(ino + 0x18, "<I", 0), "path length 4 GiB": e(ino + 0x18, "<I", 0xFFFFFFFF), "path without a slash": e(ino + 0x20, "<B", 65),
        "path with a newline": e(ino + 0x22, "<B", 10), "unterminated path": e(ino + 0x18, "<I", struct.unpack_from("<I", good, ino + 0x18)[0] - 1), "unknown type": e(ino + 4, "<I", 16),
        "KV state 3": e(kv, "<I", 3), "key length 0": e(kv + 0x10, "<I", 0), "key length 65": e(kv + 0x10, "<I", 65), "key with a quote": e(kv + 0x20, "<B", 34), "version 0": e(kv + 4, "<I", 0),
        "version never issued": e(kv + 4, "<I", 0xFFFFFFFF),
        "service handler 9": e(svc + 4, "<I", 9), "service handler 0": e(svc + 4, "<I", 0), "service route length": e(svc + 0x14, "<I", 64), "service key length": e(svc + 0x18, "<I", 0xFFFFFFFF),
        "service outside /api": e(svc + 0x21, "<B", 66), "service state": e(svc, "<I", 0x100),
        "more files than entries": e(8, "<8s", word(inodes=200)), "fewer records than entries": e(8, "<8s", word(kvs=0)), "service count": e(0x2C, "<I", 16),
        "unknown configuration bits": e(8, "<8s", word(cfg=0x81)), "wrong metadata tag": e(8, "<Q", meta ^ 1 << 50), "metadata of another generation": e(8, "<8s", word(gen=(meta & 0x7FFF) + 1)),
        "arena larger than a bank": e(0x10, "<Q", cf.ARENA_CAP + 512), "arena of 2^63": e(0x10, "<Q", 1 << 63), "arena not in whole words": e(0x10, "<Q", arena - 4),
        "audit count": e(0x58, "<I", h["audit_count"] + 1), "audit record number": e(cf.AUDIT_OFF, "<Q", 99), "audit text length": e(cf.AUDIT_OFF + 0x1C, "<I", 80),
    }
    if ring_bank:
        out |= {
            "audit record removed": e(0x58, "<I", h["audit_count"] - 1), "audit head": e(0xA0, "<Q", 1), "audit base": e(cf.AUDBASE_OFF, "<Q", 1), "audit text changed": e(cf.AUDIT_OFF + 0x20, "<B", 88),
            "certificate area state": e(cf.TLS_OFF, "<I", 2), "certificate list too long": e(cf.TLS_OFF, "<IIII", 1, 0, 1, 0xFFFFFFFF), "certificate framing": e(cf.TLS_OFF, "<IIII", 1, 0, 1, 512),
            "certificate count": e(cf.TLS_OFF, "<IIII", 1, 0, 5, 512), "no sealed block": e(cf.SEAL_OFF, "<I", 0),
        }
    else:
        out |= {"audit records in a snapshot": e(cf.AUDIT_OFF, "<Q", 1), "credentials in a snapshot": e(cf.SEAL_OFF, "<I", 1), "certificates in a snapshot": e(cf.TLS_OFF + 100, "<B", 1)}
    return out


def _with_service() -> Machine:
    m = owned()
    r = m.deploy("/api/n", 2, OWNER, kv_key="stock", kv_read=True, kv_write=True)
    check(not r.error and commit(m), f"service: {r}")
    return m


def _refuses_all(m: Machine, bank: int) -> None:
    k, good = keys(m), ring(m, bank)
    check(machine_verdict(m, good, bank) == cf.OK == model_verdict(good, bank, k), "the good volume is refused")
    cases = malformed(good, bank < cf.BANK_SNAP0)
    for what, vol in cases.items():
        check(vol != good, f"{what}: the case changes nothing")
        if cf.parse_header(vol)["arena_bytes"] <= cf.ARENA_CAP:
            cf.resign(vol, k)
        else:
            vol[0xE0:0x100] = cf.header_mac(vol, k)
        got = machine_verdict(m, vol, bank)
        check(got == cf.BAD_STRUCTURE, f"{what}: verdict {got}")
        check(model_verdict(vol, bank, k) == got, f"{what}: tools/cow_format.py disagrees with the machine")
    check(m.http("GET", "/")[0] == 200, "the machine died of it")


def test_h15_malformed_rings_with_a_valid_signature():
    m = _with_service()
    _refuses_all(m, newest(m))


def test_h15_malformed_snapshots_with_a_valid_signature():
    m = _with_service()
    check(not m.mcp("snapshot_create", token=OWNER).error, "snapshot")
    _refuses_all(m, cf.BANK_SNAP0)


def test_h15_a_malformed_volume_is_never_restored():
    m = _with_service()
    bank, k = newest(m), keys(m)
    good = ring(m, bank)
    for what in ("file extent wraps 32 bits", "two files share bytes", "service handler 9"):
        adopt(m, bank, cf.resign(malformed(good, True)[what], k))
        m.reboot()
        expect_refused(m, cf.BAD_STRUCTURE)


def test_h15_everything_the_interfaces_accept_can_be_committed():
    m = owned()
    k = keys(m)
    long = "/" + "p" * 123
    for tool, args in (("put_file", {"path": "/a", "content": ""}), ("put_file", {"path": long, "content": "x"}), ("put_file", {"path": "/" + "p" * 124, "content": "x"}), ("put_file", {"path": "/", "content": "x"}),
                       ("put_file", {"path": "/.x", "content": "x"}), ("put_file", {"path": "/~!$&'()*+,;=:@%7f", "content": "x"}), ("put_file", {"path": "/a b", "content": "x"}), ("put_file", {"path": "/\u00e9", "content": "x"}),
                       ("kv_put", {"key": "k" * 64, "value": ""}), ("kv_put", {"key": "k" * 65, "value": "x"}), ("kv_put", {"key": "~", "value": "x" * 9000}), ("kv_put", {"key": "\u00e9", "value": "x"}), ("kv_put", {"key": "", "value": "x"}),
                       ("service_deploy", {"route": "/api/" + "r" * 58, "handler_op": 7, "module_sha256": m.handler_digest(7), "kv_key": "k" * 63, "kv_read": True, "plumb": True}), ("service_deploy", {"route": "/api/x", "handler_op": 1, "module_sha256": m.handler_digest(1), "public": True}),
                       ("service_deploy", {"route": "/api/", "handler_op": 1, "module_sha256": m.handler_digest(1)}), ("service_deploy", {"route": "/api/y", "handler_op": 9, "module_sha256": m.handler_digest(1)}),
                       ("firewall_rule", {"deny_ipv4": 0xFFFFFFFF, "deny_mask": 0xFFFFFFFF, "syn_burst_cap": 65535}), ("configure", {"csp_strict": 0, "cache_mode": 3}), ("delete_file", {"path": "/a"})):
        r = m.mcp(tool, args, token=OWNER)
        check(commit(m), f"{tool} {str(args)[:60]} was answered with {r.status} and no commit is possible since")
        cf.check(ring(m, newest(m)), newest(m), k)
    before = world(m)
    m.reboot()
    check(mode(m) == (1, 0) and world(m) == before, "something else came back")


def test_h15_a_damaged_table_in_memory_is_not_committed():
    m = owned()
    gen = m.state("ST_COW_GEN64", 8)
    stage = WS_ALLOC_BASE + EQU["WS_STAGE_COW_OFF"]
    tab = bytes(m.sim.cpu.mem_read(stage, cf.DATA_OFF))
    first = struct.unpack_from("<I", tab, cf.INODE_OFF + 8)[0]
    for what, at, data in (("extent that wraps", cf.INODE_OFF + 8, struct.pack("<II", 0xFFFFFFF8, 16)), ("two files on the same bytes", cf.INODE_OFF + cf.INODE_STRIDE + 8, struct.pack("<I", first)),
                           ("path without a slash", cf.INODE_OFF + 0x20, b"x"), ("version never issued", cf.KV_OFF + 4, b"\xff\xff\xff\xff")):
        m.sim.cpu.mem_write(stage + at, data)
        check(not commit(m) and m.state("ST_COW_GEN64", 8) == gen, f"signed a volume that the next boot has to refuse: {what}")
        m.sim.cpu.mem_write(stage + at, tab[at : at + len(data)])
    check(commit(m), "the repaired table does not commit")
    m.reboot()
    check(mode(m) == (1, 0) and page(m) == PAGE, "the last good volume is gone")


# --- H-16: the device
def fast_timeouts(m: Machine) -> None:
    """The clock runs 10 times too fast. The network has the same clock: at 100 times, a host that stood still for 0.1 s looked like a
    client that was silent for 10 s, and the connection was closed."""
    hz = m.state("ST_TIMER_HZ", 8)
    m.poke_state("ST_TIMER_HZ", struct.pack("<Q", max(1, hz // 10)))
    m.poke_state("ST_NVME_TICKS", struct.pack("<Q", max(1, hz // 10)))


def test_h16_completions_must_match_the_command():
    m = owned()
    fast_timeouts(m)
    before = world(m)
    for what, change in (("another command id", {"cid": lambda v: v ^ 1}), ("the previous command", {"cid": lambda v: v - 1}), ("another queue", {"sqid": lambda v: 2}),
                         ("a head outside the queue", {"sqhd": lambda v: 16}), ("a head far outside", {"sqhd": lambda v: 0xFFFF})):
        n = 0

        def fault(queue, cqe, sqe):
            nonlocal n
            n += queue == "io"
            if queue != "io" or n != 3:
                return None
            return [{**cqe, **{f: g(cqe[f]) for f, g in change.items()}}]

        m.sim.nvme_cqe_fault = fault
        check(not commit(m), f"a completion for {what} was taken for ours")
        m.sim.nvme_cqe_fault = None
        check(world(m) == before, f"{what}: the failed commit changed something")
        check(m.state("ST_NVME_STATE") == 2, f"{what}: the controller was not restarted")
        check(commit(m), f"{what}: no commit after the restart")
        before = world(m)


def test_h16_an_error_status_fails_the_command():
    m = owned()
    before = world(m)
    for status in (0x80, 0x281, 0x4002, 0x7FFF, 1):
        m.sim.nvme_io_fault = lambda op, lba, n: status if op == 1 else 0
        check(not commit(m), f"status {status:#x} was taken for success")
        m.sim.nvme_io_fault = None
        check(world(m) == before and m.state("ST_NVME_READY") == 1, f"status {status:#x}: state changed")
    check(commit(m), "the device works again, the commit does not")


def test_h16_a_late_completion_is_not_the_next_answer():
    m = owned()
    fast_timeouts(m)
    lost = []

    def swallow(queue, cqe, sqe):
        if queue == "io" and not lost:
            lost.append(cqe)
            return []
        return None

    before = world(m)
    m.sim.nvme_cqe_fault = swallow
    check(not commit(m) and lost, "a command without an answer counted as done")
    m.sim.nvme_cqe_fault = None
    m.sim.nvme_post("io", **lost[0])                    # the answer arrives after the restart, where the next one is expected
    check(not commit(m), "the late completion was taken for the next command's")
    check(world(m) == before, "state changed")
    check(commit(m), "no commit once the device behaves")


def test_h16_no_answer_stops_the_controller_before_its_memory_is_reused():
    m = owned()
    fast_timeouts(m)
    m.sim.nvme_cqe_fault = lambda q, c, s: [] if q == "io" else None
    m.sim.nvme_stuck = True                             # and this one cannot be stopped at all
    writes = len(m.sim.nvme_log)
    check(not commit(m), "no answer, but success")
    check(m.state("ST_NVME_STATE") == 3 and m.state("ST_NVME_READY") == 0, "a controller that did not stop is still in use")
    dma = m.workspace(EQU["WS_NVME_OFF"], 0x5000)
    sent = len(m.sim.nvme_log)
    check(sent == writes + 1, f"{sent - writes} commands were sent to a controller that does not answer")
    m.sim.nvme_cqe_fault = None
    check(not commit(m) and len(m.sim.nvme_log) == sent, "commands were sent to a controller that did not stop")
    check(m.workspace(EQU["WS_NVME_OFF"], 0x5000) == dma, "memory the controller may still write to was reused")
    check(page(m) == PAGE, "serving pages needs no disk")


def test_h16_a_controller_that_works_again_is_used_again():
    m = owned()
    fast_timeouts(m)
    m.sim.nvme_cqe_fault = lambda q, c, s: []           # silence: the command fails, and so does the restart after it
    check(not commit(m), "no answer, but success")
    check(m.state("ST_NVME_STATE") == 1 and m.state("ST_NVME_READY") == 0, "the controller was not stopped")
    check(not commit(m), "still no answer, but success")
    m.sim.nvme_cqe_fault = None
    check(commit(m), "the controller answers again, but nothing can be committed until the next boot")
    m.reboot()
    check(mode(m) == (1, 0) and is_owner(m, OWNER), "the commit after the recovery is not on the disk")


def test_h16_capabilities_are_checked_before_use():
    for what, cap, bar in (("a doorbell stride beyond the BAR", 63 | 15 << 32, 0x4000), ("no device behind the BAR", MASK64, 0x4000), ("8 KiB pages", 63 | 1 << 48, 0x4000),
                           ("one-entry queues", 0, 0x4000), ("a BAR without doorbells", 63, 0x1000), ("a BAR of unknown length", 63, 0)):
        m = Machine(boot=False, bar_len={"nvme": bar})
        m.boot(lambda s: setattr(s, "nvme_cap", cap))
        check(m.state("ST_NVME_READY") == 0 and mode(m)[0] == (2 if bar else 0), f"{what}: the device is in use ({mode(m)})")
        check(not m.sim.nvme_log, f"{what}: commands were sent")


def test_h16_one_failed_read_does_not_cost_the_volume():
    m, reads = owned(), []

    def count(op, lba, blocks):
        reads.extend([lba] if op == 2 else [])
        return 0

    m.reboot(prepare=lambda sim: setattr(sim, "nvme_io_fault", count))
    total = len(reads)
    for nth in (1, total * 3 // 4, total):              # partition table, the ring in use, its last page
        for status in (0x82, 0x281):
            m, n = owned(), 0

            def fault(op, lba, blocks):
                nonlocal n
                n += op == 2
                return status if op == 2 and n == nth else 0

            m.reboot(prepare=lambda sim: setattr(sim, "nvme_io_fault", fault))
            check(n > nth and mode(m) == (1, 0) and is_owner(m, OWNER), f"read {nth} of {total} failed once with {status:#x}: mode/reason {mode(m)}")
    m = owned()
    m.reboot(prepare=lambda sim: setattr(sim, "nvme_io_fault", lambda op, lba, blocks: 0x281 if op == 2 else 0))
    m.sim.nvme_io_fault = None
    expect_refused(m, cf.IO_ERROR)


def test_h16_a_disk_that_disappears_does_not_free_the_machine():
    m = owned()
    for over in ({"bar_len": {"nvme": 0}}, {"bar_len": {"nvme": 0x1000}}, {"namespace_lbas": 1}):
        m.reboot(**over)
        expect_refused(m, cf.IO_ERROR, cf.BAD_LAYOUT)
    m.reboot()
    check(mode(m) == (1, 0) and is_owner(m, OWNER), "the disk is back, the volume is not")


def test_h16_small_queues_wrap():
    m = Machine(boot=False)
    m.boot(lambda s: setattr(s, "nvme_cap", 2))         # three entries
    check(m.state("ST_NVME_DEPTH") == 3 and mode(m) == (1, 0), f"depth {m.state('ST_NVME_DEPTH')}")
    m.claim(OWNER)
    check(all(commit(m) for _ in range(3)), "commits over a queue of three entries")
    m.reboot()
    check(is_owner(m, OWNER), "nothing was stored")


def test_h16_command_ids_are_not_reused_soon():
    m = owned()
    cids = []
    m.sim.nvme_cqe_fault = lambda q, c, s: cids.append(c["cid"])
    check(commit(m), "commit")
    m.poke_state("ST_NVME_CID", struct.pack("<I", 0xFFFC))
    check(commit(m), "commit over the end of the ids")
    check(0 not in cids and 0xFFFF not in cids and all(a != b for a, b in zip(cids, cids[1:])), "command ids")
    check(len(set(cids[: len(cids) // 2])) == len(cids) // 2, "an id came twice within a commit")


# --- M-15: durable means durable
def test_m15_an_acknowledged_commit_survives_a_power_cut():
    m = owned(write_cache=True)
    m.mcp("put_file", {"path": "/index.html", "content": "newest"}, token=OWNER)
    check(commit(m) and not m.sim.nvme_cache, "acknowledged while data was still in the volatile cache")
    m.reboot(power_cut=True)
    check(page(m) == b"newest", "an acknowledged commit is gone")


def _firewall(m: Machine) -> tuple:
    """(switched on, SYN burst limit, tokens left, blocked network), as the running kernel has them."""
    return (m.sim.cpu.reg_read(UC_ARM64_REG_X21) >> 60 & 1, m.state("ST_FW_SYN_CAP"), m.state("ST_FW_SYN_TOKENS") > 0, m.state("ST_FW_DENY_IP"))


def test_m15_every_firewall_setting_survives_a_restart():
    m = owned()
    check(_firewall(m)[:2] == (1, 256), f"defaults {_firewall(m)}")
    for tool, args, want in (("firewall_rule", {"syn_burst_cap": 77}, (1, 77)), ("configure", {"firewall_enabled": False}, (0, 77)), ("firewall_rule", {"syn_burst_cap": 65535}, (0, 65535)),
                             ("firewall_rule", {"syn_burst_cap": 16}, (0, 16)), ("configure", {"firewall_enabled": True}, (1, 16)), ("firewall_rule", {"syn_burst_cap": 256}, (1, 256))):
        r = m.mcp(tool, args | {"commit": True}, token=OWNER)
        check(not r.error and _firewall(m)[:2] == want, f"{tool} {args}: {r} left {_firewall(m)}")
        h = cf.check(ring(m, newest(m)), newest(m), keys(m))
        check(h["fw_syn_cap"] == (0 if want[1] == 256 else want[1]) and h["meta"] >> 43 & 1 == 1 - want[0], f"{args}: the volume says {h['fw_syn_cap']}")
        m.reboot()
        check(mode(m) == (1, 0) and _firewall(m)[:2] == want and _firewall(m)[2], f"{args} was answered as durable, and after the restart the firewall is {_firewall(m)}")
    # what was not committed is not kept either
    check(not m.mcp("firewall_rule", {"syn_burst_cap": 99}, token=OWNER).error and _firewall(m)[1] == 99, "limit")
    m.reboot()
    check(_firewall(m)[:2] == (1, 256), "a limit that nobody committed came back")


def test_m15_a_limit_the_interface_refuses_is_not_taken_from_the_disk():
    m = owned()
    k, bank = keys(m), newest(m)
    good = ring(m, bank)
    for limit, verdict in ((0, cf.OK), (1, cf.BAD_STRUCTURE), (15, cf.BAD_STRUCTURE), (16, cf.OK), (65535, cf.OK), (65536, cf.BAD_STRUCTURE), (0xFFFFFFFF, cf.BAD_STRUCTURE)):
        vol = bytearray(good)
        struct.pack_into("<I", vol, EQU["COWH_FWCAP"], limit)
        vol = cf.resign(vol, k)
        check(machine_verdict(m, vol, bank) == verdict == model_verdict(vol, bank, k), f"limit {limit}: {machine_verdict(m, vol, bank)} and {model_verdict(vol, bank, k)}, expected {verdict}")


def test_m15_a_failed_flush_fails_the_commit():
    m = owned()
    before = world(m)
    for nth in (1, 2):
        n = 0

        def fault(op, lba, blocks):
            nonlocal n
            n += op == 0
            return 0x06 if op == 0 and n == nth else 0

        m.sim.nvme_io_fault = fault
        check(not commit(m), f"flush {nth} failed and the commit did not")
        m.sim.nvme_io_fault = None
        check(world(m) == before, "the failed commit is live")
        m.reboot()
        check(world(m) == before and mode(m) == (1, 0), f"after a failed flush {nth} and a reboot: {mode(m)}")


def test_m15_a_write_the_device_dropped_is_noticed():
    m = owned()
    before = world(m)
    target = m.bank_at(3 - newest(m)) // 512            # contents, sealed block, superblock: sectors that will differ
    sectors = (ring(m, newest(m)).index(PAGE) // 512, cf.SEAL_OFF // 512, 0)

    class Lossy(dict):
        def __setitem__(self, lba, data):
            if lba != drop:
                super().__setitem__(lba, data)

    for drop in (target + n for n in sectors):
        m.sim.nvme_cache = Lossy(m.sim.nvme_cache)
        check(not commit(m), f"sector {drop - target} was never written and the commit succeeded")
        m.sim.nvme_cache = {}
        check(world(m) == before, "the failed commit is live")
    check(commit(m), "commit")


# --- M-16: all or nothing
def test_c05_power_cut_in_a_head_of_several_blocks():
    """The firmware raises the floor to the newest head whose first sector is right. With tasks a head has more than one block,
    and one whose first block came first made the machine refuse its own disk."""
    m = owned(2)
    for n in range(8):
        r = m.mcp("factotum", {"op": "mint_cap", "ns_mask": 2, "rights": 11, "branch": True, "goal": {"text": f"Task {n}: " + "x" * 600}}, token=OWNER)
        check(not r.error, f"no task: {r}")
    size = max(struct.unpack_from("<Q", m.disk, (20480 + 8192 * i) * 4096 + 16)[0] for i in (0, 1))
    check(size > 3 * 4096, f"the head has only {size} bytes")
    kv(m, value="x")
    old, new = every_power_cut(m, lambda: commit(m))
    check(old != new, "nothing was committed")


def test_m16_power_cut_at_every_step_of_a_commit():
    m = owned()
    m.mcp("put_file", {"path": "/index.html", "content": "after"}, token=OWNER)
    m.mcp("put_file", {"path": "/more.html", "content": "x" * 5000}, token=OWNER)
    m.mcp("firewall_rule", {"deny_ipv4": 0x0A000001, "deny_mask": 0xFFFFFFFF}, token=OWNER)
    old, new = every_power_cut(m, lambda: commit(m))
    check(old[0]["/index.html"] == PAGE and new[0]["/index.html"] == b"after" and new[5] == 0x0A000001, "states")


def test_m16_power_cut_at_every_step_of_the_first_commit():
    m = Machine()
    old, new = every_power_cut(m, lambda: m.claim(OWNER), own_key=False)
    check(old[7] == 1 and new[7] == 3, "claiming the machine makes the owner permanent")


def test_m16_power_cut_at_every_step_of_a_snapshot():
    m = owned()
    old, new = every_power_cut(m, lambda: not m.mcp("snapshot_create", token=OWNER).error)
    check(not old[4] and new[4][0][0]["/index.html"] == PAGE, "the snapshot has other contents")


def test_m16_power_cut_at_every_step_of_a_restore():
    second = "the-second-token-0001"
    m = owned()
    check(not m.mcp("snapshot_create", token=OWNER).error, "snapshot")
    m.mcp("put_file", {"path": "/index.html", "content": "later"}, token=OWNER)
    check(not m.mcp("configure", {"rotate_token": second, "rotate_token_confirm": second}, token=OWNER).error and not m.mcp("commit", token=second).error, "rotation")
    old, new = every_power_cut(m, lambda: not m.mcp("snapshot_restore", {"slot": 0}, token=second).error)
    check(old[0]["/index.html"] == b"later" and new[0]["/index.html"] == PAGE, "contents")
    check(new[6:] == old[6:] and new[6] == hashlib.sha256(b"ADAMANT-ROOT-v1\0" + second.encode()).digest(), "a restore brought old credentials back")


def _fail_each_command(prepare, action_name: str) -> None:
    m = prepare()
    total = None
    nth = 0
    step = 1 if m.sim.backend == "hvf" else 5
    while total is None or nth < total:
        nth += step
        before, staged = world(m), m.state("ST_COW_GEN64", 8)
        n, hit = 0, None

        def fault(op, lba, blocks):
            nonlocal n, hit
            n += 1
            hit = op if n == nth else hit
            return 0x281 if n == nth else 0

        m.sim.nvme_io_fault = fault
        out = m.sim.call(*ACTIONS[action_name])
        m.sim.nvme_io_fault = None
        failed = out == (MASK64 if action_name == "create" else 0)
        if n < nth:
            check(not failed, f"{action_name} failed without a fault")
            break
        if hit == 2 and not failed:                     # a read is asked once more, and that one was answered: nothing is missing
            check(mode(m) == (1, 0) and m.state("ST_COW_GEN64", 8) == staged + 1, f"read {nth} of {action_name} was repeated, and nothing was done")
            now = world(m)
            m.reboot()
            # a reservation commits nothing: what was not committed is gone, the volume with the higher limit is there
            check(mode(m) == (1, 0) and (m.state("ST_COW_GEN64", 8) == staged + 1 if action_name == "reserve" else world(m) == now), f"read {nth} of {action_name} was repeated, and it did not last")
            m = prepare()
            continue
        check(failed, f"command {nth} of {action_name} failed and it reported success")
        check(world(m) == before and m.state("ST_COW_GEN64", 8) == staged, f"command {nth} of {action_name} failed and left a change")
        disk = {b: bytes(m.disk[cf.BANK_LBA[b] * 512 : cf.BANK_LBA[b] * 512 + 0x20000]) for b in cf.BANK_LBA}
        if nth % (4 * step) == 1 or nth > 30:           # what a reboot makes of it
            b = Machine(m.disk, dict(m.nvram))
            check(mode(b) == (1, 0), f"command {nth} of {action_name} failed, then a reboot: {mode(b)}")
        for bank, data in disk.items():
            check(bytes(m.disk[cf.BANK_LBA[bank] * 512 :][:16]) == data[:16], "the reboot changed the disk")
    check(nth > 20, f"only {nth} commands")


ACTIONS = {"commit": ("storage_commit_staged",), "create": ("cow_snapshot_create",), "restore": ("cow_snapshot_restore", 0),
           "reserve": ("storage_reserve_versions",)}


def test_m16_a_failed_write_at_any_step_of_a_commit():
    _fail_each_command(owned, "commit")


def test_m16_a_failed_write_at_any_step_of_a_snapshot():
    _fail_each_command(owned, "create")


def test_m16_a_failed_write_at_any_step_of_a_reservation():
    def prepare():
        m = owned()
        _uncommitted(m)
        return m

    _fail_each_command(prepare, "reserve")


def test_m16_a_failed_write_at_any_step_of_a_restore():
    def prepare():
        m = owned()
        check(m.sim.call("cow_snapshot_create") == 0, "snapshot")
        m.mcp("put_file", {"path": "/index.html", "content": "later"}, token=OWNER)
        check(commit(m), "commit")
        return m

    _fail_each_command(prepare, "restore")


def test_m16_power_actions_wait_for_a_successful_commit():
    m = owned()
    m.sim.nvme_io_fault = lambda op, lba, n: 0x281 if op == 1 else 0
    st, _, _ = m.http("POST", "/_adamant/power", {"action": "reboot"}, token=OWNER)
    r = m.mcp("system_power", {"action": "shutdown"}, token=OWNER)
    m.sim.step_os(2_000_000)
    check(st >= 500 and r.error, f"a power action without a commit was reported as scheduled: {st} {r}")
    check(not m.sim.psci_calls and m.state("ST_PENDING_POWER_OP") == 0, "the machine went down with unsaved state")
    up = m.mcp("system_power", {"action": "ab_upgrade", "version": 7, "signature_valid": True}, token=OWNER)
    check(up.error and m.state("ST_AB_SLOT_B_META", 8) == 0, f"an upgrade that was not saved stays staged: {up}")
    m.sim.nvme_io_fault = None
    st, _, _ = m.http("POST", "/_adamant/power", {"action": "reboot"}, token=OWNER)
    m.sim.step_os(2_000_000)
    check(st == 200 and m.sim.psci_calls, "no reboot")


def test_m16_every_way_to_commit_reports_failure():
    m = owned()
    m.sim.nvme_io_fault = lambda op, lba, n: 0x281 if op == 1 else 0
    for tool, args in (("commit", {}), ("put_file", {"path": "/a.html", "content": "x", "commit": True}), ("delete_file", {"path": "/a.html", "commit": True}),
                       ("configure", {"cache_mode": 1, "commit": True}), ("kv_put", {"key": "a", "value": "1", "commit": True}), ("snapshot_create", {}),
                       ("service_deploy", {"route": "/api/n", "handler_op": 1, "module_sha256": m.handler_digest(1), "commit": True})):
        r = m.mcp(tool, args, token=OWNER)
        check(r.error and r.status >= 500, f"{tool} with commit reported success, or failed for another reason: {r}")
    check(m.http("POST", "/_adamant/commit", {}, token=OWNER)[0] >= 500, "REST commit reported success")
    check(m.acp(6, token=OWNER)[0] >= 500, "ACP commit reported success")
    check(m.acp(3, flags=1, arg0=1, payload=b"a1", token=OWNER)[0] >= 500, "ACP put with commit reported success")


# --- M-17: versions
def kv(m: Machine, **a):
    return m.mcp("kv_put", {"key": "n", **a}, token=OWNER)


def test_m17_a_version_is_never_issued_twice():
    m = owned()
    v1 = kv(m, value="a").data["version"]
    check(commit(m), "commit")
    v2 = kv(m, value="b").data["version"]
    check(v2 > v1, "versions grow")
    m.reboot()                                          # v2 was never committed
    check(m.mcp("kv_get", {"key": "n"}, token=OWNER).data["version"] == v1, "the uncommitted value survived")
    r = kv(m, value="c", cas_mode=1, expected_version=v2)
    check(r.error, "a condition on a version that is gone was met")
    v3 = kv(m, value="c", cas_mode=1, expected_version=v1).data["version"]
    check(v3 > v2, f"version {v3} was issued again")
    m.reboot()
    v4 = kv(m, value="c2").data["version"]
    check(v4 > v3, f"version {v4} was issued again after a second power cut")
    check(all(kv(m, value="d", cas_mode=1, expected_version=v).error for v in (v2, v3)), "A-B-A: the old holder of v2 overwrote a newer value")


def test_m17_versions_survive_a_snapshot_restore():
    m = owned()
    v1 = kv(m, value="a").data["version"]
    check(commit(m) and not m.mcp("snapshot_create", token=OWNER).error, "snapshot")
    v2 = kv(m, value="b").data["version"]
    check(commit(m) and not m.mcp("snapshot_restore", {"slot": 0}, token=OWNER).error, "restore")
    got = m.mcp("kv_get", {"key": "n"}, token=OWNER).data
    check(got["version"] == v1 and got["value"] == "a", f"restored record: {got}")
    v3 = kv(m, value="c").data["version"]
    check(v3 > v2, f"version {v3} after {v2} had been issued")
    new = m.mcp("kv_put", {"key": "fresh", "value": "1"}, token=OWNER).data["version"]
    check(new > v2, f"a new key starts at {new}, which another record may have had")


def _values(m: Machine) -> list[dict]:
    return [cf.kvs(m.workspace(EQU[bank], 0x20000)) for bank in ("WS_LIVE_COW_OFF", "WS_STAGE_COW_OFF")]


def test_m17_a_put_happens_in_both_volumes_or_in_neither():
    for bank in ("WS_STAGE_COW_OFF", "WS_LIVE_COW_OFF"):
        m = owned()
        kv(m, value="a")
        check(commit(m), "commit")
        base = WS_ALLOC_BASE + EQU[bank]                # one volume is full, the other could still take the value
        tab = bytes(m.sim.cpu.mem_read(base, cf.DATA_OFF))
        i, e = max(cf.entries(tab, cf.INODE_OFF, cf.INODE_MAX, cf.INODE_STRIDE), key=lambda x: struct.unpack_from("<I", x[1], 8)[0])
        m.sim.cpu.mem_write(base + cf.INODE_OFF + i * cf.INODE_STRIDE + 0xC, struct.pack("<I", cf.ARENA_CAP - struct.unpack_from("<I", e, 8)[0]))
        before = _values(m)
        r = kv(m, value="b" * 5000)
        # a draft has a place of its own: the commit finds out, publishes nothing and keeps it
        check(not r.error and commit(m) is False, f"published although {bank} has no room: {r}")
        check(m.mcp("rollback", token=OWNER).data["dropped"] == 1, "the draft is gone")
        check(_values(m) == before, f"{bank} has no room and the other volume took the value")


def test_m17_a_condition_has_to_hold_in_both_volumes():
    m = owned()
    v = kv(m, value="a").data["version"]
    check(commit(m), "commit")
    base = WS_ALLOC_BASE + LIVE
    tab = m.workspace(LIVE, cf.DATA_OFF)
    i = next(i for i, e in cf.entries(tab, cf.KV_OFF, cf.KV_MAX, cf.KV_STRIDE) if e[0x20:0x22] == b"n\0")
    m.sim.cpu.mem_write(base + cf.KV_OFF + i * cf.KV_STRIDE + 4, struct.pack("<I", v + 1))      # what readers see is newer
    before = _values(m)
    check(kv(m, value="b", cas_mode=1, expected_version=v).error and _values(m) == before, "a condition that fails in the running volume was met")


def test_m17_versions_end_instead_of_starting_over():
    m = owned()
    v = kv(m, value="a").data["version"]
    m.poke_state("ST_KV_FLOOR", struct.pack("<Q", 0xFFFFFFFF))
    before = _values(m)
    check(kv(m, value="b").error and _values(m) == before, "a version after the last one")
    check(m.mcp("kv_get", {"key": "n"}, token=OWNER).data["version"] == v, "the record changed")


def test_m17_the_reservation_is_durable_before_a_version_beyond_it():
    m = owned()
    reserved = m.state("ST_KV_RESERVED", 8)
    check(cf.parse_header(ring(m, newest(m)))["kv_reserved"] == reserved > 4000, f"reservation {reserved}")
    m.poke_state("ST_KV_FLOOR", struct.pack("<Q", reserved))
    v = kv(m, value="x").data["version"]
    check(v == reserved + 1 and cf.parse_header(ring(m, newest(m)))["kv_reserved"] >= v, "issued a version that no volume on the disk declares")
    m.poke_state("ST_KV_FLOOR", struct.pack("<Q", m.state("ST_KV_RESERVED", 8)))
    m.sim.nvme_io_fault = lambda op, lba, n: 0x281 if op == 1 else 0
    check(kv(m, value="y").error, "issued it although the reservation could not be stored")
    m.sim.nvme_io_fault = None
    check(m.mcp("kv_get", {"key": "n"}, token=OWNER).data["value"] == "x", "the refused put changed the value")


def _uncommitted(m: Machine) -> dict:
    """Leave a change in every tree, and return what the disk must go on saying."""
    for tool, args in (("kv_put", {"key": "draft", "value": "not approved"}), ("put_file", {"path": "/index.html", "content": "draft"}),
                       ("firewall_rule", {"deny_ipv4": 0xCB007109, "deny_mask": 0xFFFFFFFF}), ("configure", {"csp_strict": True}),
                       ("service_deploy", {"route": "/api/draft", "handler_op": 1, "module_sha256": m.handler_digest(1), "public": True})):
        r = m.mcp(tool, args, token=OWNER)
        check(not r.error, f"{tool}: {r}")
    return _on_disk(m)


def _on_disk(m: Machine) -> dict:
    vol = ring(m, newest(m))
    h = cf.check(vol, newest(m), keys(m))
    return {"header": {k: v for k, v in h.items() if k not in ("generation", "bank", "kv_reserved", "digest", "mac", "meta")}, "meta": h["meta"] >> 15 & 0x1FFFFFFFF,
            "rest": bytes(vol[cf.SEAL_OFF + cf.SEAL_BYTES :]), "front": bytes(vol[cf.HDR : cf.SEAL_OFF]), "secrets": cf.unseal(vol, keys(m))}


def _use_up_versions(m: Machine) -> None:
    m.poke_state("ST_KV_FLOOR", struct.pack("<Q", m.state("ST_KV_RESERVED", 8)))


def test_r2_more_versions_are_reserved_and_nothing_else_is_committed():
    """A put needs WRITE, and a public service needs nobody: neither may make the drafts of others durable."""
    m = owned()
    writer = m.seal(NS_KV, WRITE)
    before = _uncommitted(m)
    commits, dirty = m.state("ST_NVME_COMMITS"), m.state("SVP_DIRTY")
    for n in range(3):                      # into either ring, and from a volume that was itself written this way
        gen, bank, reserved = m.state("ST_COW_GEN64", 8), newest(m), m.state("ST_KV_RESERVED", 8)
        _use_up_versions(m)
        r = m.mcp("kv_put", {"key": "n", "value": str(n)}, token=writer)
        check(not r.error and r.data["version"] == reserved + 1, f"put {n}: {r}")
        check(newest(m) == 3 - bank and m.state("ST_COW_GEN64", 8) == gen + 1, "no volume was written")
        check(_on_disk(m) == before, f"put {n} committed something")
        check(cf.parse_header(ring(m, newest(m)))["kv_reserved"] >= reserved + 1, "the reservation is not on the disk")
        check((m.state("ST_NVME_COMMITS"), m.state("SVP_DIRTY")) == (commits, dirty), "it counts as a commit")
        check(m.mcp("status").data["staged_dirty"] is True, "nothing is said to be uncommitted")
    m.reboot()
    check(mode(m) == (1, 0) and is_owner(m, OWNER), f"after a power cut: {mode(m)}")
    check(page(m) == PAGE and not m.mcp("kv_get", {"key": "draft"}, token=OWNER).data["found"], "a draft survived the power cut")
    check(m.http("GET", "/api/draft")[0] == 404 and m.state("ST_FW_DENY_IP") == 0, "a service or a rule survived the power cut")
    check(kv(m, value="next").data["version"] > reserved + 1, "a version was issued twice")


def test_r2_more_versions_are_not_reserved_on_top_of_another_volume():
    """What is signed again has to be the volume that was committed last, not one that somebody put in its place."""
    m = owned()
    old, bank = bytes(ring(m, newest(m))), newest(m)
    for content in ("second", "third"):
        m.mcp("put_file", {"path": "/index.html", "content": content}, token=OWNER)
        check(commit(m), "commit")
    check(newest(m) == bank, "the same ring again")
    now = bytes(ring(m, bank))
    changed = bytearray(now)
    changed[cf.DATA_OFF] ^= 1
    for what, vol in (("an older volume", old), ("a changed volume", bytes(changed)), ("nothing", bytes(8192))):
        put_bank(m, bank, vol)
        other = bytes(ring(m, 3 - bank))
        _use_up_versions(m)
        r = kv(m, value="x")
        if hasattr(m, "name_volume"):       # what is signed again is the volume in memory: it never comes from the disk
            check(not r.error and newest(m) == 3 - bank, f"{what}: {r}")
            m.reboot()
            check(mode(m) == (1, 0) and page(m) == b"third" and not m.mcp("kv_get", {"key": "n"}, token=OWNER).data["found"], f"{what} was signed again")
            check(commit(m) and newest(m) == bank, "commit")
            continue
        check(r.error and r.status == 507 and bytes(ring(m, 3 - bank)) == other, f"{what} was signed again: {r}")
    if not hasattr(m, "name_volume"):
        put_bank(m, bank, now)
    check(not kv(m, value="x").error, "the real volume is refused")
    m.reboot()
    check(page(m) == b"third" and mode(m) == (1, 0), "the page is lost")


def test_m16_power_cut_at_every_step_of_a_reservation():
    m = owned()
    before = _uncommitted(m)
    _use_up_versions(m)
    old, _ = every_power_cut(m, lambda: not kv(m, value="x").error, commits=False)
    check(old[0]["/index.html"] == PAGE and "draft" not in old[1], "states")
    check(before["secrets"]["auth_mode"] == 3, "the owner")


def test_r1_a_snapshot_commits_what_is_staged():
    """Settings and services, that is: a draft of a file or a record stays one, whoever takes the snapshot."""
    m = owned()
    m.mcp("kv_put", {"key": "r1", "value": "second", "commit": True}, token=OWNER)
    m.mcp("kv_put", {"key": "r1", "value": "draft"}, token=OWNER)
    m.mcp("put_file", {"path": "/index.html", "content": "draft"}, token=OWNER)
    check(not m.mcp("configure", {"cache_mode": 1}, token=OWNER).error, "a setting")
    webonly, backup = m.seal(NS_WEB, WRITE | COMMIT), m.seal(NS_DUMP, COMMIT)
    drafts = lambda: [(f["path"], f["principal"], f["conflict"]) for f in m.mcp("list_files", {"source": "staged"}, token=OWNER).data["files"]]
    check(m.mcp("snapshot_create", token=backup).status == 403, "a seal without /sys made the setting durable")
    m.sim.nvme_io_fault = lambda op, lba, n: 0x281 if op == 1 else 0
    check(m.mcp("snapshot_create", token=OWNER).status == 507, "a snapshot without a disk")
    m.sim.nvme_io_fault = None
    check(page(m) == PAGE and m.state("SVP_DIRTY") == NS_SYS and m.mcp("commit", token=webonly).status == 403, "the failed snapshot changed what is staged")
    check(not m.mcp("snapshot_create", token=OWNER).error, "snapshot")
    check(page(m) == PAGE and m.state("SVP_DIRTY") == 0 and drafts() == [("/index.html", 1, False)] and m.mcp("status").data["staged_dirty"], "the draft was published or lost")
    walk = lambda path: m.mcp("ns_walk", {"path": path}, token=OWNER).data
    check(walk("/dump/0/web/index.html")["content"] == PAGE.decode() and walk("/dump/0/kv/r1")["value"] == "second", "the snapshot holds something else")
    check(m.mcp("kv_get", {"key": "r1"}, token=OWNER).data["value"] == "draft", "the draft of the record was lost")
    check(not m.mcp("rollback", token=OWNER).error and drafts() == [] and not m.mcp("status").data["staged_dirty"], "the draft is still there")
    m.reboot()
    check(page(m) == PAGE and m.mcp("kv_get", {"key": "r1"}, token=OWNER).data["value"] == "second" and mode(m) == (1, 0), "the snapshot was not durable")


# --- M-18: only our own partition
def _gpt(disk: bytearray, change=None, entries=None, fix: bool = True) -> None:
    hdr = bytearray(disk[512:604])
    tab = bytearray(disk[1024 : 1024 + 16384])
    if entries:
        entries(tab)
    if change:
        change(hdr)
    if fix:
        struct.pack_into("<I", hdr, 88, zlib.crc32(tab))
        struct.pack_into("<I", hdr, 16, 0)
        struct.pack_into("<I", hdr, 16, zlib.crc32(hdr))
    disk[512:604], disk[1024 : 1024 + 16384] = hdr, tab


def _pack(fmt, at, *v):
    return lambda b: struct.pack_into(fmt, b, at, *v)


def test_m18_a_foreign_disk_is_not_written():
    third = 2 * 128
    cases = {
        "no partition table": lambda d: d.__setitem__(slice(0, 40 * 512), bytes(40 * 512)),
        "wrong header checksum": lambda d: _gpt(d, _pack("<Q", 40, 99), fix=False),
        "wrong entry checksum": lambda d: _gpt(d, None, _pack("<Q", 128 + 48, 1), fix=False),
        "another partition type": lambda d: _gpt(d, None, _pack("<Q", 128, 1)),
        "another partition identity": lambda d: _gpt(d, None, _pack("<Q", 128 + 16, 1)),
        "our partition starts later": lambda d: _gpt(d, None, _pack("<Q", 128 + 32, cf.RING_A_LBA + 8)),
        "our partition ends early": lambda d: _gpt(d, None, _pack("<Q", 128 + 40, cf.END_LBA - 2)),
        "our partition runs past the disk": lambda d: _gpt(d, None, _pack("<Q", 128 + 40, len(d) // 512)),
        "the first partition overlaps": lambda d: _gpt(d, None, _pack("<Q", 40, cf.RING_A_LBA)),
        "a third partition inside ours": lambda d: _gpt(d, None, lambda t: (_pack("<QQ", third, 7, 7)(t), _pack("<QQQQ", third + 16, 8, 8, cf.SNAP0_LBA, cf.SNAP0_LBA + 99)(t))),
        "our partition twice": lambda d: _gpt(d, None, lambda t: t.__setitem__(slice(third, third + 128), t[128:256])),
        "backup header beyond the disk": lambda d: _gpt(d, _pack("<Q", 32, 1 << 40)),
        "another table size": lambda d: _gpt(d, _pack("<II", 80, 256, 64)),
        "a copy of the backup header": lambda d: _gpt(d, _pack("<Q", 24, len(d) // 512 - 1)),
    }
    for what, change in cases.items():
        disk = factory_disk()
        change(disk)
        keep = hashlib.sha256(disk).digest()
        m = Machine(disk)
        expect_refused(m, cf.BAD_LAYOUT)
        check(hashlib.sha256(disk).digest() == keep, f"{what}: the disk was changed")
        check(m.http("GET", "/")[0] == 200, f"{what}: factory content is not served")


def test_m18_a_namespace_we_cannot_address_is_refused():
    for what, sim_args, prepare in (("too small", {"namespace_lbas": cf.END_LBA - 1}, None), ("4 KiB blocks", {}, lambda s: setattr(s, "nvme_lba_format", 12 << 16)),
                                    ("blocks with metadata", {}, lambda s: setattr(s, "nvme_lba_format", 9 << 16 | 8))):
        m = Machine(boot=False, **sim_args)
        m.boot(prepare)
        check(mode(m) == (2, cf.BAD_LAYOUT), f"{what}: {mode(m)}")
        check(not any(op == 1 for op, _, _ in m.sim.nvme_log), f"{what}: the disk was written to")


def test_m18_no_write_outside_our_partition():
    m = owned()
    m.mcp("snapshot_create", token=OWNER)
    check(all(cf.RING_A_LBA <= lba and lba + n <= cf.END_LBA for op, lba, n in m.sim.nvme_log if op == 1), "a write outside the partition")
    log = len(m.sim.nvme_log)
    for lba in (0, 1, 2048, cf.RING_A_LBA - 1, cf.RING_A_LBA - 7, cf.END_LBA - 7, cf.END_LBA, 1 << 40, MASK64 - 3):
        check(m.sim.call("nvme_io_4k", 1, lba, SCRATCH) == MASK64, f"the driver accepts a write to block {lba:#x}")
    check(len(m.sim.nvme_log) == log, "the driver sent it")


# --- M-20: one description of the format
def test_m20_the_factory_volume_is_what_the_format_says():
    m = Machine()
    vol = ring(m, cf.BANK_RING_A)
    h = cf.parse_header(vol)
    check(h["magic"] == b"ADMNTCOW" and h["bank"] == 0 and h["schema"] == 2 and h["generation"] == 1, f"factory superblock {h}")
    cf.check_structure(vol, cf.BANK_FACTORY)
    # 7 = the factory volume. The program knows none: without a floor whatever it didn't sign isn't there, and with one it is refused.
    check(machine_verdict(m, vol, cf.BANK_RING_A) == (cf.BAD_MAC if hasattr(m, "name_volume") else 7), "the untouched factory volume is not recognised")
    check(m.state("ST_COW_GEN64", 8) == 1 and m.state("ST_NVME_ACTIVE_RING") == 0, "the first boot runs from the image")
    for at in (0x68, 0x5C, 0x200, cf.DATA_OFF + 100):   # changed, and with a new SHA-256: not the factory volume any more
        bad = bytearray(vol)
        bad[at] ^= 4
        check(machine_verdict(m, cf.resign(bad), cf.BANK_RING_A) == cf.BAD_MAC, f"accepted a factory volume with byte {at:#x} changed")


def test_c01_the_image_names_itself_in_every_volume():
    own = BUILD / "build_record.json"         # a development image has its own
    record = json.loads((own if own.exists() else ROOT / "proof/build_record.json").read_text())
    m = owned()
    image = m.state_bytes("ST_IMAGE_SHA256", 32)
    payload = bytearray(artifacts.efi_path(BUILD)[0].read_bytes()[0x1000 : 0x1000 + record["payload_bytes"]])
    check(hashlib.sha256(payload).hexdigest() == record["payload_sha256"], "the build record names another image")
    # HVF stops at the simulator's hooks through instructions it writes over the image: the kernel hashes those too. Unicorn
    # writes none, so there the machine's digest has to be the one in the build record.
    for addr in getattr(m.sim.cpu, "patched", {}):
        at = addr - sim_module.EFI_LOAD_BASE - 0x1000
        if 0 <= at < len(payload):
            payload[at : at + 4] = m.sim.cpu.mem_read(addr, 4)
    want = hashlib.sha256(payload).digest()
    check(image == want, f"the running image is {image.hex()}, expected {want.hex()}")
    check(f"[IMAGE] sha256={image.hex()}" in bytes(m.sim.uart_out).decode("latin-1"), "the console does not name the image")
    m.mcp("snapshot_create", token=OWNER)
    headers = {bank: bytes(m.disk[lba * 512 : lba * 512 + 0x100]) for bank, lba in cf.BANK_LBA.items()}
    written = [bank for bank, h in headers.items() if any(h[EQU["COWH_GEN"] :][:8])]
    named = [bank for bank in written if headers[bank][EQU["COWH_IMAGE"] :][:32] == image]
    check(len(named) >= 2, f"volumes {written}, of these name the image: {named}")


def test_m20_the_machine_and_the_tools_write_the_same_format():
    m = _with_service()
    check(not m.mcp("snapshot_create", token=OWNER).error, "snapshot")
    k = keys(m)
    for bank in (*RINGS, cf.BANK_SNAP0):
        vol = ring(m, bank)
        h = cf.check(vol, bank, k)
        check(cf.files(vol)["/index.html"] == PAGE and cf.kvs(vol)["stock"][1] == b"41", f"bank {bank:#x}: contents")
        rebuilt = cf.pack_header(**{n: v for n, v in h.items()})
        check(rebuilt == bytes(vol[: cf.HDR]), "the superblock does not survive a round trip")


# --- L-04: the audit trail
def trail(m: Machine) -> tuple[bytes, int, bytes]:
    return m.workspace(LIVE, cf.DATA_OFF), m.state("ST_AUDIT_COUNT"), m.state_bytes("ST_AUDIT_HEAD", 32)


def record(m: Machine, text: bytes, status: int = 200) -> None:
    m.sim.cpu.mem_write(SCRATCH, text)
    m.sim.call("audit_record_event", SCRATCH, len(text), status)


def test_l04_the_chain_is_keyed_and_continues_over_reboots():
    m = owned()
    k = keys(m)
    for n in range(70):                                 # past the 64 records of the ring
        record(m, b"event %d" % n)
    vol, count, head = trail(m)
    check(cf.audit_verify(vol, count, head, k) and m.sim.call("audit_verify_live") == 1, "the chain does not verify")
    check(not cf.audit_verify(vol, count, head, cf.derive_keys(bytes(32))), "the chain verifies without the key")
    check(commit(m), "commit")
    _, count, head = trail(m)
    m.reboot()
    vol, after, now = trail(m)
    check(after > count and cf.audit_verify(vol, after, now, k), "the chain broke at the reboot")
    seqs = [struct.unpack_from("<Q", r)[0] for r in cf.audit_records(vol, after)]
    check(seqs == list(range(after - 63, after + 1)), "numbers are missing")


def test_l04_records_name_the_principal_and_the_request():
    m = owned()
    m.poke_state("ST_CALLER_ID", struct.pack("<Q", 0x1122334455667788))
    m.poke_state("ST_REQ_ID", struct.pack("<Q", 0x99AABBCC))
    record(m, b"x" * 200, 403)
    vol, count, head = trail(m)
    rec = cf.audit_records(vol, count)[-1]
    seq, _, _, status, size = struct.unpack_from("<QQQII", rec)
    check((seq, status, size) == (count, 403, 79) and rec[0x20:0x6F] == b"x" * 79 and rec[0x6F] == 0, "record fields")
    check(struct.unpack_from("<QQ", rec, 0x70) == (0x1122334455667788, 0x99AABBCC), "principal and request are not in the record")
    check(cf.audit_verify(vol, count, head, keys(m)), "they are not in the chain")


def test_l04_changed_cut_and_reordered_records_are_found():
    m = owned()
    for n in range(70):
        record(m, b"event %d" % n)
    base = WS_ALLOC_BASE + LIVE
    count = m.state("ST_AUDIT_COUNT")
    tab = m.workspace(LIVE, cf.DATA_OFF)
    a, b = cf.AUDIT_OFF + 5 * 128, cf.AUDIT_OFF + 6 * 128
    for what, at, data in (("text", a + 0x20, b"E"), ("status", a + 0x18, b"\1"), ("time", a + 8, bytes([tab[a + 8] ^ 0xFF])), ("principal", a + 0x70, b"\7"), ("request", a + 0x78, b"\7"), ("chain field", a + 0x10, b"\1\2"),
                           ("two records swapped", a, tab[b : b + 128] + tab[a : a + 128]), ("a record removed", a, bytes(128)), ("the base", cf.AUDBASE_OFF, b"\1\2")):
        m.sim.cpu.mem_write(base + at, data)
        check(m.sim.call("audit_verify_live") == 0, f"not noticed: {what}")
        m.sim.cpu.mem_write(base + at, tab[at : at + len(data)])
    m.poke_state("ST_AUDIT_COUNT", struct.pack("<I", count - 1))
    check(m.sim.call("audit_verify_live") == 0, "the last record was cut off and nobody noticed")
    m.poke_state("ST_AUDIT_COUNT", struct.pack("<I", count))
    check(m.sim.call("audit_verify_live") == 1, "the untouched trail does not verify")


def test_l04_a_restore_and_a_rollback_keep_the_trail():
    m = owned()
    check(not m.mcp("snapshot_create", token=OWNER).error, "snapshot")
    record(m, b"after the snapshot")
    count = m.state("ST_AUDIT_COUNT")
    check(not m.mcp("snapshot_restore", {"slot": 0}, token=OWNER).error and not m.mcp("rollback", token=OWNER).error, "restore, rollback")
    vol, now, head = trail(m)
    check(now > count and any(b"after the snapshot" in r for r in cf.audit_records(vol, now)), "records are gone")
    check(cf.audit_verify(vol, now, head, keys(m)), "the chain broke")
    m.reboot()
    check(cf.audit_verify(*trail(m), keys(m)), "the chain broke at the reboot")


def test_m17_a_full_volume_can_be_kept_eight_times_and_replaced_each_time():
    """The most that a machine may hold at once: nearly 6 MiB published, eight kept states that share nothing with it or with each other, and as much again as drafts."""
    m = Machine()
    if m.sim.backend == "unicorn":
        raise Skip("takes hours without the hvf backend")
    m.claim()
    n, size = 52, 110000
    text = lambda turn, i: chr(97 + (i + turn) % 26) * size  # noqa: E731

    def fill(turn: int) -> None:
        for i in range(n):
            r = m.mcp("put_file", {"path": f"/f{i}", "content": text(turn, i)}, token=m.token)
            check(not r.error, f"turn {turn}, file {i}: {r}")

    fill(0)
    check(not m.mcp("commit", token=m.token).error, "the first commit")
    for turn in range(1, 9):
        r = m.mcp("snapshot_create", token=m.token)
        check(not r.error, f"snapshot {turn}: {r}")
        fill(turn)
        r = m.mcp("commit", token=m.token)
        check(not r.error and r.data["published"] == n, f"commit {turn}: {r}")
    check(m.http("GET", "/f3")[2] == text(8, 3).encode(), "the last state")
    m.reboot()
    for slot in (0, 7, 3):
        r = m.mcp("snapshot_restore", {"slot": slot}, token=m.token)
        check(not r.error, f"restore {slot}: {r}")
        for i in (0, n - 1):
            check(m.http("GET", f"/f{i}")[2] == text(slot, i).encode(), f"file {i} of snapshot {slot}")
    m.reboot()
    check(m.http("GET", "/f9")[2] == text(3, 9).encode(), "the restored state after a restart")
    check(m.prg("PRG_STOPS") == 0 and m.prg("PRG_LOST") == 0, "the program was stopped")
