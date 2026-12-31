"""CPU entry, page tables, DMA memory, EL0 isolation and firmware runtime calls (H-11, H-12, M-14, M-19, M-26)."""
from harness import *
from uc_cpu import page_permissions, walk_tables

WS = WS_ALLOC_BASE


def stub(m: Machine, name: str) -> int:
    return EQU[name.upper()]


def el0(m: Machine, name: str, arg: int = 0) -> tuple[int, int]:
    """(x0, status) of one EL0 stub: 0 = done, 1 = fault, 2 = out of fuel."""
    if PROGRAM:                     # which has floating point at EL0; the stubs run as they do in the self-test, before it
        m.sim.cpu.set_sysreg("CPACR_EL1", 1 << 20)
    x0 = m.sim.call("el0_enter", arg, 0, 0, stub(m, name))
    if PROGRAM:
        m.sim.cpu.set_sysreg("CPACR_EL1", 3 << 20)
    return x0, m.state("CPU_EL0_STATUS")


def tables(m: Machine) -> dict[int, int]:
    return walk_tables(m.sim.cpu.mem_read, m.sim.cpu.sysreg("TTBR0_EL1"))


def deployed(m: Machine) -> str:
    owner = m.claim()
    r = m.deploy("/api/n", 1, public=True)
    check(not r.error, f"could not deploy the service: {r}")
    return owner


# --- H-12: no MMU, no boot
def test_h12_a_handover_without_the_mmu_is_refused():
    for el in (1, 2):
        m = Machine(boot=False)
        if el == 2 and m.sim_args.get("backend", pick_backend()) != "hvf":
            continue
        m.boot(expect_ready=False, mmu_on=False, el=el)
        check(not m.sim.ready_reached, f"the machine served requests without an MMU (EL{el})")
        check(not m.sim.exited_boot_services, f"it left the firmware before it noticed (EL{el})")
        check(m.sim.cpu.reg_read(UC_ARM64_REG_X0) == 0xFFFFFFFFFFFFFFFF, "the firmware was not told that the image failed")


def test_h11_the_program_asks_the_firmware_for_an_end_or_a_restart_and_nothing_else():
    """The word comes from EL0. PSCI has more: one of its functions starts a processor at an address."""
    m = Machine()
    for word in (1, 4, 5, 0xFFFFFFFF):
        m.poke_state("ST_PENDING_POWER_OP", struct.pack("<I", word))
        m.sim.run_for(0.02)
        check(m.state("ST_PENDING_POWER_OP") == 0 and not m.sim.psci_calls + m.sim.other_calls, f"{word:#x}: {m.sim.psci_calls} {[hex(x) for x in m.sim.other_calls]}")
    check(m.http("GET", "/health")[0] in (200, 404), "the machine does not answer")


def test_h12_an_el2_handover_ends_at_el1_on_our_own_tables():
    if pick_backend() != "hvf":
        raise Skip("EL2 needs the hvf backend")
    m = Machine(el=2)
    check(m.state("CPU_ENTRY_CLASS") == 2, "the entry level was not recorded")
    check(m.sim.cpu.regs[34] & 15 in (4, 5), f"the kernel still runs above EL1: {m.sim.cpu.regs[34]:#x}")
    check(m.state("CPU_EL0_READY") == 1, "EL0 is not isolated after an EL2 entry")
    st, _, _ = m.http("GET", "/")
    check(st == 200, f"no service after an EL2 entry: {st}")


def test_h12_no_descriptor_is_accepted_that_the_policy_forbids():
    m = Machine()
    page, af, ro, user, pxn, uxn, wb = 3, 1 << 10, 1 << 7, 1 << 6, 1 << 53, 1 << 54, 1 << 2
    root, spare = WS + EQU["WS_PTABLES_OFF"], 0x3F000000
    for what, attr in (("a block descriptor", 1 | af | ro | pxn | uxn | wb), ("writable and executable", page | af | uxn | wb),
                       ("writable and executable at EL0", page | af | user | pxn | wb), ("executable device memory", page | af | ro | uxn)):
        before = m.state("ST_MMU_PTE_CHECKED")
        check(m.sim.call("mmu_map_page_4k", root, spare, attr) == 0, f"mapped {what}: {attr:#x}")
        check(spare not in tables(m) and m.state("ST_MMU_PTE_CHECKED") == before, f"the refused descriptor was stored: {what}")


# --- M-14
def test_m14_the_descriptor_policy_rejects_blocks():
    m = Machine()
    for d in (1, 0x401, 0x40000401, 2, 1 << 54 | 0x701):
        check(m.sim.call("bf_mmu_wx_valid", d) == 0, f"accepted {d:#x}, which is not a page descriptor")
    check(m.sim.call("bf_mmu_wx_valid", 0) == 1, "an unmapped entry is fine")


def test_m14_every_live_descriptor_obeys_w_xor_x():
    m = Machine()
    report = m.sim.enforce_4level_mmu_tables()
    check(report["mapped_4k_pages"] == m.state("ST_MMU_PTE_CHECKED"), f"pages exist that nobody checked: {report}")


# --- M-26: failures propagate, code cannot run on
def test_m26_a_mapping_failure_is_reported():
    m = Machine()
    root = WS + EQU["WS_PTABLES_OFF"]
    m.poke_state("ST_PT_NEXT_PAGE", struct.pack("<I", 256))
    check(m.sim.call("mmu_map_range_checked", root, 0x7F_C000_0000, 0x4000, 4) == 0, "no table page was left, and the mapping succeeded")
    m2 = Machine()
    attr = m2.sim.call("bf_mmu_pte_attr", 0)
    check(m2.sim.call("mmu_map_page_4k", root, WS + EQU["WS_TCP_RX_OFF"], attr | 0) == 0, "a page was silently mapped a second way")


def test_m26_an_endless_handler_stops_at_its_limit():
    m = Machine()
    _, status = el0(m, "el0_stub_spin")
    check(status == 2, f"the loop ended with status {status}")
    check(m.state("CPU_STEPS", 8) == EQU["EL0_FUEL"], f"it ran {m.state('CPU_STEPS', 8)} instructions, the limit is {EQU['EL0_FUEL']}")
    st, _, _ = m.http("GET", "/")
    check(st == 200, f"the machine does not answer after an endless handler: {st}")


def test_m26_a_kernel_fault_halts_and_says_where():
    m = Machine()
    m.sim.uart_out.clear()
    m.sim.call("uart_puts", 0x7F_0000_0000)
    check(m.sim.cpu.halted, "the kernel went on after a fault in its own code")
    line = m.sim.uart_out.decode("latin-1")
    check("[PANIC] esr=" in line and "far=0000007f00000000" in line, f"the console does not say what happened: {line!r}")


# --- H-11: EL0 is a boundary
def test_h11_a_handler_reaches_nothing_but_its_own_stack():
    m = Machine()
    ro, rw = UC_PROT_READ | UC_PROT_EXEC, UC_PROT_READ | UC_PROT_WRITE
    user = {va - WS: page_permissions(d, True)[1] for va, d in tables(m).items() if page_permissions(d, True)[1]}
    code, checked = EQU["WS_EL0_CODE_OFF"], EQU["WS_EL0_CHECKED_OFF"]
    # The program has its image, the kernel's checked code, its stack and its arena, and nothing in between.
    image = range(m.syms["program_begin"] + EFI_LOAD_BASE - WS, m.syms["program_end"] + EFI_LOAD_BASE - WS, 4096)
    own = {at: rw for off, size in (("WS_PRG_STACK_OFF", "WS_PRG_STACK_BYTES"), ("WS_ARENA_OFF", "WS_ARENA_BYTES")) for at in range(EQU[off], EQU[off] + EQU[size], 4096)}
    own |= dict.fromkeys(image, ro) | dict.fromkeys(range(checked, checked + EQU["WS_EL0_CHECKED_BYTES"], 4096), ro)
    check({at: user.pop(at, 0) for at in own} == own, "the program's own memory")
    kernel = bytes(m.sim.cpu.mem_read(EFI_LOAD_BASE + m.syms["kernel_begin"], m.syms["kernel_end"] - m.syms["kernel_begin"]))
    check(m.workspace(checked, EQU["WS_EL0_CHECKED_BYTES"]) == kernel.ljust(EQU["WS_EL0_CHECKED_BYTES"], b"\0"), "the checked code at EL0 is not the kernel's")
    check(user == {code: ro, code + 0x1000: ro, EQU["WS_EL0_STACK_OFF"]: rw}, f"EL0 can reach {user}")
    secret = {"kernel state": "WS_STATE_OFF", "requests": "WS_TCP_RX_OFF", "TLS sessions": "WS_TLS_SESS_OFF", "answers": "WS_TCP_TX_OFF", "page tables": "WS_PTABLES_OFF",
              "NVMe queues": "WS_NVME_OFF", "ENA buffers": "WS_ENA_OFF", "kernel code": "WS_STAGE2_OFF"}
    for what, off in secret.items():
        x0, status = el0(m, "el0_stub_load", WS + EQU[off])
        check((x0, status) == (0, 1), f"EL0 read the {what}: {x0:#x} status {status}")
        before = m.workspace(EQU[off], 8)
        _, status = el0(m, "el0_stub_store", WS + EQU[off])
        check(status == 1 and m.workspace(EQU[off], 8) == before, f"EL0 wrote the {what}")
    _, status = el0(m, "el0_stub_store", WS + checked)
    check(status == 1, "EL0 wrote the checked code")
    for addr, what in ((UART_MMIO, "the console"), (NVME_MMIO, "NVMe registers"), (EFI_LOAD_BASE + 0x1000, "the kernel image"), (WS + code, None)):
        _, status = el0(m, "el0_stub_store", addr)
        check(status == 1, f"EL0 wrote {what or 'its own code'}")


def test_h11_a_handler_cannot_use_system_registers_or_floating_point():
    m = Machine()
    for name in ("el0_stub_sysreg", "el0_stub_fp"):
        check(el0(m, name) == (0, 1), f"{name} was not stopped")


def test_h11_nothing_of_the_kernel_is_left_in_registers_or_on_the_stack():
    m = Machine()
    check(el0(m, "el0_stub_regs") == (0, 0), "a register the handler was not given is not zero")
    m.sim.cpu.mem_write(WS + EQU["WS_EL0_STACK_OFF"], b"\xa5" * 4096)
    el0(m, "el0_stub_regs")
    check(not any(m.workspace(EQU["WS_EL0_STACK_OFF"], 4096)), "the previous run's stack is readable")


def test_h11_services_do_not_run_when_isolation_is_not_in_force():
    m = Machine()
    owner = deployed(m)
    st, _, body = m.http("GET", "/api/n?param=5")
    check(st == 200, f"the service does not work at all: {st} {body[:100]!r}")
    m.poke_state("CPU_EL0_READY", bytes(4))
    st, _, body = m.http("GET", "/api/n?param=5")
    check(st == (500 if PROGRAM else 503), f"a service ran without isolation: {st} {body[:100]!r}")
    st, _, _ = m.http("GET", "/_adamant/status", token=owner)
    check(st == (500 if PROGRAM else 200), f"the status without isolation: {st}")     # all of the program is behind that boundary, so nothing of it runs


def test_h11_a_faulting_service_leaves_the_kernel_intact():
    m = Machine()
    owner = deployed(m)
    volumes = {n: m.workspace(EQU[n], 0x600000) for n in ("WS_LIVE_COW_OFF", "WS_STAGE_COW_OFF")}
    st, _, body = m.http("GET", "/api/n?fault=1", token=owner)
    check(st == 500 and b"worker_fault_isolated" in body, f"{st} {body[:120]!r}")
    for n, old in volumes.items():
        new = m.workspace(EQU[n], 0x600000)
        changed = [i for i in range(0, len(old), 4) if old[i : i + 4] != new[i : i + 4]] if old != new else []
        check(len(changed) <= 1, f"the fault changed {n} at {[hex(i) for i in changed[:8]]}, not only the service's fault count")
    check(m.state("CPU_MODE") == 0, "the kernel thinks it is still running the worker")
    st, _, _ = m.http("GET", "/api/n?param=5")
    check(st == 200, f"the service is dead after one fault: {st}")


# --- M-19: DMA memory
def test_m19_devices_touch_only_non_cacheable_memory():
    m = Machine(boot=False)
    m.boot(prepare=lambda sim: setattr(sim, "dma_log", set()))
    m.sim.dma_log.clear()
    owner = m.claim()
    check(not m.mcp("kv_put", {"key": "k", "value": "1", "commit": True}, token=owner).error, "the write was refused")
    pages = tables(m)
    check(m.sim.dma_log, "no DMA was seen")
    for page in sorted(m.sim.dma_log):
        d = pages.get(page)
        check(d is not None and d >> 2 & 7 == 2, f"a device used {page:#x}, mapped {d and hex(d)}: the CPU may hold a stale copy")
    mair = m.sim.cpu.sysreg("MAIR_EL1") >> 16 & 0xFF
    check(mair == 0x44, f"memory type 2 is not Normal Non-cacheable: {mair:#x}")


# --- firmware calls after ExitBootServices
def set_variable(m: Machine, value: bytes) -> int:
    buf = WS + EQU["WS_EL0_STACK_OFF"]              # any page the firmware can read
    name = "AdamantTest".encode("utf-16-le") + b"\0\0"
    m.sim.cpu.mem_write(buf, name.ljust(64, b"\0") + bytes(16) + value)
    m.sim.nvram[(bytes(16), "AdamantTest")] = (7, b"old")
    return m.sim.call("uefi_rt_set_variable", buf, buf + 64, 7, len(value), buf + 80)


def test_runtime_setvariable_works_only_over_described_memory():
    m = Machine()
    check(set_variable(m, b"new") == 0 and m.nvram[(bytes(16), "AdamantTest")] == (7, b"new"), "SetVariable did not reach the firmware")
    m = Machine(runtime="no-mat")
    check(m.state("ST_RT_READY") == 0 and set_variable(m, b"new") == EFI_UNSUPPORTED, "firmware without a memory attributes table was called")
    m = Machine(runtime="error")
    check(set_variable(m, b"new") == EFI_UNSUPPORTED, "the firmware's error was lost")


def test_runtime_a_firmware_fault_is_survived_once():
    m = Machine(runtime="fault")
    check(set_variable(m, b"new") == EFI_DEVICE_ERROR, "the fault was not reported")
    check(m.state("ST_RT_READY") == 0, "the firmware would be called again")
    check(not m.sim.cpu.halted and m.state("CPU_MODE") == 0, "the kernel did not get control back")
    st, _, _ = m.http("GET", "/")
    check(st == 200, f"no service after a firmware fault: {st}")


# --- a message that does not end (only with the program at EL0)
def burn(m: Machine, mode: bytes, rounds: int) -> bytes | None:
    """Something that computes for that many rounds. None: the machine stopped it."""
    try:
        return m.tell(b"Z" + mode + struct.pack("<Q", rounds))
    except AssertionError:
        return None


def timed(**over) -> Machine:
    if not PROGRAM:
        raise Skip("only the program at EL0 has a time limit")
    m = Machine(boot=False)
    if m.sim_args.get("backend", pick_backend()) != "hvf":
        raise Skip("needs an interrupt controller")
    m.boot(**over)
    return m


def test_time_a_message_that_takes_too_long_is_stopped():
    m = timed()
    owner = m.claim()
    check(m.state("ST_TIMER_IRQ") == 1, "no interrupt arrived")
    check(m.mcp("status", {"full": True}, token=owner).data["message_time_limit_s"] == 300, "the limit in the status")
    check(not m.mcp("kv_put", {"key": "kept", "value": "not committed"}, token=owner).error, "kv_put")
    before = m.packed
    check(burn(m, b"n", 1000) is not None, "a short one was stopped")
    check(m.packed != before, "a message that ends keeps what it did")
    before = m.packed
    for seconds in (0.05, 0.3):
        m.limit(seconds)
        t = time.monotonic()
        check(burn(m, b"n", 1 << 40) is None, "it ended")
        took = time.monotonic() - t
        m.ready()
        check(took >= seconds, f"stopped after {took:.3f} s of {seconds}")
        check(m.packed == before, "something of the message that was stopped is there")
    check((m.prg("PRG_STOPS"), m.prg("PRG_LOST")) == (2, 0), f"stops and starts {m.prg('PRG_STOPS')} {m.prg('PRG_LOST')}")
    check(m.mcp("kv_get", {"key": "kept"}, token=owner).data["value"] == "not committed", "what was there before")
    m.limit(0.00002)
    st, _, body = m.http("GET", "/_adamant/status", token=owner)
    check(st == 500 and b"request_stopped" in body, f"{st} {body[:100]!r}")
    m.ready()
    m.http("GET", "/_adamant/status", token=owner)      # there was no time to tidy up either, so it starts again with this one
    d = m.mcp("status", {"full": True}, token=owner)
    check(not d.error and d.data["fault_isolations"] > 3 and d.data["message_time_limit_s"] == 300, f"{d.http} {d.data}")


def test_time_the_collector_ends_what_it_is_at():
    """Stopped at any moment of a heap that is tidied all the time, the state is never lost."""
    m = timed()
    owner = m.claim()
    for i in range(12):             # a state that takes a while to copy
        check(not m.mcp("put_file", {"path": f"/f{i}", "content": chr(97 + i) * 100000}, token=owner).error, "put_file")
    before = m.packed
    for i in range(60):
        m.limit(0.02 + 0.0007 * i)          # tidying up has as long again, and the clock runs on while a busy host does something else
        check(burn(m, b"h", 1 << 40) is None, "it ended")
        m.ready()
        check(m.prg("PRG_LOST") == 0, f"the state was lost at stop {i}")
        check(m.packed == before, f"the state changed at stop {i}")
    check(m.prg("PRG_STOPS") == 60, f"{m.prg('PRG_STOPS')} stops")
    check(not m.mcp("commit", {}, token=owner).error, "commit")


def test_time_after_a_write_the_machine_starts_again_from_its_disk():
    m = timed()
    owner = m.claim()
    check(not m.mcp("kv_put", {"key": "k", "value": "durable", "commit": True}, token=owner).error, "kv_put")
    check(not m.mcp("kv_put", {"key": "k", "value": "not committed"}, token=owner).error, "kv_put")
    m.limit(0.2)
    check(burn(m, b"w", 1 << 40) is None, "it ended")
    m.ready()
    check((m.prg("PRG_STOPS"), m.prg("PRG_LOST")) == (1, 1), f"stops and starts {m.prg('PRG_STOPS')} {m.prg('PRG_LOST')}")
    check(m.http("GET", "/_adamant/status", token=owner)[0] in (200, 500), "no answer")
    check(m.mcp("kv_get", {"key": "k"}, token=owner).data["value"] == "durable", "the state is not the disk's")


def test_time_the_program_starts_again_from_a_disk_that_was_new():
    """The kernel says once that a disk is new. A program that starts again in the same run must not hear it again."""
    for commits in (0, 1, 3):
        m = timed()
        owner = m.claim()
        for i in range(commits):
            check(not m.mcp("kv_put", {"key": "k", "value": f"v{i}", "commit": True}, token=owner).error, "kv_put")
        at, generation = len(m.sim.uart_out), m.state("ST_COW_GEN64", 8)
        for _ in range(3):
            check(m.sim.call("prog_boot") == 1, "it does not start again")
        said = m.sim.uart_out[at:].decode("latin-1")
        check(said.count("[STORAGE] disk reason=0") == 3 and m.state("ST_COW_GEN64", 8) == generation, said)
        got = m.mcp("kv_get", {"key": "k"}, token=owner)
        check(not got.error and got.data.get("value") == (f"v{commits - 1}" if commits else None), f"{got}")


def test_time_a_machine_without_its_interrupt_says_so():
    for el in (1, 2):
        for gic in ("none", "short", "cpu"):
            m = timed(gic=gic, el=el)
            works = gic == "cpu"
            check(m.state("ST_TIMER_IRQ") == works, f"EL{el} {gic}: {m.state('ST_TIMER_IRQ')}")
            check(("the timer cannot interrupt" in m.uart) != works, f"EL{el} {gic}: the console")
            check(m.mcp("status", {"full": True}, token=m.claim()).data["message_time_limit_s"] == (300 if works else 0), f"EL{el} {gic}: the status")
