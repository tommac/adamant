# The supervisor at EL1

Everything the image does with rights over the machine, except TLS and its cryptography, is written here in BAIFAI. `tools/metal.py` lays `target.bfc`, `steps.bfc` and `names.bfc` on BAIFAI's
native compiler ([`bare/merge.bfc`](../bare/merge.bfc)) and compiles the other files with the result into one block of position-independent machine code, `metal.img`, and `metal.S`, which gives
the block and what lies outside it their names. `hal/arm64/boot.S` includes both and has no instruction of its own. The image can do the same with its own sources ([`box/`](../box)).

| File | What it does |
| :--- | :--- |
| `target.bfc` | The compiler's changes for EL1: regions of memory, fields of the state, registers of the processor, functions outside |
| `steps.bfc` | What compiled code can't say about itself: the entry of the image, exception vectors, the way to EL0 and back, the switch of page tables, EL2 to EL1. Each instruction is made by a function that takes its registers |
| `raw.bfc` | The operations of the machine, and the only file that works with plain addresses |
| `uefi.bfc` | The start while the firmware is there: memory, ACPI, device tree, PCI, entropy, the sealed key and the rollback floor, the clock, the end of the firmware |
| `boot.bfc` | The kernel's first steps: the checked code makes itself again, twice, then page tables, exceptions, EL0, devices, network |
| `mmu.bfc`, `exc.bfc` | Page tables with W^X on every page; exceptions, console, PSCI, calls of the firmware at run time, the self-test of the barrier around EL0 |
| `program.bfc`, `jobs.bfc` | What the program at EL0 may ask for, its time and its restarts; jobs with memory and time of their own |
| `cores.bfc` | The other processors: page tables of their own, start by PSCI, calls between processors, and the loop in which each runs one job at a time |
| `nvme.bfc`, `ena.bfc`, `ip.bfc`, `tcp.bfc`, `imds.bfc` | Disk, network card, ARP to TCP, DHCP and the instance metadata |
| `main.bfc` | Timer, sleep, main loop |
| `checked.bfc` | The policy functions of `kernel/`, `net/` and `fs/` that this code asks, and what it calls in assembly |
| `names.bfc` | The numbers of `hal/arm64/state.inc`, made by `tools/metal.py --write` |

## What is held against what

- A field of the state, a region or a register that is not a number known at compile time refuses the build, and so does an access that reaches beyond its region. An offset that is only known when
  the code runs is compared with the length of the region first; a wrong one stops the machine with its trap number.
- `raw.*` outside `raw.bfc`, a policy function with another number of arguments, a file that is not listed and an old `names.bfc` fail `tools/metal.py --check`, which the build runs.
- Memory of the program and of jobs is read and written with the rights of EL0, after `bf.prog_inside` has judged the address.
- There is no heap. A function that would need one is refused.
- A recursion that isn't in the last position uses the supervisor's stack, whose end is checked at every call.

None of this machine code is proven. The decisions are: they are the functions `bf.*`, whose machine code Lean has checked against their source. That this code asks them at the right place, and that
the block does what its source says, is what `tests/security` tests, on Apple's hypervisor and in Unicorn. It has not run on Graviton yet.

## Several processors

- The first processor keeps the network card, the disk, TLS, the program and every decision about them. The others only run jobs. They never touch a device and are started after the program's memory is set up.
- Each other processor has a block of memory with the task and the answer of its job, a stack, a state and page tables, and the arena of the job. Its tables name this block and the code of the kernel
  and the tools, and nothing of the first processor's: no device, no keys, no requests, no memory of the program, no other block. `test_cores::test_k02` and `test_k03` look for both.
- The two sides share the fields of a job. While `JOB_STATE` is 1 they belong to the processor that runs it, otherwise to the first one, and a barrier stands before each change of hands.
- A processor gets jobs only after it has shown that its barriers around EL0 hold, that its timer interrupts it and that a call wakes it. One that does not start is not used. One that was silent for ten seconds
  and does not answer a call within an eighth of a second is lost: its job ends as `lost`, and it gets no other one until the machine restarts, because nobody knows what it still does with its memory.
- A failure of the kernel code on another processor stops the whole machine, as one on the first does.
- A machine without PSCI, without a second processor or without memory for one runs jobs in slices on the first, as before.

No two jobs share memory, so none can serve another one as a clock. They do share caches: a job may slow down another one, and nobody has examined what can be learned from that.
