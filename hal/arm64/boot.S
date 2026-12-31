// ============================================================================
// Adamant OS for ARM64: what the image consists of, and in which order. There is no instruction in this file.
//
//   metal/          The supervisor at EL1, in BAIFAI: the start from UEFI, page tables, exceptions, the EL0 barrier, program and jobs, timer, NVMe, the network card, TCP/IP.
//                   Its first instruction (0x1000) is where the firmware enters. metal/target.bfc makes metal.S and metal.img.
//   kernel/, net/    The policy functions, in BAIFAI, as machine code that Lean has checked: a first copy that makes the second one from its records at every start.
//   bare/           The program at EL0, in BAIFAI, and the tools that run as jobs.
//   *.S here        Cryptography and TLS 1.3, handwritten assembly: tested, not proven.
// ============================================================================

.global _start

#include "state.inc"

.section .text.boot,"ax"
#include "metal.S"

.section .text.boot,"ax"
#include "crypto_runtime.S"

// The program at EL0 (bare/), mapped where it stands
.section .rodata.program,"a"
.balign 4096
program_begin:
    .incbin "program.img"
.balign 4096
program_end:

// The programs that run as jobs, and what the image was made of, a file for each source, as they read them
.section .rodata.jobs,"a"
.balign 4096
jobs_begin:
job_tools:
    .incbin "tools.img"
.balign 4096
jobs_end:
sources_begin:
    .incbin "sources.img"
sources_end:
.balign 4096
sources_after:
