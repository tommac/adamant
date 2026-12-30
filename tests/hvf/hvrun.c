// Test-only host helper: runs one vCPU of the shipped image under Apple's Hypervisor.framework.
// It is never linked into the image. tools/sim.py owns every device model and policy; this file only
// maps shared memory, runs the vCPU and reports each exit.
//
//   hvrun <shm-name> <shm-bytes> <1|2: exception level>[,<GIC distributor>,<redistributors>] <ipa>:<shm-offset>:<bytes> ...
//
// Requests and replies are fixed-size structs on stdin and stdout (native byte order).
#include <Hypervisor/Hypervisor.h>
#include <dispatch/dispatch.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <mach/mach_time.h>
#include <sys/mman.h>
#include <unistd.h>

enum { CMD_RUN = 1, CMD_GETSYS = 2, CMD_SETSYS = 3, CMD_CLEAN = 4 };
enum { EXIT_EXCEPTION = 1, EXIT_DEADLINE = 2, EXIT_REPLY = 3, EXIT_ERROR = 4 };

struct regs { uint64_t x[31], sp_el1, sp_el0, pc, cpsr, sp_el2; };
struct req { uint32_t cmd, arg; uint64_t value, bytes; struct regs r; };
struct rep { uint32_t kind, code; uint64_t esr, far, ipa, value; struct regs r; };

static hv_vcpu_t vcpu;
static hv_vcpu_exit_t *vexit;
static uint8_t *shm;
static bool el2;

#define CHECK(call) do { hv_return_t e_ = (call); if (e_) { fprintf(stderr, "hvrun: %s: 0x%x\n", #call, (unsigned)e_); exit(3); } } while (0)

static void full(int fd, void *p, size_t n, int wr) {
  uint8_t *b = p;
  while (n) {
    ssize_t k = wr ? write(fd, b, n) : read(fd, b, n);
    if (k <= 0) exit(wr ? 4 : 0);  // the simulator closed the pipe: normal end
    b += k; n -= (size_t)k;
  }
}

static void load(const struct regs *r) {
  for (int i = 0; i < 31; i++) CHECK(hv_vcpu_set_reg(vcpu, HV_REG_X0 + i, r->x[i]));
  CHECK(hv_vcpu_set_sys_reg(vcpu, HV_SYS_REG_SP_EL1, r->sp_el1));
  CHECK(hv_vcpu_set_sys_reg(vcpu, HV_SYS_REG_SP_EL0, r->sp_el0));
  if (el2) CHECK(hv_vcpu_set_sys_reg(vcpu, HV_SYS_REG_SP_EL2, r->sp_el2));
  CHECK(hv_vcpu_set_reg(vcpu, HV_REG_PC, r->pc));
  CHECK(hv_vcpu_set_reg(vcpu, HV_REG_CPSR, r->cpsr));
}

static void store(struct regs *r) {
  for (int i = 0; i < 31; i++) CHECK(hv_vcpu_get_reg(vcpu, HV_REG_X0 + i, &r->x[i]));
  CHECK(hv_vcpu_get_sys_reg(vcpu, HV_SYS_REG_SP_EL1, &r->sp_el1));
  CHECK(hv_vcpu_get_sys_reg(vcpu, HV_SYS_REG_SP_EL0, &r->sp_el0));
  if (el2) CHECK(hv_vcpu_get_sys_reg(vcpu, HV_SYS_REG_SP_EL2, &r->sp_el2));
  CHECK(hv_vcpu_get_reg(vcpu, HV_REG_PC, &r->pc));
  CHECK(hv_vcpu_get_reg(vcpu, HV_REG_CPSR, &r->cpsr));
}

static uint64_t micros(void) {
  static mach_timebase_info_data_t tb;
  if (!tb.denom) mach_timebase_info(&tb);
  return mach_absolute_time() * tb.numer / tb.denom / 1000;
}

int main(int argc, char **argv) {
  if (argc < 5) return 2;
  el2 = argv[3][0] == '2';
  size_t total = strtoull(argv[2], 0, 0);
  int fd = shm_open(argv[1], O_RDWR);
  if (fd < 0) { perror("hvrun: shm_open"); return 2; }
  shm = mmap(0, total, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
  if (shm == MAP_FAILED) { perror("hvrun: mmap"); return 2; }
  hv_vm_config_t config = hv_vm_config_create();
  if (el2) CHECK(hv_vm_config_set_el2_enabled(config, true));
  CHECK(hv_vm_create(config));
  uint64_t gicd = 0, gicr = 0;
  bool gic = sscanf(argv[3] + 1, ",%llx,%llx", (unsigned long long *)&gicd, (unsigned long long *)&gicr) == 2;
  if (gic) {
    if (__builtin_available(macOS 15.0, *)) {
      hv_gic_config_t g = hv_gic_config_create();
      CHECK(hv_gic_config_set_distributor_base(g, gicd));
      CHECK(hv_gic_config_set_redistributor_base(g, gicr));
      CHECK(hv_gic_create(g));
    } else return 2;
  }
  for (int i = 4; i < argc; i++) {
    uint64_t ipa, off, n;
    if (sscanf(argv[i], "%llx:%llx:%llx", (unsigned long long *)&ipa, (unsigned long long *)&off, (unsigned long long *)&n) != 3) return 2;
    CHECK(hv_vm_map(shm + off, ipa, n, HV_MEMORY_READ | HV_MEMORY_WRITE | HV_MEMORY_EXEC));
  }
  CHECK(hv_vcpu_create(&vcpu, &vexit, NULL));
  CHECK(hv_vcpu_set_vtimer_mask(vcpu, !gic));
  CHECK(hv_vcpu_set_sys_reg(vcpu, HV_SYS_REG_MPIDR_EL1, 0x80000000));

  // A run that never exits on its own (a guest spinning) is ended from this timer.
  __block _Atomic uint64_t deadline = 0;
  dispatch_source_t t = dispatch_source_create(DISPATCH_SOURCE_TYPE_TIMER, 0, 0, dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0));
  dispatch_source_set_timer(t, DISPATCH_TIME_NOW, 2 * NSEC_PER_MSEC, NSEC_PER_MSEC);
  hv_vcpu_t v = vcpu;
  dispatch_source_set_event_handler(t, ^{ uint64_t d = deadline; hv_vcpu_t one = v; if (d && micros() >= d) hv_vcpus_exit(&one, 1); });
  dispatch_resume(t);

  struct req q; struct rep p;
  uint32_t ready = 0x48565231; full(1, &ready, 4, 1);
  for (;;) {
    full(0, &q, sizeof q, 0);
    memset(&p, 0, sizeof p);
    p.kind = EXIT_REPLY;
    if (q.cmd == CMD_GETSYS) {
      p.code = hv_vcpu_get_sys_reg(vcpu, (hv_sys_reg_t)q.arg, &p.value);
    } else if (q.cmd == CMD_SETSYS) {
      p.code = hv_vcpu_set_sys_reg(vcpu, (hv_sys_reg_t)q.arg, q.value);
    } else if (q.cmd == CMD_CLEAN) {
      // The guest may map a DMA window non-cacheable; the device models write through this process's cache.
      for (uint64_t a = q.value & ~63ull; a < q.value + q.bytes; a += 64) __asm__ volatile("dc civac, %0" :: "r"(shm + a));
      __asm__ volatile("dsb sy");
    } else if (q.cmd == CMD_RUN) {
      load(&q.r);
      uint64_t end = micros() + q.value;
      deadline = end;
      for (;;) {
        CHECK(hv_vcpu_run(vcpu));
        if (vexit->reason == HV_EXIT_REASON_CANCELED) {
          if (micros() < end) continue;
          p.kind = EXIT_DEADLINE; break;
        }
        if (vexit->reason == HV_EXIT_REASON_VTIMER_ACTIVATED) continue;
        if (vexit->reason != HV_EXIT_REASON_EXCEPTION) { p.kind = EXIT_ERROR; p.code = vexit->reason; break; }
        p.kind = EXIT_EXCEPTION;
        p.esr = vexit->exception.syndrome;
        p.far = vexit->exception.virtual_address;
        p.ipa = vexit->exception.physical_address;
        break;
      }
      deadline = 0;
      store(&p.r);
    } else return 2;
    full(1, &p, sizeof p, 1);
  }
}
