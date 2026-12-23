import Std

/-!
# Adamant OS 1.0 — Kernel-Checked Operating-System Security & Persistence Theorems

This module formalizes the exact `BitVec 64` specifications of Adamant OS 1.0's
compiled BAIFAI executive functions (`kernel/core.bfc`, `kernel/plan9_ns.bfc`,
`kernel/capabilities.bfc`, `fs/merkle_cow.bfc`, and `services/runtime/app_vm.bfc`)
and proves 18 machine-checked invariants in Lean 4's kernel without unfinished
proof holes, native compiler reflection, or custom axioms.

`verify_adamant_paper.py` cross-checks that every function defined here agrees
bit-for-bit with the decoded AArch64 machine words inside `BOOTAA64.EFI`.
-/
namespace AdamantProof.OSInvariants

abbrev Word := BitVec 64

/-- BAIFAI `(bits x lo w)` for `1 ≤ w ≤ 63`, `lo + w ≤ 64`. -/
def bits64 (x : Word) (lo w : Nat) : Word :=
  (x >>> lo) &&& ((1#64 <<< w) - 1#64)

/-- BAIFAI `(putbits x lo w val)` for `1 ≤ w ≤ 63`, `lo + w ≤ 64`. -/
def putbits64 (x : Word) (lo w : Nat) (val : Word) : Word :=
  let mask := (1#64 <<< w) - 1#64
  (x &&& ~~~(mask <<< lo)) ||| ((val &&& mask) <<< lo)

private theorem bit1_dichotomy (x : Word) :
    x &&& 1#64 = 0#64 ∨ x &&& 1#64 = 1#64 := by
  have hmod : (x &&& 1#64).toNat = x.toNat % 2 := by
    rw [BitVec.toNat_and]
    change x.toNat &&& (2 ^ 1 - 1) = x.toNat % 2 ^ 1
    exact Nat.and_two_pow_sub_one_eq_mod x.toNat 1
  have h01 : (x &&& 1#64).toNat = 0 ∨ (x &&& 1#64).toNat = 1 := by omega
  rcases h01 with h0 | h1
  · left; apply BitVec.eq_of_toNat_eq; simpa using h0
  · right; apply BitVec.eq_of_toNat_eq; simpa using h1

private theorem bits64_1_dichotomy (d : Word) (lo : Nat) :
    bits64 d lo 1 = 0#64 ∨ bits64 d lo 1 = 1#64 := by
  unfold bits64
  have hm : ((1#64 <<< 1) - 1#64 : Word) = 1#64 := by decide
  rw [hm]
  exact bit1_dichotomy (d >>> lo)

private theorem mask16_lt16 (i : Nat) (hi : i < 64) (h : (65535#64 : Word)[i] = true) :
    i < 16 := by
  apply Classical.byContradiction
  intro hge
  have hpow : 65535 < 2 ^ i := by
    have h16 : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hfalse : Nat.testBit 65535 i = false := Nat.testBit_lt_two_pow hpow
  rw [BitVec.getElem_eq_testBit_toNat] at h
  change Nat.testBit 65535 i = true at h
  rw [hfalse] at h
  contradiction

private theorem and_right_not_self (a b : Word) : (a &&& b) &&& ~~~a = 0#64 := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
  cases ha : a[i] <;> simp

/-! ## 1. Hardware 4-Level ARMv8 `W^X` and Privilege-Separation Policy (`kernel/core.bfc`) -/

def mmu_pte_attr (r : Word) : Word :=
  let pxn := 1#64 <<< 53
  let uxn := 1#64 <<< 54
  let xn_both := pxn ||| uxn
  let norm_base := 1799#64
  let dev_base := 1027#64
  let k_rox := (norm_base ||| 128#64) ||| uxn
  let k_ro  := (norm_base ||| 128#64) ||| xn_both
  let k_rw  := norm_base ||| xn_both
  let dev   := dev_base ||| xn_both
  let u_rox := (norm_base ||| 192#64) ||| pxn
  let u_rw  := (norm_base ||| 64#64) ||| xn_both
  let dma   := 1803#64 ||| xn_both
  if r == 1#64 then k_rox
  else if r == 2#64 then k_ro
  else if r == 3#64 then k_rw
  else if r == 4#64 then dev
  else if r == 5#64 then u_rox
  else if r == 6#64 then u_rw
  else if r == 7#64 then dma
  else 0#64

def mmu_wx_valid (d : Word) : Word :=
  let mapped := (d &&& 3#64) == 3#64
  let memtype := bits64 d 2 3
  let writable := bits64 d 7 1 == 0#64
  let pxn := bits64 d 53 1
  let uxn := bits64 d 54 1
  let no_exec := pxn &&& uxn
  let wx_ok := if writable then (if no_exec == 1#64 then 1#64 else 0#64) else 1#64
  let priv_ok := if uxn == 0#64 then (if pxn == 1#64 then 1#64 else 0#64) else 1#64
  let type_ok :=
    if memtype == 1#64 then 1#64
    else if memtype == 0#64 then no_exec
    else if memtype == 2#64 then no_exec
    else 0#64
  if mapped then
    (if wx_ok == 1#64 then (if priv_ok == 1#64 then type_ok else 0#64) else 0#64)
  else (if d == 0#64 then 1#64 else 0#64)

/-- Theorem 2(a): Exact characterization of `mmu_wx_valid`: a 64-bit ARMv8 4 KiB
    page descriptor passes iff it is exactly zero, or a page descriptor that simultaneously enforces
    Write-XOR-Execute (`AP[2] = 0 -> PXN = 1 ∧ UXN = 1`), EL1/EL0 execution separation (`UXN = 0 -> PXN = 1`),
    and a defined memory type that is executable only when it is normal cacheable memory. -/
theorem mmu_wx_valid_iff (d : Word) :
    mmu_wx_valid d = 1#64 ↔
      (d = 0#64 ∨
        (d &&& 3#64 = 3#64 ∧
         (bits64 d 7 1 = 0#64 → (bits64 d 53 1 = 1#64 ∧ bits64 d 54 1 = 1#64)) ∧
         (bits64 d 54 1 = 0#64 → bits64 d 53 1 = 1#64) ∧
         (bits64 d 2 3 = 1#64 ∨
          ((bits64 d 2 3 = 0#64 ∨ bits64 d 2 3 = 2#64) ∧ bits64 d 53 1 = 1#64 ∧ bits64 d 54 1 = 1#64)))) := by
  by_cases h0 : d = 0#64
  · subst h0; decide
  unfold mmu_wx_valid
  rcases bits64_1_dichotomy d 7 with hw | hw <;>
  rcases bits64_1_dichotomy d 53 with hp | hp <;>
  rcases bits64_1_dichotomy d 54 with hu | hu <;>
  by_cases hm : d &&& 3#64 = 3#64 <;>
  by_cases t1 : bits64 d 2 3 = 1#64 <;>
  by_cases t0 : bits64 d 2 3 = 0#64 <;>
  by_cases t2 : bits64 d 2 3 = 2#64 <;>
  simp_all

/-- Theorem 2(b): Every ARMv8 page descriptor synthesized by `mmu_pte_attr`
    across the entire `2^64` selector domain satisfies `mmu_wx_valid`. -/
theorem mmu_pte_attr_wx_safe (r : Word) :
    mmu_wx_valid (mmu_pte_attr r) = 1#64 := by
  unfold mmu_pte_attr
  by_cases h1 : (r == 1#64) = true
  · simp [h1]; decide
  · by_cases h2 : (r == 2#64) = true
    · simp [h1, h2]; decide
    · by_cases h3 : (r == 3#64) = true
      · simp [h1, h2, h3]; decide
      · by_cases h4 : (r == 4#64) = true
        · simp [h1, h2, h3, h4]; decide
        · by_cases h5 : (r == 5#64) = true
          · simp [h1, h2, h3, h4, h5]; decide
          · by_cases h6 : (r == 6#64) = true
            · simp [h1, h2, h3, h4, h5, h6]; decide
            · by_cases h7 : (r == 7#64) = true
              · simp [h1, h2, h3, h4, h5, h6, h7]; decide
              · simp [h1, h2, h3, h4, h5, h6, h7]; decide

/-- Theorem 2(c): Region class `0` and every out-of-range region selector fail closed
    to an unmapped guard descriptor (`0`). -/
theorem mmu_guard_unmapped (r : Word) :
    (mmu_pte_attr r &&& 3#64 == 3#64) =
      (r == 1#64 || r == 2#64 || r == 3#64 || r == 4#64 || r == 5#64 || r == 6#64 || r == 7#64) := by
  unfold mmu_pte_attr
  cases h1 : (r == 1#64) <;>
  cases h2 : (r == 2#64) <;>
  cases h3 : (r == 3#64) <;>
  cases h4 : (r == 4#64) <;>
  cases h5 : (r == 5#64) <;>
  cases h6 : (r == 6#64) <;>
  cases h7 : (r == 7#64) <;>
  simp

/-! ## 2. Plan 9 `rfork` Namespace Attenuation, Unnameability & Factotum Enclave (`kernel/plan9_ns.bfc`) -/

def rfork_namespace (parent_ns req_ns sandbox_worker : Word) : Word :=
  let inherited := (parent_ns &&& 255#64) &&& (req_ns &&& 255#64)
  let sandboxed := inherited &&& 111#64
  if sandbox_worker == 1#64 then sandboxed else inherited

def ns_walk_decide (ns_kind op_mode caller_ns_mask has_cap_auth : Word) : Word :=
  let valid_ns := decide (1 ≤ ns_kind.toInt) && decide (ns_kind.toInt ≤ 8)
  let bit_idx := ns_kind - 1#64
  let shift := (bit_idx.setWidth 6).toNat
  let mounted := if valid_ns then (((caller_ns_mask >>> shift) &&& 1#64) == 1#64) else false
  let pub_ok := if ns_kind == 1#64 then (op_mode == 1#64) else false
  if op_mode == 3#64 then 403#64
  else if mounted then
    if ns_kind == 3#64 then
      if op_mode == 1#64 then
        if has_cap_auth == 1#64 then 200#64 else 401#64
      else 405#64
    else if pub_ok then 200#64
    else if has_cap_auth == 1#64 then 200#64 else 401#64
  else 404#64

def factotum_decide (factotum_op has_cap payload_bytes : Word) : Word :=
  let len_ok := decide (1 ≤ payload_bytes.toInt) && decide (payload_bytes.toInt ≤ 512)
  let csr_ok := decide (1 ≤ payload_bytes.toInt) && decide (payload_bytes.toInt ≤ 1024)
  if factotum_op == 4#64 then 403#64
  else if factotum_op == 1#64 then 200#64
  else if has_cap == 0#64 then 401#64
  else if factotum_op == 2#64 then (if len_ok then 200#64 else 400#64)
  else if factotum_op == 5#64 then (if csr_ok then 200#64 else 400#64)
  else if factotum_op == 3#64 then 200#64 else 400#64

/-- Theorem 3(a): Monotonic `rfork` namespace attenuation: a derived namespace never
    contains any synthetic tree absent from the parent's 8-bit namespace mask. -/
theorem rfork_monotonic (parent_ns req_ns sandbox_worker : Word) :
    rfork_namespace parent_ns req_ns sandbox_worker &&& ~~~(parent_ns &&& 255#64) = 0#64 := by
  unfold rfork_namespace
  cases hs : (sandbox_worker == 1#64)
  · exact and_right_not_self (parent_ns &&& 255#64) (req_ns &&& 255#64)
  · change (((parent_ns &&& 255#64) &&& (req_ns &&& 255#64)) &&& 111#64) &&& ~~~(parent_ns &&& 255#64) = 0#64
    rw [BitVec.and_assoc (parent_ns &&& 255#64)]
    exact and_right_not_self (parent_ns &&& 255#64) ((req_ns &&& 255#64) &&& 111#64)

/-- Theorem 3(b): Sandboxed worker derivation (`sandbox_worker = 1`) unconditionally
    strips `/net` (`bit 4 = 0x10`) and `/sys` (`bit 7 = 0x80`). -/
theorem rfork_sandbox_strips_net_sys (parent_ns req_ns : Word) :
    rfork_namespace parent_ns req_ns 1#64 &&& 0x90#64 = 0#64 := by
  change (((parent_ns &&& 255#64) &&& (req_ns &&& 255#64)) &&& 111#64) &&& 0x90#64 = 0#64
  rw [BitVec.and_assoc]
  have hz : (111#64 &&& 0x90#64 : Word) = 0#64 := by decide
  rw [hz, BitVec.and_zero]

/-- Theorem 3(c): Attempting to export raw secret key material (`op_mode = 3`) via
    namespace walk unconditionally returns `403` regardless of capabilities or mounts. -/
theorem factotum_raw_secret_forbidden_walk (ns_kind caller_ns_mask has_cap_auth : Word) :
    ns_walk_decide ns_kind 3#64 caller_ns_mask has_cap_auth = 403#64 := by
  unfold ns_walk_decide
  rfl

/-- Theorem 3(d): Attempting to read raw private keys from `/factotum` (`factotum_op = 4`)
    unconditionally returns `403` across all capability states and payload lengths. -/
theorem factotum_raw_secret_forbidden_op (has_cap payload_bytes : Word) :
    factotum_decide 4#64 has_cap payload_bytes = 403#64 := by
  unfold factotum_decide
  rfl

/-- Theorem 3(e): Unmounted namespace invisibility: for any non-secret-export operation
    (`op_mode != 3`) on any tree whose mount bit is `0` in `caller_ns_mask`,
    `ns_walk_decide` returns `404` (unnameable), never `403` or `200`. -/
theorem ns_walk_unmounted_unnameable (ns_kind op_mode caller_ns_mask has_cap_auth : Word)
    (h_op : (op_mode == 3#64) = false)
    (h_unmounted : (((caller_ns_mask >>> ((ns_kind - 1#64).setWidth 6).toNat) &&& 1#64) == 1#64) = false) :
    ns_walk_decide ns_kind op_mode caller_ns_mask has_cap_auth = 404#64 := by
  unfold ns_walk_decide
  cases hv : (decide (1 ≤ ns_kind.toInt) && decide (ns_kind.toInt ≤ 8))
  · simp only [h_op]; rfl
  · simp only [h_op, h_unmounted]; rfl

/-- Theorem 3(f): Venti `/dump` immutability: any non-read mutation (`op_mode != 1`,
    `op_mode != 3`) on `/dump` (`ns_kind = 3`) returns `405` when mounted and `404`
    when unmounted (never `200`). -/
theorem venti_dump_immutable (op_mode caller_ns_mask has_cap_auth : Word)
    (h_not_sec : (op_mode == 3#64) = false) (h_not_read : (op_mode == 1#64) = false) :
    ns_walk_decide 3#64 op_mode caller_ns_mask has_cap_auth = 405#64 ∨
    ns_walk_decide 3#64 op_mode caller_ns_mask has_cap_auth = 404#64 := by
  unfold ns_walk_decide
  have hv : (decide (1 ≤ (3#64 : Word).toInt) && decide ((3#64 : Word).toInt ≤ 8)) = true := by decide
  have h3 : (3#64 == 3#64) = true := rfl
  cases hm : (((caller_ns_mask >>> ((3#64 - 1#64 : Word).setWidth 6).toNat) &&& 1#64) == 1#64)
  · right; simp only [h_not_sec, hv, hm]; rfl
  · left; simp only [h_not_sec, h_not_read, hv, hm, h3]; rfl

/-! ## 3. Object-Capability Attenuation, `O(1)` Epoch Revocation & Cloud IMDSv2 Guard (`kernel/capabilities.bfc`) -/

def cap_verify (cap_meta presented_mac expected_mac required_epoch : Word) : Word :=
  let valid := bits64 cap_meta 56 1
  let ep := bits64 cap_meta 40 16
  let mac_diff := presented_mac ^^^ expected_mac
  if valid == 1#64 then
    if ep == (required_epoch &&& 65535#64) then
      if mac_diff == 0#64 then 1#64 else 0#64
    else 0#64
  else 0#64

def cap_attenuate (parent_meta req_rights narrowed_scope : Word) : Word :=
  let p_rights := bits64 parent_meta 0 16
  let p_scope := bits64 parent_meta 24 16
  let c_rights := p_rights &&& (req_rights &&& 65535#64)
  let c_scope := if p_scope == 65535#64 then (narrowed_scope &&& 65535#64) else p_scope
  putbits64 (putbits64 parent_meta 0 16 c_rights) 24 16 c_scope

def cap_egress_allowed (dst_ipv4_be32 from_el0 cap_egress_ok : Word) : Word :=
  let hi16 := bits64 dst_ipv4_be32 16 16
  let hi8  := bits64 dst_ipv4_be32 24 8
  let is_imds_link := hi16 == 43518#64
  let is_loop_zero := if hi8 == 127#64 then true else (hi8 == 0#64)
  let el0_safe := if is_imds_link then 0#64 else (if is_loop_zero then 0#64 else cap_egress_ok)
  if from_el0 == 0#64 then 1#64 else el0_safe

/-- Theorem 3(g): Capability rights attenuation is strictly monotonic on `rights_mask`,
    and non-wildcard `scope_id != 0xFFFF` is immutable across delegation. -/
theorem cap_attenuate_monotonic (parent_meta req_rights narrowed_scope : Word) :
    (bits64 (cap_attenuate parent_meta req_rights narrowed_scope) 0 16 &&&
      ~~~(bits64 parent_meta 0 16)) = 0#64 ∧
    ((bits64 parent_meta 24 16 == 65535#64) = false →
      bits64 (cap_attenuate parent_meta req_rights narrowed_scope) 24 16 =
        bits64 parent_meta 24 16) := by
  have hm16 : ((1#64 <<< 16) - 1#64 : Word) = 65535#64 := by decide
  have hm_shift0 : (65535#64 <<< 0 : Word) = 65535#64 := by decide
  constructor
  · unfold cap_attenuate putbits64 bits64
    simp only [hm16, BitVec.ushiftRight_zero, hm_shift0]
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not,
               BitVec.getElem_shiftLeft, BitVec.getElem_zero]
    by_cases h65 : (65535#64 : Word)[i] = true
    · have hi16 : i < 16 := mask16_lt16 i hi h65
      have hi24 : i < 24 := by omega
      simp [h65, hi24]
      cases hp : parent_meta[i] <;> simp
    · simp [h65]
  · intro h_not_wild
    unfold cap_attenuate
    simp only [h_not_wild]
    unfold putbits64 bits64
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_ushiftRight, hm16, hm_shift0]
    by_cases h65 : (65535#64 : Word)[i] = true
    · have hi16 : i < 16 := mask16_lt16 i hi h65
      have hi40 : 24 + i < 64 := by omega
      have hge : ¬(24 + i < 24) := by omega
      have hsub : 24 + i - 24 = i := by omega
      have h65_hi : (65535#64 : Word)[24 + i] = false := by
        cases h : (65535#64 : Word)[24 + i]
        · rfl
        · exfalso
          have := mask16_lt16 (24 + i) hi40 h
          omega
      simp [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_shiftLeft, h65, hi40, hge, hsub, h65_hi]
      intros
      assumption
    · simp [h65]

/-- Theorem 3(h): `O(1)` global epoch revocation: advancing `required_epoch` so its
    low 16 bits differ from `cap_meta[55:40]` invalidates every prior seal. -/
theorem cap_epoch_revocation_o1 (cap_meta presented_mac expected_mac required_epoch : Word)
    (h_epoch : (bits64 cap_meta 40 16 == (required_epoch &&& 65535#64)) = false) :
    cap_verify cap_meta presented_mac expected_mac required_epoch = 0#64 := by
  unfold cap_verify
  cases hv : (bits64 cap_meta 56 1 == 1#64) <;> simp [h_epoch]

/-- Theorem 3(i): Mandatory EL0 Cloud-Metadata (AWS IMDSv2 `169.254.0.0/16 = 0xA9FE....`),
    loopback (`127.0.0.0/8`), and `0.0.0.0/8` SSRF egress isolation. -/
theorem cap_egress_blocks_imds_and_loopback (dst from_el0 cap_ok : Word)
    (h_el0 : (from_el0 == 0#64) = false)
    (h_dst : (bits64 dst 16 16 == 43518#64) = true ∨
             (bits64 dst 24 8 == 127#64) = true ∨
             (bits64 dst 24 8 == 0#64) = true) :
    cap_egress_allowed dst from_el0 cap_ok = 0#64 := by
  unfold cap_egress_allowed
  rcases h_dst with himds | h127 | h0
  · simp [h_el0, himds]
  · cases himds : (bits64 dst 16 16 == 43518#64) <;> simp [h_el0, h127]
  · cases himds : (bits64 dst 16 16 == 43518#64) <;>
    cases h127 : (bits64 dst 24 8 == 127#64) <;>
    simp [h_el0, h0]

/-! ## 4. Dual-Ring Merkle Superblock Recovery & Proof-Carrying Capsule Admission -/

def cow_root_tag (w : Word) : Word :=
  let a := bits64 w 0 16
  let b := bits64 w 16 16
  let c := bits64 w 32 16
  let m := ((a + 40503#64) ^^^ ((b <<< 1) ^^^ (c <<< 3))) * 73856093#64
  bits64 (m ^^^ (m >>> 16)) 0 16

def cow_root_valid (meta_w merkle_ok : Word) : Word :=
  let v := bits64 meta_w 15 1
  let t := bits64 meta_w 48 16
  let exp := cow_root_tag meta_w
  if merkle_ok == 1#64 then
    if v == 1#64 then
      if t == exp then 1#64 else 0#64
    else 0#64
  else 0#64

def cow_recover_root (meta_a ok_a meta_b ok_b : Word) : Word :=
  let va := cow_root_valid meta_a ok_a
  let vb := cow_root_valid meta_b ok_b
  let ga := bits64 meta_a 0 15
  let gb := bits64 meta_b 0 15
  let diff := (gb - ga) &&& 32767#64
  let b_newer := decide (0 < diff.toInt) && decide (diff.toInt < 16384)
  if va == 1#64 then
    if vb == 1#64 then
      if b_newer then 2#64 else 1#64
    else 1#64
  else if vb == 1#64 then 2#64 else 0#64

def cow_pick_ring (gen_a ok_a gen_b ok_b : Word) : Word :=
  if ok_a == 1#64 then
    if ok_b == 1#64 then
      if decide (gen_a.toInt < gen_b.toInt) then 2#64 else 1#64
    else 1#64
  else if ok_b == 1#64 then 2#64 else 0#64

def cow_extent_ok (off len longest arena : Word) : Word :=
  let arena_ok := decide (0 ≤ arena.toInt) && (decide (arena.toInt ≤ 6160384) && (arena &&& 7#64) == 0#64)
  let off_ok := decide (0 ≤ off.toInt) && (decide (off.toInt ≤ arena.toInt) && (off &&& 7#64) == 0#64)
  let len_ok := decide (0 ≤ len.toInt) && decide (len.toInt ≤ longest.toInt)
  if arena_ok then
    if off_ok then
      if len_ok then
        if decide (len.toInt ≤ (arena - off).toInt) then 1#64 else 0#64
      else 0#64
    else 0#64
  else 0#64

def app_admit_module (hdr_ok sig_ok proven_total has_forbidden_eff : Word) : Word :=
  if hdr_ok == 0#64 then 400#64
  else if sig_ok == 0#64 then 401#64
  else if proven_total == 0#64 then 422#64
  else if has_forbidden_eff == 1#64 then 422#64
  else 200#64

/-- Theorem 4(a): Crash-consistent dual-ring Merkle recovery: if an interrupted NVMe
    commit leaves either ring's SHA-256 Merkle check failing (`ok = 0`) while the
    alternate ring is valid, `cow_recover_root` deterministically selects the valid ring. -/
theorem cow_recover_single_ring_fault (meta_a meta_b : Word) :
    (cow_root_valid meta_a 1#64 = 1#64 → cow_recover_root meta_a 1#64 meta_b 0#64 = 1#64) ∧
    (cow_root_valid meta_b 1#64 = 1#64 → cow_recover_root meta_a 0#64 meta_b 1#64 = 2#64) := by
  constructor
  · intro ha
    unfold cow_recover_root
    have hb : cow_root_valid meta_b 0#64 = 0#64 := by unfold cow_root_valid; rfl
    simp [ha, hb]
  · intro hb
    unfold cow_recover_root
    have ha : cow_root_valid meta_a 0#64 = 0#64 := by unfold cow_root_valid; rfl
    simp [ha, hb]

/-- Theorem 4(b): the choice the kernel makes at boot between two rings whose authenticity, contents, structure and
    freshness have already been decided (`ok = 1`). A ring that failed any check is never chosen, and of two good
    rings the one with the higher generation wins. Generations do not wrap (`cow_gen_next`). -/
theorem cow_pick_ring_sound (gen_a ok_a gen_b ok_b : Word) :
    (cow_pick_ring gen_a ok_a gen_b ok_b = 1#64 → ok_a = 1#64 ∧ (ok_b = 1#64 → gen_b.toInt ≤ gen_a.toInt)) ∧
    (cow_pick_ring gen_a ok_a gen_b ok_b = 2#64 → ok_b = 1#64 ∧ (ok_a = 1#64 → gen_a.toInt < gen_b.toInt)) ∧
    (cow_pick_ring gen_a ok_a gen_b ok_b = 0#64 → ok_a ≠ 1#64 ∧ ok_b ≠ 1#64) := by
  unfold cow_pick_ring
  by_cases ha : ok_a = 1#64 <;> by_cases hb : ok_b = 1#64 <;> by_cases hg : gen_a.toInt < gen_b.toInt <;>
    simp [ha, hb, hg] <;> omega

/-- Theorem 4(c): an extent that `cow_extent_ok` accepts lies inside the arena: no wrap-around, for all 2^256 inputs. -/
theorem cow_extent_ok_bounds (off len longest arena : Word) (h : cow_extent_ok off len longest arena = 1#64) :
    0 ≤ off.toInt ∧ 0 ≤ len.toInt ∧ len.toInt ≤ longest.toInt ∧ off.toInt + len.toInt ≤ arena.toInt ∧ arena.toInt ≤ 6160384 := by
  unfold cow_extent_ok at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i ha ho hl hs
  have hsub : (arena - off).toInt = arena.toInt - off.toInt := by
    rw [BitVec.toInt_sub, Int.bmod_def]
    omega
  omega

/-- Theorem 4(d): Service admission gate (`app_admit_module`) admits (`200`) iff all four of its
    inputs allow it: `hdr_ok != 0`, `sig_ok != 0`, `proven_total != 0` and `eff != 1`.
    What the kernel passes today, all of it measured by the kernel and none of it claimed by a request:
    `hdr_ok` = the entry is well-formed, `sig_ok` = 1 (the caller passed `authz_row` before),
    `proven_total` = the SHA-256 in the request is that of the handler code in the running image,
    `eff` = 0 (requests that vouch for themselves are refused earlier). The theorem says nothing about
    termination of a handler; the kernel limits the instructions it may retire. -/
theorem app_admit_requires_total_proof (hdr_ok sig_ok proven_total eff : Word) :
    app_admit_module hdr_ok sig_ok proven_total eff = 200#64 ↔
      ((hdr_ok == 0#64) = false ∧ (sig_ok == 0#64) = false ∧
       (proven_total == 0#64) = false ∧ (eff == 1#64) = false) := by
  unfold app_admit_module
  cases hh : (hdr_ok == 0#64) <;>
  cases hs : (sig_ok == 0#64) <;>
  cases hp : (proven_total == 0#64) <;>
  cases he : (eff == 1#64) <;>
  simp

/-! ## 5. Beacon 2.1 Zero-Nginx Direct Edge Policies (`services/beacon/server.bfc`, `net/tcp_ip.bfc`) -/

def beacon_host_redirect (host_kind is_tls is_acme : Word) : Word :=
  if is_acme == 1#64 then 0#64
  else if host_kind == 2#64 then 1#64
  else if host_kind == 1#64 then (if is_tls == 0#64 then 1#64 else 0#64)
  else 0#64

def beacon_range_decide (file_len range_mode r_a r_b : Word) : Word :=
  let flen := file_len &&& 16777215#64
  let has_b := decide (0 < flen.toInt)
  let max_e := flen - 1#64
  let m1_ok :=
    if has_b then
      if decide (0 ≤ r_a.toInt) then
        if decide (r_a.toInt ≤ r_b.toInt) then decide (r_a.toInt < flen.toInt) else false
      else false
    else false
  let m1_end := if decide (r_b.toInt < max_e.toInt) then r_b else max_e
  let m1_len := (m1_end - r_a) + 1#64
  let m2_ok := if has_b then (if decide (0 ≤ r_a.toInt) then decide (r_a.toInt < flen.toInt) else false) else false
  let m2_len := flen - r_a
  let m3_ok := if has_b then decide (0 < r_a.toInt) else false
  let m3_len := if decide (r_a.toInt < flen.toInt) then r_a else flen
  let m3_st := flen - m3_len
  if range_mode == 0#64 then putbits64 (putbits64 200#64 16 24 0#64) 40 24 flen
  else if range_mode == 1#64 then
    if m1_ok then putbits64 (putbits64 206#64 16 24 (r_a &&& 16777215#64)) 40 24 (m1_len &&& 16777215#64) else 416#64
  else if range_mode == 2#64 then
    if m2_ok then putbits64 (putbits64 206#64 16 24 (r_a &&& 16777215#64)) 40 24 (m2_len &&& 16777215#64) else 416#64
  else if range_mode == 3#64 then
    if m3_ok then putbits64 (putbits64 206#64 16 24 (m3_st &&& 16777215#64)) 40 24 (m3_len &&& 16777215#64) else 416#64
  else 416#64

def tcp_tx_window_step (total_len sent_off in_flight peer_wnd : Word) : Word :=
  let eff_wnd := if decide (16320 < peer_wnd.toInt) then 16320#64 else peer_wnd
  let avail := if decide (in_flight.toInt < eff_wnd.toInt) then eff_wnd - in_flight else 0#64
  let rem := if decide (sent_off.toInt < total_len.toInt) then total_len - sent_off else 0#64
  let c0 := if decide (rem.toInt < 1360) then rem else 1360#64
  let part := if in_flight == 0#64 then avail else 0#64
  let chunk := if decide (c0.toInt ≤ avail.toInt) then c0 else part
  let is_fin :=
    if decide (0 < chunk.toInt) then
      (if sent_off + chunk == total_len then (if decide (chunk.toInt < avail.toInt) then 1#64 else 0#64) else 0#64)
    else 0#64
  (chunk &&& 65535#64) ||| (is_fin <<< 16)

/-- Theorem 5(a): Canonical host & HTTPS redirect policy (`beacon_host_redirect`) emits a `301`
    redirect (`1`) iff the request is not an ACME HTTP-01 challenge (`is_acme != 1`) and either
    targets the `www` subdomain (`host_kind = 2`) or arrives over plaintext `:80` (`is_tls = 0`)
    on the apex domain (`host_kind = 1`). -/
theorem beacon_host_redirect_iff (hk tls acme : Word) :
    beacon_host_redirect hk tls acme = 1#64 ↔
      ((acme == 1#64) = false ∧
        ((hk == 2#64) = true ∨ ((hk == 1#64) = true ∧ (tls == 0#64) = true))) := by
  unfold beacon_host_redirect
  cases ha : (acme == 1#64) <;>
  cases h2 : (hk == 2#64) <;>
  cases h1 : (hk == 1#64) <;>
  cases ht : (tls == 0#64) <;>
  simp

/-- Theorem 5(b): RFC 9110 byte-range empty-resource safety: on any zero-length resource
    (`file_len &&& 0xFFFFFF = 0`), every non-empty `Range:` request (`range_mode != 0`)
    fails closed to HTTP `416 Range Not Satisfiable`. -/
theorem beacon_range_empty_file_416 (file_len range_mode r_a r_b : Word)
    (h_empty : file_len &&& 16777215#64 = 0#64)
    (h_has_range : (range_mode == 0#64) = false) :
    beacon_range_decide file_len range_mode r_a r_b = 416#64 := by
  unfold beacon_range_decide
  have h_not_pos : decide (0 < (0#64 : Word).toInt) = false := by decide
  simp only [h_empty, h_not_pos, h_has_range]
  cases hm1 : (range_mode == 1#64) <;>
  cases hm2 : (range_mode == 2#64) <;>
  cases hm3 : (range_mode == 3#64) <;>
  rfl

private theorem tx_step_encoding (chunk : Word) (fin : Nat) (h : chunk.toNat ≤ 1360) (hf : fin ≤ 1) :
    (chunk &&& 65535#64) ||| (BitVec.ofNat 64 fin <<< 16) = BitVec.ofNat 64 (chunk.toNat + fin * 65536) := by
  have hm : chunk &&& 65535#64 = chunk := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change chunk.toNat &&& (2 ^ 16 - 1) = chunk.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod]; omega
  rw [hm]
  apply BitVec.eq_of_toNat_eq
  have h01 : fin = 0 ∨ fin = 1 := by omega
  rcases h01 with h0 | h1
  · subst h0; simp
  · subst h1
    have := Nat.two_pow_add_eq_or_of_lt (i := 16) (b := chunk.toNat) (by omega) 1
    rw [BitVec.toNat_or, Nat.or_comm]
    change 2 ^ 16 * 1 ||| chunk.toNat = _
    rw [← this]; simp; omega

private theorem toInt_small (x : Word) (h : 0 ≤ x.toInt) : x.toInt = x.toNat ∧ x.toNat < 2 ^ 63 := by
  have := x.isLt
  rw [BitVec.toInt_eq_toNat_cond] at h ⊢
  split at h <;> split <;> omega

private theorem toNat_small (x : Word) (h : x.toNat < 2 ^ 63) : x.toInt = x.toNat := by
  rw [BitVec.toInt_eq_toNat_cond]; split <;> omega

/-- `a - b` of non-negative words, or 0: what is left of `a` beyond `b`. -/
private theorem sub_or_zero (a b : Word) (ha : 0 ≤ a.toInt) (hb : 0 ≤ b.toInt) :
    (if decide (b.toInt < a.toInt) then a - b else 0#64).toNat = a.toNat - b.toNat := by
  have ⟨ea, la⟩ := toInt_small a ha
  have ⟨eb, lb⟩ := toInt_small b hb
  by_cases h : b.toInt < a.toInt
  · simp only [decide_eq_true h, ite_true, BitVec.toNat_sub]; omega
  · simp only [decide_eq_false h, Bool.false_eq_true, ite_false, BitVec.toNat_ofNat]; omega

/-- Theorem 5(d): the peer's receive window is never exceeded: what `tcp_tx_window_step` emits is one segment of
    `chunk` bytes, with a FIN (`fin = 1`) or without, and in-flight bytes, segment and FIN together fit
    the window the peer announced, for every window size down to zero, and 16,320 bytes. -/
theorem tcp_tx_window_never_exceeded (total_len sent_off in_flight peer_wnd : Word)
    (h_total : 0 ≤ total_len.toInt) (h_sent : 0 ≤ sent_off.toInt)
    (h_flight : 0 ≤ in_flight.toInt) (h_wnd : 0 ≤ peer_wnd.toInt) :
    ∃ chunk fin : Nat,
      tcp_tx_window_step total_len sent_off in_flight peer_wnd = BitVec.ofNat 64 (chunk + fin * 65536) ∧
      chunk ≤ 1360 ∧ fin ≤ 1 ∧ (chunk = 0 → fin = 0) ∧
      (0 < chunk → in_flight.toNat + chunk + fin ≤ peer_wnd.toNat ∧ in_flight.toNat + chunk + fin ≤ 16320) := by
  unfold tcp_tx_window_step
  extract_lets eff avail rem c0 part chunk is_fin
  have heff : 0 ≤ eff.toInt ∧ eff.toNat ≤ peer_wnd.toNat ∧ eff.toNat ≤ 16320 := by
    have ⟨ep, lp⟩ := toInt_small peer_wnd h_wnd
    by_cases h : 16320 < peer_wnd.toInt
    · have : eff = 16320#64 := by simp [eff, h]
      rw [this]; refine ⟨by decide, ?_, by decide⟩
      change 16320 ≤ _; omega
    · have : eff = peer_wnd := by simp [eff, h]
      rw [this]; omega
  have havail : avail.toNat = eff.toNat - in_flight.toNat := sub_or_zero eff in_flight heff.1 h_flight
  have hrem : rem.toNat = total_len.toNat - sent_off.toNat := sub_or_zero total_len sent_off h_total h_sent
  have ⟨_, lt⟩ := toInt_small total_len h_total
  have irem := toNat_small rem (by omega)
  have iavail := toNat_small avail (by omega)
  have hc0 : c0.toNat ≤ 1360 := by
    by_cases h : rem.toInt < 1360
    · have : c0 = rem := by simp [c0, h]
      rw [this]; omega
    · have : c0 = 1360#64 := by simp [c0, h]
      rw [this]; decide
  have ic0 := toNat_small c0 (by omega)
  have hchunk : chunk.toNat ≤ 1360 ∧ chunk.toNat ≤ avail.toNat := by
    by_cases h : c0.toInt ≤ avail.toInt
    · have : chunk = c0 := by simp [chunk, h]
      rw [this]; omega
    · have hk : chunk = part := by simp [chunk, h]
      by_cases hz : in_flight = 0#64
      · have : part = avail := by simp [part, hz]
        rw [hk, this]; omega
      · have : part = 0#64 := by simp [part, hz]
        rw [hk, this]; simp
  have ichunk := toNat_small chunk (by omega)
  have hfin : ∃ fin : Nat, is_fin = BitVec.ofNat 64 fin ∧ fin ≤ 1 ∧ (fin = 1 → 0 < chunk.toNat ∧ chunk.toNat < avail.toNat) := by
    by_cases h1 : 0 < chunk.toInt
    · by_cases h2 : sent_off + chunk = total_len
      · by_cases h3 : chunk.toInt < avail.toInt
        · exact ⟨1, by simp [is_fin, h1, h2, h3], by omega, by omega⟩
        · exact ⟨0, by simp [is_fin, h1, h2, h3], by omega, by omega⟩
      · exact ⟨0, by simp [is_fin, h1, h2], by omega, by omega⟩
    · exact ⟨0, by simp [is_fin, h1], by omega, by omega⟩
  obtain ⟨fin, hf, hf1, hf2⟩ := hfin
  refine ⟨chunk.toNat, fin, ?_, hchunk.1, hf1, by omega, by omega⟩
  rw [hf]
  exact tx_step_encoding chunk fin hchunk.1 hf1

/-- Theorem 5(c): ACK-paced TCP/TLS 1.3 send-window backpressure: with `16,320` or more unacknowledged
    bytes in flight, `tcp_tx_window_step` emits nothing, whatever window the peer announces. -/
theorem tcp_tx_window_backpressure_zero (total_len sent_off in_flight peer_wnd : Word)
    (h_sent : 0 ≤ sent_off.toInt ∨ sent_off = total_len) (h_cap : 16320 ≤ in_flight.toInt) :
    tcp_tx_window_step total_len sent_off in_flight peer_wnd = 0#64 := by
  unfold tcp_tx_window_step
  extract_lets eff avail rem c0 part chunk is_fin
  have heff : eff.toInt ≤ 16320 := by
    by_cases h : 16320 < peer_wnd.toInt
    · have : eff = 16320#64 := by simp [eff, h]
      rw [this]; decide
    · have : eff = peer_wnd := by simp [eff, h]
      rw [this]; omega
  have havail : avail = 0#64 := by
    have : ¬ in_flight.toInt < eff.toInt := by omega
    simp [avail, this]
  have hpart : part = 0#64 := by
    have : in_flight ≠ 0#64 := by intro h; rw [h] at h_cap; revert h_cap; decide
    simp [part, this]
  have hrem : 0 ≤ rem.toInt := by
    by_cases h : sent_off.toInt < total_len.toInt
    · have h0 : 0 ≤ sent_off.toInt := by
        rcases h_sent with h1 | h1
        · exact h1
        · rw [h1] at h; omega
      have hr := sub_or_zero total_len sent_off (by omega) h0
      have ⟨_, lt⟩ := toInt_small total_len (by omega)
      have : rem.toNat = total_len.toNat - sent_off.toNat := hr
      rw [toNat_small rem (by omega)]; omega
    · have : rem = 0#64 := by simp [rem, h]
      rw [this]; decide
  have hchunk : chunk = 0#64 := by
    by_cases h : c0.toInt ≤ avail.toInt
    · have hk : chunk = c0 := by simp [chunk, h]
      have h0 : avail.toInt = 0 := by rw [havail]; rfl
      by_cases hr : rem.toInt < 1360
      · have hc : c0 = rem := by simp [c0, hr]
        rw [hc, h0] at h
        rw [hk, hc]
        have ⟨e, _⟩ := toInt_small rem hrem
        apply BitVec.eq_of_toNat_eq; simp; omega
      · have hc : c0 = 1360#64 := by simp [c0, hr]
        rw [hc, h0] at h; exact absurd h (by decide)
    · simp [chunk, h, hpart]
  have hfin : is_fin = 0#64 := by simp [is_fin, hchunk]
  rw [hfin, hchunk]; decide

#print axioms mmu_wx_valid_iff
#print axioms mmu_pte_attr_wx_safe
#print axioms mmu_guard_unmapped
#print axioms rfork_monotonic
#print axioms rfork_sandbox_strips_net_sys
#print axioms factotum_raw_secret_forbidden_walk
#print axioms factotum_raw_secret_forbidden_op
#print axioms ns_walk_unmounted_unnameable
#print axioms venti_dump_immutable
#print axioms cap_attenuate_monotonic
#print axioms cap_epoch_revocation_o1
#print axioms cap_egress_blocks_imds_and_loopback
#print axioms cow_recover_single_ring_fault
#print axioms cow_pick_ring_sound
#print axioms cow_extent_ok_bounds
#print axioms app_admit_requires_total_proof
#print axioms beacon_host_redirect_iff
#print axioms beacon_range_empty_file_416
#print axioms tcp_tx_window_backpressure_zero
#print axioms tcp_tx_window_never_exceeded

end AdamantProof.OSInvariants
