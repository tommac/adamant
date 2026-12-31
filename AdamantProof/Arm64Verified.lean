import Std

/-!
Instruction and frame semantics of the straight-line AArch64 profile.
The unit of execution is one decoded SSA row. The decoder in validate.py
checks the surrounding loads, stores, CMPs, control transfers and frame
layout against the bytes. We assume private, aligned, sufficient stack space,
and give calls their input/output semantics, with the caller's frame intact.
-/
namespace BAIFAIProver.Arm64

abbrev Word := BitVec 64

-- CMP X9,X10 = SUBS XZR,X9,X10. No condition here depends on carry.
def negFlag (x y : Word) := (x - y).msb
def zeroFlag (x y : Word) := x - y == 0
def overflow (x y : Word) := (x.msb != y.msb) && ((x-y).msb != x.msb)

theorem signedLT (x y : Word) :
    (negFlag x y != overflow x y) = decide (x.toInt < y.toInt) := by
  unfold negFlag overflow
  by_cases same : x.msb = y.msb
  · have safe : ¬ x.ssubOverflow y := by
      rw [BitVec.ssubOverflow_eq, same]
      cases y.msb <;> simp
    simp [same, BitVec.msb_eq_toInt, BitVec.toInt_sub_of_not_ssubOverflow safe]
    omega
  · cases hx : x.msb <;> cases hy : y.msb <;> cases hd : (x - y).msb <;>
      simp [hx, hy] at same ⊢ <;> rw [BitVec.msb_eq_toInt] at hx hy <;>
      simp at hx hy <;> omega

theorem zero_iff (x y : Word) : zeroFlag x y = decide (x.toInt = y.toInt) := by
  apply Bool.eq_iff_iff.mpr
  simp only [zeroFlag, beq_iff_eq, decide_eq_true_eq, BitVec.toInt_inj]
  constructor
  · intro h
    have hy := BitVec.sub_add_cancel x y
    simp [h] at hy
    exact hy.symm
  · rintro rfl
    exact BitVec.sub_self x

def bit (b : Bool) : Word := if b then 1 else 0

-- CSINC X9,XZR,XZR,invcond: if the encoded condition holds return zero,
-- otherwise increment zero. The words below contain the *inverse* condition.
def csinc (cc : Nat) (x y : Word) : Word :=
  let z := zeroFlag x y
  let lt := negFlag x y != overflow x y
  let takeZero := match cc with
    | 0 => z
    | 1 => !z
    | 10 => !lt
    | 11 => lt
    | 12 => !z && !lt
    | 13 => z || lt
    | _ => false -- inaccessible through 'opcode'
  if takeZero then 0 else 1

inductive Binary where
  | bit_and | bit_or | bit_xor | wadd | wsub | wmul | shl | shr | ushr
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq

def opcode : Binary → Nat
  | .bit_and => 0x8A0A0129
  | .bit_or  => 0xAA0A0129
  | .bit_xor => 0xCA0A0129
  | .wadd    => 0x8B0A0129
  | .wsub    => 0xCB0A0129
  | .wmul    => 0x9B0A7D29
  | .shl     => 0x9ACA2129
  | .shr     => 0x9ACA2929
  | .ushr    => 0x9ACA2529
  | .eq      => 0x9A9F17E9
  | .ne      => 0x9A9F07E9
  | .lt      => 0x9A9FA7E9
  | .le      => 0x9A9FC7E9
  | .gt      => 0x9A9FD7E9
  | .ge      => 0x9A9FB7E9

def source (op : Binary) (x y : Word) : Word :=
  let amount := y.toNat &&& 63
  match op with
  | .bit_and => x &&& y
  | .bit_or => x ||| y
  | .bit_xor => x ^^^ y
  | .wadd => BitVec.ofInt 64 (x.toInt + y.toInt)
  | .wsub => BitVec.ofInt 64 (x.toInt - y.toInt)
  | .wmul => BitVec.ofInt 64 (x.toInt * y.toInt)
  | .shl => x <<< amount
  | .shr => x.sshiftRight amount
  | .ushr => x >>> amount
  | .eq => bit (decide (x.toInt = y.toInt))
  | .ne => bit (decide (x.toInt ≠ y.toInt))
  | .lt => bit (decide (x.toInt < y.toInt))
  | .le => bit (decide (x.toInt ≤ y.toInt))
  | .gt => bit (decide (x.toInt > y.toInt))
  | .ge => bit (decide (x.toInt ≥ y.toInt))

-- Only called at the exact accepted words. X9 and X10 hold x and y.
def machine (w : Nat) (x y : Word) : Word :=
  let amount := (y.setWidth 6).toNat
  match w with
  | 0x8A0A0129 => x &&& y
  | 0xAA0A0129 => x ||| y
  | 0xCA0A0129 => x ^^^ y
  | 0x8B0A0129 => x + y
  | 0xCB0A0129 => x - y
  | 0x9B0A7D29 => x * y + 0
  | 0x9ACA2129 => x.shiftLeft amount
  | 0x9ACA2929 => x.sshiftRight amount
  | 0x9ACA2529 => x.ushiftRight amount
  | _ => csinc (w / 4096 % 16) x y

theorem shift_mask (y : Word) : (y.setWidth 6).toNat = y.toNat &&& 63 := by
  exact (BitVec.toNat_setWidth 6 y).trans (Nat.and_two_pow_sub_one_eq_mod y.toNat 6).symm

theorem binary_correct (op : Binary) (x y : Word) :
    machine (opcode op) x y = source op x y := by
  cases op
  case bit_and | bit_or | bit_xor => rfl
  case wadd | wsub | wmul =>
    apply BitVec.toInt_inj.mp
    simp [machine, opcode, source, BitVec.toInt_add, BitVec.toInt_sub, BitVec.toInt_mul]
  case shl | shr | ushr =>
    simp only [machine, opcode, source, shift_mask, BitVec.shiftLeft_eq, BitVec.ushiftRight_eq]
  all_goals
    simp [machine, opcode, csinc, signedLT, zero_iff, source, bit]
  all_goals split <;> split <;> first | rfl | omega

-- CMP X9,#0 followed by CSEL X9,X10,X11,NE. Source booleans use 0 and 1.
def select (cond yes no : Word) : Word := if zeroFlag cond 0 then no else yes

theorem select_correct (cond yes no : Word) :
    select cond yes no = if cond = 0 then no else yes := by
  simp [select, zeroFlag]

-- MOVZ sets the bottom halfword. A MOVK can replace *any* of the four
-- halfwords, even one already replaced. Decoding uses unbounded naturals.
structure Patch where
  hw : BitVec 2
  imm : BitVec 16

def patchNat (x : Nat) (p : Patch) :=
  let shift := 16 * p.hw.toNat
  (x &&& ((2^64 - 1) ^^^ (65535 <<< shift))) ||| (p.imm.toNat <<< shift)

def movk (x : Word) (p : Patch) :=
  let shift := 16 * p.hw.toNat
  (x &&& ~~~(65535#64 <<< shift)) ||| (p.imm.zeroExtend 64 <<< shift)

theorem movk_correct (x : Nat) (p : Patch) :
    movk (BitVec.ofNat 64 x) p = BitVec.ofNat 64 (patchNat x p) := by
  have shift (s : Nat) (i : BitVec 16) :
      i.zeroExtend 64 <<< s = BitVec.ofNat 64 (i.toNat <<< s) := by
    apply BitVec.eq_of_toNat_eq
    have h : i.toNat < 2^64 := Nat.lt_trans i.isLt (by decide)
    rw [BitVec.toNat_shiftLeft, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt h, BitVec.toNat_ofNat]
  unfold movk patchNat
  simp only [BitVec.ofNat_or, BitVec.ofNat_and, BitVec.ofNat_xor, shift]
  rfl

theorem wide_correct (ps : List Patch) (x : Nat) :
    ps.foldl movk (BitVec.ofNat 64 x) = BitVec.ofNat 64 (ps.foldl patchNat x) := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih => simp only [List.foldl_cons, movk_correct, ih]

-- Abstract the private stack frame by eight-byte slots relative to the
-- adjusted SP. Slot zero is the saved link register. Subsequent slots contain
-- the arguments in order, then one value per completed SSA row.
abbrev Env := Nat → Option Word

def frame (lr : Word) (s : Env) : Env
  | 0 => some lr
  | i+1 => s i

def write (s : Env) (i : Nat) (v : Word) : Env :=
  fun j => if j = i then some v else s j

theorem spill (lr : Word) (s : Env) (i : Nat) (v : Word) :
    write (frame lr s) (i+1) v = frame lr (write s i v) := by
  funext j
  cases j <;> simp [frame, write]

inductive Arg where
  | ref (index : Nat)
  | imm (value : Word)

inductive Load where
  | ldr (index : Nat)
  | wide (lo : BitVec 16) (patches : List Patch)

def decode : Load → Arg
  | .ldr i => .ref i
  | .wide lo ps => .imm (BitVec.ofNat 64 (ps.foldl patchNat lo.toNat))

def read (s : Env) : Arg → Option Word
  | .ref i => s i
  | .imm word => some word

def load (mem : Env) : Load → Option Word
  | .ldr i => mem (i+1)
  | .wide lo ps => some (ps.foldl movk (lo.zeroExtend 64))

theorem load_correct (lr : Word) (s : Env) :
    load (frame lr s) = read s ∘ decode := by
  funext a
  cases a with
  | ldr => rfl
  | wide lo ps =>
    simp only [Function.comp_apply, load, decode, read]
    rw [← wide_correct, BitVec.ofNat_toNat]

-- BL calls an already validated target. The oracle may reject and is
-- arbitrary, provided the same target and input list have the same meaning.
abbrev Calls := Nat → List Word → Option Word

inductive Row (A : Type) where
  | pair (op : Binary) (left right : A)
  | sel (test yes no : A)
  | call (target : Nat) (args : List A)

def project : Row Load → Row Arg
  | .pair op x y => .pair op (decode x) (decode y)
  | .sel c y n => .sel (decode c) (decode y) (decode n)
  | .call t args => .call t (args.map decode)

def eval (calls : Calls) (s : Env) : Row Arg → Option Word
  | .pair op a b => do return source op (← read s a) (← read s b)
  | .sel c y n => do
    let test ← read s c
    let yes ← read s y
    let no ← read s n
    return if test = 0 then no else yes
  | .call t args => do calls t (← args.mapM (read s))

def issue (calls : Calls) (mem : Env) : Row Load → Option Word
  | .pair op a b => do return machine (opcode op) (← load mem a) (← load mem b)
  | .sel c y n => do return select (← load mem c) (← load mem y) (← load mem n)
  | .call t args => do calls t (← args.mapM (load mem))

theorem row_correct (calls : Calls) (lr : Word) (s : Env) (r : Row Load) :
    issue calls (frame lr s) r = eval calls s (project r) := by
  cases r <;> simp only [project, issue, eval, load_correct, binary_correct, select_correct,
    List.mapM_map, Function.comp_apply]

def vm (calls : Calls) (ret : Arg) : List (Row Arg) → Nat → Env → Option Word
  | [], _, s => read s ret
  | r::rs, i, s => do
    let result ← eval calls s r
    vm calls ret rs (i+1) (write s i result)

def cpu (calls : Calls) (ret : Load) : List (Row Load) → Nat → Env → Option (Word × Word)
  | [], _, mem => do return (← load mem ret, ← mem 0)
  | r::rs, i, mem => do
    let result ← issue calls mem r
    cpu calls ret rs (i+1) (write mem (i+1) result)

theorem rows_correct (calls : Calls) (lr : Word) (s : Env) (i : Nat)
    (rs : List (Row Load)) (ret : Load) :
    cpu calls ret rs i (frame lr s) =
      (vm calls (decode ret) (rs.map project) i s).map (fun x => (x, lr)) := by
  induction rs generalizing i s with
  | nil =>
    simp only [cpu, vm, List.map_nil, load_correct, Function.comp_apply]
    cases read s (decode ret) <;> rfl
  | cons r rs ih =>
    simp only [cpu, vm, List.map_cons, row_correct, spill, ih]
    cases eval calls s (project r) <;> rfl

def execute (calls : Calls) (args : List Word) (sp lr size : Word)
    (rs : List (Row Load)) (ret : Load) : Option (Word × Word × Word) := do
  let adjusted := sp - size
  let (x0, x30) ← cpu calls ret rs args.length (frame lr (fun i => args[i]?))
  return (x0, x30, adjusted + size)

theorem function_correct (calls : Calls) (args : List Word) (sp lr size : Word)
    (rs : List (Row Load)) (ret : Load) (program : List (Row Arg)) (result : Arg)
    (rows_match : rs.map project = program) (ret_match : decode ret = result) :
    execute calls args sp lr size rs ret =
      (vm calls result program args.length (fun i => args[i]?)).map (fun v => (v,lr,sp)) := by
  simp only [execute, rows_correct, BitVec.sub_add_cancel, rows_match, ret_match]
  cases vm calls result program args.length (fun i => args[i]?) <;> rfl

-- Calls are resolved by exact code offset. Fuel counts available call frames,
-- not row executions. A finite DAG can run with one frame per node.
structure Proc (A : Type) where
  argc : Nat
  body : List (Row A)
  ret : A
  size : Word

def projectProc (p : Proc Load) : Proc Arg :=
  ⟨p.argc, p.body.map project, decode p.ret, p.size⟩

abbrev Program (A : Type) := List (Nat × Proc A)

def lookup (n : Nat) {A : Type} : Program A → Option (Proc A)
  | [] => none
  | (k,p)::ps => if n = k then some p else lookup n ps

def projectProgram (p : Program Load) : Program Arg :=
  p.map fun (k, f) => (k, projectProc f)

theorem lookup_correct (n : Nat) (p : Program Load) :
    lookup n (projectProgram p) = (lookup n p).map projectProc := by
  induction p with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨k, f⟩
    simp only [projectProgram, List.map_cons, lookup] at ih ⊢
    split <;> simp [ih]

def invoke (p : Program Arg) : Nat → Calls
  | 0 => fun _ _ => none
  | depth+1 => fun target args => do
    let f ← lookup target p
    if args.length = f.argc then
      vm (invoke p depth) f.ret f.body args.length (fun i => args[i]?)
    else none

-- The caller's saved link and frame stay private. No decoded instruction
-- can observe a callee's incoming return address as a value operand.
def enter (p : Program Load) (resume : Nat → Nat → Word) :
    Nat → Word → Word → Nat → List Word → Option (Word × Word × Word)
  | 0, _, _, _, _ => none
  | depth+1, sp, lr, target, args => do
    let f ← lookup target p
    let calls : Calls := fun t xs =>
      (enter p resume depth (sp - f.size) (resume target t) t xs).map Prod.fst
    if args.length = f.argc then execute calls args sp lr f.size f.body f.ret
    else none

theorem linked_correct (p : Program Load) (resume : Nat → Nat → Word)
    (depth : Nat) (sp lr : Word) (target : Nat) (args : List Word) :
    enter p resume depth sp lr target args =
      (invoke (projectProgram p) depth target args).map (fun v => (v,lr,sp)) := by
  induction depth generalizing sp lr target args with
  | zero => rfl
  | succ depth ih =>
    simp only [enter, invoke, lookup_correct]
    cases lookup target p with
    | none => rfl
    | some f =>
      have same : (fun t xs =>
          (enter p resume depth (sp - f.size) (resume target t) t xs).map Prod.fst) =
          invoke (projectProgram p) depth := by
        funext t xs
        rw [ih]
        cases invoke (projectProgram p) depth t xs <;> rfl
      simp only [Option.map_some, bind, Option.bind, same, projectProc]
      split
      · exact function_correct _ _ _ _ _ _ _ _ _ rfl rfl
      · rfl
#print axioms signedLT
#print axioms zero_iff
#print axioms shift_mask
#print axioms binary_correct
#print axioms select_correct
#print axioms movk_correct
#print axioms wide_correct
#print axioms spill
#print axioms load_correct
#print axioms row_correct
#print axioms rows_correct
#print axioms function_correct
#print axioms lookup_correct
#print axioms linked_correct
end BAIFAIProver.Arm64

namespace BAIFAIProver.Arm64
set_option maxRecDepth 16384
example : opcode .bit_and = 2315911465 := rfl
example : opcode .bit_or = 2852782377 := rfl
example : opcode .bit_xor = 3389653289 := rfl
example : opcode .wadd = 2332688681 := rfl
example : opcode .wsub = 3406430505 := rfl
example : opcode .wmul = 2601155881 := rfl
example : opcode .shl = 2596938025 := rfl
example : opcode .shr = 2596940073 := rfl
example : opcode .ushr = 2596939049 := rfl
example : opcode .eq = 2594117609 := rfl
example : opcode .ne = 2594113513 := rfl
example : opcode .lt = 2594154473 := rfl
example : opcode .le = 2594162665 := rfl
example : opcode .gt = 2594166761 := rfl
example : opcode .ge = 2594158569 := rfl

def native0 : List (Row Load) := [.pair .bit_and (.wide 0 []) (.wide 255 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 1 []) (.wide 255 []), .pair .shl (.ldr 1) (.wide 8 []), .pair .bit_or (.ldr 0) (.ldr 2), .pair .bit_and (.ldr 3) (.wide 65535 [⟨1, 61695⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 1 []) (.wide 15 []), .pair .shl (.ldr 5) (.wide 24 []), .pair .bit_or (.ldr 4) (.ldr 6), .pair .bit_and (.ldr 7) (.wide 65535 [⟨1, 4095⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 1 []) (.wide 15 []), .pair .shl (.ldr 9) (.wide 28 []), .pair .bit_or (.ldr 8) (.ldr 10), .pair .bit_and (.ldr 11) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65280⟩]), .pair .bit_and (.wide 4 []) (.wide 255 []), .pair .shl (.ldr 13) (.wide 48 []), .pair .bit_or (.ldr 12) (.ldr 14), .pair .bit_and (.ldr 15) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65023⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 17) (.wide 57 []), .pair .bit_or (.ldr 16) (.ldr 18), .pair .bit_and (.ldr 19) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 61439⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 21) (.wide 60 []), .pair .bit_or (.ldr 20) (.ldr 22), .pair .bit_and (.ldr 23) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 57343⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 25) (.wide 61 []), .pair .bit_or (.ldr 24) (.ldr 26)]
def source0 : List (Row Arg) := [.pair .bit_and (.imm 0) (.imm 18446744073709486335), .pair .bit_and (.imm 1) (.imm 255), .pair .shl (.ref 1) (.imm 8), .pair .bit_or (.ref 0) (.ref 2), .pair .bit_and (.ref 3) (.imm 18446744073457893375), .pair .bit_and (.imm 1) (.imm 15), .pair .shl (.ref 5) (.imm 24), .pair .bit_or (.ref 4) (.ref 6), .pair .bit_and (.ref 7) (.imm 18446744069683019775), .pair .bit_and (.imm 1) (.imm 15), .pair .shl (.ref 9) (.imm 28), .pair .bit_or (.ref 8) (.ref 10), .pair .bit_and (.ref 11) (.imm 18374967954648334335), .pair .bit_and (.imm 4) (.imm 255), .pair .shl (.ref 13) (.imm 48), .pair .bit_or (.ref 12) (.ref 14), .pair .bit_and (.ref 15) (.imm 18302628885633695743), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 17) (.imm 57), .pair .bit_or (.ref 16) (.ref 18), .pair .bit_and (.ref 19) (.imm 17293822569102704639), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 21) (.imm 60), .pair .bit_or (.ref 20) (.ref 22), .pair .bit_and (.ref 23) (.imm 16140901064495857663), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 25) (.imm 61), .pair .bit_or (.ref 24) (.ref 26)]
def machineProc0 : Proc Load := ⟨0, native0, (.ldr 27), 240⟩
def vmProc0 : Proc Arg := ⟨0, source0, (.ref 27), 240⟩
theorem checked0 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native0 (.ldr 27) =
      (vm calls (.ref 27) source0 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native0 (.ldr 27)
    source0 (.ref 27) rfl rfl
#print axioms checked0

def native556 : List (Row Load) := [.pair .shl (.wide 1 []) (.wide 53 []), .pair .shl (.wide 1 []) (.wide 54 []), .pair .bit_or (.ldr 1) (.ldr 2), .pair .bit_or (.wide 1799 []) (.wide 128 []), .pair .bit_or (.ldr 4) (.ldr 2), .pair .bit_or (.wide 1799 []) (.wide 128 []), .pair .bit_or (.ldr 6) (.ldr 3), .pair .bit_or (.wide 1799 []) (.ldr 3), .pair .bit_or (.wide 1027 []) (.ldr 3), .pair .bit_or (.wide 1799 []) (.wide 192 []), .pair .bit_or (.ldr 10) (.ldr 1), .pair .bit_or (.wide 1799 []) (.wide 64 []), .pair .bit_or (.ldr 12) (.ldr 3), .pair .bit_or (.wide 1803 []) (.ldr 3), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .eq (.ldr 0) (.wide 4 []), .pair .eq (.ldr 0) (.wide 5 []), .pair .eq (.ldr 0) (.wide 6 []), .pair .eq (.ldr 0) (.wide 7 []), .sel (.ldr 21) (.ldr 14) (.wide 0 []), .sel (.ldr 20) (.ldr 13) (.ldr 22), .sel (.ldr 19) (.ldr 11) (.ldr 23), .sel (.ldr 18) (.ldr 9) (.ldr 24), .sel (.ldr 17) (.ldr 8) (.ldr 25), .sel (.ldr 16) (.ldr 7) (.ldr 26), .sel (.ldr 15) (.ldr 5) (.ldr 27)]
def source556 : List (Row Arg) := [.pair .shl (.imm 1) (.imm 53), .pair .shl (.imm 1) (.imm 54), .pair .bit_or (.ref 1) (.ref 2), .pair .bit_or (.imm 1799) (.imm 128), .pair .bit_or (.ref 4) (.ref 2), .pair .bit_or (.imm 1799) (.imm 128), .pair .bit_or (.ref 6) (.ref 3), .pair .bit_or (.imm 1799) (.ref 3), .pair .bit_or (.imm 1027) (.ref 3), .pair .bit_or (.imm 1799) (.imm 192), .pair .bit_or (.ref 10) (.ref 1), .pair .bit_or (.imm 1799) (.imm 64), .pair .bit_or (.ref 12) (.ref 3), .pair .bit_or (.imm 1803) (.ref 3), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 0) (.imm 3), .pair .eq (.ref 0) (.imm 4), .pair .eq (.ref 0) (.imm 5), .pair .eq (.ref 0) (.imm 6), .pair .eq (.ref 0) (.imm 7), .sel (.ref 21) (.ref 14) (.imm 0), .sel (.ref 20) (.ref 13) (.ref 22), .sel (.ref 19) (.ref 11) (.ref 23), .sel (.ref 18) (.ref 9) (.ref 24), .sel (.ref 17) (.ref 8) (.ref 25), .sel (.ref 16) (.ref 7) (.ref 26), .sel (.ref 15) (.ref 5) (.ref 27)]
def machineProc556 : Proc Load := ⟨1, native556, (.ldr 28), 240⟩
def vmProc556 : Proc Arg := ⟨1, source556, (.ref 28), 240⟩
theorem checked556 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native556 (.ldr 28) =
      (vm calls (.ref 28) source556 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native556 (.ldr 28)
    source556 (.ref 28) rfl rfl
#print axioms checked556

def native1116 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 3 []), .pair .eq (.ldr 1) (.wide 3 []), .pair .ushr (.ldr 0) (.wide 2 []), .pair .bit_and (.ldr 3) (.wide 7 []), .pair .ushr (.ldr 0) (.wide 7 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .eq (.ldr 6) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 53 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 54 []), .pair .bit_and (.ldr 10) (.wide 1 []), .pair .bit_and (.ldr 9) (.ldr 11), .pair .eq (.ldr 12) (.wide 1 []), .sel (.ldr 13) (.wide 1 []) (.wide 0 []), .sel (.ldr 7) (.ldr 14) (.wide 1 []), .pair .eq (.ldr 11) (.wide 0 []), .pair .eq (.ldr 9) (.wide 1 []), .sel (.ldr 17) (.wide 1 []) (.wide 0 []), .sel (.ldr 16) (.ldr 18) (.wide 1 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 4) (.wide 0 []), .pair .eq (.ldr 4) (.wide 2 []), .sel (.ldr 22) (.ldr 12) (.wide 0 []), .sel (.ldr 21) (.ldr 12) (.ldr 23), .sel (.ldr 20) (.wide 1 []) (.ldr 24), .pair .eq (.ldr 15) (.wide 1 []), .pair .eq (.ldr 19) (.wide 1 []), .sel (.ldr 27) (.ldr 25) (.wide 0 []), .sel (.ldr 26) (.ldr 28) (.wide 0 []), .pair .eq (.ldr 0) (.wide 0 []), .sel (.ldr 30) (.wide 1 []) (.wide 0 []), .sel (.ldr 2) (.ldr 29) (.ldr 31)]
def source1116 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 3), .pair .eq (.ref 1) (.imm 3), .pair .ushr (.ref 0) (.imm 2), .pair .bit_and (.ref 3) (.imm 7), .pair .ushr (.ref 0) (.imm 7), .pair .bit_and (.ref 5) (.imm 1), .pair .eq (.ref 6) (.imm 0), .pair .ushr (.ref 0) (.imm 53), .pair .bit_and (.ref 8) (.imm 1), .pair .ushr (.ref 0) (.imm 54), .pair .bit_and (.ref 10) (.imm 1), .pair .bit_and (.ref 9) (.ref 11), .pair .eq (.ref 12) (.imm 1), .sel (.ref 13) (.imm 1) (.imm 0), .sel (.ref 7) (.ref 14) (.imm 1), .pair .eq (.ref 11) (.imm 0), .pair .eq (.ref 9) (.imm 1), .sel (.ref 17) (.imm 1) (.imm 0), .sel (.ref 16) (.ref 18) (.imm 1), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 4) (.imm 0), .pair .eq (.ref 4) (.imm 2), .sel (.ref 22) (.ref 12) (.imm 0), .sel (.ref 21) (.ref 12) (.ref 23), .sel (.ref 20) (.imm 1) (.ref 24), .pair .eq (.ref 15) (.imm 1), .pair .eq (.ref 19) (.imm 1), .sel (.ref 27) (.ref 25) (.imm 0), .sel (.ref 26) (.ref 28) (.imm 0), .pair .eq (.ref 0) (.imm 0), .sel (.ref 30) (.imm 1) (.imm 0), .sel (.ref 2) (.ref 29) (.ref 31)]
def machineProc1116 : Proc Load := ⟨1, native1116, (.ldr 32), 272⟩
def vmProc1116 : Proc Arg := ⟨1, source1116, (.ref 32), 272⟩
theorem checked1116 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native1116 (.ldr 32) =
      (vm calls (.ref 32) source1116 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native1116 (.ldr 32)
    source1116 (.ref 32) rfl rfl
#print axioms checked1116

def native1788 : List (Row Load) := [.pair .bit_and (.ldr 1) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .eq (.ldr 5) (.wide 0 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .sel (.ldr 6) (.wide 2 []) (.wide 0 []), .sel (.ldr 8) (.ldr 9) (.wide 0 []), .sel (.ldr 7) (.wide 1 []) (.ldr 10), .sel (.ldr 4) (.ldr 11) (.wide 0 [])]
def source1788 : List (Row Arg) := [.pair .bit_and (.ref 1) (.imm 1), .pair .eq (.ref 3) (.imm 1), .pair .bit_and (.ref 2) (.imm 1), .pair .eq (.ref 5) (.imm 0), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 2), .sel (.ref 6) (.imm 2) (.imm 0), .sel (.ref 8) (.ref 9) (.imm 0), .sel (.ref 7) (.imm 1) (.ref 10), .sel (.ref 4) (.ref 11) (.imm 0)]
def machineProc1788 : Proc Load := ⟨3, native1788, (.ldr 12), 112⟩
def vmProc1788 : Proc Arg := ⟨3, source1788, (.ref 12), 112⟩
theorem checked1788 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native1788 (.ldr 12) =
      (vm calls (.ref 12) source1788 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native1788 (.ldr 12)
    source1788 (.ref 12) rfl rfl
#print axioms checked1788

def native2032 : List (Row Load) := [.pair .bit_or (.ldr 2) (.ldr 3), .pair .bit_or (.ldr 1) (.ldr 4), .pair .bit_and (.ldr 0) (.wide 4109 [⟨1, 8⟩]), .pair .eq (.ldr 6) (.wide 4109 [⟨1, 8⟩]), .pair .eq (.ldr 5) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.wide 0 []), .sel (.ldr 7) (.ldr 9) (.wide 0 [])]
def source2032 : List (Row Arg) := [.pair .bit_or (.ref 2) (.ref 3), .pair .bit_or (.ref 1) (.ref 4), .pair .bit_and (.ref 0) (.imm 528397), .pair .eq (.ref 6) (.imm 528397), .pair .eq (.ref 5) (.imm 0), .sel (.ref 8) (.imm 1) (.imm 0), .sel (.ref 7) (.ref 9) (.imm 0)]
def machineProc2032 : Proc Load := ⟨4, native2032, (.ldr 10), 96⟩
def vmProc2032 : Proc Arg := ⟨4, source2032, (.ref 10), 96⟩
theorem checked2032 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native2032 (.ldr 10) =
      (vm calls (.ref 10) source2032 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native2032 (.ldr 10)
    source2032 (.ref 10) rfl rfl
#print axioms checked2032

def native2216 : List (Row Load) := [.pair .ushr (.ldr 1) (.wide 17 []), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 14 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .eq (.ldr 0) (.wide 5 []), .pair .eq (.ldr 0) (.wide 6 []), .sel (.ldr 6) (.wide 1 []) (.ldr 7), .pair .eq (.ldr 0) (.wide 11 []), .pair .eq (.ldr 0) (.wide 12 []), .sel (.ldr 9) (.wide 1 []) (.ldr 10), .pair .ushr (.ldr 1) (.wide 63 []), .pair .bit_and (.ldr 12) (.wide 1 []), .pair .eq (.ldr 13) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 5) (.wide 1 []), .sel (.ldr 16) (.wide 2 []) (.wide 1 []), .pair .eq (.ldr 5) (.wide 1 []), .sel (.ldr 18) (.wide 3 []) (.wide 0 []), .sel (.ldr 15) (.ldr 17) (.ldr 19), .sel (.ldr 11) (.wide 4 []) (.wide 0 []), .sel (.ldr 8) (.ldr 20) (.ldr 21), .sel (.ldr 14) (.ldr 22) (.wide 0 [])]
def source2216 : List (Row Arg) := [.pair .ushr (.ref 1) (.imm 17), .pair .bit_and (.ref 2) (.imm 1), .pair .ushr (.ref 1) (.imm 14), .pair .bit_and (.ref 4) (.imm 1), .pair .eq (.ref 0) (.imm 5), .pair .eq (.ref 0) (.imm 6), .sel (.ref 6) (.imm 1) (.ref 7), .pair .eq (.ref 0) (.imm 11), .pair .eq (.ref 0) (.imm 12), .sel (.ref 9) (.imm 1) (.ref 10), .pair .ushr (.ref 1) (.imm 63), .pair .bit_and (.ref 12) (.imm 1), .pair .eq (.ref 13) (.imm 1), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 5) (.imm 1), .sel (.ref 16) (.imm 2) (.imm 1), .pair .eq (.ref 5) (.imm 1), .sel (.ref 18) (.imm 3) (.imm 0), .sel (.ref 15) (.ref 17) (.ref 19), .sel (.ref 11) (.imm 4) (.imm 0), .sel (.ref 8) (.ref 20) (.ref 21), .sel (.ref 14) (.ref 22) (.imm 0)]
def machineProc2216 : Proc Load := ⟨2, native2216, (.ldr 23), 208⟩
def vmProc2216 : Proc Arg := ⟨2, source2216, (.ref 23), 208⟩
theorem checked2216 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native2216 (.ldr 23) =
      (vm calls (.ref 23) source2216 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native2216 (.ldr 23)
    source2216 (.ref 23) rfl rfl
#print axioms checked2216

def native2696 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 4) (.ldr 5) (.wide 0 []), .pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 3) (.wide 2 []), .sel (.ldr 7) (.ldr 8) (.wide 0 []), .pair .eq (.ldr 0) (.wide 64 []), .pair .eq (.ldr 0) (.wide 21 []), .pair .eq (.ldr 2) (.wide 0 []), .sel (.ldr 12) (.wide 1 []) (.wide 2 []), .pair .eq (.ldr 0) (.wide 50 []), .sel (.ldr 14) (.wide 3 []) (.wide 2 []), .sel (.ldr 11) (.ldr 13) (.ldr 15), .sel (.ldr 9) (.wide 4 []) (.wide 7 []), .sel (.ldr 6) (.ldr 16) (.ldr 17), .sel (.ldr 10) (.wide 7 []) (.ldr 18)]
def source2696 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 3) (.imm 1), .sel (.ref 4) (.ref 5) (.imm 0), .pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 3) (.imm 2), .sel (.ref 7) (.ref 8) (.imm 0), .pair .eq (.ref 0) (.imm 64), .pair .eq (.ref 0) (.imm 21), .pair .eq (.ref 2) (.imm 0), .sel (.ref 12) (.imm 1) (.imm 2), .pair .eq (.ref 0) (.imm 50), .sel (.ref 14) (.imm 3) (.imm 2), .sel (.ref 11) (.ref 13) (.ref 15), .sel (.ref 9) (.imm 4) (.imm 7), .sel (.ref 6) (.ref 16) (.ref 17), .sel (.ref 10) (.imm 7) (.ref 18)]
def machineProc2696 : Proc Load := ⟨4, native2696, (.ldr 19), 176⟩
def vmProc2696 : Proc Arg := ⟨4, source2696, (.ref 19), 176⟩
theorem checked2696 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native2696 (.ldr 19) =
      (vm calls (.ref 19) source2696 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native2696 (.ldr 19)
    source2696 (.ref 19) rfl rfl
#print axioms checked2696

def native3088 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .eq (.ldr 0) (.wide 4 []), .sel (.ldr 4) (.wide 3 [⟨1, 50176⟩]) (.wide 0 []), .sel (.ldr 3) (.wide 9 [⟨1, 33792⟩]) (.ldr 5), .sel (.ldr 2) (.wide 8 [⟨1, 33792⟩]) (.ldr 6), .sel (.ldr 1) (.wide 0 [⟨1, 33792⟩]) (.ldr 7)]
def source3088 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 0) (.imm 3), .pair .eq (.ref 0) (.imm 4), .sel (.ref 4) (.imm 3288334339) (.imm 0), .sel (.ref 3) (.imm 2214592521) (.ref 5), .sel (.ref 2) (.imm 2214592520) (.ref 6), .sel (.ref 1) (.imm 2214592512) (.ref 7)]
def machineProc3088 : Proc Load := ⟨1, native3088, (.ldr 8), 80⟩
def vmProc3088 : Proc Arg := ⟨1, source3088, (.ref 8), 80⟩
theorem checked3088 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native3088 (.ldr 8) =
      (vm calls (.ref 8) source3088 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native3088 (.ldr 8)
    source3088 (.ref 8) rfl rfl
#print axioms checked3088

def native3308 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .bit_and (.ldr 2) (.wide 255 []), .pair .bit_or (.ldr 5) (.ldr 7), .sel (.ldr 6) (.ldr 8) (.ldr 5), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .bit_and (.ldr 0) (.wide 65280 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 10) (.wide 255 []), .pair .shl (.ldr 12) (.wide 0 []), .pair .bit_or (.ldr 11) (.ldr 13), .pair .bit_and (.ldr 14) (.wide 255 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 9) (.wide 255 []), .pair .shl (.ldr 16) (.wide 8 []), .pair .bit_or (.ldr 15) (.ldr 17)]
def source3308 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 4) (.imm 255), .pair .eq (.ref 3) (.imm 1), .pair .bit_and (.ref 2) (.imm 255), .pair .bit_or (.ref 5) (.ref 7), .sel (.ref 6) (.ref 8) (.ref 5), .pair .bit_and (.ref 1) (.imm 255), .pair .bit_and (.ref 0) (.imm 18446744073709551360), .pair .bit_and (.ref 10) (.imm 255), .pair .shl (.ref 12) (.imm 0), .pair .bit_or (.ref 11) (.ref 13), .pair .bit_and (.ref 14) (.imm 18446744073709486335), .pair .bit_and (.ref 9) (.imm 255), .pair .shl (.ref 16) (.imm 8), .pair .bit_or (.ref 15) (.ref 17)]
def machineProc3308 : Proc Load := ⟨4, native3308, (.ldr 18), 160⟩
def vmProc3308 : Proc Arg := ⟨4, source3308, (.ref 18), 160⟩
theorem checked3308 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native3308 (.ldr 18) =
      (vm calls (.ref 18) source3308 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native3308 (.ldr 18)
    source3308 (.ref 18) rfl rfl
#print axioms checked3308

def native3624 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65280⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 5) (.wide 255 []), .pair .shl (.ldr 7) (.wide 16 []), .pair .bit_or (.ldr 6) (.ldr 8), .pair .bit_and (.ldr 2) (.wide 65535 []), .pair .bit_and (.ldr 9) (.wide 65535 [⟨1, 255⟩, ⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 10) (.wide 65535 []), .pair .shl (.ldr 12) (.wide 24 []), .pair .bit_or (.ldr 11) (.ldr 13), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .bit_and (.ldr 14) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩, ⟨3, 65280⟩]), .pair .bit_and (.ldr 15) (.wide 65535 []), .pair .shl (.ldr 17) (.wide 40 []), .pair .bit_or (.ldr 16) (.ldr 18), .pair .bit_and (.ldr 19) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65279⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 21) (.wide 56 []), .pair .bit_or (.ldr 20) (.ldr 22)]
def source3624 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .bit_and (.ref 1) (.imm 255), .pair .bit_and (.ref 4) (.imm 18446744073692839935), .pair .bit_and (.ref 5) (.imm 255), .pair .shl (.ref 7) (.imm 16), .pair .bit_or (.ref 6) (.ref 8), .pair .bit_and (.ref 2) (.imm 65535), .pair .bit_and (.ref 9) (.imm 18446742974214701055), .pair .bit_and (.ref 10) (.imm 65535), .pair .shl (.ref 12) (.imm 24), .pair .bit_or (.ref 11) (.ref 13), .pair .bit_and (.ref 3) (.imm 65535), .pair .bit_and (.ref 14) (.imm 18374687579183251455), .pair .bit_and (.ref 15) (.imm 65535), .pair .shl (.ref 17) (.imm 40), .pair .bit_or (.ref 16) (.ref 18), .pair .bit_and (.ref 19) (.imm 18374686479671623679), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 21) (.imm 56), .pair .bit_or (.ref 20) (.ref 22)]
def machineProc3624 : Proc Load := ⟨4, native3624, (.ldr 23), 208⟩
def vmProc3624 : Proc Arg := ⟨4, source3624, (.ref 23), 208⟩
theorem checked3624 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native3624 (.ldr 23) =
      (vm calls (.ref 23) source3624 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native3624 (.ldr 23)
    source3624 (.ref 23) rfl rfl
#print axioms checked3624

def native4032 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 56 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 40 []), .pair .bit_and (.ldr 6) (.wide 65535 []), .pair .bit_xor (.ldr 1) (.ldr 2), .pair .eq (.ldr 5) (.wide 1 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .eq (.ldr 7) (.ldr 10), .pair .eq (.ldr 8) (.wide 0 []), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 11) (.ldr 13) (.wide 0 []), .sel (.ldr 9) (.ldr 14) (.wide 0 [])]
def source4032 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 56), .pair .bit_and (.ref 4) (.imm 1), .pair .ushr (.ref 0) (.imm 40), .pair .bit_and (.ref 6) (.imm 65535), .pair .bit_xor (.ref 1) (.ref 2), .pair .eq (.ref 5) (.imm 1), .pair .bit_and (.ref 3) (.imm 65535), .pair .eq (.ref 7) (.ref 10), .pair .eq (.ref 8) (.imm 0), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 11) (.ref 13) (.imm 0), .sel (.ref 9) (.ref 14) (.imm 0)]
def machineProc4032 : Proc Load := ⟨4, native4032, (.ldr 15), 144⟩
def vmProc4032 : Proc Arg := ⟨4, source4032, (.ref 15), 144⟩
theorem checked4032 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native4032 (.ldr 15) =
      (vm calls (.ref 15) source4032 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native4032 (.ldr 15)
    source4032 (.ref 15) rfl rfl
#print axioms checked4032

def native4300 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 24 []), .pair .bit_and (.ldr 8) (.wide 65535 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .eq (.ldr 9) (.wide 65535 []), .pair .bit_and (.ldr 2) (.wide 65535 []), .pair .eq (.ldr 9) (.ldr 12), .sel (.ldr 11) (.wide 1 []) (.ldr 13), .pair .bit_and (.ldr 5) (.ldr 10), .pair .eq (.ldr 15) (.ldr 10), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .eq (.ldr 7) (.ldr 17), .sel (.ldr 16) (.wide 1 []) (.wide 0 []), .sel (.ldr 14) (.ldr 19) (.wide 0 []), .sel (.ldr 18) (.ldr 20) (.wide 0 [])]
def source4300 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 6) (.imm 255), .pair .ushr (.ref 0) (.imm 24), .pair .bit_and (.ref 8) (.imm 65535), .pair .bit_and (.ref 3) (.imm 65535), .pair .eq (.ref 9) (.imm 65535), .pair .bit_and (.ref 2) (.imm 65535), .pair .eq (.ref 9) (.ref 12), .sel (.ref 11) (.imm 1) (.ref 13), .pair .bit_and (.ref 5) (.ref 10), .pair .eq (.ref 15) (.ref 10), .pair .bit_and (.ref 1) (.imm 255), .pair .eq (.ref 7) (.ref 17), .sel (.ref 16) (.imm 1) (.imm 0), .sel (.ref 14) (.ref 19) (.imm 0), .sel (.ref 18) (.ref 20) (.imm 0)]
def machineProc4300 : Proc Load := ⟨4, native4300, (.ldr 21), 192⟩
def vmProc4300 : Proc Arg := ⟨4, source4300, (.ref 21), 192⟩
theorem checked4300 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native4300 (.ldr 21) =
      (vm calls (.ref 21) source4300 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native4300 (.ldr 21)
    source4300 (.ref 21) rfl rfl
#print axioms checked4300

def native4676 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 24 []), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .bit_and (.ldr 1) (.wide 65535 []), .pair .bit_and (.ldr 4) (.ldr 7), .pair .eq (.ldr 6) (.wide 65535 []), .pair .bit_and (.ldr 2) (.wide 65535 []), .sel (.ldr 9) (.ldr 10) (.ldr 6), .pair .bit_and (.ldr 0) (.wide 0 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 8) (.wide 65535 []), .pair .shl (.ldr 13) (.wide 0 []), .pair .bit_or (.ldr 12) (.ldr 14), .pair .bit_and (.ldr 15) (.wide 65535 [⟨1, 255⟩, ⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 11) (.wide 65535 []), .pair .shl (.ldr 17) (.wide 24 []), .pair .bit_or (.ldr 16) (.ldr 18)]
def source4676 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 3) (.imm 65535), .pair .ushr (.ref 0) (.imm 24), .pair .bit_and (.ref 5) (.imm 65535), .pair .bit_and (.ref 1) (.imm 65535), .pair .bit_and (.ref 4) (.ref 7), .pair .eq (.ref 6) (.imm 65535), .pair .bit_and (.ref 2) (.imm 65535), .sel (.ref 9) (.ref 10) (.ref 6), .pair .bit_and (.ref 0) (.imm 18446744073709486080), .pair .bit_and (.ref 8) (.imm 65535), .pair .shl (.ref 13) (.imm 0), .pair .bit_or (.ref 12) (.ref 14), .pair .bit_and (.ref 15) (.imm 18446742974214701055), .pair .bit_and (.ref 11) (.imm 65535), .pair .shl (.ref 17) (.imm 24), .pair .bit_or (.ref 16) (.ref 18)]
def machineProc4676 : Proc Load := ⟨3, native4676, (.ldr 19), 176⟩
def vmProc4676 : Proc Arg := ⟨3, source4676, (.ref 19), 176⟩
theorem checked4676 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native4676 (.ldr 19) =
      (vm calls (.ref 19) source4676 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native4676 (.ldr 19)
    source4676 (.ref 19) rfl rfl
#print axioms checked4676

def native5020 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 24 []), .pair .bit_and (.ldr 5) (.wide 255 []), .pair .eq (.ldr 4) (.wide 43518 []), .pair .eq (.ldr 6) (.wide 127 []), .pair .eq (.ldr 6) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.ldr 9), .sel (.ldr 10) (.wide 0 []) (.ldr 2), .sel (.ldr 7) (.wide 0 []) (.ldr 11), .pair .eq (.ldr 1) (.wide 0 []), .sel (.ldr 13) (.wide 1 []) (.ldr 12)]
def source5020 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 3) (.imm 65535), .pair .ushr (.ref 0) (.imm 24), .pair .bit_and (.ref 5) (.imm 255), .pair .eq (.ref 4) (.imm 43518), .pair .eq (.ref 6) (.imm 127), .pair .eq (.ref 6) (.imm 0), .sel (.ref 8) (.imm 1) (.ref 9), .sel (.ref 10) (.imm 0) (.ref 2), .sel (.ref 7) (.imm 0) (.ref 11), .pair .eq (.ref 1) (.imm 0), .sel (.ref 13) (.imm 1) (.ref 12)]
def machineProc5020 : Proc Load := ⟨3, native5020, (.ldr 14), 128⟩
def vmProc5020 : Proc Arg := ⟨3, source5020, (.ref 14), 128⟩
theorem checked5020 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native5020 (.ldr 14) =
      (vm calls (.ref 14) source5020 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native5020 (.ldr 14)
    source5020 (.ref 14) rfl rfl
#print axioms checked5020

def native5296 : List (Row Load) := [.pair .bit_and (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 4) (.wide 511 []), .pair .ushr (.ldr 0) (.wide 24 []), .pair .bit_and (.ldr 6) (.wide 255 []), .call 12860 [(.ldr 7), (.ldr 2), (.wide 0 [])], .pair .bit_and (.ldr 3) (.wide 65535 []), .call 3624 [(.ldr 5), (.wide 9 []), (.ldr 8), (.ldr 9)]]
def source5296 : List (Row Arg) := [.pair .bit_and (.ref 0) (.ref 1), .pair .bit_and (.ref 4) (.imm 511), .pair .ushr (.ref 0) (.imm 24), .pair .bit_and (.ref 6) (.imm 255), .call 12860 [(.ref 7), (.ref 2), (.imm 0)], .pair .bit_and (.ref 3) (.imm 65535), .call 3624 [(.ref 5), (.imm 9), (.ref 8), (.ref 9)]]
def machineProc5296 : Proc Load := ⟨4, native5296, (.ldr 10), 96⟩
def vmProc5296 : Proc Arg := ⟨4, source5296, (.ref 10), 96⟩
theorem checked5296 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native5296 (.ldr 10) =
      (vm calls (.ref 10) source5296 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native5296 (.ldr 10)
    source5296 (.ref 10) rfl rfl
#print axioms checked5296

def native5468 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65023⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 2) (.wide 57 []), .pair .bit_or (.ldr 1) (.ldr 3)]
def source5468 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 18302628885633695743), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 2) (.imm 57), .pair .bit_or (.ref 1) (.ref 3)]
def machineProc5468 : Proc Load := ⟨1, native5468, (.ldr 4), 48⟩
def vmProc5468 : Proc Arg := ⟨1, source5468, (.ref 4), 48⟩
theorem checked5468 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native5468 (.ldr 4) =
      (vm calls (.ref 4) source5468 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native5468 (.ldr 4)
    source5468 (.ref 4) rfl rfl
#print axioms checked5468

def native5572 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 57 []), .pair .bit_and (.ldr 3) (.wide 1 []), .pair .eq (.ldr 4) (.wide 0 []), .pair .eq (.ldr 2) (.wide 0 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 1) (.wide 2 []), .sel (.ldr 9) (.wide 1 []) (.ldr 10), .pair .ushr (.ldr 0) (.wide 24 []), .pair .bit_and (.ldr 12) (.wide 65535 []), .pair .eq (.ldr 13) (.ldr 1), .sel (.ldr 14) (.wide 1 []) (.wide 0 []), .sel (.ldr 11) (.ldr 15) (.wide 0 []), .sel (.ldr 8) (.ldr 16) (.wide 0 []), .sel (.ldr 5) (.ldr 7) (.ldr 17)]
def source5572 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 57), .pair .bit_and (.ref 3) (.imm 1), .pair .eq (.ref 4) (.imm 0), .pair .eq (.ref 2) (.imm 0), .sel (.ref 6) (.imm 1) (.imm 0), .pair .eq (.ref 2) (.imm 1), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 1) (.imm 2), .sel (.ref 9) (.imm 1) (.ref 10), .pair .ushr (.ref 0) (.imm 24), .pair .bit_and (.ref 12) (.imm 65535), .pair .eq (.ref 13) (.ref 1), .sel (.ref 14) (.imm 1) (.imm 0), .sel (.ref 11) (.ref 15) (.imm 0), .sel (.ref 8) (.ref 16) (.imm 0), .sel (.ref 5) (.ref 7) (.ref 17)]
def machineProc5572 : Proc Load := ⟨3, native5572, (.ldr 18), 160⟩
def vmProc5572 : Proc Arg := ⟨3, source5572, (.ref 18), 160⟩
theorem checked5572 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native5572 (.ldr 18) =
      (vm calls (.ref 18) source5572 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native5572 (.ldr 18)
    source5572 (.ref 18) rfl rfl
#print axioms checked5572

def native5936 : List (Row Load) := [.pair .eq (.ldr 3) (.wide 42 []), .pair .wsub (.ldr 1) (.wide 1 []), .pair .ge (.ldr 0) (.ldr 5), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .pair .eq (.ldr 3) (.wide 47 []), .pair .ge (.ldr 0) (.ldr 1), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .pair .eq (.ldr 0) (.ldr 1), .pair .eq (.ldr 2) (.ldr 1), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 11) (.ldr 13) (.wide 0 []), .sel (.ldr 8) (.ldr 10) (.ldr 14), .sel (.ldr 4) (.ldr 7) (.ldr 15)]
def source5936 : List (Row Arg) := [.pair .eq (.ref 3) (.imm 42), .pair .wsub (.ref 1) (.imm 1), .pair .ge (.ref 0) (.ref 5), .sel (.ref 6) (.imm 1) (.imm 0), .pair .eq (.ref 3) (.imm 47), .pair .ge (.ref 0) (.ref 1), .sel (.ref 9) (.imm 1) (.imm 0), .pair .eq (.ref 0) (.ref 1), .pair .eq (.ref 2) (.ref 1), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 11) (.ref 13) (.imm 0), .sel (.ref 8) (.ref 10) (.ref 14), .sel (.ref 4) (.ref 7) (.ref 15)]
def machineProc5936 : Proc Load := ⟨4, native5936, (.ldr 16), 144⟩
def vmProc5936 : Proc Arg := ⟨4, source5936, (.ref 16), 144⟩
theorem checked5936 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native5936 (.ldr 16) =
      (vm calls (.ref 16) source5936 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native5936 (.ldr 16)
    source5936 (.ref 16) rfl rfl
#print axioms checked5936

def native6256 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 1) (.wide 0 []), .pair .lt (.ldr 1) (.ldr 0), .sel (.ldr 4) (.ldr 1) (.ldr 0), .sel (.ldr 3) (.ldr 0) (.ldr 5), .sel (.ldr 2) (.ldr 1) (.ldr 6)]
def source6256 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 1) (.imm 0), .pair .lt (.ref 1) (.ref 0), .sel (.ref 4) (.ref 1) (.ref 0), .sel (.ref 3) (.ref 0) (.ref 5), .sel (.ref 2) (.ref 1) (.ref 6)]
def machineProc6256 : Proc Load := ⟨2, native6256, (.ldr 7), 80⟩
def vmProc6256 : Proc Arg := ⟨2, source6256, (.ref 7), 80⟩
theorem checked6256 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native6256 (.ldr 7) =
      (vm calls (.ref 7) source6256 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native6256 (.ldr 7)
    source6256 (.ref 7) rfl rfl
#print axioms checked6256

def native6420 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .lt (.ldr 1) (.ldr 0), .sel (.ldr 3) (.wide 1 []) (.wide 0 []), .sel (.ldr 2) (.wide 1 []) (.ldr 4)]
def source6420 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .lt (.ref 1) (.ref 0), .sel (.ref 3) (.imm 1) (.imm 0), .sel (.ref 2) (.imm 1) (.ref 4)]
def machineProc6420 : Proc Load := ⟨2, native6420, (.ldr 5), 64⟩
def vmProc6420 : Proc Arg := ⟨2, source6420, (.ref 5), 64⟩
theorem checked6420 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native6420 (.ldr 5) =
      (vm calls (.ref 5) source6420 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native6420 (.ldr 5)
    source6420 (.ref 5) rfl rfl
#print axioms checked6420

def native6540 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 1 []), .pair .lt (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 32767⟩]), .pair .wadd (.ldr 0) (.wide 1 []), .sel (.ldr 2) (.ldr 3) (.wide 0 []), .sel (.ldr 1) (.ldr 4) (.wide 0 [])]
def source6540 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 1), .pair .lt (.ref 0) (.imm 9223372036854775807), .pair .wadd (.ref 0) (.imm 1), .sel (.ref 2) (.ref 3) (.imm 0), .sel (.ref 1) (.ref 4) (.imm 0)]
def machineProc6540 : Proc Load := ⟨1, native6540, (.ldr 5), 64⟩
def vmProc6540 : Proc Arg := ⟨1, source6540, (.ref 5), 64⟩
theorem checked6540 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native6540 (.ldr 5) =
      (vm calls (.ref 5) source6540 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native6540 (.ldr 5)
    source6540 (.ref 5) rfl rfl
#print axioms checked6540

def native6684 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 20 []), .pair .le (.ldr 0) (.wide 95 []), .sel (.ldr 2) (.ldr 3) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 1 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .eq (.ldr 6) (.wide 1 []), .pair .eq (.ldr 0) (.wide 43 []), .pair .ushr (.ldr 1) (.wide 2 []), .pair .bit_and (.ldr 9) (.wide 1 []), .pair .eq (.ldr 10) (.wide 1 []), .sel (.ldr 8) (.ldr 11) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 13) (.wide 1 []), .pair .eq (.ldr 14) (.wide 1 []), .sel (.ldr 12) (.wide 0 []) (.wide 1 []), .sel (.ldr 7) (.wide 0 []) (.ldr 16), .sel (.ldr 4) (.ldr 17) (.wide 0 []), .sel (.ldr 15) (.ldr 18) (.wide 0 [])]
def source6684 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 20), .pair .le (.ref 0) (.imm 95), .sel (.ref 2) (.ref 3) (.imm 0), .pair .ushr (.ref 1) (.imm 1), .pair .bit_and (.ref 5) (.imm 1), .pair .eq (.ref 6) (.imm 1), .pair .eq (.ref 0) (.imm 43), .pair .ushr (.ref 1) (.imm 2), .pair .bit_and (.ref 9) (.imm 1), .pair .eq (.ref 10) (.imm 1), .sel (.ref 8) (.ref 11) (.imm 0), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 13) (.imm 1), .pair .eq (.ref 14) (.imm 1), .sel (.ref 12) (.imm 0) (.imm 1), .sel (.ref 7) (.imm 0) (.ref 16), .sel (.ref 4) (.ref 17) (.imm 0), .sel (.ref 15) (.ref 18) (.imm 0)]
def machineProc6684 : Proc Load := ⟨2, native6684, (.ldr 19), 176⟩
def vmProc6684 : Proc Arg := ⟨2, source6684, (.ref 19), 176⟩
theorem checked6684 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native6684 (.ldr 19) =
      (vm calls (.ref 19) source6684 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native6684 (.ldr 19)
    source6684 (.ref 19) rfl rfl
#print axioms checked6684

def native7076 : List (Row Load) := [.pair .lt (.ldr 1) (.wide 0 []), .pair .gt (.ldr 1) (.wide 16960 [⟨1, 15⟩]), .sel (.ldr 5) (.wide 16960 [⟨1, 15⟩]) (.ldr 1), .sel (.ldr 4) (.wide 0 []) (.ldr 6), .pair .bit_and (.ldr 2) (.wide 31 []), .pair .ushr (.ldr 7) (.ldr 8), .pair .wadd (.ldr 0) (.ldr 9), .pair .lt (.ldr 3) (.ldr 10), .sel (.ldr 11) (.ldr 3) (.ldr 10)]
def source7076 : List (Row Arg) := [.pair .lt (.ref 1) (.imm 0), .pair .gt (.ref 1) (.imm 1000000), .sel (.ref 5) (.imm 1000000) (.ref 1), .sel (.ref 4) (.imm 0) (.ref 6), .pair .bit_and (.ref 2) (.imm 31), .pair .ushr (.ref 7) (.ref 8), .pair .wadd (.ref 0) (.ref 9), .pair .lt (.ref 3) (.ref 10), .sel (.ref 11) (.ref 3) (.ref 10)]
def machineProc7076 : Proc Load := ⟨4, native7076, (.ldr 12), 112⟩
def vmProc7076 : Proc Arg := ⟨4, source7076, (.ref 12), 112⟩
theorem checked7076 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native7076 (.ldr 12) =
      (vm calls (.ref 12) source7076 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native7076 (.ldr 12)
    source7076 (.ref 12) rfl rfl
#print axioms checked7076

def native7304 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .bit_and (.ldr 1) (.wide 15 []), .pair .shl (.ldr 2) (.wide 16 []), .pair .bit_or (.ldr 2) (.ldr 4), .pair .ushr (.ldr 5) (.ldr 3), .pair .wsub (.wide 0 []) (.ldr 6), .pair .bit_and (.ldr 6) (.ldr 7), .pair .shl (.ldr 8) (.ldr 3), .pair .ushr (.ldr 9) (.wide 16 []), .pair .bit_or (.ldr 9) (.ldr 10), .pair .bit_and (.ldr 11) (.wide 65535 [])]
def source7304 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .bit_and (.ref 1) (.imm 15), .pair .shl (.ref 2) (.imm 16), .pair .bit_or (.ref 2) (.ref 4), .pair .ushr (.ref 5) (.ref 3), .pair .wsub (.imm 0) (.ref 6), .pair .bit_and (.ref 6) (.ref 7), .pair .shl (.ref 8) (.ref 3), .pair .ushr (.ref 9) (.imm 16), .pair .bit_or (.ref 9) (.ref 10), .pair .bit_and (.ref 11) (.imm 65535)]
def machineProc7304 : Proc Load := ⟨2, native7304, (.ldr 12), 112⟩
def vmProc7304 : Proc Arg := ⟨2, source7304, (.ref 12), 112⟩
theorem checked7304 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native7304 (.ldr 12) =
      (vm calls (.ref 12) source7304 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native7304 (.ldr 12)
    source7304 (.ref 12) rfl rfl
#print axioms checked7304

def native7512 : List (Row Load) := [.pair .wadd (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 1) (.wide 15 [])]
def source7512 : List (Row Arg) := [.pair .wadd (.ref 0) (.imm 1), .pair .bit_and (.ref 1) (.imm 15)]
def machineProc7512 : Proc Load := ⟨1, native7512, (.ldr 2), 32⟩
def vmProc7512 : Proc Arg := ⟨1, source7512, (.ref 2), 32⟩
theorem checked7512 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native7512 (.ldr 2) =
      (vm calls (.ref 2) source7512 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native7512 (.ldr 2)
    source7512 (.ref 2) rfl rfl
#print axioms checked7512

def native7572 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 1000 []), .pair .ge (.ldr 0) (.wide 2 []), .sel (.ldr 2) (.wide 250 []) (.wide 0 []), .sel (.ldr 1) (.wide 1000 []) (.ldr 3)]
def source7572 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 1000), .pair .ge (.ref 0) (.imm 2), .sel (.ref 2) (.imm 250) (.imm 0), .sel (.ref 1) (.imm 1000) (.ref 3)]
def machineProc7572 : Proc Load := ⟨1, native7572, (.ldr 4), 48⟩
def vmProc7572 : Proc Arg := ⟨1, source7572, (.ref 4), 48⟩
theorem checked7572 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native7572 (.ldr 4) =
      (vm calls (.ref 4) source7572 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native7572 (.ldr 4)
    source7572 (.ref 4) rfl rfl
#print axioms checked7572

def native7688 : List (Row Load) := [.pair .wadd (.ldr 0) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .pair .ge (.ldr 3) (.ldr 1), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 4) (.ldr 6) (.wide 0 [])]
def source7688 : List (Row Arg) := [.pair .wadd (.ref 0) (.imm 1), .pair .eq (.ref 2) (.imm 1), .pair .ge (.ref 3) (.ref 1), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 4) (.ref 6) (.imm 0)]
def machineProc7688 : Proc Load := ⟨3, native7688, (.ldr 7), 80⟩
def vmProc7688 : Proc Arg := ⟨3, source7688, (.ref 7), 80⟩
theorem checked7688 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native7688 (.ldr 7) =
      (vm calls (.ref 7) source7688 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native7688 (.ldr 7)
    source7688 (.ref 7) rfl rfl
#print axioms checked7688

def native7828 : List (Row Load) := [.pair .wadd (.ldr 0) (.ldr 1), .pair .ushr (.ldr 3) (.wide 16 []), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .ushr (.ldr 3) (.wide 0 []), .pair .bit_and (.ldr 7) (.wide 65535 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 4) (.ldr 2), .sel (.ldr 9) (.ldr 10) (.wide 0 []), .pair .le (.ldr 6) (.ldr 8), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 11) (.ldr 13) (.wide 0 [])]
def source7828 : List (Row Arg) := [.pair .wadd (.ref 0) (.ref 1), .pair .ushr (.ref 3) (.imm 16), .pair .bit_and (.ref 5) (.imm 65535), .pair .ushr (.ref 3) (.imm 0), .pair .bit_and (.ref 7) (.imm 65535), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 4) (.ref 2), .sel (.ref 9) (.ref 10) (.imm 0), .pair .le (.ref 6) (.ref 8), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 11) (.ref 13) (.imm 0)]
def machineProc7828 : Proc Load := ⟨4, native7828, (.ldr 14), 128⟩
def vmProc7828 : Proc Arg := ⟨4, source7828, (.ref 14), 128⟩
theorem checked7828 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native7828 (.ldr 14) =
      (vm calls (.ref 14) source7828 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native7828 (.ldr 14)
    source7828 (.ref 14) rfl rfl
#print axioms checked7828

def native8080 : List (Row Load) := [.pair .wadd (.ldr 0) (.wide 1 []), .pair .le (.ldr 3) (.ldr 1), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 5) (.wide 2 []) (.wide 3 []), .sel (.ldr 4) (.wide 1 []) (.ldr 6)]
def source8080 : List (Row Arg) := [.pair .wadd (.ref 0) (.imm 1), .pair .le (.ref 3) (.ref 1), .pair .eq (.ref 2) (.imm 1), .sel (.ref 5) (.imm 2) (.imm 3), .sel (.ref 4) (.imm 1) (.ref 6)]
def machineProc8080 : Proc Load := ⟨3, native8080, (.ldr 7), 80⟩
def vmProc8080 : Proc Arg := ⟨3, source8080, (.ref 7), 80⟩
theorem checked8080 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native8080 (.ldr 7) =
      (vm calls (.ref 7) source8080 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native8080 (.ldr 7)
    source8080 (.ref 7) rfl rfl
#print axioms checked8080

def native8220 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 0 []), .pair .gt (.ldr 0) (.wide 5 []), .sel (.ldr 2) (.wide 5 []) (.ldr 0), .sel (.ldr 1) (.wide 0 []) (.ldr 3), .pair .shl (.wide 100 []) (.ldr 4)]
def source8220 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 0), .pair .gt (.ref 0) (.imm 5), .sel (.ref 2) (.imm 5) (.ref 0), .sel (.ref 1) (.imm 0) (.ref 3), .pair .shl (.imm 100) (.ref 4)]
def machineProc8220 : Proc Load := ⟨1, native8220, (.ldr 5), 64⟩
def vmProc8220 : Proc Arg := ⟨1, source8220, (.ref 5), 64⟩
theorem checked8220 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native8220 (.ldr 5) =
      (vm calls (.ref 5) source8220 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native8220 (.ldr 5)
    source8220 (.ref 5) rfl rfl
#print axioms checked8220

def native8352 : List (Row Load) := [.pair .wsub (.ldr 0) (.ldr 1), .pair .eq (.ldr 3) (.wide 1 []), .pair .gt (.ldr 2) (.wide 0 []), .pair .ge (.ldr 4) (.ldr 2), .sel (.ldr 7) (.wide 1 []) (.wide 0 []), .sel (.ldr 6) (.ldr 8) (.wide 0 []), .sel (.ldr 5) (.ldr 9) (.wide 0 [])]
def source8352 : List (Row Arg) := [.pair .wsub (.ref 0) (.ref 1), .pair .eq (.ref 3) (.imm 1), .pair .gt (.ref 2) (.imm 0), .pair .ge (.ref 4) (.ref 2), .sel (.ref 7) (.imm 1) (.imm 0), .sel (.ref 6) (.ref 8) (.imm 0), .sel (.ref 5) (.ref 9) (.imm 0)]
def machineProc8352 : Proc Load := ⟨4, native8352, (.ldr 10), 96⟩
def vmProc8352 : Proc Arg := ⟨4, source8352, (.ref 10), 96⟩
theorem checked8352 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native8352 (.ldr 10) =
      (vm calls (.ref 10) source8352 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native8352 (.ldr 10)
    source8352 (.ref 10) rfl rfl
#print axioms checked8352

def native8540 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 1) (.wide 15 []), .pair .ushr (.ldr 0) (.wide 20 []), .pair .bit_and (.ldr 3) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 21 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .eq (.ldr 6) (.wide 1 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .gt (.ldr 2) (.wide 0 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.ldr 10), .sel (.ldr 7) (.ldr 11) (.wide 0 [])]
def source8540 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 1) (.imm 15), .pair .ushr (.ref 0) (.imm 20), .pair .bit_and (.ref 3) (.imm 1), .pair .ushr (.ref 0) (.imm 21), .pair .bit_and (.ref 5) (.imm 1), .pair .eq (.ref 6) (.imm 1), .pair .eq (.ref 4) (.imm 1), .pair .gt (.ref 2) (.imm 0), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.imm 1) (.ref 10), .sel (.ref 7) (.ref 11) (.imm 0)]
def machineProc8540 : Proc Load := ⟨1, native8540, (.ldr 12), 112⟩
def vmProc8540 : Proc Arg := ⟨1, source8540, (.ref 12), 112⟩
theorem checked8540 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native8540 (.ldr 12) =
      (vm calls (.ref 12) source8540 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native8540 (.ldr 12)
    source8540 (.ref 12) rfl rfl
#print axioms checked8540

def native8796 : List (Row Load) := [.call 8540 [(.ldr 0)], .call 8540 [(.ldr 1)], .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 65535 []), .pair .gt (.ldr 7) (.ldr 5), .pair .eq (.ldr 2) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 8) (.wide 2 []) (.wide 1 []), .sel (.ldr 10) (.ldr 11) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 13) (.wide 2 []) (.wide 0 []), .sel (.ldr 9) (.ldr 12) (.ldr 14)]
def source8796 : List (Row Arg) := [.call 8540 [(.ref 0)], .call 8540 [(.ref 1)], .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 6) (.imm 65535), .pair .gt (.ref 7) (.ref 5), .pair .eq (.ref 2) (.imm 1), .pair .eq (.ref 3) (.imm 1), .sel (.ref 8) (.imm 2) (.imm 1), .sel (.ref 10) (.ref 11) (.imm 1), .pair .eq (.ref 3) (.imm 1), .sel (.ref 13) (.imm 2) (.imm 0), .sel (.ref 9) (.ref 12) (.ref 14)]
def machineProc8796 : Proc Load := ⟨2, native8796, (.ldr 15), 144⟩
def vmProc8796 : Proc Arg := ⟨2, source8796, (.ref 15), 144⟩
theorem checked8796 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native8796 (.ldr 15) =
      (vm calls (.ref 15) source8796 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native8796 (.ldr 15)
    source8796 (.ref 15) rfl rfl
#print axioms checked8796

def native9100 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 2) (.wide 15 []), .pair .ushr (.ldr 0) (.wide 20 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .gt (.ldr 3) (.wide 0 []), .pair .wsub (.ldr 3) (.wide 1 []), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65520⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 8) (.wide 15 []), .pair .shl (.ldr 11) (.wide 16 []), .pair .bit_or (.ldr 10) (.ldr 12), .sel (.ldr 9) (.ldr 0) (.ldr 13), .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65519⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 16) (.wide 20 []), .pair .bit_or (.ldr 15) (.ldr 17), .pair .bit_and (.ldr 18) (.wide 65535 [⟨1, 65520⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 0 []) (.wide 15 []), .pair .shl (.ldr 20) (.wide 16 []), .pair .bit_or (.ldr 19) (.ldr 21), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 23) (.ldr 22) (.ldr 14)]
def source9100 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 2) (.imm 15), .pair .ushr (.ref 0) (.imm 20), .pair .bit_and (.ref 4) (.imm 1), .pair .gt (.ref 3) (.imm 0), .pair .wsub (.ref 3) (.imm 1), .sel (.ref 6) (.ref 7) (.imm 0), .pair .eq (.ref 5) (.imm 1), .pair .bit_and (.ref 0) (.imm 18446744073708568575), .pair .bit_and (.ref 8) (.imm 15), .pair .shl (.ref 11) (.imm 16), .pair .bit_or (.ref 10) (.ref 12), .sel (.ref 9) (.ref 0) (.ref 13), .pair .bit_and (.ref 0) (.imm 18446744073708503039), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 16) (.imm 20), .pair .bit_or (.ref 15) (.ref 17), .pair .bit_and (.ref 18) (.imm 18446744073708568575), .pair .bit_and (.imm 0) (.imm 15), .pair .shl (.ref 20) (.imm 16), .pair .bit_or (.ref 19) (.ref 21), .pair .eq (.ref 1) (.imm 1), .sel (.ref 23) (.ref 22) (.ref 14)]
def machineProc9100 : Proc Load := ⟨2, native9100, (.ldr 24), 208⟩
def vmProc9100 : Proc Arg := ⟨2, source9100, (.ref 24), 208⟩
theorem checked9100 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native9100 (.ldr 24) =
      (vm calls (.ref 24) source9100 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native9100 (.ldr 24)
    source9100 (.ref 24) rfl rfl
#print axioms checked9100

def native9572 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 64 []), .pair .eq (.ldr 0) (.wide 21 []), .pair .eq (.ldr 1) (.wide 128 []), .sel (.ldr 4) (.wide 1 []) (.wide 2 []), .sel (.ldr 3) (.ldr 5) (.wide 2 []), .sel (.ldr 2) (.wide 3 []) (.ldr 6)]
def source9572 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 64), .pair .eq (.ref 0) (.imm 21), .pair .eq (.ref 1) (.imm 128), .sel (.ref 4) (.imm 1) (.imm 2), .sel (.ref 3) (.ref 5) (.imm 2), .sel (.ref 2) (.imm 3) (.ref 6)]
def machineProc9572 : Proc Load := ⟨2, native9572, (.ldr 7), 80⟩
def vmProc9572 : Proc Arg := ⟨2, source9572, (.ref 7), 80⟩
theorem checked9572 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native9572 (.ldr 7) =
      (vm calls (.ref 7) source9572 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native9572 (.ldr 7)
    source9572 (.ref 7) rfl rfl
#print axioms checked9572

def native9736 : List (Row Load) := [.pair .gt (.ldr 0) (.wide 0 []), .pair .eq (.ldr 2) (.wide 0 []), .pair .gt (.ldr 3) (.wide 0 []), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 7) (.wide 1 []) (.wide 2 []), .sel (.ldr 6) (.ldr 8) (.wide 3 []), .sel (.ldr 5) (.ldr 9) (.wide 3 []), .sel (.ldr 4) (.wide 0 []) (.ldr 10)]
def source9736 : List (Row Arg) := [.pair .gt (.ref 0) (.imm 0), .pair .eq (.ref 2) (.imm 0), .pair .gt (.ref 3) (.imm 0), .pair .eq (.ref 1) (.imm 1), .sel (.ref 7) (.imm 1) (.imm 2), .sel (.ref 6) (.ref 8) (.imm 3), .sel (.ref 5) (.ref 9) (.imm 3), .sel (.ref 4) (.imm 0) (.ref 10)]
def machineProc9736 : Proc Load := ⟨4, native9736, (.ldr 11), 112⟩
def vmProc9736 : Proc Arg := ⟨4, source9736, (.ref 11), 112⟩
theorem checked9736 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native9736 (.ldr 11) =
      (vm calls (.ref 11) source9736 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native9736 (.ldr 11)
    source9736 (.ref 11) rfl rfl
#print axioms checked9736

def native9952 : List (Row Load) := [.pair .wsub (.ldr 0) (.ldr 2), .pair .ge (.ldr 1) (.wide 0 []), .pair .ge (.ldr 0) (.ldr 2), .pair .le (.ldr 4) (.ldr 3), .pair .wsub (.ldr 3) (.ldr 4), .pair .le (.ldr 1) (.ldr 8), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 7) (.ldr 10) (.wide 0 []), .sel (.ldr 6) (.ldr 11) (.wide 0 []), .sel (.ldr 5) (.ldr 12) (.wide 0 [])]
def source9952 : List (Row Arg) := [.pair .wsub (.ref 0) (.ref 2), .pair .ge (.ref 1) (.imm 0), .pair .ge (.ref 0) (.ref 2), .pair .le (.ref 4) (.ref 3), .pair .wsub (.ref 3) (.ref 4), .pair .le (.ref 1) (.ref 8), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 7) (.ref 10) (.imm 0), .sel (.ref 6) (.ref 11) (.imm 0), .sel (.ref 5) (.ref 12) (.imm 0)]
def machineProc9952 : Proc Load := ⟨4, native9952, (.ldr 13), 128⟩
def vmProc9952 : Proc Arg := ⟨4, source9952, (.ref 13), 128⟩
theorem checked9952 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native9952 (.ldr 13) =
      (vm calls (.ref 13) source9952 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native9952 (.ldr 13)
    source9952 (.ref 13) rfl rfl
#print axioms checked9952

def native10200 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 16384 []), .pair .lt (.ldr 0) (.wide 49152 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .wsub (.wide 49152 []) (.ldr 0), .pair .wmul (.ldr 5) (.wide 4096 []), .pair .le (.ldr 1) (.ldr 6), .pair .wmul (.ldr 0) (.wide 8 []), .sel (.ldr 7) (.ldr 8) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .sel (.ldr 4) (.ldr 9) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .sel (.ldr 3) (.ldr 10) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .sel (.ldr 2) (.ldr 11) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩])]
def source10200 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 16384), .pair .lt (.ref 0) (.imm 49152), .pair .ge (.ref 1) (.imm 0), .pair .wsub (.imm 49152) (.ref 0), .pair .wmul (.ref 5) (.imm 4096), .pair .le (.ref 1) (.ref 6), .pair .wmul (.ref 0) (.imm 8), .sel (.ref 7) (.ref 8) (.imm 18446744073709551615), .sel (.ref 4) (.ref 9) (.imm 18446744073709551615), .sel (.ref 3) (.ref 10) (.imm 18446744073709551615), .sel (.ref 2) (.ref 11) (.imm 18446744073709551615)]
def machineProc10200 : Proc Load := ⟨2, native10200, (.ldr 12), 112⟩
def vmProc10200 : Proc Arg := ⟨2, source10200, (.ref 12), 112⟩
theorem checked10200 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native10200 (.ldr 12) =
      (vm calls (.ref 12) source10200 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native10200 (.ldr 12)
    source10200 (.ref 12) rfl rfl
#print axioms checked10200

def native10504 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 0 [⟨1, 1⟩]), .pair .lt (.ldr 0) (.wide 4096 [⟨1, 1⟩]), .pair .gt (.ldr 1) (.wide 0 []), .pair .le (.ldr 2) (.wide 0 [⟨1, 256⟩]), .pair .wsub (.ldr 0) (.wide 0 [⟨1, 1⟩]), .pair .wmul (.ldr 7) (.wide 4096 []), .pair .wsub (.ldr 2) (.ldr 8), .pair .le (.ldr 1) (.ldr 9), .pair .wsub (.ldr 0) (.wide 0 [⟨1, 1⟩]), .pair .wmul (.ldr 11) (.wide 4096 []), .sel (.ldr 10) (.ldr 12) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .sel (.ldr 6) (.ldr 13) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .sel (.ldr 5) (.ldr 14) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .sel (.ldr 4) (.ldr 15) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .sel (.ldr 3) (.ldr 16) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩])]
def source10504 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 65536), .pair .lt (.ref 0) (.imm 69632), .pair .gt (.ref 1) (.imm 0), .pair .le (.ref 2) (.imm 16777216), .pair .wsub (.ref 0) (.imm 65536), .pair .wmul (.ref 7) (.imm 4096), .pair .wsub (.ref 2) (.ref 8), .pair .le (.ref 1) (.ref 9), .pair .wsub (.ref 0) (.imm 65536), .pair .wmul (.ref 11) (.imm 4096), .sel (.ref 10) (.ref 12) (.imm 18446744073709551615), .sel (.ref 6) (.ref 13) (.imm 18446744073709551615), .sel (.ref 5) (.ref 14) (.imm 18446744073709551615), .sel (.ref 4) (.ref 15) (.imm 18446744073709551615), .sel (.ref 3) (.ref 16) (.imm 18446744073709551615)]
def machineProc10504 : Proc Load := ⟨3, native10504, (.ldr 17), 160⟩
def vmProc10504 : Proc Arg := ⟨3, source10504, (.ref 17), 160⟩
theorem checked10504 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native10504 (.ldr 17) =
      (vm calls (.ref 17) source10504 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native10504 (.ldr 17)
    source10504 (.ref 17) rfl rfl
#print axioms checked10504

def native10920 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .gt (.ldr 0) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .wadd (.wide 16 []) (.ldr 5), .pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 0) (.wide 1 []), .sel (.ldr 8) (.wide 2 []) (.wide 1 []), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .wadd (.wide 16 []) (.ldr 10), .sel (.ldr 7) (.ldr 9) (.ldr 11), .sel (.ldr 3) (.ldr 6) (.ldr 12), .sel (.ldr 2) (.wide 0 []) (.ldr 13)]
def source10920 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .gt (.ref 0) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 4) (.imm 255), .pair .wadd (.imm 16) (.ref 5), .pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 0) (.imm 1), .sel (.ref 8) (.imm 2) (.imm 1), .pair .bit_and (.ref 1) (.imm 255), .pair .wadd (.imm 16) (.ref 10), .sel (.ref 7) (.ref 9) (.ref 11), .sel (.ref 3) (.ref 6) (.ref 12), .sel (.ref 2) (.imm 0) (.ref 13)]
def machineProc10920 : Proc Load := ⟨2, native10920, (.ldr 14), 128⟩
def vmProc10920 : Proc Arg := ⟨2, source10920, (.ref 14), 128⟩
theorem checked10920 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native10920 (.ldr 14) =
      (vm calls (.ref 14) source10920 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native10920 (.ldr 14)
    source10920 (.ref 14) rfl rfl
#print axioms checked10920

def native11208 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .gt (.ldr 1) (.wide 0 []), .sel (.ldr 4) (.wide 1 []) (.wide 2 []), .sel (.ldr 3) (.ldr 5) (.wide 3 []), .sel (.ldr 2) (.wide 0 []) (.ldr 6)]
def source11208 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 3), .pair .gt (.ref 1) (.imm 0), .sel (.ref 4) (.imm 1) (.imm 2), .sel (.ref 3) (.ref 5) (.imm 3), .sel (.ref 2) (.imm 0) (.ref 6)]
def machineProc11208 : Proc Load := ⟨2, native11208, (.ldr 7), 80⟩
def vmProc11208 : Proc Arg := ⟨2, source11208, (.ref 7), 80⟩
theorem checked11208 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native11208 (.ldr 7) =
      (vm calls (.ref 7) source11208 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native11208 (.ldr 7)
    source11208 (.ref 7) rfl rfl
#print axioms checked11208

def native11372 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .lt (.ldr 1) (.ldr 2), .pair .gt (.ldr 3) (.wide 0 []), .pair .le (.ldr 3) (.wide 0 [⟨1, 512⟩]), .sel (.ldr 8) (.wide 1 []) (.wide 0 []), .sel (.ldr 7) (.ldr 9) (.wide 0 []), .sel (.ldr 6) (.ldr 10) (.wide 0 []), .sel (.ldr 5) (.ldr 11) (.wide 0 []), .sel (.ldr 4) (.wide 0 []) (.ldr 12)]
def source11372 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .ge (.ref 1) (.imm 0), .pair .lt (.ref 1) (.ref 2), .pair .gt (.ref 3) (.imm 0), .pair .le (.ref 3) (.imm 33554432), .sel (.ref 8) (.imm 1) (.imm 0), .sel (.ref 7) (.ref 9) (.imm 0), .sel (.ref 6) (.ref 10) (.imm 0), .sel (.ref 5) (.ref 11) (.imm 0), .sel (.ref 4) (.imm 0) (.ref 12)]
def machineProc11372 : Proc Load := ⟨4, native11372, (.ldr 13), 128⟩
def vmProc11372 : Proc Arg := ⟨4, source11372, (.ref 13), 128⟩
theorem checked11372 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native11372 (.ldr 13) =
      (vm calls (.ref 13) source11372 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native11372 (.ldr 13)
    source11372 (.ref 13) rfl rfl
#print axioms checked11372

def native11636 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 2) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 24 []), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 8) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 40 []), .pair .bit_and (.ldr 10) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 48 []), .pair .bit_and (.ldr 12) (.wide 255 []), .pair .le (.ldr 5) (.wide 2 []), .pair .wsub (.ldr 3) (.wide 1 []), .sel (.ldr 14) (.ldr 15) (.ldr 3), .pair .wadd (.ldr 5) (.wide 9 []), .pair .wsub (.ldr 5) (.wide 3 []), .sel (.ldr 14) (.ldr 17) (.ldr 18), .pair .wmul (.ldr 16) (.wide 5243 []), .pair .shr (.ldr 20) (.wide 19 []), .pair .wmul (.wide 365 []) (.ldr 16), .pair .shr (.ldr 16) (.wide 2 []), .pair .wadd (.ldr 22) (.ldr 23), .pair .wsub (.ldr 24) (.ldr 21), .pair .shr (.ldr 21) (.wide 2 []), .pair .wadd (.ldr 25) (.ldr 26), .pair .wmul (.wide 979 []) (.ldr 19), .pair .wadd (.ldr 28) (.wide 18 []), .pair .shr (.ldr 29) (.wide 5 []), .pair .wsub (.ldr 7) (.wide 64109 [⟨1, 10⟩]), .pair .wadd (.ldr 30) (.ldr 31), .pair .wadd (.ldr 27) (.ldr 32), .pair .eq (.ldr 1) (.wide 2047 []), .sel (.ldr 34) (.wide 0 []) (.ldr 1), .pair .ge (.ldr 3) (.wide 2026 []), .pair .le (.ldr 3) (.wide 2199 []), .pair .ge (.ldr 5) (.wide 1 []), .pair .le (.ldr 5) (.wide 12 []), .pair .ge (.ldr 7) (.wide 1 []), .pair .le (.ldr 7) (.wide 31 []), .sel (.ldr 40) (.ldr 41) (.wide 0 []), .sel (.ldr 39) (.ldr 42) (.wide 0 []), .sel (.ldr 38) (.ldr 43) (.wide 0 []), .sel (.ldr 37) (.ldr 44) (.wide 0 []), .sel (.ldr 36) (.ldr 45) (.wide 0 []), .pair .le (.ldr 9) (.wide 23 []), .pair .le (.ldr 11) (.wide 59 []), .pair .le (.ldr 13) (.wide 59 []), .sel (.ldr 48) (.ldr 49) (.wide 0 []), .sel (.ldr 47) (.ldr 50) (.wide 0 []), .pair .ge (.ldr 35) (.wide 64096 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .le (.ldr 35) (.wide 1440 []), .sel (.ldr 52) (.ldr 53) (.wide 0 []), .pair .wmul (.ldr 33) (.wide 20864 [⟨1, 1⟩]), .pair .wmul (.ldr 9) (.wide 3600 []), .pair .wadd (.ldr 55) (.ldr 56), .pair .wadd (.ldr 11) (.ldr 35), .pair .wmul (.ldr 58) (.wide 60 []), .pair .wadd (.ldr 59) (.ldr 13), .pair .wadd (.ldr 57) (.ldr 60), .sel (.ldr 54) (.ldr 61) (.wide 0 []), .sel (.ldr 51) (.ldr 62) (.wide 0 []), .sel (.ldr 46) (.ldr 63) (.wide 0 [])]
def source11636 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 2) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 24), .pair .bit_and (.ref 6) (.imm 255), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 8) (.imm 255), .pair .ushr (.ref 0) (.imm 40), .pair .bit_and (.ref 10) (.imm 255), .pair .ushr (.ref 0) (.imm 48), .pair .bit_and (.ref 12) (.imm 255), .pair .le (.ref 5) (.imm 2), .pair .wsub (.ref 3) (.imm 1), .sel (.ref 14) (.ref 15) (.ref 3), .pair .wadd (.ref 5) (.imm 9), .pair .wsub (.ref 5) (.imm 3), .sel (.ref 14) (.ref 17) (.ref 18), .pair .wmul (.ref 16) (.imm 5243), .pair .shr (.ref 20) (.imm 19), .pair .wmul (.imm 365) (.ref 16), .pair .shr (.ref 16) (.imm 2), .pair .wadd (.ref 22) (.ref 23), .pair .wsub (.ref 24) (.ref 21), .pair .shr (.ref 21) (.imm 2), .pair .wadd (.ref 25) (.ref 26), .pair .wmul (.imm 979) (.ref 19), .pair .wadd (.ref 28) (.imm 18), .pair .shr (.ref 29) (.imm 5), .pair .wsub (.ref 7) (.imm 719469), .pair .wadd (.ref 30) (.ref 31), .pair .wadd (.ref 27) (.ref 32), .pair .eq (.ref 1) (.imm 2047), .sel (.ref 34) (.imm 0) (.ref 1), .pair .ge (.ref 3) (.imm 2026), .pair .le (.ref 3) (.imm 2199), .pair .ge (.ref 5) (.imm 1), .pair .le (.ref 5) (.imm 12), .pair .ge (.ref 7) (.imm 1), .pair .le (.ref 7) (.imm 31), .sel (.ref 40) (.ref 41) (.imm 0), .sel (.ref 39) (.ref 42) (.imm 0), .sel (.ref 38) (.ref 43) (.imm 0), .sel (.ref 37) (.ref 44) (.imm 0), .sel (.ref 36) (.ref 45) (.imm 0), .pair .le (.ref 9) (.imm 23), .pair .le (.ref 11) (.imm 59), .pair .le (.ref 13) (.imm 59), .sel (.ref 48) (.ref 49) (.imm 0), .sel (.ref 47) (.ref 50) (.imm 0), .pair .ge (.ref 35) (.imm 18446744073709550176), .pair .le (.ref 35) (.imm 1440), .sel (.ref 52) (.ref 53) (.imm 0), .pair .wmul (.ref 33) (.imm 86400), .pair .wmul (.ref 9) (.imm 3600), .pair .wadd (.ref 55) (.ref 56), .pair .wadd (.ref 11) (.ref 35), .pair .wmul (.ref 58) (.imm 60), .pair .wadd (.ref 59) (.ref 13), .pair .wadd (.ref 57) (.ref 60), .sel (.ref 54) (.ref 61) (.imm 0), .sel (.ref 51) (.ref 62) (.imm 0), .sel (.ref 46) (.ref 63) (.imm 0)]
def machineProc11636 : Proc Load := ⟨2, native11636, (.ldr 64), 528⟩
def vmProc11636 : Proc Arg := ⟨2, source11636, (.ref 64), 528⟩
theorem checked11636 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 528 native11636 (.ldr 64) =
      (vm calls (.ref 64) source11636 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 528 native11636 (.ldr 64)
    source11636 (.ref 64) rfl rfl
#print axioms checked11636

def native12860 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 255 []), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .bit_and (.ldr 3) (.ldr 4), .pair .bit_and (.ldr 5) (.wide 111 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 7) (.ldr 6) (.ldr 5)]
def source12860 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 255), .pair .bit_and (.ref 1) (.imm 255), .pair .bit_and (.ref 3) (.ref 4), .pair .bit_and (.ref 5) (.imm 111), .pair .eq (.ref 2) (.imm 1), .sel (.ref 7) (.ref 6) (.ref 5)]
def machineProc12860 : Proc Load := ⟨3, native12860, (.ldr 8), 80⟩
def vmProc12860 : Proc Arg := ⟨3, source12860, (.ref 8), 80⟩
theorem checked12860 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native12860 (.ldr 8) =
      (vm calls (.ref 8) source12860 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native12860 (.ldr 8)
    source12860 (.ref 8) rfl rfl
#print axioms checked12860

def native13004 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 1 []), .pair .le (.ldr 0) (.wide 8 []), .sel (.ldr 4) (.ldr 5) (.wide 0 []), .pair .wsub (.ldr 0) (.wide 1 []), .pair .ushr (.ldr 2) (.ldr 7), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .eq (.ldr 9) (.wide 1 []), .sel (.ldr 6) (.ldr 10) (.wide 0 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 12) (.ldr 13) (.wide 0 []), .pair .eq (.ldr 1) (.wide 3 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 18) (.wide 200 []) (.wide 401 []), .sel (.ldr 17) (.ldr 19) (.wide 405 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 21) (.wide 200 []) (.wide 401 []), .sel (.ldr 14) (.wide 200 []) (.ldr 22), .sel (.ldr 16) (.ldr 20) (.ldr 23), .sel (.ldr 11) (.ldr 24) (.wide 404 []), .sel (.ldr 15) (.wide 403 []) (.ldr 25)]
def source13004 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 1), .pair .le (.ref 0) (.imm 8), .sel (.ref 4) (.ref 5) (.imm 0), .pair .wsub (.ref 0) (.imm 1), .pair .ushr (.ref 2) (.ref 7), .pair .bit_and (.ref 8) (.imm 1), .pair .eq (.ref 9) (.imm 1), .sel (.ref 6) (.ref 10) (.imm 0), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 1), .sel (.ref 12) (.ref 13) (.imm 0), .pair .eq (.ref 1) (.imm 3), .pair .eq (.ref 0) (.imm 3), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 3) (.imm 1), .sel (.ref 18) (.imm 200) (.imm 401), .sel (.ref 17) (.ref 19) (.imm 405), .pair .eq (.ref 3) (.imm 1), .sel (.ref 21) (.imm 200) (.imm 401), .sel (.ref 14) (.imm 200) (.ref 22), .sel (.ref 16) (.ref 20) (.ref 23), .sel (.ref 11) (.ref 24) (.imm 404), .sel (.ref 15) (.imm 403) (.ref 25)]
def machineProc13004 : Proc Load := ⟨4, native13004, (.ldr 26), 224⟩
def vmProc13004 : Proc Arg := ⟨4, source13004, (.ref 26), 224⟩
theorem checked13004 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native13004 (.ldr 26) =
      (vm calls (.ref 26) source13004 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native13004 (.ldr 26)
    source13004 (.ref 26) rfl rfl
#print axioms checked13004

def native13532 : List (Row Load) := [.pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 7 []), .sel (.ldr 3) (.ldr 4) (.wide 0 []), .pair .ushr (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 5) (.ldr 8) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 10) (.wide 200 []) (.wide 500 []), .sel (.ldr 9) (.ldr 11) (.wide 404 [])]
def source13532 : List (Row Arg) := [.pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 7), .sel (.ref 3) (.ref 4) (.imm 0), .pair .ushr (.ref 0) (.ref 1), .pair .bit_and (.ref 6) (.imm 1), .pair .eq (.ref 7) (.imm 1), .sel (.ref 5) (.ref 8) (.imm 0), .pair .eq (.ref 2) (.imm 1), .sel (.ref 10) (.imm 200) (.imm 500), .sel (.ref 9) (.ref 11) (.imm 404)]
def machineProc13532 : Proc Load := ⟨3, native13532, (.ldr 12), 112⟩
def vmProc13532 : Proc Arg := ⟨3, source13532, (.ref 12), 112⟩
theorem checked13532 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native13532 (.ldr 12) =
      (vm calls (.ref 12) source13532 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native13532 (.ldr 12)
    source13532 (.ref 12) rfl rfl
#print axioms checked13532

def native13776 : List (Row Load) := [.pair .ge (.ldr 2) (.wide 1 []), .pair .le (.ldr 2) (.wide 512 []), .sel (.ldr 3) (.ldr 4) (.wide 0 []), .pair .ge (.ldr 2) (.wide 1 []), .pair .le (.ldr 2) (.wide 1024 []), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .eq (.ldr 0) (.wide 4 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 0) (.wide 2 []), .sel (.ldr 5) (.wide 200 []) (.wide 400 []), .pair .eq (.ldr 0) (.wide 5 []), .sel (.ldr 8) (.wide 200 []) (.wide 400 []), .pair .eq (.ldr 0) (.wide 3 []), .sel (.ldr 16) (.wide 200 []) (.wide 400 []), .sel (.ldr 14) (.ldr 15) (.ldr 17), .sel (.ldr 12) (.ldr 13) (.ldr 18), .sel (.ldr 11) (.wide 401 []) (.ldr 19), .sel (.ldr 10) (.wide 200 []) (.ldr 20), .sel (.ldr 9) (.wide 403 []) (.ldr 21)]
def source13776 : List (Row Arg) := [.pair .ge (.ref 2) (.imm 1), .pair .le (.ref 2) (.imm 512), .sel (.ref 3) (.ref 4) (.imm 0), .pair .ge (.ref 2) (.imm 1), .pair .le (.ref 2) (.imm 1024), .sel (.ref 6) (.ref 7) (.imm 0), .pair .eq (.ref 0) (.imm 4), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 0) (.imm 2), .sel (.ref 5) (.imm 200) (.imm 400), .pair .eq (.ref 0) (.imm 5), .sel (.ref 8) (.imm 200) (.imm 400), .pair .eq (.ref 0) (.imm 3), .sel (.ref 16) (.imm 200) (.imm 400), .sel (.ref 14) (.ref 15) (.ref 17), .sel (.ref 12) (.ref 13) (.ref 18), .sel (.ref 11) (.imm 401) (.ref 19), .sel (.ref 10) (.imm 200) (.ref 20), .sel (.ref 9) (.imm 403) (.ref 21)]
def machineProc13776 : Proc Load := ⟨3, native13776, (.ldr 22), 192⟩
def vmProc13776 : Proc Arg := ⟨3, source13776, (.ref 22), 192⟩
theorem checked13776 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native13776 (.ldr 22) =
      (vm calls (.ref 22) source13776 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native13776 (.ldr 22)
    source13776 (.ref 22) rfl rfl
#print axioms checked13776

def native14252 : List (Row Load) := [.pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 15 []), .sel (.ldr 4) (.ldr 5) (.wide 0 []), .pair .ushr (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .eq (.ldr 8) (.wide 1 []), .sel (.ldr 6) (.ldr 9) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .pair .lt (.ldr 3) (.wide 64 []), .sel (.ldr 12) (.wide 200 []) (.wide 429 []), .sel (.ldr 11) (.ldr 13) (.wide 403 []), .sel (.ldr 10) (.ldr 14) (.wide 404 [])]
def source14252 : List (Row Arg) := [.pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 15), .sel (.ref 4) (.ref 5) (.imm 0), .pair .ushr (.ref 0) (.ref 1), .pair .bit_and (.ref 7) (.imm 1), .pair .eq (.ref 8) (.imm 1), .sel (.ref 6) (.ref 9) (.imm 0), .pair .eq (.ref 2) (.imm 1), .pair .lt (.ref 3) (.imm 64), .sel (.ref 12) (.imm 200) (.imm 429), .sel (.ref 11) (.ref 13) (.imm 403), .sel (.ref 10) (.ref 14) (.imm 404)]
def machineProc14252 : Proc Load := ⟨4, native14252, (.ldr 15), 144⟩
def vmProc14252 : Proc Arg := ⟨4, source14252, (.ref 15), 144⟩
theorem checked14252 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native14252 (.ldr 15) =
      (vm calls (.ref 15) source14252 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native14252 (.ldr 15)
    source14252 (.ref 15) rfl rfl
#print axioms checked14252

def native14544 : List (Row Load) := [.pair .bit_and (.ldr 1) (.wide 65535 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .shl (.ldr 4) (.wide 16 []), .pair .bit_and (.ldr 2) (.wide 255 []), .pair .shl (.ldr 6) (.wide 24 []), .pair .bit_or (.ldr 5) (.ldr 7), .pair .bit_or (.ldr 3) (.ldr 8)]
def source14544 : List (Row Arg) := [.pair .bit_and (.ref 1) (.imm 65535), .pair .bit_and (.ref 0) (.imm 255), .pair .shl (.ref 4) (.imm 16), .pair .bit_and (.ref 2) (.imm 255), .pair .shl (.ref 6) (.imm 24), .pair .bit_or (.ref 5) (.ref 7), .pair .bit_or (.ref 3) (.ref 8)]
def machineProc14544 : Proc Load := ⟨3, native14544, (.ldr 9), 96⟩
def vmProc14544 : Proc Arg := ⟨3, source14544, (.ref 9), 96⟩
theorem checked14544 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native14544 (.ldr 9) =
      (vm calls (.ref 9) source14544 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native14544 (.ldr 9)
    source14544 (.ref 9) rfl rfl
#print axioms checked14544

def native14692 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .call 14544 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 2 []), .call 14544 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 3 []), .call 14544 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 4 []), .call 14544 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 5 []), .call 14544 [(.wide 0 []), (.wide 0 []), (.wide 6 [])], .pair .eq (.ldr 0) (.wide 6 []), .call 14544 [(.wide 1 []), (.wide 1 []), (.wide 128 [])], .pair .eq (.ldr 0) (.wide 7 []), .call 14544 [(.wide 1 []), (.wide 1 []), (.wide 128 [])], .pair .eq (.ldr 0) (.wide 8 []), .call 14544 [(.wide 1 []), (.wide 2 []), (.wide 144 [])], .pair .eq (.ldr 0) (.wide 9 []), .call 14544 [(.wide 1 []), (.wide 2 []), (.wide 144 [])], .pair .eq (.ldr 0) (.wide 10 []), .call 14544 [(.wide 128 []), (.wide 64 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 11 []), .call 14544 [(.wide 187 []), (.wide 8 []), (.wide 240 [])], .pair .eq (.ldr 0) (.wide 12 []), .call 14544 [(.wide 3 []), (.wide 2 []), (.wide 208 [])], .pair .eq (.ldr 0) (.wide 13 []), .call 14544 [(.wide 4 []), (.wide 8 []), (.wide 48 [])], .pair .eq (.ldr 0) (.wide 14 []), .call 14544 [(.wide 39 []), (.wide 72 []), (.wide 48 [])], .pair .eq (.ldr 0) (.wide 15 []), .call 14544 [(.wide 2 []), (.wide 1 []), (.wide 128 [])], .pair .eq (.ldr 0) (.wide 16 []), .call 14544 [(.wide 2 []), (.wide 2 []), (.wide 144 [])], .pair .eq (.ldr 0) (.wide 17 []), .call 14544 [(.wide 32 []), (.wide 4 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 18 []), .call 14544 [(.wide 16 []), (.wide 64 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 19 []), .call 14544 [(.wide 128 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 20 []), .call 14544 [(.wide 128 []), (.wide 128 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 21 []), .call 14544 [(.wide 255 []), (.wide 1 []), (.wide 192 [])], .pair .eq (.ldr 0) (.wide 22 []), .call 14544 [(.wide 8 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 23 []), .call 14544 [(.wide 32 []), (.wide 4 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 24 []), .call 14544 [(.wide 64 []), (.wide 2 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 25 []), .call 14544 [(.wide 2 []), (.wide 1 []), (.wide 128 [])], .pair .eq (.ldr 0) (.wide 26 []), .call 14544 [(.wide 8 []), (.wide 66 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 27 []), .call 14544 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 28 []), .call 14544 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 29 []), .call 14544 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 30 []), .call 14544 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 31 []), .call 14544 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 32 []), .call 14544 [(.wide 0 []), (.wide 8 []), (.wide 176 [])], .pair .eq (.ldr 0) (.wide 33 []), .call 14544 [(.wide 8 []), (.wide 256 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 34 []), .call 14544 [(.wide 8 []), (.wide 256 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 35 []), .call 14544 [(.wide 8 []), (.wide 64 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 36 []), .call 14544 [(.wide 0 []), (.wide 0 []), (.wide 17 [])], .pair .eq (.ldr 0) (.wide 37 []), .call 14544 [(.wide 0 []), (.wide 0 []), (.wide 25 [])], .pair .eq (.ldr 0) (.wide 38 []), .call 14544 [(.wide 16 []), (.wide 64 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 39 []), .call 14544 [(.wide 1 []), (.wide 3 []), (.wide 144 [])], .pair .eq (.ldr 0) (.wide 40 []), .call 14544 [(.wide 1 []), (.wide 1 []), (.wide 128 [])], .pair .eq (.ldr 0) (.wide 41 []), .call 14544 [(.wide 2 []), (.wide 1 []), (.wide 128 [])], .pair .eq (.ldr 0) (.wide 42 []), .call 14544 [(.wide 4 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 43 []), .call 14544 [(.wide 8 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 44 []), .call 14544 [(.wide 16 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 45 []), .call 14544 [(.wide 32 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 46 []), .call 14544 [(.wide 64 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 47 []), .call 14544 [(.wide 128 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 48 []), .call 14544 [(.wide 5 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 49 []), .call 14544 [(.wide 6 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 50 []), .call 14544 [(.wide 0 []), (.wide 2 []), (.wide 144 [])], .pair .eq (.ldr 0) (.wide 51 []), .call 14544 [(.wide 32 []), (.wide 4 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 52 []), .call 14544 [(.wide 0 []), (.wide 0 []), (.wide 6 [])], .pair .eq (.ldr 0) (.wide 53 []), .call 14544 [(.wide 32 []), (.wide 64 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 54 []), .call 14544 [(.wide 64 []), (.wide 4 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 55 []), .call 14544 [(.wide 3 []), (.wide 72 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 56 []), .call 14544 [(.wide 255 []), (.wide 0 []), (.wide 80 [])], .pair .eq (.ldr 0) (.wide 57 []), .call 14544 [(.wide 1 []), (.wide 1 []), (.wide 128 [])], .pair .eq (.ldr 0) (.wide 58 []), .call 14544 [(.wide 1 []), (.wide 130 []), (.wide 144 [])], .pair .eq (.ldr 0) (.wide 60 []), .call 14544 [(.wide 0 []), (.wide 0 []), (.wide 144 [])], .pair .eq (.ldr 0) (.wide 61 []), .call 14544 [(.wide 0 []), (.wide 0 []), (.wide 144 [])], .pair .eq (.ldr 0) (.wide 62 []), .call 14544 [(.wide 16 []), (.wide 32 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 63 []), .call 14544 [(.wide 16 []), (.wide 64 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 64 []), .call 14544 [(.wide 0 []), (.wide 0 []), (.wide 16 [])], .sel (.ldr 125) (.ldr 126) (.wide 0 []), .sel (.ldr 123) (.ldr 124) (.ldr 127), .sel (.ldr 121) (.ldr 122) (.ldr 128), .sel (.ldr 119) (.ldr 120) (.ldr 129), .sel (.ldr 117) (.ldr 118) (.ldr 130), .sel (.ldr 115) (.ldr 116) (.ldr 131), .sel (.ldr 113) (.ldr 114) (.ldr 132), .sel (.ldr 111) (.ldr 112) (.ldr 133), .sel (.ldr 109) (.ldr 110) (.ldr 134), .sel (.ldr 107) (.ldr 108) (.ldr 135), .sel (.ldr 105) (.ldr 106) (.ldr 136), .sel (.ldr 103) (.ldr 104) (.ldr 137), .sel (.ldr 101) (.ldr 102) (.ldr 138), .sel (.ldr 99) (.ldr 100) (.ldr 139), .sel (.ldr 97) (.ldr 98) (.ldr 140), .sel (.ldr 95) (.ldr 96) (.ldr 141), .sel (.ldr 93) (.ldr 94) (.ldr 142), .sel (.ldr 91) (.ldr 92) (.ldr 143), .sel (.ldr 89) (.ldr 90) (.ldr 144), .sel (.ldr 87) (.ldr 88) (.ldr 145), .sel (.ldr 85) (.ldr 86) (.ldr 146), .sel (.ldr 83) (.ldr 84) (.ldr 147), .sel (.ldr 81) (.ldr 82) (.ldr 148), .sel (.ldr 79) (.ldr 80) (.ldr 149), .sel (.ldr 77) (.ldr 78) (.ldr 150), .sel (.ldr 75) (.ldr 76) (.ldr 151), .sel (.ldr 73) (.ldr 74) (.ldr 152), .sel (.ldr 71) (.ldr 72) (.ldr 153), .sel (.ldr 69) (.ldr 70) (.ldr 154), .sel (.ldr 67) (.ldr 68) (.ldr 155), .sel (.ldr 65) (.ldr 66) (.ldr 156), .sel (.ldr 63) (.ldr 64) (.ldr 157), .sel (.ldr 61) (.ldr 62) (.ldr 158), .sel (.ldr 59) (.ldr 60) (.ldr 159), .sel (.ldr 57) (.ldr 58) (.ldr 160), .sel (.ldr 55) (.ldr 56) (.ldr 161), .sel (.ldr 53) (.ldr 54) (.ldr 162), .sel (.ldr 51) (.ldr 52) (.ldr 163), .sel (.ldr 49) (.ldr 50) (.ldr 164), .sel (.ldr 47) (.ldr 48) (.ldr 165), .sel (.ldr 45) (.ldr 46) (.ldr 166), .sel (.ldr 43) (.ldr 44) (.ldr 167), .sel (.ldr 41) (.ldr 42) (.ldr 168), .sel (.ldr 39) (.ldr 40) (.ldr 169), .sel (.ldr 37) (.ldr 38) (.ldr 170), .sel (.ldr 35) (.ldr 36) (.ldr 171), .sel (.ldr 33) (.ldr 34) (.ldr 172), .sel (.ldr 31) (.ldr 32) (.ldr 173), .sel (.ldr 29) (.ldr 30) (.ldr 174), .sel (.ldr 27) (.ldr 28) (.ldr 175), .sel (.ldr 25) (.ldr 26) (.ldr 176), .sel (.ldr 23) (.ldr 24) (.ldr 177), .sel (.ldr 21) (.ldr 22) (.ldr 178), .sel (.ldr 19) (.ldr 20) (.ldr 179), .sel (.ldr 17) (.ldr 18) (.ldr 180), .sel (.ldr 15) (.ldr 16) (.ldr 181), .sel (.ldr 13) (.ldr 14) (.ldr 182), .sel (.ldr 11) (.ldr 12) (.ldr 183), .sel (.ldr 9) (.ldr 10) (.ldr 184), .sel (.ldr 7) (.ldr 8) (.ldr 185), .sel (.ldr 5) (.ldr 6) (.ldr 186), .sel (.ldr 3) (.ldr 4) (.ldr 187), .sel (.ldr 1) (.ldr 2) (.ldr 188)]
def source14692 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .call 14544 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 2), .call 14544 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 3), .call 14544 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 4), .call 14544 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 5), .call 14544 [(.imm 0), (.imm 0), (.imm 6)], .pair .eq (.ref 0) (.imm 6), .call 14544 [(.imm 1), (.imm 1), (.imm 128)], .pair .eq (.ref 0) (.imm 7), .call 14544 [(.imm 1), (.imm 1), (.imm 128)], .pair .eq (.ref 0) (.imm 8), .call 14544 [(.imm 1), (.imm 2), (.imm 144)], .pair .eq (.ref 0) (.imm 9), .call 14544 [(.imm 1), (.imm 2), (.imm 144)], .pair .eq (.ref 0) (.imm 10), .call 14544 [(.imm 128), (.imm 64), (.imm 16)], .pair .eq (.ref 0) (.imm 11), .call 14544 [(.imm 187), (.imm 8), (.imm 240)], .pair .eq (.ref 0) (.imm 12), .call 14544 [(.imm 3), (.imm 2), (.imm 208)], .pair .eq (.ref 0) (.imm 13), .call 14544 [(.imm 4), (.imm 8), (.imm 48)], .pair .eq (.ref 0) (.imm 14), .call 14544 [(.imm 39), (.imm 72), (.imm 48)], .pair .eq (.ref 0) (.imm 15), .call 14544 [(.imm 2), (.imm 1), (.imm 128)], .pair .eq (.ref 0) (.imm 16), .call 14544 [(.imm 2), (.imm 2), (.imm 144)], .pair .eq (.ref 0) (.imm 17), .call 14544 [(.imm 32), (.imm 4), (.imm 16)], .pair .eq (.ref 0) (.imm 18), .call 14544 [(.imm 16), (.imm 64), (.imm 16)], .pair .eq (.ref 0) (.imm 19), .call 14544 [(.imm 128), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 20), .call 14544 [(.imm 128), (.imm 128), (.imm 16)], .pair .eq (.ref 0) (.imm 21), .call 14544 [(.imm 255), (.imm 1), (.imm 192)], .pair .eq (.ref 0) (.imm 22), .call 14544 [(.imm 8), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 23), .call 14544 [(.imm 32), (.imm 4), (.imm 16)], .pair .eq (.ref 0) (.imm 24), .call 14544 [(.imm 64), (.imm 2), (.imm 16)], .pair .eq (.ref 0) (.imm 25), .call 14544 [(.imm 2), (.imm 1), (.imm 128)], .pair .eq (.ref 0) (.imm 26), .call 14544 [(.imm 8), (.imm 66), (.imm 16)], .pair .eq (.ref 0) (.imm 27), .call 14544 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 28), .call 14544 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 29), .call 14544 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 30), .call 14544 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 31), .call 14544 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 32), .call 14544 [(.imm 0), (.imm 8), (.imm 176)], .pair .eq (.ref 0) (.imm 33), .call 14544 [(.imm 8), (.imm 256), (.imm 16)], .pair .eq (.ref 0) (.imm 34), .call 14544 [(.imm 8), (.imm 256), (.imm 16)], .pair .eq (.ref 0) (.imm 35), .call 14544 [(.imm 8), (.imm 64), (.imm 16)], .pair .eq (.ref 0) (.imm 36), .call 14544 [(.imm 0), (.imm 0), (.imm 17)], .pair .eq (.ref 0) (.imm 37), .call 14544 [(.imm 0), (.imm 0), (.imm 25)], .pair .eq (.ref 0) (.imm 38), .call 14544 [(.imm 16), (.imm 64), (.imm 16)], .pair .eq (.ref 0) (.imm 39), .call 14544 [(.imm 1), (.imm 3), (.imm 144)], .pair .eq (.ref 0) (.imm 40), .call 14544 [(.imm 1), (.imm 1), (.imm 128)], .pair .eq (.ref 0) (.imm 41), .call 14544 [(.imm 2), (.imm 1), (.imm 128)], .pair .eq (.ref 0) (.imm 42), .call 14544 [(.imm 4), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 43), .call 14544 [(.imm 8), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 44), .call 14544 [(.imm 16), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 45), .call 14544 [(.imm 32), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 46), .call 14544 [(.imm 64), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 47), .call 14544 [(.imm 128), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 48), .call 14544 [(.imm 5), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 49), .call 14544 [(.imm 6), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 50), .call 14544 [(.imm 0), (.imm 2), (.imm 144)], .pair .eq (.ref 0) (.imm 51), .call 14544 [(.imm 32), (.imm 4), (.imm 16)], .pair .eq (.ref 0) (.imm 52), .call 14544 [(.imm 0), (.imm 0), (.imm 6)], .pair .eq (.ref 0) (.imm 53), .call 14544 [(.imm 32), (.imm 64), (.imm 16)], .pair .eq (.ref 0) (.imm 54), .call 14544 [(.imm 64), (.imm 4), (.imm 16)], .pair .eq (.ref 0) (.imm 55), .call 14544 [(.imm 3), (.imm 72), (.imm 16)], .pair .eq (.ref 0) (.imm 56), .call 14544 [(.imm 255), (.imm 0), (.imm 80)], .pair .eq (.ref 0) (.imm 57), .call 14544 [(.imm 1), (.imm 1), (.imm 128)], .pair .eq (.ref 0) (.imm 58), .call 14544 [(.imm 1), (.imm 130), (.imm 144)], .pair .eq (.ref 0) (.imm 60), .call 14544 [(.imm 0), (.imm 0), (.imm 144)], .pair .eq (.ref 0) (.imm 61), .call 14544 [(.imm 0), (.imm 0), (.imm 144)], .pair .eq (.ref 0) (.imm 62), .call 14544 [(.imm 16), (.imm 32), (.imm 16)], .pair .eq (.ref 0) (.imm 63), .call 14544 [(.imm 16), (.imm 64), (.imm 16)], .pair .eq (.ref 0) (.imm 64), .call 14544 [(.imm 0), (.imm 0), (.imm 16)], .sel (.ref 125) (.ref 126) (.imm 0), .sel (.ref 123) (.ref 124) (.ref 127), .sel (.ref 121) (.ref 122) (.ref 128), .sel (.ref 119) (.ref 120) (.ref 129), .sel (.ref 117) (.ref 118) (.ref 130), .sel (.ref 115) (.ref 116) (.ref 131), .sel (.ref 113) (.ref 114) (.ref 132), .sel (.ref 111) (.ref 112) (.ref 133), .sel (.ref 109) (.ref 110) (.ref 134), .sel (.ref 107) (.ref 108) (.ref 135), .sel (.ref 105) (.ref 106) (.ref 136), .sel (.ref 103) (.ref 104) (.ref 137), .sel (.ref 101) (.ref 102) (.ref 138), .sel (.ref 99) (.ref 100) (.ref 139), .sel (.ref 97) (.ref 98) (.ref 140), .sel (.ref 95) (.ref 96) (.ref 141), .sel (.ref 93) (.ref 94) (.ref 142), .sel (.ref 91) (.ref 92) (.ref 143), .sel (.ref 89) (.ref 90) (.ref 144), .sel (.ref 87) (.ref 88) (.ref 145), .sel (.ref 85) (.ref 86) (.ref 146), .sel (.ref 83) (.ref 84) (.ref 147), .sel (.ref 81) (.ref 82) (.ref 148), .sel (.ref 79) (.ref 80) (.ref 149), .sel (.ref 77) (.ref 78) (.ref 150), .sel (.ref 75) (.ref 76) (.ref 151), .sel (.ref 73) (.ref 74) (.ref 152), .sel (.ref 71) (.ref 72) (.ref 153), .sel (.ref 69) (.ref 70) (.ref 154), .sel (.ref 67) (.ref 68) (.ref 155), .sel (.ref 65) (.ref 66) (.ref 156), .sel (.ref 63) (.ref 64) (.ref 157), .sel (.ref 61) (.ref 62) (.ref 158), .sel (.ref 59) (.ref 60) (.ref 159), .sel (.ref 57) (.ref 58) (.ref 160), .sel (.ref 55) (.ref 56) (.ref 161), .sel (.ref 53) (.ref 54) (.ref 162), .sel (.ref 51) (.ref 52) (.ref 163), .sel (.ref 49) (.ref 50) (.ref 164), .sel (.ref 47) (.ref 48) (.ref 165), .sel (.ref 45) (.ref 46) (.ref 166), .sel (.ref 43) (.ref 44) (.ref 167), .sel (.ref 41) (.ref 42) (.ref 168), .sel (.ref 39) (.ref 40) (.ref 169), .sel (.ref 37) (.ref 38) (.ref 170), .sel (.ref 35) (.ref 36) (.ref 171), .sel (.ref 33) (.ref 34) (.ref 172), .sel (.ref 31) (.ref 32) (.ref 173), .sel (.ref 29) (.ref 30) (.ref 174), .sel (.ref 27) (.ref 28) (.ref 175), .sel (.ref 25) (.ref 26) (.ref 176), .sel (.ref 23) (.ref 24) (.ref 177), .sel (.ref 21) (.ref 22) (.ref 178), .sel (.ref 19) (.ref 20) (.ref 179), .sel (.ref 17) (.ref 18) (.ref 180), .sel (.ref 15) (.ref 16) (.ref 181), .sel (.ref 13) (.ref 14) (.ref 182), .sel (.ref 11) (.ref 12) (.ref 183), .sel (.ref 9) (.ref 10) (.ref 184), .sel (.ref 7) (.ref 8) (.ref 185), .sel (.ref 5) (.ref 6) (.ref 186), .sel (.ref 3) (.ref 4) (.ref 187), .sel (.ref 1) (.ref 2) (.ref 188)]
def machineProc14692 : Proc Load := ⟨1, native14692, (.ldr 189), 1536⟩
def vmProc14692 : Proc Arg := ⟨1, source14692, (.ref 189), 1536⟩
theorem checked14692 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 1536 native14692 (.ldr 189) =
      (vm calls (.ref 189) source14692 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 1536 native14692 (.ldr 189)
    source14692 (.ref 189) rfl rfl
#print axioms checked14692

def native19004 : List (Row Load) := [.pair .bit_and (.ldr 2) (.wide 3 []), .pair .ushr (.ldr 0) (.wide 24 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .bit_and (.ldr 5) (.wide 2 []), .pair .eq (.ldr 6) (.wide 2 []), .pair .ushr (.ldr 2) (.wide 2 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .eq (.ldr 9) (.wide 1 []), .pair .bit_and (.ldr 5) (.wide 6 []), .pair .eq (.ldr 11) (.wide 2 []), .sel (.ldr 10) (.wide 1 []) (.ldr 12), .pair .ushr (.ldr 1) (.wide 24 []), .pair .bit_and (.ldr 14) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 16) (.wide 255 []), .pair .bit_and (.ldr 15) (.ldr 17), .pair .bit_and (.ldr 5) (.wide 64 []), .pair .eq (.ldr 19) (.wide 64 []), .pair .ne (.ldr 18) (.wide 0 []), .pair .eq (.ldr 18) (.ldr 17), .sel (.ldr 20) (.ldr 21) (.ldr 22), .pair .bit_and (.ldr 0) (.wide 65535 []), .pair .bit_and (.ldr 1) (.ldr 24), .pair .bit_and (.ldr 0) (.wide 65535 []), .pair .eq (.ldr 25) (.ldr 26), .pair .bit_and (.ldr 5) (.wide 32 []), .pair .eq (.ldr 28) (.wide 32 []), .pair .ushr (.ldr 2) (.wide 8 []), .pair .bit_and (.ldr 30) (.wide 255 []), .pair .bit_xor (.ldr 15) (.wide 255 []), .pair .bit_and (.ldr 31) (.ldr 32), .pair .eq (.ldr 33) (.wide 0 []), .sel (.ldr 29) (.ldr 34) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 57 []), .pair .bit_and (.ldr 36) (.wide 1 []), .pair .eq (.ldr 37) (.wide 0 []), .pair .bit_and (.ldr 5) (.wide 128 []), .pair .eq (.ldr 39) (.wide 128 []), .sel (.ldr 38) (.wide 1 []) (.ldr 40), .pair .ushr (.ldr 1) (.wide 16 []), .pair .bit_and (.ldr 42) (.wide 255 []), .pair .eq (.ldr 43) (.wide 9 []), .pair .ushr (.ldr 1) (.wide 32 []), .pair .bit_and (.ldr 45) (.wide 255 []), .pair .eq (.ldr 46) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 56 []), .pair .bit_and (.ldr 48) (.wide 1 []), .pair .eq (.ldr 49) (.wide 1 []), .sel (.ldr 47) (.ldr 50) (.wide 0 []), .sel (.ldr 44) (.ldr 51) (.wide 0 []), .pair .eq (.ldr 3) (.wide 0 []), .pair .eq (.ldr 3) (.wide 3 []), .pair .bit_and (.ldr 5) (.wide 8 []), .pair .eq (.ldr 55) (.wide 8 []), .sel (.ldr 56) (.wide 200 []) (.wide 401 [⟨1, 3⟩]), .pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .eq (.ldr 60) (.wide 1 []), .sel (.ldr 35) (.wide 200 []) (.wide 403 [⟨1, 8⟩]), .sel (.ldr 41) (.ldr 62) (.wide 403 [⟨1, 10⟩]), .sel (.ldr 27) (.ldr 63) (.wide 403 [⟨1, 7⟩]), .sel (.ldr 23) (.ldr 64) (.wide 404 [⟨1, 6⟩]), .sel (.ldr 61) (.wide 403 [⟨1, 5⟩]) (.ldr 65), .sel (.ldr 52) (.ldr 66) (.wide 403 [⟨1, 4⟩]), .sel (.ldr 59) (.wide 200 []) (.ldr 67), .sel (.ldr 58) (.wide 404 [⟨1, 9⟩]) (.ldr 68), .sel (.ldr 54) (.ldr 57) (.ldr 69), .sel (.ldr 53) (.wide 401 [⟨1, 2⟩]) (.ldr 70), .sel (.ldr 7) (.wide 200 []) (.ldr 71), .sel (.ldr 13) (.ldr 72) (.wide 403 [⟨1, 1⟩])]
def source19004 : List (Row Arg) := [.pair .bit_and (.ref 2) (.imm 3), .pair .ushr (.ref 0) (.imm 24), .pair .bit_and (.ref 4) (.imm 255), .pair .bit_and (.ref 5) (.imm 2), .pair .eq (.ref 6) (.imm 2), .pair .ushr (.ref 2) (.imm 2), .pair .bit_and (.ref 8) (.imm 1), .pair .eq (.ref 9) (.imm 1), .pair .bit_and (.ref 5) (.imm 6), .pair .eq (.ref 11) (.imm 2), .sel (.ref 10) (.imm 1) (.ref 12), .pair .ushr (.ref 1) (.imm 24), .pair .bit_and (.ref 14) (.imm 255), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 16) (.imm 255), .pair .bit_and (.ref 15) (.ref 17), .pair .bit_and (.ref 5) (.imm 64), .pair .eq (.ref 19) (.imm 64), .pair .ne (.ref 18) (.imm 0), .pair .eq (.ref 18) (.ref 17), .sel (.ref 20) (.ref 21) (.ref 22), .pair .bit_and (.ref 0) (.imm 65535), .pair .bit_and (.ref 1) (.ref 24), .pair .bit_and (.ref 0) (.imm 65535), .pair .eq (.ref 25) (.ref 26), .pair .bit_and (.ref 5) (.imm 32), .pair .eq (.ref 28) (.imm 32), .pair .ushr (.ref 2) (.imm 8), .pair .bit_and (.ref 30) (.imm 255), .pair .bit_xor (.ref 15) (.imm 255), .pair .bit_and (.ref 31) (.ref 32), .pair .eq (.ref 33) (.imm 0), .sel (.ref 29) (.ref 34) (.imm 1), .pair .ushr (.ref 1) (.imm 57), .pair .bit_and (.ref 36) (.imm 1), .pair .eq (.ref 37) (.imm 0), .pair .bit_and (.ref 5) (.imm 128), .pair .eq (.ref 39) (.imm 128), .sel (.ref 38) (.imm 1) (.ref 40), .pair .ushr (.ref 1) (.imm 16), .pair .bit_and (.ref 42) (.imm 255), .pair .eq (.ref 43) (.imm 9), .pair .ushr (.ref 1) (.imm 32), .pair .bit_and (.ref 45) (.imm 255), .pair .eq (.ref 46) (.imm 0), .pair .ushr (.ref 1) (.imm 56), .pair .bit_and (.ref 48) (.imm 1), .pair .eq (.ref 49) (.imm 1), .sel (.ref 47) (.ref 50) (.imm 0), .sel (.ref 44) (.ref 51) (.imm 0), .pair .eq (.ref 3) (.imm 0), .pair .eq (.ref 3) (.imm 3), .pair .bit_and (.ref 5) (.imm 8), .pair .eq (.ref 55) (.imm 8), .sel (.ref 56) (.imm 200) (.imm 197009), .pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 3) (.imm 1), .pair .bit_and (.ref 5) (.imm 1), .pair .eq (.ref 60) (.imm 1), .sel (.ref 35) (.imm 200) (.imm 524691), .sel (.ref 41) (.ref 62) (.imm 655763), .sel (.ref 27) (.ref 63) (.imm 459155), .sel (.ref 23) (.ref 64) (.imm 393620), .sel (.ref 61) (.imm 328083) (.ref 65), .sel (.ref 52) (.ref 66) (.imm 262547), .sel (.ref 59) (.imm 200) (.ref 67), .sel (.ref 58) (.imm 590228) (.ref 68), .sel (.ref 54) (.ref 57) (.ref 69), .sel (.ref 53) (.imm 131473) (.ref 70), .sel (.ref 7) (.imm 200) (.ref 71), .sel (.ref 13) (.ref 72) (.imm 65939)]
def machineProc19004 : Proc Load := ⟨3, native19004, (.ldr 73), 608⟩
def vmProc19004 : Proc Arg := ⟨3, source19004, (.ref 73), 608⟩
theorem checked19004 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 608 native19004 (.ldr 73) =
      (vm calls (.ref 73) source19004 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 608 native19004 (.ldr 73)
    source19004 (.ref 73) rfl rfl
#print axioms checked19004

def native20448 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 28 []), .pair .bit_and (.ldr 1) (.wide 1 [])]
def source20448 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 28), .pair .bit_and (.ref 1) (.imm 1)]
def machineProc20448 : Proc Load := ⟨1, native20448, (.ldr 2), 32⟩
def vmProc20448 : Proc Arg := ⟨1, source20448, (.ref 2), 32⟩
theorem checked20448 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native20448 (.ldr 2) =
      (vm calls (.ref 2) source20448 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native20448 (.ldr 2)
    source20448 (.ref 2) rfl rfl
#print axioms checked20448

def native20508 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .eq (.ldr 0) (.wide 4 []), .pair .eq (.ldr 0) (.wide 5 []), .pair .eq (.ldr 0) (.wide 6 []), .sel (.ldr 6) (.wide 11 []) (.wide 0 []), .sel (.ldr 5) (.wide 33 []) (.ldr 7), .sel (.ldr 4) (.wide 23 []) (.ldr 8), .sel (.ldr 3) (.wide 16 []) (.ldr 9), .sel (.ldr 2) (.wide 15 []) (.ldr 10), .sel (.ldr 1) (.wide 5 []) (.ldr 11)]
def source20508 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 0) (.imm 3), .pair .eq (.ref 0) (.imm 4), .pair .eq (.ref 0) (.imm 5), .pair .eq (.ref 0) (.imm 6), .sel (.ref 6) (.imm 11) (.imm 0), .sel (.ref 5) (.imm 33) (.ref 7), .sel (.ref 4) (.imm 23) (.ref 8), .sel (.ref 3) (.imm 16) (.ref 9), .sel (.ref 2) (.imm 15) (.ref 10), .sel (.ref 1) (.imm 5) (.ref 11)]
def machineProc20508 : Proc Load := ⟨1, native20508, (.ldr 12), 112⟩
def vmProc20508 : Proc Arg := ⟨1, source20508, (.ref 12), 112⟩
theorem checked20508 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native20508 (.ldr 12) =
      (vm calls (.ref 12) source20508 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native20508 (.ldr 12)
    source20508 (.ref 12) rfl rfl
#print axioms checked20508

def native20800 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 10 []), .pair .eq (.ldr 0) (.wide 12 []), .pair .eq (.ldr 0) (.wide 13 []), .pair .eq (.ldr 0) (.wide 14 []), .pair .eq (.ldr 0) (.wide 15 []), .pair .eq (.ldr 0) (.wide 16 []), .pair .eq (.ldr 0) (.wide 17 []), .pair .eq (.ldr 0) (.wide 18 []), .pair .eq (.ldr 0) (.wide 25 []), .pair .eq (.ldr 0) (.wide 26 []), .pair .eq (.ldr 0) (.wide 28 []), .sel (.ldr 11) (.wide 20 []) (.wide 0 []), .sel (.ldr 10) (.wide 15 []) (.ldr 12), .sel (.ldr 9) (.wide 16 []) (.ldr 13), .sel (.ldr 8) (.wide 12 []) (.ldr 14), .sel (.ldr 7) (.wide 11 []) (.ldr 15), .sel (.ldr 6) (.wide 10 []) (.ldr 16), .sel (.ldr 5) (.wide 7 []) (.ldr 17), .sel (.ldr 4) (.wide 9 []) (.ldr 18), .sel (.ldr 3) (.wide 8 []) (.ldr 19), .sel (.ldr 2) (.wide 6 []) (.ldr 20), .sel (.ldr 1) (.wide 5 []) (.ldr 21)]
def source20800 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 10), .pair .eq (.ref 0) (.imm 12), .pair .eq (.ref 0) (.imm 13), .pair .eq (.ref 0) (.imm 14), .pair .eq (.ref 0) (.imm 15), .pair .eq (.ref 0) (.imm 16), .pair .eq (.ref 0) (.imm 17), .pair .eq (.ref 0) (.imm 18), .pair .eq (.ref 0) (.imm 25), .pair .eq (.ref 0) (.imm 26), .pair .eq (.ref 0) (.imm 28), .sel (.ref 11) (.imm 20) (.imm 0), .sel (.ref 10) (.imm 15) (.ref 12), .sel (.ref 9) (.imm 16) (.ref 13), .sel (.ref 8) (.imm 12) (.ref 14), .sel (.ref 7) (.imm 11) (.ref 15), .sel (.ref 6) (.imm 10) (.ref 16), .sel (.ref 5) (.imm 7) (.ref 17), .sel (.ref 4) (.imm 9) (.ref 18), .sel (.ref 3) (.imm 8) (.ref 19), .sel (.ref 2) (.imm 6) (.ref 20), .sel (.ref 1) (.imm 5) (.ref 21)]
def machineProc20800 : Proc Load := ⟨1, native20800, (.ldr 22), 192⟩
def vmProc20800 : Proc Arg := ⟨1, source20800, (.ref 22), 192⟩
theorem checked20800 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native20800 (.ldr 22) =
      (vm calls (.ref 22) source20800 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native20800 (.ldr 22)
    source20800 (.ref 22) rfl rfl
#print axioms checked20800

def native21312 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 1 []), .pair .le (.ldr 0) (.wide 8 []), .sel (.ldr 2) (.ldr 3) (.wide 0 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 1) (.wide 2 []), .sel (.ldr 7) (.wide 49 []) (.wide 42 []), .sel (.ldr 6) (.wide 48 []) (.ldr 8), .pair .wadd (.ldr 0) (.wide 39 []), .sel (.ldr 5) (.ldr 9) (.ldr 10), .sel (.ldr 4) (.ldr 11) (.wide 21 [])]
def source21312 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 1), .pair .le (.ref 0) (.imm 8), .sel (.ref 2) (.ref 3) (.imm 0), .pair .eq (.ref 0) (.imm 3), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 1) (.imm 2), .sel (.ref 7) (.imm 49) (.imm 42), .sel (.ref 6) (.imm 48) (.ref 8), .pair .wadd (.ref 0) (.imm 39), .sel (.ref 5) (.ref 9) (.ref 10), .sel (.ref 4) (.ref 11) (.imm 21)]
def machineProc21312 : Proc Load := ⟨2, native21312, (.ldr 12), 112⟩
def vmProc21312 : Proc Arg := ⟨2, source21312, (.ref 12), 112⟩
theorem checked21312 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native21312 (.ldr 12) =
      (vm calls (.ref 12) source21312 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native21312 (.ldr 12)
    source21312 (.ref 12) rfl rfl
#print axioms checked21312

def native21580 : List (Row Load) := [.pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 4) (.wide 2 []) (.wide 0 []), .pair .le (.ldr 0) (.wide 31 []), .pair .eq (.ldr 0) (.wide 39 []), .pair .eq (.ldr 0) (.wide 57 []), .sel (.ldr 8) (.wide 57 []) (.wide 0 []), .sel (.ldr 7) (.wide 39 []) (.ldr 9), .sel (.ldr 6) (.ldr 0) (.ldr 10), .call 14692 [(.ldr 11)], .call 3624 [(.ldr 2), (.wide 9 []), (.ldr 1), (.wide 0 [])], .pair .bit_or (.ldr 5) (.wide 4 []), .call 19004 [(.ldr 12), (.ldr 13), (.ldr 14)], .pair .bit_and (.ldr 15) (.wide 65535 [])]
def source21580 : List (Row Arg) := [.pair .eq (.ref 3) (.imm 1), .sel (.ref 4) (.imm 2) (.imm 0), .pair .le (.ref 0) (.imm 31), .pair .eq (.ref 0) (.imm 39), .pair .eq (.ref 0) (.imm 57), .sel (.ref 8) (.imm 57) (.imm 0), .sel (.ref 7) (.imm 39) (.ref 9), .sel (.ref 6) (.ref 0) (.ref 10), .call 14692 [(.ref 11)], .call 3624 [(.ref 2), (.imm 9), (.ref 1), (.imm 0)], .pair .bit_or (.ref 5) (.imm 4), .call 19004 [(.ref 12), (.ref 13), (.ref 14)], .pair .bit_and (.ref 15) (.imm 65535)]
def machineProc21580 : Proc Load := ⟨4, native21580, (.ldr 16), 144⟩
def vmProc21580 : Proc Arg := ⟨4, source21580, (.ref 16), 144⟩
theorem checked21580 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native21580 (.ldr 16) =
      (vm calls (.ref 16) source21580 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native21580 (.ldr 16)
    source21580 (.ref 16) rfl rfl
#print axioms checked21580

def native21896 : List (Row Load) := [.pair .bit_and (.ldr 2) (.wide 7 []), .call 14692 [(.ldr 0)], .call 19004 [(.ldr 4), (.ldr 1), (.ldr 3)], .pair .eq (.ldr 5) (.wide 200 []), .call 14692 [(.wide 33 [])], .call 19004 [(.ldr 7), (.ldr 1), (.ldr 3)], .pair .eq (.ldr 8) (.wide 200 []), .call 14692 [(.wide 35 [])], .call 19004 [(.ldr 10), (.ldr 1), (.ldr 3)], .pair .eq (.ldr 11) (.wide 200 []), .call 14692 [(.wide 63 [])], .call 19004 [(.ldr 13), (.ldr 1), (.ldr 3)], .pair .eq (.ldr 14) (.wide 200 []), .pair .eq (.ldr 0) (.wide 22 []), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 9) (.wide 1 []) (.ldr 17), .pair .eq (.ldr 0) (.wide 62 []), .sel (.ldr 15) (.wide 1 []) (.wide 0 []), .sel (.ldr 19) (.ldr 20) (.wide 0 []), .sel (.ldr 16) (.ldr 18) (.ldr 21), .sel (.ldr 6) (.wide 1 []) (.ldr 22)]
def source21896 : List (Row Arg) := [.pair .bit_and (.ref 2) (.imm 7), .call 14692 [(.ref 0)], .call 19004 [(.ref 4), (.ref 1), (.ref 3)], .pair .eq (.ref 5) (.imm 200), .call 14692 [(.imm 33)], .call 19004 [(.ref 7), (.ref 1), (.ref 3)], .pair .eq (.ref 8) (.imm 200), .call 14692 [(.imm 35)], .call 19004 [(.ref 10), (.ref 1), (.ref 3)], .pair .eq (.ref 11) (.imm 200), .call 14692 [(.imm 63)], .call 19004 [(.ref 13), (.ref 1), (.ref 3)], .pair .eq (.ref 14) (.imm 200), .pair .eq (.ref 0) (.imm 22), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 9) (.imm 1) (.ref 17), .pair .eq (.ref 0) (.imm 62), .sel (.ref 15) (.imm 1) (.imm 0), .sel (.ref 19) (.ref 20) (.imm 0), .sel (.ref 16) (.ref 18) (.ref 21), .sel (.ref 6) (.imm 1) (.ref 22)]
def machineProc21896 : Proc Load := ⟨3, native21896, (.ldr 23), 208⟩
def vmProc21896 : Proc Arg := ⟨3, source21896, (.ref 23), 208⟩
theorem checked21896 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native21896 (.ldr 23) =
      (vm calls (.ref 23) source21896 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native21896 (.ldr 23)
    source21896 (.ref 23) rfl rfl
#print axioms checked21896

def native22372 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 2 []), .pair .bit_and (.ldr 3) (.wide 1 []), .pair .eq (.ldr 4) (.wide 0 []), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 5) (.wide 1 []) (.ldr 6), .pair .ushr (.ldr 0) (.wide 3 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .eq (.ldr 9) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 10) (.wide 1 []) (.ldr 11), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 7) (.ldr 13) (.wide 0 [])]
def source22372 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 2), .pair .bit_and (.ref 3) (.imm 1), .pair .eq (.ref 4) (.imm 0), .pair .eq (.ref 1) (.imm 1), .sel (.ref 5) (.imm 1) (.ref 6), .pair .ushr (.ref 0) (.imm 3), .pair .bit_and (.ref 8) (.imm 1), .pair .eq (.ref 9) (.imm 0), .pair .eq (.ref 2) (.imm 1), .sel (.ref 10) (.imm 1) (.ref 11), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 7) (.ref 13) (.imm 0)]
def machineProc22372 : Proc Load := ⟨3, native22372, (.ldr 14), 128⟩
def vmProc22372 : Proc Arg := ⟨3, source22372, (.ref 14), 128⟩
theorem checked22372 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native22372 (.ldr 14) =
      (vm calls (.ref 14) source22372 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native22372 (.ldr 14)
    source22372 (.ref 14) rfl rfl
#print axioms checked22372

def native22648 : List (Row Load) := [.pair .ge (.ldr 1) (.wide 1 []), .pair .le (.ldr 1) (.wide 6 []), .sel (.ldr 4) (.ldr 5) (.wide 0 []), .pair .ge (.ldr 3) (.wide 0 []), .pair .le (.ldr 3) (.wide 16384 []), .sel (.ldr 7) (.ldr 8) (.wide 0 []), .pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 12) (.wide 200 []) (.wide 401 []), .sel (.ldr 11) (.wide 200 []) (.ldr 13), .sel (.ldr 9) (.ldr 14) (.wide 413 []), .sel (.ldr 6) (.ldr 15) (.wide 400 []), .sel (.ldr 10) (.wide 400 []) (.ldr 16)]
def source22648 : List (Row Arg) := [.pair .ge (.ref 1) (.imm 1), .pair .le (.ref 1) (.imm 6), .sel (.ref 4) (.ref 5) (.imm 0), .pair .ge (.ref 3) (.imm 0), .pair .le (.ref 3) (.imm 16384), .sel (.ref 7) (.ref 8) (.imm 0), .pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 1), .sel (.ref 12) (.imm 200) (.imm 401), .sel (.ref 11) (.imm 200) (.ref 13), .sel (.ref 9) (.ref 14) (.imm 413), .sel (.ref 6) (.ref 15) (.imm 400), .sel (.ref 10) (.imm 400) (.ref 16)]
def machineProc22648 : Proc Load := ⟨4, native22648, (.ldr 17), 160⟩
def vmProc22648 : Proc Arg := ⟨4, source22648, (.ref 17), 160⟩
theorem checked22648 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native22648 (.ldr 17) =
      (vm calls (.ref 17) source22648 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native22648 (.ldr 17)
    source22648 (.ref 17) rfl rfl
#print axioms checked22648

def native22996 : List (Row Load) := [.pair .bit_xor (.ldr 0) (.ldr 1), .pair .wmul (.ldr 2) (.wide 435 [⟨2, 256⟩])]
def source22996 : List (Row Arg) := [.pair .bit_xor (.ref 0) (.ref 1), .pair .wmul (.ref 2) (.imm 1099511628211)]
def machineProc22996 : Proc Load := ⟨2, native22996, (.ldr 3), 48⟩
def vmProc22996 : Proc Arg := ⟨2, source22996, (.ref 3), 48⟩
theorem checked22996 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native22996 (.ldr 3) =
      (vm calls (.ref 3) source22996 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native22996 (.ldr 3)
    source22996 (.ref 3) rfl rfl
#print axioms checked22996

def native23064 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 1) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .wadd (.ldr 2) (.wide 40503 []), .pair .shl (.ldr 4) (.wide 1 []), .pair .shl (.ldr 6) (.wide 3 []), .pair .bit_xor (.ldr 8) (.ldr 9), .pair .bit_xor (.ldr 7) (.ldr 10), .pair .wmul (.ldr 11) (.wide 62557 [⟨1, 1126⟩]), .pair .ushr (.ldr 12) (.wide 16 []), .pair .bit_xor (.ldr 12) (.ldr 13), .pair .ushr (.ldr 14) (.wide 0 []), .pair .bit_and (.ldr 15) (.wide 65535 [])]
def source23064 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 1) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 3) (.imm 65535), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 5) (.imm 65535), .pair .wadd (.ref 2) (.imm 40503), .pair .shl (.ref 4) (.imm 1), .pair .shl (.ref 6) (.imm 3), .pair .bit_xor (.ref 8) (.ref 9), .pair .bit_xor (.ref 7) (.ref 10), .pair .wmul (.ref 11) (.imm 73856093), .pair .ushr (.ref 12) (.imm 16), .pair .bit_xor (.ref 12) (.ref 13), .pair .ushr (.ref 14) (.imm 0), .pair .bit_and (.ref 15) (.imm 65535)]
def machineProc23064 : Proc Load := ⟨1, native23064, (.ldr 16), 144⟩
def vmProc23064 : Proc Arg := ⟨1, source23064, (.ref 16), 144⟩
theorem checked23064 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native23064 (.ldr 16) =
      (vm calls (.ref 16) source23064 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native23064 (.ldr 16)
    source23064 (.ref 16) rfl rfl
#print axioms checked23064

def native23352 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 32767 []), .pair .bit_and (.ldr 1) (.wide 65535 []), .pair .bit_and (.ldr 2) (.wide 255 []), .pair .bit_and (.ldr 3) (.wide 511 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .ushr (.ldr 7) (.wide 1 []), .pair .bit_and (.ldr 4) (.wide 32767 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .shl (.ldr 11) (.wide 15 []), .pair .bit_or (.ldr 10) (.ldr 12), .pair .bit_and (.ldr 13) (.wide 65535 [⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .shl (.ldr 15) (.wide 16 []), .pair .bit_or (.ldr 14) (.ldr 16), .pair .bit_and (.ldr 17) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .shl (.ldr 19) (.wide 32 []), .pair .bit_or (.ldr 18) (.ldr 20), .pair .bit_and (.ldr 21) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 9) (.wide 255 []), .pair .shl (.ldr 23) (.wide 40 []), .pair .bit_or (.ldr 22) (.ldr 24), .call 23064 [(.ldr 25)], .pair .bit_and (.ldr 25) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩]), .pair .bit_and (.ldr 26) (.wide 65535 []), .pair .shl (.ldr 28) (.wide 48 []), .pair .bit_or (.ldr 27) (.ldr 29)]
def source23352 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 32767), .pair .bit_and (.ref 1) (.imm 65535), .pair .bit_and (.ref 2) (.imm 255), .pair .bit_and (.ref 3) (.imm 511), .pair .bit_and (.ref 7) (.imm 1), .pair .ushr (.ref 7) (.imm 1), .pair .bit_and (.ref 4) (.imm 18446744073709518847), .pair .bit_and (.ref 8) (.imm 1), .pair .shl (.ref 11) (.imm 15), .pair .bit_or (.ref 10) (.ref 12), .pair .bit_and (.ref 13) (.imm 18446744069414649855), .pair .bit_and (.ref 5) (.imm 65535), .pair .shl (.ref 15) (.imm 16), .pair .bit_or (.ref 14) (.ref 16), .pair .bit_and (.ref 17) (.imm 18446742978492891135), .pair .bit_and (.ref 6) (.imm 255), .pair .shl (.ref 19) (.imm 32), .pair .bit_or (.ref 18) (.ref 20), .pair .bit_and (.ref 21) (.imm 18446463698244468735), .pair .bit_and (.ref 9) (.imm 255), .pair .shl (.ref 23) (.imm 40), .pair .bit_or (.ref 22) (.ref 24), .call 23064 [(.ref 25)], .pair .bit_and (.ref 25) (.imm 281474976710655), .pair .bit_and (.ref 26) (.imm 65535), .pair .shl (.ref 28) (.imm 48), .pair .bit_or (.ref 27) (.ref 29)]
def machineProc23352 : Proc Load := ⟨4, native23352, (.ldr 30), 256⟩
def vmProc23352 : Proc Arg := ⟨4, source23352, (.ref 30), 256⟩
theorem checked23352 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 256 native23352 (.ldr 30) =
      (vm calls (.ref 30) source23352 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 256 native23352 (.ldr 30)
    source23352 (.ref 30) rfl rfl
#print axioms checked23352

def native23876 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 15 []), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 48 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .call 23064 [(.ldr 0)], .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 5) (.ldr 6), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.ldr 10) (.wide 0 []), .sel (.ldr 7) (.ldr 11) (.wide 0 [])]
def source23876 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 15), .pair .bit_and (.ref 2) (.imm 1), .pair .ushr (.ref 0) (.imm 48), .pair .bit_and (.ref 4) (.imm 65535), .call 23064 [(.ref 0)], .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 5) (.ref 6), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.ref 10) (.imm 0), .sel (.ref 7) (.ref 11) (.imm 0)]
def machineProc23876 : Proc Load := ⟨2, native23876, (.ldr 12), 112⟩
def vmProc23876 : Proc Arg := ⟨2, source23876, (.ref 12), 112⟩
theorem checked23876 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native23876 (.ldr 12) =
      (vm calls (.ref 12) source23876 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native23876 (.ldr 12)
    source23876 (.ref 12) rfl rfl
#print axioms checked23876

def native24120 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 32767 []), .pair .wadd (.ldr 1) (.wide 1 []), .pair .bit_and (.ldr 2) (.wide 32767 []), .pair .eq (.ldr 3) (.wide 0 []), .sel (.ldr 4) (.wide 1 []) (.ldr 3)]
def source24120 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 32767), .pair .wadd (.ref 1) (.imm 1), .pair .bit_and (.ref 2) (.imm 32767), .pair .eq (.ref 3) (.imm 0), .sel (.ref 4) (.imm 1) (.ref 3)]
def machineProc24120 : Proc Load := ⟨1, native24120, (.ldr 5), 64⟩
def vmProc24120 : Proc Arg := ⟨1, source24120, (.ref 5), 64⟩
theorem checked24120 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native24120 (.ldr 5) =
      (vm calls (.ref 5) source24120 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native24120 (.ldr 5)
    source24120 (.ref 5) rfl rfl
#print axioms checked24120

def native24240 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .sel (.ldr 1) (.wide 2 []) (.wide 1 [])]
def source24240 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .sel (.ref 1) (.imm 2) (.imm 1)]
def machineProc24240 : Proc Load := ⟨1, native24240, (.ldr 2), 32⟩
def vmProc24240 : Proc Arg := ⟨1, source24240, (.ref 2), 32⟩
theorem checked24240 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native24240 (.ldr 2) =
      (vm calls (.ref 2) source24240 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native24240 (.ldr 2)
    source24240 (.ref 2) rfl rfl
#print axioms checked24240

def native24312 : List (Row Load) := [.call 23876 [(.ldr 0), (.ldr 1)], .call 23876 [(.ldr 2), (.ldr 3)], .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 32767 []), .pair .ushr (.ldr 2) (.wide 0 []), .pair .bit_and (.ldr 8) (.wide 32767 []), .pair .wsub (.ldr 9) (.ldr 7), .pair .bit_and (.ldr 10) (.wide 32767 []), .pair .gt (.ldr 11) (.wide 0 []), .pair .lt (.ldr 11) (.wide 16384 []), .sel (.ldr 12) (.ldr 13) (.wide 0 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 5) (.wide 1 []), .sel (.ldr 14) (.wide 2 []) (.wide 1 []), .sel (.ldr 16) (.ldr 17) (.wide 1 []), .pair .eq (.ldr 5) (.wide 1 []), .sel (.ldr 19) (.wide 2 []) (.wide 0 []), .sel (.ldr 15) (.ldr 18) (.ldr 20)]
def source24312 : List (Row Arg) := [.call 23876 [(.ref 0), (.ref 1)], .call 23876 [(.ref 2), (.ref 3)], .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 6) (.imm 32767), .pair .ushr (.ref 2) (.imm 0), .pair .bit_and (.ref 8) (.imm 32767), .pair .wsub (.ref 9) (.ref 7), .pair .bit_and (.ref 10) (.imm 32767), .pair .gt (.ref 11) (.imm 0), .pair .lt (.ref 11) (.imm 16384), .sel (.ref 12) (.ref 13) (.imm 0), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 5) (.imm 1), .sel (.ref 14) (.imm 2) (.imm 1), .sel (.ref 16) (.ref 17) (.imm 1), .pair .eq (.ref 5) (.imm 1), .sel (.ref 19) (.imm 2) (.imm 0), .sel (.ref 15) (.ref 18) (.ref 20)]
def machineProc24312 : Proc Load := ⟨4, native24312, (.ldr 21), 192⟩
def vmProc24312 : Proc Arg := ⟨4, source24312, (.ref 21), 192⟩
theorem checked24312 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native24312 (.ldr 21) =
      (vm calls (.ref 21) source24312 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native24312 (.ldr 21)
    source24312 (.ref 21) rfl rfl
#print axioms checked24312

def native24708 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 17 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 18 []), .pair .bit_and (.ldr 10) (.wide 255 []), .pair .ge (.ldr 5) (.wide 2 []), .pair .le (.ldr 5) (.wide 124 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 13) (.ldr 14) (.wide 0 []), .sel (.ldr 12) (.ldr 15) (.wide 0 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 0 [⟨1, 64⟩]), .sel (.ldr 17) (.ldr 18) (.wide 0 []), .pair .le (.ldr 2) (.ldr 3), .pair .eq (.ldr 9) (.wide 1 []), .pair .lt (.ldr 11) (.wide 255 []), .sel (.ldr 21) (.wide 1 []) (.ldr 22), .sel (.ldr 20) (.ldr 23) (.wide 0 []), .pair .eq (.ldr 9) (.wide 1 []), .sel (.ldr 25) (.wide 200 []) (.wide 201 []), .sel (.ldr 24) (.ldr 26) (.wide 507 []), .sel (.ldr 19) (.ldr 27) (.wide 413 []), .sel (.ldr 16) (.ldr 28) (.wide 400 [])]
def source24708 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 0) (.imm 17), .pair .bit_and (.ref 8) (.imm 1), .pair .ushr (.ref 0) (.imm 18), .pair .bit_and (.ref 10) (.imm 255), .pair .ge (.ref 5) (.imm 2), .pair .le (.ref 5) (.imm 124), .pair .eq (.ref 7) (.imm 1), .sel (.ref 13) (.ref 14) (.imm 0), .sel (.ref 12) (.ref 15) (.imm 0), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 4194304), .sel (.ref 17) (.ref 18) (.imm 0), .pair .le (.ref 2) (.ref 3), .pair .eq (.ref 9) (.imm 1), .pair .lt (.ref 11) (.imm 255), .sel (.ref 21) (.imm 1) (.ref 22), .sel (.ref 20) (.ref 23) (.imm 0), .pair .eq (.ref 9) (.imm 1), .sel (.ref 25) (.imm 200) (.imm 201), .sel (.ref 24) (.ref 26) (.imm 507), .sel (.ref 19) (.ref 27) (.imm 413), .sel (.ref 16) (.ref 28) (.imm 400)]
def machineProc24708 : Proc Load := ⟨4, native24708, (.ldr 29), 256⟩
def vmProc24708 : Proc Arg := ⟨4, source24708, (.ref 29), 256⟩
theorem checked24708 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 256 native24708 (.ldr 29) =
      (vm calls (.ref 29) source24708 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 256 native24708 (.ldr 29)
    source24708 (.ref 29) rfl rfl
#print axioms checked24708

def native25276 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 2 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .eq (.ldr 5) (.ldr 7), .pair .eq (.ldr 5) (.wide 0 []), .pair .eq (.ldr 1) (.ldr 2), .sel (.ldr 11) (.wide 1 []) (.ldr 12), .sel (.ldr 10) (.ldr 13) (.wide 0 []), .pair .eq (.ldr 7) (.wide 1 []), .pair .eq (.ldr 9) (.wide 0 []), .pair .eq (.ldr 2) (.ldr 3), .sel (.ldr 16) (.ldr 17) (.wide 0 []), .pair .eq (.ldr 9) (.wide 1 []), .sel (.ldr 15) (.ldr 18) (.ldr 19), .sel (.ldr 20) (.wide 1 []) (.wide 0 []), .sel (.ldr 14) (.wide 1 []) (.ldr 21)]
def source25276 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 1), .pair .ushr (.ref 0) (.imm 1), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 0) (.imm 2), .pair .bit_and (.ref 8) (.imm 1), .pair .eq (.ref 5) (.ref 7), .pair .eq (.ref 5) (.imm 0), .pair .eq (.ref 1) (.ref 2), .sel (.ref 11) (.imm 1) (.ref 12), .sel (.ref 10) (.ref 13) (.imm 0), .pair .eq (.ref 7) (.imm 1), .pair .eq (.ref 9) (.imm 0), .pair .eq (.ref 2) (.ref 3), .sel (.ref 16) (.ref 17) (.imm 0), .pair .eq (.ref 9) (.imm 1), .sel (.ref 15) (.ref 18) (.ref 19), .sel (.ref 20) (.imm 1) (.imm 0), .sel (.ref 14) (.imm 1) (.ref 21)]
def machineProc25276 : Proc Load := ⟨4, native25276, (.ldr 22), 192⟩
def vmProc25276 : Proc Arg := ⟨4, source25276, (.ref 22), 192⟩
theorem checked25276 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native25276 (.ldr 22) =
      (vm calls (.ref 22) source25276 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native25276 (.ldr 22)
    source25276 (.ref 22) rfl rfl
#print axioms checked25276

def native25696 : List (Row Load) := [.pair .eq (.ldr 2) (.wide 1 []), .pair .le (.ldr 0) (.wide 64 []), .pair .le (.ldr 1) (.wide 0 [⟨1, 48⟩]), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 4) (.ldr 6) (.wide 0 []), .sel (.ldr 3) (.wide 1 []) (.ldr 7)]
def source25696 : List (Row Arg) := [.pair .eq (.ref 2) (.imm 1), .pair .le (.ref 0) (.imm 64), .pair .le (.ref 1) (.imm 3145728), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 4) (.ref 6) (.imm 0), .sel (.ref 3) (.imm 1) (.ref 7)]
def machineProc25696 : Proc Load := ⟨3, native25696, (.ldr 8), 80⟩
def vmProc25696 : Proc Arg := ⟨3, source25696, (.ref 8), 80⟩
theorem checked25696 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native25696 (.ldr 8) =
      (vm calls (.ref 8) source25696 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native25696 (.ldr 8)
    source25696 (.ref 8) rfl rfl
#print axioms checked25696

def native25868 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 0 []), .pair .lt (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 32767⟩]), .pair .wadd (.ldr 0) (.wide 1 []), .sel (.ldr 2) (.ldr 3) (.wide 0 []), .sel (.ldr 1) (.ldr 4) (.wide 0 [])]
def source25868 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 0), .pair .lt (.ref 0) (.imm 9223372036854775807), .pair .wadd (.ref 0) (.imm 1), .sel (.ref 2) (.ref 3) (.imm 0), .sel (.ref 1) (.ref 4) (.imm 0)]
def machineProc25868 : Proc Load := ⟨1, native25868, (.ldr 5), 64⟩
def vmProc25868 : Proc Arg := ⟨1, source25868, (.ref 5), 64⟩
theorem checked25868 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native25868 (.ldr 5) =
      (vm calls (.ref 5) source25868 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native25868 (.ldr 5)
    source25868 (.ref 5) rfl rfl
#print axioms checked25868

def native26012 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 1) (.ldr 2), .pair .ge (.ldr 3) (.wide 0 []), .pair .le (.ldr 3) (.wide 0 [⟨1, 94⟩]), .pair .bit_and (.ldr 3) (.wide 7 []), .pair .eq (.ldr 8) (.wide 0 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 7) (.ldr 10) (.wide 0 []), .sel (.ldr 6) (.ldr 11) (.wide 0 []), .sel (.ldr 5) (.ldr 12) (.wide 0 []), .sel (.ldr 4) (.ldr 13) (.wide 0 [])]
def source26012 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 1) (.ref 2), .pair .ge (.ref 3) (.imm 0), .pair .le (.ref 3) (.imm 6160384), .pair .bit_and (.ref 3) (.imm 7), .pair .eq (.ref 8) (.imm 0), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 7) (.ref 10) (.imm 0), .sel (.ref 6) (.ref 11) (.imm 0), .sel (.ref 5) (.ref 12) (.imm 0), .sel (.ref 4) (.ref 13) (.imm 0)]
def machineProc26012 : Proc Load := ⟨4, native26012, (.ldr 14), 128⟩
def vmProc26012 : Proc Arg := ⟨4, source26012, (.ref 14), 128⟩
theorem checked26012 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native26012 (.ldr 14) =
      (vm calls (.ref 14) source26012 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native26012 (.ldr 14)
    source26012 (.ref 14) rfl rfl
#print axioms checked26012

def native26292 : List (Row Load) := [.pair .ge (.ldr 3) (.wide 0 []), .pair .le (.ldr 3) (.wide 0 [⟨1, 94⟩]), .pair .bit_and (.ldr 3) (.wide 7 []), .pair .eq (.ldr 6) (.wide 0 []), .sel (.ldr 5) (.ldr 7) (.wide 0 []), .sel (.ldr 4) (.ldr 8) (.wide 0 []), .pair .ge (.ldr 0) (.wide 0 []), .pair .le (.ldr 0) (.ldr 3), .pair .bit_and (.ldr 0) (.wide 7 []), .pair .eq (.ldr 12) (.wide 0 []), .sel (.ldr 11) (.ldr 13) (.wide 0 []), .sel (.ldr 10) (.ldr 14) (.wide 0 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.ldr 2), .sel (.ldr 16) (.ldr 17) (.wide 0 []), .pair .wsub (.ldr 3) (.ldr 0), .pair .le (.ldr 1) (.ldr 19), .sel (.ldr 20) (.wide 1 []) (.wide 0 []), .sel (.ldr 18) (.ldr 21) (.wide 0 []), .sel (.ldr 15) (.ldr 22) (.wide 0 []), .sel (.ldr 9) (.ldr 23) (.wide 0 [])]
def source26292 : List (Row Arg) := [.pair .ge (.ref 3) (.imm 0), .pair .le (.ref 3) (.imm 6160384), .pair .bit_and (.ref 3) (.imm 7), .pair .eq (.ref 6) (.imm 0), .sel (.ref 5) (.ref 7) (.imm 0), .sel (.ref 4) (.ref 8) (.imm 0), .pair .ge (.ref 0) (.imm 0), .pair .le (.ref 0) (.ref 3), .pair .bit_and (.ref 0) (.imm 7), .pair .eq (.ref 12) (.imm 0), .sel (.ref 11) (.ref 13) (.imm 0), .sel (.ref 10) (.ref 14) (.imm 0), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.ref 2), .sel (.ref 16) (.ref 17) (.imm 0), .pair .wsub (.ref 3) (.ref 0), .pair .le (.ref 1) (.ref 19), .sel (.ref 20) (.imm 1) (.imm 0), .sel (.ref 18) (.ref 21) (.imm 0), .sel (.ref 15) (.ref 22) (.imm 0), .sel (.ref 9) (.ref 23) (.imm 0)]
def machineProc26292 : Proc Load := ⟨4, native26292, (.ldr 24), 208⟩
def vmProc26292 : Proc Arg := ⟨4, source26292, (.ref 24), 208⟩
theorem checked26292 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native26292 (.ldr 24) =
      (vm calls (.ref 24) source26292 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native26292 (.ldr 24)
    source26292 (.ref 24) rfl rfl
#print axioms checked26292

def native26780 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 3) (.wide 0 []), .pair .wadd (.ldr 0) (.ldr 1), .pair .le (.ldr 6) (.ldr 2), .pair .wadd (.ldr 2) (.ldr 3), .pair .le (.ldr 8) (.ldr 0), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 7) (.wide 1 []) (.ldr 10), .sel (.ldr 5) (.wide 1 []) (.ldr 11), .sel (.ldr 4) (.wide 1 []) (.ldr 12)]
def source26780 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 3) (.imm 0), .pair .wadd (.ref 0) (.ref 1), .pair .le (.ref 6) (.ref 2), .pair .wadd (.ref 2) (.ref 3), .pair .le (.ref 8) (.ref 0), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 7) (.imm 1) (.ref 10), .sel (.ref 5) (.imm 1) (.ref 11), .sel (.ref 4) (.imm 1) (.ref 12)]
def machineProc26780 : Proc Load := ⟨4, native26780, (.ldr 13), 128⟩
def vmProc26780 : Proc Arg := ⟨4, source26780, (.ref 13), 128⟩
theorem checked26780 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native26780 (.ldr 13) =
      (vm calls (.ref 13) source26780 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native26780 (.ldr 13)
    source26780 (.ref 13) rfl rfl
#print axioms checked26780

def native27028 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 15 []), .pair .ge (.ldr 2) (.wide 2 []), .pair .le (.ldr 2) (.wide 124 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.ldr 10) (.wide 0 []), .sel (.ldr 7) (.ldr 11) (.wide 0 []), .sel (.ldr 6) (.ldr 12) (.wide 0 []), .sel (.ldr 5) (.ldr 13) (.wide 0 []), .sel (.ldr 4) (.ldr 14) (.wide 0 [])]
def source27028 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 15), .pair .ge (.ref 2) (.imm 2), .pair .le (.ref 2) (.imm 124), .pair .eq (.ref 3) (.imm 1), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.ref 10) (.imm 0), .sel (.ref 7) (.ref 11) (.imm 0), .sel (.ref 6) (.ref 12) (.imm 0), .sel (.ref 5) (.ref 13) (.imm 0), .sel (.ref 4) (.ref 14) (.imm 0)]
def machineProc27028 : Proc Load := ⟨4, native27028, (.ldr 15), 144⟩
def vmProc27028 : Proc Arg := ⟨4, source27028, (.ref 15), 144⟩
theorem checked27028 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native27028 (.ldr 15) =
      (vm calls (.ref 15) source27028 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native27028 (.ldr 15)
    source27028 (.ref 15) rfl rfl
#print axioms checked27028

def native27332 : List (Row Load) := [.pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 16 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .eq (.ldr 8) (.wide 1 []), .pair .ge (.ldr 5) (.wide 1 []), .pair .le (.ldr 5) (.wide 64 []), .pair .ge (.ldr 2) (.wide 1 []), .pair .le (.ldr 2) (.ldr 3), .sel (.ldr 13) (.wide 1 []) (.wide 0 []), .sel (.ldr 12) (.ldr 14) (.wide 0 []), .sel (.ldr 11) (.ldr 15) (.wide 0 []), .sel (.ldr 10) (.ldr 16) (.wide 0 []), .sel (.ldr 9) (.ldr 17) (.wide 0 []), .sel (.ldr 6) (.ldr 18) (.wide 0 [])]
def source27332 : List (Row Arg) := [.pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .eq (.ref 0) (.imm 1), .pair .ushr (.ref 1) (.imm 16), .pair .bit_and (.ref 7) (.imm 1), .pair .eq (.ref 8) (.imm 1), .pair .ge (.ref 5) (.imm 1), .pair .le (.ref 5) (.imm 64), .pair .ge (.ref 2) (.imm 1), .pair .le (.ref 2) (.ref 3), .sel (.ref 13) (.imm 1) (.imm 0), .sel (.ref 12) (.ref 14) (.imm 0), .sel (.ref 11) (.ref 15) (.imm 0), .sel (.ref 10) (.ref 16) (.imm 0), .sel (.ref 9) (.ref 17) (.imm 0), .sel (.ref 6) (.ref 18) (.imm 0)]
def machineProc27332 : Proc Load := ⟨4, native27332, (.ldr 19), 176⟩
def vmProc27332 : Proc Arg := ⟨4, source27332, (.ref 19), 176⟩
theorem checked27332 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native27332 (.ldr 19) =
      (vm calls (.ref 19) source27332 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native27332 (.ldr 19)
    source27332 (.ref 19) rfl rfl
#print axioms checked27332

def native27700 : List (Row Load) := [.pair .ushr (.ldr 2) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .ge (.ldr 1) (.wide 1 []), .pair .le (.ldr 1) (.wide 8 []), .pair .ushr (.ldr 2) (.wide 16 []), .pair .bit_and (.ldr 9) (.wide 3 []), .pair .eq (.ldr 10) (.wide 3 []), .pair .ge (.ldr 5) (.wide 6 []), .pair .le (.ldr 5) (.wide 63 []), .pair .ushr (.ldr 3) (.wide 0 []), .pair .bit_and (.ldr 14) (.wide 65535 [⟨1, 65535⟩]), .pair .le (.ldr 15) (.wide 63 []), .pair .ushr (.ldr 3) (.wide 32 []), .pair .bit_and (.ldr 17) (.wide 65535 [⟨1, 65535⟩]), .pair .le (.ldr 18) (.wide 255 []), .sel (.ldr 19) (.wide 1 []) (.wide 0 []), .sel (.ldr 16) (.ldr 20) (.wide 0 []), .sel (.ldr 13) (.ldr 21) (.wide 0 []), .sel (.ldr 12) (.ldr 22) (.wide 0 []), .sel (.ldr 11) (.ldr 23) (.wide 0 []), .sel (.ldr 8) (.ldr 24) (.wide 0 []), .sel (.ldr 7) (.ldr 25) (.wide 0 []), .sel (.ldr 6) (.ldr 26) (.wide 0 [])]
def source27700 : List (Row Arg) := [.pair .ushr (.ref 2) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .eq (.ref 0) (.imm 1), .pair .ge (.ref 1) (.imm 1), .pair .le (.ref 1) (.imm 8), .pair .ushr (.ref 2) (.imm 16), .pair .bit_and (.ref 9) (.imm 3), .pair .eq (.ref 10) (.imm 3), .pair .ge (.ref 5) (.imm 6), .pair .le (.ref 5) (.imm 63), .pair .ushr (.ref 3) (.imm 0), .pair .bit_and (.ref 14) (.imm 4294967295), .pair .le (.ref 15) (.imm 63), .pair .ushr (.ref 3) (.imm 32), .pair .bit_and (.ref 17) (.imm 4294967295), .pair .le (.ref 18) (.imm 255), .sel (.ref 19) (.imm 1) (.imm 0), .sel (.ref 16) (.ref 20) (.imm 0), .sel (.ref 13) (.ref 21) (.imm 0), .sel (.ref 12) (.ref 22) (.imm 0), .sel (.ref 11) (.ref 23) (.imm 0), .sel (.ref 8) (.ref 24) (.imm 0), .sel (.ref 7) (.ref 25) (.imm 0), .sel (.ref 6) (.ref 26) (.imm 0)]
def machineProc27700 : Proc Load := ⟨4, native27700, (.ldr 27), 240⟩
def vmProc27700 : Proc Arg := ⟨4, source27700, (.ref 27), 240⟩
theorem checked27700 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native27700 (.ldr 27) =
      (vm calls (.ref 27) source27700 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native27700 (.ldr 27)
    source27700 (.ref 27) rfl rfl
#print axioms checked27700

def native28228 : List (Row Load) := [.pair .le (.ldr 0) (.ldr 1), .pair .wsub (.ldr 0) (.wide 1 []), .pair .wsub (.ldr 3) (.ldr 1), .pair .bit_and (.ldr 4) (.wide 63 []), .pair .wsub (.ldr 0) (.ldr 5), .sel (.ldr 2) (.wide 0 []) (.ldr 6)]
def source28228 : List (Row Arg) := [.pair .le (.ref 0) (.ref 1), .pair .wsub (.ref 0) (.imm 1), .pair .wsub (.ref 3) (.ref 1), .pair .bit_and (.ref 4) (.imm 63), .pair .wsub (.ref 0) (.ref 5), .sel (.ref 2) (.imm 0) (.ref 6)]
def machineProc28228 : Proc Load := ⟨2, native28228, (.ldr 7), 80⟩
def vmProc28228 : Proc Arg := ⟨2, source28228, (.ref 7), 80⟩
theorem checked28228 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native28228 (.ldr 7) =
      (vm calls (.ref 7) source28228 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native28228 (.ldr 7)
    source28228 (.ref 7) rfl rfl
#print axioms checked28228

def native28368 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 4 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 6 []), .pair .eq (.ldr 0) (.wide 2 []), .sel (.ldr 5) (.wide 2 []) (.wide 1 []), .sel (.ldr 4) (.wide 3 []) (.ldr 6), .sel (.ldr 3) (.wide 4 []) (.ldr 7), .sel (.ldr 2) (.wide 5 []) (.ldr 8), .sel (.ldr 1) (.wide 6 []) (.ldr 9)]
def source28368 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 4), .pair .eq (.ref 0) (.imm 3), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 6), .pair .eq (.ref 0) (.imm 2), .sel (.ref 5) (.imm 2) (.imm 1), .sel (.ref 4) (.imm 3) (.ref 6), .sel (.ref 3) (.imm 4) (.ref 7), .sel (.ref 2) (.imm 5) (.ref 8), .sel (.ref 1) (.imm 6) (.ref 9)]
def machineProc28368 : Proc Load := ⟨1, native28368, (.ldr 10), 96⟩
def vmProc28368 : Proc Arg := ⟨1, source28368, (.ref 10), 96⟩
theorem checked28368 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native28368 (.ldr 10) =
      (vm calls (.ref 10) source28368 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native28368 (.ldr 10)
    source28368 (.ref 10) rfl rfl
#print axioms checked28368

def native28616 : List (Row Load) := [.call 28368 [(.ldr 0)], .call 28368 [(.ldr 1)], .pair .ge (.ldr 2) (.ldr 3), .sel (.ldr 4) (.ldr 0) (.ldr 1), .pair .eq (.ldr 5) (.wide 7 []), .sel (.ldr 6) (.wide 2 []) (.ldr 5)]
def source28616 : List (Row Arg) := [.call 28368 [(.ref 0)], .call 28368 [(.ref 1)], .pair .ge (.ref 2) (.ref 3), .sel (.ref 4) (.ref 0) (.ref 1), .pair .eq (.ref 5) (.imm 7), .sel (.ref 6) (.imm 2) (.ref 5)]
def machineProc28616 : Proc Load := ⟨2, native28616, (.ldr 7), 80⟩
def vmProc28616 : Proc Arg := ⟨2, source28616, (.ref 7), 80⟩
theorem checked28616 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native28616 (.ldr 7) =
      (vm calls (.ref 7) source28616 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native28616 (.ldr 7)
    source28616 (.ref 7) rfl rfl
#print axioms checked28616

def native28768 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .gt (.ldr 2) (.ldr 0), .sel (.ldr 6) (.wide 2 []) (.wide 1 []), .sel (.ldr 5) (.ldr 7) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 9) (.wide 2 []) (.wide 0 []), .sel (.ldr 4) (.ldr 8) (.ldr 10)]
def source28768 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 3) (.imm 1), .pair .gt (.ref 2) (.ref 0), .sel (.ref 6) (.imm 2) (.imm 1), .sel (.ref 5) (.ref 7) (.imm 1), .pair .eq (.ref 3) (.imm 1), .sel (.ref 9) (.imm 2) (.imm 0), .sel (.ref 4) (.ref 8) (.ref 10)]
def machineProc28768 : Proc Load := ⟨4, native28768, (.ldr 11), 112⟩
def vmProc28768 : Proc Arg := ⟨4, source28768, (.ref 11), 112⟩
theorem checked28768 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native28768 (.ldr 11) =
      (vm calls (.ref 11) source28768 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native28768 (.ldr 11)
    source28768 (.ref 11) rfl rfl
#print axioms checked28768

def native28984 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 2) (.wide 0 []), .sel (.ldr 5) (.wide 0 []) (.wide 1538 []), .pair .eq (.ldr 1) (.wide 2 []), .pair .eq (.ldr 0) (.wide 1 []), .sel (.ldr 8) (.wide 1 []) (.wide 2 []), .sel (.ldr 7) (.ldr 9) (.wide 1538 []), .sel (.ldr 4) (.ldr 6) (.ldr 10), .sel (.ldr 3) (.wide 0 []) (.ldr 11)]
def source28984 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 2) (.imm 0), .sel (.ref 5) (.imm 0) (.imm 1538), .pair .eq (.ref 1) (.imm 2), .pair .eq (.ref 0) (.imm 1), .sel (.ref 8) (.imm 1) (.imm 2), .sel (.ref 7) (.ref 9) (.imm 1538), .sel (.ref 4) (.ref 6) (.ref 10), .sel (.ref 3) (.imm 0) (.ref 11)]
def machineProc28984 : Proc Load := ⟨3, native28984, (.ldr 12), 112⟩
def vmProc28984 : Proc Arg := ⟨3, source28984, (.ref 12), 112⟩
theorem checked28984 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native28984 (.ldr 12) =
      (vm calls (.ref 12) source28984 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native28984 (.ldr 12)
    source28984 (.ref 12) rfl rfl
#print axioms checked28984

def native29240 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 1) (.wide 65535 []), .pair .wadd (.ldr 2) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 48 []), .pair .bit_and (.ldr 4) (.wide 15 []), .pair .eq (.ldr 5) (.wide 0 []), .pair .lt (.ldr 3) (.wide 2 []), .pair .lt (.ldr 3) (.wide 16 []), .sel (.ldr 8) (.ldr 3) (.wide 16 []), .sel (.ldr 7) (.wide 0 []) (.ldr 9), .sel (.ldr 6) (.ldr 10) (.wide 0 [])]
def source29240 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 1) (.imm 65535), .pair .wadd (.ref 2) (.imm 1), .pair .ushr (.ref 0) (.imm 48), .pair .bit_and (.ref 4) (.imm 15), .pair .eq (.ref 5) (.imm 0), .pair .lt (.ref 3) (.imm 2), .pair .lt (.ref 3) (.imm 16), .sel (.ref 8) (.ref 3) (.imm 16), .sel (.ref 7) (.imm 0) (.ref 9), .sel (.ref 6) (.ref 10) (.imm 0)]
def machineProc29240 : Proc Load := ⟨1, native29240, (.ldr 11), 112⟩
def vmProc29240 : Proc Arg := ⟨1, source29240, (.ref 11), 112⟩
theorem checked29240 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native29240 (.ldr 11) =
      (vm calls (.ref 11) source29240 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native29240 (.ldr 11)
    source29240 (.ref 11) rfl rfl
#print axioms checked29240

def native29480 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 15 []), .pair .shl (.wide 4 []) (.ldr 3), .pair .wmul (.wide 3 []) (.ldr 4), .pair .wadd (.ldr 5) (.wide 4 []), .pair .wadd (.wide 4096 []) (.ldr 6), .pair .le (.ldr 7) (.ldr 1), .pair .le (.ldr 7) (.ldr 2), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.ldr 10) (.wide 0 [])]
def source29480 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 15), .pair .shl (.imm 4) (.ref 3), .pair .wmul (.imm 3) (.ref 4), .pair .wadd (.ref 5) (.imm 4), .pair .wadd (.imm 4096) (.ref 6), .pair .le (.ref 7) (.ref 1), .pair .le (.ref 7) (.ref 2), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.ref 10) (.imm 0)]
def machineProc29480 : Proc Load := ⟨3, native29480, (.ldr 11), 112⟩
def vmProc29480 : Proc Arg := ⟨3, source29480, (.ref 11), 112⟩
theorem checked29480 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native29480 (.ldr 11) =
      (vm calls (.ref 11) source29480 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native29480 (.ldr 11)
    source29480 (.ref 11) rfl rfl
#print axioms checked29480

def native29684 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .eq (.ldr 5) (.ldr 1), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 7) (.wide 65535 []), .pair .eq (.ldr 8) (.ldr 2), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 10) (.wide 65535 []), .pair .lt (.ldr 11) (.ldr 3), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 9) (.ldr 13) (.wide 0 []), .sel (.ldr 6) (.ldr 14) (.wide 0 [])]
def source29684 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 4) (.imm 65535), .pair .eq (.ref 5) (.ref 1), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 7) (.imm 65535), .pair .eq (.ref 8) (.ref 2), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 10) (.imm 65535), .pair .lt (.ref 11) (.ref 3), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 9) (.ref 13) (.imm 0), .sel (.ref 6) (.ref 14) (.imm 0)]
def machineProc29684 : Proc Load := ⟨4, native29684, (.ldr 15), 144⟩
def vmProc29684 : Proc Arg := ⟨4, source29684, (.ref 15), 144⟩
theorem checked29684 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native29684 (.ldr 15) =
      (vm calls (.ref 15) source29684 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native29684 (.ldr 15)
    source29684 (.ref 15) rfl rfl
#print axioms checked29684

def native29952 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 1 []), .pair .ge (.ldr 0) (.wide 0 [⟨1, 2⟩]), .pair .le (.ldr 0) (.wide 65528 [⟨1, 5⟩]), .pair .bit_and (.ldr 0) (.wide 7 []), .pair .eq (.ldr 5) (.wide 0 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 4) (.ldr 7) (.wide 0 []), .sel (.ldr 3) (.ldr 8) (.wide 0 []), .sel (.ldr 2) (.ldr 9) (.wide 0 [])]
def source29952 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 1), .pair .ge (.ref 0) (.imm 131072), .pair .le (.ref 0) (.imm 393208), .pair .bit_and (.ref 0) (.imm 7), .pair .eq (.ref 5) (.imm 0), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 4) (.ref 7) (.imm 0), .sel (.ref 3) (.ref 8) (.imm 0), .sel (.ref 2) (.ref 9) (.imm 0)]
def machineProc29952 : Proc Load := ⟨2, native29952, (.ldr 10), 96⟩
def vmProc29952 : Proc Arg := ⟨2, source29952, (.ref 10), 96⟩
theorem checked29952 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native29952 (.ldr 10) =
      (vm calls (.ref 10) source29952 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native29952 (.ldr 10)
    source29952 (.ref 10) rfl rfl
#print axioms checked29952

def native30184 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 7) (.wide 0 [⟨1, 1⟩]), .pair .ge (.ldr 5) (.wide 92 []), .pair .le (.ldr 5) (.wide 512 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 2 []), .pair .eq (.ldr 3) (.wide 128 [⟨2, 128⟩]), .sel (.ldr 13) (.wide 1 []) (.wide 0 []), .sel (.ldr 12) (.ldr 14) (.wide 0 []), .sel (.ldr 11) (.ldr 15) (.wide 0 []), .sel (.ldr 10) (.ldr 16) (.wide 0 []), .sel (.ldr 9) (.ldr 17) (.wide 0 []), .sel (.ldr 8) (.ldr 18) (.wide 0 [])]
def source30184 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 4) (.imm 4294967295), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 6) (.imm 4294967295), .pair .eq (.ref 7) (.imm 65536), .pair .ge (.ref 5) (.imm 92), .pair .le (.ref 5) (.imm 512), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 2), .pair .eq (.ref 3) (.imm 549755814016), .sel (.ref 13) (.imm 1) (.imm 0), .sel (.ref 12) (.ref 14) (.imm 0), .sel (.ref 11) (.ref 15) (.imm 0), .sel (.ref 10) (.ref 16) (.imm 0), .sel (.ref 9) (.ref 17) (.imm 0), .sel (.ref 8) (.ref 18) (.imm 0)]
def machineProc30184 : Proc Load := ⟨4, native30184, (.ldr 19), 176⟩
def vmProc30184 : Proc Arg := ⟨4, source30184, (.ref 19), 176⟩
theorem checked30184 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native30184 (.ldr 19) =
      (vm calls (.ref 19) source30184 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native30184 (.ldr 19)
    source30184 (.ref 19) rfl rfl
#print axioms checked30184

def native30568 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 34 []), .pair .le (.ldr 0) (.wide 0 [⟨1, 2⟩]), .pair .ge (.ldr 1) (.wide 65535 [⟨1, 5⟩]), .pair .lt (.ldr 1) (.ldr 2), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 5) (.ldr 7) (.wide 0 []), .sel (.ldr 4) (.ldr 8) (.wide 0 []), .sel (.ldr 3) (.ldr 9) (.wide 0 [])]
def source30568 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 34), .pair .le (.ref 0) (.imm 131072), .pair .ge (.ref 1) (.imm 393215), .pair .lt (.ref 1) (.ref 2), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 5) (.ref 7) (.imm 0), .sel (.ref 4) (.ref 8) (.imm 0), .sel (.ref 3) (.ref 9) (.imm 0)]
def machineProc30568 : Proc Load := ⟨3, native30568, (.ldr 10), 96⟩
def vmProc30568 : Proc Arg := ⟨3, source30568, (.ref 10), 96⟩
theorem checked30568 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native30568 (.ldr 10) =
      (vm calls (.ref 10) source30568 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native30568 (.ldr 10)
    source30568 (.ref 10) rfl rfl
#print axioms checked30568

def native30788 : List (Row Load) := [.pair .le (.ldr 0) (.ldr 1), .pair .lt (.ldr 1) (.wide 0 [⟨1, 2⟩]), .pair .ge (.ldr 0) (.wide 0 [⟨1, 6⟩]), .sel (.ldr 4) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.wide 1 []) (.ldr 5), .sel (.ldr 2) (.ldr 6) (.wide 0 [])]
def source30788 : List (Row Arg) := [.pair .le (.ref 0) (.ref 1), .pair .lt (.ref 1) (.imm 131072), .pair .ge (.ref 0) (.imm 393216), .sel (.ref 4) (.imm 1) (.imm 0), .sel (.ref 3) (.imm 1) (.ref 5), .sel (.ref 2) (.ref 6) (.imm 0)]
def machineProc30788 : Proc Load := ⟨2, native30788, (.ldr 7), 80⟩
def vmProc30788 : Proc Arg := ⟨2, source30788, (.ref 7), 80⟩
theorem checked30788 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native30788 (.ldr 7) =
      (vm calls (.ref 7) source30788 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native30788 (.ldr 7)
    source30788 (.ref 7) rfl rfl
#print axioms checked30788

def native30960 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 255 []), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .eq (.ldr 3) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 1 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .eq (.ldr 6) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 2 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .eq (.ldr 9) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 3 []), .pair .bit_and (.ldr 11) (.wide 1 []), .pair .eq (.ldr 12) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 4 []), .pair .bit_and (.ldr 14) (.wide 1 []), .pair .eq (.ldr 15) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 5 []), .pair .bit_and (.ldr 17) (.wide 1 []), .pair .eq (.ldr 18) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 6 []), .pair .bit_and (.ldr 20) (.wide 1 []), .pair .eq (.ldr 21) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 7 []), .pair .bit_and (.ldr 23) (.wide 1 []), .pair .eq (.ldr 24) (.wide 0 []), .sel (.ldr 25) (.wide 7 []) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .sel (.ldr 22) (.wide 6 []) (.ldr 26), .sel (.ldr 19) (.wide 5 []) (.ldr 27), .sel (.ldr 16) (.wide 4 []) (.ldr 28), .sel (.ldr 13) (.wide 3 []) (.ldr 29), .sel (.ldr 10) (.wide 2 []) (.ldr 30), .sel (.ldr 7) (.wide 1 []) (.ldr 31), .sel (.ldr 4) (.wide 0 []) (.ldr 32)]
def source30960 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 255), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 2) (.imm 1), .pair .eq (.ref 3) (.imm 0), .pair .ushr (.ref 1) (.imm 1), .pair .bit_and (.ref 5) (.imm 1), .pair .eq (.ref 6) (.imm 0), .pair .ushr (.ref 1) (.imm 2), .pair .bit_and (.ref 8) (.imm 1), .pair .eq (.ref 9) (.imm 0), .pair .ushr (.ref 1) (.imm 3), .pair .bit_and (.ref 11) (.imm 1), .pair .eq (.ref 12) (.imm 0), .pair .ushr (.ref 1) (.imm 4), .pair .bit_and (.ref 14) (.imm 1), .pair .eq (.ref 15) (.imm 0), .pair .ushr (.ref 1) (.imm 5), .pair .bit_and (.ref 17) (.imm 1), .pair .eq (.ref 18) (.imm 0), .pair .ushr (.ref 1) (.imm 6), .pair .bit_and (.ref 20) (.imm 1), .pair .eq (.ref 21) (.imm 0), .pair .ushr (.ref 1) (.imm 7), .pair .bit_and (.ref 23) (.imm 1), .pair .eq (.ref 24) (.imm 0), .sel (.ref 25) (.imm 7) (.imm 18446744073709551615), .sel (.ref 22) (.imm 6) (.ref 26), .sel (.ref 19) (.imm 5) (.ref 27), .sel (.ref 16) (.imm 4) (.ref 28), .sel (.ref 13) (.imm 3) (.ref 29), .sel (.ref 10) (.imm 2) (.ref 30), .sel (.ref 7) (.imm 1) (.ref 31), .sel (.ref 4) (.imm 0) (.ref 32)]
def machineProc30960 : Proc Load := ⟨1, native30960, (.ldr 33), 288⟩
def vmProc30960 : Proc Arg := ⟨1, source30960, (.ref 33), 288⟩
theorem checked30960 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 288 native30960 (.ldr 33) =
      (vm calls (.ref 33) source30960 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 288 native30960 (.ldr 33)
    source30960 (.ref 33) rfl rfl
#print axioms checked30960

def native31624 : List (Row Load) := [.pair .lt (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .gt (.ldr 1) (.wide 7 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .shl (.wide 1 []) (.ldr 1), .pair .bit_or (.ldr 6) (.ldr 7), .sel (.ldr 4) (.ldr 5) (.ldr 8), .sel (.ldr 2) (.ldr 3) (.ldr 9)]
def source31624 : List (Row Arg) := [.pair .lt (.ref 1) (.imm 0), .pair .bit_and (.ref 0) (.imm 255), .pair .gt (.ref 1) (.imm 7), .pair .bit_and (.ref 0) (.imm 255), .pair .bit_and (.ref 0) (.imm 255), .pair .shl (.imm 1) (.ref 1), .pair .bit_or (.ref 6) (.ref 7), .sel (.ref 4) (.ref 5) (.ref 8), .sel (.ref 2) (.ref 3) (.ref 9)]
def machineProc31624 : Proc Load := ⟨2, native31624, (.ldr 10), 96⟩
def vmProc31624 : Proc Arg := ⟨2, source31624, (.ref 10), 96⟩
theorem checked31624 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native31624 (.ldr 10) =
      (vm calls (.ref 10) source31624 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native31624 (.ldr 10)
    source31624 (.ref 10) rfl rfl
#print axioms checked31624

def native31824 : List (Row Load) := [.pair .lt (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .gt (.ldr 1) (.wide 7 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .shl (.wide 1 []) (.ldr 1), .pair .bit_xor (.wide 255 []) (.ldr 7), .pair .bit_and (.ldr 6) (.ldr 8), .sel (.ldr 4) (.ldr 5) (.ldr 9), .sel (.ldr 2) (.ldr 3) (.ldr 10)]
def source31824 : List (Row Arg) := [.pair .lt (.ref 1) (.imm 0), .pair .bit_and (.ref 0) (.imm 255), .pair .gt (.ref 1) (.imm 7), .pair .bit_and (.ref 0) (.imm 255), .pair .bit_and (.ref 0) (.imm 255), .pair .shl (.imm 1) (.ref 1), .pair .bit_xor (.imm 255) (.ref 7), .pair .bit_and (.ref 6) (.ref 8), .sel (.ref 4) (.ref 5) (.ref 9), .sel (.ref 2) (.ref 3) (.ref 10)]
def machineProc31824 : Proc Load := ⟨2, native31824, (.ldr 11), 112⟩
def vmProc31824 : Proc Arg := ⟨2, source31824, (.ref 11), 112⟩
theorem checked31824 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native31824 (.ldr 11) =
      (vm calls (.ref 11) source31824 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native31824 (.ldr 11)
    source31824 (.ref 11) rfl rfl
#print axioms checked31824

def native32040 : List (Row Load) := [.pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 7 []), .sel (.ldr 3) (.ldr 4) (.wide 0 []), .pair .ushr (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 5) (.ldr 8) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 10) (.wide 1 []) (.wide 0 []), .sel (.ldr 9) (.ldr 11) (.wide 0 [])]
def source32040 : List (Row Arg) := [.pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 7), .sel (.ref 3) (.ref 4) (.imm 0), .pair .ushr (.ref 0) (.ref 1), .pair .bit_and (.ref 6) (.imm 1), .pair .eq (.ref 7) (.imm 1), .sel (.ref 5) (.ref 8) (.imm 0), .pair .eq (.ref 2) (.imm 1), .sel (.ref 10) (.imm 1) (.imm 0), .sel (.ref 9) (.ref 11) (.imm 0)]
def machineProc32040 : Proc Load := ⟨3, native32040, (.ldr 12), 112⟩
def vmProc32040 : Proc Arg := ⟨3, source32040, (.ref 12), 112⟩
theorem checked32040 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native32040 (.ldr 12) =
      (vm calls (.ref 12) source32040 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native32040 (.ldr 12)
    source32040 (.ref 12) rfl rfl
#print axioms checked32040

def native32284 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 5) (.ldr 7) (.wide 0 []), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 1) (.wide 0 []), .sel (.ldr 10) (.wide 1 []) (.wide 0 []), .sel (.ldr 9) (.ldr 11) (.wide 0 []), .sel (.ldr 4) (.ldr 8) (.ldr 12), .sel (.ldr 3) (.wide 1 []) (.ldr 13)]
def source32284 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 1), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 5) (.ref 7) (.imm 0), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 1) (.imm 0), .sel (.ref 10) (.imm 1) (.imm 0), .sel (.ref 9) (.ref 11) (.imm 0), .sel (.ref 4) (.ref 8) (.ref 12), .sel (.ref 3) (.imm 1) (.ref 13)]
def machineProc32284 : Proc Load := ⟨3, native32284, (.ldr 14), 128⟩
def vmProc32284 : Proc Arg := ⟨3, source32284, (.ref 14), 128⟩
theorem checked32284 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native32284 (.ldr 14) =
      (vm calls (.ref 14) source32284 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native32284 (.ldr 14)
    source32284 (.ref 14) rfl rfl
#print axioms checked32284

def native32584 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 17 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 18 []), .pair .bit_and (.ldr 10) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 26 []), .pair .bit_and (.ldr 12) (.wide 1 []), .pair .ge (.ldr 5) (.wide 1 []), .pair .le (.ldr 5) (.wide 64 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 15) (.ldr 16) (.wide 0 []), .sel (.ldr 14) (.ldr 17) (.wide 0 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 16384 []), .sel (.ldr 19) (.ldr 20) (.wide 0 []), .call 32284 [(.ldr 2), (.ldr 9), (.ldr 3)], .pair .eq (.ldr 22) (.wide 1 []), .pair .eq (.ldr 13) (.wide 1 []), .pair .eq (.ldr 9) (.wide 1 []), .pair .lt (.ldr 11) (.wide 64 []), .sel (.ldr 25) (.wide 1 []) (.ldr 26), .sel (.ldr 24) (.ldr 27) (.wide 0 []), .pair .eq (.ldr 9) (.wide 1 []), .sel (.ldr 29) (.wide 200 []) (.wide 201 []), .sel (.ldr 28) (.ldr 30) (.wide 507 []), .sel (.ldr 23) (.ldr 31) (.wide 409 []), .sel (.ldr 21) (.ldr 32) (.wide 413 []), .sel (.ldr 18) (.ldr 33) (.wide 400 [])]
def source32584 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 0) (.imm 17), .pair .bit_and (.ref 8) (.imm 1), .pair .ushr (.ref 0) (.imm 18), .pair .bit_and (.ref 10) (.imm 255), .pair .ushr (.ref 0) (.imm 26), .pair .bit_and (.ref 12) (.imm 1), .pair .ge (.ref 5) (.imm 1), .pair .le (.ref 5) (.imm 64), .pair .eq (.ref 7) (.imm 1), .sel (.ref 15) (.ref 16) (.imm 0), .sel (.ref 14) (.ref 17) (.imm 0), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 16384), .sel (.ref 19) (.ref 20) (.imm 0), .call 32284 [(.ref 2), (.ref 9), (.ref 3)], .pair .eq (.ref 22) (.imm 1), .pair .eq (.ref 13) (.imm 1), .pair .eq (.ref 9) (.imm 1), .pair .lt (.ref 11) (.imm 64), .sel (.ref 25) (.imm 1) (.ref 26), .sel (.ref 24) (.ref 27) (.imm 0), .pair .eq (.ref 9) (.imm 1), .sel (.ref 29) (.imm 200) (.imm 201), .sel (.ref 28) (.ref 30) (.imm 507), .sel (.ref 23) (.ref 31) (.imm 409), .sel (.ref 21) (.ref 32) (.imm 413), .sel (.ref 18) (.ref 33) (.imm 400)]
def machineProc32584 : Proc Load := ⟨4, native32584, (.ldr 34), 288⟩
def vmProc32584 : Proc Arg := ⟨4, source32584, (.ref 34), 288⟩
theorem checked32584 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 288 native32584 (.ldr 34) =
      (vm calls (.ref 34) source32584 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 288 native32584 (.ldr 34)
    source32584 (.ref 34) rfl rfl
#print axioms checked32584

def native33248 : List (Row Load) := [.pair .wadd (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 2) (.wide 0 []), .sel (.ldr 3) (.wide 1 []) (.ldr 2)]
def source33248 : List (Row Arg) := [.pair .wadd (.ref 0) (.imm 1), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .eq (.ref 2) (.imm 0), .sel (.ref 3) (.imm 1) (.ref 2)]
def machineProc33248 : Proc Load := ⟨1, native33248, (.ldr 4), 48⟩
def vmProc33248 : Proc Arg := ⟨1, source33248, (.ref 4), 48⟩
theorem checked33248 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native33248 (.ldr 4) =
      (vm calls (.ref 4) source33248 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native33248 (.ldr 4)
    source33248 (.ref 4) rfl rfl
#print axioms checked33248

def native33356 : List (Row Load) := [.pair .gt (.ldr 0) (.ldr 1), .sel (.ldr 2) (.ldr 0) (.ldr 1), .pair .ge (.ldr 3) (.wide 0 []), .pair .lt (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 3) (.wide 1 []), .sel (.ldr 5) (.ldr 6) (.wide 0 []), .sel (.ldr 4) (.ldr 7) (.wide 0 [])]
def source33356 : List (Row Arg) := [.pair .gt (.ref 0) (.ref 1), .sel (.ref 2) (.ref 0) (.ref 1), .pair .ge (.ref 3) (.imm 0), .pair .lt (.ref 3) (.imm 4294967295), .pair .wadd (.ref 3) (.imm 1), .sel (.ref 5) (.ref 6) (.imm 0), .sel (.ref 4) (.ref 7) (.imm 0)]
def machineProc33356 : Proc Load := ⟨2, native33356, (.ldr 8), 80⟩
def vmProc33356 : Proc Arg := ⟨2, source33356, (.ref 8), 80⟩
theorem checked33356 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native33356 (.ldr 8) =
      (vm calls (.ref 8) source33356 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native33356 (.ldr 8)
    source33356 (.ref 8) rfl rfl
#print axioms checked33356

def native33540 : List (Row Load) := [.pair .wadd (.ldr 0) (.wide 4096 []), .pair .gt (.ldr 2) (.ldr 1), .sel (.ldr 3) (.ldr 2) (.ldr 1)]
def source33540 : List (Row Arg) := [.pair .wadd (.ref 0) (.imm 4096), .pair .gt (.ref 2) (.ref 1), .sel (.ref 3) (.ref 2) (.ref 1)]
def machineProc33540 : Proc Load := ⟨2, native33540, (.ldr 4), 48⟩
def vmProc33540 : Proc Arg := ⟨2, source33540, (.ref 4), 48⟩
theorem checked33540 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native33540 (.ldr 4) =
      (vm calls (.ref 4) source33540 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native33540 (.ldr 4)
    source33540 (.ref 4) rfl rfl
#print axioms checked33540

def native33632 : List (Row Load) := [.pair .le (.ldr 0) (.ldr 1), .sel (.ldr 2) (.wide 1 []) (.wide 0 [])]
def source33632 : List (Row Arg) := [.pair .le (.ref 0) (.ref 1), .sel (.ref 2) (.imm 1) (.imm 0)]
def machineProc33632 : Proc Load := ⟨2, native33632, (.ldr 3), 48⟩
def vmProc33632 : Proc Arg := ⟨2, source33632, (.ref 3), 48⟩
theorem checked33632 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native33632 (.ldr 3) =
      (vm calls (.ref 3) source33632 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native33632 (.ldr 3)
    source33632 (.ref 3) rfl rfl
#print axioms checked33632

def native33708 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 31 []), .pair .ushr (.ldr 2) (.ldr 3), .pair .wsub (.wide 32 []) (.ldr 3), .pair .bit_and (.ldr 5) (.wide 31 []), .pair .shl (.ldr 2) (.ldr 6), .pair .bit_or (.ldr 4) (.ldr 7), .pair .bit_and (.ldr 8) (.wide 65535 [⟨1, 65535⟩])]
def source33708 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 31), .pair .ushr (.ref 2) (.ref 3), .pair .wsub (.imm 32) (.ref 3), .pair .bit_and (.ref 5) (.imm 31), .pair .shl (.ref 2) (.ref 6), .pair .bit_or (.ref 4) (.ref 7), .pair .bit_and (.ref 8) (.imm 4294967295)]
def machineProc33708 : Proc Load := ⟨2, native33708, (.ldr 9), 96⟩
def vmProc33708 : Proc Arg := ⟨2, source33708, (.ref 9), 96⟩
theorem checked33708 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native33708 (.ldr 9) =
      (vm calls (.ref 9) source33708 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native33708 (.ldr 9)
    source33708 (.ref 9) rfl rfl
#print axioms checked33708

def native33876 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .call 33708 [(.ldr 1), (.wide 7 [])], .call 33708 [(.ldr 1), (.wide 18 [])], .pair .bit_xor (.ldr 2) (.ldr 3), .pair .ushr (.ldr 1) (.wide 3 []), .pair .bit_xor (.ldr 4) (.ldr 5)]
def source33876 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .call 33708 [(.ref 1), (.imm 7)], .call 33708 [(.ref 1), (.imm 18)], .pair .bit_xor (.ref 2) (.ref 3), .pair .ushr (.ref 1) (.imm 3), .pair .bit_xor (.ref 4) (.ref 5)]
def machineProc33876 : Proc Load := ⟨1, native33876, (.ldr 6), 64⟩
def vmProc33876 : Proc Arg := ⟨1, source33876, (.ref 6), 64⟩
theorem checked33876 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native33876 (.ldr 6) =
      (vm calls (.ref 6) source33876 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native33876 (.ldr 6)
    source33876 (.ref 6) rfl rfl
#print axioms checked33876

def native34012 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .call 33708 [(.ldr 1), (.wide 17 [])], .call 33708 [(.ldr 1), (.wide 19 [])], .pair .bit_xor (.ldr 2) (.ldr 3), .pair .ushr (.ldr 1) (.wide 10 []), .pair .bit_xor (.ldr 4) (.ldr 5)]
def source34012 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .call 33708 [(.ref 1), (.imm 17)], .call 33708 [(.ref 1), (.imm 19)], .pair .bit_xor (.ref 2) (.ref 3), .pair .ushr (.ref 1) (.imm 10), .pair .bit_xor (.ref 4) (.ref 5)]
def machineProc34012 : Proc Load := ⟨1, native34012, (.ldr 6), 64⟩
def vmProc34012 : Proc Arg := ⟨1, source34012, (.ref 6), 64⟩
theorem checked34012 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native34012 (.ldr 6) =
      (vm calls (.ref 6) source34012 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native34012 (.ldr 6)
    source34012 (.ref 6) rfl rfl
#print axioms checked34012

def native34148 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .call 33876 [(.ldr 1)], .pair .wadd (.ldr 4) (.ldr 5), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .call 34012 [(.ldr 3)], .pair .wadd (.ldr 7) (.ldr 8), .pair .wadd (.ldr 6) (.ldr 9), .pair .bit_and (.ldr 10) (.wide 65535 [⟨1, 65535⟩])]
def source34148 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .call 33876 [(.ref 1)], .pair .wadd (.ref 4) (.ref 5), .pair .bit_and (.ref 2) (.imm 4294967295), .call 34012 [(.ref 3)], .pair .wadd (.ref 7) (.ref 8), .pair .wadd (.ref 6) (.ref 9), .pair .bit_and (.ref 10) (.imm 4294967295)]
def machineProc34148 : Proc Load := ⟨4, native34148, (.ldr 11), 112⟩
def vmProc34148 : Proc Arg := ⟨4, source34148, (.ref 11), 112⟩
theorem checked34148 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native34148 (.ldr 11) =
      (vm calls (.ref 11) source34148 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native34148 (.ldr 11)
    source34148 (.ref 11) rfl rfl
#print axioms checked34148

def native34328 : List (Row Load) := [.call 33708 [(.ldr 0), (.wide 2 [])], .call 33708 [(.ldr 0), (.wide 13 [])], .pair .bit_xor (.ldr 1) (.ldr 2), .call 33708 [(.ldr 0), (.wide 22 [])], .pair .bit_xor (.ldr 3) (.ldr 4)]
def source34328 : List (Row Arg) := [.call 33708 [(.ref 0), (.imm 2)], .call 33708 [(.ref 0), (.imm 13)], .pair .bit_xor (.ref 1) (.ref 2), .call 33708 [(.ref 0), (.imm 22)], .pair .bit_xor (.ref 3) (.ref 4)]
def machineProc34328 : Proc Load := ⟨1, native34328, (.ldr 5), 64⟩
def vmProc34328 : Proc Arg := ⟨1, source34328, (.ref 5), 64⟩
theorem checked34328 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native34328 (.ldr 5) =
      (vm calls (.ref 5) source34328 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native34328 (.ldr 5)
    source34328 (.ref 5) rfl rfl
#print axioms checked34328

def native34448 : List (Row Load) := [.call 33708 [(.ldr 0), (.wide 6 [])], .call 33708 [(.ldr 0), (.wide 11 [])], .pair .bit_xor (.ldr 1) (.ldr 2), .call 33708 [(.ldr 0), (.wide 25 [])], .pair .bit_xor (.ldr 3) (.ldr 4)]
def source34448 : List (Row Arg) := [.call 33708 [(.ref 0), (.imm 6)], .call 33708 [(.ref 0), (.imm 11)], .pair .bit_xor (.ref 1) (.ref 2), .call 33708 [(.ref 0), (.imm 25)], .pair .bit_xor (.ref 3) (.ref 4)]
def machineProc34448 : Proc Load := ⟨1, native34448, (.ldr 5), 64⟩
def vmProc34448 : Proc Arg := ⟨1, source34448, (.ref 5), 64⟩
theorem checked34448 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native34448 (.ldr 5) =
      (vm calls (.ref 5) source34448 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native34448 (.ldr 5)
    source34448 (.ref 5) rfl rfl
#print axioms checked34448

def native34568 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 3) (.ldr 4), .pair .bit_xor (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 7) (.ldr 5), .pair .bit_xor (.ldr 6) (.ldr 8), .pair .bit_and (.ldr 9) (.wide 65535 [⟨1, 65535⟩])]
def source34568 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .bit_and (.ref 3) (.ref 4), .pair .bit_xor (.ref 3) (.imm 4294967295), .pair .bit_and (.ref 7) (.ref 5), .pair .bit_xor (.ref 6) (.ref 8), .pair .bit_and (.ref 9) (.imm 4294967295)]
def machineProc34568 : Proc Load := ⟨3, native34568, (.ldr 10), 96⟩
def vmProc34568 : Proc Arg := ⟨3, source34568, (.ref 10), 96⟩
theorem checked34568 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native34568 (.ldr 10) =
      (vm calls (.ref 10) source34568 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native34568 (.ldr 10)
    source34568 (.ref 10) rfl rfl
#print axioms checked34568

def native34752 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 3) (.ldr 4), .pair .bit_and (.ldr 3) (.ldr 5), .pair .bit_xor (.ldr 6) (.ldr 7), .pair .bit_and (.ldr 4) (.ldr 5), .pair .bit_xor (.ldr 8) (.ldr 9), .pair .bit_and (.ldr 10) (.wide 65535 [⟨1, 65535⟩])]
def source34752 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .bit_and (.ref 3) (.ref 4), .pair .bit_and (.ref 3) (.ref 5), .pair .bit_xor (.ref 6) (.ref 7), .pair .bit_and (.ref 4) (.ref 5), .pair .bit_xor (.ref 8) (.ref 9), .pair .bit_and (.ref 10) (.imm 4294967295)]
def machineProc34752 : Proc Load := ⟨3, native34752, (.ldr 11), 112⟩
def vmProc34752 : Proc Arg := ⟨3, source34752, (.ref 11), 112⟩
theorem checked34752 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native34752 (.ldr 11) =
      (vm calls (.ref 11) source34752 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native34752 (.ldr 11)
    source34752 (.ref 11) rfl rfl
#print axioms checked34752

def native34948 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 5) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 32 []), .pair .bit_and (.ldr 7) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 9) (.wide 65535 [⟨1, 65535⟩]), .call 34448 [(.ldr 4)], .pair .wadd (.ldr 10) (.ldr 11), .call 34568 [(.ldr 4), (.ldr 6), (.ldr 8)], .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 13) (.ldr 14), .pair .wadd (.ldr 12) (.ldr 15), .pair .bit_and (.ldr 16) (.wide 65535 [⟨1, 65535⟩])]
def source34948 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 3) (.imm 4294967295), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 5) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 32), .pair .bit_and (.ref 7) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 9) (.imm 4294967295), .call 34448 [(.ref 4)], .pair .wadd (.ref 10) (.ref 11), .call 34568 [(.ref 4), (.ref 6), (.ref 8)], .pair .bit_and (.ref 2) (.imm 4294967295), .pair .wadd (.ref 13) (.ref 14), .pair .wadd (.ref 12) (.ref 15), .pair .bit_and (.ref 16) (.imm 4294967295)]
def machineProc34948 : Proc Load := ⟨3, native34948, (.ldr 17), 160⟩
def vmProc34948 : Proc Arg := ⟨3, source34948, (.ref 17), 160⟩
theorem checked34948 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native34948 (.ldr 17) =
      (vm calls (.ref 17) source34948 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native34948 (.ldr 17)
    source34948 (.ref 17) rfl rfl
#print axioms checked34948

def native35256 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .call 34328 [(.ldr 3)], .call 34752 [(.ldr 3), (.ldr 5), (.ldr 6)], .pair .wadd (.ldr 7) (.ldr 8), .pair .bit_and (.ldr 9) (.wide 65535 [⟨1, 65535⟩])]
def source35256 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 4294967295), .call 34328 [(.ref 3)], .call 34752 [(.ref 3), (.ref 5), (.ref 6)], .pair .wadd (.ref 7) (.ref 8), .pair .bit_and (.ref 9) (.imm 4294967295)]
def machineProc35256 : Proc Load := ⟨2, native35256, (.ldr 10), 96⟩
def vmProc35256 : Proc Arg := ⟨2, source35256, (.ref 10), 96⟩
theorem checked35256 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native35256 (.ldr 10) =
      (vm calls (.ref 10) source35256 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native35256 (.ldr 10)
    source35256 (.ref 10) rfl rfl
#print axioms checked35256

def native35456 : List (Row Load) := [.pair .bit_or (.ldr 0) (.ldr 1), .pair .bit_or (.ldr 2) (.ldr 3), .pair .bit_or (.ldr 4) (.ldr 5), .pair .eq (.ldr 6) (.wide 0 []), .sel (.ldr 7) (.wide 1 []) (.wide 0 [])]
def source35456 : List (Row Arg) := [.pair .bit_or (.ref 0) (.ref 1), .pair .bit_or (.ref 2) (.ref 3), .pair .bit_or (.ref 4) (.ref 5), .pair .eq (.ref 6) (.imm 0), .sel (.ref 7) (.imm 1) (.imm 0)]
def machineProc35456 : Proc Load := ⟨4, native35456, (.ldr 8), 80⟩
def vmProc35456 : Proc Arg := ⟨4, source35456, (.ref 8), 80⟩
theorem checked35456 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native35456 (.ldr 8) =
      (vm calls (.ref 8) source35456 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native35456 (.ldr 8)
    source35456 (.ref 8) rfl rfl
#print axioms checked35456

def native35588 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 31 []), .pair .shl (.ldr 2) (.ldr 3), .pair .wsub (.wide 32 []) (.ldr 3), .pair .bit_and (.ldr 5) (.wide 31 []), .pair .ushr (.ldr 2) (.ldr 6), .pair .bit_or (.ldr 4) (.ldr 7), .pair .bit_and (.ldr 8) (.wide 65535 [⟨1, 65535⟩])]
def source35588 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 31), .pair .shl (.ref 2) (.ref 3), .pair .wsub (.imm 32) (.ref 3), .pair .bit_and (.ref 5) (.imm 31), .pair .ushr (.ref 2) (.ref 6), .pair .bit_or (.ref 4) (.ref 7), .pair .bit_and (.ref 8) (.imm 4294967295)]
def machineProc35588 : Proc Load := ⟨2, native35588, (.ldr 9), 96⟩
def vmProc35588 : Proc Arg := ⟨2, source35588, (.ref 9), 96⟩
theorem checked35588 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native35588 (.ldr 9) =
      (vm calls (.ref 9) source35588 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native35588 (.ldr 9)
    source35588 (.ref 9) rfl rfl
#print axioms checked35588

def native35756 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 32 []), .pair .bit_and (.ldr 6) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 8) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 3) (.ldr 5), .pair .bit_and (.ldr 10) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 9) (.ldr 11), .call 35588 [(.ldr 12), (.wide 16 [])], .pair .wadd (.ldr 7) (.ldr 13), .pair .bit_and (.ldr 14) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 5) (.ldr 15), .call 35588 [(.ldr 16), (.wide 12 [])], .pair .wadd (.ldr 11) (.ldr 17), .pair .bit_and (.ldr 18) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 13) (.ldr 19), .call 35588 [(.ldr 20), (.wide 8 [])], .pair .wadd (.ldr 15) (.ldr 21), .pair .bit_and (.ldr 22) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 17) (.ldr 23), .call 35588 [(.ldr 24), (.wide 7 [])], .pair .shl (.ldr 19) (.wide 32 []), .pair .bit_or (.ldr 26) (.ldr 25)]
def source35756 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 32), .pair .bit_and (.ref 6) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 8) (.imm 4294967295), .pair .wadd (.ref 3) (.ref 5), .pair .bit_and (.ref 10) (.imm 4294967295), .pair .bit_xor (.ref 9) (.ref 11), .call 35588 [(.ref 12), (.imm 16)], .pair .wadd (.ref 7) (.ref 13), .pair .bit_and (.ref 14) (.imm 4294967295), .pair .bit_xor (.ref 5) (.ref 15), .call 35588 [(.ref 16), (.imm 12)], .pair .wadd (.ref 11) (.ref 17), .pair .bit_and (.ref 18) (.imm 4294967295), .pair .bit_xor (.ref 13) (.ref 19), .call 35588 [(.ref 20), (.imm 8)], .pair .wadd (.ref 15) (.ref 21), .pair .bit_and (.ref 22) (.imm 4294967295), .pair .bit_xor (.ref 17) (.ref 23), .call 35588 [(.ref 24), (.imm 7)], .pair .shl (.ref 19) (.imm 32), .pair .bit_or (.ref 26) (.ref 25)]
def machineProc35756 : Proc Load := ⟨2, native35756, (.ldr 27), 240⟩
def vmProc35756 : Proc Arg := ⟨2, source35756, (.ref 27), 240⟩
theorem checked35756 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native35756 (.ldr 27) =
      (vm calls (.ref 27) source35756 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native35756 (.ldr 27)
    source35756 (.ref 27) rfl rfl
#print axioms checked35756

def native36252 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 32 []), .pair .bit_and (.ldr 6) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 8) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 3) (.ldr 5), .pair .bit_and (.ldr 10) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 9) (.ldr 11), .call 35588 [(.ldr 12), (.wide 16 [])], .pair .wadd (.ldr 7) (.ldr 13), .pair .bit_and (.ldr 14) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 5) (.ldr 15), .call 35588 [(.ldr 16), (.wide 12 [])], .pair .wadd (.ldr 11) (.ldr 17), .pair .bit_and (.ldr 18) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 13) (.ldr 19), .call 35588 [(.ldr 20), (.wide 8 [])], .pair .wadd (.ldr 15) (.ldr 21), .pair .bit_and (.ldr 22) (.wide 65535 [⟨1, 65535⟩]), .pair .shl (.ldr 23) (.wide 32 []), .pair .bit_or (.ldr 24) (.ldr 21)]
def source36252 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 32), .pair .bit_and (.ref 6) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 8) (.imm 4294967295), .pair .wadd (.ref 3) (.ref 5), .pair .bit_and (.ref 10) (.imm 4294967295), .pair .bit_xor (.ref 9) (.ref 11), .call 35588 [(.ref 12), (.imm 16)], .pair .wadd (.ref 7) (.ref 13), .pair .bit_and (.ref 14) (.imm 4294967295), .pair .bit_xor (.ref 5) (.ref 15), .call 35588 [(.ref 16), (.imm 12)], .pair .wadd (.ref 11) (.ref 17), .pair .bit_and (.ref 18) (.imm 4294967295), .pair .bit_xor (.ref 13) (.ref 19), .call 35588 [(.ref 20), (.imm 8)], .pair .wadd (.ref 15) (.ref 21), .pair .bit_and (.ref 22) (.imm 4294967295), .pair .shl (.ref 23) (.imm 32), .pair .bit_or (.ref 24) (.ref 21)]
def machineProc36252 : Proc Load := ⟨2, native36252, (.ldr 25), 224⟩
def vmProc36252 : Proc Arg := ⟨2, source36252, (.ref 25), 224⟩
theorem checked36252 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native36252 (.ldr 25) =
      (vm calls (.ref 25) source36252 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native36252 (.ldr 25)
    source36252 (.ref 25) rfl rfl
#print axioms checked36252

def native36712 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 4095⟩, ⟨2, 65532⟩, ⟨3, 4095⟩])]
def source36712 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 1152921487695413247)]
def machineProc36712 : Proc Load := ⟨1, native36712, (.ldr 1), 32⟩
def vmProc36712 : Proc Arg := ⟨1, source36712, (.ref 1), 32⟩
theorem checked36712 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native36712 (.ldr 1) =
      (vm calls (.ref 1) source36712 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native36712 (.ldr 1)
    source36712 (.ref 1) rfl rfl
#print axioms checked36712

def native36768 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65532 [⟨1, 4095⟩, ⟨2, 65532⟩, ⟨3, 4095⟩])]
def source36768 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 1152921487695413244)]
def machineProc36768 : Proc Load := ⟨1, native36768, (.ldr 1), 32⟩
def vmProc36768 : Proc Arg := ⟨1, source36768, (.ref 1), 32⟩
theorem checked36768 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native36768 (.ldr 1) =
      (vm calls (.ref 1) source36768 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native36768 (.ldr 1)
    source36768 (.ref 1) rfl rfl
#print axioms checked36768

def native36824 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 1023⟩])]
def source36824 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 67108863)]
def machineProc36824 : Proc Load := ⟨1, native36824, (.ldr 1), 32⟩
def vmProc36824 : Proc Arg := ⟨1, source36824, (.ref 1), 32⟩
theorem checked36824 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native36824 (.ldr 1) =
      (vm calls (.ref 1) source36824 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native36824 (.ldr 1)
    source36824 (.ref 1) rfl rfl
#print axioms checked36824

def native36872 : List (Row Load) := [.pair .ushr (.ldr 1) (.wide 26 []), .pair .wmul (.ldr 2) (.wide 5 []), .pair .wadd (.ldr 0) (.ldr 3)]
def source36872 : List (Row Arg) := [.pair .ushr (.ref 1) (.imm 26), .pair .wmul (.ref 2) (.imm 5), .pair .wadd (.ref 0) (.ref 3)]
def machineProc36872 : Proc Load := ⟨2, native36872, (.ldr 4), 48⟩
def vmProc36872 : Proc Arg := ⟨2, source36872, (.ref 4), 48⟩
theorem checked36872 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native36872 (.ldr 4) =
      (vm calls (.ref 4) source36872 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native36872 (.ldr 4)
    source36872 (.ref 4) rfl rfl
#print axioms checked36872

def native36952 : List (Row Load) := [.pair .bit_and (.ldr 2) (.wide 1 []), .pair .wsub (.wide 0 []) (.ldr 3), .pair .bit_xor (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 4) (.ldr 5), .pair .bit_xor (.ldr 0) (.ldr 6)]
def source36952 : List (Row Arg) := [.pair .bit_and (.ref 2) (.imm 1), .pair .wsub (.imm 0) (.ref 3), .pair .bit_xor (.ref 0) (.ref 1), .pair .bit_and (.ref 4) (.ref 5), .pair .bit_xor (.ref 0) (.ref 6)]
def machineProc36952 : Proc Load := ⟨3, native36952, (.ldr 7), 80⟩
def vmProc36952 : Proc Arg := ⟨3, source36952, (.ref 7), 80⟩
theorem checked36952 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native36952 (.ldr 7) =
      (vm calls (.ref 7) source36952 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native36952 (.ldr 7)
    source36952 (.ref 7) rfl rfl
#print axioms checked36952

def native37068 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65528 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩])]
def source37068 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 18446744073709551608)]
def machineProc37068 : Proc Load := ⟨1, native37068, (.ldr 1), 32⟩
def vmProc37068 : Proc Arg := ⟨1, source37068, (.ref 1), 32⟩
theorem checked37068 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native37068 (.ldr 1) =
      (vm calls (.ref 1) source37068 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native37068 (.ldr 1)
    source37068 (.ref 1) rfl rfl
#print axioms checked37068

def native37124 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 16383⟩]), .pair .bit_or (.ldr 1) (.wide 0 [⟨3, 16384⟩])]
def source37124 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4611686018427387903), .pair .bit_or (.ref 1) (.imm 4611686018427387904)]
def machineProc37124 : Proc Load := ⟨1, native37124, (.ldr 2), 32⟩
def vmProc37124 : Proc Arg := ⟨1, source37124, (.ref 2), 32⟩
theorem checked37124 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native37124 (.ldr 2) =
      (vm calls (.ref 2) source37124 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native37124 (.ldr 2)
    source37124 (.ref 2) rfl rfl
#print axioms checked37124

def native37200 : List (Row Load) := [.pair .wadd (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 2) (.wide 65535 [])]
def source37200 : List (Row Arg) := [.pair .wadd (.ref 0) (.ref 1), .pair .bit_and (.ref 2) (.imm 65535)]
def machineProc37200 : Proc Load := ⟨2, native37200, (.ldr 3), 48⟩
def vmProc37200 : Proc Arg := ⟨2, source37200, (.ref 3), 48⟩
theorem checked37200 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native37200 (.ldr 3) =
      (vm calls (.ref 3) source37200 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native37200 (.ldr 3)
    source37200 (.ref 3) rfl rfl
#print axioms checked37200

def native37264 : List (Row Load) := [.pair .wadd (.ldr 0) (.ldr 1), .pair .shr (.ldr 2) (.wide 16 [])]
def source37264 : List (Row Arg) := [.pair .wadd (.ref 0) (.ref 1), .pair .shr (.ref 2) (.imm 16)]
def machineProc37264 : Proc Load := ⟨2, native37264, (.ldr 3), 48⟩
def vmProc37264 : Proc Arg := ⟨2, source37264, (.ref 3), 48⟩
theorem checked37264 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native37264 (.ldr 3) =
      (vm calls (.ref 3) source37264 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native37264 (.ldr 3)
    source37264 (.ref 3) rfl rfl
#print axioms checked37264

def native37328 : List (Row Load) := [.pair .wmul (.ldr 1) (.wide 38 []), .pair .wadd (.ldr 0) (.ldr 2)]
def source37328 : List (Row Arg) := [.pair .wmul (.ref 1) (.imm 38), .pair .wadd (.ref 0) (.ref 2)]
def machineProc37328 : Proc Load := ⟨2, native37328, (.ldr 3), 48⟩
def vmProc37328 : Proc Arg := ⟨2, source37328, (.ref 3), 48⟩
theorem checked37328 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native37328 (.ldr 3) =
      (vm calls (.ref 3) source37328 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native37328 (.ldr 3)
    source37328 (.ref 3) rfl rfl
#print axioms checked37328

def native37392 : List (Row Load) := [.pair .bit_and (.ldr 3) (.wide 255 []), .pair .ushr (.ldr 3) (.wide 8 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .eq (.ldr 0) (.wide 23 []), .sel (.ldr 7) (.wide 16640 []) (.wide 16384 []), .pair .eq (.ldr 4) (.wide 0 []), .pair .eq (.ldr 4) (.wide 4 []), .sel (.ldr 9) (.wide 1 []) (.ldr 10), .sel (.ldr 11) (.wide 1 []) (.wide 266 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 4) (.wide 4 []), .sel (.ldr 14) (.wide 2 []) (.wide 266 []), .sel (.ldr 13) (.wide 2 []) (.ldr 15), .sel (.ldr 11) (.wide 5 []) (.wide 6 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 4) (.wide 2 []), .pair .eq (.ldr 4) (.wide 4 []), .pair .eq (.ldr 6) (.wide 1 []), .sel (.ldr 21) (.wide 7 []) (.wide 266 []), .sel (.ldr 20) (.ldr 22) (.wide 266 []), .sel (.ldr 19) (.wide 4 []) (.ldr 23), .sel (.ldr 18) (.wide 3 []) (.ldr 24), .pair .eq (.ldr 0) (.wide 22 []), .pair .eq (.ldr 0) (.wide 23 []), .pair .eq (.ldr 0) (.wide 20 []), .pair .eq (.ldr 0) (.wide 21 []), .sel (.ldr 29) (.ldr 17) (.wide 266 []), .sel (.ldr 28) (.ldr 16) (.ldr 30), .sel (.ldr 27) (.ldr 25) (.ldr 31), .sel (.ldr 26) (.ldr 12) (.ldr 32), .pair .eq (.ldr 2) (.wide 0 []), .pair .gt (.ldr 2) (.ldr 8), .pair .eq (.ldr 4) (.wide 3 []), .pair .gt (.ldr 4) (.wide 4 []), .sel (.ldr 37) (.wide 336 []) (.ldr 33), .sel (.ldr 36) (.wide 336 []) (.ldr 38), .sel (.ldr 35) (.wide 278 []) (.ldr 39), .sel (.ldr 34) (.wide 266 []) (.ldr 40)]
def source37392 : List (Row Arg) := [.pair .bit_and (.ref 3) (.imm 255), .pair .ushr (.ref 3) (.imm 8), .pair .bit_and (.ref 5) (.imm 1), .pair .eq (.ref 0) (.imm 23), .sel (.ref 7) (.imm 16640) (.imm 16384), .pair .eq (.ref 4) (.imm 0), .pair .eq (.ref 4) (.imm 4), .sel (.ref 9) (.imm 1) (.ref 10), .sel (.ref 11) (.imm 1) (.imm 266), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 4) (.imm 4), .sel (.ref 14) (.imm 2) (.imm 266), .sel (.ref 13) (.imm 2) (.ref 15), .sel (.ref 11) (.imm 5) (.imm 6), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 4) (.imm 2), .pair .eq (.ref 4) (.imm 4), .pair .eq (.ref 6) (.imm 1), .sel (.ref 21) (.imm 7) (.imm 266), .sel (.ref 20) (.ref 22) (.imm 266), .sel (.ref 19) (.imm 4) (.ref 23), .sel (.ref 18) (.imm 3) (.ref 24), .pair .eq (.ref 0) (.imm 22), .pair .eq (.ref 0) (.imm 23), .pair .eq (.ref 0) (.imm 20), .pair .eq (.ref 0) (.imm 21), .sel (.ref 29) (.ref 17) (.imm 266), .sel (.ref 28) (.ref 16) (.ref 30), .sel (.ref 27) (.ref 25) (.ref 31), .sel (.ref 26) (.ref 12) (.ref 32), .pair .eq (.ref 2) (.imm 0), .pair .gt (.ref 2) (.ref 8), .pair .eq (.ref 4) (.imm 3), .pair .gt (.ref 4) (.imm 4), .sel (.ref 37) (.imm 336) (.ref 33), .sel (.ref 36) (.imm 336) (.ref 38), .sel (.ref 35) (.imm 278) (.ref 39), .sel (.ref 34) (.imm 266) (.ref 40)]
def machineProc37392 : Proc Load := ⟨4, native37392, (.ldr 41), 352⟩
def vmProc37392 : Proc Arg := ⟨4, source37392, (.ref 41), 352⟩
theorem checked37392 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 352 native37392 (.ldr 41) =
      (vm calls (.ref 41) source37392 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 352 native37392 (.ldr 41)
    source37392 (.ref 41) rfl rfl
#print axioms checked37392

def native38252 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 1) (.wide 2 []), .sel (.ldr 5) (.wide 2 []) (.wide 306 []), .sel (.ldr 4) (.wide 266 []) (.ldr 6), .pair .eq (.ldr 2) (.wide 2 []), .sel (.ldr 8) (.wide 3 []) (.wide 266 []), .pair .eq (.ldr 0) (.wide 21 []), .pair .eq (.ldr 0) (.wide 23 []), .sel (.ldr 11) (.ldr 9) (.wide 266 []), .sel (.ldr 10) (.ldr 7) (.ldr 12), .pair .eq (.ldr 0) (.wide 22 []), .pair .eq (.ldr 1) (.wide 0 []), .sel (.ldr 15) (.wide 266 []) (.wide 1 []), .pair .eq (.ldr 3) (.wide 0 []), .sel (.ldr 17) (.ldr 13) (.wide 266 []), .sel (.ldr 14) (.ldr 16) (.ldr 18)]
def source38252 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 1) (.imm 2), .sel (.ref 5) (.imm 2) (.imm 306), .sel (.ref 4) (.imm 266) (.ref 6), .pair .eq (.ref 2) (.imm 2), .sel (.ref 8) (.imm 3) (.imm 266), .pair .eq (.ref 0) (.imm 21), .pair .eq (.ref 0) (.imm 23), .sel (.ref 11) (.ref 9) (.imm 266), .sel (.ref 10) (.ref 7) (.ref 12), .pair .eq (.ref 0) (.imm 22), .pair .eq (.ref 1) (.imm 0), .sel (.ref 15) (.imm 266) (.imm 1), .pair .eq (.ref 3) (.imm 0), .sel (.ref 17) (.ref 13) (.imm 266), .sel (.ref 14) (.ref 16) (.ref 18)]
def machineProc38252 : Proc Load := ⟨4, native38252, (.ldr 19), 176⟩
def vmProc38252 : Proc Arg := ⟨4, source38252, (.ref 19), 176⟩
theorem checked38252 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native38252 (.ldr 19) =
      (vm calls (.ref 19) source38252 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native38252 (.ldr 19)
    source38252 (.ref 19) rfl rfl
#print axioms checked38252

def native38644 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 0) (.wide 90 []), .sel (.ldr 2) (.wide 2 []) (.wide 3 []), .sel (.ldr 1) (.wide 1 []) (.ldr 3)]
def source38644 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 0) (.imm 90), .sel (.ref 2) (.imm 2) (.imm 3), .sel (.ref 1) (.imm 1) (.ref 3)]
def machineProc38644 : Proc Load := ⟨1, native38644, (.ldr 4), 48⟩
def vmProc38644 : Proc Arg := ⟨1, source38644, (.ref 4), 48⟩
theorem checked38644 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native38644 (.ldr 4) =
      (vm calls (.ref 4) source38644 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native38644 (.ldr 4)
    source38644 (.ref 4) rfl rfl
#print axioms checked38644

def native38760 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .le (.ldr 1) (.wide 12284 []), .sel (.ldr 4) (.wide 1 []) (.wide 303 []), .sel (.ldr 3) (.ldr 5) (.wide 266 []), .pair .eq (.ldr 0) (.wide 20 []), .pair .eq (.ldr 1) (.wide 32 []), .sel (.ldr 8) (.wide 2 []) (.wide 306 []), .sel (.ldr 7) (.ldr 9) (.wide 266 []), .pair .eq (.ldr 0) (.wide 24 []), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 12) (.wide 3 []) (.wide 306 []), .sel (.ldr 11) (.ldr 13) (.wide 266 []), .pair .eq (.ldr 2) (.wide 0 []), .pair .eq (.ldr 2) (.wide 4 []), .pair .eq (.ldr 2) (.wide 1 []), .pair .eq (.ldr 2) (.wide 2 []), .sel (.ldr 18) (.ldr 14) (.wide 266 []), .sel (.ldr 17) (.ldr 10) (.ldr 19), .sel (.ldr 16) (.ldr 6) (.ldr 20), .sel (.ldr 15) (.ldr 6) (.ldr 21)]
def source38760 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .le (.ref 1) (.imm 12284), .sel (.ref 4) (.imm 1) (.imm 303), .sel (.ref 3) (.ref 5) (.imm 266), .pair .eq (.ref 0) (.imm 20), .pair .eq (.ref 1) (.imm 32), .sel (.ref 8) (.imm 2) (.imm 306), .sel (.ref 7) (.ref 9) (.imm 266), .pair .eq (.ref 0) (.imm 24), .pair .eq (.ref 1) (.imm 1), .sel (.ref 12) (.imm 3) (.imm 306), .sel (.ref 11) (.ref 13) (.imm 266), .pair .eq (.ref 2) (.imm 0), .pair .eq (.ref 2) (.imm 4), .pair .eq (.ref 2) (.imm 1), .pair .eq (.ref 2) (.imm 2), .sel (.ref 18) (.ref 14) (.imm 266), .sel (.ref 17) (.ref 10) (.ref 19), .sel (.ref 16) (.ref 6) (.ref 20), .sel (.ref 15) (.ref 6) (.ref 21)]
def machineProc38760 : Proc Load := ⟨3, native38760, (.ldr 22), 192⟩
def vmProc38760 : Proc Arg := ⟨3, source38760, (.ref 22), 192⟩
theorem checked38760 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native38760 (.ldr 22) =
      (vm calls (.ref 22) source38760 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native38760 (.ldr 22)
    source38760 (.ref 22) rfl rfl
#print axioms checked38760

def native39236 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 6144 []), .pair .eq (.ldr 1) (.wide 2048 []), .sel (.ldr 2) (.wide 0 []) (.wide 1 []), .pair .bit_and (.ldr 0) (.wide 768 []), .pair .eq (.ldr 4) (.wide 256 []), .sel (.ldr 5) (.wide 376 []) (.wide 1 []), .pair .bit_and (.ldr 0) (.wide 1024 []), .pair .eq (.ldr 7) (.wide 1024 []), .pair .bit_and (.ldr 0) (.wide 128 []), .pair .eq (.ldr 9) (.wide 128 []), .sel (.ldr 8) (.wide 303 []) (.wide 2 []), .sel (.ldr 10) (.ldr 6) (.ldr 11), .pair .bit_and (.ldr 0) (.wide 32 []), .pair .eq (.ldr 13) (.wide 32 []), .pair .bit_and (.ldr 0) (.wide 128 []), .pair .eq (.ldr 15) (.wide 128 []), .sel (.ldr 16) (.wide 303 []) (.wide 296 []), .sel (.ldr 14) (.ldr 12) (.ldr 17), .pair .bit_and (.ldr 0) (.wide 64 []), .pair .eq (.ldr 19) (.wide 64 []), .sel (.ldr 20) (.ldr 18) (.wide 296 []), .pair .bit_and (.ldr 0) (.wide 28 []), .pair .eq (.ldr 22) (.wide 28 []), .sel (.ldr 3) (.ldr 21) (.wide 365 []), .sel (.ldr 23) (.ldr 24) (.wide 365 []), .pair .bit_and (.ldr 0) (.wide 9216 []), .pair .eq (.ldr 26) (.wide 9216 []), .sel (.ldr 27) (.wide 303 []) (.ldr 25), .pair .bit_and (.ldr 0) (.wide 2 []), .pair .eq (.ldr 29) (.wide 2 []), .sel (.ldr 30) (.ldr 28) (.wide 296 []), .pair .bit_and (.ldr 0) (.wide 1 []), .pair .eq (.ldr 32) (.wide 1 []), .sel (.ldr 33) (.ldr 31) (.wide 326 [])]
def source39236 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 6144), .pair .eq (.ref 1) (.imm 2048), .sel (.ref 2) (.imm 0) (.imm 1), .pair .bit_and (.ref 0) (.imm 768), .pair .eq (.ref 4) (.imm 256), .sel (.ref 5) (.imm 376) (.imm 1), .pair .bit_and (.ref 0) (.imm 1024), .pair .eq (.ref 7) (.imm 1024), .pair .bit_and (.ref 0) (.imm 128), .pair .eq (.ref 9) (.imm 128), .sel (.ref 8) (.imm 303) (.imm 2), .sel (.ref 10) (.ref 6) (.ref 11), .pair .bit_and (.ref 0) (.imm 32), .pair .eq (.ref 13) (.imm 32), .pair .bit_and (.ref 0) (.imm 128), .pair .eq (.ref 15) (.imm 128), .sel (.ref 16) (.imm 303) (.imm 296), .sel (.ref 14) (.ref 12) (.ref 17), .pair .bit_and (.ref 0) (.imm 64), .pair .eq (.ref 19) (.imm 64), .sel (.ref 20) (.ref 18) (.imm 296), .pair .bit_and (.ref 0) (.imm 28), .pair .eq (.ref 22) (.imm 28), .sel (.ref 3) (.ref 21) (.imm 365), .sel (.ref 23) (.ref 24) (.imm 365), .pair .bit_and (.ref 0) (.imm 9216), .pair .eq (.ref 26) (.imm 9216), .sel (.ref 27) (.imm 303) (.ref 25), .pair .bit_and (.ref 0) (.imm 2), .pair .eq (.ref 29) (.imm 2), .sel (.ref 30) (.ref 28) (.imm 296), .pair .bit_and (.ref 0) (.imm 1), .pair .eq (.ref 32) (.imm 1), .sel (.ref 33) (.ref 31) (.imm 326)]
def machineProc39236 : Proc Load := ⟨1, native39236, (.ldr 34), 288⟩
def vmProc39236 : Proc Arg := ⟨1, source39236, (.ref 34), 288⟩
theorem checked39236 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 288 native39236 (.ldr 34) =
      (vm calls (.ref 34) source39236 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 288 native39236 (.ldr 34)
    source39236 (.ref 34) rfl rfl
#print axioms checked39236

def native39948 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 0) (.wide 1 []), .sel (.ldr 2) (.wide 1 []) (.wide 303 []), .sel (.ldr 1) (.wide 0 []) (.ldr 3)]
def source39948 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 0) (.imm 1), .sel (.ref 2) (.imm 1) (.imm 303), .sel (.ref 1) (.imm 0) (.ref 3)]
def machineProc39948 : Proc Load := ⟨1, native39948, (.ldr 4), 48⟩
def vmProc39948 : Proc Arg := ⟨1, source39948, (.ref 4), 48⟩
theorem checked39948 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native39948 (.ldr 4) =
      (vm calls (.ref 4) source39948 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native39948 (.ldr 4)
    source39948 (.ref 4) rfl rfl
#print axioms checked39948

def native40064 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 0 []), .pair .ge (.ldr 0) (.wide 0 [⟨2, 1⟩]), .sel (.ldr 2) (.wide 1 []) (.wide 0 []), .sel (.ldr 1) (.wide 2 []) (.ldr 3)]
def source40064 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 0), .pair .ge (.ref 0) (.imm 4294967296), .sel (.ref 2) (.imm 1) (.imm 0), .sel (.ref 1) (.imm 2) (.ref 3)]
def machineProc40064 : Proc Load := ⟨1, native40064, (.ldr 4), 48⟩
def vmProc40064 : Proc Arg := ⟨1, source40064, (.ref 4), 48⟩
theorem checked40064 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native40064 (.ldr 4) =
      (vm calls (.ref 4) source40064 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native40064 (.ldr 4)
    source40064 (.ref 4) rfl rfl
#print axioms checked40064

def native40184 : List (Row Load) := [.pair .gt (.ldr 0) (.wide 32 []), .sel (.ldr 1) (.wide 266 []) (.wide 0 [])]
def source40184 : List (Row Arg) := [.pair .gt (.ref 0) (.imm 32), .sel (.ref 1) (.imm 266) (.imm 0)]
def machineProc40184 : Proc Load := ⟨1, native40184, (.ldr 2), 32⟩
def vmProc40184 : Proc Arg := ⟨1, source40184, (.ref 2), 32⟩
theorem checked40184 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native40184 (.ldr 2) =
      (vm calls (.ref 2) source40184 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native40184 (.ldr 2)
    source40184 (.ref 2) rfl rfl
#print axioms checked40184

def native40256 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .wadd (.ldr 1) (.ldr 2), .pair .le (.ldr 4) (.wide 17408 []), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.ldr 6) (.wide 0 [])]
def source40256 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .wadd (.ref 1) (.ref 2), .pair .le (.ref 4) (.imm 17408), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 3) (.ref 6) (.imm 0)]
def machineProc40256 : Proc Load := ⟨3, native40256, (.ldr 7), 80⟩
def vmProc40256 : Proc Arg := ⟨3, source40256, (.ref 7), 80⟩
theorem checked40256 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native40256 (.ldr 7) =
      (vm calls (.ref 7) source40256 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native40256 (.ldr 7)
    source40256 (.ref 7) rfl rfl
#print axioms checked40256

def native40396 : List (Row Load) := [.pair .bit_xor (.ldr 0) (.ldr 1)]
def source40396 : List (Row Arg) := [.pair .bit_xor (.ref 0) (.ref 1)]
def machineProc40396 : Proc Load := ⟨2, native40396, (.ldr 2), 32⟩
def vmProc40396 : Proc Arg := ⟨2, source40396, (.ref 2), 32⟩
theorem checked40396 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native40396 (.ldr 2) =
      (vm calls (.ref 2) source40396 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native40396 (.ldr 2)
    source40396 (.ref 2) rfl rfl
#print axioms checked40396

def native40444 : List (Row Load) := [.pair .ge (.ldr 2) (.wide 1 []), .pair .le (.ldr 2) (.wide 4 []), .sel (.ldr 3) (.ldr 4) (.wide 0 []), .pair .ge (.ldr 1) (.wide 128 []), .pair .le (.ldr 1) (.wide 6144 []), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .eq (.ldr 0) (.wide 0 []), .sel (.ldr 8) (.wide 200 []) (.wide 400 []), .sel (.ldr 5) (.ldr 10) (.wide 400 []), .sel (.ldr 9) (.wide 401 []) (.ldr 11)]
def source40444 : List (Row Arg) := [.pair .ge (.ref 2) (.imm 1), .pair .le (.ref 2) (.imm 4), .sel (.ref 3) (.ref 4) (.imm 0), .pair .ge (.ref 1) (.imm 128), .pair .le (.ref 1) (.imm 6144), .sel (.ref 6) (.ref 7) (.imm 0), .pair .eq (.ref 0) (.imm 0), .sel (.ref 8) (.imm 200) (.imm 400), .sel (.ref 5) (.ref 10) (.imm 400), .sel (.ref 9) (.imm 401) (.ref 11)]
def machineProc40444 : Proc Load := ⟨3, native40444, (.ldr 12), 112⟩
def vmProc40444 : Proc Arg := ⟨3, source40444, (.ref 12), 112⟩
theorem checked40444 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native40444 (.ldr 12) =
      (vm calls (.ref 12) source40444 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native40444 (.ldr 12)
    source40444 (.ref 12) rfl rfl
#print axioms checked40444

def native40700 : List (Row Load) := [.pair .bit_and (.ldr 1) (.wide 65535 []), .pair .ushr (.ldr 1) (.wide 16 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .wadd (.ldr 0) (.ldr 4), .pair .wadd (.ldr 5) (.ldr 2)]
def source40700 : List (Row Arg) := [.pair .bit_and (.ref 1) (.imm 65535), .pair .ushr (.ref 1) (.imm 16), .pair .bit_and (.ref 3) (.imm 65535), .pair .wadd (.ref 0) (.ref 4), .pair .wadd (.ref 5) (.ref 2)]
def machineProc40700 : Proc Load := ⟨2, native40700, (.ldr 6), 64⟩
def vmProc40700 : Proc Arg := ⟨2, source40700, (.ref 6), 64⟩
theorem checked40700 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native40700 (.ldr 6) =
      (vm calls (.ref 6) source40700 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native40700 (.ldr 6)
    source40700 (.ref 6) rfl rfl
#print axioms checked40700

def native40812 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .wadd (.ldr 1) (.ldr 2), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .ushr (.ldr 3) (.wide 16 []), .pair .wadd (.ldr 4) (.ldr 5), .pair .bit_xor (.ldr 6) (.wide 65535 []), .pair .bit_and (.ldr 7) (.wide 65535 [])]
def source40812 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .wadd (.ref 1) (.ref 2), .pair .bit_and (.ref 3) (.imm 65535), .pair .ushr (.ref 3) (.imm 16), .pair .wadd (.ref 4) (.ref 5), .pair .bit_xor (.ref 6) (.imm 65535), .pair .bit_and (.ref 7) (.imm 65535)]
def machineProc40812 : Proc Load := ⟨1, native40812, (.ldr 8), 80⟩
def vmProc40812 : Proc Arg := ⟨1, source40812, (.ref 8), 80⟩
theorem checked40812 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native40812 (.ldr 8) =
      (vm calls (.ref 8) source40812 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native40812 (.ldr 8)
    source40812 (.ref 8) rfl rfl
#print axioms checked40812

def native40968 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 0) (.ldr 1), .pair .ushr (.ldr 0) (.wide 40 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .eq (.ldr 5) (.wide 0 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.wide 0 []) (.ldr 7), .sel (.ldr 2) (.wide 0 []) (.ldr 8)]
def source40968 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 0) (.ref 1), .pair .ushr (.ref 0) (.imm 40), .pair .bit_and (.ref 4) (.imm 1), .pair .eq (.ref 5) (.imm 0), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 3) (.imm 0) (.ref 7), .sel (.ref 2) (.imm 0) (.ref 8)]
def machineProc40968 : Proc Load := ⟨2, native40968, (.ldr 9), 96⟩
def vmProc40968 : Proc Arg := ⟨2, source40968, (.ref 9), 96⟩
theorem checked40968 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native40968 (.ldr 9) =
      (vm calls (.ref 9) source40968 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native40968 (.ldr 9)
    source40968 (.ref 9) rfl rfl
#print axioms checked40968

def native41164 : List (Row Load) := [.pair .eq (.ldr 0) (.ldr 1), .pair .eq (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩]), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .eq (.ldr 5) (.wide 13107 []), .sel (.ldr 6) (.wide 3 []) (.wide 0 []), .sel (.ldr 3) (.wide 2 []) (.ldr 7), .sel (.ldr 2) (.wide 1 []) (.ldr 8)]
def source41164 : List (Row Arg) := [.pair .eq (.ref 0) (.ref 1), .pair .eq (.ref 0) (.imm 281474976710655), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 4) (.imm 65535), .pair .eq (.ref 5) (.imm 13107), .sel (.ref 6) (.imm 3) (.imm 0), .sel (.ref 3) (.imm 2) (.ref 7), .sel (.ref 2) (.imm 1) (.ref 8)]
def machineProc41164 : Proc Load := ⟨2, native41164, (.ldr 9), 96⟩
def vmProc41164 : Proc Arg := ⟨2, source41164, (.ref 9), 96⟩
theorem checked41164 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native41164 (.ldr 9) =
      (vm calls (.ref 9) source41164 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native41164 (.ldr 9)
    source41164 (.ref 9) rfl rfl
#print axioms checked41164

def native41368 : List (Row Load) := [.pair .eq (.ldr 2) (.wide 1 []), .pair .eq (.ldr 2) (.wide 2 []), .sel (.ldr 4) (.wide 1 []) (.ldr 5), .pair .eq (.ldr 2) (.wide 1 []), .pair .eq (.ldr 2) (.wide 3 []), .sel (.ldr 7) (.wide 1 []) (.ldr 8), .pair .eq (.ldr 0) (.wide 2054 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .pair .eq (.ldr 0) (.wide 2048 []), .sel (.ldr 6) (.wide 2 []) (.wide 0 []), .pair .eq (.ldr 0) (.wide 34525 []), .sel (.ldr 9) (.wide 3 []) (.wide 0 []), .sel (.ldr 14) (.ldr 15) (.wide 0 []), .sel (.ldr 12) (.ldr 13) (.ldr 16), .sel (.ldr 10) (.ldr 11) (.ldr 17), .pair .lt (.ldr 1) (.wide 14 []), .pair .gt (.ldr 1) (.wide 9014 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 21) (.ldr 18) (.wide 0 []), .sel (.ldr 20) (.wide 0 []) (.ldr 22), .sel (.ldr 19) (.wide 0 []) (.ldr 23)]
def source41368 : List (Row Arg) := [.pair .eq (.ref 2) (.imm 1), .pair .eq (.ref 2) (.imm 2), .sel (.ref 4) (.imm 1) (.ref 5), .pair .eq (.ref 2) (.imm 1), .pair .eq (.ref 2) (.imm 3), .sel (.ref 7) (.imm 1) (.ref 8), .pair .eq (.ref 0) (.imm 2054), .sel (.ref 6) (.imm 1) (.imm 0), .pair .eq (.ref 0) (.imm 2048), .sel (.ref 6) (.imm 2) (.imm 0), .pair .eq (.ref 0) (.imm 34525), .sel (.ref 9) (.imm 3) (.imm 0), .sel (.ref 14) (.ref 15) (.imm 0), .sel (.ref 12) (.ref 13) (.ref 16), .sel (.ref 10) (.ref 11) (.ref 17), .pair .lt (.ref 1) (.imm 14), .pair .gt (.ref 1) (.imm 9014), .pair .eq (.ref 3) (.imm 1), .sel (.ref 21) (.ref 18) (.imm 0), .sel (.ref 20) (.imm 0) (.ref 22), .sel (.ref 19) (.imm 0) (.ref 23)]
def machineProc41368 : Proc Load := ⟨4, native41368, (.ldr 24), 208⟩
def vmProc41368 : Proc Arg := ⟨4, source41368, (.ref 24), 208⟩
theorem checked41368 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native41368 (.ldr 24) =
      (vm calls (.ref 24) source41368 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native41368 (.ldr 24)
    source41368 (.ref 24) rfl rfl
#print axioms checked41368

def native41872 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 4) (.wide 7 []), .pair .eq (.ldr 5) (.wide 6 []), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 32 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 2) (.wide 32 []), .pair .gt (.ldr 9) (.wide 0 []), .pair .eq (.ldr 7) (.ldr 9), .pair .ne (.ldr 8) (.ldr 9), .sel (.ldr 12) (.ldr 13) (.wide 0 []), .sel (.ldr 11) (.ldr 14) (.wide 0 []), .pair .gt (.ldr 10) (.wide 0 []), .pair .eq (.ldr 8) (.ldr 10), .sel (.ldr 16) (.ldr 17) (.wide 0 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 3) (.wide 2 []), .sel (.ldr 6) (.wide 2 []) (.wide 0 []), .sel (.ldr 18) (.ldr 21) (.wide 0 []), .sel (.ldr 20) (.ldr 22) (.wide 0 []), .sel (.ldr 19) (.wide 1 []) (.ldr 23), .sel (.ldr 15) (.ldr 24) (.wide 0 [])]
def source41872 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 4) (.imm 7), .pair .eq (.ref 5) (.imm 6), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 32), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .ushr (.ref 2) (.imm 32), .pair .gt (.ref 9) (.imm 0), .pair .eq (.ref 7) (.ref 9), .pair .ne (.ref 8) (.ref 9), .sel (.ref 12) (.ref 13) (.imm 0), .sel (.ref 11) (.ref 14) (.imm 0), .pair .gt (.ref 10) (.imm 0), .pair .eq (.ref 8) (.ref 10), .sel (.ref 16) (.ref 17) (.imm 0), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 3) (.imm 2), .sel (.ref 6) (.imm 2) (.imm 0), .sel (.ref 18) (.ref 21) (.imm 0), .sel (.ref 20) (.ref 22) (.imm 0), .sel (.ref 19) (.imm 1) (.ref 23), .sel (.ref 15) (.ref 24) (.imm 0)]
def machineProc41872 : Proc Load := ⟨3, native41872, (.ldr 25), 224⟩
def vmProc41872 : Proc Arg := ⟨3, source41872, (.ref 25), 224⟩
theorem checked41872 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native41872 (.ldr 25) =
      (vm calls (.ref 25) source41872 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native41872 (.ldr 25)
    source41872 (.ref 25) rfl rfl
#print axioms checked41872

def native42380 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 3) (.wide 0 []), .pair .eq (.ldr 2) (.ldr 3), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 5) (.wide 1 []) (.ldr 7), .sel (.ldr 4) (.wide 1 []) (.ldr 8)]
def source42380 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .eq (.ref 2) (.imm 4294967295), .pair .eq (.ref 3) (.imm 0), .pair .eq (.ref 2) (.ref 3), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 5) (.imm 1) (.ref 7), .sel (.ref 4) (.imm 1) (.ref 8)]
def machineProc42380 : Proc Load := ⟨2, native42380, (.ldr 9), 96⟩
def vmProc42380 : Proc Arg := ⟨2, source42380, (.ref 9), 96⟩
theorem checked42380 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native42380 (.ldr 9) =
      (vm calls (.ref 9) source42380 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native42380 (.ldr 9)
    source42380 (.ref 9) rfl rfl
#print axioms checked42380

def native42588 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 3) (.wide 24 []), .pair .ushr (.ldr 3) (.wide 16 []), .pair .eq (.ldr 5) (.wide 43518 []), .pair .eq (.ldr 3) (.wide 43518 [⟨1, 43518⟩]), .pair .eq (.ldr 2) (.wide 6 []), .sel (.ldr 7) (.ldr 8) (.wide 0 []), .pair .eq (.ldr 4) (.wide 0 []), .pair .eq (.ldr 4) (.wide 127 []), .pair .ge (.ldr 4) (.wide 224 []), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 3) (.ldr 13), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 6) (.ldr 15) (.wide 1 []), .sel (.ldr 14) (.wide 0 []) (.ldr 16), .sel (.ldr 12) (.wide 0 []) (.ldr 17), .sel (.ldr 11) (.wide 0 []) (.ldr 18), .sel (.ldr 10) (.wide 0 []) (.ldr 19)]
def source42588 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .ushr (.ref 3) (.imm 24), .pair .ushr (.ref 3) (.imm 16), .pair .eq (.ref 5) (.imm 43518), .pair .eq (.ref 3) (.imm 2852039166), .pair .eq (.ref 2) (.imm 6), .sel (.ref 7) (.ref 8) (.imm 0), .pair .eq (.ref 4) (.imm 0), .pair .eq (.ref 4) (.imm 127), .pair .ge (.ref 4) (.imm 224), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .eq (.ref 3) (.ref 13), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 6) (.ref 15) (.imm 1), .sel (.ref 14) (.imm 0) (.ref 16), .sel (.ref 12) (.imm 0) (.ref 17), .sel (.ref 11) (.imm 0) (.ref 18), .sel (.ref 10) (.imm 0) (.ref 19)]
def machineProc42588 : Proc Load := ⟨3, native42588, (.ldr 20), 176⟩
def vmProc42588 : Proc Arg := ⟨3, source42588, (.ref 20), 176⟩
theorem checked42588 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native42588 (.ldr 20) =
      (vm calls (.ref 20) source42588 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native42588 (.ldr 20)
    source42588 (.ref 20) rfl rfl
#print axioms checked42588

def native43008 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 65535 []), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 8) (.wide 255 []), .pair .ushr (.ldr 1) (.wide 8 []), .pair .bit_and (.ldr 10) (.wide 7 []), .pair .eq (.ldr 11) (.wide 5 []), .call 42380 [(.ldr 2), (.ldr 3)], .pair .ushr (.ldr 2) (.wide 32 []), .call 42588 [(.ldr 14), (.ldr 3), (.ldr 9)], .pair .bit_and (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 16) (.wide 0 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 18) (.ldr 16), .pair .ushr (.ldr 1) (.wide 11 []), .pair .bit_and (.ldr 20) (.wide 1 []), .pair .eq (.ldr 21) (.wide 0 []), .sel (.ldr 22) (.wide 1 []) (.wide 0 []), .sel (.ldr 19) (.ldr 23) (.wide 0 []), .sel (.ldr 17) (.wide 0 []) (.ldr 24), .pair .eq (.ldr 9) (.wide 17 []), .pair .eq (.ldr 13) (.wide 1 []), .sel (.ldr 27) (.wide 17 []) (.wide 0 []), .pair .eq (.ldr 25) (.wide 1 []), .pair .eq (.ldr 9) (.wide 1 []), .pair .eq (.ldr 9) (.wide 6 []), .sel (.ldr 31) (.wide 6 []) (.wide 0 []), .sel (.ldr 30) (.wide 1 []) (.ldr 32), .sel (.ldr 29) (.ldr 33) (.wide 0 []), .sel (.ldr 26) (.ldr 28) (.ldr 34), .pair .eq (.ldr 5) (.wide 69 []), .pair .ge (.ldr 7) (.wide 20 []), .pair .eq (.ldr 15) (.wide 1 []), .sel (.ldr 38) (.ldr 35) (.wide 0 []), .sel (.ldr 12) (.ldr 39) (.wide 0 []), .sel (.ldr 37) (.ldr 40) (.wide 0 []), .sel (.ldr 36) (.ldr 41) (.wide 0 [])]
def source43008 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 6) (.imm 65535), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 8) (.imm 255), .pair .ushr (.ref 1) (.imm 8), .pair .bit_and (.ref 10) (.imm 7), .pair .eq (.ref 11) (.imm 5), .call 42380 [(.ref 2), (.ref 3)], .pair .ushr (.ref 2) (.imm 32), .call 42588 [(.ref 14), (.ref 3), (.ref 9)], .pair .bit_and (.ref 3) (.imm 4294967295), .pair .eq (.ref 16) (.imm 0), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .eq (.ref 18) (.ref 16), .pair .ushr (.ref 1) (.imm 11), .pair .bit_and (.ref 20) (.imm 1), .pair .eq (.ref 21) (.imm 0), .sel (.ref 22) (.imm 1) (.imm 0), .sel (.ref 19) (.ref 23) (.imm 0), .sel (.ref 17) (.imm 0) (.ref 24), .pair .eq (.ref 9) (.imm 17), .pair .eq (.ref 13) (.imm 1), .sel (.ref 27) (.imm 17) (.imm 0), .pair .eq (.ref 25) (.imm 1), .pair .eq (.ref 9) (.imm 1), .pair .eq (.ref 9) (.imm 6), .sel (.ref 31) (.imm 6) (.imm 0), .sel (.ref 30) (.imm 1) (.ref 32), .sel (.ref 29) (.ref 33) (.imm 0), .sel (.ref 26) (.ref 28) (.ref 34), .pair .eq (.ref 5) (.imm 69), .pair .ge (.ref 7) (.imm 20), .pair .eq (.ref 15) (.imm 1), .sel (.ref 38) (.ref 35) (.imm 0), .sel (.ref 12) (.ref 39) (.imm 0), .sel (.ref 37) (.ref 40) (.imm 0), .sel (.ref 36) (.ref 41) (.imm 0)]
def machineProc43008 : Proc Load := ⟨4, native43008, (.ldr 42), 352⟩
def vmProc43008 : Proc Arg := ⟨4, source43008, (.ref 42), 352⟩
theorem checked43008 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 352 native43008 (.ldr 42) =
      (vm calls (.ref 42) source43008 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 352 native43008 (.ldr 42)
    source43008 (.ref 42) rfl rfl
#print axioms checked43008

def native43836 : List (Row Load) := [.pair .eq (.ldr 2) (.wide 6 []), .pair .eq (.ldr 2) (.wide 17 []), .pair .eq (.ldr 2) (.wide 58 []), .sel (.ldr 6) (.wide 58 []) (.wide 0 []), .sel (.ldr 5) (.wide 17 []) (.ldr 7), .sel (.ldr 4) (.wide 6 []) (.ldr 8), .pair .eq (.ldr 0) (.wide 6 []), .pair .le (.ldr 1) (.wide 65535 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 12) (.ldr 9) (.wide 0 []), .sel (.ldr 11) (.ldr 13) (.wide 0 []), .sel (.ldr 10) (.ldr 14) (.wide 0 [])]
def source43836 : List (Row Arg) := [.pair .eq (.ref 2) (.imm 6), .pair .eq (.ref 2) (.imm 17), .pair .eq (.ref 2) (.imm 58), .sel (.ref 6) (.imm 58) (.imm 0), .sel (.ref 5) (.imm 17) (.ref 7), .sel (.ref 4) (.imm 6) (.ref 8), .pair .eq (.ref 0) (.imm 6), .pair .le (.ref 1) (.imm 65535), .pair .eq (.ref 3) (.imm 1), .sel (.ref 12) (.ref 9) (.imm 0), .sel (.ref 11) (.ref 13) (.imm 0), .sel (.ref 10) (.ref 14) (.imm 0)]
def machineProc43836 : Proc Load := ⟨4, native43836, (.ldr 15), 144⟩
def vmProc43836 : Proc Arg := ⟨4, source43836, (.ref 15), 144⟩
theorem checked43836 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native43836 (.ldr 15) =
      (vm calls (.ref 15) source43836 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native43836 (.ldr 15)
    source43836 (.ref 15) rfl rfl
#print axioms checked43836

def native44140 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 2048 []), .pair .le (.ldr 1) (.wide 1472 []), .sel (.ldr 3) (.wide 1 []) (.wide 0 []), .sel (.ldr 2) (.ldr 4) (.wide 0 [])]
def source44140 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 2048), .pair .le (.ref 1) (.imm 1472), .sel (.ref 3) (.imm 1) (.imm 0), .sel (.ref 2) (.ref 4) (.imm 0)]
def machineProc44140 : Proc Load := ⟨2, native44140, (.ldr 5), 64⟩
def vmProc44140 : Proc Arg := ⟨2, source44140, (.ref 5), 64⟩
theorem checked44140 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native44140 (.ldr 5) =
      (vm calls (.ref 5) source44140 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native44140 (.ldr 5)
    source44140 (.ref 5) rfl rfl
#print axioms checked44140

def native44260 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 32768 []), .pair .le (.ldr 1) (.wide 1232 []), .sel (.ldr 3) (.wide 1 []) (.wide 0 []), .pair .eq (.ldr 0) (.wide 34560 []), .pair .ge (.ldr 1) (.wide 16 []), .sel (.ldr 6) (.wide 2 []) (.wide 0 []), .sel (.ldr 5) (.ldr 7) (.wide 0 []), .sel (.ldr 2) (.ldr 4) (.ldr 8)]
def source44260 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 32768), .pair .le (.ref 1) (.imm 1232), .sel (.ref 3) (.imm 1) (.imm 0), .pair .eq (.ref 0) (.imm 34560), .pair .ge (.ref 1) (.imm 16), .sel (.ref 6) (.imm 2) (.imm 0), .sel (.ref 5) (.ref 7) (.imm 0), .sel (.ref 2) (.ref 4) (.ref 8)]
def machineProc44260 : Proc Load := ⟨2, native44260, (.ldr 9), 96⟩
def vmProc44260 : Proc Arg := ⟨2, source44260, (.ref 9), 96⟩
theorem checked44260 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native44260 (.ldr 9) =
      (vm calls (.ref 9) source44260 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native44260 (.ldr 9)
    source44260 (.ref 9) rfl rfl
#print axioms checked44260

def native44468 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 2) (.wide 255 []), .pair .eq (.ldr 3) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .ge (.ldr 6) (.wide 24 []), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 8) (.wide 3 []), .pair .eq (.ldr 9) (.wide 3 []), .sel (.ldr 7) (.ldr 10) (.wide 0 []), .sel (.ldr 4) (.ldr 11) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 3 []), .pair .bit_and (.ldr 13) (.wide 3 []), .pair .eq (.ldr 14) (.wide 2 []), .pair .ushr (.ldr 1) (.wide 5 []), .pair .bit_and (.ldr 16) (.wide 1 []), .pair .eq (.ldr 17) (.wide 0 []), .sel (.ldr 15) (.ldr 18) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 6 []), .pair .bit_and (.ldr 20) (.wide 1 []), .pair .eq (.ldr 21) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 2 []), .pair .bit_and (.ldr 23) (.wide 1 []), .pair .eq (.ldr 24) (.wide 1 []), .sel (.ldr 19) (.wide 2 []) (.wide 0 []), .pair .eq (.ldr 14) (.wide 0 []), .sel (.ldr 27) (.wide 0 []) (.wide 1 []), .sel (.ldr 25) (.ldr 26) (.ldr 28), .sel (.ldr 22) (.wide 0 []) (.ldr 29), .sel (.ldr 12) (.ldr 30) (.wide 0 [])]
def source44468 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 2) (.imm 255), .pair .eq (.ref 3) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 5) (.imm 65535), .pair .ge (.ref 6) (.imm 24), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 8) (.imm 3), .pair .eq (.ref 9) (.imm 3), .sel (.ref 7) (.ref 10) (.imm 0), .sel (.ref 4) (.ref 11) (.imm 0), .pair .ushr (.ref 1) (.imm 3), .pair .bit_and (.ref 13) (.imm 3), .pair .eq (.ref 14) (.imm 2), .pair .ushr (.ref 1) (.imm 5), .pair .bit_and (.ref 16) (.imm 1), .pair .eq (.ref 17) (.imm 0), .sel (.ref 15) (.ref 18) (.imm 0), .pair .ushr (.ref 1) (.imm 6), .pair .bit_and (.ref 20) (.imm 1), .pair .eq (.ref 21) (.imm 1), .pair .ushr (.ref 1) (.imm 2), .pair .bit_and (.ref 23) (.imm 1), .pair .eq (.ref 24) (.imm 1), .sel (.ref 19) (.imm 2) (.imm 0), .pair .eq (.ref 14) (.imm 0), .sel (.ref 27) (.imm 0) (.imm 1), .sel (.ref 25) (.ref 26) (.ref 28), .sel (.ref 22) (.imm 0) (.ref 29), .sel (.ref 12) (.ref 30) (.imm 0)]
def machineProc44468 : Proc Load := ⟨2, native44468, (.ldr 31), 272⟩
def vmProc44468 : Proc Arg := ⟨2, source44468, (.ref 31), 272⟩
theorem checked44468 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native44468 (.ldr 31) =
      (vm calls (.ref 31) source44468 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native44468 (.ldr 31)
    source44468 (.ref 31) rfl rfl
#print axioms checked44468

def native45076 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 68 []), .pair .eq (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 0) (.wide 136 []), .pair .eq (.ldr 3) (.wide 0 []), .sel (.ldr 4) (.wide 0 []) (.wide 1 []), .sel (.ldr 2) (.ldr 5) (.wide 0 [])]
def source45076 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 68), .pair .eq (.ref 1) (.imm 0), .pair .bit_and (.ref 0) (.imm 136), .pair .eq (.ref 3) (.imm 0), .sel (.ref 4) (.imm 0) (.imm 1), .sel (.ref 2) (.ref 5) (.imm 0)]
def machineProc45076 : Proc Load := ⟨1, native45076, (.ldr 6), 64⟩
def vmProc45076 : Proc Arg := ⟨1, source45076, (.ref 6), 64⟩
theorem checked45076 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native45076 (.ldr 6) =
      (vm calls (.ref 6) source45076 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native45076 (.ldr 6)
    source45076 (.ref 6) rfl rfl
#print axioms checked45076

def native45224 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 24 []), .pair .eq (.ldr 2) (.wide 0 []), .pair .eq (.ldr 2) (.wide 127 []), .pair .ge (.ldr 2) (.wide 224 []), .pair .ushr (.ldr 1) (.wide 16 []), .pair .eq (.ldr 6) (.wide 43518 []), .sel (.ldr 7) (.wide 0 []) (.wide 1 []), .sel (.ldr 5) (.wide 0 []) (.ldr 8), .sel (.ldr 4) (.wide 0 []) (.ldr 9), .sel (.ldr 3) (.wide 0 []) (.ldr 10)]
def source45224 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 24), .pair .eq (.ref 2) (.imm 0), .pair .eq (.ref 2) (.imm 127), .pair .ge (.ref 2) (.imm 224), .pair .ushr (.ref 1) (.imm 16), .pair .eq (.ref 6) (.imm 43518), .sel (.ref 7) (.imm 0) (.imm 1), .sel (.ref 5) (.imm 0) (.ref 8), .sel (.ref 4) (.imm 0) (.ref 9), .sel (.ref 3) (.imm 0) (.ref 10)]
def machineProc45224 : Proc Load := ⟨1, native45224, (.ldr 11), 112⟩
def vmProc45224 : Proc Arg := ⟨1, source45224, (.ref 11), 112⟩
theorem checked45224 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native45224 (.ldr 11) =
      (vm calls (.ref 11) source45224 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native45224 (.ldr 11)
    source45224 (.ref 11) rfl rfl
#print axioms checked45224

def native45480 : List (Row Load) := [.pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 0) (.ldr 4), .pair .bit_and (.ldr 0) (.ldr 2), .pair .bit_and (.ldr 1) (.ldr 2), .pair .eq (.ldr 6) (.ldr 7), .pair .eq (.ldr 5) (.wide 0 []), .pair .eq (.ldr 5) (.ldr 4), .sel (.ldr 10) (.wide 0 []) (.wide 1 []), .sel (.ldr 9) (.wide 0 []) (.ldr 11), .sel (.ldr 8) (.ldr 12) (.wide 0 [])]
def source45480 : List (Row Arg) := [.pair .bit_and (.ref 2) (.imm 4294967295), .pair .bit_xor (.ref 3) (.imm 4294967295), .pair .bit_and (.ref 0) (.ref 4), .pair .bit_and (.ref 0) (.ref 2), .pair .bit_and (.ref 1) (.ref 2), .pair .eq (.ref 6) (.ref 7), .pair .eq (.ref 5) (.imm 0), .pair .eq (.ref 5) (.ref 4), .sel (.ref 10) (.imm 0) (.imm 1), .sel (.ref 9) (.imm 0) (.ref 11), .sel (.ref 8) (.ref 12) (.imm 0)]
def machineProc45480 : Proc Load := ⟨3, native45480, (.ldr 13), 128⟩
def vmProc45480 : Proc Arg := ⟨3, source45480, (.ref 13), 128⟩
theorem checked45480 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native45480 (.ldr 13) =
      (vm calls (.ref 13) source45480 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native45480 (.ldr 13)
    source45480 (.ref 13) rfl rfl
#print axioms checked45480

def native45736 : List (Row Load) := [.pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 4) (.wide 1 []), .pair .bit_and (.ldr 4) (.ldr 5), .pair .eq (.ldr 6) (.wide 0 []), .pair .ge (.ldr 4) (.wide 3 []), .pair .le (.ldr 4) (.wide 65535 [⟨1, 255⟩]), .sel (.ldr 8) (.ldr 9) (.wide 0 []), .call 45224 [(.ldr 0)], .call 45224 [(.ldr 2)], .pair .bit_and (.ldr 11) (.ldr 12), .call 45480 [(.ldr 0), (.ldr 0), (.ldr 3)], .call 45480 [(.ldr 2), (.ldr 0), (.ldr 3)], .pair .bit_and (.ldr 14) (.ldr 15), .pair .bit_and (.ldr 13) (.ldr 16), .pair .eq (.ldr 17) (.wide 1 []), .pair .eq (.ldr 0) (.ldr 2), .sel (.ldr 19) (.wide 0 []) (.wide 1 []), .sel (.ldr 18) (.ldr 20) (.wide 0 []), .sel (.ldr 10) (.ldr 21) (.wide 0 []), .sel (.ldr 7) (.ldr 22) (.wide 0 [])]
def source45736 : List (Row Arg) := [.pair .bit_and (.ref 1) (.imm 4294967295), .pair .bit_xor (.ref 3) (.imm 4294967295), .pair .wadd (.ref 4) (.imm 1), .pair .bit_and (.ref 4) (.ref 5), .pair .eq (.ref 6) (.imm 0), .pair .ge (.ref 4) (.imm 3), .pair .le (.ref 4) (.imm 16777215), .sel (.ref 8) (.ref 9) (.imm 0), .call 45224 [(.ref 0)], .call 45224 [(.ref 2)], .pair .bit_and (.ref 11) (.ref 12), .call 45480 [(.ref 0), (.ref 0), (.ref 3)], .call 45480 [(.ref 2), (.ref 0), (.ref 3)], .pair .bit_and (.ref 14) (.ref 15), .pair .bit_and (.ref 13) (.ref 16), .pair .eq (.ref 17) (.imm 1), .pair .eq (.ref 0) (.ref 2), .sel (.ref 19) (.imm 0) (.imm 1), .sel (.ref 18) (.ref 20) (.imm 0), .sel (.ref 10) (.ref 21) (.imm 0), .sel (.ref 7) (.ref 22) (.imm 0)]
def machineProc45736 : Proc Load := ⟨3, native45736, (.ldr 23), 208⟩
def vmProc45736 : Proc Arg := ⟨3, source45736, (.ref 23), 208⟩
theorem checked45736 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native45736 (.ldr 23) =
      (vm calls (.ref 23) source45736 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native45736 (.ldr 23)
    source45736 (.ref 23) rfl rfl
#print axioms checked45736

def native46196 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .ushr (.ldr 1) (.wide 32 []), .pair .ushr (.ldr 2) (.wide 32 []), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 8) (.ldr 10), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 9) (.ldr 12), .pair .ushr (.ldr 3) (.wide 32 []), .pair .bit_and (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 14) (.ldr 15), .sel (.ldr 13) (.ldr 16) (.wide 0 []), .sel (.ldr 11) (.ldr 17) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 19) (.wide 15 []), .pair .eq (.ldr 20) (.wide 15 []), .call 45224 [(.ldr 8)], .pair .eq (.ldr 22) (.wide 1 []), .call 45224 [(.ldr 9)], .pair .eq (.ldr 24) (.wide 1 []), .sel (.ldr 23) (.ldr 25) (.wide 0 []), .sel (.ldr 21) (.ldr 26) (.wide 0 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .eq (.ldr 7) (.wide 2 []), .sel (.ldr 29) (.wide 2 []) (.wide 0 []), .pair .eq (.ldr 5) (.wide 2 []), .pair .eq (.ldr 7) (.wide 5 []), .sel (.ldr 18) (.wide 3 []) (.wide 0 []), .sel (.ldr 32) (.ldr 33) (.wide 0 []), .sel (.ldr 31) (.ldr 34) (.wide 0 []), .sel (.ldr 28) (.ldr 30) (.ldr 35), .sel (.ldr 27) (.ldr 36) (.wide 0 [])]
def source46196 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 6) (.imm 255), .pair .ushr (.ref 1) (.imm 32), .pair .ushr (.ref 2) (.imm 32), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .eq (.ref 8) (.ref 10), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .eq (.ref 9) (.ref 12), .pair .ushr (.ref 3) (.imm 32), .pair .bit_and (.ref 3) (.imm 4294967295), .pair .eq (.ref 14) (.ref 15), .sel (.ref 13) (.ref 16) (.imm 0), .sel (.ref 11) (.ref 17) (.imm 0), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 19) (.imm 15), .pair .eq (.ref 20) (.imm 15), .call 45224 [(.ref 8)], .pair .eq (.ref 22) (.imm 1), .call 45224 [(.ref 9)], .pair .eq (.ref 24) (.imm 1), .sel (.ref 23) (.ref 25) (.imm 0), .sel (.ref 21) (.ref 26) (.imm 0), .pair .eq (.ref 5) (.imm 1), .pair .eq (.ref 7) (.imm 2), .sel (.ref 29) (.imm 2) (.imm 0), .pair .eq (.ref 5) (.imm 2), .pair .eq (.ref 7) (.imm 5), .sel (.ref 18) (.imm 3) (.imm 0), .sel (.ref 32) (.ref 33) (.imm 0), .sel (.ref 31) (.ref 34) (.imm 0), .sel (.ref 28) (.ref 30) (.ref 35), .sel (.ref 27) (.ref 36) (.imm 0)]
def machineProc46196 : Proc Load := ⟨4, native46196, (.ldr 37), 320⟩
def vmProc46196 : Proc Arg := ⟨4, source46196, (.ref 37), 320⟩
theorem checked46196 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 320 native46196 (.ldr 37) =
      (vm calls (.ref 37) source46196 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 320 native46196 (.ldr 37)
    source46196 (.ref 37) rfl rfl
#print axioms checked46196

def native46912 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 2) (.ldr 3), .sel (.ldr 4) (.wide 1 []) (.wide 0 [])]
def source46912 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .eq (.ref 2) (.ref 3), .sel (.ref 4) (.imm 1) (.imm 0)]
def machineProc46912 : Proc Load := ⟨2, native46912, (.ldr 5), 64⟩
def vmProc46912 : Proc Arg := ⟨2, source46912, (.ref 5), 64⟩
theorem checked46912 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native46912 (.ldr 5) =
      (vm calls (.ref 5) source46912 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native46912 (.ldr 5)
    source46912 (.ref 5) rfl rfl
#print axioms checked46912

def native47028 : List (Row Load) := [.pair .wsub (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 3) (.wide 0 []), .pair .lt (.ldr 3) (.wide 65535 []), .sel (.ldr 5) (.wide 1 []) (.wide 2 []), .sel (.ldr 4) (.wide 0 []) (.ldr 6)]
def source47028 : List (Row Arg) := [.pair .wsub (.ref 0) (.ref 1), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .eq (.ref 3) (.imm 0), .pair .lt (.ref 3) (.imm 65535), .sel (.ref 5) (.imm 1) (.imm 2), .sel (.ref 4) (.imm 0) (.ref 6)]
def machineProc47028 : Proc Load := ⟨2, native47028, (.ldr 7), 80⟩
def vmProc47028 : Proc Arg := ⟨2, source47028, (.ref 7), 80⟩
theorem checked47028 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native47028 (.ldr 7) =
      (vm calls (.ref 7) source47028 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native47028 (.ldr 7)
    source47028 (.ref 7) rfl rfl
#print axioms checked47028

def native47184 : List (Row Load) := [.pair .wsub (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65535⟩]), .pair .wsub (.ldr 2) (.ldr 1), .pair .bit_and (.ldr 6) (.wide 65535 [⟨1, 65535⟩]), .pair .wsub (.ldr 1) (.ldr 0), .pair .bit_and (.ldr 8) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 5) (.wide 0 []), .pair .le (.ldr 5) (.ldr 7), .pair .le (.ldr 9) (.ldr 3), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 11) (.wide 3 []) (.ldr 13), .sel (.ldr 10) (.wide 2 []) (.ldr 14)]
def source47184 : List (Row Arg) := [.pair .wsub (.ref 0) (.ref 1), .pair .bit_and (.ref 4) (.imm 4294967295), .pair .wsub (.ref 2) (.ref 1), .pair .bit_and (.ref 6) (.imm 4294967295), .pair .wsub (.ref 1) (.ref 0), .pair .bit_and (.ref 8) (.imm 4294967295), .pair .eq (.ref 5) (.imm 0), .pair .le (.ref 5) (.ref 7), .pair .le (.ref 9) (.ref 3), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 11) (.imm 3) (.ref 13), .sel (.ref 10) (.imm 2) (.ref 14)]
def machineProc47184 : Proc Load := ⟨4, native47184, (.ldr 15), 144⟩
def vmProc47184 : Proc Arg := ⟨4, source47184, (.ref 15), 144⟩
theorem checked47184 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native47184 (.ldr 15) =
      (vm calls (.ref 15) source47184 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native47184 (.ldr 15)
    source47184 (.ref 15) rfl rfl
#print axioms checked47184

def native47464 : List (Row Load) := [.pair .ushr (.ldr 3) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .ushr (.ldr 3) (.wide 1 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .eq (.ldr 8) (.wide 1 []), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 9) (.wide 0 []) (.wide 3 []), .pair .bit_or (.ldr 11) (.wide 2048 []), .sel (.ldr 9) (.wide 0 []) (.wide 3 []), .sel (.ldr 10) (.ldr 12) (.ldr 13), .pair .bit_or (.ldr 0) (.wide 2048 []), .sel (.ldr 10) (.ldr 15) (.ldr 0), .sel (.ldr 10) (.wide 1283 []) (.wide 2 []), .pair .gt (.ldr 2) (.wide 0 []), .pair .bit_or (.ldr 0) (.wide 768 []), .pair .eq (.ldr 0) (.wide 3 []), .sel (.ldr 20) (.wide 256 []) (.wide 1026 []), .sel (.ldr 6) (.ldr 19) (.ldr 21), .pair .eq (.ldr 0) (.wide 3 []), .sel (.ldr 23) (.ldr 14) (.ldr 17), .sel (.ldr 6) (.ldr 16) (.ldr 24), .sel (.ldr 18) (.ldr 22) (.ldr 25)]
def source47464 : List (Row Arg) := [.pair .ushr (.ref 3) (.imm 0), .pair .bit_and (.ref 4) (.imm 1), .pair .eq (.ref 5) (.imm 1), .pair .ushr (.ref 3) (.imm 1), .pair .bit_and (.ref 7) (.imm 1), .pair .eq (.ref 8) (.imm 1), .pair .eq (.ref 1) (.imm 1), .sel (.ref 9) (.imm 0) (.imm 3), .pair .bit_or (.ref 11) (.imm 2048), .sel (.ref 9) (.imm 0) (.imm 3), .sel (.ref 10) (.ref 12) (.ref 13), .pair .bit_or (.ref 0) (.imm 2048), .sel (.ref 10) (.ref 15) (.ref 0), .sel (.ref 10) (.imm 1283) (.imm 2), .pair .gt (.ref 2) (.imm 0), .pair .bit_or (.ref 0) (.imm 768), .pair .eq (.ref 0) (.imm 3), .sel (.ref 20) (.imm 256) (.imm 1026), .sel (.ref 6) (.ref 19) (.ref 21), .pair .eq (.ref 0) (.imm 3), .sel (.ref 23) (.ref 14) (.ref 17), .sel (.ref 6) (.ref 16) (.ref 24), .sel (.ref 18) (.ref 22) (.ref 25)]
def machineProc47464 : Proc Load := ⟨4, native47464, (.ldr 26), 224⟩
def vmProc47464 : Proc Arg := ⟨4, source47464, (.ref 26), 224⟩
theorem checked47464 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native47464 (.ldr 26) =
      (vm calls (.ref 26) source47464 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native47464 (.ldr 26)
    source47464 (.ref 26) rfl rfl
#print axioms checked47464

def native47976 : List (Row Load) := [.pair .bit_or (.ldr 0) (.wide 1792 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 4 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .eq (.ldr 8) (.wide 0 []), .sel (.ldr 6) (.ldr 9) (.wide 0 []), .sel (.ldr 5) (.ldr 10) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 2 []), .pair .bit_and (.ldr 12) (.wide 1 []), .pair .eq (.ldr 13) (.wide 1 []), .pair .eq (.ldr 2) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 16) (.ldr 4) (.ldr 0), .sel (.ldr 15) (.wide 0 []) (.ldr 17), .pair .ushr (.ldr 1) (.wide 1 []), .pair .bit_and (.ldr 19) (.wide 1 []), .pair .eq (.ldr 20) (.wide 1 []), .pair .bit_or (.ldr 0) (.wide 1536 []), .sel (.ldr 11) (.ldr 22) (.ldr 4), .sel (.ldr 21) (.ldr 23) (.ldr 0), .sel (.ldr 14) (.ldr 18) (.ldr 24)]
def source47976 : List (Row Arg) := [.pair .bit_or (.ref 0) (.imm 1792), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 3) (.imm 1), .pair .ushr (.ref 1) (.imm 4), .pair .bit_and (.ref 7) (.imm 1), .pair .eq (.ref 8) (.imm 0), .sel (.ref 6) (.ref 9) (.imm 0), .sel (.ref 5) (.ref 10) (.imm 0), .pair .ushr (.ref 1) (.imm 2), .pair .bit_and (.ref 12) (.imm 1), .pair .eq (.ref 13) (.imm 1), .pair .eq (.ref 2) (.imm 0), .pair .eq (.ref 2) (.imm 1), .sel (.ref 16) (.ref 4) (.ref 0), .sel (.ref 15) (.imm 0) (.ref 17), .pair .ushr (.ref 1) (.imm 1), .pair .bit_and (.ref 19) (.imm 1), .pair .eq (.ref 20) (.imm 1), .pair .bit_or (.ref 0) (.imm 1536), .sel (.ref 11) (.ref 22) (.ref 4), .sel (.ref 21) (.ref 23) (.ref 0), .sel (.ref 14) (.ref 18) (.ref 24)]
def machineProc47976 : Proc Load := ⟨4, native47976, (.ldr 25), 224⟩
def vmProc47976 : Proc Arg := ⟨4, source47976, (.ref 25), 224⟩
theorem checked47976 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native47976 (.ldr 25) =
      (vm calls (.ref 25) source47976 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native47976 (.ldr 25)
    source47976 (.ref 25) rfl rfl
#print axioms checked47976

def native48452 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 8) (.wide 65535 []), .pair .gt (.ldr 9) (.wide 0 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 10) (.wide 1 []) (.ldr 11), .pair .eq (.ldr 5) (.wide 1 []), .sel (.ldr 13) (.wide 2 []) (.ldr 5), .pair .bit_or (.ldr 5) (.wide 768 []), .pair .bit_or (.ldr 5) (.wide 1792 []), .sel (.ldr 12) (.ldr 15) (.ldr 16), .sel (.ldr 13) (.wide 1793 []) (.ldr 17), .pair .bit_or (.ldr 14) (.wide 768 []), .sel (.ldr 12) (.ldr 19) (.ldr 14), .pair .eq (.ldr 1) (.wide 0 []), .call 47464 [(.ldr 14), (.ldr 7), (.ldr 9), (.ldr 3)], .sel (.ldr 21) (.ldr 22) (.ldr 20), .pair .eq (.ldr 1) (.wide 2 []), .pair .eq (.ldr 2) (.wide 3 []), .sel (.ldr 25) (.ldr 23) (.wide 1 []), .pair .eq (.ldr 2) (.wide 0 []), .pair .bit_or (.ldr 5) (.wide 1792 []), .sel (.ldr 27) (.ldr 28) (.ldr 23), .sel (.ldr 13) (.ldr 26) (.ldr 29), .sel (.ldr 24) (.ldr 18) (.ldr 30)]
def source48452 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 8) (.imm 65535), .pair .gt (.ref 9) (.imm 0), .pair .eq (.ref 7) (.imm 1), .sel (.ref 10) (.imm 1) (.ref 11), .pair .eq (.ref 5) (.imm 1), .sel (.ref 13) (.imm 2) (.ref 5), .pair .bit_or (.ref 5) (.imm 768), .pair .bit_or (.ref 5) (.imm 1792), .sel (.ref 12) (.ref 15) (.ref 16), .sel (.ref 13) (.imm 1793) (.ref 17), .pair .bit_or (.ref 14) (.imm 768), .sel (.ref 12) (.ref 19) (.ref 14), .pair .eq (.ref 1) (.imm 0), .call 47464 [(.ref 14), (.ref 7), (.ref 9), (.ref 3)], .sel (.ref 21) (.ref 22) (.ref 20), .pair .eq (.ref 1) (.imm 2), .pair .eq (.ref 2) (.imm 3), .sel (.ref 25) (.ref 23) (.imm 1), .pair .eq (.ref 2) (.imm 0), .pair .bit_or (.ref 5) (.imm 1792), .sel (.ref 27) (.ref 28) (.ref 23), .sel (.ref 13) (.ref 26) (.ref 29), .sel (.ref 24) (.ref 18) (.ref 30)]
def machineProc48452 : Proc Load := ⟨4, native48452, (.ldr 31), 272⟩
def vmProc48452 : Proc Arg := ⟨4, source48452, (.ref 31), 272⟩
theorem checked48452 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native48452 (.ldr 31) =
      (vm calls (.ref 31) source48452 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native48452 (.ldr 31)
    source48452 (.ref 31) rfl rfl
#print axioms checked48452

def native49060 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 16 []), .pair .lt (.ldr 2) (.wide 2 []), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .eq (.ldr 7) (.wide 1 []), .pair .eq (.ldr 3) (.wide 3 []), .pair .gt (.ldr 3) (.wide 0 []), .sel (.ldr 8) (.ldr 9) (.ldr 10), .sel (.ldr 5) (.ldr 11) (.wide 0 []), .sel (.ldr 4) (.ldr 12) (.wide 0 []), .pair .eq (.ldr 2) (.wide 0 []), .sel (.ldr 13) (.ldr 14) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 16) (.wide 65535 [⟨1, 255⟩]), .pair .eq (.ldr 17) (.wide 0 []), .pair .ge (.ldr 3) (.wide 2 []), .sel (.ldr 15) (.ldr 19) (.wide 0 []), .pair .eq (.ldr 3) (.wide 2 []), .sel (.ldr 18) (.ldr 21) (.wide 0 []), .sel (.ldr 15) (.ldr 22) (.wide 0 []), .sel (.ldr 15) (.wide 1 []) (.wide 0 []), .sel (.ldr 20) (.wide 2 []) (.wide 0 []), .pair .bit_or (.ldr 24) (.ldr 25), .pair .eq (.ldr 3) (.wide 3 []), .sel (.ldr 27) (.wide 4 []) (.wide 0 []), .sel (.ldr 13) (.ldr 28) (.wide 0 []), .sel (.ldr 23) (.wide 8 []) (.wide 0 []), .pair .bit_or (.ldr 29) (.ldr 30), .pair .bit_or (.ldr 26) (.ldr 31)]
def source49060 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 16), .pair .lt (.ref 2) (.imm 2), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 6) (.imm 255), .pair .eq (.ref 7) (.imm 1), .pair .eq (.ref 3) (.imm 3), .pair .gt (.ref 3) (.imm 0), .sel (.ref 8) (.ref 9) (.ref 10), .sel (.ref 5) (.ref 11) (.imm 0), .sel (.ref 4) (.ref 12) (.imm 0), .pair .eq (.ref 2) (.imm 0), .sel (.ref 13) (.ref 14) (.imm 0), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 16) (.imm 16777215), .pair .eq (.ref 17) (.imm 0), .pair .ge (.ref 3) (.imm 2), .sel (.ref 15) (.ref 19) (.imm 0), .pair .eq (.ref 3) (.imm 2), .sel (.ref 18) (.ref 21) (.imm 0), .sel (.ref 15) (.ref 22) (.imm 0), .sel (.ref 15) (.imm 1) (.imm 0), .sel (.ref 20) (.imm 2) (.imm 0), .pair .bit_or (.ref 24) (.ref 25), .pair .eq (.ref 3) (.imm 3), .sel (.ref 27) (.imm 4) (.imm 0), .sel (.ref 13) (.ref 28) (.imm 0), .sel (.ref 23) (.imm 8) (.imm 0), .pair .bit_or (.ref 29) (.ref 30), .pair .bit_or (.ref 26) (.ref 31)]
def machineProc49060 : Proc Load := ⟨4, native49060, (.ldr 32), 272⟩
def vmProc49060 : Proc Arg := ⟨4, source49060, (.ref 32), 272⟩
theorem checked49060 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native49060 (.ldr 32) =
      (vm calls (.ref 32) source49060 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native49060 (.ldr 32)
    source49060 (.ref 32) rfl rfl
#print axioms checked49060

def native49704 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 8) (.wide 65535 []), .pair .ushr (.ldr 1) (.wide 32 []), .pair .ushr (.ldr 2) (.wide 32 []), .pair .bit_and (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 7) (.wide 22 []), .pair .eq (.ldr 13) (.wide 16 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .bit_or (.ldr 9) (.ldr 15), .pair .eq (.ldr 16) (.wide 0 []), .pair .wadd (.ldr 2) (.wide 65535 []), .call 46912 [(.ldr 1), (.ldr 18)], .sel (.ldr 17) (.ldr 19) (.wide 0 []), .sel (.ldr 14) (.ldr 20) (.wide 0 []), .pair .eq (.ldr 21) (.wide 1 []), .call 47028 [(.ldr 1), (.ldr 2)], .sel (.ldr 22) (.wide 1 []) (.ldr 23), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 25) (.wide 65535 []), .call 47184 [(.ldr 10), (.ldr 12), (.ldr 11), (.ldr 26)], .pair .bit_and (.ldr 7) (.wide 1 []), .pair .shl (.ldr 28) (.wide 8 []), .pair .bit_or (.ldr 5) (.ldr 29), .pair .shl (.ldr 9) (.wide 16 []), .pair .bit_or (.ldr 30) (.ldr 31), .pair .ushr (.ldr 3) (.wide 32 []), .pair .bit_and (.ldr 33) (.wide 1 []), .call 46912 [(.ldr 10), (.ldr 11)], .pair .shl (.ldr 35) (.wide 1 []), .pair .bit_or (.ldr 34) (.ldr 36), .pair .ushr (.ldr 7) (.wide 2 []), .pair .bit_and (.ldr 38) (.wide 1 []), .pair .eq (.ldr 39) (.wide 1 []), .pair .bit_and (.ldr 7) (.wide 23 []), .pair .eq (.ldr 41) (.wide 2 []), .sel (.ldr 42) (.wide 513 [⟨1, 1⟩]) (.wide 256 []), .sel (.ldr 40) (.wide 0 []) (.ldr 43), .pair .eq (.ldr 13) (.wide 16 []), .call 48452 [(.ldr 32), (.ldr 24), (.ldr 27), (.ldr 37)], .pair .wadd (.ldr 1) (.wide 1 []), .call 46912 [(.ldr 47), (.ldr 2)], .call 47976 [(.ldr 5), (.ldr 7), (.ldr 24), (.ldr 48)], .sel (.ldr 45) (.ldr 46) (.ldr 49), .pair .eq (.ldr 5) (.wide 0 []), .call 49060 [(.ldr 32), (.ldr 13), (.ldr 24), (.ldr 27)], .pair .shl (.ldr 52) (.wide 16 []), .pair .bit_or (.ldr 50) (.ldr 53), .sel (.ldr 51) (.ldr 44) (.ldr 54)]
def source49704 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 6) (.imm 255), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 8) (.imm 65535), .pair .ushr (.ref 1) (.imm 32), .pair .ushr (.ref 2) (.imm 32), .pair .bit_and (.ref 3) (.imm 4294967295), .pair .bit_and (.ref 7) (.imm 22), .pair .eq (.ref 13) (.imm 16), .pair .bit_and (.ref 7) (.imm 1), .pair .bit_or (.ref 9) (.ref 15), .pair .eq (.ref 16) (.imm 0), .pair .wadd (.ref 2) (.imm 65535), .call 46912 [(.ref 1), (.ref 18)], .sel (.ref 17) (.ref 19) (.imm 0), .sel (.ref 14) (.ref 20) (.imm 0), .pair .eq (.ref 21) (.imm 1), .call 47028 [(.ref 1), (.ref 2)], .sel (.ref 22) (.imm 1) (.ref 23), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 25) (.imm 65535), .call 47184 [(.ref 10), (.ref 12), (.ref 11), (.ref 26)], .pair .bit_and (.ref 7) (.imm 1), .pair .shl (.ref 28) (.imm 8), .pair .bit_or (.ref 5) (.ref 29), .pair .shl (.ref 9) (.imm 16), .pair .bit_or (.ref 30) (.ref 31), .pair .ushr (.ref 3) (.imm 32), .pair .bit_and (.ref 33) (.imm 1), .call 46912 [(.ref 10), (.ref 11)], .pair .shl (.ref 35) (.imm 1), .pair .bit_or (.ref 34) (.ref 36), .pair .ushr (.ref 7) (.imm 2), .pair .bit_and (.ref 38) (.imm 1), .pair .eq (.ref 39) (.imm 1), .pair .bit_and (.ref 7) (.imm 23), .pair .eq (.ref 41) (.imm 2), .sel (.ref 42) (.imm 66049) (.imm 256), .sel (.ref 40) (.imm 0) (.ref 43), .pair .eq (.ref 13) (.imm 16), .call 48452 [(.ref 32), (.ref 24), (.ref 27), (.ref 37)], .pair .wadd (.ref 1) (.imm 1), .call 46912 [(.ref 47), (.ref 2)], .call 47976 [(.ref 5), (.ref 7), (.ref 24), (.ref 48)], .sel (.ref 45) (.ref 46) (.ref 49), .pair .eq (.ref 5) (.imm 0), .call 49060 [(.ref 32), (.ref 13), (.ref 24), (.ref 27)], .pair .shl (.ref 52) (.imm 16), .pair .bit_or (.ref 50) (.ref 53), .sel (.ref 51) (.ref 44) (.ref 54)]
def machineProc49704 : Proc Load := ⟨4, native49704, (.ldr 55), 464⟩
def vmProc49704 : Proc Arg := ⟨4, source49704, (.ref 55), 464⟩
theorem checked49704 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 464 native49704 (.ldr 55) =
      (vm calls (.ref 55) source49704 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 464 native49704 (.ldr 55)
    source49704 (.ref 55) rfl rfl
#print axioms checked49704

def native50732 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .shl (.ldr 1) (.wide 1 []), .pair .gt (.ldr 0) (.ldr 3), .sel (.ldr 4) (.wide 1 []) (.wide 0 []), .sel (.ldr 2) (.wide 0 []) (.ldr 5)]
def source50732 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .shl (.ref 1) (.imm 1), .pair .gt (.ref 0) (.ref 3), .sel (.ref 4) (.imm 1) (.imm 0), .sel (.ref 2) (.imm 0) (.ref 5)]
def machineProc50732 : Proc Load := ⟨2, native50732, (.ldr 6), 64⟩
def vmProc50732 : Proc Arg := ⟨2, source50732, (.ref 6), 64⟩
theorem checked50732 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native50732 (.ldr 6) =
      (vm calls (.ref 6) source50732 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native50732 (.ldr 6)
    source50732 (.ref 6) rfl rfl
#print axioms checked50732

def native50868 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 0) (.wide 2 []), .pair .eq (.ldr 3) (.wide 0 []), .pair .bit_and (.ldr 0) (.wide 4 []), .pair .eq (.ldr 5) (.wide 0 []), .pair .bit_and (.ldr 0) (.wide 8 []), .pair .eq (.ldr 7) (.wide 0 []), .pair .bit_and (.ldr 0) (.wide 16 []), .pair .eq (.ldr 9) (.wide 0 []), .pair .bit_and (.ldr 0) (.wide 32 []), .pair .eq (.ldr 11) (.wide 0 []), .sel (.ldr 12) (.wide 5 []) (.wide 6 []), .sel (.ldr 10) (.wide 4 []) (.ldr 13), .sel (.ldr 8) (.wide 3 []) (.ldr 14), .sel (.ldr 6) (.wide 2 []) (.ldr 15), .sel (.ldr 4) (.wide 1 []) (.ldr 16), .sel (.ldr 2) (.wide 0 []) (.ldr 17)]
def source50868 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 0), .pair .bit_and (.ref 0) (.imm 2), .pair .eq (.ref 3) (.imm 0), .pair .bit_and (.ref 0) (.imm 4), .pair .eq (.ref 5) (.imm 0), .pair .bit_and (.ref 0) (.imm 8), .pair .eq (.ref 7) (.imm 0), .pair .bit_and (.ref 0) (.imm 16), .pair .eq (.ref 9) (.imm 0), .pair .bit_and (.ref 0) (.imm 32), .pair .eq (.ref 11) (.imm 0), .sel (.ref 12) (.imm 5) (.imm 6), .sel (.ref 10) (.imm 4) (.ref 13), .sel (.ref 8) (.imm 3) (.ref 14), .sel (.ref 6) (.imm 2) (.ref 15), .sel (.ref 4) (.imm 1) (.ref 16), .sel (.ref 2) (.imm 0) (.ref 17)]
def machineProc50868 : Proc Load := ⟨1, native50868, (.ldr 18), 160⟩
def vmProc50868 : Proc Arg := ⟨1, source50868, (.ref 18), 160⟩
theorem checked50868 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native50868 (.ldr 18) =
      (vm calls (.ref 18) source50868 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native50868 (.ldr 18)
    source50868 (.ref 18) rfl rfl
#print axioms checked50868

def native51256 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .gt (.ldr 3) (.wide 0 []), .pair .shl (.ldr 3) (.wide 3 []), .pair .ge (.ldr 2) (.ldr 7), .sel (.ldr 6) (.ldr 8) (.wide 0 []), .sel (.ldr 9) (.wide 3 []) (.wide 4 []), .pair .ushr (.ldr 3) (.wide 3 []), .pair .lt (.ldr 2) (.ldr 11), .pair .shl (.ldr 3) (.wide 1 []), .pair .lt (.ldr 2) (.ldr 13), .pair .gt (.ldr 3) (.wide 0 []), .sel (.ldr 14) (.wide 3 []) (.wide 1 []), .sel (.ldr 12) (.wide 4 []) (.ldr 16), .sel (.ldr 15) (.ldr 17) (.wide 1 []), .pair .eq (.ldr 5) (.wide 0 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .eq (.ldr 5) (.wide 3 []), .pair .eq (.ldr 1) (.wide 0 []), .sel (.ldr 22) (.wide 2 []) (.ldr 10), .sel (.ldr 21) (.ldr 23) (.ldr 10), .sel (.ldr 20) (.ldr 18) (.ldr 24), .sel (.ldr 19) (.wide 0 []) (.ldr 25), .pair .ushr (.ldr 0) (.wide 9 []), .pair .bit_and (.ldr 27) (.wide 1 []), .pair .eq (.ldr 28) (.wide 0 []), .pair .eq (.ldr 5) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 31) (.wide 1 []), .pair .eq (.ldr 32) (.wide 1 []), .sel (.ldr 33) (.ldr 26) (.wide 4 []), .sel (.ldr 30) (.wide 4 []) (.ldr 34), .sel (.ldr 29) (.ldr 26) (.ldr 35)]
def source51256 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .gt (.ref 3) (.imm 0), .pair .shl (.ref 3) (.imm 3), .pair .ge (.ref 2) (.ref 7), .sel (.ref 6) (.ref 8) (.imm 0), .sel (.ref 9) (.imm 3) (.imm 4), .pair .ushr (.ref 3) (.imm 3), .pair .lt (.ref 2) (.ref 11), .pair .shl (.ref 3) (.imm 1), .pair .lt (.ref 2) (.ref 13), .pair .gt (.ref 3) (.imm 0), .sel (.ref 14) (.imm 3) (.imm 1), .sel (.ref 12) (.imm 4) (.ref 16), .sel (.ref 15) (.ref 17) (.imm 1), .pair .eq (.ref 5) (.imm 0), .pair .eq (.ref 5) (.imm 1), .pair .eq (.ref 5) (.imm 3), .pair .eq (.ref 1) (.imm 0), .sel (.ref 22) (.imm 2) (.ref 10), .sel (.ref 21) (.ref 23) (.ref 10), .sel (.ref 20) (.ref 18) (.ref 24), .sel (.ref 19) (.imm 0) (.ref 25), .pair .ushr (.ref 0) (.imm 9), .pair .bit_and (.ref 27) (.imm 1), .pair .eq (.ref 28) (.imm 0), .pair .eq (.ref 5) (.imm 0), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 31) (.imm 1), .pair .eq (.ref 32) (.imm 1), .sel (.ref 33) (.ref 26) (.imm 4), .sel (.ref 30) (.imm 4) (.ref 34), .sel (.ref 29) (.ref 26) (.ref 35)]
def machineProc51256 : Proc Load := ⟨4, native51256, (.ldr 36), 304⟩
def vmProc51256 : Proc Arg := ⟨4, source51256, (.ref 36), 304⟩
theorem checked51256 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 304 native51256 (.ldr 36) =
      (vm calls (.ref 36) source51256 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 304 native51256 (.ldr 36)
    source51256 (.ref 36) rfl rfl
#print axioms checked51256

def native51968 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 6) (.wide 65535 [⟨1, 255⟩]), .pair .ushr (.ldr 0) (.wide 32 []), .pair .wmul (.ldr 3) (.wide 5 []), .pair .ge (.ldr 1) (.ldr 9), .pair .wmul (.ldr 3) (.wide 10 []), .pair .ge (.ldr 2) (.ldr 11), .pair .ushr (.ldr 8) (.wide 13 []), .pair .wadd (.wide 20 []) (.ldr 13), .pair .wmul (.ldr 3) (.ldr 14), .pair .ge (.ldr 1) (.ldr 15), .pair .ushr (.ldr 7) (.wide 13 []), .pair .wadd (.wide 30 []) (.ldr 17), .pair .wmul (.ldr 3) (.ldr 18), .pair .ge (.ldr 1) (.ldr 19), .pair .le (.ldr 3) (.wide 0 []), .pair .eq (.ldr 5) (.wide 0 []), .pair .eq (.ldr 5) (.wide 1 []), .sel (.ldr 10) (.wide 1 []) (.wide 0 []), .pair .gt (.ldr 7) (.wide 0 []), .sel (.ldr 20) (.wide 2 []) (.wide 0 []), .sel (.ldr 16) (.wide 2 []) (.wide 0 []), .sel (.ldr 12) (.wide 2 []) (.ldr 27), .sel (.ldr 25) (.ldr 26) (.ldr 28), .sel (.ldr 23) (.ldr 24) (.ldr 29), .sel (.ldr 22) (.wide 0 []) (.ldr 30), .sel (.ldr 21) (.wide 0 []) (.ldr 31)]
def source51968 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 6) (.imm 16777215), .pair .ushr (.ref 0) (.imm 32), .pair .wmul (.ref 3) (.imm 5), .pair .ge (.ref 1) (.ref 9), .pair .wmul (.ref 3) (.imm 10), .pair .ge (.ref 2) (.ref 11), .pair .ushr (.ref 8) (.imm 13), .pair .wadd (.imm 20) (.ref 13), .pair .wmul (.ref 3) (.ref 14), .pair .ge (.ref 1) (.ref 15), .pair .ushr (.ref 7) (.imm 13), .pair .wadd (.imm 30) (.ref 17), .pair .wmul (.ref 3) (.ref 18), .pair .ge (.ref 1) (.ref 19), .pair .le (.ref 3) (.imm 0), .pair .eq (.ref 5) (.imm 0), .pair .eq (.ref 5) (.imm 1), .sel (.ref 10) (.imm 1) (.imm 0), .pair .gt (.ref 7) (.imm 0), .sel (.ref 20) (.imm 2) (.imm 0), .sel (.ref 16) (.imm 2) (.imm 0), .sel (.ref 12) (.imm 2) (.ref 27), .sel (.ref 25) (.ref 26) (.ref 28), .sel (.ref 23) (.ref 24) (.ref 29), .sel (.ref 22) (.imm 0) (.ref 30), .sel (.ref 21) (.imm 0) (.ref 31)]
def machineProc51968 : Proc Load := ⟨4, native51968, (.ldr 32), 272⟩
def vmProc51968 : Proc Arg := ⟨4, source51968, (.ref 32), 272⟩
theorem checked51968 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native51968 (.ldr 32) =
      (vm calls (.ref 32) source51968 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native51968 (.ldr 32)
    source51968 (.ref 32) rfl rfl
#print axioms checked51968

def native52572 : List (Row Load) := [.pair .lt (.ldr 1) (.wide 99 []), .pair .lt (.ldr 0) (.wide 9 []), .pair .lt (.ldr 2) (.wide 6 []), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 4) (.ldr 6) (.wide 0 []), .sel (.ldr 3) (.ldr 7) (.wide 0 [])]
def source52572 : List (Row Arg) := [.pair .lt (.ref 1) (.imm 99), .pair .lt (.ref 0) (.imm 9), .pair .lt (.ref 2) (.imm 6), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 4) (.ref 6) (.imm 0), .sel (.ref 3) (.ref 7) (.imm 0)]
def machineProc52572 : Proc Load := ⟨3, native52572, (.ldr 8), 80⟩
def vmProc52572 : Proc Arg := ⟨3, source52572, (.ref 8), 80⟩
theorem checked52572 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native52572 (.ldr 8) =
      (vm calls (.ref 8) source52572 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native52572 (.ldr 8)
    source52572 (.ref 8) rfl rfl
#print axioms checked52572

def native52740 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 2 []), .pair .gt (.ldr 1) (.wide 0 []), .pair .lt (.ldr 1) (.wide 256 []), .sel (.ldr 5) (.ldr 6) (.wide 0 []), .sel (.ldr 4) (.ldr 7) (.wide 0 []), .pair .gt (.ldr 3) (.wide 0 []), .pair .wmul (.ldr 3) (.wide 6 []), .pair .ge (.ldr 2) (.ldr 10), .sel (.ldr 9) (.ldr 11) (.wide 0 []), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.ldr 13) (.wide 0 [])]
def source52740 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 2), .pair .gt (.ref 1) (.imm 0), .pair .lt (.ref 1) (.imm 256), .sel (.ref 5) (.ref 6) (.imm 0), .sel (.ref 4) (.ref 7) (.imm 0), .pair .gt (.ref 3) (.imm 0), .pair .wmul (.ref 3) (.imm 6), .pair .ge (.ref 2) (.ref 10), .sel (.ref 9) (.ref 11) (.imm 0), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 8) (.ref 13) (.imm 0)]
def machineProc52740 : Proc Load := ⟨4, native52740, (.ldr 14), 128⟩
def vmProc52740 : Proc Arg := ⟨4, source52740, (.ref 14), 128⟩
theorem checked52740 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native52740 (.ldr 14) =
      (vm calls (.ref 14) source52740 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native52740 (.ldr 14)
    source52740 (.ref 14) rfl rfl
#print axioms checked52740

def native53016 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 3) (.wide 255 []), .pair .lt (.ldr 4) (.wide 5 []), .sel (.ldr 5) (.ldr 4) (.wide 5 []), .pair .le (.ldr 2) (.wide 0 []), .pair .ushr (.ldr 2) (.wide 2 []), .pair .shl (.ldr 8) (.ldr 6), .pair .lt (.ldr 1) (.ldr 9), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 11) (.wide 255 []), .pair .ge (.ldr 4) (.ldr 12), .sel (.ldr 13) (.wide 2 []) (.wide 1 []), .sel (.ldr 10) (.wide 0 []) (.ldr 14), .sel (.ldr 7) (.wide 0 []) (.ldr 15)]
def source53016 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 3) (.imm 255), .pair .lt (.ref 4) (.imm 5), .sel (.ref 5) (.ref 4) (.imm 5), .pair .le (.ref 2) (.imm 0), .pair .ushr (.ref 2) (.imm 2), .pair .shl (.ref 8) (.ref 6), .pair .lt (.ref 1) (.ref 9), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 11) (.imm 255), .pair .ge (.ref 4) (.ref 12), .sel (.ref 13) (.imm 2) (.imm 1), .sel (.ref 10) (.imm 0) (.ref 14), .sel (.ref 7) (.imm 0) (.ref 15)]
def machineProc53016 : Proc Load := ⟨3, native53016, (.ldr 16), 144⟩
def vmProc53016 : Proc Arg := ⟨3, source53016, (.ref 16), 144⟩
theorem checked53016 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native53016 (.ldr 16) =
      (vm calls (.ref 16) source53016 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native53016 (.ldr 16)
    source53016 (.ref 16) rfl rfl
#print axioms checked53016

def native53324 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .ushr (.ldr 2) (.wide 1 []), .pair .ge (.ldr 1) (.ldr 4), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.wide 1 []) (.ldr 6)]
def source53324 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .ushr (.ref 2) (.imm 1), .pair .ge (.ref 1) (.ref 4), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 3) (.imm 1) (.ref 6)]
def machineProc53324 : Proc Load := ⟨3, native53324, (.ldr 7), 80⟩
def vmProc53324 : Proc Arg := ⟨3, source53324, (.ref 7), 80⟩
theorem checked53324 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native53324 (.ldr 7) =
      (vm calls (.ref 7) source53324 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native53324 (.ldr 7)
    source53324 (.ref 7) rfl rfl
#print axioms checked53324

def native53464 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 6) (.wide 63 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 8) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 10) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 32 []), .pair .ushr (.ldr 2) (.wide 32 []), .pair .eq (.ldr 12) (.ldr 13), .call 47028 [(.ldr 1), (.ldr 2)], .pair .ushr (.ldr 7) (.wide 2 []), .pair .bit_and (.ldr 16) (.wide 1 []), .pair .eq (.ldr 17) (.wide 1 []), .pair .ushr (.ldr 7) (.wide 4 []), .pair .bit_and (.ldr 19) (.wide 1 []), .pair .eq (.ldr 20) (.wide 1 []), .sel (.ldr 21) (.wide 3 []) (.wide 0 []), .pair .eq (.ldr 7) (.wide 18 []), .pair .eq (.ldr 9) (.wide 0 []), .sel (.ldr 24) (.wide 1 []) (.wide 0 []), .sel (.ldr 23) (.ldr 25) (.wide 0 []), .sel (.ldr 18) (.ldr 22) (.ldr 26), .sel (.ldr 14) (.ldr 27) (.wide 0 []), .pair .eq (.ldr 15) (.wide 0 []), .pair .shl (.ldr 11) (.wide 8 []), .pair .bit_or (.wide 2 []) (.ldr 30), .pair .eq (.ldr 15) (.wide 1 []), .sel (.ldr 32) (.wide 4 []) (.wide 0 []), .sel (.ldr 29) (.ldr 31) (.ldr 33), .pair .gt (.ldr 9) (.wide 0 []), .pair .eq (.ldr 11) (.wide 1 []), .sel (.ldr 35) (.wide 1 []) (.ldr 36), .sel (.ldr 14) (.ldr 34) (.wide 0 []), .sel (.ldr 37) (.ldr 38) (.wide 0 []), .pair .eq (.ldr 15) (.wide 0 []), .sel (.ldr 40) (.wide 3 []) (.wide 0 []), .pair .bit_and (.ldr 7) (.wide 18 []), .pair .eq (.ldr 42) (.wide 16 []), .sel (.ldr 43) (.ldr 39) (.wide 0 []), .sel (.ldr 18) (.ldr 41) (.ldr 44), .pair .eq (.ldr 5) (.wide 1 []), .pair .eq (.ldr 5) (.wide 2 []), .sel (.ldr 47) (.ldr 45) (.wide 0 []), .sel (.ldr 46) (.ldr 28) (.ldr 48)]
def source53464 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 6) (.imm 63), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 8) (.imm 65535), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 10) (.imm 1), .pair .ushr (.ref 1) (.imm 32), .pair .ushr (.ref 2) (.imm 32), .pair .eq (.ref 12) (.ref 13), .call 47028 [(.ref 1), (.ref 2)], .pair .ushr (.ref 7) (.imm 2), .pair .bit_and (.ref 16) (.imm 1), .pair .eq (.ref 17) (.imm 1), .pair .ushr (.ref 7) (.imm 4), .pair .bit_and (.ref 19) (.imm 1), .pair .eq (.ref 20) (.imm 1), .sel (.ref 21) (.imm 3) (.imm 0), .pair .eq (.ref 7) (.imm 18), .pair .eq (.ref 9) (.imm 0), .sel (.ref 24) (.imm 1) (.imm 0), .sel (.ref 23) (.ref 25) (.imm 0), .sel (.ref 18) (.ref 22) (.ref 26), .sel (.ref 14) (.ref 27) (.imm 0), .pair .eq (.ref 15) (.imm 0), .pair .shl (.ref 11) (.imm 8), .pair .bit_or (.imm 2) (.ref 30), .pair .eq (.ref 15) (.imm 1), .sel (.ref 32) (.imm 4) (.imm 0), .sel (.ref 29) (.ref 31) (.ref 33), .pair .gt (.ref 9) (.imm 0), .pair .eq (.ref 11) (.imm 1), .sel (.ref 35) (.imm 1) (.ref 36), .sel (.ref 14) (.ref 34) (.imm 0), .sel (.ref 37) (.ref 38) (.imm 0), .pair .eq (.ref 15) (.imm 0), .sel (.ref 40) (.imm 3) (.imm 0), .pair .bit_and (.ref 7) (.imm 18), .pair .eq (.ref 42) (.imm 16), .sel (.ref 43) (.ref 39) (.imm 0), .sel (.ref 18) (.ref 41) (.ref 44), .pair .eq (.ref 5) (.imm 1), .pair .eq (.ref 5) (.imm 2), .sel (.ref 47) (.ref 45) (.imm 0), .sel (.ref 46) (.ref 28) (.ref 48)]
def machineProc53464 : Proc Load := ⟨4, native53464, (.ldr 49), 416⟩
def vmProc53464 : Proc Arg := ⟨4, source53464, (.ref 49), 416⟩
theorem checked53464 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 416 native53464 (.ldr 49) =
      (vm calls (.ref 49) source53464 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 416 native53464 (.ldr 49)
    source53464 (.ref 49) rfl rfl
#print axioms checked53464

def native54416 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 8 []), .pair .lt (.ldr 0) (.wide 16 []), .sel (.ldr 2) (.wide 12832 [⟨1, 12336⟩, ⟨2, 20256⟩, ⟨3, 3403⟩]) (.wide 10 []), .sel (.ldr 1) (.wide 21576 [⟨1, 20564⟩, ⟨2, 12591⟩, ⟨3, 12590⟩]) (.ldr 3), .pair .bit_and (.ldr 0) (.wide 7 []), .pair .shl (.ldr 5) (.wide 3 []), .pair .ushr (.ldr 4) (.ldr 6), .pair .bit_and (.ldr 7) (.wide 255 [])]
def source54416 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 8), .pair .lt (.ref 0) (.imm 16), .sel (.ref 2) (.imm 957946345412375072) (.imm 10), .sel (.ref 1) (.imm 3543824036068086856) (.ref 3), .pair .bit_and (.ref 0) (.imm 7), .pair .shl (.ref 5) (.imm 3), .pair .ushr (.ref 4) (.ref 6), .pair .bit_and (.ref 7) (.imm 255)]
def machineProc54416 : Proc Load := ⟨1, native54416, (.ldr 8), 80⟩
def vmProc54416 : Proc Arg := ⟨1, source54416, (.ref 8), 80⟩
theorem checked54416 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native54416 (.ldr 8) =
      (vm calls (.ref 8) source54416 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native54416 (.ldr 8)
    source54416 (.ref 8) rfl rfl
#print axioms checked54416

def native54620 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 8 []), .sel (.ldr 1) (.wide 28515 [⟨1, 29806⟩, ⟨2, 28261⟩, ⟨3, 11636⟩]) (.wide 25964 [⟨1, 26478⟩, ⟨2, 26740⟩]), .pair .bit_and (.ldr 0) (.wide 7 []), .pair .shl (.ldr 3) (.wide 3 []), .pair .ushr (.ldr 2) (.ldr 4), .pair .bit_and (.ldr 5) (.wide 255 [])]
def source54620 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 8), .sel (.ref 1) (.imm 3275364211029340003) (.imm 114849160783212), .pair .bit_and (.ref 0) (.imm 7), .pair .shl (.ref 3) (.imm 3), .pair .ushr (.ref 2) (.ref 4), .pair .bit_and (.ref 5) (.imm 255)]
def machineProc54620 : Proc Load := ⟨1, native54620, (.ldr 6), 64⟩
def vmProc54620 : Proc Arg := ⟨1, source54620, (.ref 6), 64⟩
theorem checked54620 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native54620 (.ldr 6) =
      (vm calls (.ref 6) source54620 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native54620 (.ldr 6)
    source54620 (.ref 6) rfl rfl
#print axioms checked54620

def native54776 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 8 []), .pair .lt (.ldr 0) (.wide 16 []), .sel (.ldr 2) (.wide 25901 [⟨1, 25454⟩, ⟨2, 25711⟩, ⟨3, 28265⟩]) (.wide 103 []), .sel (.ldr 1) (.wide 29300 [⟨1, 28257⟩, ⟨2, 26227⟩, ⟨3, 29285⟩]) (.ldr 3), .pair .bit_and (.ldr 0) (.wide 7 []), .pair .shl (.ldr 5) (.wide 3 []), .pair .ushr (.ldr 4) (.ldr 6), .pair .bit_and (.ldr 7) (.wide 255 [])]
def source54776 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 8), .pair .lt (.ref 0) (.imm 16), .sel (.ref 2) (.imm 7956000646299018541) (.imm 103), .sel (.ref 1) (.imm 8243107338930713204) (.ref 3), .pair .bit_and (.ref 0) (.imm 7), .pair .shl (.ref 5) (.imm 3), .pair .ushr (.ref 4) (.ref 6), .pair .bit_and (.ref 7) (.imm 255)]
def machineProc54776 : Proc Load := ⟨1, native54776, (.ldr 8), 80⟩
def vmProc54776 : Proc Arg := ⟨1, source54776, (.ref 8), 80⟩
theorem checked54776 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native54776 (.ldr 8) =
      (vm calls (.ref 8) source54776 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native54776 (.ldr 8)
    source54776 (.ref 8) rfl rfl
#print axioms checked54776

def native54980 : List (Row Load) := [.pair .ge (.ldr 0) (.ldr 1), .pair .le (.ldr 0) (.ldr 2), .sel (.ldr 4) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.ldr 5) (.wide 0 [])]
def source54980 : List (Row Arg) := [.pair .ge (.ref 0) (.ref 1), .pair .le (.ref 0) (.ref 2), .sel (.ref 4) (.imm 1) (.imm 0), .sel (.ref 3) (.ref 5) (.imm 0)]
def machineProc54980 : Proc Load := ⟨3, native54980, (.ldr 6), 64⟩
def vmProc54980 : Proc Arg := ⟨3, source54980, (.ref 6), 64⟩
theorem checked54980 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native54980 (.ldr 6) =
      (vm calls (.ref 6) source54980 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native54980 (.ldr 6)
    source54980 (.ref 6) rfl rfl
#print axioms checked54980

def native55104 : List (Row Load) := [.call 54980 [(.ldr 0), (.wide 65 []), (.wide 90 [])], .pair .eq (.ldr 1) (.wide 1 []), .pair .bit_or (.ldr 0) (.wide 32 []), .sel (.ldr 2) (.ldr 3) (.ldr 0)]
def source55104 : List (Row Arg) := [.call 54980 [(.ref 0), (.imm 65), (.imm 90)], .pair .eq (.ref 1) (.imm 1), .pair .bit_or (.ref 0) (.imm 32), .sel (.ref 2) (.ref 3) (.ref 0)]
def machineProc55104 : Proc Load := ⟨1, native55104, (.ldr 4), 48⟩
def vmProc55104 : Proc Arg := ⟨1, source55104, (.ref 4), 48⟩
theorem checked55104 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native55104 (.ldr 4) =
      (vm calls (.ref 4) source55104 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native55104 (.ldr 4)
    source55104 (.ref 4) rfl rfl
#print axioms checked55104

def native55216 : List (Row Load) := [.call 55104 [(.ldr 0)], .call 54980 [(.ldr 1), (.wide 97 []), (.wide 122 [])], .call 54980 [(.ldr 1), (.wide 48 []), (.wide 57 [])], .pair .bit_or (.ldr 2) (.ldr 3)]
def source55216 : List (Row Arg) := [.call 55104 [(.ref 0)], .call 54980 [(.ref 1), (.imm 97), (.imm 122)], .call 54980 [(.ref 1), (.imm 48), (.imm 57)], .pair .bit_or (.ref 2) (.ref 3)]
def machineProc55216 : Proc Load := ⟨1, native55216, (.ldr 4), 48⟩
def vmProc55216 : Proc Arg := ⟨1, source55216, (.ref 4), 48⟩
theorem checked55216 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native55216 (.ldr 4) =
      (vm calls (.ref 4) source55216 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native55216 (.ldr 4)
    source55216 (.ref 4) rfl rfl
#print axioms checked55216

def native55324 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 4 []), .pair .bit_and (.ldr 2) (.wide 255 []), .call 55104 [(.ldr 1)], .call 55216 [(.ldr 1)], .pair .eq (.ldr 1) (.wide 45 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .pair .bit_or (.ldr 5) (.ldr 7), .call 54620 [(.ldr 3)], .pair .eq (.ldr 4) (.ldr 9), .pair .lt (.ldr 3) (.wide 14 []), .pair .ushr (.ldr 0) (.wide 12 []), .pair .bit_and (.ldr 12) (.wide 1 []), .sel (.ldr 11) (.ldr 13) (.wide 0 []), .sel (.ldr 10) (.ldr 14) (.wide 0 []), .call 54776 [(.ldr 3)], .pair .eq (.ldr 4) (.ldr 16), .pair .lt (.ldr 3) (.wide 17 []), .pair .ushr (.ldr 0) (.wide 13 []), .pair .bit_and (.ldr 19) (.wide 1 []), .sel (.ldr 18) (.ldr 20) (.wide 0 []), .sel (.ldr 17) (.ldr 21) (.wide 0 []), .pair .bit_and (.ldr 0) (.wide 49152 [⟨1, 65535⟩, ⟨2, 65535⟩]), .pair .eq (.ldr 3) (.wide 14 []), .pair .ushr (.ldr 0) (.wide 12 []), .pair .bit_and (.ldr 25) (.wide 1 []), .sel (.ldr 24) (.ldr 26) (.wide 0 []), .pair .eq (.ldr 3) (.wide 17 []), .pair .ushr (.ldr 0) (.wide 13 []), .pair .bit_and (.ldr 29) (.wide 1 []), .sel (.ldr 28) (.ldr 30) (.wide 0 []), .pair .eq (.ldr 31) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 14 []), .pair .bit_and (.ldr 33) (.wide 1 []), .pair .bit_and (.ldr 27) (.ldr 34), .pair .eq (.ldr 35) (.wide 1 []), .pair .bit_or (.wide 3 []) (.ldr 23), .pair .shl (.ldr 27) (.wide 12 []), .pair .bit_or (.ldr 37) (.ldr 38), .sel (.ldr 36) (.wide 15 []) (.ldr 39), .sel (.ldr 32) (.wide 15 []) (.ldr 40), .pair .eq (.ldr 1) (.wide 58 []), .pair .gt (.ldr 3) (.wide 0 []), .sel (.ldr 43) (.ldr 41) (.wide 15 []), .pair .eq (.ldr 8) (.wide 1 []), .pair .lt (.ldr 3) (.wide 60 []), .pair .bit_or (.wide 2 []) (.ldr 23), .pair .wadd (.ldr 3) (.wide 1 []), .pair .shl (.ldr 48) (.wide 4 []), .pair .bit_or (.ldr 47) (.ldr 49), .pair .shl (.ldr 15) (.wide 12 []), .pair .shl (.ldr 22) (.wide 13 []), .pair .bit_or (.ldr 51) (.ldr 52), .pair .bit_or (.ldr 50) (.ldr 53), .sel (.ldr 46) (.ldr 54) (.wide 15 []), .sel (.ldr 45) (.ldr 55) (.wide 15 []), .sel (.ldr 42) (.ldr 44) (.ldr 56)]
def source55324 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 4), .pair .bit_and (.ref 2) (.imm 255), .call 55104 [(.ref 1)], .call 55216 [(.ref 1)], .pair .eq (.ref 1) (.imm 45), .sel (.ref 6) (.imm 1) (.imm 0), .pair .bit_or (.ref 5) (.ref 7), .call 54620 [(.ref 3)], .pair .eq (.ref 4) (.ref 9), .pair .lt (.ref 3) (.imm 14), .pair .ushr (.ref 0) (.imm 12), .pair .bit_and (.ref 12) (.imm 1), .sel (.ref 11) (.ref 13) (.imm 0), .sel (.ref 10) (.ref 14) (.imm 0), .call 54776 [(.ref 3)], .pair .eq (.ref 4) (.ref 16), .pair .lt (.ref 3) (.imm 17), .pair .ushr (.ref 0) (.imm 13), .pair .bit_and (.ref 19) (.imm 1), .sel (.ref 18) (.ref 20) (.imm 0), .sel (.ref 17) (.ref 21) (.imm 0), .pair .bit_and (.ref 0) (.imm 281474976694272), .pair .eq (.ref 3) (.imm 14), .pair .ushr (.ref 0) (.imm 12), .pair .bit_and (.ref 25) (.imm 1), .sel (.ref 24) (.ref 26) (.imm 0), .pair .eq (.ref 3) (.imm 17), .pair .ushr (.ref 0) (.imm 13), .pair .bit_and (.ref 29) (.imm 1), .sel (.ref 28) (.ref 30) (.imm 0), .pair .eq (.ref 31) (.imm 1), .pair .ushr (.ref 0) (.imm 14), .pair .bit_and (.ref 33) (.imm 1), .pair .bit_and (.ref 27) (.ref 34), .pair .eq (.ref 35) (.imm 1), .pair .bit_or (.imm 3) (.ref 23), .pair .shl (.ref 27) (.imm 12), .pair .bit_or (.ref 37) (.ref 38), .sel (.ref 36) (.imm 15) (.ref 39), .sel (.ref 32) (.imm 15) (.ref 40), .pair .eq (.ref 1) (.imm 58), .pair .gt (.ref 3) (.imm 0), .sel (.ref 43) (.ref 41) (.imm 15), .pair .eq (.ref 8) (.imm 1), .pair .lt (.ref 3) (.imm 60), .pair .bit_or (.imm 2) (.ref 23), .pair .wadd (.ref 3) (.imm 1), .pair .shl (.ref 48) (.imm 4), .pair .bit_or (.ref 47) (.ref 49), .pair .shl (.ref 15) (.imm 12), .pair .shl (.ref 22) (.imm 13), .pair .bit_or (.ref 51) (.ref 52), .pair .bit_or (.ref 50) (.ref 53), .sel (.ref 46) (.ref 54) (.imm 15), .sel (.ref 45) (.ref 55) (.imm 15), .sel (.ref 42) (.ref 44) (.ref 56)]
def machineProc55324 : Proc Load := ⟨2, native55324, (.ldr 57), 480⟩
def vmProc55324 : Proc Arg := ⟨2, source55324, (.ref 57), 480⟩
theorem checked55324 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 480 native55324 (.ldr 57) =
      (vm calls (.ref 57) source55324 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 480 native55324 (.ldr 57)
    source55324 (.ref 57) rfl rfl
#print axioms checked55324

def native56416 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 12 []), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 15 []), .pair .ushr (.ldr 0) (.wide 48 []), .pair .bit_and (.ldr 6) (.wide 15 []), .pair .eq (.ldr 1) (.wide 32 []), .pair .eq (.ldr 1) (.wide 9 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.ldr 10), .call 54980 [(.ldr 1), (.wide 48 []), (.wide 57 [])], .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 13) (.wide 65535 []), .pair .wmul (.ldr 14) (.wide 10 []), .pair .wsub (.ldr 1) (.wide 48 []), .pair .wadd (.ldr 15) (.ldr 16), .pair .eq (.ldr 12) (.wide 1 []), .pair .lt (.ldr 7) (.wide 4 []), .pair .bit_or (.wide 4 []) (.wide 4096 []), .pair .shl (.ldr 17) (.wide 16 []), .pair .bit_or (.ldr 20) (.ldr 21), .pair .wadd (.ldr 7) (.wide 1 []), .pair .shl (.ldr 23) (.wide 48 []), .pair .bit_or (.ldr 22) (.ldr 24), .sel (.ldr 19) (.ldr 25) (.wide 15 []), .sel (.ldr 18) (.ldr 26) (.wide 15 []), .pair .eq (.ldr 11) (.wide 1 []), .pair .eq (.ldr 1) (.wide 127 []), .pair .ge (.ldr 1) (.wide 32 []), .sel (.ldr 30) (.wide 1 []) (.wide 0 []), .sel (.ldr 29) (.wide 0 []) (.ldr 31), .sel (.ldr 28) (.wide 1 []) (.ldr 32), .pair .bit_and (.ldr 0) (.wide 49152 [⟨1, 65535⟩, ⟨2, 65535⟩]), .pair .eq (.ldr 3) (.wide 1 []), .pair .gt (.ldr 7) (.wide 0 []), .pair .bit_or (.wide 5 []) (.wide 16384 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 38) (.wide 65535 []), .pair .shl (.ldr 39) (.wide 16 []), .pair .bit_or (.ldr 37) (.ldr 40), .sel (.ldr 36) (.ldr 41) (.wide 15 []), .pair .bit_or (.wide 5 []) (.ldr 34), .sel (.ldr 35) (.ldr 42) (.ldr 43), .pair .eq (.ldr 1) (.wide 13 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 11) (.wide 1 []), .pair .eq (.ldr 5) (.wide 3 []), .sel (.ldr 48) (.ldr 0) (.wide 15 []), .sel (.ldr 47) (.ldr 49) (.ldr 27), .pair .eq (.ldr 33) (.wide 1 []), .pair .bit_or (.wide 4 []) (.ldr 34), .sel (.ldr 51) (.ldr 52) (.wide 15 []), .sel (.ldr 46) (.ldr 50) (.ldr 53), .sel (.ldr 45) (.ldr 44) (.ldr 54)]
def source56416 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 12), .pair .bit_and (.ref 2) (.imm 1), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 15), .pair .ushr (.ref 0) (.imm 48), .pair .bit_and (.ref 6) (.imm 15), .pair .eq (.ref 1) (.imm 32), .pair .eq (.ref 1) (.imm 9), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.imm 1) (.ref 10), .call 54980 [(.ref 1), (.imm 48), (.imm 57)], .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 13) (.imm 65535), .pair .wmul (.ref 14) (.imm 10), .pair .wsub (.ref 1) (.imm 48), .pair .wadd (.ref 15) (.ref 16), .pair .eq (.ref 12) (.imm 1), .pair .lt (.ref 7) (.imm 4), .pair .bit_or (.imm 4) (.imm 4096), .pair .shl (.ref 17) (.imm 16), .pair .bit_or (.ref 20) (.ref 21), .pair .wadd (.ref 7) (.imm 1), .pair .shl (.ref 23) (.imm 48), .pair .bit_or (.ref 22) (.ref 24), .sel (.ref 19) (.ref 25) (.imm 15), .sel (.ref 18) (.ref 26) (.imm 15), .pair .eq (.ref 11) (.imm 1), .pair .eq (.ref 1) (.imm 127), .pair .ge (.ref 1) (.imm 32), .sel (.ref 30) (.imm 1) (.imm 0), .sel (.ref 29) (.imm 0) (.ref 31), .sel (.ref 28) (.imm 1) (.ref 32), .pair .bit_and (.ref 0) (.imm 281474976694272), .pair .eq (.ref 3) (.imm 1), .pair .gt (.ref 7) (.imm 0), .pair .bit_or (.imm 5) (.imm 16384), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 38) (.imm 65535), .pair .shl (.ref 39) (.imm 16), .pair .bit_or (.ref 37) (.ref 40), .sel (.ref 36) (.ref 41) (.imm 15), .pair .bit_or (.imm 5) (.ref 34), .sel (.ref 35) (.ref 42) (.ref 43), .pair .eq (.ref 1) (.imm 13), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 11) (.imm 1), .pair .eq (.ref 5) (.imm 3), .sel (.ref 48) (.ref 0) (.imm 15), .sel (.ref 47) (.ref 49) (.ref 27), .pair .eq (.ref 33) (.imm 1), .pair .bit_or (.imm 4) (.ref 34), .sel (.ref 51) (.ref 52) (.imm 15), .sel (.ref 46) (.ref 50) (.ref 53), .sel (.ref 45) (.ref 44) (.ref 54)]
def machineProc56416 : Proc Load := ⟨2, native56416, (.ldr 55), 464⟩
def vmProc56416 : Proc Arg := ⟨2, source56416, (.ref 55), 464⟩
theorem checked56416 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 464 native56416 (.ldr 55) =
      (vm calls (.ref 55) source56416 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 464 native56416 (.ldr 55)
    source56416 (.ref 55) rfl rfl
#print axioms checked56416

def native57496 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 2) (.wide 15 []), .pair .ushr (.ldr 0) (.wide 4 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .bit_and (.ldr 0) (.wide 49152 [⟨1, 65535⟩, ⟨2, 65535⟩]), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 7) (.wide 65535 []), .pair .wadd (.ldr 8) (.wide 1 []), .call 54416 [(.ldr 5)], .pair .eq (.ldr 1) (.ldr 10), .pair .eq (.ldr 5) (.wide 16 []), .pair .wadd (.ldr 5) (.wide 1 []), .pair .shl (.ldr 13) (.wide 4 []), .sel (.ldr 12) (.wide 1 []) (.ldr 14), .sel (.ldr 11) (.ldr 15) (.wide 15 []), .pair .eq (.ldr 1) (.wide 13 []), .pair .bit_or (.wide 6 []) (.ldr 6), .pair .bit_or (.wide 2 []) (.ldr 6), .pair .bit_or (.ldr 19) (.wide 12288 []), .call 55324 [(.ldr 20), (.ldr 1)], .sel (.ldr 17) (.ldr 18) (.ldr 21), .pair .eq (.ldr 1) (.wide 10 []), .pair .ushr (.ldr 0) (.wide 14 []), .pair .bit_and (.ldr 24) (.wide 1 []), .pair .eq (.ldr 25) (.wide 1 []), .pair .bit_or (.wide 7 []) (.ldr 6), .sel (.ldr 26) (.ldr 27) (.wide 15 []), .sel (.ldr 23) (.ldr 28) (.wide 15 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 30) (.wide 65535 []), .pair .le (.ldr 9) (.ldr 31), .pair .bit_and (.ldr 0) (.wide 16384 [⟨1, 65535⟩]), .pair .bit_or (.wide 7 []) (.ldr 33), .pair .shl (.ldr 9) (.wide 32 []), .pair .bit_or (.ldr 34) (.ldr 35), .sel (.ldr 32) (.ldr 36) (.wide 15 []), .pair .lt (.ldr 3) (.wide 2 []), .pair .eq (.ldr 3) (.wide 0 []), .sel (.ldr 39) (.ldr 16) (.ldr 22), .pair .lt (.ldr 3) (.wide 5 []), .pair .eq (.ldr 3) (.wide 2 []), .call 55324 [(.ldr 0), (.ldr 1)], .call 56416 [(.ldr 0), (.ldr 1)], .sel (.ldr 42) (.ldr 43) (.ldr 44), .pair .eq (.ldr 3) (.wide 5 []), .pair .eq (.ldr 1) (.wide 10 []), .pair .bit_or (.wide 1 []) (.ldr 6), .sel (.ldr 47) (.ldr 48) (.wide 15 []), .pair .eq (.ldr 3) (.wide 6 []), .pair .eq (.ldr 3) (.wide 7 []), .sel (.ldr 51) (.ldr 37) (.wide 15 []), .sel (.ldr 50) (.ldr 29) (.ldr 52), .sel (.ldr 46) (.ldr 49) (.ldr 53), .sel (.ldr 41) (.ldr 45) (.ldr 54), .sel (.ldr 38) (.ldr 40) (.ldr 55)]
def source57496 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 2) (.imm 15), .pair .ushr (.ref 0) (.imm 4), .pair .bit_and (.ref 4) (.imm 255), .pair .bit_and (.ref 0) (.imm 281474976694272), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 7) (.imm 65535), .pair .wadd (.ref 8) (.imm 1), .call 54416 [(.ref 5)], .pair .eq (.ref 1) (.ref 10), .pair .eq (.ref 5) (.imm 16), .pair .wadd (.ref 5) (.imm 1), .pair .shl (.ref 13) (.imm 4), .sel (.ref 12) (.imm 1) (.ref 14), .sel (.ref 11) (.ref 15) (.imm 15), .pair .eq (.ref 1) (.imm 13), .pair .bit_or (.imm 6) (.ref 6), .pair .bit_or (.imm 2) (.ref 6), .pair .bit_or (.ref 19) (.imm 12288), .call 55324 [(.ref 20), (.ref 1)], .sel (.ref 17) (.ref 18) (.ref 21), .pair .eq (.ref 1) (.imm 10), .pair .ushr (.ref 0) (.imm 14), .pair .bit_and (.ref 24) (.imm 1), .pair .eq (.ref 25) (.imm 1), .pair .bit_or (.imm 7) (.ref 6), .sel (.ref 26) (.ref 27) (.imm 15), .sel (.ref 23) (.ref 28) (.imm 15), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 30) (.imm 65535), .pair .le (.ref 9) (.ref 31), .pair .bit_and (.ref 0) (.imm 4294918144), .pair .bit_or (.imm 7) (.ref 33), .pair .shl (.ref 9) (.imm 32), .pair .bit_or (.ref 34) (.ref 35), .sel (.ref 32) (.ref 36) (.imm 15), .pair .lt (.ref 3) (.imm 2), .pair .eq (.ref 3) (.imm 0), .sel (.ref 39) (.ref 16) (.ref 22), .pair .lt (.ref 3) (.imm 5), .pair .eq (.ref 3) (.imm 2), .call 55324 [(.ref 0), (.ref 1)], .call 56416 [(.ref 0), (.ref 1)], .sel (.ref 42) (.ref 43) (.ref 44), .pair .eq (.ref 3) (.imm 5), .pair .eq (.ref 1) (.imm 10), .pair .bit_or (.imm 1) (.ref 6), .sel (.ref 47) (.ref 48) (.imm 15), .pair .eq (.ref 3) (.imm 6), .pair .eq (.ref 3) (.imm 7), .sel (.ref 51) (.ref 37) (.imm 15), .sel (.ref 50) (.ref 29) (.ref 52), .sel (.ref 46) (.ref 49) (.ref 53), .sel (.ref 41) (.ref 45) (.ref 54), .sel (.ref 38) (.ref 40) (.ref 55)]
def machineProc57496 : Proc Load := ⟨2, native57496, (.ldr 56), 464⟩
def vmProc57496 : Proc Arg := ⟨2, source57496, (.ref 56), 464⟩
theorem checked57496 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 464 native57496 (.ldr 56) =
      (vm calls (.ref 56) source57496 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 464 native57496 (.ldr 56)
    source57496 (.ref 56) rfl rfl
#print axioms checked57496

def native58600 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 1) (.wide 15 []), .pair .eq (.ldr 2) (.wide 15 []), .pair .eq (.ldr 2) (.wide 7 []), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 7) (.wide 65535 []), .pair .eq (.ldr 6) (.ldr 8), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 4) (.ldr 10) (.wide 0 []), .sel (.ldr 3) (.wide 2 []) (.ldr 11)]
def source58600 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 1) (.imm 15), .pair .eq (.ref 2) (.imm 15), .pair .eq (.ref 2) (.imm 7), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 5) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 7) (.imm 65535), .pair .eq (.ref 6) (.ref 8), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 4) (.ref 10) (.imm 0), .sel (.ref 3) (.imm 2) (.ref 11)]
def machineProc58600 : Proc Load := ⟨1, native58600, (.ldr 12), 112⟩
def vmProc58600 : Proc Arg := ⟨1, source58600, (.ref 12), 112⟩
theorem checked58600 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native58600 (.ldr 12) =
      (vm calls (.ref 12) source58600 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native58600 (.ldr 12)
    source58600 (.ref 12) rfl rfl
#print axioms checked58600

def native58856 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .call 54980 [(.ldr 1), (.wide 16 []), (.wide 120 [])], .pair .eq (.ldr 1) (.wide 10 []), .pair .eq (.ldr 1) (.wide 19 []), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 4) (.wide 1 []) (.ldr 6), .sel (.ldr 2) (.ldr 3) (.ldr 7)]
def source58856 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .call 54980 [(.ref 1), (.imm 16), (.imm 120)], .pair .eq (.ref 1) (.imm 10), .pair .eq (.ref 1) (.imm 19), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 4) (.imm 1) (.ref 6), .sel (.ref 2) (.ref 3) (.ref 7)]
def machineProc58856 : Proc Load := ⟨2, native58856, (.ldr 8), 80⟩
def vmProc58856 : Proc Arg := ⟨2, source58856, (.ref 8), 80⟩
theorem checked58856 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native58856 (.ldr 8) =
      (vm calls (.ref 8) source58856 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native58856 (.ldr 8)
    source58856 (.ref 8) rfl rfl
#print axioms checked58856

def native59044 : List (Row Load) := [.pair .eq (.ldr 2) (.wide 43 []), .pair .eq (.ldr 2) (.wide 45 []), .pair .eq (.ldr 2) (.wide 47 []), .pair .eq (.ldr 2) (.wide 61 []), .pair .eq (.ldr 2) (.wide 95 []), .sel (.ldr 7) (.wide 1 []) (.wide 0 []), .sel (.ldr 6) (.wide 1 []) (.ldr 8), .sel (.ldr 5) (.wide 1 []) (.ldr 9), .sel (.ldr 4) (.wide 1 []) (.ldr 10), .sel (.ldr 3) (.wide 1 []) (.ldr 11), .call 55216 [(.ldr 2)], .pair .bit_or (.ldr 13) (.ldr 12), .call 54980 [(.ldr 2), (.wide 48 []), (.wide 57 [])], .call 54980 [(.ldr 2), (.wide 97 []), (.wide 102 [])], .pair .bit_or (.ldr 15) (.ldr 16), .pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 2) (.wide 105 []), .sel (.ldr 19) (.wide 1 []) (.wide 0 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 45 []), .sel (.ldr 22) (.wide 1 []) (.wide 0 []), .sel (.ldr 21) (.ldr 23) (.ldr 17), .sel (.ldr 18) (.ldr 20) (.ldr 24), .pair .eq (.ldr 0) (.wide 1 []), .sel (.ldr 26) (.ldr 14) (.ldr 25)]
def source59044 : List (Row Arg) := [.pair .eq (.ref 2) (.imm 43), .pair .eq (.ref 2) (.imm 45), .pair .eq (.ref 2) (.imm 47), .pair .eq (.ref 2) (.imm 61), .pair .eq (.ref 2) (.imm 95), .sel (.ref 7) (.imm 1) (.imm 0), .sel (.ref 6) (.imm 1) (.ref 8), .sel (.ref 5) (.imm 1) (.ref 9), .sel (.ref 4) (.imm 1) (.ref 10), .sel (.ref 3) (.imm 1) (.ref 11), .call 55216 [(.ref 2)], .pair .bit_or (.ref 13) (.ref 12), .call 54980 [(.ref 2), (.imm 48), (.imm 57)], .call 54980 [(.ref 2), (.imm 97), (.imm 102)], .pair .bit_or (.ref 15) (.ref 16), .pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 2) (.imm 105), .sel (.ref 19) (.imm 1) (.imm 0), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 45), .sel (.ref 22) (.imm 1) (.imm 0), .sel (.ref 21) (.ref 23) (.ref 17), .sel (.ref 18) (.ref 20) (.ref 24), .pair .eq (.ref 0) (.imm 1), .sel (.ref 26) (.ref 14) (.ref 25)]
def machineProc59044 : Proc Load := ⟨3, native59044, (.ldr 27), 240⟩
def vmProc59044 : Proc Arg := ⟨3, source59044, (.ref 27), 240⟩
theorem checked59044 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native59044 (.ldr 27) =
      (vm calls (.ref 27) source59044 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native59044 (.ldr 27)
    source59044 (.ref 27) rfl rfl
#print axioms checked59044

def native59616 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 1 []), .pair .lt (.ldr 0) (.wide 50 []), .pair .ge (.ldr 0) (.wide 1600 []), .pair .shl (.ldr 0) (.wide 1 []), .sel (.ldr 4) (.wide 3200 []) (.ldr 5), .sel (.ldr 3) (.wide 50 []) (.ldr 6), .sel (.ldr 2) (.wide 3200 []) (.ldr 7)]
def source59616 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 1), .pair .lt (.ref 0) (.imm 50), .pair .ge (.ref 0) (.imm 1600), .pair .shl (.ref 0) (.imm 1), .sel (.ref 4) (.imm 3200) (.ref 5), .sel (.ref 3) (.imm 50) (.ref 6), .sel (.ref 2) (.imm 3200) (.ref 7)]
def machineProc59616 : Proc Load := ⟨2, native59616, (.ldr 8), 80⟩
def vmProc59616 : Proc Arg := ⟨2, source59616, (.ref 8), 80⟩
theorem checked59616 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native59616 (.ldr 8) =
      (vm calls (.ref 8) source59616 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native59616 (.ldr 8)
    source59616 (.ref 8) rfl rfl
#print axioms checked59616

def native59796 : List (Row Load) := [.pair .gt (.ldr 3) (.wide 16320 []), .sel (.ldr 4) (.wide 16320 []) (.ldr 3), .pair .gt (.ldr 5) (.ldr 2), .pair .wsub (.ldr 5) (.ldr 2), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .gt (.ldr 0) (.ldr 1), .pair .wsub (.ldr 0) (.ldr 1), .sel (.ldr 9) (.ldr 10) (.wide 0 []), .pair .lt (.ldr 11) (.wide 1360 []), .sel (.ldr 12) (.ldr 11) (.wide 1360 []), .pair .eq (.ldr 2) (.wide 0 []), .sel (.ldr 14) (.ldr 8) (.wide 0 []), .pair .le (.ldr 13) (.ldr 8), .sel (.ldr 16) (.ldr 13) (.ldr 15), .pair .gt (.ldr 17) (.wide 0 []), .pair .wadd (.ldr 1) (.ldr 17), .pair .eq (.ldr 19) (.ldr 0), .pair .lt (.ldr 17) (.ldr 8), .sel (.ldr 21) (.wide 1 []) (.wide 0 []), .sel (.ldr 20) (.ldr 22) (.wide 0 []), .sel (.ldr 18) (.ldr 23) (.wide 0 []), .pair .bit_and (.ldr 17) (.wide 65535 []), .pair .shl (.ldr 24) (.wide 16 []), .pair .bit_or (.ldr 25) (.ldr 26)]
def source59796 : List (Row Arg) := [.pair .gt (.ref 3) (.imm 16320), .sel (.ref 4) (.imm 16320) (.ref 3), .pair .gt (.ref 5) (.ref 2), .pair .wsub (.ref 5) (.ref 2), .sel (.ref 6) (.ref 7) (.imm 0), .pair .gt (.ref 0) (.ref 1), .pair .wsub (.ref 0) (.ref 1), .sel (.ref 9) (.ref 10) (.imm 0), .pair .lt (.ref 11) (.imm 1360), .sel (.ref 12) (.ref 11) (.imm 1360), .pair .eq (.ref 2) (.imm 0), .sel (.ref 14) (.ref 8) (.imm 0), .pair .le (.ref 13) (.ref 8), .sel (.ref 16) (.ref 13) (.ref 15), .pair .gt (.ref 17) (.imm 0), .pair .wadd (.ref 1) (.ref 17), .pair .eq (.ref 19) (.ref 0), .pair .lt (.ref 17) (.ref 8), .sel (.ref 21) (.imm 1) (.imm 0), .sel (.ref 20) (.ref 22) (.imm 0), .sel (.ref 18) (.ref 23) (.imm 0), .pair .bit_and (.ref 17) (.imm 65535), .pair .shl (.ref 24) (.imm 16), .pair .bit_or (.ref 25) (.ref 26)]
def machineProc59796 : Proc Load := ⟨4, native59796, (.ldr 27), 240⟩
def vmProc59796 : Proc Arg := ⟨4, source59796, (.ref 27), 240⟩
theorem checked59796 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native59796 (.ldr 27) =
      (vm calls (.ref 27) source59796 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native59796 (.ldr 27)
    source59796 (.ref 27) rfl rfl
#print axioms checked59796

def native60328 : List (Row Load) := [.pair .wadd (.ldr 0) (.ldr 1), .pair .gt (.ldr 3) (.ldr 2), .pair .lt (.ldr 3) (.wide 0 []), .sel (.ldr 5) (.wide 0 []) (.ldr 3), .sel (.ldr 4) (.ldr 2) (.ldr 6)]
def source60328 : List (Row Arg) := [.pair .wadd (.ref 0) (.ref 1), .pair .gt (.ref 3) (.ref 2), .pair .lt (.ref 3) (.imm 0), .sel (.ref 5) (.imm 0) (.ref 3), .sel (.ref 4) (.ref 2) (.ref 6)]
def machineProc60328 : Proc Load := ⟨3, native60328, (.ldr 7), 80⟩
def vmProc60328 : Proc Arg := ⟨3, source60328, (.ref 7), 80⟩
theorem checked60328 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native60328 (.ldr 7) =
      (vm calls (.ref 7) source60328 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native60328 (.ldr 7)
    source60328 (.ref 7) rfl rfl
#print axioms checked60328

def native60468 : List (Row Load) := [.pair .ushr (.ldr 2) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 1 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 2 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .eq (.ldr 1) (.wide 80 []), .pair .eq (.ldr 1) (.wide 443 []), .sel (.ldr 10) (.wide 1 []) (.ldr 11), .pair .eq (.ldr 9) (.wide 1 []), .pair .gt (.ldr 3) (.wide 0 []), .sel (.ldr 13) (.ldr 14) (.wide 1 []), .sel (.ldr 15) (.wide 1 []) (.wide 2 []), .pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 19) (.wide 1 []) (.ldr 16), .sel (.ldr 12) (.ldr 20) (.wide 0 []), .sel (.ldr 18) (.wide 0 []) (.ldr 21), .sel (.ldr 17) (.wide 1 []) (.ldr 22)]
def source60468 : List (Row Arg) := [.pair .ushr (.ref 2) (.imm 0), .pair .bit_and (.ref 4) (.imm 1), .pair .ushr (.ref 2) (.imm 1), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 2) (.imm 2), .pair .bit_and (.ref 8) (.imm 1), .pair .eq (.ref 1) (.imm 80), .pair .eq (.ref 1) (.imm 443), .sel (.ref 10) (.imm 1) (.ref 11), .pair .eq (.ref 9) (.imm 1), .pair .gt (.ref 3) (.imm 0), .sel (.ref 13) (.ref 14) (.imm 1), .sel (.ref 15) (.imm 1) (.imm 2), .pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 5) (.imm 1), .pair .eq (.ref 7) (.imm 1), .sel (.ref 19) (.imm 1) (.ref 16), .sel (.ref 12) (.ref 20) (.imm 0), .sel (.ref 18) (.imm 0) (.ref 21), .sel (.ref 17) (.imm 1) (.ref 22)]
def machineProc60468 : Proc Load := ⟨4, native60468, (.ldr 23), 208⟩
def vmProc60468 : Proc Arg := ⟨4, source60468, (.ref 23), 208⟩
theorem checked60468 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native60468 (.ldr 23) =
      (vm calls (.ref 23) source60468 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native60468 (.ldr 23)
    source60468 (.ref 23) rfl rfl
#print axioms checked60468

def native60912 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 3) (.wide 1 []), .pair .bit_and (.ldr 3) (.ldr 4), .pair .eq (.ldr 5) (.wide 0 []), .pair .ushr (.ldr 2) (.wide 24 []), .pair .bit_and (.ldr 7) (.wide 255 []), .pair .eq (.ldr 8) (.wide 255 []), .pair .eq (.ldr 2) (.wide 0 []), .sel (.ldr 6) (.ldr 9) (.wide 0 []), .sel (.ldr 10) (.wide 1 []) (.ldr 11), .pair .lt (.ldr 1) (.wide 16 []), .pair .gt (.ldr 1) (.wide 65535 []), .sel (.ldr 14) (.wide 0 []) (.wide 1 []), .sel (.ldr 13) (.wide 0 []) (.ldr 15), .sel (.ldr 16) (.wide 1 []) (.wide 0 []), .sel (.ldr 12) (.ldr 17) (.wide 0 [])]
def source60912 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_xor (.ref 2) (.imm 4294967295), .pair .wadd (.ref 3) (.imm 1), .pair .bit_and (.ref 3) (.ref 4), .pair .eq (.ref 5) (.imm 0), .pair .ushr (.ref 2) (.imm 24), .pair .bit_and (.ref 7) (.imm 255), .pair .eq (.ref 8) (.imm 255), .pair .eq (.ref 2) (.imm 0), .sel (.ref 6) (.ref 9) (.imm 0), .sel (.ref 10) (.imm 1) (.ref 11), .pair .lt (.ref 1) (.imm 16), .pair .gt (.ref 1) (.imm 65535), .sel (.ref 14) (.imm 0) (.imm 1), .sel (.ref 13) (.imm 0) (.ref 15), .sel (.ref 16) (.imm 1) (.imm 0), .sel (.ref 12) (.ref 17) (.imm 0)]
def machineProc60912 : Proc Load := ⟨2, native60912, (.ldr 18), 160⟩
def vmProc60912 : Proc Arg := ⟨2, source60912, (.ref 18), 160⟩
theorem checked60912 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native60912 (.ldr 18) =
      (vm calls (.ref 18) source60912 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native60912 (.ldr 18)
    source60912 (.ref 18) rfl rfl
#print axioms checked60912

def native61292 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 4 []), .sel (.ldr 4) (.wide 3 []) (.wide 7 []), .pair .le (.ldr 2) (.wide 0 []), .pair .le (.ldr 1) (.wide 0 []), .pair .gt (.ldr 1) (.ldr 2), .pair .lt (.ldr 0) (.ldr 3), .pair .wsub (.ldr 2) (.ldr 1), .pair .gt (.ldr 0) (.ldr 10), .pair .bit_and (.ldr 0) (.ldr 5), .pair .eq (.ldr 12) (.wide 0 []), .sel (.ldr 13) (.wide 1 []) (.wide 0 []), .sel (.ldr 11) (.wide 0 []) (.ldr 14), .sel (.ldr 9) (.wide 0 []) (.ldr 15), .sel (.ldr 8) (.wide 0 []) (.ldr 16), .sel (.ldr 7) (.wide 0 []) (.ldr 17), .sel (.ldr 6) (.wide 0 []) (.ldr 18)]
def source61292 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 4), .sel (.ref 4) (.imm 3) (.imm 7), .pair .le (.ref 2) (.imm 0), .pair .le (.ref 1) (.imm 0), .pair .gt (.ref 1) (.ref 2), .pair .lt (.ref 0) (.ref 3), .pair .wsub (.ref 2) (.ref 1), .pair .gt (.ref 0) (.ref 10), .pair .bit_and (.ref 0) (.ref 5), .pair .eq (.ref 12) (.imm 0), .sel (.ref 13) (.imm 1) (.imm 0), .sel (.ref 11) (.imm 0) (.ref 14), .sel (.ref 9) (.imm 0) (.ref 15), .sel (.ref 8) (.imm 0) (.ref 16), .sel (.ref 7) (.imm 0) (.ref 17), .sel (.ref 6) (.imm 0) (.ref 18)]
def machineProc61292 : Proc Load := ⟨4, native61292, (.ldr 19), 176⟩
def vmProc61292 : Proc Arg := ⟨4, source61292, (.ref 19), 176⟩
theorem checked61292 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native61292 (.ldr 19) =
      (vm calls (.ref 19) source61292 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native61292 (.ldr 19)
    source61292 (.ref 19) rfl rfl
#print axioms checked61292

def native61672 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 0 []), .pair .ge (.ldr 0) (.ldr 2), .pair .ge (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 0) (.wide 31 []), .pair .ushr (.ldr 1) (.ldr 6), .pair .bit_and (.ldr 7) (.wide 1 []), .sel (.ldr 5) (.wide 0 []) (.ldr 8), .sel (.ldr 4) (.wide 0 []) (.ldr 9), .sel (.ldr 3) (.wide 0 []) (.ldr 10)]
def source61672 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 0), .pair .ge (.ref 0) (.ref 2), .pair .ge (.ref 0) (.imm 32), .pair .bit_and (.ref 0) (.imm 31), .pair .ushr (.ref 1) (.ref 6), .pair .bit_and (.ref 7) (.imm 1), .sel (.ref 5) (.imm 0) (.ref 8), .sel (.ref 4) (.imm 0) (.ref 9), .sel (.ref 3) (.imm 0) (.ref 10)]
def machineProc61672 : Proc Load := ⟨3, native61672, (.ldr 11), 112⟩
def vmProc61672 : Proc Arg := ⟨3, source61672, (.ref 11), 112⟩
theorem checked61672 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native61672 (.ldr 11) =
      (vm calls (.ref 11) source61672 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native61672 (.ldr 11)
    source61672 (.ref 11) rfl rfl
#print axioms checked61672

def native61888 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 4095 []), .pair .bit_and (.ldr 1) (.wide 4095 []), .pair .eq (.ldr 2) (.ldr 3), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 5) (.wide 255 []), .pair .eq (.ldr 6) (.wide 0 []), .sel (.ldr 7) (.wide 1 []) (.wide 2 []), .sel (.ldr 4) (.ldr 8) (.wide 0 [])]
def source61888 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4095), .pair .bit_and (.ref 1) (.imm 4095), .pair .eq (.ref 2) (.ref 3), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 5) (.imm 255), .pair .eq (.ref 6) (.imm 0), .sel (.ref 7) (.imm 1) (.imm 2), .sel (.ref 4) (.ref 8) (.imm 0)]
def machineProc61888 : Proc Load := ⟨2, native61888, (.ldr 9), 96⟩
def vmProc61888 : Proc Arg := ⟨2, source61888, (.ref 9), 96⟩
theorem checked61888 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native61888 (.ldr 9) =
      (vm calls (.ref 9) source61888 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native61888 (.ldr 9)
    source61888 (.ref 9) rfl rfl
#print axioms checked61888

def native62072 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 3 []), .pair .ge (.ldr 1) (.wide 14 []), .pair .ge (.ldr 2) (.wide 0 []), .pair .wadd (.ldr 1) (.ldr 2), .pair .le (.ldr 7) (.ldr 3), .sel (.ldr 8) (.wide 1 []) (.wide 0 []), .sel (.ldr 6) (.ldr 9) (.wide 0 []), .sel (.ldr 5) (.ldr 10) (.wide 0 []), .sel (.ldr 4) (.ldr 11) (.wide 0 [])]
def source62072 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 3), .pair .ge (.ref 1) (.imm 14), .pair .ge (.ref 2) (.imm 0), .pair .wadd (.ref 1) (.ref 2), .pair .le (.ref 7) (.ref 3), .sel (.ref 8) (.imm 1) (.imm 0), .sel (.ref 6) (.ref 9) (.imm 0), .sel (.ref 5) (.ref 10) (.imm 0), .sel (.ref 4) (.ref 11) (.imm 0)]
def machineProc62072 : Proc Load := ⟨4, native62072, (.ldr 12), 112⟩
def vmProc62072 : Proc Arg := ⟨4, source62072, (.ref 12), 112⟩
theorem checked62072 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native62072 (.ldr 12) =
      (vm calls (.ref 12) source62072 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native62072 (.ldr 12)
    source62072 (.ref 12) rfl rfl
#print axioms checked62072

def native62304 : List (Row Load) := [.pair .ushr (.ldr 1) (.wide 48 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .eq (.ldr 7) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 16 []), .pair .bit_and (.ldr 9) (.wide 1 []), .pair .eq (.ldr 10) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 33 []), .pair .bit_and (.ldr 12) (.wide 1 []), .pair .eq (.ldr 13) (.wide 1 []), .sel (.ldr 11) (.ldr 14) (.wide 0 []), .sel (.ldr 8) (.ldr 15) (.wide 0 []), .pair .eq (.ldr 3) (.wide 0 []), .pair .ge (.ldr 3) (.wide 128 []), .sel (.ldr 17) (.wide 1 []) (.ldr 18), .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .gt (.ldr 20) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 32 []), .pair .ge (.ldr 22) (.ldr 2), .sel (.ldr 19) (.ldr 23) (.wide 0 []), .sel (.ldr 21) (.ldr 24) (.wide 0 []), .pair .wsub (.wide 0 []) (.ldr 5), .pair .bit_and (.ldr 5) (.ldr 26), .sel (.ldr 25) (.ldr 27) (.wide 0 []), .sel (.ldr 16) (.ldr 28) (.wide 0 [])]
def source62304 : List (Row Arg) := [.pair .ushr (.ref 1) (.imm 48), .pair .bit_and (.ref 4) (.imm 65535), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 6) (.imm 1), .pair .eq (.ref 7) (.imm 1), .pair .ushr (.ref 1) (.imm 16), .pair .bit_and (.ref 9) (.imm 1), .pair .eq (.ref 10) (.imm 1), .pair .ushr (.ref 1) (.imm 33), .pair .bit_and (.ref 12) (.imm 1), .pair .eq (.ref 13) (.imm 1), .sel (.ref 11) (.ref 14) (.imm 0), .sel (.ref 8) (.ref 15) (.imm 0), .pair .eq (.ref 3) (.imm 0), .pair .ge (.ref 3) (.imm 128), .sel (.ref 17) (.imm 1) (.ref 18), .pair .bit_and (.ref 0) (.imm 4294967295), .pair .gt (.ref 20) (.imm 0), .pair .ushr (.ref 0) (.imm 32), .pair .ge (.ref 22) (.ref 2), .sel (.ref 19) (.ref 23) (.imm 0), .sel (.ref 21) (.ref 24) (.imm 0), .pair .wsub (.imm 0) (.ref 5), .pair .bit_and (.ref 5) (.ref 26), .sel (.ref 25) (.ref 27) (.imm 0), .sel (.ref 16) (.ref 28) (.imm 0)]
def machineProc62304 : Proc Load := ⟨4, native62304, (.ldr 29), 256⟩
def vmProc62304 : Proc Arg := ⟨4, source62304, (.ref 29), 256⟩
theorem checked62304 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 256 native62304 (.ldr 29) =
      (vm calls (.ref 29) source62304 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 256 native62304 (.ldr 29)
    source62304 (.ref 29) rfl rfl
#print axioms checked62304

def native62848 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .bit_and (.ldr 1) (.wide 65535 []), .pair .eq (.ldr 4) (.ldr 5), .pair .ushr (.ldr 2) (.wide 15 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 9 []), .pair .bit_and (.ldr 9) (.wide 1 []), .pair .bit_and (.ldr 2) (.wide 15 []), .pair .eq (.ldr 8) (.wide 1 []), .pair .eq (.ldr 10) (.wide 0 []), .pair .eq (.ldr 11) (.wide 0 []), .pair .gt (.ldr 3) (.wide 0 []), .sel (.ldr 15) (.wide 1 []) (.wide 0 []), .pair .eq (.ldr 11) (.wide 3 []), .sel (.ldr 17) (.wide 3 []) (.wide 0 []), .sel (.ldr 14) (.ldr 16) (.ldr 18), .sel (.ldr 13) (.ldr 19) (.wide 0 []), .sel (.ldr 12) (.ldr 20) (.wide 0 []), .sel (.ldr 6) (.ldr 21) (.wide 0 [])]
def source62848 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .bit_and (.ref 1) (.imm 65535), .pair .eq (.ref 4) (.ref 5), .pair .ushr (.ref 2) (.imm 15), .pair .bit_and (.ref 7) (.imm 1), .pair .ushr (.ref 2) (.imm 9), .pair .bit_and (.ref 9) (.imm 1), .pair .bit_and (.ref 2) (.imm 15), .pair .eq (.ref 8) (.imm 1), .pair .eq (.ref 10) (.imm 0), .pair .eq (.ref 11) (.imm 0), .pair .gt (.ref 3) (.imm 0), .sel (.ref 15) (.imm 1) (.imm 0), .pair .eq (.ref 11) (.imm 3), .sel (.ref 17) (.imm 3) (.imm 0), .sel (.ref 14) (.ref 16) (.ref 18), .sel (.ref 13) (.ref 19) (.imm 0), .sel (.ref 12) (.ref 20) (.imm 0), .sel (.ref 6) (.ref 21) (.imm 0)]
def machineProc62848 : Proc Load := ⟨4, native62848, (.ldr 22), 192⟩
def vmProc62848 : Proc Arg := ⟨4, source62848, (.ref 22), 192⟩
theorem checked62848 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native62848 (.ldr 22) =
      (vm calls (.ref 22) source62848 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native62848 (.ldr 22)
    source62848 (.ref 22) rfl rfl
#print axioms checked62848

def native63264 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 1 []), .pair .gt (.ldr 0) (.wide 6 []), .sel (.ldr 2) (.wide 0 []) (.ldr 0), .sel (.ldr 1) (.wide 0 []) (.ldr 3)]
def source63264 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 1), .pair .gt (.ref 0) (.imm 6), .sel (.ref 2) (.imm 0) (.ref 0), .sel (.ref 1) (.imm 0) (.ref 3)]
def machineProc63264 : Proc Load := ⟨1, native63264, (.ldr 4), 48⟩
def vmProc63264 : Proc Arg := ⟨1, source63264, (.ref 4), 48⟩
theorem checked63264 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native63264 (.ldr 4) =
      (vm calls (.ref 4) source63264 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native63264 (.ldr 4)
    source63264 (.ref 4) rfl rfl
#print axioms checked63264

def native63380 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .bit_or (.ldr 1) (.ldr 2), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 6) (.wide 1 []), .pair .eq (.ldr 7) (.wide 0 []), .pair .gt (.ldr 3) (.wide 0 []), .sel (.ldr 11) (.wide 1 []) (.wide 0 []), .sel (.ldr 10) (.ldr 12) (.wide 0 []), .sel (.ldr 9) (.ldr 13) (.wide 0 []), .sel (.ldr 8) (.ldr 14) (.wide 0 [])]
def source63380 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 1), .pair .ushr (.ref 0) (.imm 1), .pair .bit_and (.ref 5) (.imm 1), .pair .bit_or (.ref 1) (.ref 2), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 6) (.imm 1), .pair .eq (.ref 7) (.imm 0), .pair .gt (.ref 3) (.imm 0), .sel (.ref 11) (.imm 1) (.imm 0), .sel (.ref 10) (.ref 12) (.imm 0), .sel (.ref 9) (.ref 13) (.imm 0), .sel (.ref 8) (.ref 14) (.imm 0)]
def machineProc63380 : Proc Load := ⟨4, native63380, (.ldr 15), 144⟩
def vmProc63380 : Proc Arg := ⟨4, source63380, (.ref 15), 144⟩
theorem checked63380 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native63380 (.ldr 15) =
      (vm calls (.ref 15) source63380 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native63380 (.ldr 15)
    source63380 (.ref 15) rfl rfl
#print axioms checked63380

def native63660 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 63 []), .pair .ushr (.wide 0 [⟨2, 27898⟩, ⟨3, 1023⟩]) (.ldr 1), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .bit_and (.ldr 0) (.wide 63 []), .pair .ushr (.wide 65534 [⟨1, 51199⟩, ⟨2, 65535⟩, ⟨3, 22527⟩]) (.ldr 4), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .lt (.ldr 0) (.wide 0 []), .pair .lt (.ldr 0) (.wide 64 []), .pair .lt (.ldr 0) (.wide 128 []), .sel (.ldr 9) (.ldr 6) (.wide 0 []), .sel (.ldr 8) (.ldr 3) (.ldr 10), .sel (.ldr 7) (.wide 0 []) (.ldr 11)]
def source63660 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 63), .pair .ushr (.imm 288068722172624896) (.ref 1), .pair .bit_and (.ref 2) (.imm 1), .pair .bit_and (.ref 0) (.imm 63), .pair .ushr (.imm 6341068274398134270) (.ref 4), .pair .bit_and (.ref 5) (.imm 1), .pair .lt (.ref 0) (.imm 0), .pair .lt (.ref 0) (.imm 64), .pair .lt (.ref 0) (.imm 128), .sel (.ref 9) (.ref 6) (.imm 0), .sel (.ref 8) (.ref 3) (.ref 10), .sel (.ref 7) (.imm 0) (.ref 11)]
def machineProc63660 : Proc Load := ⟨1, native63660, (.ldr 12), 112⟩
def vmProc63660 : Proc Arg := ⟨1, source63660, (.ref 12), 112⟩
theorem checked63660 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native63660 (.ldr 12) =
      (vm calls (.ref 12) source63660 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native63660 (.ldr 12)
    source63660 (.ref 12) rfl rfl
#print axioms checked63660

def native63936 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 9 []), .pair .lt (.ldr 0) (.wide 32 []), .pair .eq (.ldr 0) (.wide 127 []), .pair .lt (.ldr 0) (.wide 256 []), .sel (.ldr 4) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.wide 0 []) (.ldr 5), .sel (.ldr 2) (.wide 0 []) (.ldr 6), .sel (.ldr 1) (.wide 1 []) (.ldr 7)]
def source63936 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 9), .pair .lt (.ref 0) (.imm 32), .pair .eq (.ref 0) (.imm 127), .pair .lt (.ref 0) (.imm 256), .sel (.ref 4) (.imm 1) (.imm 0), .sel (.ref 3) (.imm 0) (.ref 5), .sel (.ref 2) (.imm 0) (.ref 6), .sel (.ref 1) (.imm 1) (.ref 7)]
def machineProc63936 : Proc Load := ⟨1, native63936, (.ldr 8), 80⟩
def vmProc63936 : Proc Arg := ⟨1, source63936, (.ref 8), 80⟩
theorem checked63936 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native63936 (.ldr 8) =
      (vm calls (.ref 8) source63936 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native63936 (.ldr 8)
    source63936 (.ref 8) rfl rfl
#print axioms checked63936

def native64140 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 33 []), .pair .gt (.ldr 0) (.wide 126 []), .pair .eq (.ldr 0) (.wide 35 []), .sel (.ldr 3) (.wide 0 []) (.wide 1 []), .sel (.ldr 2) (.wide 0 []) (.ldr 4), .sel (.ldr 1) (.wide 0 []) (.ldr 5)]
def source64140 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 33), .pair .gt (.ref 0) (.imm 126), .pair .eq (.ref 0) (.imm 35), .sel (.ref 3) (.imm 0) (.imm 1), .sel (.ref 2) (.imm 0) (.ref 4), .sel (.ref 1) (.imm 0) (.ref 5)]
def machineProc64140 : Proc Load := ⟨1, native64140, (.ldr 6), 64⟩
def vmProc64140 : Proc Arg := ⟨1, source64140, (.ref 6), 64⟩
theorem checked64140 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native64140 (.ldr 6) =
      (vm calls (.ref 6) source64140 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native64140 (.ldr 6)
    source64140 (.ref 6) rfl rfl
#print axioms checked64140

def native64300 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 63 []), .pair .ushr (.wide 0 [⟨2, 24576⟩, ⟨3, 1023⟩]) (.ldr 1), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .bit_and (.ldr 0) (.wide 63 []), .pair .ushr (.wide 65534 [⟨1, 2047⟩, ⟨2, 65534⟩, ⟨3, 2047⟩]) (.ldr 4), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .lt (.ldr 0) (.wide 0 []), .pair .lt (.ldr 0) (.wide 64 []), .pair .lt (.ldr 0) (.wide 128 []), .sel (.ldr 9) (.ldr 6) (.wide 0 []), .sel (.ldr 8) (.ldr 3) (.ldr 10), .sel (.ldr 7) (.wide 0 []) (.ldr 11)]
def source64300 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 63), .pair .ushr (.imm 288054454291267584) (.ref 1), .pair .bit_and (.ref 2) (.imm 1), .pair .bit_and (.ref 0) (.imm 63), .pair .ushr (.imm 576460743847706622) (.ref 4), .pair .bit_and (.ref 5) (.imm 1), .pair .lt (.ref 0) (.imm 0), .pair .lt (.ref 0) (.imm 64), .pair .lt (.ref 0) (.imm 128), .sel (.ref 9) (.ref 6) (.imm 0), .sel (.ref 8) (.ref 3) (.ref 10), .sel (.ref 7) (.imm 0) (.ref 11)]
def machineProc64300 : Proc Load := ⟨1, native64300, (.ldr 12), 112⟩
def vmProc64300 : Proc Arg := ⟨1, source64300, (.ref 12), 112⟩
theorem checked64300 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native64300 (.ldr 12) =
      (vm calls (.ref 12) source64300 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native64300 (.ldr 12)
    source64300 (.ref 12) rfl rfl
#print axioms checked64300

def native64576 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 46 []), .pair .ge (.ldr 0) (.wide 48 []), .pair .le (.ldr 0) (.wide 58 []), .sel (.ldr 2) (.ldr 3) (.wide 0 []), .pair .ge (.ldr 0) (.wide 65 []), .pair .le (.ldr 0) (.wide 70 []), .sel (.ldr 5) (.ldr 6) (.wide 0 []), .pair .ge (.ldr 0) (.wide 97 []), .pair .le (.ldr 0) (.wide 102 []), .sel (.ldr 8) (.ldr 9) (.wide 0 []), .sel (.ldr 10) (.wide 1 []) (.wide 0 []), .sel (.ldr 7) (.wide 1 []) (.ldr 11), .sel (.ldr 4) (.wide 1 []) (.ldr 12), .sel (.ldr 1) (.wide 1 []) (.ldr 13)]
def source64576 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 46), .pair .ge (.ref 0) (.imm 48), .pair .le (.ref 0) (.imm 58), .sel (.ref 2) (.ref 3) (.imm 0), .pair .ge (.ref 0) (.imm 65), .pair .le (.ref 0) (.imm 70), .sel (.ref 5) (.ref 6) (.imm 0), .pair .ge (.ref 0) (.imm 97), .pair .le (.ref 0) (.imm 102), .sel (.ref 8) (.ref 9) (.imm 0), .sel (.ref 10) (.imm 1) (.imm 0), .sel (.ref 7) (.imm 1) (.ref 11), .sel (.ref 4) (.imm 1) (.ref 12), .sel (.ref 1) (.imm 1) (.ref 13)]
def machineProc64576 : Proc Load := ⟨1, native64576, (.ldr 14), 128⟩
def vmProc64576 : Proc Arg := ⟨1, source64576, (.ref 14), 128⟩
theorem checked64576 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native64576 (.ldr 14) =
      (vm calls (.ref 14) source64576 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native64576 (.ldr 14)
    source64576 (.ref 14) rfl rfl
#print axioms checked64576

def native64912 : List (Row Load) := [.pair .wsub (.ldr 1) (.wide 48 []), .pair .ge (.ldr 2) (.wide 0 []), .pair .le (.ldr 2) (.wide 9 []), .sel (.ldr 3) (.ldr 4) (.wide 0 []), .pair .ge (.ldr 0) (.wide 0 []), .pair .lt (.ldr 0) (.wide 59392 [⟨1, 18550⟩, ⟨2, 23⟩]), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .wmul (.ldr 0) (.wide 10 []), .pair .wadd (.ldr 9) (.ldr 2), .sel (.ldr 8) (.ldr 10) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .sel (.ldr 5) (.ldr 11) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩])]
def source64912 : List (Row Arg) := [.pair .wsub (.ref 1) (.imm 48), .pair .ge (.ref 2) (.imm 0), .pair .le (.ref 2) (.imm 9), .sel (.ref 3) (.ref 4) (.imm 0), .pair .ge (.ref 0) (.imm 0), .pair .lt (.ref 0) (.imm 100000000000), .sel (.ref 6) (.ref 7) (.imm 0), .pair .wmul (.ref 0) (.imm 10), .pair .wadd (.ref 9) (.ref 2), .sel (.ref 8) (.ref 10) (.imm 18446744073709551615), .sel (.ref 5) (.ref 11) (.imm 18446744073709551615)]
def machineProc64912 : Proc Load := ⟨2, native64912, (.ldr 12), 112⟩
def vmProc64912 : Proc Arg := ⟨2, source64912, (.ref 12), 112⟩
theorem checked64912 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native64912 (.ldr 12) =
      (vm calls (.ref 12) source64912 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native64912 (.ldr 12)
    source64912 (.ref 12) rfl rfl
#print axioms checked64912

def native65200 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 2 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .eq (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 3 []), .pair .bit_and (.ldr 10) (.wide 1 []), .pair .eq (.ldr 11) (.wide 1 []), .sel (.ldr 9) (.ldr 12) (.wide 0 []), .sel (.ldr 6) (.ldr 13) (.wide 0 []), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .eq (.ldr 15) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 4 []), .pair .bit_and (.ldr 17) (.wide 1 []), .pair .eq (.ldr 18) (.wide 1 []), .sel (.ldr 16) (.ldr 19) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 8 []), .pair .bit_and (.ldr 21) (.wide 255 []), .pair .le (.ldr 22) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 16 []), .pair .bit_and (.ldr 24) (.wide 255 []), .pair .le (.ldr 25) (.wide 1 []), .sel (.ldr 23) (.ldr 26) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 28) (.wide 1 []), .pair .eq (.ldr 29) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 31) (.wide 1 []), .pair .eq (.ldr 32) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 5 []), .pair .bit_and (.ldr 34) (.wide 1 []), .pair .eq (.ldr 35) (.wide 1 []), .pair .lt (.ldr 2) (.wide 0 []), .pair .gt (.ldr 2) (.ldr 3), .sel (.ldr 38) (.wide 413 []) (.wide 200 []), .sel (.ldr 37) (.wide 400 []) (.ldr 39), .sel (.ldr 36) (.wide 400 []) (.ldr 40), .sel (.ldr 27) (.ldr 41) (.wide 400 []), .sel (.ldr 20) (.ldr 42) (.wide 400 []), .sel (.ldr 14) (.ldr 43) (.wide 400 []), .sel (.ldr 33) (.wide 505 []) (.ldr 44), .sel (.ldr 30) (.wide 400 []) (.ldr 45)]
def source65200 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 1), .pair .eq (.ref 5) (.imm 1), .pair .ushr (.ref 0) (.imm 2), .pair .bit_and (.ref 7) (.imm 1), .pair .eq (.ref 8) (.imm 1), .pair .ushr (.ref 0) (.imm 3), .pair .bit_and (.ref 10) (.imm 1), .pair .eq (.ref 11) (.imm 1), .sel (.ref 9) (.ref 12) (.imm 0), .sel (.ref 6) (.ref 13) (.imm 0), .pair .bit_and (.ref 1) (.imm 255), .pair .eq (.ref 15) (.imm 1), .pair .ushr (.ref 0) (.imm 4), .pair .bit_and (.ref 17) (.imm 1), .pair .eq (.ref 18) (.imm 1), .sel (.ref 16) (.ref 19) (.imm 0), .pair .ushr (.ref 1) (.imm 8), .pair .bit_and (.ref 21) (.imm 255), .pair .le (.ref 22) (.imm 1), .pair .ushr (.ref 1) (.imm 16), .pair .bit_and (.ref 24) (.imm 255), .pair .le (.ref 25) (.imm 1), .sel (.ref 23) (.ref 26) (.imm 0), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 28) (.imm 1), .pair .eq (.ref 29) (.imm 0), .pair .ushr (.ref 0) (.imm 1), .pair .bit_and (.ref 31) (.imm 1), .pair .eq (.ref 32) (.imm 0), .pair .ushr (.ref 0) (.imm 5), .pair .bit_and (.ref 34) (.imm 1), .pair .eq (.ref 35) (.imm 1), .pair .lt (.ref 2) (.imm 0), .pair .gt (.ref 2) (.ref 3), .sel (.ref 38) (.imm 413) (.imm 200), .sel (.ref 37) (.imm 400) (.ref 39), .sel (.ref 36) (.imm 400) (.ref 40), .sel (.ref 27) (.ref 41) (.imm 400), .sel (.ref 20) (.ref 42) (.imm 400), .sel (.ref 14) (.ref 43) (.imm 400), .sel (.ref 33) (.imm 505) (.ref 44), .sel (.ref 30) (.imm 400) (.ref 45)]
def machineProc65200 : Proc Load := ⟨4, native65200, (.ldr 46), 384⟩
def vmProc65200 : Proc Arg := ⟨4, source65200, (.ref 46), 384⟩
theorem checked65200 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 384 native65200 (.ldr 46) =
      (vm calls (.ref 46) source65200 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 384 native65200 (.ldr 46)
    source65200 (.ref 46) rfl rfl
#print axioms checked65200

def native66072 : List (Row Load) := [.pair .lt (.ldr 1) (.ldr 0), .pair .eq (.ldr 1) (.ldr 0), .sel (.ldr 3) (.wide 1 []) (.wide 2 []), .sel (.ldr 2) (.wide 0 []) (.ldr 4)]
def source66072 : List (Row Arg) := [.pair .lt (.ref 1) (.ref 0), .pair .eq (.ref 1) (.ref 0), .sel (.ref 3) (.imm 1) (.imm 2), .sel (.ref 2) (.imm 0) (.ref 4)]
def machineProc66072 : Proc Load := ⟨2, native66072, (.ldr 5), 64⟩
def vmProc66072 : Proc Arg := ⟨2, source66072, (.ref 5), 64⟩
theorem checked66072 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native66072 (.ldr 5) =
      (vm calls (.ref 5) source66072 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native66072 (.ldr 5)
    source66072 (.ref 5) rfl rfl
#print axioms checked66072

def native66192 : List (Row Load) := [.pair .eq (.ldr 2) (.wide 1 []), .pair .ne (.ldr 0) (.wide 0 []), .pair .ne (.ldr 1) (.wide 0 []), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 4) (.wide 1 []) (.ldr 6), .sel (.ldr 3) (.wide 0 []) (.ldr 7)]
def source66192 : List (Row Arg) := [.pair .eq (.ref 2) (.imm 1), .pair .ne (.ref 0) (.imm 0), .pair .ne (.ref 1) (.imm 0), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 4) (.imm 1) (.ref 6), .sel (.ref 3) (.imm 0) (.ref 7)]
def machineProc66192 : Proc Load := ⟨3, native66192, (.ldr 8), 80⟩
def vmProc66192 : Proc Arg := ⟨3, source66192, (.ref 8), 80⟩
theorem checked66192 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native66192 (.ldr 8) =
      (vm calls (.ref 8) source66192 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native66192 (.ldr 8)
    source66192 (.ref 8) rfl rfl
#print axioms checked66192

def native66360 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 0 []), .pair .wsub (.ldr 2) (.ldr 1), .pair .le (.ldr 0) (.ldr 4), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.wide 0 []) (.ldr 6)]
def source66360 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 0), .pair .wsub (.ref 2) (.ref 1), .pair .le (.ref 0) (.ref 4), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 3) (.imm 0) (.ref 6)]
def machineProc66360 : Proc Load := ⟨3, native66360, (.ldr 7), 80⟩
def vmProc66360 : Proc Arg := ⟨3, source66360, (.ref 7), 80⟩
theorem checked66360 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native66360 (.ldr 7) =
      (vm calls (.ref 7) source66360 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native66360 (.ldr 7)
    source66360 (.ref 7) rfl rfl
#print axioms checked66360

def native66500 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 3) (.wide 1 []) (.wide 0 []), .sel (.ldr 2) (.ldr 4) (.wide 0 [])]
def source66500 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 1), .sel (.ref 3) (.imm 1) (.imm 0), .sel (.ref 2) (.ref 4) (.imm 0)]
def machineProc66500 : Proc Load := ⟨2, native66500, (.ldr 5), 64⟩
def vmProc66500 : Proc Arg := ⟨2, source66500, (.ref 5), 64⟩
theorem checked66500 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native66500 (.ldr 5) =
      (vm calls (.ref 5) source66500 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native66500 (.ldr 5)
    source66500 (.ref 5) rfl rfl
#print axioms checked66500

def native66620 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 1 []), .pair .gt (.ldr 0) (.wide 15 []), .sel (.ldr 2) (.wide 0 []) (.ldr 0), .sel (.ldr 1) (.wide 0 []) (.ldr 3)]
def source66620 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 1), .pair .gt (.ref 0) (.imm 15), .sel (.ref 2) (.imm 0) (.ref 0), .sel (.ref 1) (.imm 0) (.ref 3)]
def machineProc66620 : Proc Load := ⟨1, native66620, (.ldr 4), 48⟩
def vmProc66620 : Proc Arg := ⟨1, source66620, (.ref 4), 48⟩
theorem checked66620 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native66620 (.ldr 4) =
      (vm calls (.ref 4) source66620 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native66620 (.ldr 4)
    source66620 (.ref 4) rfl rfl
#print axioms checked66620

def native66736 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 4) (.wide 16 []) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 6) (.wide 32 []) (.wide 0 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 8) (.wide 128 []) (.wide 0 []), .pair .bit_or (.wide 15 []) (.ldr 5), .pair .bit_or (.ldr 7) (.ldr 9), .pair .bit_or (.ldr 10) (.ldr 11), .pair .eq (.ldr 0) (.wide 200 []), .pair .bit_or (.ldr 12) (.wide 64 []), .pair .eq (.ldr 0) (.wide 201 []), .pair .bit_or (.ldr 12) (.wide 96 []), .pair .eq (.ldr 0) (.wide 204 []), .pair .bit_or (.ldr 12) (.wide 96 []), .pair .eq (.ldr 0) (.wide 301 []), .pair .eq (.ldr 0) (.wide 304 []), .pair .bit_or (.ldr 12) (.wide 96 []), .sel (.ldr 20) (.ldr 12) (.ldr 21), .sel (.ldr 19) (.ldr 12) (.ldr 22), .sel (.ldr 17) (.ldr 18) (.ldr 23), .sel (.ldr 15) (.ldr 16) (.ldr 24), .sel (.ldr 13) (.ldr 14) (.ldr 25)]
def source66736 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 1), .sel (.ref 4) (.imm 16) (.imm 0), .pair .eq (.ref 2) (.imm 1), .sel (.ref 6) (.imm 32) (.imm 0), .pair .eq (.ref 3) (.imm 1), .sel (.ref 8) (.imm 128) (.imm 0), .pair .bit_or (.imm 15) (.ref 5), .pair .bit_or (.ref 7) (.ref 9), .pair .bit_or (.ref 10) (.ref 11), .pair .eq (.ref 0) (.imm 200), .pair .bit_or (.ref 12) (.imm 64), .pair .eq (.ref 0) (.imm 201), .pair .bit_or (.ref 12) (.imm 96), .pair .eq (.ref 0) (.imm 204), .pair .bit_or (.ref 12) (.imm 96), .pair .eq (.ref 0) (.imm 301), .pair .eq (.ref 0) (.imm 304), .pair .bit_or (.ref 12) (.imm 96), .sel (.ref 20) (.ref 12) (.ref 21), .sel (.ref 19) (.ref 12) (.ref 22), .sel (.ref 17) (.ref 18) (.ref 23), .sel (.ref 15) (.ref 16) (.ref 24), .sel (.ref 13) (.ref 14) (.ref 25)]
def machineProc66736 : Proc Load := ⟨4, native66736, (.ldr 26), 224⟩
def vmProc66736 : Proc Arg := ⟨4, source66736, (.ref 26), 224⟩
theorem checked66736 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native66736 (.ldr 26) =
      (vm calls (.ref 26) source66736 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native66736 (.ldr 26)
    source66736 (.ref 26) rfl rfl
#print axioms checked66736

def native67240 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65280⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 5) (.wide 255 []), .pair .shl (.ldr 7) (.wide 16 []), .pair .bit_or (.ldr 6) (.ldr 8), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .bit_and (.ldr 9) (.wide 65535 [⟨1, 65279⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 10) (.wide 1 []), .pair .shl (.ldr 12) (.wide 24 []), .pair .bit_or (.ldr 11) (.ldr 13), .pair .bit_and (.ldr 3) (.wide 255 []), .pair .bit_and (.ldr 14) (.wide 65535 [⟨1, 511⟩, ⟨2, 65534⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 15) (.wide 255 []), .pair .shl (.ldr 17) (.wide 25 []), .pair .bit_or (.ldr 16) (.ldr 18)]
def source67240 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .bit_and (.ref 1) (.imm 255), .pair .bit_and (.ref 4) (.imm 18446744073692839935), .pair .bit_and (.ref 5) (.imm 255), .pair .shl (.ref 7) (.imm 16), .pair .bit_or (.ref 6) (.ref 8), .pair .bit_and (.ref 2) (.imm 1), .pair .bit_and (.ref 9) (.imm 18446744073692774399), .pair .bit_and (.ref 10) (.imm 1), .pair .shl (.ref 12) (.imm 24), .pair .bit_or (.ref 11) (.ref 13), .pair .bit_and (.ref 3) (.imm 255), .pair .bit_and (.ref 14) (.imm 18446744065153171455), .pair .bit_and (.ref 15) (.imm 255), .pair .shl (.ref 17) (.imm 25), .pair .bit_or (.ref 16) (.ref 18)]
def machineProc67240 : Proc Load := ⟨4, native67240, (.ldr 19), 176⟩
def vmProc67240 : Proc Arg := ⟨4, source67240, (.ref 19), 176⟩
theorem checked67240 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native67240 (.ldr 19) =
      (vm calls (.ref 19) source67240 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native67240 (.ldr 19)
    source67240 (.ref 19) rfl rfl
#print axioms checked67240

def native67572 : List (Row Load) := [.call 66736 [(.wide 200 []), (.wide 1 []), (.wide 0 []), (.ldr 2)], .call 66736 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .pair .eq (.ldr 0) (.wide 1 []), .call 67240 [(.wide 200 []), (.wide 4 []), (.ldr 1), (.ldr 3)], .pair .eq (.ldr 0) (.wide 2 []), .call 67240 [(.wide 200 []), (.wide 5 []), (.ldr 1), (.ldr 3)], .pair .eq (.ldr 0) (.wide 3 []), .call 67240 [(.wide 200 []), (.wide 6 []), (.ldr 1), (.ldr 4)], .call 67240 [(.wide 200 []), (.wide 7 []), (.ldr 1), (.ldr 3)], .sel (.ldr 9) (.ldr 10) (.ldr 11), .sel (.ldr 7) (.ldr 8) (.ldr 12), .sel (.ldr 5) (.ldr 6) (.ldr 13)]
def source67572 : List (Row Arg) := [.call 66736 [(.imm 200), (.imm 1), (.imm 0), (.ref 2)], .call 66736 [(.imm 200), (.imm 1), (.imm 1), (.ref 2)], .pair .eq (.ref 0) (.imm 1), .call 67240 [(.imm 200), (.imm 4), (.ref 1), (.ref 3)], .pair .eq (.ref 0) (.imm 2), .call 67240 [(.imm 200), (.imm 5), (.ref 1), (.ref 3)], .pair .eq (.ref 0) (.imm 3), .call 67240 [(.imm 200), (.imm 6), (.ref 1), (.ref 4)], .call 67240 [(.imm 200), (.imm 7), (.ref 1), (.ref 3)], .sel (.ref 9) (.ref 10) (.ref 11), .sel (.ref 7) (.ref 8) (.ref 12), .sel (.ref 5) (.ref 6) (.ref 13)]
def machineProc67572 : Proc Load := ⟨3, native67572, (.ldr 14), 128⟩
def vmProc67572 : Proc Arg := ⟨3, source67572, (.ref 14), 128⟩
theorem checked67572 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native67572 (.ldr 14) =
      (vm calls (.ref 14) source67572 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native67572 (.ldr 14)
    source67572 (.ref 14) rfl rfl
#print axioms checked67572

def native67908 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 2 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 4 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 5 []), .pair .bit_and (.ldr 10) (.wide 1 []), .call 66500 [(.ldr 3), (.ldr 9)], .call 66736 [(.wide 200 []), (.wide 1 []), (.wide 0 []), (.ldr 11)], .call 66736 [(.wide 301 []), (.wide 1 []), (.wide 0 []), (.ldr 11)], .call 66736 [(.wide 304 []), (.wide 1 []), (.wide 0 []), (.ldr 11)], .call 66736 [(.wide 404 []), (.wide 1 []), (.wide 0 []), (.ldr 11)], .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 7) (.wide 1 []), .call 67240 [(.wide 404 []), (.wide 3 []), (.ldr 1), (.ldr 16)], .pair .eq (.ldr 12) (.wide 1 []), .call 67240 [(.wide 304 []), (.wide 1 []), (.wide 0 []), (.ldr 15)], .call 67240 [(.wide 200 []), (.wide 1 []), (.ldr 1), (.ldr 13)], .sel (.ldr 20) (.ldr 21) (.ldr 22), .sel (.ldr 18) (.ldr 19) (.ldr 23), .pair .eq (.ldr 5) (.wide 1 []), .call 67240 [(.wide 301 []), (.wide 2 []), (.wide 0 []), (.ldr 14)], .call 67240 [(.wide 404 []), (.wide 3 []), (.ldr 1), (.ldr 16)], .sel (.ldr 25) (.ldr 26) (.ldr 27), .sel (.ldr 17) (.ldr 24) (.ldr 28)]
def source67908 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 2) (.imm 1), .pair .ushr (.ref 0) (.imm 1), .pair .bit_and (.ref 4) (.imm 1), .pair .ushr (.ref 0) (.imm 2), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 0) (.imm 4), .pair .bit_and (.ref 8) (.imm 1), .pair .ushr (.ref 0) (.imm 5), .pair .bit_and (.ref 10) (.imm 1), .call 66500 [(.ref 3), (.ref 9)], .call 66736 [(.imm 200), (.imm 1), (.imm 0), (.ref 11)], .call 66736 [(.imm 301), (.imm 1), (.imm 0), (.ref 11)], .call 66736 [(.imm 304), (.imm 1), (.imm 0), (.ref 11)], .call 66736 [(.imm 404), (.imm 1), (.imm 0), (.ref 11)], .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 7) (.imm 1), .call 67240 [(.imm 404), (.imm 3), (.ref 1), (.ref 16)], .pair .eq (.ref 12) (.imm 1), .call 67240 [(.imm 304), (.imm 1), (.imm 0), (.ref 15)], .call 67240 [(.imm 200), (.imm 1), (.ref 1), (.ref 13)], .sel (.ref 20) (.ref 21) (.ref 22), .sel (.ref 18) (.ref 19) (.ref 23), .pair .eq (.ref 5) (.imm 1), .call 67240 [(.imm 301), (.imm 2), (.imm 0), (.ref 14)], .call 67240 [(.imm 404), (.imm 3), (.ref 1), (.ref 16)], .sel (.ref 25) (.ref 26) (.ref 27), .sel (.ref 17) (.ref 24) (.ref 28)]
def machineProc67908 : Proc Load := ⟨2, native67908, (.ldr 29), 256⟩
def vmProc67908 : Proc Arg := ⟨2, source67908, (.ref 29), 256⟩
theorem checked67908 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 256 native67908 (.ldr 29) =
      (vm calls (.ref 29) source67908 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 256 native67908 (.ldr 29)
    source67908 (.ref 29) rfl rfl
#print axioms checked67908

def native68548 : List (Row Load) := [.call 63264 [(.ldr 0)], .pair .eq (.ldr 3) (.wide 2 []), .sel (.ldr 4) (.wide 0 []) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 5 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 3) (.wide 2 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.ldr 10), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 3) (.wide 3 []), .sel (.ldr 13) (.wide 1 []) (.wide 0 []), .sel (.ldr 12) (.wide 1 []) (.ldr 14), .call 66736 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 66736 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .pair .gt (.ldr 2) (.wide 0 []), .call 67572 [(.ldr 2), (.ldr 5), (.ldr 7)], .call 67908 [(.ldr 1), (.ldr 5)], .sel (.ldr 18) (.ldr 19) (.ldr 20), .pair .eq (.ldr 3) (.wide 6 []), .call 66736 [(.wide 204 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 67240 [(.wide 204 []), (.wide 19 []), (.wide 0 []), (.ldr 23)], .pair .eq (.ldr 2) (.wide 5 []), .pair .eq (.ldr 15) (.wide 1 []), .call 67240 [(.wide 200 []), (.wide 8 []), (.ldr 5), (.ldr 16)], .call 67240 [(.wide 405 []), (.wide 30 []), (.wide 0 []), (.ldr 17)], .sel (.ldr 26) (.ldr 27) (.ldr 28), .pair .eq (.ldr 11) (.wide 1 []), .call 67240 [(.wide 405 []), (.wide 30 []), (.wide 0 []), (.ldr 17)], .sel (.ldr 30) (.ldr 21) (.ldr 31), .sel (.ldr 25) (.ldr 29) (.ldr 32), .sel (.ldr 22) (.ldr 24) (.ldr 33)]
def source68548 : List (Row Arg) := [.call 63264 [(.ref 0)], .pair .eq (.ref 3) (.imm 2), .sel (.ref 4) (.imm 0) (.imm 1), .pair .ushr (.ref 1) (.imm 5), .pair .bit_and (.ref 6) (.imm 1), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 3) (.imm 2), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.imm 1) (.ref 10), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 3) (.imm 3), .sel (.ref 13) (.imm 1) (.imm 0), .sel (.ref 12) (.imm 1) (.ref 14), .call 66736 [(.imm 200), (.imm 1), (.imm 1), (.ref 7)], .call 66736 [(.imm 405), (.imm 1), (.imm 1), (.ref 7)], .pair .gt (.ref 2) (.imm 0), .call 67572 [(.ref 2), (.ref 5), (.ref 7)], .call 67908 [(.ref 1), (.ref 5)], .sel (.ref 18) (.ref 19) (.ref 20), .pair .eq (.ref 3) (.imm 6), .call 66736 [(.imm 204), (.imm 1), (.imm 1), (.ref 7)], .call 67240 [(.imm 204), (.imm 19), (.imm 0), (.ref 23)], .pair .eq (.ref 2) (.imm 5), .pair .eq (.ref 15) (.imm 1), .call 67240 [(.imm 200), (.imm 8), (.ref 5), (.ref 16)], .call 67240 [(.imm 405), (.imm 30), (.imm 0), (.ref 17)], .sel (.ref 26) (.ref 27) (.ref 28), .pair .eq (.ref 11) (.imm 1), .call 67240 [(.imm 405), (.imm 30), (.imm 0), (.ref 17)], .sel (.ref 30) (.ref 21) (.ref 31), .sel (.ref 25) (.ref 29) (.ref 32), .sel (.ref 22) (.ref 24) (.ref 33)]
def machineProc68548 : Proc Load := ⟨3, native68548, (.ldr 34), 288⟩
def vmProc68548 : Proc Arg := ⟨3, source68548, (.ref 34), 288⟩
theorem checked68548 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 288 native68548 (.ldr 34) =
      (vm calls (.ref 34) source68548 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 288 native68548 (.ldr 34)
    source68548 (.ref 34) rfl rfl
#print axioms checked68548

def native69312 : List (Row Load) := [.pair .eq (.ldr 2) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 0 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 5) (.ldr 7) (.wide 0 []), .sel (.ldr 4) (.wide 1 []) (.ldr 8), .sel (.ldr 3) (.wide 0 []) (.ldr 9)]
def source69312 : List (Row Arg) := [.pair .eq (.ref 2) (.imm 1), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 0), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 5) (.ref 7) (.imm 0), .sel (.ref 4) (.imm 1) (.ref 8), .sel (.ref 3) (.imm 0) (.ref 9)]
def machineProc69312 : Proc Load := ⟨3, native69312, (.ldr 10), 96⟩
def vmProc69312 : Proc Arg := ⟨3, source69312, (.ref 10), 96⟩
theorem checked69312 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native69312 (.ldr 10) =
      (vm calls (.ref 10) source69312 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native69312 (.ldr 10)
    source69312 (.ref 10) rfl rfl
#print axioms checked69312

def native69524 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 255⟩]), .pair .gt (.ldr 4) (.wide 0 []), .pair .wsub (.ldr 4) (.wide 1 []), .pair .ge (.ldr 2) (.wide 0 []), .pair .ge (.ldr 3) (.ldr 2), .pair .lt (.ldr 2) (.ldr 4), .sel (.ldr 8) (.ldr 9) (.wide 0 []), .sel (.ldr 7) (.ldr 10) (.wide 0 []), .sel (.ldr 5) (.ldr 11) (.wide 0 []), .pair .lt (.ldr 3) (.ldr 6), .sel (.ldr 13) (.ldr 3) (.ldr 6), .pair .wsub (.ldr 14) (.ldr 2), .pair .wadd (.ldr 15) (.wide 1 []), .pair .ge (.ldr 2) (.wide 0 []), .pair .lt (.ldr 2) (.ldr 4), .sel (.ldr 17) (.ldr 18) (.wide 0 []), .sel (.ldr 5) (.ldr 19) (.wide 0 []), .pair .wsub (.ldr 4) (.ldr 2), .pair .gt (.ldr 2) (.wide 0 []), .sel (.ldr 5) (.ldr 22) (.wide 0 []), .pair .lt (.ldr 2) (.ldr 4), .sel (.ldr 24) (.ldr 2) (.ldr 4), .pair .wsub (.ldr 4) (.ldr 25), .pair .eq (.ldr 1) (.wide 0 []), .pair .bit_and (.wide 200 []) (.wide 65535 [⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 0 []) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 29) (.wide 16 []), .pair .bit_or (.ldr 28) (.ldr 30), .pair .bit_and (.ldr 31) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩]), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 33) (.wide 40 []), .pair .bit_or (.ldr 32) (.ldr 34), .pair .eq (.ldr 1) (.wide 1 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.wide 206 []) (.wide 65535 [⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 37) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 39) (.wide 16 []), .pair .bit_or (.ldr 38) (.ldr 40), .pair .bit_and (.ldr 16) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.ldr 41) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩]), .pair .bit_and (.ldr 42) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 44) (.wide 40 []), .pair .bit_or (.ldr 43) (.ldr 45), .sel (.ldr 12) (.ldr 46) (.wide 416 []), .pair .eq (.ldr 1) (.wide 2 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.wide 206 []) (.wide 65535 [⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 49) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 51) (.wide 16 []), .pair .bit_or (.ldr 50) (.ldr 52), .pair .bit_and (.ldr 21) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.ldr 53) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩]), .pair .bit_and (.ldr 54) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 56) (.wide 40 []), .pair .bit_or (.ldr 55) (.ldr 57), .sel (.ldr 20) (.ldr 58) (.wide 416 []), .pair .eq (.ldr 1) (.wide 3 []), .pair .bit_and (.ldr 26) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.wide 206 []) (.wide 65535 [⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 61) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 63) (.wide 16 []), .pair .bit_or (.ldr 62) (.ldr 64), .pair .bit_and (.ldr 25) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.ldr 65) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩]), .pair .bit_and (.ldr 66) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 68) (.wide 40 []), .pair .bit_or (.ldr 67) (.ldr 69), .sel (.ldr 23) (.ldr 70) (.wide 416 []), .sel (.ldr 60) (.ldr 71) (.wide 416 []), .sel (.ldr 48) (.ldr 59) (.ldr 72), .sel (.ldr 36) (.ldr 47) (.ldr 73), .sel (.ldr 27) (.ldr 35) (.ldr 74)]
def source69524 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 16777215), .pair .gt (.ref 4) (.imm 0), .pair .wsub (.ref 4) (.imm 1), .pair .ge (.ref 2) (.imm 0), .pair .ge (.ref 3) (.ref 2), .pair .lt (.ref 2) (.ref 4), .sel (.ref 8) (.ref 9) (.imm 0), .sel (.ref 7) (.ref 10) (.imm 0), .sel (.ref 5) (.ref 11) (.imm 0), .pair .lt (.ref 3) (.ref 6), .sel (.ref 13) (.ref 3) (.ref 6), .pair .wsub (.ref 14) (.ref 2), .pair .wadd (.ref 15) (.imm 1), .pair .ge (.ref 2) (.imm 0), .pair .lt (.ref 2) (.ref 4), .sel (.ref 17) (.ref 18) (.imm 0), .sel (.ref 5) (.ref 19) (.imm 0), .pair .wsub (.ref 4) (.ref 2), .pair .gt (.ref 2) (.imm 0), .sel (.ref 5) (.ref 22) (.imm 0), .pair .lt (.ref 2) (.ref 4), .sel (.ref 24) (.ref 2) (.ref 4), .pair .wsub (.ref 4) (.ref 25), .pair .eq (.ref 1) (.imm 0), .pair .bit_and (.imm 200) (.imm 18446742974197989375), .pair .bit_and (.imm 0) (.imm 16777215), .pair .shl (.ref 29) (.imm 16), .pair .bit_or (.ref 28) (.ref 30), .pair .bit_and (.ref 31) (.imm 1099511627775), .pair .bit_and (.ref 4) (.imm 16777215), .pair .shl (.ref 33) (.imm 40), .pair .bit_or (.ref 32) (.ref 34), .pair .eq (.ref 1) (.imm 1), .pair .bit_and (.ref 2) (.imm 16777215), .pair .bit_and (.imm 206) (.imm 18446742974197989375), .pair .bit_and (.ref 37) (.imm 16777215), .pair .shl (.ref 39) (.imm 16), .pair .bit_or (.ref 38) (.ref 40), .pair .bit_and (.ref 16) (.imm 16777215), .pair .bit_and (.ref 41) (.imm 1099511627775), .pair .bit_and (.ref 42) (.imm 16777215), .pair .shl (.ref 44) (.imm 40), .pair .bit_or (.ref 43) (.ref 45), .sel (.ref 12) (.ref 46) (.imm 416), .pair .eq (.ref 1) (.imm 2), .pair .bit_and (.ref 2) (.imm 16777215), .pair .bit_and (.imm 206) (.imm 18446742974197989375), .pair .bit_and (.ref 49) (.imm 16777215), .pair .shl (.ref 51) (.imm 16), .pair .bit_or (.ref 50) (.ref 52), .pair .bit_and (.ref 21) (.imm 16777215), .pair .bit_and (.ref 53) (.imm 1099511627775), .pair .bit_and (.ref 54) (.imm 16777215), .pair .shl (.ref 56) (.imm 40), .pair .bit_or (.ref 55) (.ref 57), .sel (.ref 20) (.ref 58) (.imm 416), .pair .eq (.ref 1) (.imm 3), .pair .bit_and (.ref 26) (.imm 16777215), .pair .bit_and (.imm 206) (.imm 18446742974197989375), .pair .bit_and (.ref 61) (.imm 16777215), .pair .shl (.ref 63) (.imm 16), .pair .bit_or (.ref 62) (.ref 64), .pair .bit_and (.ref 25) (.imm 16777215), .pair .bit_and (.ref 65) (.imm 1099511627775), .pair .bit_and (.ref 66) (.imm 16777215), .pair .shl (.ref 68) (.imm 40), .pair .bit_or (.ref 67) (.ref 69), .sel (.ref 23) (.ref 70) (.imm 416), .sel (.ref 60) (.ref 71) (.imm 416), .sel (.ref 48) (.ref 59) (.ref 72), .sel (.ref 36) (.ref 47) (.ref 73), .sel (.ref 27) (.ref 35) (.ref 74)]
def machineProc69524 : Proc Load := ⟨4, native69524, (.ldr 75), 624⟩
def vmProc69524 : Proc Arg := ⟨4, source69524, (.ref 75), 624⟩
theorem checked69524 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 624 native69524 (.ldr 75) =
      (vm calls (.ref 75) source69524 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 624 native69524 (.ldr 75)
    source69524 (.ref 75) rfl rfl
#print axioms checked69524

def native71012 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 2) (.wide 0 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 7) (.wide 422 []) (.wide 200 []), .sel (.ldr 6) (.wide 422 []) (.ldr 8), .sel (.ldr 5) (.wide 401 []) (.ldr 9), .sel (.ldr 4) (.wide 400 []) (.ldr 10)]
def source71012 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 2) (.imm 0), .pair .eq (.ref 3) (.imm 1), .sel (.ref 7) (.imm 422) (.imm 200), .sel (.ref 6) (.imm 422) (.ref 8), .sel (.ref 5) (.imm 401) (.ref 9), .sel (.ref 4) (.imm 400) (.ref 10)]
def machineProc71012 : Proc Load := ⟨4, native71012, (.ldr 11), 112⟩
def vmProc71012 : Proc Arg := ⟨4, source71012, (.ref 11), 112⟩
theorem checked71012 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native71012 (.ldr 11) =
      (vm calls (.ref 11) source71012 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native71012 (.ldr 11)
    source71012 (.ref 11) rfl rfl
#print axioms checked71012

def native71228 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 0 []), .pair .lt (.ldr 0) (.ldr 1), .sel (.ldr 3) (.wide 1 []) (.wide 0 []), .sel (.ldr 2) (.ldr 4) (.wide 0 [])]
def source71228 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 0), .pair .lt (.ref 0) (.ref 1), .sel (.ref 3) (.imm 1) (.imm 0), .sel (.ref 2) (.ref 4) (.imm 0)]
def machineProc71228 : Proc Load := ⟨2, native71228, (.ldr 5), 64⟩
def vmProc71228 : Proc Arg := ⟨2, source71228, (.ref 5), 64⟩
theorem checked71228 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native71228 (.ldr 5) =
      (vm calls (.ref 5) source71228 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native71228 (.ldr 5)
    source71228 (.ref 5) rfl rfl
#print axioms checked71228

def native71348 : List (Row Load) := [.pair .bit_xor (.ldr 1) (.ldr 2), .pair .wmul (.ldr 3) (.wide 435 [⟨2, 256⟩]), .pair .bit_xor (.ldr 4) (.wide 8997 [⟨1, 33826⟩, ⟨2, 40164⟩, ⟨3, 52210⟩]), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.ldr 2), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .wadd (.ldr 1) (.ldr 2), .pair .eq (.ldr 0) (.wide 2 []), .pair .wadd (.ldr 2) (.wide 1 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .bit_and (.ldr 5) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 32767⟩]), .pair .eq (.ldr 0) (.wide 4 []), .pair .wmul (.ldr 1) (.ldr 2), .pair .eq (.ldr 0) (.wide 5 []), .pair .lt (.ldr 1) (.wide 0 []), .pair .gt (.ldr 1) (.ldr 2), .sel (.ldr 19) (.ldr 2) (.ldr 1), .sel (.ldr 18) (.wide 0 []) (.ldr 20), .pair .eq (.ldr 0) (.wide 6 []), .pair .gt (.ldr 1) (.ldr 2), .sel (.ldr 23) (.ldr 1) (.ldr 2), .pair .eq (.ldr 0) (.wide 7 []), .pair .wsub (.ldr 2) (.ldr 1), .sel (.ldr 8) (.ldr 26) (.ldr 2), .sel (.ldr 25) (.ldr 27) (.ldr 2), .sel (.ldr 22) (.ldr 24) (.ldr 28), .sel (.ldr 17) (.ldr 21) (.ldr 29), .sel (.ldr 15) (.ldr 16) (.ldr 30), .sel (.ldr 13) (.ldr 14) (.ldr 31), .sel (.ldr 11) (.ldr 12) (.ldr 32), .sel (.ldr 9) (.ldr 10) (.ldr 33)]
def source71348 : List (Row Arg) := [.pair .bit_xor (.ref 1) (.ref 2), .pair .wmul (.ref 3) (.imm 1099511628211), .pair .bit_xor (.ref 4) (.imm 14695981039346656037), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.ref 2), .sel (.ref 6) (.ref 7) (.imm 0), .pair .eq (.ref 0) (.imm 1), .pair .wadd (.ref 1) (.ref 2), .pair .eq (.ref 0) (.imm 2), .pair .wadd (.ref 2) (.imm 1), .pair .eq (.ref 0) (.imm 3), .pair .bit_and (.ref 5) (.imm 9223372036854775807), .pair .eq (.ref 0) (.imm 4), .pair .wmul (.ref 1) (.ref 2), .pair .eq (.ref 0) (.imm 5), .pair .lt (.ref 1) (.imm 0), .pair .gt (.ref 1) (.ref 2), .sel (.ref 19) (.ref 2) (.ref 1), .sel (.ref 18) (.imm 0) (.ref 20), .pair .eq (.ref 0) (.imm 6), .pair .gt (.ref 1) (.ref 2), .sel (.ref 23) (.ref 1) (.ref 2), .pair .eq (.ref 0) (.imm 7), .pair .wsub (.ref 2) (.ref 1), .sel (.ref 8) (.ref 26) (.ref 2), .sel (.ref 25) (.ref 27) (.ref 2), .sel (.ref 22) (.ref 24) (.ref 28), .sel (.ref 17) (.ref 21) (.ref 29), .sel (.ref 15) (.ref 16) (.ref 30), .sel (.ref 13) (.ref 14) (.ref 31), .sel (.ref 11) (.ref 12) (.ref 32), .sel (.ref 9) (.ref 10) (.ref 33)]
def machineProc71348 : Proc Load := ⟨3, native71348, (.ldr 34), 288⟩
def vmProc71348 : Proc Arg := ⟨3, source71348, (.ref 34), 288⟩
theorem checked71348 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 288 native71348 (.ldr 34) =
      (vm calls (.ref 34) source71348 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 288 native71348 (.ldr 34)
    source71348 (.ref 34) rfl rfl
#print axioms checked71348

def native72068 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .sel (.ldr 1) (.wide 1 []) (.ldr 2), .pair .eq (.ldr 0) (.wide 6 []), .pair .eq (.ldr 0) (.wide 7 []), .sel (.ldr 4) (.wide 1 []) (.ldr 5), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.wide 1 []) (.ldr 7)]
def source72068 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 2), .sel (.ref 1) (.imm 1) (.ref 2), .pair .eq (.ref 0) (.imm 6), .pair .eq (.ref 0) (.imm 7), .sel (.ref 4) (.imm 1) (.ref 5), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 3) (.imm 1) (.ref 7)]
def machineProc72068 : Proc Load := ⟨1, native72068, (.ldr 8), 80⟩
def vmProc72068 : Proc Arg := ⟨1, source72068, (.ref 8), 80⟩
theorem checked72068 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native72068 (.ldr 8) =
      (vm calls (.ref 8) source72068 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native72068 (.ldr 8)
    source72068 (.ref 8) rfl rfl
#print axioms checked72068

def native72272 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 3) (.wide 15 []), .pair .eq (.ldr 5) (.wide 14 []), .pair .ge (.ldr 0) (.wide 1 []), .pair .le (.ldr 0) (.wide 7 []), .sel (.ldr 7) (.ldr 8) (.wide 0 []), .sel (.ldr 4) (.ldr 6) (.ldr 9), .pair .ge (.ldr 1) (.wide 6 []), .pair .le (.ldr 1) (.wide 63 []), .sel (.ldr 11) (.ldr 12) (.wide 0 []), .pair .ge (.ldr 2) (.wide 0 []), .pair .le (.ldr 2) (.wide 63 []), .sel (.ldr 14) (.ldr 15) (.wide 0 []), .pair .ge (.ldr 3) (.wide 0 []), .pair .le (.ldr 3) (.wide 15 []), .sel (.ldr 17) (.ldr 18) (.wide 0 []), .pair .ne (.ldr 2) (.wide 0 []), .pair .bit_and (.ldr 3) (.wide 12 []), .pair .ne (.ldr 21) (.wide 0 []), .sel (.ldr 22) (.wide 0 []) (.wide 1 []), .sel (.ldr 20) (.ldr 22) (.ldr 23), .sel (.ldr 24) (.wide 1 []) (.wide 0 []), .sel (.ldr 19) (.ldr 25) (.wide 0 []), .sel (.ldr 16) (.ldr 26) (.wide 0 []), .sel (.ldr 13) (.ldr 27) (.wide 0 []), .sel (.ldr 10) (.ldr 28) (.wide 0 [])]
def source72272 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 8), .pair .bit_and (.ref 3) (.imm 15), .pair .eq (.ref 5) (.imm 14), .pair .ge (.ref 0) (.imm 1), .pair .le (.ref 0) (.imm 7), .sel (.ref 7) (.ref 8) (.imm 0), .sel (.ref 4) (.ref 6) (.ref 9), .pair .ge (.ref 1) (.imm 6), .pair .le (.ref 1) (.imm 63), .sel (.ref 11) (.ref 12) (.imm 0), .pair .ge (.ref 2) (.imm 0), .pair .le (.ref 2) (.imm 63), .sel (.ref 14) (.ref 15) (.imm 0), .pair .ge (.ref 3) (.imm 0), .pair .le (.ref 3) (.imm 15), .sel (.ref 17) (.ref 18) (.imm 0), .pair .ne (.ref 2) (.imm 0), .pair .bit_and (.ref 3) (.imm 12), .pair .ne (.ref 21) (.imm 0), .sel (.ref 22) (.imm 0) (.imm 1), .sel (.ref 20) (.ref 22) (.ref 23), .sel (.ref 24) (.imm 1) (.imm 0), .sel (.ref 19) (.ref 25) (.imm 0), .sel (.ref 16) (.ref 26) (.imm 0), .sel (.ref 13) (.ref 27) (.imm 0), .sel (.ref 10) (.ref 28) (.imm 0)]
def machineProc72272 : Proc Load := ⟨4, native72272, (.ldr 29), 256⟩
def vmProc72272 : Proc Arg := ⟨4, source72272, (.ref 29), 256⟩
theorem checked72272 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 256 native72272 (.ldr 29) =
      (vm calls (.ref 29) source72272 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 256 native72272 (.ldr 29)
    source72272 (.ref 29) rfl rfl
#print axioms checked72272

def native72872 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 3) (.wide 52 []) (.wide 51 [])]
def source72872 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 1), .sel (.ref 3) (.imm 52) (.imm 51)]
def machineProc72872 : Proc Load := ⟨1, native72872, (.ldr 4), 48⟩
def vmProc72872 : Proc Arg := ⟨1, source72872, (.ref 4), 48⟩
theorem checked72872 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native72872 (.ldr 4) =
      (vm calls (.ref 4) source72872 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native72872 (.ldr 4)
    source72872 (.ref 4) rfl rfl
#print axioms checked72872

def native72976 : List (Row Load) := [.call 63264 [(.ldr 0)], .pair .bit_and (.ldr 3) (.wide 1 []), .pair .eq (.ldr 1) (.wide 39 []), .pair .eq (.ldr 1) (.wide 57 []), .pair .eq (.ldr 1) (.wide 60 []), .pair .eq (.ldr 1) (.wide 61 []), .pair .eq (.ldr 1) (.wide 62 []), .pair .eq (.ldr 1) (.wide 65 []), .pair .eq (.ldr 1) (.wide 66 []), .pair .eq (.ldr 1) (.wide 67 []), .sel (.ldr 13) (.wide 22 []) (.ldr 1), .sel (.ldr 12) (.wide 22 []) (.ldr 14), .sel (.ldr 11) (.wide 22 []) (.ldr 15), .sel (.ldr 10) (.wide 22 []) (.ldr 16), .sel (.ldr 9) (.wide 22 []) (.ldr 17), .sel (.ldr 8) (.wide 22 []) (.ldr 18), .sel (.ldr 7) (.wide 7 []) (.ldr 19), .sel (.ldr 6) (.wide 8 []) (.ldr 20), .call 66736 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .call 66736 [(.wide 204 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .call 66736 [(.wide 400 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .call 66736 [(.wide 401 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .call 66736 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .pair .eq (.ldr 4) (.wide 6 []), .call 67240 [(.wide 204 []), (.wide 19 []), (.wide 0 []), (.ldr 23)], .pair .ne (.ldr 4) (.wide 3 []), .call 67240 [(.wide 405 []), (.wide 20 []), (.wide 1 []), (.ldr 26)], .pair .lt (.ldr 21) (.wide 1 []), .call 67240 [(.wide 400 []), (.wide 24 []), (.wide 1 []), (.ldr 24)], .pair .gt (.ldr 21) (.wide 31 []), .call 67240 [(.wide 400 []), (.wide 24 []), (.wide 1 []), (.ldr 24)], .pair .eq (.ldr 21) (.wide 2 []), .call 67240 [(.wide 202 []), (.wide 21 []), (.wide 0 []), (.ldr 23)], .pair .le (.ldr 21) (.wide 5 []), .call 67240 [(.wide 200 []), (.wide 21 []), (.wide 1 []), (.ldr 22)], .pair .ge (.ldr 21) (.wide 27 []), .call 67240 [(.wide 200 []), (.wide 21 []), (.wide 1 []), (.ldr 22)], .pair .eq (.ldr 2) (.wide 1 []), .call 67240 [(.wide 200 []), (.wide 22 []), (.wide 1 []), (.ldr 22)], .call 67240 [(.wide 401 []), (.wide 23 []), (.wide 1 []), (.ldr 25)], .sel (.ldr 41) (.ldr 42) (.ldr 43), .sel (.ldr 39) (.ldr 40) (.ldr 44), .sel (.ldr 37) (.ldr 38) (.ldr 45), .sel (.ldr 35) (.ldr 36) (.ldr 46), .sel (.ldr 33) (.ldr 34) (.ldr 47), .sel (.ldr 31) (.ldr 32) (.ldr 48), .sel (.ldr 29) (.ldr 30) (.ldr 49), .sel (.ldr 27) (.ldr 28) (.ldr 50)]
def source72976 : List (Row Arg) := [.call 63264 [(.ref 0)], .pair .bit_and (.ref 3) (.imm 1), .pair .eq (.ref 1) (.imm 39), .pair .eq (.ref 1) (.imm 57), .pair .eq (.ref 1) (.imm 60), .pair .eq (.ref 1) (.imm 61), .pair .eq (.ref 1) (.imm 62), .pair .eq (.ref 1) (.imm 65), .pair .eq (.ref 1) (.imm 66), .pair .eq (.ref 1) (.imm 67), .sel (.ref 13) (.imm 22) (.ref 1), .sel (.ref 12) (.imm 22) (.ref 14), .sel (.ref 11) (.imm 22) (.ref 15), .sel (.ref 10) (.imm 22) (.ref 16), .sel (.ref 9) (.imm 22) (.ref 17), .sel (.ref 8) (.imm 22) (.ref 18), .sel (.ref 7) (.imm 7) (.ref 19), .sel (.ref 6) (.imm 8) (.ref 20), .call 66736 [(.imm 200), (.imm 1), (.imm 1), (.ref 5)], .call 66736 [(.imm 204), (.imm 1), (.imm 1), (.ref 5)], .call 66736 [(.imm 400), (.imm 1), (.imm 1), (.ref 5)], .call 66736 [(.imm 401), (.imm 1), (.imm 1), (.ref 5)], .call 66736 [(.imm 405), (.imm 1), (.imm 1), (.ref 5)], .pair .eq (.ref 4) (.imm 6), .call 67240 [(.imm 204), (.imm 19), (.imm 0), (.ref 23)], .pair .ne (.ref 4) (.imm 3), .call 67240 [(.imm 405), (.imm 20), (.imm 1), (.ref 26)], .pair .lt (.ref 21) (.imm 1), .call 67240 [(.imm 400), (.imm 24), (.imm 1), (.ref 24)], .pair .gt (.ref 21) (.imm 31), .call 67240 [(.imm 400), (.imm 24), (.imm 1), (.ref 24)], .pair .eq (.ref 21) (.imm 2), .call 67240 [(.imm 202), (.imm 21), (.imm 0), (.ref 23)], .pair .le (.ref 21) (.imm 5), .call 67240 [(.imm 200), (.imm 21), (.imm 1), (.ref 22)], .pair .ge (.ref 21) (.imm 27), .call 67240 [(.imm 200), (.imm 21), (.imm 1), (.ref 22)], .pair .eq (.ref 2) (.imm 1), .call 67240 [(.imm 200), (.imm 22), (.imm 1), (.ref 22)], .call 67240 [(.imm 401), (.imm 23), (.imm 1), (.ref 25)], .sel (.ref 41) (.ref 42) (.ref 43), .sel (.ref 39) (.ref 40) (.ref 44), .sel (.ref 37) (.ref 38) (.ref 45), .sel (.ref 35) (.ref 36) (.ref 46), .sel (.ref 33) (.ref 34) (.ref 47), .sel (.ref 31) (.ref 32) (.ref 48), .sel (.ref 29) (.ref 30) (.ref 49), .sel (.ref 27) (.ref 28) (.ref 50)]
def machineProc72976 : Proc Load := ⟨4, native72976, (.ldr 51), 432⟩
def vmProc72976 : Proc Arg := ⟨4, source72976, (.ref 51), 432⟩
theorem checked72976 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 432 native72976 (.ldr 51) =
      (vm calls (.ref 51) source72976 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 432 native72976 (.ldr 51)
    source72976 (.ref 51) rfl rfl
#print axioms checked72976

def native74144 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .sel (.ldr 1) (.wide 1 []) (.wide 0 [])]
def source74144 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .sel (.ref 1) (.imm 1) (.imm 0)]
def machineProc74144 : Proc Load := ⟨1, native74144, (.ldr 2), 32⟩
def vmProc74144 : Proc Arg := ⟨1, source74144, (.ref 2), 32⟩
theorem checked74144 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native74144 (.ldr 2) =
      (vm calls (.ref 2) source74144 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native74144 (.ldr 2)
    source74144 (.ref 2) rfl rfl
#print axioms checked74144

def native74216 : List (Row Load) := [.call 66736 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .call 66736 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 5) (.wide 1 []) (.ldr 7), .pair .eq (.ldr 0) (.wide 4 []), .call 67240 [(.wide 200 []), (.wide 13 []), (.wide 1 []), (.ldr 3)], .pair .eq (.ldr 0) (.wide 5 []), .call 67240 [(.wide 200 []), (.wide 14 []), (.wide 1 []), (.ldr 3)], .pair .eq (.ldr 8) (.wide 1 []), .call 67240 [(.wide 200 []), (.wide 15 []), (.ldr 1), (.ldr 3)], .call 67240 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 4)], .sel (.ldr 13) (.ldr 14) (.ldr 15), .sel (.ldr 11) (.ldr 12) (.ldr 16), .sel (.ldr 9) (.ldr 10) (.ldr 17)]
def source74216 : List (Row Arg) := [.call 66736 [(.imm 200), (.imm 1), (.imm 1), (.ref 2)], .call 66736 [(.imm 405), (.imm 1), (.imm 1), (.ref 2)], .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 2), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 5) (.imm 1) (.ref 7), .pair .eq (.ref 0) (.imm 4), .call 67240 [(.imm 200), (.imm 13), (.imm 1), (.ref 3)], .pair .eq (.ref 0) (.imm 5), .call 67240 [(.imm 200), (.imm 14), (.imm 1), (.ref 3)], .pair .eq (.ref 8) (.imm 1), .call 67240 [(.imm 200), (.imm 15), (.ref 1), (.ref 3)], .call 67240 [(.imm 405), (.imm 30), (.imm 1), (.ref 4)], .sel (.ref 13) (.ref 14) (.ref 15), .sel (.ref 11) (.ref 12) (.ref 16), .sel (.ref 9) (.ref 10) (.ref 17)]
def machineProc74216 : Proc Load := ⟨3, native74216, (.ldr 18), 160⟩
def vmProc74216 : Proc Arg := ⟨3, source74216, (.ref 18), 160⟩
theorem checked74216 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native74216 (.ldr 18) =
      (vm calls (.ref 18) source74216 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native74216 (.ldr 18)
    source74216 (.ref 18) rfl rfl
#print axioms checked74216

def native74640 : List (Row Load) := [.call 66736 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .call 66736 [(.wide 404 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .call 66736 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .pair .eq (.ldr 0) (.wide 7 []), .pair .eq (.ldr 1) (.wide 4 []), .call 67240 [(.wide 200 []), (.wide 25 []), (.wide 1 []), (.ldr 3)], .pair .eq (.ldr 1) (.wide 1 []), .call 67240 [(.wide 200 []), (.wide 26 []), (.wide 1 []), (.ldr 3)], .call 67240 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 9) (.ldr 10) (.ldr 11), .sel (.ldr 7) (.ldr 8) (.ldr 12), .pair .eq (.ldr 0) (.wide 8 []), .pair .eq (.ldr 1) (.wide 4 []), .call 67240 [(.wide 200 []), (.wide 27 []), (.wide 1 []), (.ldr 3)], .call 67240 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 15) (.ldr 16) (.ldr 17), .pair .eq (.ldr 0) (.wide 9 []), .pair .eq (.ldr 1) (.wide 3 []), .call 67240 [(.wide 200 []), (.wide 28 []), (.wide 1 []), (.ldr 3)], .call 67240 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 20) (.ldr 21) (.ldr 22), .call 67240 [(.wide 404 []), (.wide 3 []), (.wide 1 []), (.ldr 4)], .sel (.ldr 19) (.ldr 23) (.ldr 24), .sel (.ldr 14) (.ldr 18) (.ldr 25), .sel (.ldr 6) (.ldr 13) (.ldr 26)]
def source74640 : List (Row Arg) := [.call 66736 [(.imm 200), (.imm 1), (.imm 1), (.ref 2)], .call 66736 [(.imm 404), (.imm 1), (.imm 1), (.ref 2)], .call 66736 [(.imm 405), (.imm 1), (.imm 1), (.ref 2)], .pair .eq (.ref 0) (.imm 7), .pair .eq (.ref 1) (.imm 4), .call 67240 [(.imm 200), (.imm 25), (.imm 1), (.ref 3)], .pair .eq (.ref 1) (.imm 1), .call 67240 [(.imm 200), (.imm 26), (.imm 1), (.ref 3)], .call 67240 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 9) (.ref 10) (.ref 11), .sel (.ref 7) (.ref 8) (.ref 12), .pair .eq (.ref 0) (.imm 8), .pair .eq (.ref 1) (.imm 4), .call 67240 [(.imm 200), (.imm 27), (.imm 1), (.ref 3)], .call 67240 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 15) (.ref 16) (.ref 17), .pair .eq (.ref 0) (.imm 9), .pair .eq (.ref 1) (.imm 3), .call 67240 [(.imm 200), (.imm 28), (.imm 1), (.ref 3)], .call 67240 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 20) (.ref 21) (.ref 22), .call 67240 [(.imm 404), (.imm 3), (.imm 1), (.ref 4)], .sel (.ref 19) (.ref 23) (.ref 24), .sel (.ref 14) (.ref 18) (.ref 25), .sel (.ref 6) (.ref 13) (.ref 26)]
def machineProc74640 : Proc Load := ⟨3, native74640, (.ldr 27), 240⟩
def vmProc74640 : Proc Arg := ⟨3, source74640, (.ref 27), 240⟩
theorem checked74640 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native74640 (.ldr 27) =
      (vm calls (.ref 27) source74640 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native74640 (.ldr 27)
    source74640 (.ref 27) rfl rfl
#print axioms checked74640

def native75292 : List (Row Load) := [.call 66736 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 3)], .call 66736 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 3)], .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 1) (.wide 2 []), .sel (.ldr 7) (.wide 1 []) (.wide 0 []), .sel (.ldr 6) (.wide 1 []) (.ldr 8), .pair .eq (.ldr 0) (.wide 4 []), .pair .eq (.ldr 0) (.wide 5 []), .sel (.ldr 11) (.wide 17 []) (.wide 18 []), .sel (.ldr 10) (.wide 16 []) (.ldr 12), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 9) (.wide 1 []), .call 67240 [(.wide 200 []), (.wide 12 []), (.ldr 2), (.ldr 4)], .call 67240 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 15) (.ldr 16) (.ldr 17), .pair .eq (.ldr 0) (.wide 3 []), .call 74216 [(.ldr 1), (.ldr 2), (.ldr 3)], .pair .ge (.ldr 0) (.wide 4 []), .pair .le (.ldr 0) (.wide 6 []), .sel (.ldr 21) (.ldr 22) (.wide 0 []), .pair .eq (.ldr 1) (.wide 3 []), .call 67240 [(.wide 200 []), (.ldr 13), (.wide 1 []), (.ldr 4)], .call 67240 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 24) (.ldr 25) (.ldr 26), .call 74640 [(.ldr 0), (.ldr 1), (.ldr 3)], .sel (.ldr 23) (.ldr 27) (.ldr 28), .sel (.ldr 19) (.ldr 20) (.ldr 29), .sel (.ldr 14) (.ldr 18) (.ldr 30)]
def source75292 : List (Row Arg) := [.call 66736 [(.imm 200), (.imm 1), (.imm 1), (.ref 3)], .call 66736 [(.imm 405), (.imm 1), (.imm 1), (.ref 3)], .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 1) (.imm 2), .sel (.ref 7) (.imm 1) (.imm 0), .sel (.ref 6) (.imm 1) (.ref 8), .pair .eq (.ref 0) (.imm 4), .pair .eq (.ref 0) (.imm 5), .sel (.ref 11) (.imm 17) (.imm 18), .sel (.ref 10) (.imm 16) (.ref 12), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 9) (.imm 1), .call 67240 [(.imm 200), (.imm 12), (.ref 2), (.ref 4)], .call 67240 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 15) (.ref 16) (.ref 17), .pair .eq (.ref 0) (.imm 3), .call 74216 [(.ref 1), (.ref 2), (.ref 3)], .pair .ge (.ref 0) (.imm 4), .pair .le (.ref 0) (.imm 6), .sel (.ref 21) (.ref 22) (.imm 0), .pair .eq (.ref 1) (.imm 3), .call 67240 [(.imm 200), (.ref 13), (.imm 1), (.ref 4)], .call 67240 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 24) (.ref 25) (.ref 26), .call 74640 [(.ref 0), (.ref 1), (.ref 3)], .sel (.ref 23) (.ref 27) (.ref 28), .sel (.ref 19) (.ref 20) (.ref 29), .sel (.ref 14) (.ref 18) (.ref 30)]
def machineProc75292 : Proc Load := ⟨4, native75292, (.ldr 31), 272⟩
def vmProc75292 : Proc Arg := ⟨4, source75292, (.ref 31), 272⟩
theorem checked75292 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native75292 (.ldr 31) =
      (vm calls (.ref 31) source75292 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native75292 (.ldr 31)
    source75292 (.ref 31) rfl rfl
#print axioms checked75292

def native75988 : List (Row Load) := [.call 63264 [(.ldr 1)], .pair .eq (.ldr 4) (.wide 2 []), .sel (.ldr 5) (.wide 0 []) (.wide 1 []), .pair .bit_and (.ldr 3) (.wide 1 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 4) (.wide 2 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.ldr 10), .call 66736 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 66736 [(.wide 204 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 66736 [(.wide 401 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 66736 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .pair .eq (.ldr 4) (.wide 6 []), .call 67240 [(.wide 204 []), (.wide 19 []), (.wide 0 []), (.ldr 13)], .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 11) (.wide 1 []), .call 67240 [(.wide 200 []), (.wide 10 []), (.ldr 6), (.ldr 12)], .call 67240 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 15)], .sel (.ldr 19) (.ldr 20) (.ldr 21), .pair .eq (.ldr 2) (.wide 0 []), .call 67240 [(.wide 401 []), (.wide 11 []), (.wide 1 []), (.ldr 14)], .call 75292 [(.ldr 0), (.ldr 4), (.ldr 6), (.ldr 7)], .sel (.ldr 23) (.ldr 24) (.ldr 25), .sel (.ldr 18) (.ldr 22) (.ldr 26), .sel (.ldr 16) (.ldr 17) (.ldr 27)]
def source75988 : List (Row Arg) := [.call 63264 [(.ref 1)], .pair .eq (.ref 4) (.imm 2), .sel (.ref 5) (.imm 0) (.imm 1), .pair .bit_and (.ref 3) (.imm 1), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 4) (.imm 2), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.imm 1) (.ref 10), .call 66736 [(.imm 200), (.imm 1), (.imm 1), (.ref 7)], .call 66736 [(.imm 204), (.imm 1), (.imm 1), (.ref 7)], .call 66736 [(.imm 401), (.imm 1), (.imm 1), (.ref 7)], .call 66736 [(.imm 405), (.imm 1), (.imm 1), (.ref 7)], .pair .eq (.ref 4) (.imm 6), .call 67240 [(.imm 204), (.imm 19), (.imm 0), (.ref 13)], .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 11) (.imm 1), .call 67240 [(.imm 200), (.imm 10), (.ref 6), (.ref 12)], .call 67240 [(.imm 405), (.imm 30), (.imm 1), (.ref 15)], .sel (.ref 19) (.ref 20) (.ref 21), .pair .eq (.ref 2) (.imm 0), .call 67240 [(.imm 401), (.imm 11), (.imm 1), (.ref 14)], .call 75292 [(.ref 0), (.ref 4), (.ref 6), (.ref 7)], .sel (.ref 23) (.ref 24) (.ref 25), .sel (.ref 18) (.ref 22) (.ref 26), .sel (.ref 16) (.ref 17) (.ref 27)]
def machineProc75988 : Proc Load := ⟨4, native75988, (.ldr 28), 240⟩
def vmProc75988 : Proc Arg := ⟨4, source75988, (.ref 28), 240⟩
theorem checked75988 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native75988 (.ldr 28) =
      (vm calls (.ref 28) source75988 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native75988 (.ldr 28)
    source75988 (.ref 28) rfl rfl
#print axioms checked75988

def native76620 : List (Row Load) := [.pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 3) (.wide 1 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65023⟩]), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .shl (.ldr 9) (.wide 57 []), .pair .bit_or (.ldr 8) (.ldr 10), .sel (.ldr 5) (.ldr 11) (.ldr 0), .pair .ushr (.ldr 1) (.wide 1 []), .pair .bit_and (.ldr 13) (.wide 1 []), .pair .eq (.ldr 14) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 1 []), .pair .bit_and (.ldr 16) (.wide 3 []), .pair .bit_and (.ldr 12) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 62463⟩]), .pair .bit_and (.ldr 17) (.wide 3 []), .pair .shl (.ldr 19) (.wide 58 []), .pair .bit_or (.ldr 18) (.ldr 20), .sel (.ldr 15) (.ldr 21) (.ldr 12), .pair .ushr (.ldr 1) (.wide 2 []), .pair .bit_and (.ldr 23) (.wide 1 []), .pair .eq (.ldr 24) (.wide 1 []), .pair .bit_and (.ldr 22) (.wide 65535 [⟨1, 65295⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 3 []) (.wide 15 []), .pair .shl (.ldr 27) (.wide 20 []), .pair .bit_or (.ldr 26) (.ldr 28), .sel (.ldr 25) (.ldr 29) (.ldr 22), .pair .ushr (.ldr 1) (.wide 3 []), .pair .bit_and (.ldr 31) (.wide 1 []), .pair .eq (.ldr 32) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 3 []), .pair .bit_and (.ldr 34) (.wide 1 []), .pair .bit_and (.ldr 30) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 61439⟩]), .pair .bit_and (.ldr 35) (.wide 1 []), .pair .shl (.ldr 37) (.wide 60 []), .pair .bit_or (.ldr 36) (.ldr 38), .sel (.ldr 33) (.ldr 39) (.ldr 30), .pair .bit_and (.ldr 1) (.wide 15 []), .pair .gt (.ldr 41) (.wide 0 []), .pair .bit_and (.ldr 40) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65279⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 44) (.wide 56 []), .pair .bit_or (.ldr 43) (.ldr 45), .sel (.ldr 42) (.ldr 46) (.ldr 40)]
def source76620 : List (Row Arg) := [.pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 3) (.imm 1), .pair .eq (.ref 4) (.imm 1), .pair .ushr (.ref 2) (.imm 0), .pair .bit_and (.ref 6) (.imm 1), .pair .bit_and (.ref 0) (.imm 18302628885633695743), .pair .bit_and (.ref 7) (.imm 1), .pair .shl (.ref 9) (.imm 57), .pair .bit_or (.ref 8) (.ref 10), .sel (.ref 5) (.ref 11) (.ref 0), .pair .ushr (.ref 1) (.imm 1), .pair .bit_and (.ref 13) (.imm 1), .pair .eq (.ref 14) (.imm 1), .pair .ushr (.ref 2) (.imm 1), .pair .bit_and (.ref 16) (.imm 3), .pair .bit_and (.ref 12) (.imm 17582052945254416383), .pair .bit_and (.ref 17) (.imm 3), .pair .shl (.ref 19) (.imm 58), .pair .bit_or (.ref 18) (.ref 20), .sel (.ref 15) (.ref 21) (.ref 12), .pair .ushr (.ref 1) (.imm 2), .pair .bit_and (.ref 23) (.imm 1), .pair .eq (.ref 24) (.imm 1), .pair .bit_and (.ref 22) (.imm 18446744073693822975), .pair .bit_and (.imm 3) (.imm 15), .pair .shl (.ref 27) (.imm 20), .pair .bit_or (.ref 26) (.ref 28), .sel (.ref 25) (.ref 29) (.ref 22), .pair .ushr (.ref 1) (.imm 3), .pair .bit_and (.ref 31) (.imm 1), .pair .eq (.ref 32) (.imm 1), .pair .ushr (.ref 2) (.imm 3), .pair .bit_and (.ref 34) (.imm 1), .pair .bit_and (.ref 30) (.imm 17293822569102704639), .pair .bit_and (.ref 35) (.imm 1), .pair .shl (.ref 37) (.imm 60), .pair .bit_or (.ref 36) (.ref 38), .sel (.ref 33) (.ref 39) (.ref 30), .pair .bit_and (.ref 1) (.imm 15), .pair .gt (.ref 41) (.imm 0), .pair .bit_and (.ref 40) (.imm 18374686479671623679), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 44) (.imm 56), .pair .bit_or (.ref 43) (.ref 45), .sel (.ref 42) (.ref 46) (.ref 40)]
def machineProc76620 : Proc Load := ⟨3, native76620, (.ldr 47), 400⟩
def vmProc76620 : Proc Arg := ⟨3, source76620, (.ref 47), 400⟩
theorem checked76620 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 400 native76620 (.ldr 47) =
      (vm calls (.ref 47) source76620 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 400 native76620 (.ldr 47)
    source76620 (.ref 47) rfl rfl
#print axioms checked76620

def native77496 : List (Row Load) := [.pair .bit_and (.ldr 1) (.wide 3 []), .pair .eq (.ldr 3) (.wide 3 []), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 5) (.wide 32767 []), .call 24120 [(.ldr 6)], .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 7) (.wide 65535 []), .pair .shl (.ldr 9) (.wide 32 []), .pair .bit_or (.ldr 8) (.ldr 10), .pair .bit_and (.ldr 2) (.wide 255 []), .pair .bit_and (.ldr 11) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65280⟩]), .pair .bit_and (.ldr 12) (.wide 255 []), .pair .shl (.ldr 14) (.wide 48 []), .pair .bit_or (.ldr 13) (.ldr 15), .pair .bit_and (.ldr 16) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65279⟩]), .pair .bit_and (.wide 0 []) (.wide 1 []), .pair .shl (.ldr 18) (.wide 56 []), .pair .bit_or (.ldr 17) (.ldr 19), .sel (.ldr 4) (.ldr 20) (.ldr 0)]
def source77496 : List (Row Arg) := [.pair .bit_and (.ref 1) (.imm 3), .pair .eq (.ref 3) (.imm 3), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 5) (.imm 32767), .call 24120 [(.ref 6)], .pair .bit_and (.ref 0) (.imm 18446462603027808255), .pair .bit_and (.ref 7) (.imm 65535), .pair .shl (.ref 9) (.imm 32), .pair .bit_or (.ref 8) (.ref 10), .pair .bit_and (.ref 2) (.imm 255), .pair .bit_and (.ref 11) (.imm 18374967954648334335), .pair .bit_and (.ref 12) (.imm 255), .pair .shl (.ref 14) (.imm 48), .pair .bit_or (.ref 13) (.ref 15), .pair .bit_and (.ref 16) (.imm 18374686479671623679), .pair .bit_and (.imm 0) (.imm 1), .pair .shl (.ref 18) (.imm 56), .pair .bit_or (.ref 17) (.ref 19), .sel (.ref 4) (.ref 20) (.ref 0)]
def machineProc77496 : Proc Load := ⟨3, native77496, (.ldr 21), 192⟩
def vmProc77496 : Proc Arg := ⟨3, source77496, (.ref 21), 192⟩
theorem checked77496 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native77496 (.ldr 21) =
      (vm calls (.ref 21) source77496 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native77496 (.ldr 21)
    source77496 (.ref 21) rfl rfl
#print axioms checked77496

def native77880 : List (Row Load) := [.call 22996 [(.ldr 0), (.ldr 1)], .call 22996 [(.ldr 3), (.ldr 2)]]
def source77880 : List (Row Arg) := [.call 22996 [(.ref 0), (.ref 1)], .call 22996 [(.ref 3), (.ref 2)]]
def machineProc77880 : Proc Load := ⟨3, native77880, (.ldr 4), 48⟩
def vmProc77880 : Proc Arg := ⟨3, source77880, (.ref 4), 48⟩
theorem checked77880 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native77880 (.ldr 4) =
      (vm calls (.ref 4) source77880 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native77880 (.ldr 4)
    source77880 (.ref 4) rfl rfl
#print axioms checked77880

def native77956 : List (Row Load) := [.pair .gt (.ldr 0) (.wide 0 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 5) (.wide 14464 [⟨1, 1⟩]) (.wide 40000 []), .pair .wadd (.ldr 0) (.ldr 6), .sel (.ldr 4) (.ldr 7) (.ldr 0), .sel (.ldr 3) (.ldr 8) (.wide 0 [])]
def source77956 : List (Row Arg) := [.pair .gt (.ref 0) (.imm 0), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 1), .sel (.ref 5) (.imm 80000) (.imm 40000), .pair .wadd (.ref 0) (.ref 6), .sel (.ref 4) (.ref 7) (.ref 0), .sel (.ref 3) (.ref 8) (.imm 0)]
def machineProc77956 : Proc Load := ⟨3, native77956, (.ldr 9), 96⟩
def vmProc77956 : Proc Arg := ⟨3, source77956, (.ref 9), 96⟩
theorem checked77956 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native77956 (.ldr 9) =
      (vm calls (.ref 9) source77956 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native77956 (.ldr 9)
    source77956 (.ref 9) rfl rfl
#print axioms checked77956

def native78144 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 26 []), .pair .bit_and (.ldr 2) (.wide 63 []), .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 1023⟩]), .pair .bit_and (.ldr 4) (.wide 4095 []), .pair .shl (.ldr 5) (.wide 10 []), .pair .ushr (.ldr 4) (.wide 5 []), .pair .bit_and (.ldr 7) (.wide 4095 []), .pair .shl (.ldr 8) (.wide 10 []), .pair .bit_and (.ldr 4) (.wide 31 []), .pair .bit_or (.ldr 9) (.ldr 10), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 127⟩]), .pair .wsub (.ldr 4) (.ldr 1), .pair .bit_and (.ldr 13) (.wide 65535 [⟨1, 1023⟩]), .pair .bit_and (.ldr 4) (.wide 15 []), .pair .bit_xor (.ldr 15) (.wide 1 []), .pair .shl (.ldr 16) (.wide 12 []), .pair .eq (.ldr 3) (.wide 14 []), .pair .eq (.ldr 3) (.wide 15 []), .pair .eq (.ldr 3) (.wide 16 []), .pair .eq (.ldr 3) (.wide 17 []), .pair .eq (.ldr 3) (.wide 18 []), .pair .eq (.ldr 3) (.wide 19 []), .pair .eq (.ldr 3) (.wide 20 []), .pair .eq (.ldr 3) (.wide 21 []), .pair .eq (.ldr 3) (.wide 22 []), .sel (.ldr 26) (.wide 9513 [⟨1, 39626⟩]) (.wide 0 []), .sel (.ldr 25) (.wide 10537 [⟨1, 39626⟩]) (.ldr 27), .sel (.ldr 24) (.wide 8489 [⟨1, 39626⟩]) (.ldr 28), .sel (.ldr 23) (.wide 32041 [⟨1, 39690⟩]) (.ldr 29), .sel (.ldr 22) (.wide 297 [⟨1, 51978⟩]) (.ldr 30), .sel (.ldr 21) (.wide 297 [⟨1, 35594⟩]) (.ldr 31), .sel (.ldr 20) (.wide 297 [⟨1, 51722⟩]) (.ldr 32), .sel (.ldr 19) (.wide 297 [⟨1, 43530⟩]) (.ldr 33), .sel (.ldr 18) (.wide 297 [⟨1, 35338⟩]) (.ldr 34), .pair .eq (.ldr 3) (.wide 7 []), .pair .bit_or (.wide 0 [⟨1, 37888⟩]) (.ldr 14), .pair .eq (.ldr 3) (.wide 8 []), .pair .eq (.ldr 3) (.wide 9 []), .pair .eq (.ldr 3) (.wide 10 []), .pair .eq (.ldr 3) (.wide 11 []), .pair .eq (.ldr 3) (.wide 12 []), .pair .bit_or (.wide 2025 [⟨1, 39583⟩]) (.ldr 17), .pair .eq (.ldr 3) (.wide 13 []), .sel (.ldr 44) (.wide 960 [⟨1, 54879⟩]) (.ldr 35), .sel (.ldr 42) (.ldr 43) (.ldr 45), .sel (.ldr 41) (.wide 319 [⟨1, 60170⟩]) (.ldr 46), .sel (.ldr 40) (.wide 4425 [⟨1, 39563⟩]) (.ldr 47), .sel (.ldr 39) (.wide 319 [⟨1, 61696⟩]) (.ldr 48), .sel (.ldr 38) (.wide 1001 [⟨1, 43520⟩]) (.ldr 49), .sel (.ldr 36) (.ldr 37) (.ldr 50), .pair .eq (.ldr 3) (.wide 1 []), .pair .bit_or (.wide 1023 [⟨1, 53504⟩]) (.ldr 6), .pair .eq (.ldr 3) (.wide 2 []), .pair .bit_or (.wide 1023 [⟨1, 37120⟩]) (.ldr 6), .pair .eq (.ldr 3) (.wide 3 []), .pair .bit_or (.wide 992 [⟨1, 63744⟩]) (.ldr 11), .pair .eq (.ldr 3) (.wide 4 []), .pair .bit_or (.wide 992 [⟨1, 63808⟩]) (.ldr 11), .pair .eq (.ldr 3) (.wide 5 []), .pair .bit_or (.wide 0 [⟨1, 53888⟩]) (.ldr 12), .pair .eq (.ldr 3) (.wide 6 []), .pair .bit_or (.wide 0 [⟨1, 62080⟩]) (.ldr 12), .sel (.ldr 62) (.ldr 63) (.ldr 51), .sel (.ldr 60) (.ldr 61) (.ldr 64), .sel (.ldr 58) (.ldr 59) (.ldr 65), .sel (.ldr 56) (.ldr 57) (.ldr 66), .sel (.ldr 54) (.ldr 55) (.ldr 67), .sel (.ldr 52) (.ldr 53) (.ldr 68)]
def source78144 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 26), .pair .bit_and (.ref 2) (.imm 63), .pair .bit_and (.ref 0) (.imm 67108863), .pair .bit_and (.ref 4) (.imm 4095), .pair .shl (.ref 5) (.imm 10), .pair .ushr (.ref 4) (.imm 5), .pair .bit_and (.ref 7) (.imm 4095), .pair .shl (.ref 8) (.imm 10), .pair .bit_and (.ref 4) (.imm 31), .pair .bit_or (.ref 9) (.ref 10), .pair .bit_and (.ref 4) (.imm 8388607), .pair .wsub (.ref 4) (.ref 1), .pair .bit_and (.ref 13) (.imm 67108863), .pair .bit_and (.ref 4) (.imm 15), .pair .bit_xor (.ref 15) (.imm 1), .pair .shl (.ref 16) (.imm 12), .pair .eq (.ref 3) (.imm 14), .pair .eq (.ref 3) (.imm 15), .pair .eq (.ref 3) (.imm 16), .pair .eq (.ref 3) (.imm 17), .pair .eq (.ref 3) (.imm 18), .pair .eq (.ref 3) (.imm 19), .pair .eq (.ref 3) (.imm 20), .pair .eq (.ref 3) (.imm 21), .pair .eq (.ref 3) (.imm 22), .sel (.ref 26) (.imm 2596939049) (.imm 0), .sel (.ref 25) (.imm 2596940073) (.ref 27), .sel (.ref 24) (.imm 2596938025) (.ref 28), .sel (.ref 23) (.imm 2601155881) (.ref 29), .sel (.ref 22) (.imm 3406430505) (.ref 30), .sel (.ref 21) (.imm 2332688681) (.ref 31), .sel (.ref 20) (.imm 3389653289) (.ref 32), .sel (.ref 19) (.imm 2852782377) (.ref 33), .sel (.ref 18) (.imm 2315911465) (.ref 34), .pair .eq (.ref 3) (.imm 7), .pair .bit_or (.imm 2483027968) (.ref 14), .pair .eq (.ref 3) (.imm 8), .pair .eq (.ref 3) (.imm 9), .pair .eq (.ref 3) (.imm 10), .pair .eq (.ref 3) (.imm 11), .pair .eq (.ref 3) (.imm 12), .pair .bit_or (.imm 2594113513) (.ref 17), .pair .eq (.ref 3) (.imm 13), .sel (.ref 44) (.imm 3596551104) (.ref 35), .sel (.ref 42) (.ref 43) (.ref 45), .sel (.ref 41) (.imm 3943301439) (.ref 46), .sel (.ref 40) (.imm 2592805193) (.ref 47), .sel (.ref 39) (.imm 4043309375) (.ref 48), .sel (.ref 38) (.imm 2852127721) (.ref 49), .sel (.ref 36) (.ref 37) (.ref 50), .pair .eq (.ref 3) (.imm 1), .pair .bit_or (.imm 3506439167) (.ref 6), .pair .eq (.ref 3) (.imm 2), .pair .bit_or (.imm 2432697343) (.ref 6), .pair .eq (.ref 3) (.imm 3), .pair .bit_or (.imm 4177527776) (.ref 11), .pair .eq (.ref 3) (.imm 4), .pair .bit_or (.imm 4181722080) (.ref 11), .pair .eq (.ref 3) (.imm 5), .pair .bit_or (.imm 3531603968) (.ref 12), .pair .eq (.ref 3) (.imm 6), .pair .bit_or (.imm 4068474880) (.ref 12), .sel (.ref 62) (.ref 63) (.ref 51), .sel (.ref 60) (.ref 61) (.ref 64), .sel (.ref 58) (.ref 59) (.ref 65), .sel (.ref 56) (.ref 57) (.ref 66), .sel (.ref 54) (.ref 55) (.ref 67), .sel (.ref 52) (.ref 53) (.ref 68)]
def machineProc78144 : Proc Load := ⟨2, native78144, (.ldr 69), 576⟩
def vmProc78144 : Proc Arg := ⟨2, source78144, (.ref 69), 576⟩
theorem checked78144 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 576 native78144 (.ldr 69) =
      (vm calls (.ref 69) source78144 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 576 native78144 (.ldr 69)
    source78144 (.ref 69) rfl rfl
#print axioms checked78144

def compiled : Program Load := [(0,machineProc0), (556,machineProc556), (1116,machineProc1116), (1788,machineProc1788), (2032,machineProc2032), (2216,machineProc2216), (2696,machineProc2696), (3088,machineProc3088), (3308,machineProc3308), (3624,machineProc3624), (4032,machineProc4032), (4300,machineProc4300), (4676,machineProc4676), (5020,machineProc5020), (5296,machineProc5296), (5468,machineProc5468), (5572,machineProc5572), (5936,machineProc5936), (6256,machineProc6256), (6420,machineProc6420), (6540,machineProc6540), (6684,machineProc6684), (7076,machineProc7076), (7304,machineProc7304), (7512,machineProc7512), (7572,machineProc7572), (7688,machineProc7688), (7828,machineProc7828), (8080,machineProc8080), (8220,machineProc8220), (8352,machineProc8352), (8540,machineProc8540), (8796,machineProc8796), (9100,machineProc9100), (9572,machineProc9572), (9736,machineProc9736), (9952,machineProc9952), (10200,machineProc10200), (10504,machineProc10504), (10920,machineProc10920), (11208,machineProc11208), (11372,machineProc11372), (11636,machineProc11636), (12860,machineProc12860), (13004,machineProc13004), (13532,machineProc13532), (13776,machineProc13776), (14252,machineProc14252), (14544,machineProc14544), (14692,machineProc14692), (19004,machineProc19004), (20448,machineProc20448), (20508,machineProc20508), (20800,machineProc20800), (21312,machineProc21312), (21580,machineProc21580), (21896,machineProc21896), (22372,machineProc22372), (22648,machineProc22648), (22996,machineProc22996), (23064,machineProc23064), (23352,machineProc23352), (23876,machineProc23876), (24120,machineProc24120), (24240,machineProc24240), (24312,machineProc24312), (24708,machineProc24708), (25276,machineProc25276), (25696,machineProc25696), (25868,machineProc25868), (26012,machineProc26012), (26292,machineProc26292), (26780,machineProc26780), (27028,machineProc27028), (27332,machineProc27332), (27700,machineProc27700), (28228,machineProc28228), (28368,machineProc28368), (28616,machineProc28616), (28768,machineProc28768), (28984,machineProc28984), (29240,machineProc29240), (29480,machineProc29480), (29684,machineProc29684), (29952,machineProc29952), (30184,machineProc30184), (30568,machineProc30568), (30788,machineProc30788), (30960,machineProc30960), (31624,machineProc31624), (31824,machineProc31824), (32040,machineProc32040), (32284,machineProc32284), (32584,machineProc32584), (33248,machineProc33248), (33356,machineProc33356), (33540,machineProc33540), (33632,machineProc33632), (33708,machineProc33708), (33876,machineProc33876), (34012,machineProc34012), (34148,machineProc34148), (34328,machineProc34328), (34448,machineProc34448), (34568,machineProc34568), (34752,machineProc34752), (34948,machineProc34948), (35256,machineProc35256), (35456,machineProc35456), (35588,machineProc35588), (35756,machineProc35756), (36252,machineProc36252), (36712,machineProc36712), (36768,machineProc36768), (36824,machineProc36824), (36872,machineProc36872), (36952,machineProc36952), (37068,machineProc37068), (37124,machineProc37124), (37200,machineProc37200), (37264,machineProc37264), (37328,machineProc37328), (37392,machineProc37392), (38252,machineProc38252), (38644,machineProc38644), (38760,machineProc38760), (39236,machineProc39236), (39948,machineProc39948), (40064,machineProc40064), (40184,machineProc40184), (40256,machineProc40256), (40396,machineProc40396), (40444,machineProc40444), (40700,machineProc40700), (40812,machineProc40812), (40968,machineProc40968), (41164,machineProc41164), (41368,machineProc41368), (41872,machineProc41872), (42380,machineProc42380), (42588,machineProc42588), (43008,machineProc43008), (43836,machineProc43836), (44140,machineProc44140), (44260,machineProc44260), (44468,machineProc44468), (45076,machineProc45076), (45224,machineProc45224), (45480,machineProc45480), (45736,machineProc45736), (46196,machineProc46196), (46912,machineProc46912), (47028,machineProc47028), (47184,machineProc47184), (47464,machineProc47464), (47976,machineProc47976), (48452,machineProc48452), (49060,machineProc49060), (49704,machineProc49704), (50732,machineProc50732), (50868,machineProc50868), (51256,machineProc51256), (51968,machineProc51968), (52572,machineProc52572), (52740,machineProc52740), (53016,machineProc53016), (53324,machineProc53324), (53464,machineProc53464), (54416,machineProc54416), (54620,machineProc54620), (54776,machineProc54776), (54980,machineProc54980), (55104,machineProc55104), (55216,machineProc55216), (55324,machineProc55324), (56416,machineProc56416), (57496,machineProc57496), (58600,machineProc58600), (58856,machineProc58856), (59044,machineProc59044), (59616,machineProc59616), (59796,machineProc59796), (60328,machineProc60328), (60468,machineProc60468), (60912,machineProc60912), (61292,machineProc61292), (61672,machineProc61672), (61888,machineProc61888), (62072,machineProc62072), (62304,machineProc62304), (62848,machineProc62848), (63264,machineProc63264), (63380,machineProc63380), (63660,machineProc63660), (63936,machineProc63936), (64140,machineProc64140), (64300,machineProc64300), (64576,machineProc64576), (64912,machineProc64912), (65200,machineProc65200), (66072,machineProc66072), (66192,machineProc66192), (66360,machineProc66360), (66500,machineProc66500), (66620,machineProc66620), (66736,machineProc66736), (67240,machineProc67240), (67572,machineProc67572), (67908,machineProc67908), (68548,machineProc68548), (69312,machineProc69312), (69524,machineProc69524), (71012,machineProc71012), (71228,machineProc71228), (71348,machineProc71348), (72068,machineProc72068), (72272,machineProc72272), (72872,machineProc72872), (72976,machineProc72976), (74144,machineProc74144), (74216,machineProc74216), (74640,machineProc74640), (75292,machineProc75292), (75988,machineProc75988), (76620,machineProc76620), (77496,machineProc77496), (77880,machineProc77880), (77956,machineProc77956), (78144,machineProc78144)]
def expected : Program Arg := [(0,vmProc0), (556,vmProc556), (1116,vmProc1116), (1788,vmProc1788), (2032,vmProc2032), (2216,vmProc2216), (2696,vmProc2696), (3088,vmProc3088), (3308,vmProc3308), (3624,vmProc3624), (4032,vmProc4032), (4300,vmProc4300), (4676,vmProc4676), (5020,vmProc5020), (5296,vmProc5296), (5468,vmProc5468), (5572,vmProc5572), (5936,vmProc5936), (6256,vmProc6256), (6420,vmProc6420), (6540,vmProc6540), (6684,vmProc6684), (7076,vmProc7076), (7304,vmProc7304), (7512,vmProc7512), (7572,vmProc7572), (7688,vmProc7688), (7828,vmProc7828), (8080,vmProc8080), (8220,vmProc8220), (8352,vmProc8352), (8540,vmProc8540), (8796,vmProc8796), (9100,vmProc9100), (9572,vmProc9572), (9736,vmProc9736), (9952,vmProc9952), (10200,vmProc10200), (10504,vmProc10504), (10920,vmProc10920), (11208,vmProc11208), (11372,vmProc11372), (11636,vmProc11636), (12860,vmProc12860), (13004,vmProc13004), (13532,vmProc13532), (13776,vmProc13776), (14252,vmProc14252), (14544,vmProc14544), (14692,vmProc14692), (19004,vmProc19004), (20448,vmProc20448), (20508,vmProc20508), (20800,vmProc20800), (21312,vmProc21312), (21580,vmProc21580), (21896,vmProc21896), (22372,vmProc22372), (22648,vmProc22648), (22996,vmProc22996), (23064,vmProc23064), (23352,vmProc23352), (23876,vmProc23876), (24120,vmProc24120), (24240,vmProc24240), (24312,vmProc24312), (24708,vmProc24708), (25276,vmProc25276), (25696,vmProc25696), (25868,vmProc25868), (26012,vmProc26012), (26292,vmProc26292), (26780,vmProc26780), (27028,vmProc27028), (27332,vmProc27332), (27700,vmProc27700), (28228,vmProc28228), (28368,vmProc28368), (28616,vmProc28616), (28768,vmProc28768), (28984,vmProc28984), (29240,vmProc29240), (29480,vmProc29480), (29684,vmProc29684), (29952,vmProc29952), (30184,vmProc30184), (30568,vmProc30568), (30788,vmProc30788), (30960,vmProc30960), (31624,vmProc31624), (31824,vmProc31824), (32040,vmProc32040), (32284,vmProc32284), (32584,vmProc32584), (33248,vmProc33248), (33356,vmProc33356), (33540,vmProc33540), (33632,vmProc33632), (33708,vmProc33708), (33876,vmProc33876), (34012,vmProc34012), (34148,vmProc34148), (34328,vmProc34328), (34448,vmProc34448), (34568,vmProc34568), (34752,vmProc34752), (34948,vmProc34948), (35256,vmProc35256), (35456,vmProc35456), (35588,vmProc35588), (35756,vmProc35756), (36252,vmProc36252), (36712,vmProc36712), (36768,vmProc36768), (36824,vmProc36824), (36872,vmProc36872), (36952,vmProc36952), (37068,vmProc37068), (37124,vmProc37124), (37200,vmProc37200), (37264,vmProc37264), (37328,vmProc37328), (37392,vmProc37392), (38252,vmProc38252), (38644,vmProc38644), (38760,vmProc38760), (39236,vmProc39236), (39948,vmProc39948), (40064,vmProc40064), (40184,vmProc40184), (40256,vmProc40256), (40396,vmProc40396), (40444,vmProc40444), (40700,vmProc40700), (40812,vmProc40812), (40968,vmProc40968), (41164,vmProc41164), (41368,vmProc41368), (41872,vmProc41872), (42380,vmProc42380), (42588,vmProc42588), (43008,vmProc43008), (43836,vmProc43836), (44140,vmProc44140), (44260,vmProc44260), (44468,vmProc44468), (45076,vmProc45076), (45224,vmProc45224), (45480,vmProc45480), (45736,vmProc45736), (46196,vmProc46196), (46912,vmProc46912), (47028,vmProc47028), (47184,vmProc47184), (47464,vmProc47464), (47976,vmProc47976), (48452,vmProc48452), (49060,vmProc49060), (49704,vmProc49704), (50732,vmProc50732), (50868,vmProc50868), (51256,vmProc51256), (51968,vmProc51968), (52572,vmProc52572), (52740,vmProc52740), (53016,vmProc53016), (53324,vmProc53324), (53464,vmProc53464), (54416,vmProc54416), (54620,vmProc54620), (54776,vmProc54776), (54980,vmProc54980), (55104,vmProc55104), (55216,vmProc55216), (55324,vmProc55324), (56416,vmProc56416), (57496,vmProc57496), (58600,vmProc58600), (58856,vmProc58856), (59044,vmProc59044), (59616,vmProc59616), (59796,vmProc59796), (60328,vmProc60328), (60468,vmProc60468), (60912,vmProc60912), (61292,vmProc61292), (61672,vmProc61672), (61888,vmProc61888), (62072,vmProc62072), (62304,vmProc62304), (62848,vmProc62848), (63264,vmProc63264), (63380,vmProc63380), (63660,vmProc63660), (63936,vmProc63936), (64140,vmProc64140), (64300,vmProc64300), (64576,vmProc64576), (64912,vmProc64912), (65200,vmProc65200), (66072,vmProc66072), (66192,vmProc66192), (66360,vmProc66360), (66500,vmProc66500), (66620,vmProc66620), (66736,vmProc66736), (67240,vmProc67240), (67572,vmProc67572), (67908,vmProc67908), (68548,vmProc68548), (69312,vmProc69312), (69524,vmProc69524), (71012,vmProc71012), (71228,vmProc71228), (71348,vmProc71348), (72068,vmProc72068), (72272,vmProc72272), (72872,vmProc72872), (72976,vmProc72976), (74144,vmProc74144), (74216,vmProc74216), (74640,vmProc74640), (75292,vmProc75292), (75988,vmProc75988), (76620,vmProc76620), (77496,vmProc77496), (77880,vmProc77880), (77956,vmProc77956), (78144,vmProc78144)]
theorem checked_program (resume : Nat → Nat → Word) (depth : Nat) (sp lr : Word)
    (target : Nat) (args : List Word) :
    enter compiled resume depth sp lr target args =
      (invoke expected depth target args).map (fun v => (v,lr,sp)) :=
  linked_correct compiled resume depth sp lr target args
#print axioms checked_program
end BAIFAIProver.Arm64
