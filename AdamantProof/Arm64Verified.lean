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

def native5296 : List (Row Load) := [.pair .bit_and (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 4) (.wide 511 []), .pair .ushr (.ldr 0) (.wide 24 []), .pair .bit_and (.ldr 6) (.wide 255 []), .call 12744 [(.ldr 7), (.ldr 2), (.wide 0 [])], .pair .bit_and (.ldr 3) (.wide 65535 []), .call 3624 [(.ldr 5), (.wide 9 []), (.ldr 8), (.ldr 9)]]
def source5296 : List (Row Arg) := [.pair .bit_and (.ref 0) (.ref 1), .pair .bit_and (.ref 4) (.imm 511), .pair .ushr (.ref 0) (.imm 24), .pair .bit_and (.ref 6) (.imm 255), .call 12744 [(.ref 7), (.ref 2), (.imm 0)], .pair .bit_and (.ref 3) (.imm 65535), .call 3624 [(.ref 5), (.imm 9), (.ref 8), (.ref 9)]]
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

def native7572 : List (Row Load) := [.pair .wadd (.ldr 0) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .pair .ge (.ldr 3) (.ldr 1), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 4) (.ldr 6) (.wide 0 [])]
def source7572 : List (Row Arg) := [.pair .wadd (.ref 0) (.imm 1), .pair .eq (.ref 2) (.imm 1), .pair .ge (.ref 3) (.ref 1), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 4) (.ref 6) (.imm 0)]
def machineProc7572 : Proc Load := ⟨3, native7572, (.ldr 7), 80⟩
def vmProc7572 : Proc Arg := ⟨3, source7572, (.ref 7), 80⟩
theorem checked7572 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native7572 (.ldr 7) =
      (vm calls (.ref 7) source7572 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native7572 (.ldr 7)
    source7572 (.ref 7) rfl rfl
#print axioms checked7572

def native7712 : List (Row Load) := [.pair .wadd (.ldr 0) (.ldr 1), .pair .ushr (.ldr 3) (.wide 16 []), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .ushr (.ldr 3) (.wide 0 []), .pair .bit_and (.ldr 7) (.wide 65535 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 4) (.ldr 2), .sel (.ldr 9) (.ldr 10) (.wide 0 []), .pair .le (.ldr 6) (.ldr 8), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 11) (.ldr 13) (.wide 0 [])]
def source7712 : List (Row Arg) := [.pair .wadd (.ref 0) (.ref 1), .pair .ushr (.ref 3) (.imm 16), .pair .bit_and (.ref 5) (.imm 65535), .pair .ushr (.ref 3) (.imm 0), .pair .bit_and (.ref 7) (.imm 65535), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 4) (.ref 2), .sel (.ref 9) (.ref 10) (.imm 0), .pair .le (.ref 6) (.ref 8), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 11) (.ref 13) (.imm 0)]
def machineProc7712 : Proc Load := ⟨4, native7712, (.ldr 14), 128⟩
def vmProc7712 : Proc Arg := ⟨4, source7712, (.ref 14), 128⟩
theorem checked7712 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native7712 (.ldr 14) =
      (vm calls (.ref 14) source7712 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native7712 (.ldr 14)
    source7712 (.ref 14) rfl rfl
#print axioms checked7712

def native7964 : List (Row Load) := [.pair .wadd (.ldr 0) (.wide 1 []), .pair .le (.ldr 3) (.ldr 1), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 5) (.wide 2 []) (.wide 3 []), .sel (.ldr 4) (.wide 1 []) (.ldr 6)]
def source7964 : List (Row Arg) := [.pair .wadd (.ref 0) (.imm 1), .pair .le (.ref 3) (.ref 1), .pair .eq (.ref 2) (.imm 1), .sel (.ref 5) (.imm 2) (.imm 3), .sel (.ref 4) (.imm 1) (.ref 6)]
def machineProc7964 : Proc Load := ⟨3, native7964, (.ldr 7), 80⟩
def vmProc7964 : Proc Arg := ⟨3, source7964, (.ref 7), 80⟩
theorem checked7964 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native7964 (.ldr 7) =
      (vm calls (.ref 7) source7964 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native7964 (.ldr 7)
    source7964 (.ref 7) rfl rfl
#print axioms checked7964

def native8104 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 0 []), .pair .gt (.ldr 0) (.wide 5 []), .sel (.ldr 2) (.wide 5 []) (.ldr 0), .sel (.ldr 1) (.wide 0 []) (.ldr 3), .pair .shl (.wide 100 []) (.ldr 4)]
def source8104 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 0), .pair .gt (.ref 0) (.imm 5), .sel (.ref 2) (.imm 5) (.ref 0), .sel (.ref 1) (.imm 0) (.ref 3), .pair .shl (.imm 100) (.ref 4)]
def machineProc8104 : Proc Load := ⟨1, native8104, (.ldr 5), 64⟩
def vmProc8104 : Proc Arg := ⟨1, source8104, (.ref 5), 64⟩
theorem checked8104 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native8104 (.ldr 5) =
      (vm calls (.ref 5) source8104 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native8104 (.ldr 5)
    source8104 (.ref 5) rfl rfl
#print axioms checked8104

def native8236 : List (Row Load) := [.pair .wsub (.ldr 0) (.ldr 1), .pair .eq (.ldr 3) (.wide 1 []), .pair .gt (.ldr 2) (.wide 0 []), .pair .ge (.ldr 4) (.ldr 2), .sel (.ldr 7) (.wide 1 []) (.wide 0 []), .sel (.ldr 6) (.ldr 8) (.wide 0 []), .sel (.ldr 5) (.ldr 9) (.wide 0 [])]
def source8236 : List (Row Arg) := [.pair .wsub (.ref 0) (.ref 1), .pair .eq (.ref 3) (.imm 1), .pair .gt (.ref 2) (.imm 0), .pair .ge (.ref 4) (.ref 2), .sel (.ref 7) (.imm 1) (.imm 0), .sel (.ref 6) (.ref 8) (.imm 0), .sel (.ref 5) (.ref 9) (.imm 0)]
def machineProc8236 : Proc Load := ⟨4, native8236, (.ldr 10), 96⟩
def vmProc8236 : Proc Arg := ⟨4, source8236, (.ref 10), 96⟩
theorem checked8236 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native8236 (.ldr 10) =
      (vm calls (.ref 10) source8236 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native8236 (.ldr 10)
    source8236 (.ref 10) rfl rfl
#print axioms checked8236

def native8424 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 1) (.wide 15 []), .pair .ushr (.ldr 0) (.wide 20 []), .pair .bit_and (.ldr 3) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 21 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .eq (.ldr 6) (.wide 1 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .gt (.ldr 2) (.wide 0 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.ldr 10), .sel (.ldr 7) (.ldr 11) (.wide 0 [])]
def source8424 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 1) (.imm 15), .pair .ushr (.ref 0) (.imm 20), .pair .bit_and (.ref 3) (.imm 1), .pair .ushr (.ref 0) (.imm 21), .pair .bit_and (.ref 5) (.imm 1), .pair .eq (.ref 6) (.imm 1), .pair .eq (.ref 4) (.imm 1), .pair .gt (.ref 2) (.imm 0), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.imm 1) (.ref 10), .sel (.ref 7) (.ref 11) (.imm 0)]
def machineProc8424 : Proc Load := ⟨1, native8424, (.ldr 12), 112⟩
def vmProc8424 : Proc Arg := ⟨1, source8424, (.ref 12), 112⟩
theorem checked8424 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native8424 (.ldr 12) =
      (vm calls (.ref 12) source8424 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native8424 (.ldr 12)
    source8424 (.ref 12) rfl rfl
#print axioms checked8424

def native8680 : List (Row Load) := [.call 8424 [(.ldr 0)], .call 8424 [(.ldr 1)], .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 65535 []), .pair .gt (.ldr 7) (.ldr 5), .pair .eq (.ldr 2) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 8) (.wide 2 []) (.wide 1 []), .sel (.ldr 10) (.ldr 11) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 13) (.wide 2 []) (.wide 0 []), .sel (.ldr 9) (.ldr 12) (.ldr 14)]
def source8680 : List (Row Arg) := [.call 8424 [(.ref 0)], .call 8424 [(.ref 1)], .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 6) (.imm 65535), .pair .gt (.ref 7) (.ref 5), .pair .eq (.ref 2) (.imm 1), .pair .eq (.ref 3) (.imm 1), .sel (.ref 8) (.imm 2) (.imm 1), .sel (.ref 10) (.ref 11) (.imm 1), .pair .eq (.ref 3) (.imm 1), .sel (.ref 13) (.imm 2) (.imm 0), .sel (.ref 9) (.ref 12) (.ref 14)]
def machineProc8680 : Proc Load := ⟨2, native8680, (.ldr 15), 144⟩
def vmProc8680 : Proc Arg := ⟨2, source8680, (.ref 15), 144⟩
theorem checked8680 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native8680 (.ldr 15) =
      (vm calls (.ref 15) source8680 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native8680 (.ldr 15)
    source8680 (.ref 15) rfl rfl
#print axioms checked8680

def native8984 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 2) (.wide 15 []), .pair .ushr (.ldr 0) (.wide 20 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .gt (.ldr 3) (.wide 0 []), .pair .wsub (.ldr 3) (.wide 1 []), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65520⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 8) (.wide 15 []), .pair .shl (.ldr 11) (.wide 16 []), .pair .bit_or (.ldr 10) (.ldr 12), .sel (.ldr 9) (.ldr 0) (.ldr 13), .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65519⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 16) (.wide 20 []), .pair .bit_or (.ldr 15) (.ldr 17), .pair .bit_and (.ldr 18) (.wide 65535 [⟨1, 65520⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 0 []) (.wide 15 []), .pair .shl (.ldr 20) (.wide 16 []), .pair .bit_or (.ldr 19) (.ldr 21), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 23) (.ldr 22) (.ldr 14)]
def source8984 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 2) (.imm 15), .pair .ushr (.ref 0) (.imm 20), .pair .bit_and (.ref 4) (.imm 1), .pair .gt (.ref 3) (.imm 0), .pair .wsub (.ref 3) (.imm 1), .sel (.ref 6) (.ref 7) (.imm 0), .pair .eq (.ref 5) (.imm 1), .pair .bit_and (.ref 0) (.imm 18446744073708568575), .pair .bit_and (.ref 8) (.imm 15), .pair .shl (.ref 11) (.imm 16), .pair .bit_or (.ref 10) (.ref 12), .sel (.ref 9) (.ref 0) (.ref 13), .pair .bit_and (.ref 0) (.imm 18446744073708503039), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 16) (.imm 20), .pair .bit_or (.ref 15) (.ref 17), .pair .bit_and (.ref 18) (.imm 18446744073708568575), .pair .bit_and (.imm 0) (.imm 15), .pair .shl (.ref 20) (.imm 16), .pair .bit_or (.ref 19) (.ref 21), .pair .eq (.ref 1) (.imm 1), .sel (.ref 23) (.ref 22) (.ref 14)]
def machineProc8984 : Proc Load := ⟨2, native8984, (.ldr 24), 208⟩
def vmProc8984 : Proc Arg := ⟨2, source8984, (.ref 24), 208⟩
theorem checked8984 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native8984 (.ldr 24) =
      (vm calls (.ref 24) source8984 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native8984 (.ldr 24)
    source8984 (.ref 24) rfl rfl
#print axioms checked8984

def native9456 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 64 []), .pair .eq (.ldr 0) (.wide 21 []), .pair .eq (.ldr 1) (.wide 128 []), .sel (.ldr 4) (.wide 1 []) (.wide 2 []), .sel (.ldr 3) (.ldr 5) (.wide 2 []), .sel (.ldr 2) (.wide 3 []) (.ldr 6)]
def source9456 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 64), .pair .eq (.ref 0) (.imm 21), .pair .eq (.ref 1) (.imm 128), .sel (.ref 4) (.imm 1) (.imm 2), .sel (.ref 3) (.ref 5) (.imm 2), .sel (.ref 2) (.imm 3) (.ref 6)]
def machineProc9456 : Proc Load := ⟨2, native9456, (.ldr 7), 80⟩
def vmProc9456 : Proc Arg := ⟨2, source9456, (.ref 7), 80⟩
theorem checked9456 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native9456 (.ldr 7) =
      (vm calls (.ref 7) source9456 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native9456 (.ldr 7)
    source9456 (.ref 7) rfl rfl
#print axioms checked9456

def native9620 : List (Row Load) := [.pair .gt (.ldr 0) (.wide 0 []), .pair .eq (.ldr 2) (.wide 0 []), .pair .gt (.ldr 3) (.wide 0 []), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 7) (.wide 1 []) (.wide 2 []), .sel (.ldr 6) (.ldr 8) (.wide 3 []), .sel (.ldr 5) (.ldr 9) (.wide 3 []), .sel (.ldr 4) (.wide 0 []) (.ldr 10)]
def source9620 : List (Row Arg) := [.pair .gt (.ref 0) (.imm 0), .pair .eq (.ref 2) (.imm 0), .pair .gt (.ref 3) (.imm 0), .pair .eq (.ref 1) (.imm 1), .sel (.ref 7) (.imm 1) (.imm 2), .sel (.ref 6) (.ref 8) (.imm 3), .sel (.ref 5) (.ref 9) (.imm 3), .sel (.ref 4) (.imm 0) (.ref 10)]
def machineProc9620 : Proc Load := ⟨4, native9620, (.ldr 11), 112⟩
def vmProc9620 : Proc Arg := ⟨4, source9620, (.ref 11), 112⟩
theorem checked9620 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native9620 (.ldr 11) =
      (vm calls (.ref 11) source9620 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native9620 (.ldr 11)
    source9620 (.ref 11) rfl rfl
#print axioms checked9620

def native9836 : List (Row Load) := [.pair .wsub (.ldr 0) (.ldr 2), .pair .ge (.ldr 1) (.wide 0 []), .pair .ge (.ldr 0) (.ldr 2), .pair .le (.ldr 4) (.ldr 3), .pair .wsub (.ldr 3) (.ldr 4), .pair .le (.ldr 1) (.ldr 8), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 7) (.ldr 10) (.wide 0 []), .sel (.ldr 6) (.ldr 11) (.wide 0 []), .sel (.ldr 5) (.ldr 12) (.wide 0 [])]
def source9836 : List (Row Arg) := [.pair .wsub (.ref 0) (.ref 2), .pair .ge (.ref 1) (.imm 0), .pair .ge (.ref 0) (.ref 2), .pair .le (.ref 4) (.ref 3), .pair .wsub (.ref 3) (.ref 4), .pair .le (.ref 1) (.ref 8), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 7) (.ref 10) (.imm 0), .sel (.ref 6) (.ref 11) (.imm 0), .sel (.ref 5) (.ref 12) (.imm 0)]
def machineProc9836 : Proc Load := ⟨4, native9836, (.ldr 13), 128⟩
def vmProc9836 : Proc Arg := ⟨4, source9836, (.ref 13), 128⟩
theorem checked9836 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native9836 (.ldr 13) =
      (vm calls (.ref 13) source9836 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native9836 (.ldr 13)
    source9836 (.ref 13) rfl rfl
#print axioms checked9836

def native10084 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 16384 []), .pair .lt (.ldr 0) (.wide 49152 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .wsub (.wide 49152 []) (.ldr 0), .pair .wmul (.ldr 5) (.wide 4096 []), .pair .le (.ldr 1) (.ldr 6), .pair .wmul (.ldr 0) (.wide 8 []), .sel (.ldr 7) (.ldr 8) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .sel (.ldr 4) (.ldr 9) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .sel (.ldr 3) (.ldr 10) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .sel (.ldr 2) (.ldr 11) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩])]
def source10084 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 16384), .pair .lt (.ref 0) (.imm 49152), .pair .ge (.ref 1) (.imm 0), .pair .wsub (.imm 49152) (.ref 0), .pair .wmul (.ref 5) (.imm 4096), .pair .le (.ref 1) (.ref 6), .pair .wmul (.ref 0) (.imm 8), .sel (.ref 7) (.ref 8) (.imm 18446744073709551615), .sel (.ref 4) (.ref 9) (.imm 18446744073709551615), .sel (.ref 3) (.ref 10) (.imm 18446744073709551615), .sel (.ref 2) (.ref 11) (.imm 18446744073709551615)]
def machineProc10084 : Proc Load := ⟨2, native10084, (.ldr 12), 112⟩
def vmProc10084 : Proc Arg := ⟨2, source10084, (.ref 12), 112⟩
theorem checked10084 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native10084 (.ldr 12) =
      (vm calls (.ref 12) source10084 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native10084 (.ldr 12)
    source10084 (.ref 12) rfl rfl
#print axioms checked10084

def native10388 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 0 [⟨1, 1⟩]), .pair .lt (.ldr 0) (.wide 4096 [⟨1, 1⟩]), .pair .gt (.ldr 1) (.wide 0 []), .pair .le (.ldr 2) (.wide 0 [⟨1, 256⟩]), .pair .wsub (.ldr 0) (.wide 0 [⟨1, 1⟩]), .pair .wmul (.ldr 7) (.wide 4096 []), .pair .wsub (.ldr 2) (.ldr 8), .pair .le (.ldr 1) (.ldr 9), .pair .wsub (.ldr 0) (.wide 0 [⟨1, 1⟩]), .pair .wmul (.ldr 11) (.wide 4096 []), .sel (.ldr 10) (.ldr 12) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .sel (.ldr 6) (.ldr 13) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .sel (.ldr 5) (.ldr 14) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .sel (.ldr 4) (.ldr 15) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .sel (.ldr 3) (.ldr 16) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩])]
def source10388 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 65536), .pair .lt (.ref 0) (.imm 69632), .pair .gt (.ref 1) (.imm 0), .pair .le (.ref 2) (.imm 16777216), .pair .wsub (.ref 0) (.imm 65536), .pair .wmul (.ref 7) (.imm 4096), .pair .wsub (.ref 2) (.ref 8), .pair .le (.ref 1) (.ref 9), .pair .wsub (.ref 0) (.imm 65536), .pair .wmul (.ref 11) (.imm 4096), .sel (.ref 10) (.ref 12) (.imm 18446744073709551615), .sel (.ref 6) (.ref 13) (.imm 18446744073709551615), .sel (.ref 5) (.ref 14) (.imm 18446744073709551615), .sel (.ref 4) (.ref 15) (.imm 18446744073709551615), .sel (.ref 3) (.ref 16) (.imm 18446744073709551615)]
def machineProc10388 : Proc Load := ⟨3, native10388, (.ldr 17), 160⟩
def vmProc10388 : Proc Arg := ⟨3, source10388, (.ref 17), 160⟩
theorem checked10388 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native10388 (.ldr 17) =
      (vm calls (.ref 17) source10388 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native10388 (.ldr 17)
    source10388 (.ref 17) rfl rfl
#print axioms checked10388

def native10804 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .gt (.ldr 0) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .wadd (.wide 16 []) (.ldr 5), .pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 0) (.wide 1 []), .sel (.ldr 8) (.wide 2 []) (.wide 1 []), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .wadd (.wide 16 []) (.ldr 10), .sel (.ldr 7) (.ldr 9) (.ldr 11), .sel (.ldr 3) (.ldr 6) (.ldr 12), .sel (.ldr 2) (.wide 0 []) (.ldr 13)]
def source10804 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .gt (.ref 0) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 4) (.imm 255), .pair .wadd (.imm 16) (.ref 5), .pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 0) (.imm 1), .sel (.ref 8) (.imm 2) (.imm 1), .pair .bit_and (.ref 1) (.imm 255), .pair .wadd (.imm 16) (.ref 10), .sel (.ref 7) (.ref 9) (.ref 11), .sel (.ref 3) (.ref 6) (.ref 12), .sel (.ref 2) (.imm 0) (.ref 13)]
def machineProc10804 : Proc Load := ⟨2, native10804, (.ldr 14), 128⟩
def vmProc10804 : Proc Arg := ⟨2, source10804, (.ref 14), 128⟩
theorem checked10804 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native10804 (.ldr 14) =
      (vm calls (.ref 14) source10804 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native10804 (.ldr 14)
    source10804 (.ref 14) rfl rfl
#print axioms checked10804

def native11092 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .gt (.ldr 1) (.wide 0 []), .sel (.ldr 4) (.wide 1 []) (.wide 2 []), .sel (.ldr 3) (.ldr 5) (.wide 3 []), .sel (.ldr 2) (.wide 0 []) (.ldr 6)]
def source11092 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 3), .pair .gt (.ref 1) (.imm 0), .sel (.ref 4) (.imm 1) (.imm 2), .sel (.ref 3) (.ref 5) (.imm 3), .sel (.ref 2) (.imm 0) (.ref 6)]
def machineProc11092 : Proc Load := ⟨2, native11092, (.ldr 7), 80⟩
def vmProc11092 : Proc Arg := ⟨2, source11092, (.ref 7), 80⟩
theorem checked11092 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native11092 (.ldr 7) =
      (vm calls (.ref 7) source11092 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native11092 (.ldr 7)
    source11092 (.ref 7) rfl rfl
#print axioms checked11092

def native11256 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .lt (.ldr 1) (.ldr 2), .pair .gt (.ldr 3) (.wide 0 []), .pair .le (.ldr 3) (.wide 0 [⟨1, 512⟩]), .sel (.ldr 8) (.wide 1 []) (.wide 0 []), .sel (.ldr 7) (.ldr 9) (.wide 0 []), .sel (.ldr 6) (.ldr 10) (.wide 0 []), .sel (.ldr 5) (.ldr 11) (.wide 0 []), .sel (.ldr 4) (.wide 0 []) (.ldr 12)]
def source11256 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .ge (.ref 1) (.imm 0), .pair .lt (.ref 1) (.ref 2), .pair .gt (.ref 3) (.imm 0), .pair .le (.ref 3) (.imm 33554432), .sel (.ref 8) (.imm 1) (.imm 0), .sel (.ref 7) (.ref 9) (.imm 0), .sel (.ref 6) (.ref 10) (.imm 0), .sel (.ref 5) (.ref 11) (.imm 0), .sel (.ref 4) (.imm 0) (.ref 12)]
def machineProc11256 : Proc Load := ⟨4, native11256, (.ldr 13), 128⟩
def vmProc11256 : Proc Arg := ⟨4, source11256, (.ref 13), 128⟩
theorem checked11256 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native11256 (.ldr 13) =
      (vm calls (.ref 13) source11256 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native11256 (.ldr 13)
    source11256 (.ref 13) rfl rfl
#print axioms checked11256

def native11520 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 2) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 24 []), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 8) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 40 []), .pair .bit_and (.ldr 10) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 48 []), .pair .bit_and (.ldr 12) (.wide 255 []), .pair .le (.ldr 5) (.wide 2 []), .pair .wsub (.ldr 3) (.wide 1 []), .sel (.ldr 14) (.ldr 15) (.ldr 3), .pair .wadd (.ldr 5) (.wide 9 []), .pair .wsub (.ldr 5) (.wide 3 []), .sel (.ldr 14) (.ldr 17) (.ldr 18), .pair .wmul (.ldr 16) (.wide 5243 []), .pair .shr (.ldr 20) (.wide 19 []), .pair .wmul (.wide 365 []) (.ldr 16), .pair .shr (.ldr 16) (.wide 2 []), .pair .wadd (.ldr 22) (.ldr 23), .pair .wsub (.ldr 24) (.ldr 21), .pair .shr (.ldr 21) (.wide 2 []), .pair .wadd (.ldr 25) (.ldr 26), .pair .wmul (.wide 979 []) (.ldr 19), .pair .wadd (.ldr 28) (.wide 18 []), .pair .shr (.ldr 29) (.wide 5 []), .pair .wsub (.ldr 7) (.wide 64109 [⟨1, 10⟩]), .pair .wadd (.ldr 30) (.ldr 31), .pair .wadd (.ldr 27) (.ldr 32), .pair .eq (.ldr 1) (.wide 2047 []), .sel (.ldr 34) (.wide 0 []) (.ldr 1), .pair .ge (.ldr 3) (.wide 2026 []), .pair .le (.ldr 3) (.wide 2199 []), .pair .ge (.ldr 5) (.wide 1 []), .pair .le (.ldr 5) (.wide 12 []), .pair .ge (.ldr 7) (.wide 1 []), .pair .le (.ldr 7) (.wide 31 []), .sel (.ldr 40) (.ldr 41) (.wide 0 []), .sel (.ldr 39) (.ldr 42) (.wide 0 []), .sel (.ldr 38) (.ldr 43) (.wide 0 []), .sel (.ldr 37) (.ldr 44) (.wide 0 []), .sel (.ldr 36) (.ldr 45) (.wide 0 []), .pair .le (.ldr 9) (.wide 23 []), .pair .le (.ldr 11) (.wide 59 []), .pair .le (.ldr 13) (.wide 59 []), .sel (.ldr 48) (.ldr 49) (.wide 0 []), .sel (.ldr 47) (.ldr 50) (.wide 0 []), .pair .ge (.ldr 35) (.wide 64096 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .le (.ldr 35) (.wide 1440 []), .sel (.ldr 52) (.ldr 53) (.wide 0 []), .pair .wmul (.ldr 33) (.wide 20864 [⟨1, 1⟩]), .pair .wmul (.ldr 9) (.wide 3600 []), .pair .wadd (.ldr 55) (.ldr 56), .pair .wadd (.ldr 11) (.ldr 35), .pair .wmul (.ldr 58) (.wide 60 []), .pair .wadd (.ldr 59) (.ldr 13), .pair .wadd (.ldr 57) (.ldr 60), .sel (.ldr 54) (.ldr 61) (.wide 0 []), .sel (.ldr 51) (.ldr 62) (.wide 0 []), .sel (.ldr 46) (.ldr 63) (.wide 0 [])]
def source11520 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 2) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 24), .pair .bit_and (.ref 6) (.imm 255), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 8) (.imm 255), .pair .ushr (.ref 0) (.imm 40), .pair .bit_and (.ref 10) (.imm 255), .pair .ushr (.ref 0) (.imm 48), .pair .bit_and (.ref 12) (.imm 255), .pair .le (.ref 5) (.imm 2), .pair .wsub (.ref 3) (.imm 1), .sel (.ref 14) (.ref 15) (.ref 3), .pair .wadd (.ref 5) (.imm 9), .pair .wsub (.ref 5) (.imm 3), .sel (.ref 14) (.ref 17) (.ref 18), .pair .wmul (.ref 16) (.imm 5243), .pair .shr (.ref 20) (.imm 19), .pair .wmul (.imm 365) (.ref 16), .pair .shr (.ref 16) (.imm 2), .pair .wadd (.ref 22) (.ref 23), .pair .wsub (.ref 24) (.ref 21), .pair .shr (.ref 21) (.imm 2), .pair .wadd (.ref 25) (.ref 26), .pair .wmul (.imm 979) (.ref 19), .pair .wadd (.ref 28) (.imm 18), .pair .shr (.ref 29) (.imm 5), .pair .wsub (.ref 7) (.imm 719469), .pair .wadd (.ref 30) (.ref 31), .pair .wadd (.ref 27) (.ref 32), .pair .eq (.ref 1) (.imm 2047), .sel (.ref 34) (.imm 0) (.ref 1), .pair .ge (.ref 3) (.imm 2026), .pair .le (.ref 3) (.imm 2199), .pair .ge (.ref 5) (.imm 1), .pair .le (.ref 5) (.imm 12), .pair .ge (.ref 7) (.imm 1), .pair .le (.ref 7) (.imm 31), .sel (.ref 40) (.ref 41) (.imm 0), .sel (.ref 39) (.ref 42) (.imm 0), .sel (.ref 38) (.ref 43) (.imm 0), .sel (.ref 37) (.ref 44) (.imm 0), .sel (.ref 36) (.ref 45) (.imm 0), .pair .le (.ref 9) (.imm 23), .pair .le (.ref 11) (.imm 59), .pair .le (.ref 13) (.imm 59), .sel (.ref 48) (.ref 49) (.imm 0), .sel (.ref 47) (.ref 50) (.imm 0), .pair .ge (.ref 35) (.imm 18446744073709550176), .pair .le (.ref 35) (.imm 1440), .sel (.ref 52) (.ref 53) (.imm 0), .pair .wmul (.ref 33) (.imm 86400), .pair .wmul (.ref 9) (.imm 3600), .pair .wadd (.ref 55) (.ref 56), .pair .wadd (.ref 11) (.ref 35), .pair .wmul (.ref 58) (.imm 60), .pair .wadd (.ref 59) (.ref 13), .pair .wadd (.ref 57) (.ref 60), .sel (.ref 54) (.ref 61) (.imm 0), .sel (.ref 51) (.ref 62) (.imm 0), .sel (.ref 46) (.ref 63) (.imm 0)]
def machineProc11520 : Proc Load := ⟨2, native11520, (.ldr 64), 528⟩
def vmProc11520 : Proc Arg := ⟨2, source11520, (.ref 64), 528⟩
theorem checked11520 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 528 native11520 (.ldr 64) =
      (vm calls (.ref 64) source11520 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 528 native11520 (.ldr 64)
    source11520 (.ref 64) rfl rfl
#print axioms checked11520

def native12744 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 255 []), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .bit_and (.ldr 3) (.ldr 4), .pair .bit_and (.ldr 5) (.wide 111 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 7) (.ldr 6) (.ldr 5)]
def source12744 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 255), .pair .bit_and (.ref 1) (.imm 255), .pair .bit_and (.ref 3) (.ref 4), .pair .bit_and (.ref 5) (.imm 111), .pair .eq (.ref 2) (.imm 1), .sel (.ref 7) (.ref 6) (.ref 5)]
def machineProc12744 : Proc Load := ⟨3, native12744, (.ldr 8), 80⟩
def vmProc12744 : Proc Arg := ⟨3, source12744, (.ref 8), 80⟩
theorem checked12744 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native12744 (.ldr 8) =
      (vm calls (.ref 8) source12744 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native12744 (.ldr 8)
    source12744 (.ref 8) rfl rfl
#print axioms checked12744

def native12888 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 1 []), .pair .le (.ldr 0) (.wide 8 []), .sel (.ldr 4) (.ldr 5) (.wide 0 []), .pair .wsub (.ldr 0) (.wide 1 []), .pair .ushr (.ldr 2) (.ldr 7), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .eq (.ldr 9) (.wide 1 []), .sel (.ldr 6) (.ldr 10) (.wide 0 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 12) (.ldr 13) (.wide 0 []), .pair .eq (.ldr 1) (.wide 3 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 18) (.wide 200 []) (.wide 401 []), .sel (.ldr 17) (.ldr 19) (.wide 405 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 21) (.wide 200 []) (.wide 401 []), .sel (.ldr 14) (.wide 200 []) (.ldr 22), .sel (.ldr 16) (.ldr 20) (.ldr 23), .sel (.ldr 11) (.ldr 24) (.wide 404 []), .sel (.ldr 15) (.wide 403 []) (.ldr 25)]
def source12888 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 1), .pair .le (.ref 0) (.imm 8), .sel (.ref 4) (.ref 5) (.imm 0), .pair .wsub (.ref 0) (.imm 1), .pair .ushr (.ref 2) (.ref 7), .pair .bit_and (.ref 8) (.imm 1), .pair .eq (.ref 9) (.imm 1), .sel (.ref 6) (.ref 10) (.imm 0), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 1), .sel (.ref 12) (.ref 13) (.imm 0), .pair .eq (.ref 1) (.imm 3), .pair .eq (.ref 0) (.imm 3), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 3) (.imm 1), .sel (.ref 18) (.imm 200) (.imm 401), .sel (.ref 17) (.ref 19) (.imm 405), .pair .eq (.ref 3) (.imm 1), .sel (.ref 21) (.imm 200) (.imm 401), .sel (.ref 14) (.imm 200) (.ref 22), .sel (.ref 16) (.ref 20) (.ref 23), .sel (.ref 11) (.ref 24) (.imm 404), .sel (.ref 15) (.imm 403) (.ref 25)]
def machineProc12888 : Proc Load := ⟨4, native12888, (.ldr 26), 224⟩
def vmProc12888 : Proc Arg := ⟨4, source12888, (.ref 26), 224⟩
theorem checked12888 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native12888 (.ldr 26) =
      (vm calls (.ref 26) source12888 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native12888 (.ldr 26)
    source12888 (.ref 26) rfl rfl
#print axioms checked12888

def native13416 : List (Row Load) := [.pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 7 []), .sel (.ldr 3) (.ldr 4) (.wide 0 []), .pair .ushr (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 5) (.ldr 8) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 10) (.wide 200 []) (.wide 500 []), .sel (.ldr 9) (.ldr 11) (.wide 404 [])]
def source13416 : List (Row Arg) := [.pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 7), .sel (.ref 3) (.ref 4) (.imm 0), .pair .ushr (.ref 0) (.ref 1), .pair .bit_and (.ref 6) (.imm 1), .pair .eq (.ref 7) (.imm 1), .sel (.ref 5) (.ref 8) (.imm 0), .pair .eq (.ref 2) (.imm 1), .sel (.ref 10) (.imm 200) (.imm 500), .sel (.ref 9) (.ref 11) (.imm 404)]
def machineProc13416 : Proc Load := ⟨3, native13416, (.ldr 12), 112⟩
def vmProc13416 : Proc Arg := ⟨3, source13416, (.ref 12), 112⟩
theorem checked13416 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native13416 (.ldr 12) =
      (vm calls (.ref 12) source13416 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native13416 (.ldr 12)
    source13416 (.ref 12) rfl rfl
#print axioms checked13416

def native13660 : List (Row Load) := [.pair .ge (.ldr 2) (.wide 1 []), .pair .le (.ldr 2) (.wide 512 []), .sel (.ldr 3) (.ldr 4) (.wide 0 []), .pair .ge (.ldr 2) (.wide 1 []), .pair .le (.ldr 2) (.wide 1024 []), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .eq (.ldr 0) (.wide 4 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 0) (.wide 2 []), .sel (.ldr 5) (.wide 200 []) (.wide 400 []), .pair .eq (.ldr 0) (.wide 5 []), .sel (.ldr 8) (.wide 200 []) (.wide 400 []), .pair .eq (.ldr 0) (.wide 3 []), .sel (.ldr 16) (.wide 200 []) (.wide 400 []), .sel (.ldr 14) (.ldr 15) (.ldr 17), .sel (.ldr 12) (.ldr 13) (.ldr 18), .sel (.ldr 11) (.wide 401 []) (.ldr 19), .sel (.ldr 10) (.wide 200 []) (.ldr 20), .sel (.ldr 9) (.wide 403 []) (.ldr 21)]
def source13660 : List (Row Arg) := [.pair .ge (.ref 2) (.imm 1), .pair .le (.ref 2) (.imm 512), .sel (.ref 3) (.ref 4) (.imm 0), .pair .ge (.ref 2) (.imm 1), .pair .le (.ref 2) (.imm 1024), .sel (.ref 6) (.ref 7) (.imm 0), .pair .eq (.ref 0) (.imm 4), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 0) (.imm 2), .sel (.ref 5) (.imm 200) (.imm 400), .pair .eq (.ref 0) (.imm 5), .sel (.ref 8) (.imm 200) (.imm 400), .pair .eq (.ref 0) (.imm 3), .sel (.ref 16) (.imm 200) (.imm 400), .sel (.ref 14) (.ref 15) (.ref 17), .sel (.ref 12) (.ref 13) (.ref 18), .sel (.ref 11) (.imm 401) (.ref 19), .sel (.ref 10) (.imm 200) (.ref 20), .sel (.ref 9) (.imm 403) (.ref 21)]
def machineProc13660 : Proc Load := ⟨3, native13660, (.ldr 22), 192⟩
def vmProc13660 : Proc Arg := ⟨3, source13660, (.ref 22), 192⟩
theorem checked13660 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native13660 (.ldr 22) =
      (vm calls (.ref 22) source13660 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native13660 (.ldr 22)
    source13660 (.ref 22) rfl rfl
#print axioms checked13660

def native14136 : List (Row Load) := [.pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 15 []), .sel (.ldr 4) (.ldr 5) (.wide 0 []), .pair .ushr (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .eq (.ldr 8) (.wide 1 []), .sel (.ldr 6) (.ldr 9) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .pair .lt (.ldr 3) (.wide 64 []), .sel (.ldr 12) (.wide 200 []) (.wide 429 []), .sel (.ldr 11) (.ldr 13) (.wide 403 []), .sel (.ldr 10) (.ldr 14) (.wide 404 [])]
def source14136 : List (Row Arg) := [.pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 15), .sel (.ref 4) (.ref 5) (.imm 0), .pair .ushr (.ref 0) (.ref 1), .pair .bit_and (.ref 7) (.imm 1), .pair .eq (.ref 8) (.imm 1), .sel (.ref 6) (.ref 9) (.imm 0), .pair .eq (.ref 2) (.imm 1), .pair .lt (.ref 3) (.imm 64), .sel (.ref 12) (.imm 200) (.imm 429), .sel (.ref 11) (.ref 13) (.imm 403), .sel (.ref 10) (.ref 14) (.imm 404)]
def machineProc14136 : Proc Load := ⟨4, native14136, (.ldr 15), 144⟩
def vmProc14136 : Proc Arg := ⟨4, source14136, (.ref 15), 144⟩
theorem checked14136 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native14136 (.ldr 15) =
      (vm calls (.ref 15) source14136 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native14136 (.ldr 15)
    source14136 (.ref 15) rfl rfl
#print axioms checked14136

def native14428 : List (Row Load) := [.pair .bit_and (.ldr 1) (.wide 65535 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .shl (.ldr 4) (.wide 16 []), .pair .bit_and (.ldr 2) (.wide 255 []), .pair .shl (.ldr 6) (.wide 24 []), .pair .bit_or (.ldr 5) (.ldr 7), .pair .bit_or (.ldr 3) (.ldr 8)]
def source14428 : List (Row Arg) := [.pair .bit_and (.ref 1) (.imm 65535), .pair .bit_and (.ref 0) (.imm 255), .pair .shl (.ref 4) (.imm 16), .pair .bit_and (.ref 2) (.imm 255), .pair .shl (.ref 6) (.imm 24), .pair .bit_or (.ref 5) (.ref 7), .pair .bit_or (.ref 3) (.ref 8)]
def machineProc14428 : Proc Load := ⟨3, native14428, (.ldr 9), 96⟩
def vmProc14428 : Proc Arg := ⟨3, source14428, (.ref 9), 96⟩
theorem checked14428 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native14428 (.ldr 9) =
      (vm calls (.ref 9) source14428 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native14428 (.ldr 9)
    source14428 (.ref 9) rfl rfl
#print axioms checked14428

def native14576 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .call 14428 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 2 []), .call 14428 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 3 []), .call 14428 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 4 []), .call 14428 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 5 []), .call 14428 [(.wide 0 []), (.wide 0 []), (.wide 6 [])], .pair .eq (.ldr 0) (.wide 6 []), .call 14428 [(.wide 1 []), (.wide 1 []), (.wide 128 [])], .pair .eq (.ldr 0) (.wide 7 []), .call 14428 [(.wide 1 []), (.wide 1 []), (.wide 128 [])], .pair .eq (.ldr 0) (.wide 8 []), .call 14428 [(.wide 1 []), (.wide 2 []), (.wide 144 [])], .pair .eq (.ldr 0) (.wide 9 []), .call 14428 [(.wide 1 []), (.wide 2 []), (.wide 144 [])], .pair .eq (.ldr 0) (.wide 10 []), .call 14428 [(.wide 128 []), (.wide 64 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 11 []), .call 14428 [(.wide 187 []), (.wide 8 []), (.wide 240 [])], .pair .eq (.ldr 0) (.wide 12 []), .call 14428 [(.wide 1 []), (.wide 2 []), (.wide 144 [])], .pair .eq (.ldr 0) (.wide 13 []), .call 14428 [(.wide 4 []), (.wide 8 []), (.wide 48 [])], .pair .eq (.ldr 0) (.wide 14 []), .call 14428 [(.wide 39 []), (.wide 72 []), (.wide 48 [])], .pair .eq (.ldr 0) (.wide 15 []), .call 14428 [(.wide 2 []), (.wide 1 []), (.wide 128 [])], .pair .eq (.ldr 0) (.wide 16 []), .call 14428 [(.wide 2 []), (.wide 2 []), (.wide 144 [])], .pair .eq (.ldr 0) (.wide 17 []), .call 14428 [(.wide 32 []), (.wide 4 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 18 []), .call 14428 [(.wide 16 []), (.wide 64 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 19 []), .call 14428 [(.wide 128 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 20 []), .call 14428 [(.wide 128 []), (.wide 128 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 21 []), .call 14428 [(.wide 255 []), (.wide 1 []), (.wide 192 [])], .pair .eq (.ldr 0) (.wide 22 []), .call 14428 [(.wide 8 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 23 []), .call 14428 [(.wide 32 []), (.wide 4 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 24 []), .call 14428 [(.wide 64 []), (.wide 2 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 25 []), .call 14428 [(.wide 2 []), (.wide 1 []), (.wide 128 [])], .pair .eq (.ldr 0) (.wide 26 []), .call 14428 [(.wide 8 []), (.wide 66 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 27 []), .call 14428 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 28 []), .call 14428 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 29 []), .call 14428 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 30 []), .call 14428 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 31 []), .call 14428 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 32 []), .call 14428 [(.wide 0 []), (.wide 8 []), (.wide 176 [])], .pair .eq (.ldr 0) (.wide 33 []), .call 14428 [(.wide 8 []), (.wide 256 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 34 []), .call 14428 [(.wide 8 []), (.wide 256 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 35 []), .call 14428 [(.wide 8 []), (.wide 64 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 36 []), .call 14428 [(.wide 0 []), (.wide 0 []), (.wide 17 [])], .pair .eq (.ldr 0) (.wide 37 []), .call 14428 [(.wide 0 []), (.wide 0 []), (.wide 25 [])], .pair .eq (.ldr 0) (.wide 38 []), .call 14428 [(.wide 16 []), (.wide 64 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 39 []), .call 14428 [(.wide 1 []), (.wide 3 []), (.wide 144 [])], .pair .eq (.ldr 0) (.wide 40 []), .call 14428 [(.wide 1 []), (.wide 1 []), (.wide 128 [])], .pair .eq (.ldr 0) (.wide 41 []), .call 14428 [(.wide 2 []), (.wide 1 []), (.wide 128 [])], .pair .eq (.ldr 0) (.wide 42 []), .call 14428 [(.wide 4 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 43 []), .call 14428 [(.wide 8 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 44 []), .call 14428 [(.wide 16 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 45 []), .call 14428 [(.wide 32 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 46 []), .call 14428 [(.wide 64 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 47 []), .call 14428 [(.wide 128 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 48 []), .call 14428 [(.wide 5 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 49 []), .call 14428 [(.wide 6 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 50 []), .call 14428 [(.wide 0 []), (.wide 2 []), (.wide 144 [])], .pair .eq (.ldr 0) (.wide 51 []), .call 14428 [(.wide 32 []), (.wide 4 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 52 []), .call 14428 [(.wide 0 []), (.wide 0 []), (.wide 6 [])], .pair .eq (.ldr 0) (.wide 53 []), .call 14428 [(.wide 32 []), (.wide 64 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 54 []), .call 14428 [(.wide 64 []), (.wide 4 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 55 []), .call 14428 [(.wide 1 []), (.wide 72 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 56 []), .call 14428 [(.wide 255 []), (.wide 0 []), (.wide 80 [])], .pair .eq (.ldr 0) (.wide 57 []), .call 14428 [(.wide 1 []), (.wide 1 []), (.wide 128 [])], .pair .eq (.ldr 0) (.wide 60 []), .call 14428 [(.wide 0 []), (.wide 0 []), (.wide 144 [])], .pair .eq (.ldr 0) (.wide 61 []), .call 14428 [(.wide 0 []), (.wide 0 []), (.wide 144 [])], .pair .eq (.ldr 0) (.wide 62 []), .call 14428 [(.wide 16 []), (.wide 32 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 63 []), .call 14428 [(.wide 16 []), (.wide 64 []), (.wide 16 [])], .sel (.ldr 121) (.ldr 122) (.wide 0 []), .sel (.ldr 119) (.ldr 120) (.ldr 123), .sel (.ldr 117) (.ldr 118) (.ldr 124), .sel (.ldr 115) (.ldr 116) (.ldr 125), .sel (.ldr 113) (.ldr 114) (.ldr 126), .sel (.ldr 111) (.ldr 112) (.ldr 127), .sel (.ldr 109) (.ldr 110) (.ldr 128), .sel (.ldr 107) (.ldr 108) (.ldr 129), .sel (.ldr 105) (.ldr 106) (.ldr 130), .sel (.ldr 103) (.ldr 104) (.ldr 131), .sel (.ldr 101) (.ldr 102) (.ldr 132), .sel (.ldr 99) (.ldr 100) (.ldr 133), .sel (.ldr 97) (.ldr 98) (.ldr 134), .sel (.ldr 95) (.ldr 96) (.ldr 135), .sel (.ldr 93) (.ldr 94) (.ldr 136), .sel (.ldr 91) (.ldr 92) (.ldr 137), .sel (.ldr 89) (.ldr 90) (.ldr 138), .sel (.ldr 87) (.ldr 88) (.ldr 139), .sel (.ldr 85) (.ldr 86) (.ldr 140), .sel (.ldr 83) (.ldr 84) (.ldr 141), .sel (.ldr 81) (.ldr 82) (.ldr 142), .sel (.ldr 79) (.ldr 80) (.ldr 143), .sel (.ldr 77) (.ldr 78) (.ldr 144), .sel (.ldr 75) (.ldr 76) (.ldr 145), .sel (.ldr 73) (.ldr 74) (.ldr 146), .sel (.ldr 71) (.ldr 72) (.ldr 147), .sel (.ldr 69) (.ldr 70) (.ldr 148), .sel (.ldr 67) (.ldr 68) (.ldr 149), .sel (.ldr 65) (.ldr 66) (.ldr 150), .sel (.ldr 63) (.ldr 64) (.ldr 151), .sel (.ldr 61) (.ldr 62) (.ldr 152), .sel (.ldr 59) (.ldr 60) (.ldr 153), .sel (.ldr 57) (.ldr 58) (.ldr 154), .sel (.ldr 55) (.ldr 56) (.ldr 155), .sel (.ldr 53) (.ldr 54) (.ldr 156), .sel (.ldr 51) (.ldr 52) (.ldr 157), .sel (.ldr 49) (.ldr 50) (.ldr 158), .sel (.ldr 47) (.ldr 48) (.ldr 159), .sel (.ldr 45) (.ldr 46) (.ldr 160), .sel (.ldr 43) (.ldr 44) (.ldr 161), .sel (.ldr 41) (.ldr 42) (.ldr 162), .sel (.ldr 39) (.ldr 40) (.ldr 163), .sel (.ldr 37) (.ldr 38) (.ldr 164), .sel (.ldr 35) (.ldr 36) (.ldr 165), .sel (.ldr 33) (.ldr 34) (.ldr 166), .sel (.ldr 31) (.ldr 32) (.ldr 167), .sel (.ldr 29) (.ldr 30) (.ldr 168), .sel (.ldr 27) (.ldr 28) (.ldr 169), .sel (.ldr 25) (.ldr 26) (.ldr 170), .sel (.ldr 23) (.ldr 24) (.ldr 171), .sel (.ldr 21) (.ldr 22) (.ldr 172), .sel (.ldr 19) (.ldr 20) (.ldr 173), .sel (.ldr 17) (.ldr 18) (.ldr 174), .sel (.ldr 15) (.ldr 16) (.ldr 175), .sel (.ldr 13) (.ldr 14) (.ldr 176), .sel (.ldr 11) (.ldr 12) (.ldr 177), .sel (.ldr 9) (.ldr 10) (.ldr 178), .sel (.ldr 7) (.ldr 8) (.ldr 179), .sel (.ldr 5) (.ldr 6) (.ldr 180), .sel (.ldr 3) (.ldr 4) (.ldr 181), .sel (.ldr 1) (.ldr 2) (.ldr 182)]
def source14576 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .call 14428 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 2), .call 14428 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 3), .call 14428 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 4), .call 14428 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 5), .call 14428 [(.imm 0), (.imm 0), (.imm 6)], .pair .eq (.ref 0) (.imm 6), .call 14428 [(.imm 1), (.imm 1), (.imm 128)], .pair .eq (.ref 0) (.imm 7), .call 14428 [(.imm 1), (.imm 1), (.imm 128)], .pair .eq (.ref 0) (.imm 8), .call 14428 [(.imm 1), (.imm 2), (.imm 144)], .pair .eq (.ref 0) (.imm 9), .call 14428 [(.imm 1), (.imm 2), (.imm 144)], .pair .eq (.ref 0) (.imm 10), .call 14428 [(.imm 128), (.imm 64), (.imm 16)], .pair .eq (.ref 0) (.imm 11), .call 14428 [(.imm 187), (.imm 8), (.imm 240)], .pair .eq (.ref 0) (.imm 12), .call 14428 [(.imm 1), (.imm 2), (.imm 144)], .pair .eq (.ref 0) (.imm 13), .call 14428 [(.imm 4), (.imm 8), (.imm 48)], .pair .eq (.ref 0) (.imm 14), .call 14428 [(.imm 39), (.imm 72), (.imm 48)], .pair .eq (.ref 0) (.imm 15), .call 14428 [(.imm 2), (.imm 1), (.imm 128)], .pair .eq (.ref 0) (.imm 16), .call 14428 [(.imm 2), (.imm 2), (.imm 144)], .pair .eq (.ref 0) (.imm 17), .call 14428 [(.imm 32), (.imm 4), (.imm 16)], .pair .eq (.ref 0) (.imm 18), .call 14428 [(.imm 16), (.imm 64), (.imm 16)], .pair .eq (.ref 0) (.imm 19), .call 14428 [(.imm 128), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 20), .call 14428 [(.imm 128), (.imm 128), (.imm 16)], .pair .eq (.ref 0) (.imm 21), .call 14428 [(.imm 255), (.imm 1), (.imm 192)], .pair .eq (.ref 0) (.imm 22), .call 14428 [(.imm 8), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 23), .call 14428 [(.imm 32), (.imm 4), (.imm 16)], .pair .eq (.ref 0) (.imm 24), .call 14428 [(.imm 64), (.imm 2), (.imm 16)], .pair .eq (.ref 0) (.imm 25), .call 14428 [(.imm 2), (.imm 1), (.imm 128)], .pair .eq (.ref 0) (.imm 26), .call 14428 [(.imm 8), (.imm 66), (.imm 16)], .pair .eq (.ref 0) (.imm 27), .call 14428 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 28), .call 14428 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 29), .call 14428 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 30), .call 14428 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 31), .call 14428 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 32), .call 14428 [(.imm 0), (.imm 8), (.imm 176)], .pair .eq (.ref 0) (.imm 33), .call 14428 [(.imm 8), (.imm 256), (.imm 16)], .pair .eq (.ref 0) (.imm 34), .call 14428 [(.imm 8), (.imm 256), (.imm 16)], .pair .eq (.ref 0) (.imm 35), .call 14428 [(.imm 8), (.imm 64), (.imm 16)], .pair .eq (.ref 0) (.imm 36), .call 14428 [(.imm 0), (.imm 0), (.imm 17)], .pair .eq (.ref 0) (.imm 37), .call 14428 [(.imm 0), (.imm 0), (.imm 25)], .pair .eq (.ref 0) (.imm 38), .call 14428 [(.imm 16), (.imm 64), (.imm 16)], .pair .eq (.ref 0) (.imm 39), .call 14428 [(.imm 1), (.imm 3), (.imm 144)], .pair .eq (.ref 0) (.imm 40), .call 14428 [(.imm 1), (.imm 1), (.imm 128)], .pair .eq (.ref 0) (.imm 41), .call 14428 [(.imm 2), (.imm 1), (.imm 128)], .pair .eq (.ref 0) (.imm 42), .call 14428 [(.imm 4), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 43), .call 14428 [(.imm 8), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 44), .call 14428 [(.imm 16), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 45), .call 14428 [(.imm 32), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 46), .call 14428 [(.imm 64), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 47), .call 14428 [(.imm 128), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 48), .call 14428 [(.imm 5), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 49), .call 14428 [(.imm 6), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 50), .call 14428 [(.imm 0), (.imm 2), (.imm 144)], .pair .eq (.ref 0) (.imm 51), .call 14428 [(.imm 32), (.imm 4), (.imm 16)], .pair .eq (.ref 0) (.imm 52), .call 14428 [(.imm 0), (.imm 0), (.imm 6)], .pair .eq (.ref 0) (.imm 53), .call 14428 [(.imm 32), (.imm 64), (.imm 16)], .pair .eq (.ref 0) (.imm 54), .call 14428 [(.imm 64), (.imm 4), (.imm 16)], .pair .eq (.ref 0) (.imm 55), .call 14428 [(.imm 1), (.imm 72), (.imm 16)], .pair .eq (.ref 0) (.imm 56), .call 14428 [(.imm 255), (.imm 0), (.imm 80)], .pair .eq (.ref 0) (.imm 57), .call 14428 [(.imm 1), (.imm 1), (.imm 128)], .pair .eq (.ref 0) (.imm 60), .call 14428 [(.imm 0), (.imm 0), (.imm 144)], .pair .eq (.ref 0) (.imm 61), .call 14428 [(.imm 0), (.imm 0), (.imm 144)], .pair .eq (.ref 0) (.imm 62), .call 14428 [(.imm 16), (.imm 32), (.imm 16)], .pair .eq (.ref 0) (.imm 63), .call 14428 [(.imm 16), (.imm 64), (.imm 16)], .sel (.ref 121) (.ref 122) (.imm 0), .sel (.ref 119) (.ref 120) (.ref 123), .sel (.ref 117) (.ref 118) (.ref 124), .sel (.ref 115) (.ref 116) (.ref 125), .sel (.ref 113) (.ref 114) (.ref 126), .sel (.ref 111) (.ref 112) (.ref 127), .sel (.ref 109) (.ref 110) (.ref 128), .sel (.ref 107) (.ref 108) (.ref 129), .sel (.ref 105) (.ref 106) (.ref 130), .sel (.ref 103) (.ref 104) (.ref 131), .sel (.ref 101) (.ref 102) (.ref 132), .sel (.ref 99) (.ref 100) (.ref 133), .sel (.ref 97) (.ref 98) (.ref 134), .sel (.ref 95) (.ref 96) (.ref 135), .sel (.ref 93) (.ref 94) (.ref 136), .sel (.ref 91) (.ref 92) (.ref 137), .sel (.ref 89) (.ref 90) (.ref 138), .sel (.ref 87) (.ref 88) (.ref 139), .sel (.ref 85) (.ref 86) (.ref 140), .sel (.ref 83) (.ref 84) (.ref 141), .sel (.ref 81) (.ref 82) (.ref 142), .sel (.ref 79) (.ref 80) (.ref 143), .sel (.ref 77) (.ref 78) (.ref 144), .sel (.ref 75) (.ref 76) (.ref 145), .sel (.ref 73) (.ref 74) (.ref 146), .sel (.ref 71) (.ref 72) (.ref 147), .sel (.ref 69) (.ref 70) (.ref 148), .sel (.ref 67) (.ref 68) (.ref 149), .sel (.ref 65) (.ref 66) (.ref 150), .sel (.ref 63) (.ref 64) (.ref 151), .sel (.ref 61) (.ref 62) (.ref 152), .sel (.ref 59) (.ref 60) (.ref 153), .sel (.ref 57) (.ref 58) (.ref 154), .sel (.ref 55) (.ref 56) (.ref 155), .sel (.ref 53) (.ref 54) (.ref 156), .sel (.ref 51) (.ref 52) (.ref 157), .sel (.ref 49) (.ref 50) (.ref 158), .sel (.ref 47) (.ref 48) (.ref 159), .sel (.ref 45) (.ref 46) (.ref 160), .sel (.ref 43) (.ref 44) (.ref 161), .sel (.ref 41) (.ref 42) (.ref 162), .sel (.ref 39) (.ref 40) (.ref 163), .sel (.ref 37) (.ref 38) (.ref 164), .sel (.ref 35) (.ref 36) (.ref 165), .sel (.ref 33) (.ref 34) (.ref 166), .sel (.ref 31) (.ref 32) (.ref 167), .sel (.ref 29) (.ref 30) (.ref 168), .sel (.ref 27) (.ref 28) (.ref 169), .sel (.ref 25) (.ref 26) (.ref 170), .sel (.ref 23) (.ref 24) (.ref 171), .sel (.ref 21) (.ref 22) (.ref 172), .sel (.ref 19) (.ref 20) (.ref 173), .sel (.ref 17) (.ref 18) (.ref 174), .sel (.ref 15) (.ref 16) (.ref 175), .sel (.ref 13) (.ref 14) (.ref 176), .sel (.ref 11) (.ref 12) (.ref 177), .sel (.ref 9) (.ref 10) (.ref 178), .sel (.ref 7) (.ref 8) (.ref 179), .sel (.ref 5) (.ref 6) (.ref 180), .sel (.ref 3) (.ref 4) (.ref 181), .sel (.ref 1) (.ref 2) (.ref 182)]
def machineProc14576 : Proc Load := ⟨1, native14576, (.ldr 183), 1488⟩
def vmProc14576 : Proc Arg := ⟨1, source14576, (.ref 183), 1488⟩
theorem checked14576 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 1488 native14576 (.ldr 183) =
      (vm calls (.ref 183) source14576 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 1488 native14576 (.ldr 183)
    source14576 (.ref 183) rfl rfl
#print axioms checked14576

def native18752 : List (Row Load) := [.pair .bit_and (.ldr 2) (.wide 3 []), .pair .ushr (.ldr 0) (.wide 24 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .bit_and (.ldr 5) (.wide 2 []), .pair .eq (.ldr 6) (.wide 2 []), .pair .ushr (.ldr 2) (.wide 2 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .eq (.ldr 9) (.wide 1 []), .pair .bit_and (.ldr 5) (.wide 6 []), .pair .eq (.ldr 11) (.wide 2 []), .sel (.ldr 10) (.wide 1 []) (.ldr 12), .pair .ushr (.ldr 1) (.wide 24 []), .pair .bit_and (.ldr 14) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 16) (.wide 255 []), .pair .bit_and (.ldr 15) (.ldr 17), .pair .bit_and (.ldr 5) (.wide 64 []), .pair .eq (.ldr 19) (.wide 64 []), .pair .ne (.ldr 18) (.wide 0 []), .pair .eq (.ldr 18) (.ldr 17), .sel (.ldr 20) (.ldr 21) (.ldr 22), .pair .bit_and (.ldr 0) (.wide 65535 []), .pair .bit_and (.ldr 1) (.ldr 24), .pair .bit_and (.ldr 0) (.wide 65535 []), .pair .eq (.ldr 25) (.ldr 26), .pair .bit_and (.ldr 5) (.wide 32 []), .pair .eq (.ldr 28) (.wide 32 []), .pair .ushr (.ldr 2) (.wide 8 []), .pair .bit_and (.ldr 30) (.wide 255 []), .pair .bit_xor (.ldr 15) (.wide 255 []), .pair .bit_and (.ldr 31) (.ldr 32), .pair .eq (.ldr 33) (.wide 0 []), .sel (.ldr 29) (.ldr 34) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 57 []), .pair .bit_and (.ldr 36) (.wide 1 []), .pair .eq (.ldr 37) (.wide 0 []), .pair .bit_and (.ldr 5) (.wide 128 []), .pair .eq (.ldr 39) (.wide 128 []), .sel (.ldr 38) (.wide 1 []) (.ldr 40), .pair .ushr (.ldr 1) (.wide 16 []), .pair .bit_and (.ldr 42) (.wide 255 []), .pair .eq (.ldr 43) (.wide 9 []), .pair .ushr (.ldr 1) (.wide 32 []), .pair .bit_and (.ldr 45) (.wide 255 []), .pair .eq (.ldr 46) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 56 []), .pair .bit_and (.ldr 48) (.wide 1 []), .pair .eq (.ldr 49) (.wide 1 []), .sel (.ldr 47) (.ldr 50) (.wide 0 []), .sel (.ldr 44) (.ldr 51) (.wide 0 []), .pair .eq (.ldr 3) (.wide 0 []), .pair .eq (.ldr 3) (.wide 3 []), .pair .bit_and (.ldr 5) (.wide 8 []), .pair .eq (.ldr 55) (.wide 8 []), .sel (.ldr 56) (.wide 200 []) (.wide 401 [⟨1, 3⟩]), .pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .eq (.ldr 60) (.wide 1 []), .sel (.ldr 35) (.wide 200 []) (.wide 403 [⟨1, 8⟩]), .sel (.ldr 41) (.ldr 62) (.wide 403 [⟨1, 10⟩]), .sel (.ldr 27) (.ldr 63) (.wide 403 [⟨1, 7⟩]), .sel (.ldr 23) (.ldr 64) (.wide 404 [⟨1, 6⟩]), .sel (.ldr 61) (.wide 403 [⟨1, 5⟩]) (.ldr 65), .sel (.ldr 52) (.ldr 66) (.wide 403 [⟨1, 4⟩]), .sel (.ldr 59) (.wide 200 []) (.ldr 67), .sel (.ldr 58) (.wide 404 [⟨1, 9⟩]) (.ldr 68), .sel (.ldr 54) (.ldr 57) (.ldr 69), .sel (.ldr 53) (.wide 401 [⟨1, 2⟩]) (.ldr 70), .sel (.ldr 7) (.wide 200 []) (.ldr 71), .sel (.ldr 13) (.ldr 72) (.wide 403 [⟨1, 1⟩])]
def source18752 : List (Row Arg) := [.pair .bit_and (.ref 2) (.imm 3), .pair .ushr (.ref 0) (.imm 24), .pair .bit_and (.ref 4) (.imm 255), .pair .bit_and (.ref 5) (.imm 2), .pair .eq (.ref 6) (.imm 2), .pair .ushr (.ref 2) (.imm 2), .pair .bit_and (.ref 8) (.imm 1), .pair .eq (.ref 9) (.imm 1), .pair .bit_and (.ref 5) (.imm 6), .pair .eq (.ref 11) (.imm 2), .sel (.ref 10) (.imm 1) (.ref 12), .pair .ushr (.ref 1) (.imm 24), .pair .bit_and (.ref 14) (.imm 255), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 16) (.imm 255), .pair .bit_and (.ref 15) (.ref 17), .pair .bit_and (.ref 5) (.imm 64), .pair .eq (.ref 19) (.imm 64), .pair .ne (.ref 18) (.imm 0), .pair .eq (.ref 18) (.ref 17), .sel (.ref 20) (.ref 21) (.ref 22), .pair .bit_and (.ref 0) (.imm 65535), .pair .bit_and (.ref 1) (.ref 24), .pair .bit_and (.ref 0) (.imm 65535), .pair .eq (.ref 25) (.ref 26), .pair .bit_and (.ref 5) (.imm 32), .pair .eq (.ref 28) (.imm 32), .pair .ushr (.ref 2) (.imm 8), .pair .bit_and (.ref 30) (.imm 255), .pair .bit_xor (.ref 15) (.imm 255), .pair .bit_and (.ref 31) (.ref 32), .pair .eq (.ref 33) (.imm 0), .sel (.ref 29) (.ref 34) (.imm 1), .pair .ushr (.ref 1) (.imm 57), .pair .bit_and (.ref 36) (.imm 1), .pair .eq (.ref 37) (.imm 0), .pair .bit_and (.ref 5) (.imm 128), .pair .eq (.ref 39) (.imm 128), .sel (.ref 38) (.imm 1) (.ref 40), .pair .ushr (.ref 1) (.imm 16), .pair .bit_and (.ref 42) (.imm 255), .pair .eq (.ref 43) (.imm 9), .pair .ushr (.ref 1) (.imm 32), .pair .bit_and (.ref 45) (.imm 255), .pair .eq (.ref 46) (.imm 0), .pair .ushr (.ref 1) (.imm 56), .pair .bit_and (.ref 48) (.imm 1), .pair .eq (.ref 49) (.imm 1), .sel (.ref 47) (.ref 50) (.imm 0), .sel (.ref 44) (.ref 51) (.imm 0), .pair .eq (.ref 3) (.imm 0), .pair .eq (.ref 3) (.imm 3), .pair .bit_and (.ref 5) (.imm 8), .pair .eq (.ref 55) (.imm 8), .sel (.ref 56) (.imm 200) (.imm 197009), .pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 3) (.imm 1), .pair .bit_and (.ref 5) (.imm 1), .pair .eq (.ref 60) (.imm 1), .sel (.ref 35) (.imm 200) (.imm 524691), .sel (.ref 41) (.ref 62) (.imm 655763), .sel (.ref 27) (.ref 63) (.imm 459155), .sel (.ref 23) (.ref 64) (.imm 393620), .sel (.ref 61) (.imm 328083) (.ref 65), .sel (.ref 52) (.ref 66) (.imm 262547), .sel (.ref 59) (.imm 200) (.ref 67), .sel (.ref 58) (.imm 590228) (.ref 68), .sel (.ref 54) (.ref 57) (.ref 69), .sel (.ref 53) (.imm 131473) (.ref 70), .sel (.ref 7) (.imm 200) (.ref 71), .sel (.ref 13) (.ref 72) (.imm 65939)]
def machineProc18752 : Proc Load := ⟨3, native18752, (.ldr 73), 608⟩
def vmProc18752 : Proc Arg := ⟨3, source18752, (.ref 73), 608⟩
theorem checked18752 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 608 native18752 (.ldr 73) =
      (vm calls (.ref 73) source18752 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 608 native18752 (.ldr 73)
    source18752 (.ref 73) rfl rfl
#print axioms checked18752

def native20196 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 28 []), .pair .bit_and (.ldr 1) (.wide 1 [])]
def source20196 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 28), .pair .bit_and (.ref 1) (.imm 1)]
def machineProc20196 : Proc Load := ⟨1, native20196, (.ldr 2), 32⟩
def vmProc20196 : Proc Arg := ⟨1, source20196, (.ref 2), 32⟩
theorem checked20196 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native20196 (.ldr 2) =
      (vm calls (.ref 2) source20196 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native20196 (.ldr 2)
    source20196 (.ref 2) rfl rfl
#print axioms checked20196

def native20256 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .eq (.ldr 0) (.wide 4 []), .pair .eq (.ldr 0) (.wide 5 []), .pair .eq (.ldr 0) (.wide 6 []), .sel (.ldr 6) (.wide 11 []) (.wide 0 []), .sel (.ldr 5) (.wide 33 []) (.ldr 7), .sel (.ldr 4) (.wide 23 []) (.ldr 8), .sel (.ldr 3) (.wide 16 []) (.ldr 9), .sel (.ldr 2) (.wide 15 []) (.ldr 10), .sel (.ldr 1) (.wide 5 []) (.ldr 11)]
def source20256 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 0) (.imm 3), .pair .eq (.ref 0) (.imm 4), .pair .eq (.ref 0) (.imm 5), .pair .eq (.ref 0) (.imm 6), .sel (.ref 6) (.imm 11) (.imm 0), .sel (.ref 5) (.imm 33) (.ref 7), .sel (.ref 4) (.imm 23) (.ref 8), .sel (.ref 3) (.imm 16) (.ref 9), .sel (.ref 2) (.imm 15) (.ref 10), .sel (.ref 1) (.imm 5) (.ref 11)]
def machineProc20256 : Proc Load := ⟨1, native20256, (.ldr 12), 112⟩
def vmProc20256 : Proc Arg := ⟨1, source20256, (.ref 12), 112⟩
theorem checked20256 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native20256 (.ldr 12) =
      (vm calls (.ref 12) source20256 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native20256 (.ldr 12)
    source20256 (.ref 12) rfl rfl
#print axioms checked20256

def native20548 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 10 []), .pair .eq (.ldr 0) (.wide 12 []), .pair .eq (.ldr 0) (.wide 13 []), .pair .eq (.ldr 0) (.wide 14 []), .pair .eq (.ldr 0) (.wide 15 []), .pair .eq (.ldr 0) (.wide 16 []), .pair .eq (.ldr 0) (.wide 17 []), .pair .eq (.ldr 0) (.wide 18 []), .pair .eq (.ldr 0) (.wide 25 []), .pair .eq (.ldr 0) (.wide 26 []), .pair .eq (.ldr 0) (.wide 28 []), .sel (.ldr 11) (.wide 20 []) (.wide 0 []), .sel (.ldr 10) (.wide 15 []) (.ldr 12), .sel (.ldr 9) (.wide 16 []) (.ldr 13), .sel (.ldr 8) (.wide 12 []) (.ldr 14), .sel (.ldr 7) (.wide 11 []) (.ldr 15), .sel (.ldr 6) (.wide 10 []) (.ldr 16), .sel (.ldr 5) (.wide 7 []) (.ldr 17), .sel (.ldr 4) (.wide 9 []) (.ldr 18), .sel (.ldr 3) (.wide 8 []) (.ldr 19), .sel (.ldr 2) (.wide 6 []) (.ldr 20), .sel (.ldr 1) (.wide 5 []) (.ldr 21)]
def source20548 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 10), .pair .eq (.ref 0) (.imm 12), .pair .eq (.ref 0) (.imm 13), .pair .eq (.ref 0) (.imm 14), .pair .eq (.ref 0) (.imm 15), .pair .eq (.ref 0) (.imm 16), .pair .eq (.ref 0) (.imm 17), .pair .eq (.ref 0) (.imm 18), .pair .eq (.ref 0) (.imm 25), .pair .eq (.ref 0) (.imm 26), .pair .eq (.ref 0) (.imm 28), .sel (.ref 11) (.imm 20) (.imm 0), .sel (.ref 10) (.imm 15) (.ref 12), .sel (.ref 9) (.imm 16) (.ref 13), .sel (.ref 8) (.imm 12) (.ref 14), .sel (.ref 7) (.imm 11) (.ref 15), .sel (.ref 6) (.imm 10) (.ref 16), .sel (.ref 5) (.imm 7) (.ref 17), .sel (.ref 4) (.imm 9) (.ref 18), .sel (.ref 3) (.imm 8) (.ref 19), .sel (.ref 2) (.imm 6) (.ref 20), .sel (.ref 1) (.imm 5) (.ref 21)]
def machineProc20548 : Proc Load := ⟨1, native20548, (.ldr 22), 192⟩
def vmProc20548 : Proc Arg := ⟨1, source20548, (.ref 22), 192⟩
theorem checked20548 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native20548 (.ldr 22) =
      (vm calls (.ref 22) source20548 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native20548 (.ldr 22)
    source20548 (.ref 22) rfl rfl
#print axioms checked20548

def native21060 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 1 []), .pair .le (.ldr 0) (.wide 8 []), .sel (.ldr 2) (.ldr 3) (.wide 0 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 1) (.wide 2 []), .sel (.ldr 7) (.wide 49 []) (.wide 42 []), .sel (.ldr 6) (.wide 48 []) (.ldr 8), .pair .wadd (.ldr 0) (.wide 39 []), .sel (.ldr 5) (.ldr 9) (.ldr 10), .sel (.ldr 4) (.ldr 11) (.wide 21 [])]
def source21060 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 1), .pair .le (.ref 0) (.imm 8), .sel (.ref 2) (.ref 3) (.imm 0), .pair .eq (.ref 0) (.imm 3), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 1) (.imm 2), .sel (.ref 7) (.imm 49) (.imm 42), .sel (.ref 6) (.imm 48) (.ref 8), .pair .wadd (.ref 0) (.imm 39), .sel (.ref 5) (.ref 9) (.ref 10), .sel (.ref 4) (.ref 11) (.imm 21)]
def machineProc21060 : Proc Load := ⟨2, native21060, (.ldr 12), 112⟩
def vmProc21060 : Proc Arg := ⟨2, source21060, (.ref 12), 112⟩
theorem checked21060 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native21060 (.ldr 12) =
      (vm calls (.ref 12) source21060 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native21060 (.ldr 12)
    source21060 (.ref 12) rfl rfl
#print axioms checked21060

def native21328 : List (Row Load) := [.pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 4) (.wide 2 []) (.wide 0 []), .pair .le (.ldr 0) (.wide 31 []), .pair .eq (.ldr 0) (.wide 39 []), .pair .eq (.ldr 0) (.wide 57 []), .sel (.ldr 8) (.wide 57 []) (.wide 0 []), .sel (.ldr 7) (.wide 39 []) (.ldr 9), .sel (.ldr 6) (.ldr 0) (.ldr 10), .call 14576 [(.ldr 11)], .call 3624 [(.ldr 2), (.wide 9 []), (.ldr 1), (.wide 0 [])], .pair .bit_or (.ldr 5) (.wide 4 []), .call 18752 [(.ldr 12), (.ldr 13), (.ldr 14)], .pair .bit_and (.ldr 15) (.wide 65535 [])]
def source21328 : List (Row Arg) := [.pair .eq (.ref 3) (.imm 1), .sel (.ref 4) (.imm 2) (.imm 0), .pair .le (.ref 0) (.imm 31), .pair .eq (.ref 0) (.imm 39), .pair .eq (.ref 0) (.imm 57), .sel (.ref 8) (.imm 57) (.imm 0), .sel (.ref 7) (.imm 39) (.ref 9), .sel (.ref 6) (.ref 0) (.ref 10), .call 14576 [(.ref 11)], .call 3624 [(.ref 2), (.imm 9), (.ref 1), (.imm 0)], .pair .bit_or (.ref 5) (.imm 4), .call 18752 [(.ref 12), (.ref 13), (.ref 14)], .pair .bit_and (.ref 15) (.imm 65535)]
def machineProc21328 : Proc Load := ⟨4, native21328, (.ldr 16), 144⟩
def vmProc21328 : Proc Arg := ⟨4, source21328, (.ref 16), 144⟩
theorem checked21328 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native21328 (.ldr 16) =
      (vm calls (.ref 16) source21328 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native21328 (.ldr 16)
    source21328 (.ref 16) rfl rfl
#print axioms checked21328

def native21644 : List (Row Load) := [.pair .bit_and (.ldr 2) (.wide 7 []), .call 14576 [(.ldr 0)], .call 18752 [(.ldr 4), (.ldr 1), (.ldr 3)], .pair .eq (.ldr 5) (.wide 200 []), .call 14576 [(.wide 33 [])], .call 18752 [(.ldr 7), (.ldr 1), (.ldr 3)], .pair .eq (.ldr 8) (.wide 200 []), .call 14576 [(.wide 35 [])], .call 18752 [(.ldr 10), (.ldr 1), (.ldr 3)], .pair .eq (.ldr 11) (.wide 200 []), .call 14576 [(.wide 63 [])], .call 18752 [(.ldr 13), (.ldr 1), (.ldr 3)], .pair .eq (.ldr 14) (.wide 200 []), .pair .eq (.ldr 0) (.wide 22 []), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 9) (.wide 1 []) (.ldr 17), .pair .eq (.ldr 0) (.wide 62 []), .sel (.ldr 15) (.wide 1 []) (.wide 0 []), .sel (.ldr 19) (.ldr 20) (.wide 0 []), .sel (.ldr 16) (.ldr 18) (.ldr 21), .sel (.ldr 6) (.wide 1 []) (.ldr 22)]
def source21644 : List (Row Arg) := [.pair .bit_and (.ref 2) (.imm 7), .call 14576 [(.ref 0)], .call 18752 [(.ref 4), (.ref 1), (.ref 3)], .pair .eq (.ref 5) (.imm 200), .call 14576 [(.imm 33)], .call 18752 [(.ref 7), (.ref 1), (.ref 3)], .pair .eq (.ref 8) (.imm 200), .call 14576 [(.imm 35)], .call 18752 [(.ref 10), (.ref 1), (.ref 3)], .pair .eq (.ref 11) (.imm 200), .call 14576 [(.imm 63)], .call 18752 [(.ref 13), (.ref 1), (.ref 3)], .pair .eq (.ref 14) (.imm 200), .pair .eq (.ref 0) (.imm 22), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 9) (.imm 1) (.ref 17), .pair .eq (.ref 0) (.imm 62), .sel (.ref 15) (.imm 1) (.imm 0), .sel (.ref 19) (.ref 20) (.imm 0), .sel (.ref 16) (.ref 18) (.ref 21), .sel (.ref 6) (.imm 1) (.ref 22)]
def machineProc21644 : Proc Load := ⟨3, native21644, (.ldr 23), 208⟩
def vmProc21644 : Proc Arg := ⟨3, source21644, (.ref 23), 208⟩
theorem checked21644 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native21644 (.ldr 23) =
      (vm calls (.ref 23) source21644 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native21644 (.ldr 23)
    source21644 (.ref 23) rfl rfl
#print axioms checked21644

def native22120 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 2 []), .pair .bit_and (.ldr 3) (.wide 1 []), .pair .eq (.ldr 4) (.wide 0 []), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 5) (.wide 1 []) (.ldr 6), .pair .ushr (.ldr 0) (.wide 3 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .eq (.ldr 9) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 10) (.wide 1 []) (.ldr 11), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 7) (.ldr 13) (.wide 0 [])]
def source22120 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 2), .pair .bit_and (.ref 3) (.imm 1), .pair .eq (.ref 4) (.imm 0), .pair .eq (.ref 1) (.imm 1), .sel (.ref 5) (.imm 1) (.ref 6), .pair .ushr (.ref 0) (.imm 3), .pair .bit_and (.ref 8) (.imm 1), .pair .eq (.ref 9) (.imm 0), .pair .eq (.ref 2) (.imm 1), .sel (.ref 10) (.imm 1) (.ref 11), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 7) (.ref 13) (.imm 0)]
def machineProc22120 : Proc Load := ⟨3, native22120, (.ldr 14), 128⟩
def vmProc22120 : Proc Arg := ⟨3, source22120, (.ref 14), 128⟩
theorem checked22120 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native22120 (.ldr 14) =
      (vm calls (.ref 14) source22120 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native22120 (.ldr 14)
    source22120 (.ref 14) rfl rfl
#print axioms checked22120

def native22396 : List (Row Load) := [.pair .ge (.ldr 1) (.wide 1 []), .pair .le (.ldr 1) (.wide 6 []), .sel (.ldr 4) (.ldr 5) (.wide 0 []), .pair .ge (.ldr 3) (.wide 0 []), .pair .le (.ldr 3) (.wide 16384 []), .sel (.ldr 7) (.ldr 8) (.wide 0 []), .pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 12) (.wide 200 []) (.wide 401 []), .sel (.ldr 11) (.wide 200 []) (.ldr 13), .sel (.ldr 9) (.ldr 14) (.wide 413 []), .sel (.ldr 6) (.ldr 15) (.wide 400 []), .sel (.ldr 10) (.wide 400 []) (.ldr 16)]
def source22396 : List (Row Arg) := [.pair .ge (.ref 1) (.imm 1), .pair .le (.ref 1) (.imm 6), .sel (.ref 4) (.ref 5) (.imm 0), .pair .ge (.ref 3) (.imm 0), .pair .le (.ref 3) (.imm 16384), .sel (.ref 7) (.ref 8) (.imm 0), .pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 1), .sel (.ref 12) (.imm 200) (.imm 401), .sel (.ref 11) (.imm 200) (.ref 13), .sel (.ref 9) (.ref 14) (.imm 413), .sel (.ref 6) (.ref 15) (.imm 400), .sel (.ref 10) (.imm 400) (.ref 16)]
def machineProc22396 : Proc Load := ⟨4, native22396, (.ldr 17), 160⟩
def vmProc22396 : Proc Arg := ⟨4, source22396, (.ref 17), 160⟩
theorem checked22396 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native22396 (.ldr 17) =
      (vm calls (.ref 17) source22396 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native22396 (.ldr 17)
    source22396 (.ref 17) rfl rfl
#print axioms checked22396

def native22744 : List (Row Load) := [.pair .bit_xor (.ldr 0) (.ldr 1), .pair .wmul (.ldr 2) (.wide 435 [⟨2, 256⟩])]
def source22744 : List (Row Arg) := [.pair .bit_xor (.ref 0) (.ref 1), .pair .wmul (.ref 2) (.imm 1099511628211)]
def machineProc22744 : Proc Load := ⟨2, native22744, (.ldr 3), 48⟩
def vmProc22744 : Proc Arg := ⟨2, source22744, (.ref 3), 48⟩
theorem checked22744 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native22744 (.ldr 3) =
      (vm calls (.ref 3) source22744 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native22744 (.ldr 3)
    source22744 (.ref 3) rfl rfl
#print axioms checked22744

def native22812 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 1) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .wadd (.ldr 2) (.wide 40503 []), .pair .shl (.ldr 4) (.wide 1 []), .pair .shl (.ldr 6) (.wide 3 []), .pair .bit_xor (.ldr 8) (.ldr 9), .pair .bit_xor (.ldr 7) (.ldr 10), .pair .wmul (.ldr 11) (.wide 62557 [⟨1, 1126⟩]), .pair .ushr (.ldr 12) (.wide 16 []), .pair .bit_xor (.ldr 12) (.ldr 13), .pair .ushr (.ldr 14) (.wide 0 []), .pair .bit_and (.ldr 15) (.wide 65535 [])]
def source22812 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 1) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 3) (.imm 65535), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 5) (.imm 65535), .pair .wadd (.ref 2) (.imm 40503), .pair .shl (.ref 4) (.imm 1), .pair .shl (.ref 6) (.imm 3), .pair .bit_xor (.ref 8) (.ref 9), .pair .bit_xor (.ref 7) (.ref 10), .pair .wmul (.ref 11) (.imm 73856093), .pair .ushr (.ref 12) (.imm 16), .pair .bit_xor (.ref 12) (.ref 13), .pair .ushr (.ref 14) (.imm 0), .pair .bit_and (.ref 15) (.imm 65535)]
def machineProc22812 : Proc Load := ⟨1, native22812, (.ldr 16), 144⟩
def vmProc22812 : Proc Arg := ⟨1, source22812, (.ref 16), 144⟩
theorem checked22812 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native22812 (.ldr 16) =
      (vm calls (.ref 16) source22812 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native22812 (.ldr 16)
    source22812 (.ref 16) rfl rfl
#print axioms checked22812

def native23100 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 32767 []), .pair .bit_and (.ldr 1) (.wide 65535 []), .pair .bit_and (.ldr 2) (.wide 255 []), .pair .bit_and (.ldr 3) (.wide 511 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .ushr (.ldr 7) (.wide 1 []), .pair .bit_and (.ldr 4) (.wide 32767 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .shl (.ldr 11) (.wide 15 []), .pair .bit_or (.ldr 10) (.ldr 12), .pair .bit_and (.ldr 13) (.wide 65535 [⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .shl (.ldr 15) (.wide 16 []), .pair .bit_or (.ldr 14) (.ldr 16), .pair .bit_and (.ldr 17) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .shl (.ldr 19) (.wide 32 []), .pair .bit_or (.ldr 18) (.ldr 20), .pair .bit_and (.ldr 21) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 9) (.wide 255 []), .pair .shl (.ldr 23) (.wide 40 []), .pair .bit_or (.ldr 22) (.ldr 24), .call 22812 [(.ldr 25)], .pair .bit_and (.ldr 25) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩]), .pair .bit_and (.ldr 26) (.wide 65535 []), .pair .shl (.ldr 28) (.wide 48 []), .pair .bit_or (.ldr 27) (.ldr 29)]
def source23100 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 32767), .pair .bit_and (.ref 1) (.imm 65535), .pair .bit_and (.ref 2) (.imm 255), .pair .bit_and (.ref 3) (.imm 511), .pair .bit_and (.ref 7) (.imm 1), .pair .ushr (.ref 7) (.imm 1), .pair .bit_and (.ref 4) (.imm 18446744073709518847), .pair .bit_and (.ref 8) (.imm 1), .pair .shl (.ref 11) (.imm 15), .pair .bit_or (.ref 10) (.ref 12), .pair .bit_and (.ref 13) (.imm 18446744069414649855), .pair .bit_and (.ref 5) (.imm 65535), .pair .shl (.ref 15) (.imm 16), .pair .bit_or (.ref 14) (.ref 16), .pair .bit_and (.ref 17) (.imm 18446742978492891135), .pair .bit_and (.ref 6) (.imm 255), .pair .shl (.ref 19) (.imm 32), .pair .bit_or (.ref 18) (.ref 20), .pair .bit_and (.ref 21) (.imm 18446463698244468735), .pair .bit_and (.ref 9) (.imm 255), .pair .shl (.ref 23) (.imm 40), .pair .bit_or (.ref 22) (.ref 24), .call 22812 [(.ref 25)], .pair .bit_and (.ref 25) (.imm 281474976710655), .pair .bit_and (.ref 26) (.imm 65535), .pair .shl (.ref 28) (.imm 48), .pair .bit_or (.ref 27) (.ref 29)]
def machineProc23100 : Proc Load := ⟨4, native23100, (.ldr 30), 256⟩
def vmProc23100 : Proc Arg := ⟨4, source23100, (.ref 30), 256⟩
theorem checked23100 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 256 native23100 (.ldr 30) =
      (vm calls (.ref 30) source23100 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 256 native23100 (.ldr 30)
    source23100 (.ref 30) rfl rfl
#print axioms checked23100

def native23624 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 15 []), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 48 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .call 22812 [(.ldr 0)], .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 5) (.ldr 6), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.ldr 10) (.wide 0 []), .sel (.ldr 7) (.ldr 11) (.wide 0 [])]
def source23624 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 15), .pair .bit_and (.ref 2) (.imm 1), .pair .ushr (.ref 0) (.imm 48), .pair .bit_and (.ref 4) (.imm 65535), .call 22812 [(.ref 0)], .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 5) (.ref 6), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.ref 10) (.imm 0), .sel (.ref 7) (.ref 11) (.imm 0)]
def machineProc23624 : Proc Load := ⟨2, native23624, (.ldr 12), 112⟩
def vmProc23624 : Proc Arg := ⟨2, source23624, (.ref 12), 112⟩
theorem checked23624 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native23624 (.ldr 12) =
      (vm calls (.ref 12) source23624 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native23624 (.ldr 12)
    source23624 (.ref 12) rfl rfl
#print axioms checked23624

def native23868 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 32767 []), .pair .wadd (.ldr 1) (.wide 1 []), .pair .bit_and (.ldr 2) (.wide 32767 []), .pair .eq (.ldr 3) (.wide 0 []), .sel (.ldr 4) (.wide 1 []) (.ldr 3)]
def source23868 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 32767), .pair .wadd (.ref 1) (.imm 1), .pair .bit_and (.ref 2) (.imm 32767), .pair .eq (.ref 3) (.imm 0), .sel (.ref 4) (.imm 1) (.ref 3)]
def machineProc23868 : Proc Load := ⟨1, native23868, (.ldr 5), 64⟩
def vmProc23868 : Proc Arg := ⟨1, source23868, (.ref 5), 64⟩
theorem checked23868 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native23868 (.ldr 5) =
      (vm calls (.ref 5) source23868 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native23868 (.ldr 5)
    source23868 (.ref 5) rfl rfl
#print axioms checked23868

def native23988 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .sel (.ldr 1) (.wide 2 []) (.wide 1 [])]
def source23988 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .sel (.ref 1) (.imm 2) (.imm 1)]
def machineProc23988 : Proc Load := ⟨1, native23988, (.ldr 2), 32⟩
def vmProc23988 : Proc Arg := ⟨1, source23988, (.ref 2), 32⟩
theorem checked23988 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native23988 (.ldr 2) =
      (vm calls (.ref 2) source23988 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native23988 (.ldr 2)
    source23988 (.ref 2) rfl rfl
#print axioms checked23988

def native24060 : List (Row Load) := [.call 23624 [(.ldr 0), (.ldr 1)], .call 23624 [(.ldr 2), (.ldr 3)], .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 32767 []), .pair .ushr (.ldr 2) (.wide 0 []), .pair .bit_and (.ldr 8) (.wide 32767 []), .pair .wsub (.ldr 9) (.ldr 7), .pair .bit_and (.ldr 10) (.wide 32767 []), .pair .gt (.ldr 11) (.wide 0 []), .pair .lt (.ldr 11) (.wide 16384 []), .sel (.ldr 12) (.ldr 13) (.wide 0 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 5) (.wide 1 []), .sel (.ldr 14) (.wide 2 []) (.wide 1 []), .sel (.ldr 16) (.ldr 17) (.wide 1 []), .pair .eq (.ldr 5) (.wide 1 []), .sel (.ldr 19) (.wide 2 []) (.wide 0 []), .sel (.ldr 15) (.ldr 18) (.ldr 20)]
def source24060 : List (Row Arg) := [.call 23624 [(.ref 0), (.ref 1)], .call 23624 [(.ref 2), (.ref 3)], .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 6) (.imm 32767), .pair .ushr (.ref 2) (.imm 0), .pair .bit_and (.ref 8) (.imm 32767), .pair .wsub (.ref 9) (.ref 7), .pair .bit_and (.ref 10) (.imm 32767), .pair .gt (.ref 11) (.imm 0), .pair .lt (.ref 11) (.imm 16384), .sel (.ref 12) (.ref 13) (.imm 0), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 5) (.imm 1), .sel (.ref 14) (.imm 2) (.imm 1), .sel (.ref 16) (.ref 17) (.imm 1), .pair .eq (.ref 5) (.imm 1), .sel (.ref 19) (.imm 2) (.imm 0), .sel (.ref 15) (.ref 18) (.ref 20)]
def machineProc24060 : Proc Load := ⟨4, native24060, (.ldr 21), 192⟩
def vmProc24060 : Proc Arg := ⟨4, source24060, (.ref 21), 192⟩
theorem checked24060 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native24060 (.ldr 21) =
      (vm calls (.ref 21) source24060 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native24060 (.ldr 21)
    source24060 (.ref 21) rfl rfl
#print axioms checked24060

def native24456 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 17 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 18 []), .pair .bit_and (.ldr 10) (.wide 255 []), .pair .ge (.ldr 5) (.wide 2 []), .pair .le (.ldr 5) (.wide 124 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 13) (.ldr 14) (.wide 0 []), .sel (.ldr 12) (.ldr 15) (.wide 0 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 0 [⟨1, 64⟩]), .sel (.ldr 17) (.ldr 18) (.wide 0 []), .pair .le (.ldr 2) (.ldr 3), .pair .eq (.ldr 9) (.wide 1 []), .pair .lt (.ldr 11) (.wide 255 []), .sel (.ldr 21) (.wide 1 []) (.ldr 22), .sel (.ldr 20) (.ldr 23) (.wide 0 []), .pair .eq (.ldr 9) (.wide 1 []), .sel (.ldr 25) (.wide 200 []) (.wide 201 []), .sel (.ldr 24) (.ldr 26) (.wide 507 []), .sel (.ldr 19) (.ldr 27) (.wide 413 []), .sel (.ldr 16) (.ldr 28) (.wide 400 [])]
def source24456 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 0) (.imm 17), .pair .bit_and (.ref 8) (.imm 1), .pair .ushr (.ref 0) (.imm 18), .pair .bit_and (.ref 10) (.imm 255), .pair .ge (.ref 5) (.imm 2), .pair .le (.ref 5) (.imm 124), .pair .eq (.ref 7) (.imm 1), .sel (.ref 13) (.ref 14) (.imm 0), .sel (.ref 12) (.ref 15) (.imm 0), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 4194304), .sel (.ref 17) (.ref 18) (.imm 0), .pair .le (.ref 2) (.ref 3), .pair .eq (.ref 9) (.imm 1), .pair .lt (.ref 11) (.imm 255), .sel (.ref 21) (.imm 1) (.ref 22), .sel (.ref 20) (.ref 23) (.imm 0), .pair .eq (.ref 9) (.imm 1), .sel (.ref 25) (.imm 200) (.imm 201), .sel (.ref 24) (.ref 26) (.imm 507), .sel (.ref 19) (.ref 27) (.imm 413), .sel (.ref 16) (.ref 28) (.imm 400)]
def machineProc24456 : Proc Load := ⟨4, native24456, (.ldr 29), 256⟩
def vmProc24456 : Proc Arg := ⟨4, source24456, (.ref 29), 256⟩
theorem checked24456 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 256 native24456 (.ldr 29) =
      (vm calls (.ref 29) source24456 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 256 native24456 (.ldr 29)
    source24456 (.ref 29) rfl rfl
#print axioms checked24456

def native25024 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 2 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .eq (.ldr 5) (.ldr 7), .pair .eq (.ldr 5) (.wide 0 []), .pair .eq (.ldr 1) (.ldr 2), .sel (.ldr 11) (.wide 1 []) (.ldr 12), .sel (.ldr 10) (.ldr 13) (.wide 0 []), .pair .eq (.ldr 7) (.wide 1 []), .pair .eq (.ldr 9) (.wide 0 []), .pair .eq (.ldr 2) (.ldr 3), .sel (.ldr 16) (.ldr 17) (.wide 0 []), .pair .eq (.ldr 9) (.wide 1 []), .sel (.ldr 15) (.ldr 18) (.ldr 19), .sel (.ldr 20) (.wide 1 []) (.wide 0 []), .sel (.ldr 14) (.wide 1 []) (.ldr 21)]
def source25024 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 1), .pair .ushr (.ref 0) (.imm 1), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 0) (.imm 2), .pair .bit_and (.ref 8) (.imm 1), .pair .eq (.ref 5) (.ref 7), .pair .eq (.ref 5) (.imm 0), .pair .eq (.ref 1) (.ref 2), .sel (.ref 11) (.imm 1) (.ref 12), .sel (.ref 10) (.ref 13) (.imm 0), .pair .eq (.ref 7) (.imm 1), .pair .eq (.ref 9) (.imm 0), .pair .eq (.ref 2) (.ref 3), .sel (.ref 16) (.ref 17) (.imm 0), .pair .eq (.ref 9) (.imm 1), .sel (.ref 15) (.ref 18) (.ref 19), .sel (.ref 20) (.imm 1) (.imm 0), .sel (.ref 14) (.imm 1) (.ref 21)]
def machineProc25024 : Proc Load := ⟨4, native25024, (.ldr 22), 192⟩
def vmProc25024 : Proc Arg := ⟨4, source25024, (.ref 22), 192⟩
theorem checked25024 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native25024 (.ldr 22) =
      (vm calls (.ref 22) source25024 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native25024 (.ldr 22)
    source25024 (.ref 22) rfl rfl
#print axioms checked25024

def native25444 : List (Row Load) := [.pair .eq (.ldr 2) (.wide 1 []), .pair .le (.ldr 0) (.wide 64 []), .pair .le (.ldr 1) (.wide 0 [⟨1, 48⟩]), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 4) (.ldr 6) (.wide 0 []), .sel (.ldr 3) (.wide 1 []) (.ldr 7)]
def source25444 : List (Row Arg) := [.pair .eq (.ref 2) (.imm 1), .pair .le (.ref 0) (.imm 64), .pair .le (.ref 1) (.imm 3145728), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 4) (.ref 6) (.imm 0), .sel (.ref 3) (.imm 1) (.ref 7)]
def machineProc25444 : Proc Load := ⟨3, native25444, (.ldr 8), 80⟩
def vmProc25444 : Proc Arg := ⟨3, source25444, (.ref 8), 80⟩
theorem checked25444 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native25444 (.ldr 8) =
      (vm calls (.ref 8) source25444 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native25444 (.ldr 8)
    source25444 (.ref 8) rfl rfl
#print axioms checked25444

def native25616 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 0 []), .pair .lt (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 32767⟩]), .pair .wadd (.ldr 0) (.wide 1 []), .sel (.ldr 2) (.ldr 3) (.wide 0 []), .sel (.ldr 1) (.ldr 4) (.wide 0 [])]
def source25616 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 0), .pair .lt (.ref 0) (.imm 9223372036854775807), .pair .wadd (.ref 0) (.imm 1), .sel (.ref 2) (.ref 3) (.imm 0), .sel (.ref 1) (.ref 4) (.imm 0)]
def machineProc25616 : Proc Load := ⟨1, native25616, (.ldr 5), 64⟩
def vmProc25616 : Proc Arg := ⟨1, source25616, (.ref 5), 64⟩
theorem checked25616 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native25616 (.ldr 5) =
      (vm calls (.ref 5) source25616 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native25616 (.ldr 5)
    source25616 (.ref 5) rfl rfl
#print axioms checked25616

def native25760 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 1) (.ldr 2), .pair .ge (.ldr 3) (.wide 0 []), .pair .le (.ldr 3) (.wide 0 [⟨1, 94⟩]), .pair .bit_and (.ldr 3) (.wide 7 []), .pair .eq (.ldr 8) (.wide 0 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 7) (.ldr 10) (.wide 0 []), .sel (.ldr 6) (.ldr 11) (.wide 0 []), .sel (.ldr 5) (.ldr 12) (.wide 0 []), .sel (.ldr 4) (.ldr 13) (.wide 0 [])]
def source25760 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 1) (.ref 2), .pair .ge (.ref 3) (.imm 0), .pair .le (.ref 3) (.imm 6160384), .pair .bit_and (.ref 3) (.imm 7), .pair .eq (.ref 8) (.imm 0), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 7) (.ref 10) (.imm 0), .sel (.ref 6) (.ref 11) (.imm 0), .sel (.ref 5) (.ref 12) (.imm 0), .sel (.ref 4) (.ref 13) (.imm 0)]
def machineProc25760 : Proc Load := ⟨4, native25760, (.ldr 14), 128⟩
def vmProc25760 : Proc Arg := ⟨4, source25760, (.ref 14), 128⟩
theorem checked25760 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native25760 (.ldr 14) =
      (vm calls (.ref 14) source25760 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native25760 (.ldr 14)
    source25760 (.ref 14) rfl rfl
#print axioms checked25760

def native26040 : List (Row Load) := [.pair .ge (.ldr 3) (.wide 0 []), .pair .le (.ldr 3) (.wide 0 [⟨1, 94⟩]), .pair .bit_and (.ldr 3) (.wide 7 []), .pair .eq (.ldr 6) (.wide 0 []), .sel (.ldr 5) (.ldr 7) (.wide 0 []), .sel (.ldr 4) (.ldr 8) (.wide 0 []), .pair .ge (.ldr 0) (.wide 0 []), .pair .le (.ldr 0) (.ldr 3), .pair .bit_and (.ldr 0) (.wide 7 []), .pair .eq (.ldr 12) (.wide 0 []), .sel (.ldr 11) (.ldr 13) (.wide 0 []), .sel (.ldr 10) (.ldr 14) (.wide 0 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.ldr 2), .sel (.ldr 16) (.ldr 17) (.wide 0 []), .pair .wsub (.ldr 3) (.ldr 0), .pair .le (.ldr 1) (.ldr 19), .sel (.ldr 20) (.wide 1 []) (.wide 0 []), .sel (.ldr 18) (.ldr 21) (.wide 0 []), .sel (.ldr 15) (.ldr 22) (.wide 0 []), .sel (.ldr 9) (.ldr 23) (.wide 0 [])]
def source26040 : List (Row Arg) := [.pair .ge (.ref 3) (.imm 0), .pair .le (.ref 3) (.imm 6160384), .pair .bit_and (.ref 3) (.imm 7), .pair .eq (.ref 6) (.imm 0), .sel (.ref 5) (.ref 7) (.imm 0), .sel (.ref 4) (.ref 8) (.imm 0), .pair .ge (.ref 0) (.imm 0), .pair .le (.ref 0) (.ref 3), .pair .bit_and (.ref 0) (.imm 7), .pair .eq (.ref 12) (.imm 0), .sel (.ref 11) (.ref 13) (.imm 0), .sel (.ref 10) (.ref 14) (.imm 0), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.ref 2), .sel (.ref 16) (.ref 17) (.imm 0), .pair .wsub (.ref 3) (.ref 0), .pair .le (.ref 1) (.ref 19), .sel (.ref 20) (.imm 1) (.imm 0), .sel (.ref 18) (.ref 21) (.imm 0), .sel (.ref 15) (.ref 22) (.imm 0), .sel (.ref 9) (.ref 23) (.imm 0)]
def machineProc26040 : Proc Load := ⟨4, native26040, (.ldr 24), 208⟩
def vmProc26040 : Proc Arg := ⟨4, source26040, (.ref 24), 208⟩
theorem checked26040 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native26040 (.ldr 24) =
      (vm calls (.ref 24) source26040 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native26040 (.ldr 24)
    source26040 (.ref 24) rfl rfl
#print axioms checked26040

def native26528 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 3) (.wide 0 []), .pair .wadd (.ldr 0) (.ldr 1), .pair .le (.ldr 6) (.ldr 2), .pair .wadd (.ldr 2) (.ldr 3), .pair .le (.ldr 8) (.ldr 0), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 7) (.wide 1 []) (.ldr 10), .sel (.ldr 5) (.wide 1 []) (.ldr 11), .sel (.ldr 4) (.wide 1 []) (.ldr 12)]
def source26528 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 3) (.imm 0), .pair .wadd (.ref 0) (.ref 1), .pair .le (.ref 6) (.ref 2), .pair .wadd (.ref 2) (.ref 3), .pair .le (.ref 8) (.ref 0), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 7) (.imm 1) (.ref 10), .sel (.ref 5) (.imm 1) (.ref 11), .sel (.ref 4) (.imm 1) (.ref 12)]
def machineProc26528 : Proc Load := ⟨4, native26528, (.ldr 13), 128⟩
def vmProc26528 : Proc Arg := ⟨4, source26528, (.ref 13), 128⟩
theorem checked26528 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native26528 (.ldr 13) =
      (vm calls (.ref 13) source26528 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native26528 (.ldr 13)
    source26528 (.ref 13) rfl rfl
#print axioms checked26528

def native26776 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 15 []), .pair .ge (.ldr 2) (.wide 2 []), .pair .le (.ldr 2) (.wide 124 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.ldr 10) (.wide 0 []), .sel (.ldr 7) (.ldr 11) (.wide 0 []), .sel (.ldr 6) (.ldr 12) (.wide 0 []), .sel (.ldr 5) (.ldr 13) (.wide 0 []), .sel (.ldr 4) (.ldr 14) (.wide 0 [])]
def source26776 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 15), .pair .ge (.ref 2) (.imm 2), .pair .le (.ref 2) (.imm 124), .pair .eq (.ref 3) (.imm 1), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.ref 10) (.imm 0), .sel (.ref 7) (.ref 11) (.imm 0), .sel (.ref 6) (.ref 12) (.imm 0), .sel (.ref 5) (.ref 13) (.imm 0), .sel (.ref 4) (.ref 14) (.imm 0)]
def machineProc26776 : Proc Load := ⟨4, native26776, (.ldr 15), 144⟩
def vmProc26776 : Proc Arg := ⟨4, source26776, (.ref 15), 144⟩
theorem checked26776 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native26776 (.ldr 15) =
      (vm calls (.ref 15) source26776 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native26776 (.ldr 15)
    source26776 (.ref 15) rfl rfl
#print axioms checked26776

def native27080 : List (Row Load) := [.pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 16 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .eq (.ldr 8) (.wide 1 []), .pair .ge (.ldr 5) (.wide 1 []), .pair .le (.ldr 5) (.wide 64 []), .pair .ge (.ldr 2) (.wide 1 []), .pair .le (.ldr 2) (.ldr 3), .sel (.ldr 13) (.wide 1 []) (.wide 0 []), .sel (.ldr 12) (.ldr 14) (.wide 0 []), .sel (.ldr 11) (.ldr 15) (.wide 0 []), .sel (.ldr 10) (.ldr 16) (.wide 0 []), .sel (.ldr 9) (.ldr 17) (.wide 0 []), .sel (.ldr 6) (.ldr 18) (.wide 0 [])]
def source27080 : List (Row Arg) := [.pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .eq (.ref 0) (.imm 1), .pair .ushr (.ref 1) (.imm 16), .pair .bit_and (.ref 7) (.imm 1), .pair .eq (.ref 8) (.imm 1), .pair .ge (.ref 5) (.imm 1), .pair .le (.ref 5) (.imm 64), .pair .ge (.ref 2) (.imm 1), .pair .le (.ref 2) (.ref 3), .sel (.ref 13) (.imm 1) (.imm 0), .sel (.ref 12) (.ref 14) (.imm 0), .sel (.ref 11) (.ref 15) (.imm 0), .sel (.ref 10) (.ref 16) (.imm 0), .sel (.ref 9) (.ref 17) (.imm 0), .sel (.ref 6) (.ref 18) (.imm 0)]
def machineProc27080 : Proc Load := ⟨4, native27080, (.ldr 19), 176⟩
def vmProc27080 : Proc Arg := ⟨4, source27080, (.ref 19), 176⟩
theorem checked27080 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native27080 (.ldr 19) =
      (vm calls (.ref 19) source27080 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native27080 (.ldr 19)
    source27080 (.ref 19) rfl rfl
#print axioms checked27080

def native27448 : List (Row Load) := [.pair .ushr (.ldr 2) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .ge (.ldr 1) (.wide 1 []), .pair .le (.ldr 1) (.wide 8 []), .pair .ushr (.ldr 2) (.wide 16 []), .pair .bit_and (.ldr 9) (.wide 3 []), .pair .eq (.ldr 10) (.wide 3 []), .pair .ge (.ldr 5) (.wide 6 []), .pair .le (.ldr 5) (.wide 63 []), .pair .ushr (.ldr 3) (.wide 0 []), .pair .bit_and (.ldr 14) (.wide 65535 [⟨1, 65535⟩]), .pair .le (.ldr 15) (.wide 63 []), .pair .ushr (.ldr 3) (.wide 32 []), .pair .bit_and (.ldr 17) (.wide 65535 [⟨1, 65535⟩]), .pair .le (.ldr 18) (.wide 255 []), .sel (.ldr 19) (.wide 1 []) (.wide 0 []), .sel (.ldr 16) (.ldr 20) (.wide 0 []), .sel (.ldr 13) (.ldr 21) (.wide 0 []), .sel (.ldr 12) (.ldr 22) (.wide 0 []), .sel (.ldr 11) (.ldr 23) (.wide 0 []), .sel (.ldr 8) (.ldr 24) (.wide 0 []), .sel (.ldr 7) (.ldr 25) (.wide 0 []), .sel (.ldr 6) (.ldr 26) (.wide 0 [])]
def source27448 : List (Row Arg) := [.pair .ushr (.ref 2) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .eq (.ref 0) (.imm 1), .pair .ge (.ref 1) (.imm 1), .pair .le (.ref 1) (.imm 8), .pair .ushr (.ref 2) (.imm 16), .pair .bit_and (.ref 9) (.imm 3), .pair .eq (.ref 10) (.imm 3), .pair .ge (.ref 5) (.imm 6), .pair .le (.ref 5) (.imm 63), .pair .ushr (.ref 3) (.imm 0), .pair .bit_and (.ref 14) (.imm 4294967295), .pair .le (.ref 15) (.imm 63), .pair .ushr (.ref 3) (.imm 32), .pair .bit_and (.ref 17) (.imm 4294967295), .pair .le (.ref 18) (.imm 255), .sel (.ref 19) (.imm 1) (.imm 0), .sel (.ref 16) (.ref 20) (.imm 0), .sel (.ref 13) (.ref 21) (.imm 0), .sel (.ref 12) (.ref 22) (.imm 0), .sel (.ref 11) (.ref 23) (.imm 0), .sel (.ref 8) (.ref 24) (.imm 0), .sel (.ref 7) (.ref 25) (.imm 0), .sel (.ref 6) (.ref 26) (.imm 0)]
def machineProc27448 : Proc Load := ⟨4, native27448, (.ldr 27), 240⟩
def vmProc27448 : Proc Arg := ⟨4, source27448, (.ref 27), 240⟩
theorem checked27448 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native27448 (.ldr 27) =
      (vm calls (.ref 27) source27448 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native27448 (.ldr 27)
    source27448 (.ref 27) rfl rfl
#print axioms checked27448

def native27976 : List (Row Load) := [.pair .le (.ldr 0) (.ldr 1), .pair .wsub (.ldr 0) (.wide 1 []), .pair .wsub (.ldr 3) (.ldr 1), .pair .bit_and (.ldr 4) (.wide 63 []), .pair .wsub (.ldr 0) (.ldr 5), .sel (.ldr 2) (.wide 0 []) (.ldr 6)]
def source27976 : List (Row Arg) := [.pair .le (.ref 0) (.ref 1), .pair .wsub (.ref 0) (.imm 1), .pair .wsub (.ref 3) (.ref 1), .pair .bit_and (.ref 4) (.imm 63), .pair .wsub (.ref 0) (.ref 5), .sel (.ref 2) (.imm 0) (.ref 6)]
def machineProc27976 : Proc Load := ⟨2, native27976, (.ldr 7), 80⟩
def vmProc27976 : Proc Arg := ⟨2, source27976, (.ref 7), 80⟩
theorem checked27976 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native27976 (.ldr 7) =
      (vm calls (.ref 7) source27976 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native27976 (.ldr 7)
    source27976 (.ref 7) rfl rfl
#print axioms checked27976

def native28116 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 4 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 6 []), .pair .eq (.ldr 0) (.wide 2 []), .sel (.ldr 5) (.wide 2 []) (.wide 1 []), .sel (.ldr 4) (.wide 3 []) (.ldr 6), .sel (.ldr 3) (.wide 4 []) (.ldr 7), .sel (.ldr 2) (.wide 5 []) (.ldr 8), .sel (.ldr 1) (.wide 6 []) (.ldr 9)]
def source28116 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 4), .pair .eq (.ref 0) (.imm 3), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 6), .pair .eq (.ref 0) (.imm 2), .sel (.ref 5) (.imm 2) (.imm 1), .sel (.ref 4) (.imm 3) (.ref 6), .sel (.ref 3) (.imm 4) (.ref 7), .sel (.ref 2) (.imm 5) (.ref 8), .sel (.ref 1) (.imm 6) (.ref 9)]
def machineProc28116 : Proc Load := ⟨1, native28116, (.ldr 10), 96⟩
def vmProc28116 : Proc Arg := ⟨1, source28116, (.ref 10), 96⟩
theorem checked28116 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native28116 (.ldr 10) =
      (vm calls (.ref 10) source28116 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native28116 (.ldr 10)
    source28116 (.ref 10) rfl rfl
#print axioms checked28116

def native28364 : List (Row Load) := [.call 28116 [(.ldr 0)], .call 28116 [(.ldr 1)], .pair .ge (.ldr 2) (.ldr 3), .sel (.ldr 4) (.ldr 0) (.ldr 1), .pair .eq (.ldr 5) (.wide 7 []), .sel (.ldr 6) (.wide 2 []) (.ldr 5)]
def source28364 : List (Row Arg) := [.call 28116 [(.ref 0)], .call 28116 [(.ref 1)], .pair .ge (.ref 2) (.ref 3), .sel (.ref 4) (.ref 0) (.ref 1), .pair .eq (.ref 5) (.imm 7), .sel (.ref 6) (.imm 2) (.ref 5)]
def machineProc28364 : Proc Load := ⟨2, native28364, (.ldr 7), 80⟩
def vmProc28364 : Proc Arg := ⟨2, source28364, (.ref 7), 80⟩
theorem checked28364 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native28364 (.ldr 7) =
      (vm calls (.ref 7) source28364 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native28364 (.ldr 7)
    source28364 (.ref 7) rfl rfl
#print axioms checked28364

def native28516 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .gt (.ldr 2) (.ldr 0), .sel (.ldr 6) (.wide 2 []) (.wide 1 []), .sel (.ldr 5) (.ldr 7) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 9) (.wide 2 []) (.wide 0 []), .sel (.ldr 4) (.ldr 8) (.ldr 10)]
def source28516 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 3) (.imm 1), .pair .gt (.ref 2) (.ref 0), .sel (.ref 6) (.imm 2) (.imm 1), .sel (.ref 5) (.ref 7) (.imm 1), .pair .eq (.ref 3) (.imm 1), .sel (.ref 9) (.imm 2) (.imm 0), .sel (.ref 4) (.ref 8) (.ref 10)]
def machineProc28516 : Proc Load := ⟨4, native28516, (.ldr 11), 112⟩
def vmProc28516 : Proc Arg := ⟨4, source28516, (.ref 11), 112⟩
theorem checked28516 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native28516 (.ldr 11) =
      (vm calls (.ref 11) source28516 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native28516 (.ldr 11)
    source28516 (.ref 11) rfl rfl
#print axioms checked28516

def native28732 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 2) (.wide 0 []), .sel (.ldr 5) (.wide 0 []) (.wide 1538 []), .pair .eq (.ldr 1) (.wide 2 []), .pair .eq (.ldr 0) (.wide 1 []), .sel (.ldr 8) (.wide 1 []) (.wide 2 []), .sel (.ldr 7) (.ldr 9) (.wide 1538 []), .sel (.ldr 4) (.ldr 6) (.ldr 10), .sel (.ldr 3) (.wide 0 []) (.ldr 11)]
def source28732 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 2) (.imm 0), .sel (.ref 5) (.imm 0) (.imm 1538), .pair .eq (.ref 1) (.imm 2), .pair .eq (.ref 0) (.imm 1), .sel (.ref 8) (.imm 1) (.imm 2), .sel (.ref 7) (.ref 9) (.imm 1538), .sel (.ref 4) (.ref 6) (.ref 10), .sel (.ref 3) (.imm 0) (.ref 11)]
def machineProc28732 : Proc Load := ⟨3, native28732, (.ldr 12), 112⟩
def vmProc28732 : Proc Arg := ⟨3, source28732, (.ref 12), 112⟩
theorem checked28732 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native28732 (.ldr 12) =
      (vm calls (.ref 12) source28732 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native28732 (.ldr 12)
    source28732 (.ref 12) rfl rfl
#print axioms checked28732

def native28988 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 1) (.wide 65535 []), .pair .wadd (.ldr 2) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 48 []), .pair .bit_and (.ldr 4) (.wide 15 []), .pair .eq (.ldr 5) (.wide 0 []), .pair .lt (.ldr 3) (.wide 2 []), .pair .lt (.ldr 3) (.wide 16 []), .sel (.ldr 8) (.ldr 3) (.wide 16 []), .sel (.ldr 7) (.wide 0 []) (.ldr 9), .sel (.ldr 6) (.ldr 10) (.wide 0 [])]
def source28988 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 1) (.imm 65535), .pair .wadd (.ref 2) (.imm 1), .pair .ushr (.ref 0) (.imm 48), .pair .bit_and (.ref 4) (.imm 15), .pair .eq (.ref 5) (.imm 0), .pair .lt (.ref 3) (.imm 2), .pair .lt (.ref 3) (.imm 16), .sel (.ref 8) (.ref 3) (.imm 16), .sel (.ref 7) (.imm 0) (.ref 9), .sel (.ref 6) (.ref 10) (.imm 0)]
def machineProc28988 : Proc Load := ⟨1, native28988, (.ldr 11), 112⟩
def vmProc28988 : Proc Arg := ⟨1, source28988, (.ref 11), 112⟩
theorem checked28988 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native28988 (.ldr 11) =
      (vm calls (.ref 11) source28988 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native28988 (.ldr 11)
    source28988 (.ref 11) rfl rfl
#print axioms checked28988

def native29228 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 15 []), .pair .shl (.wide 4 []) (.ldr 3), .pair .wmul (.wide 3 []) (.ldr 4), .pair .wadd (.ldr 5) (.wide 4 []), .pair .wadd (.wide 4096 []) (.ldr 6), .pair .le (.ldr 7) (.ldr 1), .pair .le (.ldr 7) (.ldr 2), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.ldr 10) (.wide 0 [])]
def source29228 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 15), .pair .shl (.imm 4) (.ref 3), .pair .wmul (.imm 3) (.ref 4), .pair .wadd (.ref 5) (.imm 4), .pair .wadd (.imm 4096) (.ref 6), .pair .le (.ref 7) (.ref 1), .pair .le (.ref 7) (.ref 2), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.ref 10) (.imm 0)]
def machineProc29228 : Proc Load := ⟨3, native29228, (.ldr 11), 112⟩
def vmProc29228 : Proc Arg := ⟨3, source29228, (.ref 11), 112⟩
theorem checked29228 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native29228 (.ldr 11) =
      (vm calls (.ref 11) source29228 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native29228 (.ldr 11)
    source29228 (.ref 11) rfl rfl
#print axioms checked29228

def native29432 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .eq (.ldr 5) (.ldr 1), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 7) (.wide 65535 []), .pair .eq (.ldr 8) (.ldr 2), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 10) (.wide 65535 []), .pair .lt (.ldr 11) (.ldr 3), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 9) (.ldr 13) (.wide 0 []), .sel (.ldr 6) (.ldr 14) (.wide 0 [])]
def source29432 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 4) (.imm 65535), .pair .eq (.ref 5) (.ref 1), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 7) (.imm 65535), .pair .eq (.ref 8) (.ref 2), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 10) (.imm 65535), .pair .lt (.ref 11) (.ref 3), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 9) (.ref 13) (.imm 0), .sel (.ref 6) (.ref 14) (.imm 0)]
def machineProc29432 : Proc Load := ⟨4, native29432, (.ldr 15), 144⟩
def vmProc29432 : Proc Arg := ⟨4, source29432, (.ref 15), 144⟩
theorem checked29432 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native29432 (.ldr 15) =
      (vm calls (.ref 15) source29432 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native29432 (.ldr 15)
    source29432 (.ref 15) rfl rfl
#print axioms checked29432

def native29700 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 1 []), .pair .ge (.ldr 0) (.wide 0 [⟨1, 2⟩]), .pair .le (.ldr 0) (.wide 65528 [⟨1, 5⟩]), .pair .bit_and (.ldr 0) (.wide 7 []), .pair .eq (.ldr 5) (.wide 0 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 4) (.ldr 7) (.wide 0 []), .sel (.ldr 3) (.ldr 8) (.wide 0 []), .sel (.ldr 2) (.ldr 9) (.wide 0 [])]
def source29700 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 1), .pair .ge (.ref 0) (.imm 131072), .pair .le (.ref 0) (.imm 393208), .pair .bit_and (.ref 0) (.imm 7), .pair .eq (.ref 5) (.imm 0), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 4) (.ref 7) (.imm 0), .sel (.ref 3) (.ref 8) (.imm 0), .sel (.ref 2) (.ref 9) (.imm 0)]
def machineProc29700 : Proc Load := ⟨2, native29700, (.ldr 10), 96⟩
def vmProc29700 : Proc Arg := ⟨2, source29700, (.ref 10), 96⟩
theorem checked29700 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native29700 (.ldr 10) =
      (vm calls (.ref 10) source29700 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native29700 (.ldr 10)
    source29700 (.ref 10) rfl rfl
#print axioms checked29700

def native29932 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 7) (.wide 0 [⟨1, 1⟩]), .pair .ge (.ldr 5) (.wide 92 []), .pair .le (.ldr 5) (.wide 512 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 2 []), .pair .eq (.ldr 3) (.wide 128 [⟨2, 128⟩]), .sel (.ldr 13) (.wide 1 []) (.wide 0 []), .sel (.ldr 12) (.ldr 14) (.wide 0 []), .sel (.ldr 11) (.ldr 15) (.wide 0 []), .sel (.ldr 10) (.ldr 16) (.wide 0 []), .sel (.ldr 9) (.ldr 17) (.wide 0 []), .sel (.ldr 8) (.ldr 18) (.wide 0 [])]
def source29932 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 4) (.imm 4294967295), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 6) (.imm 4294967295), .pair .eq (.ref 7) (.imm 65536), .pair .ge (.ref 5) (.imm 92), .pair .le (.ref 5) (.imm 512), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 2), .pair .eq (.ref 3) (.imm 549755814016), .sel (.ref 13) (.imm 1) (.imm 0), .sel (.ref 12) (.ref 14) (.imm 0), .sel (.ref 11) (.ref 15) (.imm 0), .sel (.ref 10) (.ref 16) (.imm 0), .sel (.ref 9) (.ref 17) (.imm 0), .sel (.ref 8) (.ref 18) (.imm 0)]
def machineProc29932 : Proc Load := ⟨4, native29932, (.ldr 19), 176⟩
def vmProc29932 : Proc Arg := ⟨4, source29932, (.ref 19), 176⟩
theorem checked29932 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native29932 (.ldr 19) =
      (vm calls (.ref 19) source29932 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native29932 (.ldr 19)
    source29932 (.ref 19) rfl rfl
#print axioms checked29932

def native30316 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 34 []), .pair .le (.ldr 0) (.wide 0 [⟨1, 2⟩]), .pair .ge (.ldr 1) (.wide 65535 [⟨1, 5⟩]), .pair .lt (.ldr 1) (.ldr 2), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 5) (.ldr 7) (.wide 0 []), .sel (.ldr 4) (.ldr 8) (.wide 0 []), .sel (.ldr 3) (.ldr 9) (.wide 0 [])]
def source30316 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 34), .pair .le (.ref 0) (.imm 131072), .pair .ge (.ref 1) (.imm 393215), .pair .lt (.ref 1) (.ref 2), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 5) (.ref 7) (.imm 0), .sel (.ref 4) (.ref 8) (.imm 0), .sel (.ref 3) (.ref 9) (.imm 0)]
def machineProc30316 : Proc Load := ⟨3, native30316, (.ldr 10), 96⟩
def vmProc30316 : Proc Arg := ⟨3, source30316, (.ref 10), 96⟩
theorem checked30316 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native30316 (.ldr 10) =
      (vm calls (.ref 10) source30316 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native30316 (.ldr 10)
    source30316 (.ref 10) rfl rfl
#print axioms checked30316

def native30536 : List (Row Load) := [.pair .le (.ldr 0) (.ldr 1), .pair .lt (.ldr 1) (.wide 0 [⟨1, 2⟩]), .pair .ge (.ldr 0) (.wide 0 [⟨1, 6⟩]), .sel (.ldr 4) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.wide 1 []) (.ldr 5), .sel (.ldr 2) (.ldr 6) (.wide 0 [])]
def source30536 : List (Row Arg) := [.pair .le (.ref 0) (.ref 1), .pair .lt (.ref 1) (.imm 131072), .pair .ge (.ref 0) (.imm 393216), .sel (.ref 4) (.imm 1) (.imm 0), .sel (.ref 3) (.imm 1) (.ref 5), .sel (.ref 2) (.ref 6) (.imm 0)]
def machineProc30536 : Proc Load := ⟨2, native30536, (.ldr 7), 80⟩
def vmProc30536 : Proc Arg := ⟨2, source30536, (.ref 7), 80⟩
theorem checked30536 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native30536 (.ldr 7) =
      (vm calls (.ref 7) source30536 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native30536 (.ldr 7)
    source30536 (.ref 7) rfl rfl
#print axioms checked30536

def native30708 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 255 []), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .eq (.ldr 3) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 1 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .eq (.ldr 6) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 2 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .eq (.ldr 9) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 3 []), .pair .bit_and (.ldr 11) (.wide 1 []), .pair .eq (.ldr 12) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 4 []), .pair .bit_and (.ldr 14) (.wide 1 []), .pair .eq (.ldr 15) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 5 []), .pair .bit_and (.ldr 17) (.wide 1 []), .pair .eq (.ldr 18) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 6 []), .pair .bit_and (.ldr 20) (.wide 1 []), .pair .eq (.ldr 21) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 7 []), .pair .bit_and (.ldr 23) (.wide 1 []), .pair .eq (.ldr 24) (.wide 0 []), .sel (.ldr 25) (.wide 7 []) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .sel (.ldr 22) (.wide 6 []) (.ldr 26), .sel (.ldr 19) (.wide 5 []) (.ldr 27), .sel (.ldr 16) (.wide 4 []) (.ldr 28), .sel (.ldr 13) (.wide 3 []) (.ldr 29), .sel (.ldr 10) (.wide 2 []) (.ldr 30), .sel (.ldr 7) (.wide 1 []) (.ldr 31), .sel (.ldr 4) (.wide 0 []) (.ldr 32)]
def source30708 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 255), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 2) (.imm 1), .pair .eq (.ref 3) (.imm 0), .pair .ushr (.ref 1) (.imm 1), .pair .bit_and (.ref 5) (.imm 1), .pair .eq (.ref 6) (.imm 0), .pair .ushr (.ref 1) (.imm 2), .pair .bit_and (.ref 8) (.imm 1), .pair .eq (.ref 9) (.imm 0), .pair .ushr (.ref 1) (.imm 3), .pair .bit_and (.ref 11) (.imm 1), .pair .eq (.ref 12) (.imm 0), .pair .ushr (.ref 1) (.imm 4), .pair .bit_and (.ref 14) (.imm 1), .pair .eq (.ref 15) (.imm 0), .pair .ushr (.ref 1) (.imm 5), .pair .bit_and (.ref 17) (.imm 1), .pair .eq (.ref 18) (.imm 0), .pair .ushr (.ref 1) (.imm 6), .pair .bit_and (.ref 20) (.imm 1), .pair .eq (.ref 21) (.imm 0), .pair .ushr (.ref 1) (.imm 7), .pair .bit_and (.ref 23) (.imm 1), .pair .eq (.ref 24) (.imm 0), .sel (.ref 25) (.imm 7) (.imm 18446744073709551615), .sel (.ref 22) (.imm 6) (.ref 26), .sel (.ref 19) (.imm 5) (.ref 27), .sel (.ref 16) (.imm 4) (.ref 28), .sel (.ref 13) (.imm 3) (.ref 29), .sel (.ref 10) (.imm 2) (.ref 30), .sel (.ref 7) (.imm 1) (.ref 31), .sel (.ref 4) (.imm 0) (.ref 32)]
def machineProc30708 : Proc Load := ⟨1, native30708, (.ldr 33), 288⟩
def vmProc30708 : Proc Arg := ⟨1, source30708, (.ref 33), 288⟩
theorem checked30708 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 288 native30708 (.ldr 33) =
      (vm calls (.ref 33) source30708 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 288 native30708 (.ldr 33)
    source30708 (.ref 33) rfl rfl
#print axioms checked30708

def native31372 : List (Row Load) := [.pair .lt (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .gt (.ldr 1) (.wide 7 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .shl (.wide 1 []) (.ldr 1), .pair .bit_or (.ldr 6) (.ldr 7), .sel (.ldr 4) (.ldr 5) (.ldr 8), .sel (.ldr 2) (.ldr 3) (.ldr 9)]
def source31372 : List (Row Arg) := [.pair .lt (.ref 1) (.imm 0), .pair .bit_and (.ref 0) (.imm 255), .pair .gt (.ref 1) (.imm 7), .pair .bit_and (.ref 0) (.imm 255), .pair .bit_and (.ref 0) (.imm 255), .pair .shl (.imm 1) (.ref 1), .pair .bit_or (.ref 6) (.ref 7), .sel (.ref 4) (.ref 5) (.ref 8), .sel (.ref 2) (.ref 3) (.ref 9)]
def machineProc31372 : Proc Load := ⟨2, native31372, (.ldr 10), 96⟩
def vmProc31372 : Proc Arg := ⟨2, source31372, (.ref 10), 96⟩
theorem checked31372 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native31372 (.ldr 10) =
      (vm calls (.ref 10) source31372 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native31372 (.ldr 10)
    source31372 (.ref 10) rfl rfl
#print axioms checked31372

def native31572 : List (Row Load) := [.pair .lt (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .gt (.ldr 1) (.wide 7 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .shl (.wide 1 []) (.ldr 1), .pair .bit_xor (.wide 255 []) (.ldr 7), .pair .bit_and (.ldr 6) (.ldr 8), .sel (.ldr 4) (.ldr 5) (.ldr 9), .sel (.ldr 2) (.ldr 3) (.ldr 10)]
def source31572 : List (Row Arg) := [.pair .lt (.ref 1) (.imm 0), .pair .bit_and (.ref 0) (.imm 255), .pair .gt (.ref 1) (.imm 7), .pair .bit_and (.ref 0) (.imm 255), .pair .bit_and (.ref 0) (.imm 255), .pair .shl (.imm 1) (.ref 1), .pair .bit_xor (.imm 255) (.ref 7), .pair .bit_and (.ref 6) (.ref 8), .sel (.ref 4) (.ref 5) (.ref 9), .sel (.ref 2) (.ref 3) (.ref 10)]
def machineProc31572 : Proc Load := ⟨2, native31572, (.ldr 11), 112⟩
def vmProc31572 : Proc Arg := ⟨2, source31572, (.ref 11), 112⟩
theorem checked31572 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native31572 (.ldr 11) =
      (vm calls (.ref 11) source31572 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native31572 (.ldr 11)
    source31572 (.ref 11) rfl rfl
#print axioms checked31572

def native31788 : List (Row Load) := [.pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 7 []), .sel (.ldr 3) (.ldr 4) (.wide 0 []), .pair .ushr (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 5) (.ldr 8) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 10) (.wide 1 []) (.wide 0 []), .sel (.ldr 9) (.ldr 11) (.wide 0 [])]
def source31788 : List (Row Arg) := [.pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 7), .sel (.ref 3) (.ref 4) (.imm 0), .pair .ushr (.ref 0) (.ref 1), .pair .bit_and (.ref 6) (.imm 1), .pair .eq (.ref 7) (.imm 1), .sel (.ref 5) (.ref 8) (.imm 0), .pair .eq (.ref 2) (.imm 1), .sel (.ref 10) (.imm 1) (.imm 0), .sel (.ref 9) (.ref 11) (.imm 0)]
def machineProc31788 : Proc Load := ⟨3, native31788, (.ldr 12), 112⟩
def vmProc31788 : Proc Arg := ⟨3, source31788, (.ref 12), 112⟩
theorem checked31788 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native31788 (.ldr 12) =
      (vm calls (.ref 12) source31788 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native31788 (.ldr 12)
    source31788 (.ref 12) rfl rfl
#print axioms checked31788

def native32032 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 5) (.ldr 7) (.wide 0 []), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 1) (.wide 0 []), .sel (.ldr 10) (.wide 1 []) (.wide 0 []), .sel (.ldr 9) (.ldr 11) (.wide 0 []), .sel (.ldr 4) (.ldr 8) (.ldr 12), .sel (.ldr 3) (.wide 1 []) (.ldr 13)]
def source32032 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 1), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 5) (.ref 7) (.imm 0), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 1) (.imm 0), .sel (.ref 10) (.imm 1) (.imm 0), .sel (.ref 9) (.ref 11) (.imm 0), .sel (.ref 4) (.ref 8) (.ref 12), .sel (.ref 3) (.imm 1) (.ref 13)]
def machineProc32032 : Proc Load := ⟨3, native32032, (.ldr 14), 128⟩
def vmProc32032 : Proc Arg := ⟨3, source32032, (.ref 14), 128⟩
theorem checked32032 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native32032 (.ldr 14) =
      (vm calls (.ref 14) source32032 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native32032 (.ldr 14)
    source32032 (.ref 14) rfl rfl
#print axioms checked32032

def native32332 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 17 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 18 []), .pair .bit_and (.ldr 10) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 26 []), .pair .bit_and (.ldr 12) (.wide 1 []), .pair .ge (.ldr 5) (.wide 1 []), .pair .le (.ldr 5) (.wide 64 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 15) (.ldr 16) (.wide 0 []), .sel (.ldr 14) (.ldr 17) (.wide 0 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 16384 []), .sel (.ldr 19) (.ldr 20) (.wide 0 []), .call 32032 [(.ldr 2), (.ldr 9), (.ldr 3)], .pair .eq (.ldr 22) (.wide 1 []), .pair .eq (.ldr 13) (.wide 1 []), .pair .eq (.ldr 9) (.wide 1 []), .pair .lt (.ldr 11) (.wide 64 []), .sel (.ldr 25) (.wide 1 []) (.ldr 26), .sel (.ldr 24) (.ldr 27) (.wide 0 []), .pair .eq (.ldr 9) (.wide 1 []), .sel (.ldr 29) (.wide 200 []) (.wide 201 []), .sel (.ldr 28) (.ldr 30) (.wide 507 []), .sel (.ldr 23) (.ldr 31) (.wide 409 []), .sel (.ldr 21) (.ldr 32) (.wide 413 []), .sel (.ldr 18) (.ldr 33) (.wide 400 [])]
def source32332 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 0) (.imm 17), .pair .bit_and (.ref 8) (.imm 1), .pair .ushr (.ref 0) (.imm 18), .pair .bit_and (.ref 10) (.imm 255), .pair .ushr (.ref 0) (.imm 26), .pair .bit_and (.ref 12) (.imm 1), .pair .ge (.ref 5) (.imm 1), .pair .le (.ref 5) (.imm 64), .pair .eq (.ref 7) (.imm 1), .sel (.ref 15) (.ref 16) (.imm 0), .sel (.ref 14) (.ref 17) (.imm 0), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 16384), .sel (.ref 19) (.ref 20) (.imm 0), .call 32032 [(.ref 2), (.ref 9), (.ref 3)], .pair .eq (.ref 22) (.imm 1), .pair .eq (.ref 13) (.imm 1), .pair .eq (.ref 9) (.imm 1), .pair .lt (.ref 11) (.imm 64), .sel (.ref 25) (.imm 1) (.ref 26), .sel (.ref 24) (.ref 27) (.imm 0), .pair .eq (.ref 9) (.imm 1), .sel (.ref 29) (.imm 200) (.imm 201), .sel (.ref 28) (.ref 30) (.imm 507), .sel (.ref 23) (.ref 31) (.imm 409), .sel (.ref 21) (.ref 32) (.imm 413), .sel (.ref 18) (.ref 33) (.imm 400)]
def machineProc32332 : Proc Load := ⟨4, native32332, (.ldr 34), 288⟩
def vmProc32332 : Proc Arg := ⟨4, source32332, (.ref 34), 288⟩
theorem checked32332 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 288 native32332 (.ldr 34) =
      (vm calls (.ref 34) source32332 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 288 native32332 (.ldr 34)
    source32332 (.ref 34) rfl rfl
#print axioms checked32332

def native32996 : List (Row Load) := [.pair .wadd (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 2) (.wide 0 []), .sel (.ldr 3) (.wide 1 []) (.ldr 2)]
def source32996 : List (Row Arg) := [.pair .wadd (.ref 0) (.imm 1), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .eq (.ref 2) (.imm 0), .sel (.ref 3) (.imm 1) (.ref 2)]
def machineProc32996 : Proc Load := ⟨1, native32996, (.ldr 4), 48⟩
def vmProc32996 : Proc Arg := ⟨1, source32996, (.ref 4), 48⟩
theorem checked32996 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native32996 (.ldr 4) =
      (vm calls (.ref 4) source32996 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native32996 (.ldr 4)
    source32996 (.ref 4) rfl rfl
#print axioms checked32996

def native33104 : List (Row Load) := [.pair .gt (.ldr 0) (.ldr 1), .sel (.ldr 2) (.ldr 0) (.ldr 1), .pair .ge (.ldr 3) (.wide 0 []), .pair .lt (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 3) (.wide 1 []), .sel (.ldr 5) (.ldr 6) (.wide 0 []), .sel (.ldr 4) (.ldr 7) (.wide 0 [])]
def source33104 : List (Row Arg) := [.pair .gt (.ref 0) (.ref 1), .sel (.ref 2) (.ref 0) (.ref 1), .pair .ge (.ref 3) (.imm 0), .pair .lt (.ref 3) (.imm 4294967295), .pair .wadd (.ref 3) (.imm 1), .sel (.ref 5) (.ref 6) (.imm 0), .sel (.ref 4) (.ref 7) (.imm 0)]
def machineProc33104 : Proc Load := ⟨2, native33104, (.ldr 8), 80⟩
def vmProc33104 : Proc Arg := ⟨2, source33104, (.ref 8), 80⟩
theorem checked33104 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native33104 (.ldr 8) =
      (vm calls (.ref 8) source33104 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native33104 (.ldr 8)
    source33104 (.ref 8) rfl rfl
#print axioms checked33104

def native33288 : List (Row Load) := [.pair .wadd (.ldr 0) (.wide 4096 []), .pair .gt (.ldr 2) (.ldr 1), .sel (.ldr 3) (.ldr 2) (.ldr 1)]
def source33288 : List (Row Arg) := [.pair .wadd (.ref 0) (.imm 4096), .pair .gt (.ref 2) (.ref 1), .sel (.ref 3) (.ref 2) (.ref 1)]
def machineProc33288 : Proc Load := ⟨2, native33288, (.ldr 4), 48⟩
def vmProc33288 : Proc Arg := ⟨2, source33288, (.ref 4), 48⟩
theorem checked33288 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native33288 (.ldr 4) =
      (vm calls (.ref 4) source33288 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native33288 (.ldr 4)
    source33288 (.ref 4) rfl rfl
#print axioms checked33288

def native33380 : List (Row Load) := [.pair .le (.ldr 0) (.ldr 1), .sel (.ldr 2) (.wide 1 []) (.wide 0 [])]
def source33380 : List (Row Arg) := [.pair .le (.ref 0) (.ref 1), .sel (.ref 2) (.imm 1) (.imm 0)]
def machineProc33380 : Proc Load := ⟨2, native33380, (.ldr 3), 48⟩
def vmProc33380 : Proc Arg := ⟨2, source33380, (.ref 3), 48⟩
theorem checked33380 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native33380 (.ldr 3) =
      (vm calls (.ref 3) source33380 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native33380 (.ldr 3)
    source33380 (.ref 3) rfl rfl
#print axioms checked33380

def native33456 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 31 []), .pair .ushr (.ldr 2) (.ldr 3), .pair .wsub (.wide 32 []) (.ldr 3), .pair .bit_and (.ldr 5) (.wide 31 []), .pair .shl (.ldr 2) (.ldr 6), .pair .bit_or (.ldr 4) (.ldr 7), .pair .bit_and (.ldr 8) (.wide 65535 [⟨1, 65535⟩])]
def source33456 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 31), .pair .ushr (.ref 2) (.ref 3), .pair .wsub (.imm 32) (.ref 3), .pair .bit_and (.ref 5) (.imm 31), .pair .shl (.ref 2) (.ref 6), .pair .bit_or (.ref 4) (.ref 7), .pair .bit_and (.ref 8) (.imm 4294967295)]
def machineProc33456 : Proc Load := ⟨2, native33456, (.ldr 9), 96⟩
def vmProc33456 : Proc Arg := ⟨2, source33456, (.ref 9), 96⟩
theorem checked33456 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native33456 (.ldr 9) =
      (vm calls (.ref 9) source33456 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native33456 (.ldr 9)
    source33456 (.ref 9) rfl rfl
#print axioms checked33456

def native33624 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .call 33456 [(.ldr 1), (.wide 7 [])], .call 33456 [(.ldr 1), (.wide 18 [])], .pair .bit_xor (.ldr 2) (.ldr 3), .pair .ushr (.ldr 1) (.wide 3 []), .pair .bit_xor (.ldr 4) (.ldr 5)]
def source33624 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .call 33456 [(.ref 1), (.imm 7)], .call 33456 [(.ref 1), (.imm 18)], .pair .bit_xor (.ref 2) (.ref 3), .pair .ushr (.ref 1) (.imm 3), .pair .bit_xor (.ref 4) (.ref 5)]
def machineProc33624 : Proc Load := ⟨1, native33624, (.ldr 6), 64⟩
def vmProc33624 : Proc Arg := ⟨1, source33624, (.ref 6), 64⟩
theorem checked33624 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native33624 (.ldr 6) =
      (vm calls (.ref 6) source33624 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native33624 (.ldr 6)
    source33624 (.ref 6) rfl rfl
#print axioms checked33624

def native33760 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .call 33456 [(.ldr 1), (.wide 17 [])], .call 33456 [(.ldr 1), (.wide 19 [])], .pair .bit_xor (.ldr 2) (.ldr 3), .pair .ushr (.ldr 1) (.wide 10 []), .pair .bit_xor (.ldr 4) (.ldr 5)]
def source33760 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .call 33456 [(.ref 1), (.imm 17)], .call 33456 [(.ref 1), (.imm 19)], .pair .bit_xor (.ref 2) (.ref 3), .pair .ushr (.ref 1) (.imm 10), .pair .bit_xor (.ref 4) (.ref 5)]
def machineProc33760 : Proc Load := ⟨1, native33760, (.ldr 6), 64⟩
def vmProc33760 : Proc Arg := ⟨1, source33760, (.ref 6), 64⟩
theorem checked33760 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native33760 (.ldr 6) =
      (vm calls (.ref 6) source33760 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native33760 (.ldr 6)
    source33760 (.ref 6) rfl rfl
#print axioms checked33760

def native33896 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .call 33624 [(.ldr 1)], .pair .wadd (.ldr 4) (.ldr 5), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .call 33760 [(.ldr 3)], .pair .wadd (.ldr 7) (.ldr 8), .pair .wadd (.ldr 6) (.ldr 9), .pair .bit_and (.ldr 10) (.wide 65535 [⟨1, 65535⟩])]
def source33896 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .call 33624 [(.ref 1)], .pair .wadd (.ref 4) (.ref 5), .pair .bit_and (.ref 2) (.imm 4294967295), .call 33760 [(.ref 3)], .pair .wadd (.ref 7) (.ref 8), .pair .wadd (.ref 6) (.ref 9), .pair .bit_and (.ref 10) (.imm 4294967295)]
def machineProc33896 : Proc Load := ⟨4, native33896, (.ldr 11), 112⟩
def vmProc33896 : Proc Arg := ⟨4, source33896, (.ref 11), 112⟩
theorem checked33896 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native33896 (.ldr 11) =
      (vm calls (.ref 11) source33896 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native33896 (.ldr 11)
    source33896 (.ref 11) rfl rfl
#print axioms checked33896

def native34076 : List (Row Load) := [.call 33456 [(.ldr 0), (.wide 2 [])], .call 33456 [(.ldr 0), (.wide 13 [])], .pair .bit_xor (.ldr 1) (.ldr 2), .call 33456 [(.ldr 0), (.wide 22 [])], .pair .bit_xor (.ldr 3) (.ldr 4)]
def source34076 : List (Row Arg) := [.call 33456 [(.ref 0), (.imm 2)], .call 33456 [(.ref 0), (.imm 13)], .pair .bit_xor (.ref 1) (.ref 2), .call 33456 [(.ref 0), (.imm 22)], .pair .bit_xor (.ref 3) (.ref 4)]
def machineProc34076 : Proc Load := ⟨1, native34076, (.ldr 5), 64⟩
def vmProc34076 : Proc Arg := ⟨1, source34076, (.ref 5), 64⟩
theorem checked34076 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native34076 (.ldr 5) =
      (vm calls (.ref 5) source34076 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native34076 (.ldr 5)
    source34076 (.ref 5) rfl rfl
#print axioms checked34076

def native34196 : List (Row Load) := [.call 33456 [(.ldr 0), (.wide 6 [])], .call 33456 [(.ldr 0), (.wide 11 [])], .pair .bit_xor (.ldr 1) (.ldr 2), .call 33456 [(.ldr 0), (.wide 25 [])], .pair .bit_xor (.ldr 3) (.ldr 4)]
def source34196 : List (Row Arg) := [.call 33456 [(.ref 0), (.imm 6)], .call 33456 [(.ref 0), (.imm 11)], .pair .bit_xor (.ref 1) (.ref 2), .call 33456 [(.ref 0), (.imm 25)], .pair .bit_xor (.ref 3) (.ref 4)]
def machineProc34196 : Proc Load := ⟨1, native34196, (.ldr 5), 64⟩
def vmProc34196 : Proc Arg := ⟨1, source34196, (.ref 5), 64⟩
theorem checked34196 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native34196 (.ldr 5) =
      (vm calls (.ref 5) source34196 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native34196 (.ldr 5)
    source34196 (.ref 5) rfl rfl
#print axioms checked34196

def native34316 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 3) (.ldr 4), .pair .bit_xor (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 7) (.ldr 5), .pair .bit_xor (.ldr 6) (.ldr 8), .pair .bit_and (.ldr 9) (.wide 65535 [⟨1, 65535⟩])]
def source34316 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .bit_and (.ref 3) (.ref 4), .pair .bit_xor (.ref 3) (.imm 4294967295), .pair .bit_and (.ref 7) (.ref 5), .pair .bit_xor (.ref 6) (.ref 8), .pair .bit_and (.ref 9) (.imm 4294967295)]
def machineProc34316 : Proc Load := ⟨3, native34316, (.ldr 10), 96⟩
def vmProc34316 : Proc Arg := ⟨3, source34316, (.ref 10), 96⟩
theorem checked34316 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native34316 (.ldr 10) =
      (vm calls (.ref 10) source34316 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native34316 (.ldr 10)
    source34316 (.ref 10) rfl rfl
#print axioms checked34316

def native34500 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 3) (.ldr 4), .pair .bit_and (.ldr 3) (.ldr 5), .pair .bit_xor (.ldr 6) (.ldr 7), .pair .bit_and (.ldr 4) (.ldr 5), .pair .bit_xor (.ldr 8) (.ldr 9), .pair .bit_and (.ldr 10) (.wide 65535 [⟨1, 65535⟩])]
def source34500 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .bit_and (.ref 3) (.ref 4), .pair .bit_and (.ref 3) (.ref 5), .pair .bit_xor (.ref 6) (.ref 7), .pair .bit_and (.ref 4) (.ref 5), .pair .bit_xor (.ref 8) (.ref 9), .pair .bit_and (.ref 10) (.imm 4294967295)]
def machineProc34500 : Proc Load := ⟨3, native34500, (.ldr 11), 112⟩
def vmProc34500 : Proc Arg := ⟨3, source34500, (.ref 11), 112⟩
theorem checked34500 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native34500 (.ldr 11) =
      (vm calls (.ref 11) source34500 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native34500 (.ldr 11)
    source34500 (.ref 11) rfl rfl
#print axioms checked34500

def native34696 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 5) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 32 []), .pair .bit_and (.ldr 7) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 9) (.wide 65535 [⟨1, 65535⟩]), .call 34196 [(.ldr 4)], .pair .wadd (.ldr 10) (.ldr 11), .call 34316 [(.ldr 4), (.ldr 6), (.ldr 8)], .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 13) (.ldr 14), .pair .wadd (.ldr 12) (.ldr 15), .pair .bit_and (.ldr 16) (.wide 65535 [⟨1, 65535⟩])]
def source34696 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 3) (.imm 4294967295), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 5) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 32), .pair .bit_and (.ref 7) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 9) (.imm 4294967295), .call 34196 [(.ref 4)], .pair .wadd (.ref 10) (.ref 11), .call 34316 [(.ref 4), (.ref 6), (.ref 8)], .pair .bit_and (.ref 2) (.imm 4294967295), .pair .wadd (.ref 13) (.ref 14), .pair .wadd (.ref 12) (.ref 15), .pair .bit_and (.ref 16) (.imm 4294967295)]
def machineProc34696 : Proc Load := ⟨3, native34696, (.ldr 17), 160⟩
def vmProc34696 : Proc Arg := ⟨3, source34696, (.ref 17), 160⟩
theorem checked34696 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native34696 (.ldr 17) =
      (vm calls (.ref 17) source34696 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native34696 (.ldr 17)
    source34696 (.ref 17) rfl rfl
#print axioms checked34696

def native35004 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .call 34076 [(.ldr 3)], .call 34500 [(.ldr 3), (.ldr 5), (.ldr 6)], .pair .wadd (.ldr 7) (.ldr 8), .pair .bit_and (.ldr 9) (.wide 65535 [⟨1, 65535⟩])]
def source35004 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 4294967295), .call 34076 [(.ref 3)], .call 34500 [(.ref 3), (.ref 5), (.ref 6)], .pair .wadd (.ref 7) (.ref 8), .pair .bit_and (.ref 9) (.imm 4294967295)]
def machineProc35004 : Proc Load := ⟨2, native35004, (.ldr 10), 96⟩
def vmProc35004 : Proc Arg := ⟨2, source35004, (.ref 10), 96⟩
theorem checked35004 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native35004 (.ldr 10) =
      (vm calls (.ref 10) source35004 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native35004 (.ldr 10)
    source35004 (.ref 10) rfl rfl
#print axioms checked35004

def native35204 : List (Row Load) := [.pair .bit_or (.ldr 0) (.ldr 1), .pair .bit_or (.ldr 2) (.ldr 3), .pair .bit_or (.ldr 4) (.ldr 5), .pair .eq (.ldr 6) (.wide 0 []), .sel (.ldr 7) (.wide 1 []) (.wide 0 [])]
def source35204 : List (Row Arg) := [.pair .bit_or (.ref 0) (.ref 1), .pair .bit_or (.ref 2) (.ref 3), .pair .bit_or (.ref 4) (.ref 5), .pair .eq (.ref 6) (.imm 0), .sel (.ref 7) (.imm 1) (.imm 0)]
def machineProc35204 : Proc Load := ⟨4, native35204, (.ldr 8), 80⟩
def vmProc35204 : Proc Arg := ⟨4, source35204, (.ref 8), 80⟩
theorem checked35204 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native35204 (.ldr 8) =
      (vm calls (.ref 8) source35204 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native35204 (.ldr 8)
    source35204 (.ref 8) rfl rfl
#print axioms checked35204

def native35336 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 31 []), .pair .shl (.ldr 2) (.ldr 3), .pair .wsub (.wide 32 []) (.ldr 3), .pair .bit_and (.ldr 5) (.wide 31 []), .pair .ushr (.ldr 2) (.ldr 6), .pair .bit_or (.ldr 4) (.ldr 7), .pair .bit_and (.ldr 8) (.wide 65535 [⟨1, 65535⟩])]
def source35336 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 31), .pair .shl (.ref 2) (.ref 3), .pair .wsub (.imm 32) (.ref 3), .pair .bit_and (.ref 5) (.imm 31), .pair .ushr (.ref 2) (.ref 6), .pair .bit_or (.ref 4) (.ref 7), .pair .bit_and (.ref 8) (.imm 4294967295)]
def machineProc35336 : Proc Load := ⟨2, native35336, (.ldr 9), 96⟩
def vmProc35336 : Proc Arg := ⟨2, source35336, (.ref 9), 96⟩
theorem checked35336 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native35336 (.ldr 9) =
      (vm calls (.ref 9) source35336 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native35336 (.ldr 9)
    source35336 (.ref 9) rfl rfl
#print axioms checked35336

def native35504 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 32 []), .pair .bit_and (.ldr 6) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 8) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 3) (.ldr 5), .pair .bit_and (.ldr 10) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 9) (.ldr 11), .call 35336 [(.ldr 12), (.wide 16 [])], .pair .wadd (.ldr 7) (.ldr 13), .pair .bit_and (.ldr 14) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 5) (.ldr 15), .call 35336 [(.ldr 16), (.wide 12 [])], .pair .wadd (.ldr 11) (.ldr 17), .pair .bit_and (.ldr 18) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 13) (.ldr 19), .call 35336 [(.ldr 20), (.wide 8 [])], .pair .wadd (.ldr 15) (.ldr 21), .pair .bit_and (.ldr 22) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 17) (.ldr 23), .call 35336 [(.ldr 24), (.wide 7 [])], .pair .shl (.ldr 19) (.wide 32 []), .pair .bit_or (.ldr 26) (.ldr 25)]
def source35504 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 32), .pair .bit_and (.ref 6) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 8) (.imm 4294967295), .pair .wadd (.ref 3) (.ref 5), .pair .bit_and (.ref 10) (.imm 4294967295), .pair .bit_xor (.ref 9) (.ref 11), .call 35336 [(.ref 12), (.imm 16)], .pair .wadd (.ref 7) (.ref 13), .pair .bit_and (.ref 14) (.imm 4294967295), .pair .bit_xor (.ref 5) (.ref 15), .call 35336 [(.ref 16), (.imm 12)], .pair .wadd (.ref 11) (.ref 17), .pair .bit_and (.ref 18) (.imm 4294967295), .pair .bit_xor (.ref 13) (.ref 19), .call 35336 [(.ref 20), (.imm 8)], .pair .wadd (.ref 15) (.ref 21), .pair .bit_and (.ref 22) (.imm 4294967295), .pair .bit_xor (.ref 17) (.ref 23), .call 35336 [(.ref 24), (.imm 7)], .pair .shl (.ref 19) (.imm 32), .pair .bit_or (.ref 26) (.ref 25)]
def machineProc35504 : Proc Load := ⟨2, native35504, (.ldr 27), 240⟩
def vmProc35504 : Proc Arg := ⟨2, source35504, (.ref 27), 240⟩
theorem checked35504 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native35504 (.ldr 27) =
      (vm calls (.ref 27) source35504 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native35504 (.ldr 27)
    source35504 (.ref 27) rfl rfl
#print axioms checked35504

def native36000 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 32 []), .pair .bit_and (.ldr 6) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 8) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 3) (.ldr 5), .pair .bit_and (.ldr 10) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 9) (.ldr 11), .call 35336 [(.ldr 12), (.wide 16 [])], .pair .wadd (.ldr 7) (.ldr 13), .pair .bit_and (.ldr 14) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 5) (.ldr 15), .call 35336 [(.ldr 16), (.wide 12 [])], .pair .wadd (.ldr 11) (.ldr 17), .pair .bit_and (.ldr 18) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 13) (.ldr 19), .call 35336 [(.ldr 20), (.wide 8 [])], .pair .wadd (.ldr 15) (.ldr 21), .pair .bit_and (.ldr 22) (.wide 65535 [⟨1, 65535⟩]), .pair .shl (.ldr 23) (.wide 32 []), .pair .bit_or (.ldr 24) (.ldr 21)]
def source36000 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 32), .pair .bit_and (.ref 6) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 8) (.imm 4294967295), .pair .wadd (.ref 3) (.ref 5), .pair .bit_and (.ref 10) (.imm 4294967295), .pair .bit_xor (.ref 9) (.ref 11), .call 35336 [(.ref 12), (.imm 16)], .pair .wadd (.ref 7) (.ref 13), .pair .bit_and (.ref 14) (.imm 4294967295), .pair .bit_xor (.ref 5) (.ref 15), .call 35336 [(.ref 16), (.imm 12)], .pair .wadd (.ref 11) (.ref 17), .pair .bit_and (.ref 18) (.imm 4294967295), .pair .bit_xor (.ref 13) (.ref 19), .call 35336 [(.ref 20), (.imm 8)], .pair .wadd (.ref 15) (.ref 21), .pair .bit_and (.ref 22) (.imm 4294967295), .pair .shl (.ref 23) (.imm 32), .pair .bit_or (.ref 24) (.ref 21)]
def machineProc36000 : Proc Load := ⟨2, native36000, (.ldr 25), 224⟩
def vmProc36000 : Proc Arg := ⟨2, source36000, (.ref 25), 224⟩
theorem checked36000 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native36000 (.ldr 25) =
      (vm calls (.ref 25) source36000 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native36000 (.ldr 25)
    source36000 (.ref 25) rfl rfl
#print axioms checked36000

def native36460 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 4095⟩, ⟨2, 65532⟩, ⟨3, 4095⟩])]
def source36460 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 1152921487695413247)]
def machineProc36460 : Proc Load := ⟨1, native36460, (.ldr 1), 32⟩
def vmProc36460 : Proc Arg := ⟨1, source36460, (.ref 1), 32⟩
theorem checked36460 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native36460 (.ldr 1) =
      (vm calls (.ref 1) source36460 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native36460 (.ldr 1)
    source36460 (.ref 1) rfl rfl
#print axioms checked36460

def native36516 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65532 [⟨1, 4095⟩, ⟨2, 65532⟩, ⟨3, 4095⟩])]
def source36516 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 1152921487695413244)]
def machineProc36516 : Proc Load := ⟨1, native36516, (.ldr 1), 32⟩
def vmProc36516 : Proc Arg := ⟨1, source36516, (.ref 1), 32⟩
theorem checked36516 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native36516 (.ldr 1) =
      (vm calls (.ref 1) source36516 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native36516 (.ldr 1)
    source36516 (.ref 1) rfl rfl
#print axioms checked36516

def native36572 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 1023⟩])]
def source36572 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 67108863)]
def machineProc36572 : Proc Load := ⟨1, native36572, (.ldr 1), 32⟩
def vmProc36572 : Proc Arg := ⟨1, source36572, (.ref 1), 32⟩
theorem checked36572 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native36572 (.ldr 1) =
      (vm calls (.ref 1) source36572 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native36572 (.ldr 1)
    source36572 (.ref 1) rfl rfl
#print axioms checked36572

def native36620 : List (Row Load) := [.pair .ushr (.ldr 1) (.wide 26 []), .pair .wmul (.ldr 2) (.wide 5 []), .pair .wadd (.ldr 0) (.ldr 3)]
def source36620 : List (Row Arg) := [.pair .ushr (.ref 1) (.imm 26), .pair .wmul (.ref 2) (.imm 5), .pair .wadd (.ref 0) (.ref 3)]
def machineProc36620 : Proc Load := ⟨2, native36620, (.ldr 4), 48⟩
def vmProc36620 : Proc Arg := ⟨2, source36620, (.ref 4), 48⟩
theorem checked36620 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native36620 (.ldr 4) =
      (vm calls (.ref 4) source36620 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native36620 (.ldr 4)
    source36620 (.ref 4) rfl rfl
#print axioms checked36620

def native36700 : List (Row Load) := [.pair .bit_and (.ldr 2) (.wide 1 []), .pair .wsub (.wide 0 []) (.ldr 3), .pair .bit_xor (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 4) (.ldr 5), .pair .bit_xor (.ldr 0) (.ldr 6)]
def source36700 : List (Row Arg) := [.pair .bit_and (.ref 2) (.imm 1), .pair .wsub (.imm 0) (.ref 3), .pair .bit_xor (.ref 0) (.ref 1), .pair .bit_and (.ref 4) (.ref 5), .pair .bit_xor (.ref 0) (.ref 6)]
def machineProc36700 : Proc Load := ⟨3, native36700, (.ldr 7), 80⟩
def vmProc36700 : Proc Arg := ⟨3, source36700, (.ref 7), 80⟩
theorem checked36700 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native36700 (.ldr 7) =
      (vm calls (.ref 7) source36700 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native36700 (.ldr 7)
    source36700 (.ref 7) rfl rfl
#print axioms checked36700

def native36816 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65528 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩])]
def source36816 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 18446744073709551608)]
def machineProc36816 : Proc Load := ⟨1, native36816, (.ldr 1), 32⟩
def vmProc36816 : Proc Arg := ⟨1, source36816, (.ref 1), 32⟩
theorem checked36816 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native36816 (.ldr 1) =
      (vm calls (.ref 1) source36816 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native36816 (.ldr 1)
    source36816 (.ref 1) rfl rfl
#print axioms checked36816

def native36872 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 16383⟩]), .pair .bit_or (.ldr 1) (.wide 0 [⟨3, 16384⟩])]
def source36872 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4611686018427387903), .pair .bit_or (.ref 1) (.imm 4611686018427387904)]
def machineProc36872 : Proc Load := ⟨1, native36872, (.ldr 2), 32⟩
def vmProc36872 : Proc Arg := ⟨1, source36872, (.ref 2), 32⟩
theorem checked36872 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native36872 (.ldr 2) =
      (vm calls (.ref 2) source36872 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native36872 (.ldr 2)
    source36872 (.ref 2) rfl rfl
#print axioms checked36872

def native36948 : List (Row Load) := [.pair .wadd (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 2) (.wide 65535 [])]
def source36948 : List (Row Arg) := [.pair .wadd (.ref 0) (.ref 1), .pair .bit_and (.ref 2) (.imm 65535)]
def machineProc36948 : Proc Load := ⟨2, native36948, (.ldr 3), 48⟩
def vmProc36948 : Proc Arg := ⟨2, source36948, (.ref 3), 48⟩
theorem checked36948 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native36948 (.ldr 3) =
      (vm calls (.ref 3) source36948 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native36948 (.ldr 3)
    source36948 (.ref 3) rfl rfl
#print axioms checked36948

def native37012 : List (Row Load) := [.pair .wadd (.ldr 0) (.ldr 1), .pair .shr (.ldr 2) (.wide 16 [])]
def source37012 : List (Row Arg) := [.pair .wadd (.ref 0) (.ref 1), .pair .shr (.ref 2) (.imm 16)]
def machineProc37012 : Proc Load := ⟨2, native37012, (.ldr 3), 48⟩
def vmProc37012 : Proc Arg := ⟨2, source37012, (.ref 3), 48⟩
theorem checked37012 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native37012 (.ldr 3) =
      (vm calls (.ref 3) source37012 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native37012 (.ldr 3)
    source37012 (.ref 3) rfl rfl
#print axioms checked37012

def native37076 : List (Row Load) := [.pair .wmul (.ldr 1) (.wide 38 []), .pair .wadd (.ldr 0) (.ldr 2)]
def source37076 : List (Row Arg) := [.pair .wmul (.ref 1) (.imm 38), .pair .wadd (.ref 0) (.ref 2)]
def machineProc37076 : Proc Load := ⟨2, native37076, (.ldr 3), 48⟩
def vmProc37076 : Proc Arg := ⟨2, source37076, (.ref 3), 48⟩
theorem checked37076 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native37076 (.ldr 3) =
      (vm calls (.ref 3) source37076 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native37076 (.ldr 3)
    source37076 (.ref 3) rfl rfl
#print axioms checked37076

def native37140 : List (Row Load) := [.pair .bit_and (.ldr 3) (.wide 255 []), .pair .ushr (.ldr 3) (.wide 8 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .eq (.ldr 0) (.wide 23 []), .sel (.ldr 7) (.wide 16640 []) (.wide 16384 []), .pair .eq (.ldr 4) (.wide 0 []), .pair .eq (.ldr 4) (.wide 4 []), .sel (.ldr 9) (.wide 1 []) (.ldr 10), .sel (.ldr 11) (.wide 1 []) (.wide 266 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 4) (.wide 4 []), .sel (.ldr 14) (.wide 2 []) (.wide 266 []), .sel (.ldr 13) (.wide 2 []) (.ldr 15), .sel (.ldr 11) (.wide 5 []) (.wide 6 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 4) (.wide 2 []), .pair .eq (.ldr 4) (.wide 4 []), .pair .eq (.ldr 6) (.wide 1 []), .sel (.ldr 21) (.wide 7 []) (.wide 266 []), .sel (.ldr 20) (.ldr 22) (.wide 266 []), .sel (.ldr 19) (.wide 4 []) (.ldr 23), .sel (.ldr 18) (.wide 3 []) (.ldr 24), .pair .eq (.ldr 0) (.wide 22 []), .pair .eq (.ldr 0) (.wide 23 []), .pair .eq (.ldr 0) (.wide 20 []), .pair .eq (.ldr 0) (.wide 21 []), .sel (.ldr 29) (.ldr 17) (.wide 266 []), .sel (.ldr 28) (.ldr 16) (.ldr 30), .sel (.ldr 27) (.ldr 25) (.ldr 31), .sel (.ldr 26) (.ldr 12) (.ldr 32), .pair .eq (.ldr 2) (.wide 0 []), .pair .gt (.ldr 2) (.ldr 8), .pair .eq (.ldr 4) (.wide 3 []), .pair .gt (.ldr 4) (.wide 4 []), .sel (.ldr 37) (.wide 336 []) (.ldr 33), .sel (.ldr 36) (.wide 336 []) (.ldr 38), .sel (.ldr 35) (.wide 278 []) (.ldr 39), .sel (.ldr 34) (.wide 266 []) (.ldr 40)]
def source37140 : List (Row Arg) := [.pair .bit_and (.ref 3) (.imm 255), .pair .ushr (.ref 3) (.imm 8), .pair .bit_and (.ref 5) (.imm 1), .pair .eq (.ref 0) (.imm 23), .sel (.ref 7) (.imm 16640) (.imm 16384), .pair .eq (.ref 4) (.imm 0), .pair .eq (.ref 4) (.imm 4), .sel (.ref 9) (.imm 1) (.ref 10), .sel (.ref 11) (.imm 1) (.imm 266), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 4) (.imm 4), .sel (.ref 14) (.imm 2) (.imm 266), .sel (.ref 13) (.imm 2) (.ref 15), .sel (.ref 11) (.imm 5) (.imm 6), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 4) (.imm 2), .pair .eq (.ref 4) (.imm 4), .pair .eq (.ref 6) (.imm 1), .sel (.ref 21) (.imm 7) (.imm 266), .sel (.ref 20) (.ref 22) (.imm 266), .sel (.ref 19) (.imm 4) (.ref 23), .sel (.ref 18) (.imm 3) (.ref 24), .pair .eq (.ref 0) (.imm 22), .pair .eq (.ref 0) (.imm 23), .pair .eq (.ref 0) (.imm 20), .pair .eq (.ref 0) (.imm 21), .sel (.ref 29) (.ref 17) (.imm 266), .sel (.ref 28) (.ref 16) (.ref 30), .sel (.ref 27) (.ref 25) (.ref 31), .sel (.ref 26) (.ref 12) (.ref 32), .pair .eq (.ref 2) (.imm 0), .pair .gt (.ref 2) (.ref 8), .pair .eq (.ref 4) (.imm 3), .pair .gt (.ref 4) (.imm 4), .sel (.ref 37) (.imm 336) (.ref 33), .sel (.ref 36) (.imm 336) (.ref 38), .sel (.ref 35) (.imm 278) (.ref 39), .sel (.ref 34) (.imm 266) (.ref 40)]
def machineProc37140 : Proc Load := ⟨4, native37140, (.ldr 41), 352⟩
def vmProc37140 : Proc Arg := ⟨4, source37140, (.ref 41), 352⟩
theorem checked37140 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 352 native37140 (.ldr 41) =
      (vm calls (.ref 41) source37140 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 352 native37140 (.ldr 41)
    source37140 (.ref 41) rfl rfl
#print axioms checked37140

def native38000 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 1) (.wide 2 []), .sel (.ldr 5) (.wide 2 []) (.wide 306 []), .sel (.ldr 4) (.wide 266 []) (.ldr 6), .pair .eq (.ldr 2) (.wide 2 []), .sel (.ldr 8) (.wide 3 []) (.wide 266 []), .pair .eq (.ldr 0) (.wide 21 []), .pair .eq (.ldr 0) (.wide 23 []), .sel (.ldr 11) (.ldr 9) (.wide 266 []), .sel (.ldr 10) (.ldr 7) (.ldr 12), .pair .eq (.ldr 0) (.wide 22 []), .pair .eq (.ldr 1) (.wide 0 []), .sel (.ldr 15) (.wide 266 []) (.wide 1 []), .pair .eq (.ldr 3) (.wide 0 []), .sel (.ldr 17) (.ldr 13) (.wide 266 []), .sel (.ldr 14) (.ldr 16) (.ldr 18)]
def source38000 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 1) (.imm 2), .sel (.ref 5) (.imm 2) (.imm 306), .sel (.ref 4) (.imm 266) (.ref 6), .pair .eq (.ref 2) (.imm 2), .sel (.ref 8) (.imm 3) (.imm 266), .pair .eq (.ref 0) (.imm 21), .pair .eq (.ref 0) (.imm 23), .sel (.ref 11) (.ref 9) (.imm 266), .sel (.ref 10) (.ref 7) (.ref 12), .pair .eq (.ref 0) (.imm 22), .pair .eq (.ref 1) (.imm 0), .sel (.ref 15) (.imm 266) (.imm 1), .pair .eq (.ref 3) (.imm 0), .sel (.ref 17) (.ref 13) (.imm 266), .sel (.ref 14) (.ref 16) (.ref 18)]
def machineProc38000 : Proc Load := ⟨4, native38000, (.ldr 19), 176⟩
def vmProc38000 : Proc Arg := ⟨4, source38000, (.ref 19), 176⟩
theorem checked38000 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native38000 (.ldr 19) =
      (vm calls (.ref 19) source38000 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native38000 (.ldr 19)
    source38000 (.ref 19) rfl rfl
#print axioms checked38000

def native38392 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 0) (.wide 90 []), .sel (.ldr 2) (.wide 2 []) (.wide 3 []), .sel (.ldr 1) (.wide 1 []) (.ldr 3)]
def source38392 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 0) (.imm 90), .sel (.ref 2) (.imm 2) (.imm 3), .sel (.ref 1) (.imm 1) (.ref 3)]
def machineProc38392 : Proc Load := ⟨1, native38392, (.ldr 4), 48⟩
def vmProc38392 : Proc Arg := ⟨1, source38392, (.ref 4), 48⟩
theorem checked38392 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native38392 (.ldr 4) =
      (vm calls (.ref 4) source38392 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native38392 (.ldr 4)
    source38392 (.ref 4) rfl rfl
#print axioms checked38392

def native38508 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .le (.ldr 1) (.wide 12284 []), .sel (.ldr 4) (.wide 1 []) (.wide 303 []), .sel (.ldr 3) (.ldr 5) (.wide 266 []), .pair .eq (.ldr 0) (.wide 20 []), .pair .eq (.ldr 1) (.wide 32 []), .sel (.ldr 8) (.wide 2 []) (.wide 306 []), .sel (.ldr 7) (.ldr 9) (.wide 266 []), .pair .eq (.ldr 0) (.wide 24 []), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 12) (.wide 3 []) (.wide 306 []), .sel (.ldr 11) (.ldr 13) (.wide 266 []), .pair .eq (.ldr 2) (.wide 0 []), .pair .eq (.ldr 2) (.wide 4 []), .pair .eq (.ldr 2) (.wide 1 []), .pair .eq (.ldr 2) (.wide 2 []), .sel (.ldr 18) (.ldr 14) (.wide 266 []), .sel (.ldr 17) (.ldr 10) (.ldr 19), .sel (.ldr 16) (.ldr 6) (.ldr 20), .sel (.ldr 15) (.ldr 6) (.ldr 21)]
def source38508 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .le (.ref 1) (.imm 12284), .sel (.ref 4) (.imm 1) (.imm 303), .sel (.ref 3) (.ref 5) (.imm 266), .pair .eq (.ref 0) (.imm 20), .pair .eq (.ref 1) (.imm 32), .sel (.ref 8) (.imm 2) (.imm 306), .sel (.ref 7) (.ref 9) (.imm 266), .pair .eq (.ref 0) (.imm 24), .pair .eq (.ref 1) (.imm 1), .sel (.ref 12) (.imm 3) (.imm 306), .sel (.ref 11) (.ref 13) (.imm 266), .pair .eq (.ref 2) (.imm 0), .pair .eq (.ref 2) (.imm 4), .pair .eq (.ref 2) (.imm 1), .pair .eq (.ref 2) (.imm 2), .sel (.ref 18) (.ref 14) (.imm 266), .sel (.ref 17) (.ref 10) (.ref 19), .sel (.ref 16) (.ref 6) (.ref 20), .sel (.ref 15) (.ref 6) (.ref 21)]
def machineProc38508 : Proc Load := ⟨3, native38508, (.ldr 22), 192⟩
def vmProc38508 : Proc Arg := ⟨3, source38508, (.ref 22), 192⟩
theorem checked38508 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native38508 (.ldr 22) =
      (vm calls (.ref 22) source38508 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native38508 (.ldr 22)
    source38508 (.ref 22) rfl rfl
#print axioms checked38508

def native38984 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 6144 []), .pair .eq (.ldr 1) (.wide 2048 []), .sel (.ldr 2) (.wide 0 []) (.wide 1 []), .pair .bit_and (.ldr 0) (.wide 768 []), .pair .eq (.ldr 4) (.wide 256 []), .sel (.ldr 5) (.wide 376 []) (.wide 1 []), .pair .bit_and (.ldr 0) (.wide 1024 []), .pair .eq (.ldr 7) (.wide 1024 []), .pair .bit_and (.ldr 0) (.wide 128 []), .pair .eq (.ldr 9) (.wide 128 []), .sel (.ldr 8) (.wide 303 []) (.wide 2 []), .sel (.ldr 10) (.ldr 6) (.ldr 11), .pair .bit_and (.ldr 0) (.wide 32 []), .pair .eq (.ldr 13) (.wide 32 []), .pair .bit_and (.ldr 0) (.wide 128 []), .pair .eq (.ldr 15) (.wide 128 []), .sel (.ldr 16) (.wide 303 []) (.wide 296 []), .sel (.ldr 14) (.ldr 12) (.ldr 17), .pair .bit_and (.ldr 0) (.wide 64 []), .pair .eq (.ldr 19) (.wide 64 []), .sel (.ldr 20) (.ldr 18) (.wide 296 []), .pair .bit_and (.ldr 0) (.wide 28 []), .pair .eq (.ldr 22) (.wide 28 []), .sel (.ldr 3) (.ldr 21) (.wide 365 []), .sel (.ldr 23) (.ldr 24) (.wide 365 []), .pair .bit_and (.ldr 0) (.wide 9216 []), .pair .eq (.ldr 26) (.wide 9216 []), .sel (.ldr 27) (.wide 303 []) (.ldr 25), .pair .bit_and (.ldr 0) (.wide 2 []), .pair .eq (.ldr 29) (.wide 2 []), .sel (.ldr 30) (.ldr 28) (.wide 296 []), .pair .bit_and (.ldr 0) (.wide 1 []), .pair .eq (.ldr 32) (.wide 1 []), .sel (.ldr 33) (.ldr 31) (.wide 326 [])]
def source38984 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 6144), .pair .eq (.ref 1) (.imm 2048), .sel (.ref 2) (.imm 0) (.imm 1), .pair .bit_and (.ref 0) (.imm 768), .pair .eq (.ref 4) (.imm 256), .sel (.ref 5) (.imm 376) (.imm 1), .pair .bit_and (.ref 0) (.imm 1024), .pair .eq (.ref 7) (.imm 1024), .pair .bit_and (.ref 0) (.imm 128), .pair .eq (.ref 9) (.imm 128), .sel (.ref 8) (.imm 303) (.imm 2), .sel (.ref 10) (.ref 6) (.ref 11), .pair .bit_and (.ref 0) (.imm 32), .pair .eq (.ref 13) (.imm 32), .pair .bit_and (.ref 0) (.imm 128), .pair .eq (.ref 15) (.imm 128), .sel (.ref 16) (.imm 303) (.imm 296), .sel (.ref 14) (.ref 12) (.ref 17), .pair .bit_and (.ref 0) (.imm 64), .pair .eq (.ref 19) (.imm 64), .sel (.ref 20) (.ref 18) (.imm 296), .pair .bit_and (.ref 0) (.imm 28), .pair .eq (.ref 22) (.imm 28), .sel (.ref 3) (.ref 21) (.imm 365), .sel (.ref 23) (.ref 24) (.imm 365), .pair .bit_and (.ref 0) (.imm 9216), .pair .eq (.ref 26) (.imm 9216), .sel (.ref 27) (.imm 303) (.ref 25), .pair .bit_and (.ref 0) (.imm 2), .pair .eq (.ref 29) (.imm 2), .sel (.ref 30) (.ref 28) (.imm 296), .pair .bit_and (.ref 0) (.imm 1), .pair .eq (.ref 32) (.imm 1), .sel (.ref 33) (.ref 31) (.imm 326)]
def machineProc38984 : Proc Load := ⟨1, native38984, (.ldr 34), 288⟩
def vmProc38984 : Proc Arg := ⟨1, source38984, (.ref 34), 288⟩
theorem checked38984 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 288 native38984 (.ldr 34) =
      (vm calls (.ref 34) source38984 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 288 native38984 (.ldr 34)
    source38984 (.ref 34) rfl rfl
#print axioms checked38984

def native39696 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 0) (.wide 1 []), .sel (.ldr 2) (.wide 1 []) (.wide 303 []), .sel (.ldr 1) (.wide 0 []) (.ldr 3)]
def source39696 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 0) (.imm 1), .sel (.ref 2) (.imm 1) (.imm 303), .sel (.ref 1) (.imm 0) (.ref 3)]
def machineProc39696 : Proc Load := ⟨1, native39696, (.ldr 4), 48⟩
def vmProc39696 : Proc Arg := ⟨1, source39696, (.ref 4), 48⟩
theorem checked39696 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native39696 (.ldr 4) =
      (vm calls (.ref 4) source39696 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native39696 (.ldr 4)
    source39696 (.ref 4) rfl rfl
#print axioms checked39696

def native39812 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 0 []), .pair .ge (.ldr 0) (.wide 0 [⟨2, 1⟩]), .sel (.ldr 2) (.wide 1 []) (.wide 0 []), .sel (.ldr 1) (.wide 2 []) (.ldr 3)]
def source39812 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 0), .pair .ge (.ref 0) (.imm 4294967296), .sel (.ref 2) (.imm 1) (.imm 0), .sel (.ref 1) (.imm 2) (.ref 3)]
def machineProc39812 : Proc Load := ⟨1, native39812, (.ldr 4), 48⟩
def vmProc39812 : Proc Arg := ⟨1, source39812, (.ref 4), 48⟩
theorem checked39812 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native39812 (.ldr 4) =
      (vm calls (.ref 4) source39812 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native39812 (.ldr 4)
    source39812 (.ref 4) rfl rfl
#print axioms checked39812

def native39932 : List (Row Load) := [.pair .gt (.ldr 0) (.wide 32 []), .sel (.ldr 1) (.wide 266 []) (.wide 0 [])]
def source39932 : List (Row Arg) := [.pair .gt (.ref 0) (.imm 32), .sel (.ref 1) (.imm 266) (.imm 0)]
def machineProc39932 : Proc Load := ⟨1, native39932, (.ldr 2), 32⟩
def vmProc39932 : Proc Arg := ⟨1, source39932, (.ref 2), 32⟩
theorem checked39932 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native39932 (.ldr 2) =
      (vm calls (.ref 2) source39932 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native39932 (.ldr 2)
    source39932 (.ref 2) rfl rfl
#print axioms checked39932

def native40004 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .wadd (.ldr 1) (.ldr 2), .pair .le (.ldr 4) (.wide 17408 []), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.ldr 6) (.wide 0 [])]
def source40004 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .wadd (.ref 1) (.ref 2), .pair .le (.ref 4) (.imm 17408), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 3) (.ref 6) (.imm 0)]
def machineProc40004 : Proc Load := ⟨3, native40004, (.ldr 7), 80⟩
def vmProc40004 : Proc Arg := ⟨3, source40004, (.ref 7), 80⟩
theorem checked40004 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native40004 (.ldr 7) =
      (vm calls (.ref 7) source40004 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native40004 (.ldr 7)
    source40004 (.ref 7) rfl rfl
#print axioms checked40004

def native40144 : List (Row Load) := [.pair .bit_xor (.ldr 0) (.ldr 1)]
def source40144 : List (Row Arg) := [.pair .bit_xor (.ref 0) (.ref 1)]
def machineProc40144 : Proc Load := ⟨2, native40144, (.ldr 2), 32⟩
def vmProc40144 : Proc Arg := ⟨2, source40144, (.ref 2), 32⟩
theorem checked40144 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native40144 (.ldr 2) =
      (vm calls (.ref 2) source40144 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native40144 (.ldr 2)
    source40144 (.ref 2) rfl rfl
#print axioms checked40144

def native40192 : List (Row Load) := [.pair .ge (.ldr 2) (.wide 1 []), .pair .le (.ldr 2) (.wide 4 []), .sel (.ldr 3) (.ldr 4) (.wide 0 []), .pair .ge (.ldr 1) (.wide 128 []), .pair .le (.ldr 1) (.wide 6144 []), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .eq (.ldr 0) (.wide 0 []), .sel (.ldr 8) (.wide 200 []) (.wide 400 []), .sel (.ldr 5) (.ldr 10) (.wide 400 []), .sel (.ldr 9) (.wide 401 []) (.ldr 11)]
def source40192 : List (Row Arg) := [.pair .ge (.ref 2) (.imm 1), .pair .le (.ref 2) (.imm 4), .sel (.ref 3) (.ref 4) (.imm 0), .pair .ge (.ref 1) (.imm 128), .pair .le (.ref 1) (.imm 6144), .sel (.ref 6) (.ref 7) (.imm 0), .pair .eq (.ref 0) (.imm 0), .sel (.ref 8) (.imm 200) (.imm 400), .sel (.ref 5) (.ref 10) (.imm 400), .sel (.ref 9) (.imm 401) (.ref 11)]
def machineProc40192 : Proc Load := ⟨3, native40192, (.ldr 12), 112⟩
def vmProc40192 : Proc Arg := ⟨3, source40192, (.ref 12), 112⟩
theorem checked40192 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native40192 (.ldr 12) =
      (vm calls (.ref 12) source40192 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native40192 (.ldr 12)
    source40192 (.ref 12) rfl rfl
#print axioms checked40192

def native40448 : List (Row Load) := [.pair .bit_and (.ldr 1) (.wide 65535 []), .pair .ushr (.ldr 1) (.wide 16 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .wadd (.ldr 0) (.ldr 4), .pair .wadd (.ldr 5) (.ldr 2)]
def source40448 : List (Row Arg) := [.pair .bit_and (.ref 1) (.imm 65535), .pair .ushr (.ref 1) (.imm 16), .pair .bit_and (.ref 3) (.imm 65535), .pair .wadd (.ref 0) (.ref 4), .pair .wadd (.ref 5) (.ref 2)]
def machineProc40448 : Proc Load := ⟨2, native40448, (.ldr 6), 64⟩
def vmProc40448 : Proc Arg := ⟨2, source40448, (.ref 6), 64⟩
theorem checked40448 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native40448 (.ldr 6) =
      (vm calls (.ref 6) source40448 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native40448 (.ldr 6)
    source40448 (.ref 6) rfl rfl
#print axioms checked40448

def native40560 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .wadd (.ldr 1) (.ldr 2), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .ushr (.ldr 3) (.wide 16 []), .pair .wadd (.ldr 4) (.ldr 5), .pair .bit_xor (.ldr 6) (.wide 65535 []), .pair .bit_and (.ldr 7) (.wide 65535 [])]
def source40560 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .wadd (.ref 1) (.ref 2), .pair .bit_and (.ref 3) (.imm 65535), .pair .ushr (.ref 3) (.imm 16), .pair .wadd (.ref 4) (.ref 5), .pair .bit_xor (.ref 6) (.imm 65535), .pair .bit_and (.ref 7) (.imm 65535)]
def machineProc40560 : Proc Load := ⟨1, native40560, (.ldr 8), 80⟩
def vmProc40560 : Proc Arg := ⟨1, source40560, (.ref 8), 80⟩
theorem checked40560 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native40560 (.ldr 8) =
      (vm calls (.ref 8) source40560 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native40560 (.ldr 8)
    source40560 (.ref 8) rfl rfl
#print axioms checked40560

def native40716 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 0) (.ldr 1), .pair .ushr (.ldr 0) (.wide 40 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .eq (.ldr 5) (.wide 0 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.wide 0 []) (.ldr 7), .sel (.ldr 2) (.wide 0 []) (.ldr 8)]
def source40716 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 0) (.ref 1), .pair .ushr (.ref 0) (.imm 40), .pair .bit_and (.ref 4) (.imm 1), .pair .eq (.ref 5) (.imm 0), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 3) (.imm 0) (.ref 7), .sel (.ref 2) (.imm 0) (.ref 8)]
def machineProc40716 : Proc Load := ⟨2, native40716, (.ldr 9), 96⟩
def vmProc40716 : Proc Arg := ⟨2, source40716, (.ref 9), 96⟩
theorem checked40716 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native40716 (.ldr 9) =
      (vm calls (.ref 9) source40716 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native40716 (.ldr 9)
    source40716 (.ref 9) rfl rfl
#print axioms checked40716

def native40912 : List (Row Load) := [.pair .eq (.ldr 0) (.ldr 1), .pair .eq (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩]), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .eq (.ldr 5) (.wide 13107 []), .sel (.ldr 6) (.wide 3 []) (.wide 0 []), .sel (.ldr 3) (.wide 2 []) (.ldr 7), .sel (.ldr 2) (.wide 1 []) (.ldr 8)]
def source40912 : List (Row Arg) := [.pair .eq (.ref 0) (.ref 1), .pair .eq (.ref 0) (.imm 281474976710655), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 4) (.imm 65535), .pair .eq (.ref 5) (.imm 13107), .sel (.ref 6) (.imm 3) (.imm 0), .sel (.ref 3) (.imm 2) (.ref 7), .sel (.ref 2) (.imm 1) (.ref 8)]
def machineProc40912 : Proc Load := ⟨2, native40912, (.ldr 9), 96⟩
def vmProc40912 : Proc Arg := ⟨2, source40912, (.ref 9), 96⟩
theorem checked40912 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native40912 (.ldr 9) =
      (vm calls (.ref 9) source40912 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native40912 (.ldr 9)
    source40912 (.ref 9) rfl rfl
#print axioms checked40912

def native41116 : List (Row Load) := [.pair .eq (.ldr 2) (.wide 1 []), .pair .eq (.ldr 2) (.wide 2 []), .sel (.ldr 4) (.wide 1 []) (.ldr 5), .pair .eq (.ldr 2) (.wide 1 []), .pair .eq (.ldr 2) (.wide 3 []), .sel (.ldr 7) (.wide 1 []) (.ldr 8), .pair .eq (.ldr 0) (.wide 2054 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .pair .eq (.ldr 0) (.wide 2048 []), .sel (.ldr 6) (.wide 2 []) (.wide 0 []), .pair .eq (.ldr 0) (.wide 34525 []), .sel (.ldr 9) (.wide 3 []) (.wide 0 []), .sel (.ldr 14) (.ldr 15) (.wide 0 []), .sel (.ldr 12) (.ldr 13) (.ldr 16), .sel (.ldr 10) (.ldr 11) (.ldr 17), .pair .lt (.ldr 1) (.wide 14 []), .pair .gt (.ldr 1) (.wide 9014 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 21) (.ldr 18) (.wide 0 []), .sel (.ldr 20) (.wide 0 []) (.ldr 22), .sel (.ldr 19) (.wide 0 []) (.ldr 23)]
def source41116 : List (Row Arg) := [.pair .eq (.ref 2) (.imm 1), .pair .eq (.ref 2) (.imm 2), .sel (.ref 4) (.imm 1) (.ref 5), .pair .eq (.ref 2) (.imm 1), .pair .eq (.ref 2) (.imm 3), .sel (.ref 7) (.imm 1) (.ref 8), .pair .eq (.ref 0) (.imm 2054), .sel (.ref 6) (.imm 1) (.imm 0), .pair .eq (.ref 0) (.imm 2048), .sel (.ref 6) (.imm 2) (.imm 0), .pair .eq (.ref 0) (.imm 34525), .sel (.ref 9) (.imm 3) (.imm 0), .sel (.ref 14) (.ref 15) (.imm 0), .sel (.ref 12) (.ref 13) (.ref 16), .sel (.ref 10) (.ref 11) (.ref 17), .pair .lt (.ref 1) (.imm 14), .pair .gt (.ref 1) (.imm 9014), .pair .eq (.ref 3) (.imm 1), .sel (.ref 21) (.ref 18) (.imm 0), .sel (.ref 20) (.imm 0) (.ref 22), .sel (.ref 19) (.imm 0) (.ref 23)]
def machineProc41116 : Proc Load := ⟨4, native41116, (.ldr 24), 208⟩
def vmProc41116 : Proc Arg := ⟨4, source41116, (.ref 24), 208⟩
theorem checked41116 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native41116 (.ldr 24) =
      (vm calls (.ref 24) source41116 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native41116 (.ldr 24)
    source41116 (.ref 24) rfl rfl
#print axioms checked41116

def native41620 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 4) (.wide 7 []), .pair .eq (.ldr 5) (.wide 6 []), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 32 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 2) (.wide 32 []), .pair .gt (.ldr 9) (.wide 0 []), .pair .eq (.ldr 7) (.ldr 9), .pair .ne (.ldr 8) (.ldr 9), .sel (.ldr 12) (.ldr 13) (.wide 0 []), .sel (.ldr 11) (.ldr 14) (.wide 0 []), .pair .gt (.ldr 10) (.wide 0 []), .pair .eq (.ldr 8) (.ldr 10), .sel (.ldr 16) (.ldr 17) (.wide 0 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 3) (.wide 2 []), .sel (.ldr 6) (.wide 2 []) (.wide 0 []), .sel (.ldr 18) (.ldr 21) (.wide 0 []), .sel (.ldr 20) (.ldr 22) (.wide 0 []), .sel (.ldr 19) (.wide 1 []) (.ldr 23), .sel (.ldr 15) (.ldr 24) (.wide 0 [])]
def source41620 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 4) (.imm 7), .pair .eq (.ref 5) (.imm 6), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 32), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .ushr (.ref 2) (.imm 32), .pair .gt (.ref 9) (.imm 0), .pair .eq (.ref 7) (.ref 9), .pair .ne (.ref 8) (.ref 9), .sel (.ref 12) (.ref 13) (.imm 0), .sel (.ref 11) (.ref 14) (.imm 0), .pair .gt (.ref 10) (.imm 0), .pair .eq (.ref 8) (.ref 10), .sel (.ref 16) (.ref 17) (.imm 0), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 3) (.imm 2), .sel (.ref 6) (.imm 2) (.imm 0), .sel (.ref 18) (.ref 21) (.imm 0), .sel (.ref 20) (.ref 22) (.imm 0), .sel (.ref 19) (.imm 1) (.ref 23), .sel (.ref 15) (.ref 24) (.imm 0)]
def machineProc41620 : Proc Load := ⟨3, native41620, (.ldr 25), 224⟩
def vmProc41620 : Proc Arg := ⟨3, source41620, (.ref 25), 224⟩
theorem checked41620 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native41620 (.ldr 25) =
      (vm calls (.ref 25) source41620 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native41620 (.ldr 25)
    source41620 (.ref 25) rfl rfl
#print axioms checked41620

def native42128 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 3) (.wide 0 []), .pair .eq (.ldr 2) (.ldr 3), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 5) (.wide 1 []) (.ldr 7), .sel (.ldr 4) (.wide 1 []) (.ldr 8)]
def source42128 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .eq (.ref 2) (.imm 4294967295), .pair .eq (.ref 3) (.imm 0), .pair .eq (.ref 2) (.ref 3), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 5) (.imm 1) (.ref 7), .sel (.ref 4) (.imm 1) (.ref 8)]
def machineProc42128 : Proc Load := ⟨2, native42128, (.ldr 9), 96⟩
def vmProc42128 : Proc Arg := ⟨2, source42128, (.ref 9), 96⟩
theorem checked42128 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native42128 (.ldr 9) =
      (vm calls (.ref 9) source42128 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native42128 (.ldr 9)
    source42128 (.ref 9) rfl rfl
#print axioms checked42128

def native42336 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 3) (.wide 24 []), .pair .ushr (.ldr 3) (.wide 16 []), .pair .eq (.ldr 5) (.wide 43518 []), .pair .eq (.ldr 3) (.wide 43518 [⟨1, 43518⟩]), .pair .eq (.ldr 2) (.wide 6 []), .sel (.ldr 7) (.ldr 8) (.wide 0 []), .pair .eq (.ldr 4) (.wide 0 []), .pair .eq (.ldr 4) (.wide 127 []), .pair .ge (.ldr 4) (.wide 224 []), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 3) (.ldr 13), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 6) (.ldr 15) (.wide 1 []), .sel (.ldr 14) (.wide 0 []) (.ldr 16), .sel (.ldr 12) (.wide 0 []) (.ldr 17), .sel (.ldr 11) (.wide 0 []) (.ldr 18), .sel (.ldr 10) (.wide 0 []) (.ldr 19)]
def source42336 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .ushr (.ref 3) (.imm 24), .pair .ushr (.ref 3) (.imm 16), .pair .eq (.ref 5) (.imm 43518), .pair .eq (.ref 3) (.imm 2852039166), .pair .eq (.ref 2) (.imm 6), .sel (.ref 7) (.ref 8) (.imm 0), .pair .eq (.ref 4) (.imm 0), .pair .eq (.ref 4) (.imm 127), .pair .ge (.ref 4) (.imm 224), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .eq (.ref 3) (.ref 13), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 6) (.ref 15) (.imm 1), .sel (.ref 14) (.imm 0) (.ref 16), .sel (.ref 12) (.imm 0) (.ref 17), .sel (.ref 11) (.imm 0) (.ref 18), .sel (.ref 10) (.imm 0) (.ref 19)]
def machineProc42336 : Proc Load := ⟨3, native42336, (.ldr 20), 176⟩
def vmProc42336 : Proc Arg := ⟨3, source42336, (.ref 20), 176⟩
theorem checked42336 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native42336 (.ldr 20) =
      (vm calls (.ref 20) source42336 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native42336 (.ldr 20)
    source42336 (.ref 20) rfl rfl
#print axioms checked42336

def native42756 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 65535 []), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 8) (.wide 255 []), .pair .ushr (.ldr 1) (.wide 8 []), .pair .bit_and (.ldr 10) (.wide 7 []), .pair .eq (.ldr 11) (.wide 5 []), .call 42128 [(.ldr 2), (.ldr 3)], .pair .ushr (.ldr 2) (.wide 32 []), .call 42336 [(.ldr 14), (.ldr 3), (.ldr 9)], .pair .bit_and (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 16) (.wide 0 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 18) (.ldr 16), .pair .ushr (.ldr 1) (.wide 11 []), .pair .bit_and (.ldr 20) (.wide 1 []), .pair .eq (.ldr 21) (.wide 0 []), .sel (.ldr 22) (.wide 1 []) (.wide 0 []), .sel (.ldr 19) (.ldr 23) (.wide 0 []), .sel (.ldr 17) (.wide 0 []) (.ldr 24), .pair .eq (.ldr 9) (.wide 17 []), .pair .eq (.ldr 13) (.wide 1 []), .sel (.ldr 27) (.wide 17 []) (.wide 0 []), .pair .eq (.ldr 25) (.wide 1 []), .pair .eq (.ldr 9) (.wide 1 []), .pair .eq (.ldr 9) (.wide 6 []), .sel (.ldr 31) (.wide 6 []) (.wide 0 []), .sel (.ldr 30) (.wide 1 []) (.ldr 32), .sel (.ldr 29) (.ldr 33) (.wide 0 []), .sel (.ldr 26) (.ldr 28) (.ldr 34), .pair .eq (.ldr 5) (.wide 69 []), .pair .ge (.ldr 7) (.wide 20 []), .pair .eq (.ldr 15) (.wide 1 []), .sel (.ldr 38) (.ldr 35) (.wide 0 []), .sel (.ldr 12) (.ldr 39) (.wide 0 []), .sel (.ldr 37) (.ldr 40) (.wide 0 []), .sel (.ldr 36) (.ldr 41) (.wide 0 [])]
def source42756 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 6) (.imm 65535), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 8) (.imm 255), .pair .ushr (.ref 1) (.imm 8), .pair .bit_and (.ref 10) (.imm 7), .pair .eq (.ref 11) (.imm 5), .call 42128 [(.ref 2), (.ref 3)], .pair .ushr (.ref 2) (.imm 32), .call 42336 [(.ref 14), (.ref 3), (.ref 9)], .pair .bit_and (.ref 3) (.imm 4294967295), .pair .eq (.ref 16) (.imm 0), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .eq (.ref 18) (.ref 16), .pair .ushr (.ref 1) (.imm 11), .pair .bit_and (.ref 20) (.imm 1), .pair .eq (.ref 21) (.imm 0), .sel (.ref 22) (.imm 1) (.imm 0), .sel (.ref 19) (.ref 23) (.imm 0), .sel (.ref 17) (.imm 0) (.ref 24), .pair .eq (.ref 9) (.imm 17), .pair .eq (.ref 13) (.imm 1), .sel (.ref 27) (.imm 17) (.imm 0), .pair .eq (.ref 25) (.imm 1), .pair .eq (.ref 9) (.imm 1), .pair .eq (.ref 9) (.imm 6), .sel (.ref 31) (.imm 6) (.imm 0), .sel (.ref 30) (.imm 1) (.ref 32), .sel (.ref 29) (.ref 33) (.imm 0), .sel (.ref 26) (.ref 28) (.ref 34), .pair .eq (.ref 5) (.imm 69), .pair .ge (.ref 7) (.imm 20), .pair .eq (.ref 15) (.imm 1), .sel (.ref 38) (.ref 35) (.imm 0), .sel (.ref 12) (.ref 39) (.imm 0), .sel (.ref 37) (.ref 40) (.imm 0), .sel (.ref 36) (.ref 41) (.imm 0)]
def machineProc42756 : Proc Load := ⟨4, native42756, (.ldr 42), 352⟩
def vmProc42756 : Proc Arg := ⟨4, source42756, (.ref 42), 352⟩
theorem checked42756 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 352 native42756 (.ldr 42) =
      (vm calls (.ref 42) source42756 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 352 native42756 (.ldr 42)
    source42756 (.ref 42) rfl rfl
#print axioms checked42756

def native43584 : List (Row Load) := [.pair .eq (.ldr 2) (.wide 6 []), .pair .eq (.ldr 2) (.wide 17 []), .pair .eq (.ldr 2) (.wide 58 []), .sel (.ldr 6) (.wide 58 []) (.wide 0 []), .sel (.ldr 5) (.wide 17 []) (.ldr 7), .sel (.ldr 4) (.wide 6 []) (.ldr 8), .pair .eq (.ldr 0) (.wide 6 []), .pair .le (.ldr 1) (.wide 65535 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 12) (.ldr 9) (.wide 0 []), .sel (.ldr 11) (.ldr 13) (.wide 0 []), .sel (.ldr 10) (.ldr 14) (.wide 0 [])]
def source43584 : List (Row Arg) := [.pair .eq (.ref 2) (.imm 6), .pair .eq (.ref 2) (.imm 17), .pair .eq (.ref 2) (.imm 58), .sel (.ref 6) (.imm 58) (.imm 0), .sel (.ref 5) (.imm 17) (.ref 7), .sel (.ref 4) (.imm 6) (.ref 8), .pair .eq (.ref 0) (.imm 6), .pair .le (.ref 1) (.imm 65535), .pair .eq (.ref 3) (.imm 1), .sel (.ref 12) (.ref 9) (.imm 0), .sel (.ref 11) (.ref 13) (.imm 0), .sel (.ref 10) (.ref 14) (.imm 0)]
def machineProc43584 : Proc Load := ⟨4, native43584, (.ldr 15), 144⟩
def vmProc43584 : Proc Arg := ⟨4, source43584, (.ref 15), 144⟩
theorem checked43584 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native43584 (.ldr 15) =
      (vm calls (.ref 15) source43584 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native43584 (.ldr 15)
    source43584 (.ref 15) rfl rfl
#print axioms checked43584

def native43888 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 2048 []), .pair .le (.ldr 1) (.wide 1472 []), .sel (.ldr 3) (.wide 1 []) (.wide 0 []), .sel (.ldr 2) (.ldr 4) (.wide 0 [])]
def source43888 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 2048), .pair .le (.ref 1) (.imm 1472), .sel (.ref 3) (.imm 1) (.imm 0), .sel (.ref 2) (.ref 4) (.imm 0)]
def machineProc43888 : Proc Load := ⟨2, native43888, (.ldr 5), 64⟩
def vmProc43888 : Proc Arg := ⟨2, source43888, (.ref 5), 64⟩
theorem checked43888 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native43888 (.ldr 5) =
      (vm calls (.ref 5) source43888 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native43888 (.ldr 5)
    source43888 (.ref 5) rfl rfl
#print axioms checked43888

def native44008 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 32768 []), .pair .le (.ldr 1) (.wide 1232 []), .sel (.ldr 3) (.wide 1 []) (.wide 0 []), .pair .eq (.ldr 0) (.wide 34560 []), .pair .ge (.ldr 1) (.wide 16 []), .sel (.ldr 6) (.wide 2 []) (.wide 0 []), .sel (.ldr 5) (.ldr 7) (.wide 0 []), .sel (.ldr 2) (.ldr 4) (.ldr 8)]
def source44008 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 32768), .pair .le (.ref 1) (.imm 1232), .sel (.ref 3) (.imm 1) (.imm 0), .pair .eq (.ref 0) (.imm 34560), .pair .ge (.ref 1) (.imm 16), .sel (.ref 6) (.imm 2) (.imm 0), .sel (.ref 5) (.ref 7) (.imm 0), .sel (.ref 2) (.ref 4) (.ref 8)]
def machineProc44008 : Proc Load := ⟨2, native44008, (.ldr 9), 96⟩
def vmProc44008 : Proc Arg := ⟨2, source44008, (.ref 9), 96⟩
theorem checked44008 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native44008 (.ldr 9) =
      (vm calls (.ref 9) source44008 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native44008 (.ldr 9)
    source44008 (.ref 9) rfl rfl
#print axioms checked44008

def native44216 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 2) (.wide 255 []), .pair .eq (.ldr 3) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .ge (.ldr 6) (.wide 24 []), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 8) (.wide 3 []), .pair .eq (.ldr 9) (.wide 3 []), .sel (.ldr 7) (.ldr 10) (.wide 0 []), .sel (.ldr 4) (.ldr 11) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 3 []), .pair .bit_and (.ldr 13) (.wide 3 []), .pair .eq (.ldr 14) (.wide 2 []), .pair .ushr (.ldr 1) (.wide 5 []), .pair .bit_and (.ldr 16) (.wide 1 []), .pair .eq (.ldr 17) (.wide 0 []), .sel (.ldr 15) (.ldr 18) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 6 []), .pair .bit_and (.ldr 20) (.wide 1 []), .pair .eq (.ldr 21) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 2 []), .pair .bit_and (.ldr 23) (.wide 1 []), .pair .eq (.ldr 24) (.wide 1 []), .sel (.ldr 19) (.wide 2 []) (.wide 0 []), .pair .eq (.ldr 14) (.wide 0 []), .sel (.ldr 27) (.wide 0 []) (.wide 1 []), .sel (.ldr 25) (.ldr 26) (.ldr 28), .sel (.ldr 22) (.wide 0 []) (.ldr 29), .sel (.ldr 12) (.ldr 30) (.wide 0 [])]
def source44216 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 2) (.imm 255), .pair .eq (.ref 3) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 5) (.imm 65535), .pair .ge (.ref 6) (.imm 24), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 8) (.imm 3), .pair .eq (.ref 9) (.imm 3), .sel (.ref 7) (.ref 10) (.imm 0), .sel (.ref 4) (.ref 11) (.imm 0), .pair .ushr (.ref 1) (.imm 3), .pair .bit_and (.ref 13) (.imm 3), .pair .eq (.ref 14) (.imm 2), .pair .ushr (.ref 1) (.imm 5), .pair .bit_and (.ref 16) (.imm 1), .pair .eq (.ref 17) (.imm 0), .sel (.ref 15) (.ref 18) (.imm 0), .pair .ushr (.ref 1) (.imm 6), .pair .bit_and (.ref 20) (.imm 1), .pair .eq (.ref 21) (.imm 1), .pair .ushr (.ref 1) (.imm 2), .pair .bit_and (.ref 23) (.imm 1), .pair .eq (.ref 24) (.imm 1), .sel (.ref 19) (.imm 2) (.imm 0), .pair .eq (.ref 14) (.imm 0), .sel (.ref 27) (.imm 0) (.imm 1), .sel (.ref 25) (.ref 26) (.ref 28), .sel (.ref 22) (.imm 0) (.ref 29), .sel (.ref 12) (.ref 30) (.imm 0)]
def machineProc44216 : Proc Load := ⟨2, native44216, (.ldr 31), 272⟩
def vmProc44216 : Proc Arg := ⟨2, source44216, (.ref 31), 272⟩
theorem checked44216 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native44216 (.ldr 31) =
      (vm calls (.ref 31) source44216 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native44216 (.ldr 31)
    source44216 (.ref 31) rfl rfl
#print axioms checked44216

def native44824 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 68 []), .pair .eq (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 0) (.wide 136 []), .pair .eq (.ldr 3) (.wide 0 []), .sel (.ldr 4) (.wide 0 []) (.wide 1 []), .sel (.ldr 2) (.ldr 5) (.wide 0 [])]
def source44824 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 68), .pair .eq (.ref 1) (.imm 0), .pair .bit_and (.ref 0) (.imm 136), .pair .eq (.ref 3) (.imm 0), .sel (.ref 4) (.imm 0) (.imm 1), .sel (.ref 2) (.ref 5) (.imm 0)]
def machineProc44824 : Proc Load := ⟨1, native44824, (.ldr 6), 64⟩
def vmProc44824 : Proc Arg := ⟨1, source44824, (.ref 6), 64⟩
theorem checked44824 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native44824 (.ldr 6) =
      (vm calls (.ref 6) source44824 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native44824 (.ldr 6)
    source44824 (.ref 6) rfl rfl
#print axioms checked44824

def native44972 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 24 []), .pair .eq (.ldr 2) (.wide 0 []), .pair .eq (.ldr 2) (.wide 127 []), .pair .ge (.ldr 2) (.wide 224 []), .pair .ushr (.ldr 1) (.wide 16 []), .pair .eq (.ldr 6) (.wide 43518 []), .sel (.ldr 7) (.wide 0 []) (.wide 1 []), .sel (.ldr 5) (.wide 0 []) (.ldr 8), .sel (.ldr 4) (.wide 0 []) (.ldr 9), .sel (.ldr 3) (.wide 0 []) (.ldr 10)]
def source44972 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 24), .pair .eq (.ref 2) (.imm 0), .pair .eq (.ref 2) (.imm 127), .pair .ge (.ref 2) (.imm 224), .pair .ushr (.ref 1) (.imm 16), .pair .eq (.ref 6) (.imm 43518), .sel (.ref 7) (.imm 0) (.imm 1), .sel (.ref 5) (.imm 0) (.ref 8), .sel (.ref 4) (.imm 0) (.ref 9), .sel (.ref 3) (.imm 0) (.ref 10)]
def machineProc44972 : Proc Load := ⟨1, native44972, (.ldr 11), 112⟩
def vmProc44972 : Proc Arg := ⟨1, source44972, (.ref 11), 112⟩
theorem checked44972 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native44972 (.ldr 11) =
      (vm calls (.ref 11) source44972 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native44972 (.ldr 11)
    source44972 (.ref 11) rfl rfl
#print axioms checked44972

def native45228 : List (Row Load) := [.pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 0) (.ldr 4), .pair .bit_and (.ldr 0) (.ldr 2), .pair .bit_and (.ldr 1) (.ldr 2), .pair .eq (.ldr 6) (.ldr 7), .pair .eq (.ldr 5) (.wide 0 []), .pair .eq (.ldr 5) (.ldr 4), .sel (.ldr 10) (.wide 0 []) (.wide 1 []), .sel (.ldr 9) (.wide 0 []) (.ldr 11), .sel (.ldr 8) (.ldr 12) (.wide 0 [])]
def source45228 : List (Row Arg) := [.pair .bit_and (.ref 2) (.imm 4294967295), .pair .bit_xor (.ref 3) (.imm 4294967295), .pair .bit_and (.ref 0) (.ref 4), .pair .bit_and (.ref 0) (.ref 2), .pair .bit_and (.ref 1) (.ref 2), .pair .eq (.ref 6) (.ref 7), .pair .eq (.ref 5) (.imm 0), .pair .eq (.ref 5) (.ref 4), .sel (.ref 10) (.imm 0) (.imm 1), .sel (.ref 9) (.imm 0) (.ref 11), .sel (.ref 8) (.ref 12) (.imm 0)]
def machineProc45228 : Proc Load := ⟨3, native45228, (.ldr 13), 128⟩
def vmProc45228 : Proc Arg := ⟨3, source45228, (.ref 13), 128⟩
theorem checked45228 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native45228 (.ldr 13) =
      (vm calls (.ref 13) source45228 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native45228 (.ldr 13)
    source45228 (.ref 13) rfl rfl
#print axioms checked45228

def native45484 : List (Row Load) := [.pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 4) (.wide 1 []), .pair .bit_and (.ldr 4) (.ldr 5), .pair .eq (.ldr 6) (.wide 0 []), .pair .ge (.ldr 4) (.wide 3 []), .pair .le (.ldr 4) (.wide 65535 [⟨1, 255⟩]), .sel (.ldr 8) (.ldr 9) (.wide 0 []), .call 44972 [(.ldr 0)], .call 44972 [(.ldr 2)], .pair .bit_and (.ldr 11) (.ldr 12), .call 45228 [(.ldr 0), (.ldr 0), (.ldr 3)], .call 45228 [(.ldr 2), (.ldr 0), (.ldr 3)], .pair .bit_and (.ldr 14) (.ldr 15), .pair .bit_and (.ldr 13) (.ldr 16), .pair .eq (.ldr 17) (.wide 1 []), .pair .eq (.ldr 0) (.ldr 2), .sel (.ldr 19) (.wide 0 []) (.wide 1 []), .sel (.ldr 18) (.ldr 20) (.wide 0 []), .sel (.ldr 10) (.ldr 21) (.wide 0 []), .sel (.ldr 7) (.ldr 22) (.wide 0 [])]
def source45484 : List (Row Arg) := [.pair .bit_and (.ref 1) (.imm 4294967295), .pair .bit_xor (.ref 3) (.imm 4294967295), .pair .wadd (.ref 4) (.imm 1), .pair .bit_and (.ref 4) (.ref 5), .pair .eq (.ref 6) (.imm 0), .pair .ge (.ref 4) (.imm 3), .pair .le (.ref 4) (.imm 16777215), .sel (.ref 8) (.ref 9) (.imm 0), .call 44972 [(.ref 0)], .call 44972 [(.ref 2)], .pair .bit_and (.ref 11) (.ref 12), .call 45228 [(.ref 0), (.ref 0), (.ref 3)], .call 45228 [(.ref 2), (.ref 0), (.ref 3)], .pair .bit_and (.ref 14) (.ref 15), .pair .bit_and (.ref 13) (.ref 16), .pair .eq (.ref 17) (.imm 1), .pair .eq (.ref 0) (.ref 2), .sel (.ref 19) (.imm 0) (.imm 1), .sel (.ref 18) (.ref 20) (.imm 0), .sel (.ref 10) (.ref 21) (.imm 0), .sel (.ref 7) (.ref 22) (.imm 0)]
def machineProc45484 : Proc Load := ⟨3, native45484, (.ldr 23), 208⟩
def vmProc45484 : Proc Arg := ⟨3, source45484, (.ref 23), 208⟩
theorem checked45484 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native45484 (.ldr 23) =
      (vm calls (.ref 23) source45484 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native45484 (.ldr 23)
    source45484 (.ref 23) rfl rfl
#print axioms checked45484

def native45944 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .ushr (.ldr 1) (.wide 32 []), .pair .ushr (.ldr 2) (.wide 32 []), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 8) (.ldr 10), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 9) (.ldr 12), .pair .ushr (.ldr 3) (.wide 32 []), .pair .bit_and (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 14) (.ldr 15), .sel (.ldr 13) (.ldr 16) (.wide 0 []), .sel (.ldr 11) (.ldr 17) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 19) (.wide 15 []), .pair .eq (.ldr 20) (.wide 15 []), .call 44972 [(.ldr 8)], .pair .eq (.ldr 22) (.wide 1 []), .call 44972 [(.ldr 9)], .pair .eq (.ldr 24) (.wide 1 []), .sel (.ldr 23) (.ldr 25) (.wide 0 []), .sel (.ldr 21) (.ldr 26) (.wide 0 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .eq (.ldr 7) (.wide 2 []), .sel (.ldr 29) (.wide 2 []) (.wide 0 []), .pair .eq (.ldr 5) (.wide 2 []), .pair .eq (.ldr 7) (.wide 5 []), .sel (.ldr 18) (.wide 3 []) (.wide 0 []), .sel (.ldr 32) (.ldr 33) (.wide 0 []), .sel (.ldr 31) (.ldr 34) (.wide 0 []), .sel (.ldr 28) (.ldr 30) (.ldr 35), .sel (.ldr 27) (.ldr 36) (.wide 0 [])]
def source45944 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 6) (.imm 255), .pair .ushr (.ref 1) (.imm 32), .pair .ushr (.ref 2) (.imm 32), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .eq (.ref 8) (.ref 10), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .eq (.ref 9) (.ref 12), .pair .ushr (.ref 3) (.imm 32), .pair .bit_and (.ref 3) (.imm 4294967295), .pair .eq (.ref 14) (.ref 15), .sel (.ref 13) (.ref 16) (.imm 0), .sel (.ref 11) (.ref 17) (.imm 0), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 19) (.imm 15), .pair .eq (.ref 20) (.imm 15), .call 44972 [(.ref 8)], .pair .eq (.ref 22) (.imm 1), .call 44972 [(.ref 9)], .pair .eq (.ref 24) (.imm 1), .sel (.ref 23) (.ref 25) (.imm 0), .sel (.ref 21) (.ref 26) (.imm 0), .pair .eq (.ref 5) (.imm 1), .pair .eq (.ref 7) (.imm 2), .sel (.ref 29) (.imm 2) (.imm 0), .pair .eq (.ref 5) (.imm 2), .pair .eq (.ref 7) (.imm 5), .sel (.ref 18) (.imm 3) (.imm 0), .sel (.ref 32) (.ref 33) (.imm 0), .sel (.ref 31) (.ref 34) (.imm 0), .sel (.ref 28) (.ref 30) (.ref 35), .sel (.ref 27) (.ref 36) (.imm 0)]
def machineProc45944 : Proc Load := ⟨4, native45944, (.ldr 37), 320⟩
def vmProc45944 : Proc Arg := ⟨4, source45944, (.ref 37), 320⟩
theorem checked45944 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 320 native45944 (.ldr 37) =
      (vm calls (.ref 37) source45944 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 320 native45944 (.ldr 37)
    source45944 (.ref 37) rfl rfl
#print axioms checked45944

def native46660 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 2) (.ldr 3), .sel (.ldr 4) (.wide 1 []) (.wide 0 [])]
def source46660 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .eq (.ref 2) (.ref 3), .sel (.ref 4) (.imm 1) (.imm 0)]
def machineProc46660 : Proc Load := ⟨2, native46660, (.ldr 5), 64⟩
def vmProc46660 : Proc Arg := ⟨2, source46660, (.ref 5), 64⟩
theorem checked46660 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native46660 (.ldr 5) =
      (vm calls (.ref 5) source46660 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native46660 (.ldr 5)
    source46660 (.ref 5) rfl rfl
#print axioms checked46660

def native46776 : List (Row Load) := [.pair .wsub (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 3) (.wide 0 []), .pair .lt (.ldr 3) (.wide 65535 []), .sel (.ldr 5) (.wide 1 []) (.wide 2 []), .sel (.ldr 4) (.wide 0 []) (.ldr 6)]
def source46776 : List (Row Arg) := [.pair .wsub (.ref 0) (.ref 1), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .eq (.ref 3) (.imm 0), .pair .lt (.ref 3) (.imm 65535), .sel (.ref 5) (.imm 1) (.imm 2), .sel (.ref 4) (.imm 0) (.ref 6)]
def machineProc46776 : Proc Load := ⟨2, native46776, (.ldr 7), 80⟩
def vmProc46776 : Proc Arg := ⟨2, source46776, (.ref 7), 80⟩
theorem checked46776 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native46776 (.ldr 7) =
      (vm calls (.ref 7) source46776 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native46776 (.ldr 7)
    source46776 (.ref 7) rfl rfl
#print axioms checked46776

def native46932 : List (Row Load) := [.pair .wsub (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65535⟩]), .pair .wsub (.ldr 2) (.ldr 1), .pair .bit_and (.ldr 6) (.wide 65535 [⟨1, 65535⟩]), .pair .wsub (.ldr 1) (.ldr 0), .pair .bit_and (.ldr 8) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 5) (.wide 0 []), .pair .le (.ldr 5) (.ldr 7), .pair .le (.ldr 9) (.ldr 3), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 11) (.wide 3 []) (.ldr 13), .sel (.ldr 10) (.wide 2 []) (.ldr 14)]
def source46932 : List (Row Arg) := [.pair .wsub (.ref 0) (.ref 1), .pair .bit_and (.ref 4) (.imm 4294967295), .pair .wsub (.ref 2) (.ref 1), .pair .bit_and (.ref 6) (.imm 4294967295), .pair .wsub (.ref 1) (.ref 0), .pair .bit_and (.ref 8) (.imm 4294967295), .pair .eq (.ref 5) (.imm 0), .pair .le (.ref 5) (.ref 7), .pair .le (.ref 9) (.ref 3), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 11) (.imm 3) (.ref 13), .sel (.ref 10) (.imm 2) (.ref 14)]
def machineProc46932 : Proc Load := ⟨4, native46932, (.ldr 15), 144⟩
def vmProc46932 : Proc Arg := ⟨4, source46932, (.ref 15), 144⟩
theorem checked46932 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native46932 (.ldr 15) =
      (vm calls (.ref 15) source46932 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native46932 (.ldr 15)
    source46932 (.ref 15) rfl rfl
#print axioms checked46932

def native47212 : List (Row Load) := [.pair .ushr (.ldr 3) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .ushr (.ldr 3) (.wide 1 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .eq (.ldr 8) (.wide 1 []), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 9) (.wide 0 []) (.wide 3 []), .pair .bit_or (.ldr 11) (.wide 2048 []), .sel (.ldr 9) (.wide 0 []) (.wide 3 []), .sel (.ldr 10) (.ldr 12) (.ldr 13), .pair .bit_or (.ldr 0) (.wide 2048 []), .sel (.ldr 10) (.ldr 15) (.ldr 0), .sel (.ldr 10) (.wide 1283 []) (.wide 2 []), .pair .gt (.ldr 2) (.wide 0 []), .pair .bit_or (.ldr 0) (.wide 768 []), .pair .eq (.ldr 0) (.wide 3 []), .sel (.ldr 20) (.wide 256 []) (.wide 1026 []), .sel (.ldr 6) (.ldr 19) (.ldr 21), .pair .eq (.ldr 0) (.wide 3 []), .sel (.ldr 23) (.ldr 14) (.ldr 17), .sel (.ldr 6) (.ldr 16) (.ldr 24), .sel (.ldr 18) (.ldr 22) (.ldr 25)]
def source47212 : List (Row Arg) := [.pair .ushr (.ref 3) (.imm 0), .pair .bit_and (.ref 4) (.imm 1), .pair .eq (.ref 5) (.imm 1), .pair .ushr (.ref 3) (.imm 1), .pair .bit_and (.ref 7) (.imm 1), .pair .eq (.ref 8) (.imm 1), .pair .eq (.ref 1) (.imm 1), .sel (.ref 9) (.imm 0) (.imm 3), .pair .bit_or (.ref 11) (.imm 2048), .sel (.ref 9) (.imm 0) (.imm 3), .sel (.ref 10) (.ref 12) (.ref 13), .pair .bit_or (.ref 0) (.imm 2048), .sel (.ref 10) (.ref 15) (.ref 0), .sel (.ref 10) (.imm 1283) (.imm 2), .pair .gt (.ref 2) (.imm 0), .pair .bit_or (.ref 0) (.imm 768), .pair .eq (.ref 0) (.imm 3), .sel (.ref 20) (.imm 256) (.imm 1026), .sel (.ref 6) (.ref 19) (.ref 21), .pair .eq (.ref 0) (.imm 3), .sel (.ref 23) (.ref 14) (.ref 17), .sel (.ref 6) (.ref 16) (.ref 24), .sel (.ref 18) (.ref 22) (.ref 25)]
def machineProc47212 : Proc Load := ⟨4, native47212, (.ldr 26), 224⟩
def vmProc47212 : Proc Arg := ⟨4, source47212, (.ref 26), 224⟩
theorem checked47212 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native47212 (.ldr 26) =
      (vm calls (.ref 26) source47212 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native47212 (.ldr 26)
    source47212 (.ref 26) rfl rfl
#print axioms checked47212

def native47724 : List (Row Load) := [.pair .bit_or (.ldr 0) (.wide 1792 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 4 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .eq (.ldr 8) (.wide 0 []), .sel (.ldr 6) (.ldr 9) (.wide 0 []), .sel (.ldr 5) (.ldr 10) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 2 []), .pair .bit_and (.ldr 12) (.wide 1 []), .pair .eq (.ldr 13) (.wide 1 []), .pair .eq (.ldr 2) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 16) (.ldr 4) (.ldr 0), .sel (.ldr 15) (.wide 0 []) (.ldr 17), .pair .ushr (.ldr 1) (.wide 1 []), .pair .bit_and (.ldr 19) (.wide 1 []), .pair .eq (.ldr 20) (.wide 1 []), .pair .bit_or (.ldr 0) (.wide 1536 []), .sel (.ldr 11) (.ldr 22) (.ldr 4), .sel (.ldr 21) (.ldr 23) (.ldr 0), .sel (.ldr 14) (.ldr 18) (.ldr 24)]
def source47724 : List (Row Arg) := [.pair .bit_or (.ref 0) (.imm 1792), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 3) (.imm 1), .pair .ushr (.ref 1) (.imm 4), .pair .bit_and (.ref 7) (.imm 1), .pair .eq (.ref 8) (.imm 0), .sel (.ref 6) (.ref 9) (.imm 0), .sel (.ref 5) (.ref 10) (.imm 0), .pair .ushr (.ref 1) (.imm 2), .pair .bit_and (.ref 12) (.imm 1), .pair .eq (.ref 13) (.imm 1), .pair .eq (.ref 2) (.imm 0), .pair .eq (.ref 2) (.imm 1), .sel (.ref 16) (.ref 4) (.ref 0), .sel (.ref 15) (.imm 0) (.ref 17), .pair .ushr (.ref 1) (.imm 1), .pair .bit_and (.ref 19) (.imm 1), .pair .eq (.ref 20) (.imm 1), .pair .bit_or (.ref 0) (.imm 1536), .sel (.ref 11) (.ref 22) (.ref 4), .sel (.ref 21) (.ref 23) (.ref 0), .sel (.ref 14) (.ref 18) (.ref 24)]
def machineProc47724 : Proc Load := ⟨4, native47724, (.ldr 25), 224⟩
def vmProc47724 : Proc Arg := ⟨4, source47724, (.ref 25), 224⟩
theorem checked47724 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native47724 (.ldr 25) =
      (vm calls (.ref 25) source47724 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native47724 (.ldr 25)
    source47724 (.ref 25) rfl rfl
#print axioms checked47724

def native48200 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 8) (.wide 65535 []), .pair .gt (.ldr 9) (.wide 0 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 10) (.wide 1 []) (.ldr 11), .pair .eq (.ldr 5) (.wide 1 []), .sel (.ldr 13) (.wide 2 []) (.ldr 5), .pair .bit_or (.ldr 5) (.wide 768 []), .pair .bit_or (.ldr 5) (.wide 1792 []), .sel (.ldr 12) (.ldr 15) (.ldr 16), .sel (.ldr 13) (.wide 1793 []) (.ldr 17), .pair .bit_or (.ldr 14) (.wide 768 []), .sel (.ldr 12) (.ldr 19) (.ldr 14), .pair .eq (.ldr 1) (.wide 0 []), .call 47212 [(.ldr 14), (.ldr 7), (.ldr 9), (.ldr 3)], .sel (.ldr 21) (.ldr 22) (.ldr 20), .pair .eq (.ldr 1) (.wide 2 []), .pair .eq (.ldr 2) (.wide 3 []), .sel (.ldr 25) (.ldr 23) (.wide 1 []), .pair .eq (.ldr 2) (.wide 0 []), .pair .bit_or (.ldr 5) (.wide 1792 []), .sel (.ldr 27) (.ldr 28) (.ldr 23), .sel (.ldr 13) (.ldr 26) (.ldr 29), .sel (.ldr 24) (.ldr 18) (.ldr 30)]
def source48200 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 8) (.imm 65535), .pair .gt (.ref 9) (.imm 0), .pair .eq (.ref 7) (.imm 1), .sel (.ref 10) (.imm 1) (.ref 11), .pair .eq (.ref 5) (.imm 1), .sel (.ref 13) (.imm 2) (.ref 5), .pair .bit_or (.ref 5) (.imm 768), .pair .bit_or (.ref 5) (.imm 1792), .sel (.ref 12) (.ref 15) (.ref 16), .sel (.ref 13) (.imm 1793) (.ref 17), .pair .bit_or (.ref 14) (.imm 768), .sel (.ref 12) (.ref 19) (.ref 14), .pair .eq (.ref 1) (.imm 0), .call 47212 [(.ref 14), (.ref 7), (.ref 9), (.ref 3)], .sel (.ref 21) (.ref 22) (.ref 20), .pair .eq (.ref 1) (.imm 2), .pair .eq (.ref 2) (.imm 3), .sel (.ref 25) (.ref 23) (.imm 1), .pair .eq (.ref 2) (.imm 0), .pair .bit_or (.ref 5) (.imm 1792), .sel (.ref 27) (.ref 28) (.ref 23), .sel (.ref 13) (.ref 26) (.ref 29), .sel (.ref 24) (.ref 18) (.ref 30)]
def machineProc48200 : Proc Load := ⟨4, native48200, (.ldr 31), 272⟩
def vmProc48200 : Proc Arg := ⟨4, source48200, (.ref 31), 272⟩
theorem checked48200 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native48200 (.ldr 31) =
      (vm calls (.ref 31) source48200 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native48200 (.ldr 31)
    source48200 (.ref 31) rfl rfl
#print axioms checked48200

def native48808 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 16 []), .pair .lt (.ldr 2) (.wide 2 []), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .eq (.ldr 7) (.wide 1 []), .pair .eq (.ldr 3) (.wide 3 []), .pair .gt (.ldr 3) (.wide 0 []), .sel (.ldr 8) (.ldr 9) (.ldr 10), .sel (.ldr 5) (.ldr 11) (.wide 0 []), .sel (.ldr 4) (.ldr 12) (.wide 0 []), .pair .eq (.ldr 2) (.wide 0 []), .sel (.ldr 13) (.ldr 14) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 16) (.wide 65535 [⟨1, 255⟩]), .pair .eq (.ldr 17) (.wide 0 []), .pair .ge (.ldr 3) (.wide 2 []), .sel (.ldr 15) (.ldr 19) (.wide 0 []), .pair .eq (.ldr 3) (.wide 2 []), .sel (.ldr 18) (.ldr 21) (.wide 0 []), .sel (.ldr 15) (.ldr 22) (.wide 0 []), .sel (.ldr 15) (.wide 1 []) (.wide 0 []), .sel (.ldr 20) (.wide 2 []) (.wide 0 []), .pair .bit_or (.ldr 24) (.ldr 25), .pair .eq (.ldr 3) (.wide 3 []), .sel (.ldr 27) (.wide 4 []) (.wide 0 []), .sel (.ldr 13) (.ldr 28) (.wide 0 []), .sel (.ldr 23) (.wide 8 []) (.wide 0 []), .pair .bit_or (.ldr 29) (.ldr 30), .pair .bit_or (.ldr 26) (.ldr 31)]
def source48808 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 16), .pair .lt (.ref 2) (.imm 2), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 6) (.imm 255), .pair .eq (.ref 7) (.imm 1), .pair .eq (.ref 3) (.imm 3), .pair .gt (.ref 3) (.imm 0), .sel (.ref 8) (.ref 9) (.ref 10), .sel (.ref 5) (.ref 11) (.imm 0), .sel (.ref 4) (.ref 12) (.imm 0), .pair .eq (.ref 2) (.imm 0), .sel (.ref 13) (.ref 14) (.imm 0), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 16) (.imm 16777215), .pair .eq (.ref 17) (.imm 0), .pair .ge (.ref 3) (.imm 2), .sel (.ref 15) (.ref 19) (.imm 0), .pair .eq (.ref 3) (.imm 2), .sel (.ref 18) (.ref 21) (.imm 0), .sel (.ref 15) (.ref 22) (.imm 0), .sel (.ref 15) (.imm 1) (.imm 0), .sel (.ref 20) (.imm 2) (.imm 0), .pair .bit_or (.ref 24) (.ref 25), .pair .eq (.ref 3) (.imm 3), .sel (.ref 27) (.imm 4) (.imm 0), .sel (.ref 13) (.ref 28) (.imm 0), .sel (.ref 23) (.imm 8) (.imm 0), .pair .bit_or (.ref 29) (.ref 30), .pair .bit_or (.ref 26) (.ref 31)]
def machineProc48808 : Proc Load := ⟨4, native48808, (.ldr 32), 272⟩
def vmProc48808 : Proc Arg := ⟨4, source48808, (.ref 32), 272⟩
theorem checked48808 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native48808 (.ldr 32) =
      (vm calls (.ref 32) source48808 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native48808 (.ldr 32)
    source48808 (.ref 32) rfl rfl
#print axioms checked48808

def native49452 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 8) (.wide 65535 []), .pair .ushr (.ldr 1) (.wide 32 []), .pair .ushr (.ldr 2) (.wide 32 []), .pair .bit_and (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 7) (.wide 22 []), .pair .eq (.ldr 13) (.wide 16 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .bit_or (.ldr 9) (.ldr 15), .pair .eq (.ldr 16) (.wide 0 []), .pair .wadd (.ldr 2) (.wide 65535 []), .call 46660 [(.ldr 1), (.ldr 18)], .sel (.ldr 17) (.ldr 19) (.wide 0 []), .sel (.ldr 14) (.ldr 20) (.wide 0 []), .pair .eq (.ldr 21) (.wide 1 []), .call 46776 [(.ldr 1), (.ldr 2)], .sel (.ldr 22) (.wide 1 []) (.ldr 23), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 25) (.wide 65535 []), .call 46932 [(.ldr 10), (.ldr 12), (.ldr 11), (.ldr 26)], .pair .bit_and (.ldr 7) (.wide 1 []), .pair .shl (.ldr 28) (.wide 8 []), .pair .bit_or (.ldr 5) (.ldr 29), .pair .shl (.ldr 9) (.wide 16 []), .pair .bit_or (.ldr 30) (.ldr 31), .pair .ushr (.ldr 3) (.wide 32 []), .pair .bit_and (.ldr 33) (.wide 1 []), .call 46660 [(.ldr 10), (.ldr 11)], .pair .shl (.ldr 35) (.wide 1 []), .pair .bit_or (.ldr 34) (.ldr 36), .pair .ushr (.ldr 7) (.wide 2 []), .pair .bit_and (.ldr 38) (.wide 1 []), .pair .eq (.ldr 39) (.wide 1 []), .pair .bit_and (.ldr 7) (.wide 23 []), .pair .eq (.ldr 41) (.wide 2 []), .sel (.ldr 42) (.wide 513 [⟨1, 1⟩]) (.wide 256 []), .sel (.ldr 40) (.wide 0 []) (.ldr 43), .pair .eq (.ldr 13) (.wide 16 []), .call 48200 [(.ldr 32), (.ldr 24), (.ldr 27), (.ldr 37)], .pair .wadd (.ldr 1) (.wide 1 []), .call 46660 [(.ldr 47), (.ldr 2)], .call 47724 [(.ldr 5), (.ldr 7), (.ldr 24), (.ldr 48)], .sel (.ldr 45) (.ldr 46) (.ldr 49), .pair .eq (.ldr 5) (.wide 0 []), .call 48808 [(.ldr 32), (.ldr 13), (.ldr 24), (.ldr 27)], .pair .shl (.ldr 52) (.wide 16 []), .pair .bit_or (.ldr 50) (.ldr 53), .sel (.ldr 51) (.ldr 44) (.ldr 54)]
def source49452 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 6) (.imm 255), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 8) (.imm 65535), .pair .ushr (.ref 1) (.imm 32), .pair .ushr (.ref 2) (.imm 32), .pair .bit_and (.ref 3) (.imm 4294967295), .pair .bit_and (.ref 7) (.imm 22), .pair .eq (.ref 13) (.imm 16), .pair .bit_and (.ref 7) (.imm 1), .pair .bit_or (.ref 9) (.ref 15), .pair .eq (.ref 16) (.imm 0), .pair .wadd (.ref 2) (.imm 65535), .call 46660 [(.ref 1), (.ref 18)], .sel (.ref 17) (.ref 19) (.imm 0), .sel (.ref 14) (.ref 20) (.imm 0), .pair .eq (.ref 21) (.imm 1), .call 46776 [(.ref 1), (.ref 2)], .sel (.ref 22) (.imm 1) (.ref 23), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 25) (.imm 65535), .call 46932 [(.ref 10), (.ref 12), (.ref 11), (.ref 26)], .pair .bit_and (.ref 7) (.imm 1), .pair .shl (.ref 28) (.imm 8), .pair .bit_or (.ref 5) (.ref 29), .pair .shl (.ref 9) (.imm 16), .pair .bit_or (.ref 30) (.ref 31), .pair .ushr (.ref 3) (.imm 32), .pair .bit_and (.ref 33) (.imm 1), .call 46660 [(.ref 10), (.ref 11)], .pair .shl (.ref 35) (.imm 1), .pair .bit_or (.ref 34) (.ref 36), .pair .ushr (.ref 7) (.imm 2), .pair .bit_and (.ref 38) (.imm 1), .pair .eq (.ref 39) (.imm 1), .pair .bit_and (.ref 7) (.imm 23), .pair .eq (.ref 41) (.imm 2), .sel (.ref 42) (.imm 66049) (.imm 256), .sel (.ref 40) (.imm 0) (.ref 43), .pair .eq (.ref 13) (.imm 16), .call 48200 [(.ref 32), (.ref 24), (.ref 27), (.ref 37)], .pair .wadd (.ref 1) (.imm 1), .call 46660 [(.ref 47), (.ref 2)], .call 47724 [(.ref 5), (.ref 7), (.ref 24), (.ref 48)], .sel (.ref 45) (.ref 46) (.ref 49), .pair .eq (.ref 5) (.imm 0), .call 48808 [(.ref 32), (.ref 13), (.ref 24), (.ref 27)], .pair .shl (.ref 52) (.imm 16), .pair .bit_or (.ref 50) (.ref 53), .sel (.ref 51) (.ref 44) (.ref 54)]
def machineProc49452 : Proc Load := ⟨4, native49452, (.ldr 55), 464⟩
def vmProc49452 : Proc Arg := ⟨4, source49452, (.ref 55), 464⟩
theorem checked49452 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 464 native49452 (.ldr 55) =
      (vm calls (.ref 55) source49452 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 464 native49452 (.ldr 55)
    source49452 (.ref 55) rfl rfl
#print axioms checked49452

def native50480 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .shl (.ldr 1) (.wide 1 []), .pair .gt (.ldr 0) (.ldr 3), .sel (.ldr 4) (.wide 1 []) (.wide 0 []), .sel (.ldr 2) (.wide 0 []) (.ldr 5)]
def source50480 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .shl (.ref 1) (.imm 1), .pair .gt (.ref 0) (.ref 3), .sel (.ref 4) (.imm 1) (.imm 0), .sel (.ref 2) (.imm 0) (.ref 5)]
def machineProc50480 : Proc Load := ⟨2, native50480, (.ldr 6), 64⟩
def vmProc50480 : Proc Arg := ⟨2, source50480, (.ref 6), 64⟩
theorem checked50480 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native50480 (.ldr 6) =
      (vm calls (.ref 6) source50480 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native50480 (.ldr 6)
    source50480 (.ref 6) rfl rfl
#print axioms checked50480

def native50616 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .gt (.ldr 3) (.wide 0 []), .pair .shl (.ldr 3) (.wide 3 []), .pair .ge (.ldr 2) (.ldr 7), .sel (.ldr 6) (.ldr 8) (.wide 0 []), .sel (.ldr 9) (.wide 3 []) (.wide 4 []), .pair .ushr (.ldr 3) (.wide 3 []), .pair .lt (.ldr 2) (.ldr 11), .pair .shl (.ldr 3) (.wide 1 []), .pair .lt (.ldr 2) (.ldr 13), .pair .gt (.ldr 3) (.wide 0 []), .sel (.ldr 14) (.wide 3 []) (.wide 1 []), .sel (.ldr 12) (.wide 4 []) (.ldr 16), .sel (.ldr 15) (.ldr 17) (.wide 1 []), .pair .eq (.ldr 5) (.wide 0 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .eq (.ldr 5) (.wide 3 []), .pair .eq (.ldr 1) (.wide 0 []), .sel (.ldr 22) (.wide 2 []) (.ldr 10), .sel (.ldr 21) (.ldr 23) (.ldr 10), .sel (.ldr 20) (.ldr 18) (.ldr 24), .sel (.ldr 19) (.wide 0 []) (.ldr 25), .pair .ushr (.ldr 0) (.wide 9 []), .pair .bit_and (.ldr 27) (.wide 1 []), .pair .eq (.ldr 28) (.wide 0 []), .pair .eq (.ldr 5) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 31) (.wide 1 []), .pair .eq (.ldr 32) (.wide 1 []), .sel (.ldr 33) (.ldr 26) (.wide 4 []), .sel (.ldr 30) (.wide 4 []) (.ldr 34), .sel (.ldr 29) (.ldr 26) (.ldr 35)]
def source50616 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .gt (.ref 3) (.imm 0), .pair .shl (.ref 3) (.imm 3), .pair .ge (.ref 2) (.ref 7), .sel (.ref 6) (.ref 8) (.imm 0), .sel (.ref 9) (.imm 3) (.imm 4), .pair .ushr (.ref 3) (.imm 3), .pair .lt (.ref 2) (.ref 11), .pair .shl (.ref 3) (.imm 1), .pair .lt (.ref 2) (.ref 13), .pair .gt (.ref 3) (.imm 0), .sel (.ref 14) (.imm 3) (.imm 1), .sel (.ref 12) (.imm 4) (.ref 16), .sel (.ref 15) (.ref 17) (.imm 1), .pair .eq (.ref 5) (.imm 0), .pair .eq (.ref 5) (.imm 1), .pair .eq (.ref 5) (.imm 3), .pair .eq (.ref 1) (.imm 0), .sel (.ref 22) (.imm 2) (.ref 10), .sel (.ref 21) (.ref 23) (.ref 10), .sel (.ref 20) (.ref 18) (.ref 24), .sel (.ref 19) (.imm 0) (.ref 25), .pair .ushr (.ref 0) (.imm 9), .pair .bit_and (.ref 27) (.imm 1), .pair .eq (.ref 28) (.imm 0), .pair .eq (.ref 5) (.imm 0), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 31) (.imm 1), .pair .eq (.ref 32) (.imm 1), .sel (.ref 33) (.ref 26) (.imm 4), .sel (.ref 30) (.imm 4) (.ref 34), .sel (.ref 29) (.ref 26) (.ref 35)]
def machineProc50616 : Proc Load := ⟨4, native50616, (.ldr 36), 304⟩
def vmProc50616 : Proc Arg := ⟨4, source50616, (.ref 36), 304⟩
theorem checked50616 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 304 native50616 (.ldr 36) =
      (vm calls (.ref 36) source50616 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 304 native50616 (.ldr 36)
    source50616 (.ref 36) rfl rfl
#print axioms checked50616

def native51328 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 6) (.wide 65535 [⟨1, 255⟩]), .pair .ushr (.ldr 0) (.wide 32 []), .pair .wmul (.ldr 3) (.wide 5 []), .pair .ge (.ldr 1) (.ldr 9), .pair .wmul (.ldr 3) (.wide 10 []), .pair .ge (.ldr 2) (.ldr 11), .pair .ushr (.ldr 8) (.wide 13 []), .pair .wadd (.wide 20 []) (.ldr 13), .pair .wmul (.ldr 3) (.ldr 14), .pair .ge (.ldr 1) (.ldr 15), .pair .ushr (.ldr 7) (.wide 13 []), .pair .wadd (.wide 30 []) (.ldr 17), .pair .wmul (.ldr 3) (.ldr 18), .pair .ge (.ldr 1) (.ldr 19), .pair .le (.ldr 3) (.wide 0 []), .pair .eq (.ldr 5) (.wide 0 []), .pair .eq (.ldr 5) (.wide 1 []), .sel (.ldr 10) (.wide 1 []) (.wide 0 []), .pair .gt (.ldr 7) (.wide 0 []), .sel (.ldr 20) (.wide 2 []) (.wide 0 []), .sel (.ldr 16) (.wide 2 []) (.wide 0 []), .sel (.ldr 12) (.wide 2 []) (.ldr 27), .sel (.ldr 25) (.ldr 26) (.ldr 28), .sel (.ldr 23) (.ldr 24) (.ldr 29), .sel (.ldr 22) (.wide 0 []) (.ldr 30), .sel (.ldr 21) (.wide 0 []) (.ldr 31)]
def source51328 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 6) (.imm 16777215), .pair .ushr (.ref 0) (.imm 32), .pair .wmul (.ref 3) (.imm 5), .pair .ge (.ref 1) (.ref 9), .pair .wmul (.ref 3) (.imm 10), .pair .ge (.ref 2) (.ref 11), .pair .ushr (.ref 8) (.imm 13), .pair .wadd (.imm 20) (.ref 13), .pair .wmul (.ref 3) (.ref 14), .pair .ge (.ref 1) (.ref 15), .pair .ushr (.ref 7) (.imm 13), .pair .wadd (.imm 30) (.ref 17), .pair .wmul (.ref 3) (.ref 18), .pair .ge (.ref 1) (.ref 19), .pair .le (.ref 3) (.imm 0), .pair .eq (.ref 5) (.imm 0), .pair .eq (.ref 5) (.imm 1), .sel (.ref 10) (.imm 1) (.imm 0), .pair .gt (.ref 7) (.imm 0), .sel (.ref 20) (.imm 2) (.imm 0), .sel (.ref 16) (.imm 2) (.imm 0), .sel (.ref 12) (.imm 2) (.ref 27), .sel (.ref 25) (.ref 26) (.ref 28), .sel (.ref 23) (.ref 24) (.ref 29), .sel (.ref 22) (.imm 0) (.ref 30), .sel (.ref 21) (.imm 0) (.ref 31)]
def machineProc51328 : Proc Load := ⟨4, native51328, (.ldr 32), 272⟩
def vmProc51328 : Proc Arg := ⟨4, source51328, (.ref 32), 272⟩
theorem checked51328 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native51328 (.ldr 32) =
      (vm calls (.ref 32) source51328 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native51328 (.ldr 32)
    source51328 (.ref 32) rfl rfl
#print axioms checked51328

def native51932 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 3) (.wide 255 []), .pair .lt (.ldr 4) (.wide 5 []), .sel (.ldr 5) (.ldr 4) (.wide 5 []), .pair .le (.ldr 2) (.wide 0 []), .pair .ushr (.ldr 2) (.wide 2 []), .pair .shl (.ldr 8) (.ldr 6), .pair .lt (.ldr 1) (.ldr 9), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 11) (.wide 255 []), .pair .ge (.ldr 4) (.ldr 12), .sel (.ldr 13) (.wide 2 []) (.wide 1 []), .sel (.ldr 10) (.wide 0 []) (.ldr 14), .sel (.ldr 7) (.wide 0 []) (.ldr 15)]
def source51932 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 3) (.imm 255), .pair .lt (.ref 4) (.imm 5), .sel (.ref 5) (.ref 4) (.imm 5), .pair .le (.ref 2) (.imm 0), .pair .ushr (.ref 2) (.imm 2), .pair .shl (.ref 8) (.ref 6), .pair .lt (.ref 1) (.ref 9), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 11) (.imm 255), .pair .ge (.ref 4) (.ref 12), .sel (.ref 13) (.imm 2) (.imm 1), .sel (.ref 10) (.imm 0) (.ref 14), .sel (.ref 7) (.imm 0) (.ref 15)]
def machineProc51932 : Proc Load := ⟨3, native51932, (.ldr 16), 144⟩
def vmProc51932 : Proc Arg := ⟨3, source51932, (.ref 16), 144⟩
theorem checked51932 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native51932 (.ldr 16) =
      (vm calls (.ref 16) source51932 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native51932 (.ldr 16)
    source51932 (.ref 16) rfl rfl
#print axioms checked51932

def native52240 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .ushr (.ldr 2) (.wide 1 []), .pair .ge (.ldr 1) (.ldr 4), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.wide 1 []) (.ldr 6)]
def source52240 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .ushr (.ref 2) (.imm 1), .pair .ge (.ref 1) (.ref 4), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 3) (.imm 1) (.ref 6)]
def machineProc52240 : Proc Load := ⟨3, native52240, (.ldr 7), 80⟩
def vmProc52240 : Proc Arg := ⟨3, source52240, (.ref 7), 80⟩
theorem checked52240 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native52240 (.ldr 7) =
      (vm calls (.ref 7) source52240 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native52240 (.ldr 7)
    source52240 (.ref 7) rfl rfl
#print axioms checked52240

def native52380 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 6) (.wide 63 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 8) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 10) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 32 []), .pair .ushr (.ldr 2) (.wide 32 []), .pair .eq (.ldr 12) (.ldr 13), .call 46776 [(.ldr 1), (.ldr 2)], .pair .ushr (.ldr 7) (.wide 2 []), .pair .bit_and (.ldr 16) (.wide 1 []), .pair .eq (.ldr 17) (.wide 1 []), .pair .ushr (.ldr 7) (.wide 4 []), .pair .bit_and (.ldr 19) (.wide 1 []), .pair .eq (.ldr 20) (.wide 1 []), .sel (.ldr 21) (.wide 3 []) (.wide 0 []), .pair .eq (.ldr 7) (.wide 18 []), .pair .eq (.ldr 9) (.wide 0 []), .sel (.ldr 24) (.wide 1 []) (.wide 0 []), .sel (.ldr 23) (.ldr 25) (.wide 0 []), .sel (.ldr 18) (.ldr 22) (.ldr 26), .sel (.ldr 14) (.ldr 27) (.wide 0 []), .pair .eq (.ldr 15) (.wide 0 []), .pair .shl (.ldr 11) (.wide 8 []), .pair .bit_or (.wide 2 []) (.ldr 30), .pair .eq (.ldr 15) (.wide 1 []), .sel (.ldr 32) (.wide 4 []) (.wide 0 []), .sel (.ldr 29) (.ldr 31) (.ldr 33), .pair .gt (.ldr 9) (.wide 0 []), .pair .eq (.ldr 11) (.wide 1 []), .sel (.ldr 35) (.wide 1 []) (.ldr 36), .sel (.ldr 14) (.ldr 34) (.wide 0 []), .sel (.ldr 37) (.ldr 38) (.wide 0 []), .pair .eq (.ldr 15) (.wide 0 []), .sel (.ldr 40) (.wide 3 []) (.wide 0 []), .pair .bit_and (.ldr 7) (.wide 18 []), .pair .eq (.ldr 42) (.wide 16 []), .sel (.ldr 43) (.ldr 39) (.wide 0 []), .sel (.ldr 18) (.ldr 41) (.ldr 44), .pair .eq (.ldr 5) (.wide 1 []), .pair .eq (.ldr 5) (.wide 2 []), .sel (.ldr 47) (.ldr 45) (.wide 0 []), .sel (.ldr 46) (.ldr 28) (.ldr 48)]
def source52380 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 6) (.imm 63), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 8) (.imm 65535), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 10) (.imm 1), .pair .ushr (.ref 1) (.imm 32), .pair .ushr (.ref 2) (.imm 32), .pair .eq (.ref 12) (.ref 13), .call 46776 [(.ref 1), (.ref 2)], .pair .ushr (.ref 7) (.imm 2), .pair .bit_and (.ref 16) (.imm 1), .pair .eq (.ref 17) (.imm 1), .pair .ushr (.ref 7) (.imm 4), .pair .bit_and (.ref 19) (.imm 1), .pair .eq (.ref 20) (.imm 1), .sel (.ref 21) (.imm 3) (.imm 0), .pair .eq (.ref 7) (.imm 18), .pair .eq (.ref 9) (.imm 0), .sel (.ref 24) (.imm 1) (.imm 0), .sel (.ref 23) (.ref 25) (.imm 0), .sel (.ref 18) (.ref 22) (.ref 26), .sel (.ref 14) (.ref 27) (.imm 0), .pair .eq (.ref 15) (.imm 0), .pair .shl (.ref 11) (.imm 8), .pair .bit_or (.imm 2) (.ref 30), .pair .eq (.ref 15) (.imm 1), .sel (.ref 32) (.imm 4) (.imm 0), .sel (.ref 29) (.ref 31) (.ref 33), .pair .gt (.ref 9) (.imm 0), .pair .eq (.ref 11) (.imm 1), .sel (.ref 35) (.imm 1) (.ref 36), .sel (.ref 14) (.ref 34) (.imm 0), .sel (.ref 37) (.ref 38) (.imm 0), .pair .eq (.ref 15) (.imm 0), .sel (.ref 40) (.imm 3) (.imm 0), .pair .bit_and (.ref 7) (.imm 18), .pair .eq (.ref 42) (.imm 16), .sel (.ref 43) (.ref 39) (.imm 0), .sel (.ref 18) (.ref 41) (.ref 44), .pair .eq (.ref 5) (.imm 1), .pair .eq (.ref 5) (.imm 2), .sel (.ref 47) (.ref 45) (.imm 0), .sel (.ref 46) (.ref 28) (.ref 48)]
def machineProc52380 : Proc Load := ⟨4, native52380, (.ldr 49), 416⟩
def vmProc52380 : Proc Arg := ⟨4, source52380, (.ref 49), 416⟩
theorem checked52380 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 416 native52380 (.ldr 49) =
      (vm calls (.ref 49) source52380 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 416 native52380 (.ldr 49)
    source52380 (.ref 49) rfl rfl
#print axioms checked52380

def native53332 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 8 []), .pair .lt (.ldr 0) (.wide 16 []), .sel (.ldr 2) (.wide 12832 [⟨1, 12336⟩, ⟨2, 20256⟩, ⟨3, 3403⟩]) (.wide 10 []), .sel (.ldr 1) (.wide 21576 [⟨1, 20564⟩, ⟨2, 12591⟩, ⟨3, 12590⟩]) (.ldr 3), .pair .bit_and (.ldr 0) (.wide 7 []), .pair .shl (.ldr 5) (.wide 3 []), .pair .ushr (.ldr 4) (.ldr 6), .pair .bit_and (.ldr 7) (.wide 255 [])]
def source53332 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 8), .pair .lt (.ref 0) (.imm 16), .sel (.ref 2) (.imm 957946345412375072) (.imm 10), .sel (.ref 1) (.imm 3543824036068086856) (.ref 3), .pair .bit_and (.ref 0) (.imm 7), .pair .shl (.ref 5) (.imm 3), .pair .ushr (.ref 4) (.ref 6), .pair .bit_and (.ref 7) (.imm 255)]
def machineProc53332 : Proc Load := ⟨1, native53332, (.ldr 8), 80⟩
def vmProc53332 : Proc Arg := ⟨1, source53332, (.ref 8), 80⟩
theorem checked53332 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native53332 (.ldr 8) =
      (vm calls (.ref 8) source53332 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native53332 (.ldr 8)
    source53332 (.ref 8) rfl rfl
#print axioms checked53332

def native53536 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 8 []), .sel (.ldr 1) (.wide 28515 [⟨1, 29806⟩, ⟨2, 28261⟩, ⟨3, 11636⟩]) (.wide 25964 [⟨1, 26478⟩, ⟨2, 26740⟩]), .pair .bit_and (.ldr 0) (.wide 7 []), .pair .shl (.ldr 3) (.wide 3 []), .pair .ushr (.ldr 2) (.ldr 4), .pair .bit_and (.ldr 5) (.wide 255 [])]
def source53536 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 8), .sel (.ref 1) (.imm 3275364211029340003) (.imm 114849160783212), .pair .bit_and (.ref 0) (.imm 7), .pair .shl (.ref 3) (.imm 3), .pair .ushr (.ref 2) (.ref 4), .pair .bit_and (.ref 5) (.imm 255)]
def machineProc53536 : Proc Load := ⟨1, native53536, (.ldr 6), 64⟩
def vmProc53536 : Proc Arg := ⟨1, source53536, (.ref 6), 64⟩
theorem checked53536 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native53536 (.ldr 6) =
      (vm calls (.ref 6) source53536 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native53536 (.ldr 6)
    source53536 (.ref 6) rfl rfl
#print axioms checked53536

def native53692 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 8 []), .pair .lt (.ldr 0) (.wide 16 []), .sel (.ldr 2) (.wide 25901 [⟨1, 25454⟩, ⟨2, 25711⟩, ⟨3, 28265⟩]) (.wide 103 []), .sel (.ldr 1) (.wide 29300 [⟨1, 28257⟩, ⟨2, 26227⟩, ⟨3, 29285⟩]) (.ldr 3), .pair .bit_and (.ldr 0) (.wide 7 []), .pair .shl (.ldr 5) (.wide 3 []), .pair .ushr (.ldr 4) (.ldr 6), .pair .bit_and (.ldr 7) (.wide 255 [])]
def source53692 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 8), .pair .lt (.ref 0) (.imm 16), .sel (.ref 2) (.imm 7956000646299018541) (.imm 103), .sel (.ref 1) (.imm 8243107338930713204) (.ref 3), .pair .bit_and (.ref 0) (.imm 7), .pair .shl (.ref 5) (.imm 3), .pair .ushr (.ref 4) (.ref 6), .pair .bit_and (.ref 7) (.imm 255)]
def machineProc53692 : Proc Load := ⟨1, native53692, (.ldr 8), 80⟩
def vmProc53692 : Proc Arg := ⟨1, source53692, (.ref 8), 80⟩
theorem checked53692 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native53692 (.ldr 8) =
      (vm calls (.ref 8) source53692 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native53692 (.ldr 8)
    source53692 (.ref 8) rfl rfl
#print axioms checked53692

def native53896 : List (Row Load) := [.pair .ge (.ldr 0) (.ldr 1), .pair .le (.ldr 0) (.ldr 2), .sel (.ldr 4) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.ldr 5) (.wide 0 [])]
def source53896 : List (Row Arg) := [.pair .ge (.ref 0) (.ref 1), .pair .le (.ref 0) (.ref 2), .sel (.ref 4) (.imm 1) (.imm 0), .sel (.ref 3) (.ref 5) (.imm 0)]
def machineProc53896 : Proc Load := ⟨3, native53896, (.ldr 6), 64⟩
def vmProc53896 : Proc Arg := ⟨3, source53896, (.ref 6), 64⟩
theorem checked53896 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native53896 (.ldr 6) =
      (vm calls (.ref 6) source53896 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native53896 (.ldr 6)
    source53896 (.ref 6) rfl rfl
#print axioms checked53896

def native54020 : List (Row Load) := [.call 53896 [(.ldr 0), (.wide 65 []), (.wide 90 [])], .pair .eq (.ldr 1) (.wide 1 []), .pair .bit_or (.ldr 0) (.wide 32 []), .sel (.ldr 2) (.ldr 3) (.ldr 0)]
def source54020 : List (Row Arg) := [.call 53896 [(.ref 0), (.imm 65), (.imm 90)], .pair .eq (.ref 1) (.imm 1), .pair .bit_or (.ref 0) (.imm 32), .sel (.ref 2) (.ref 3) (.ref 0)]
def machineProc54020 : Proc Load := ⟨1, native54020, (.ldr 4), 48⟩
def vmProc54020 : Proc Arg := ⟨1, source54020, (.ref 4), 48⟩
theorem checked54020 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native54020 (.ldr 4) =
      (vm calls (.ref 4) source54020 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native54020 (.ldr 4)
    source54020 (.ref 4) rfl rfl
#print axioms checked54020

def native54132 : List (Row Load) := [.call 54020 [(.ldr 0)], .call 53896 [(.ldr 1), (.wide 97 []), (.wide 122 [])], .call 53896 [(.ldr 1), (.wide 48 []), (.wide 57 [])], .pair .bit_or (.ldr 2) (.ldr 3)]
def source54132 : List (Row Arg) := [.call 54020 [(.ref 0)], .call 53896 [(.ref 1), (.imm 97), (.imm 122)], .call 53896 [(.ref 1), (.imm 48), (.imm 57)], .pair .bit_or (.ref 2) (.ref 3)]
def machineProc54132 : Proc Load := ⟨1, native54132, (.ldr 4), 48⟩
def vmProc54132 : Proc Arg := ⟨1, source54132, (.ref 4), 48⟩
theorem checked54132 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native54132 (.ldr 4) =
      (vm calls (.ref 4) source54132 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native54132 (.ldr 4)
    source54132 (.ref 4) rfl rfl
#print axioms checked54132

def native54240 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 4 []), .pair .bit_and (.ldr 2) (.wide 255 []), .call 54020 [(.ldr 1)], .call 54132 [(.ldr 1)], .pair .eq (.ldr 1) (.wide 45 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .pair .bit_or (.ldr 5) (.ldr 7), .call 53536 [(.ldr 3)], .pair .eq (.ldr 4) (.ldr 9), .pair .lt (.ldr 3) (.wide 14 []), .pair .ushr (.ldr 0) (.wide 12 []), .pair .bit_and (.ldr 12) (.wide 1 []), .sel (.ldr 11) (.ldr 13) (.wide 0 []), .sel (.ldr 10) (.ldr 14) (.wide 0 []), .call 53692 [(.ldr 3)], .pair .eq (.ldr 4) (.ldr 16), .pair .lt (.ldr 3) (.wide 17 []), .pair .ushr (.ldr 0) (.wide 13 []), .pair .bit_and (.ldr 19) (.wide 1 []), .sel (.ldr 18) (.ldr 20) (.wide 0 []), .sel (.ldr 17) (.ldr 21) (.wide 0 []), .pair .bit_and (.ldr 0) (.wide 49152 [⟨1, 65535⟩, ⟨2, 65535⟩]), .pair .eq (.ldr 3) (.wide 14 []), .pair .ushr (.ldr 0) (.wide 12 []), .pair .bit_and (.ldr 25) (.wide 1 []), .sel (.ldr 24) (.ldr 26) (.wide 0 []), .pair .eq (.ldr 3) (.wide 17 []), .pair .ushr (.ldr 0) (.wide 13 []), .pair .bit_and (.ldr 29) (.wide 1 []), .sel (.ldr 28) (.ldr 30) (.wide 0 []), .pair .eq (.ldr 31) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 14 []), .pair .bit_and (.ldr 33) (.wide 1 []), .pair .bit_and (.ldr 27) (.ldr 34), .pair .eq (.ldr 35) (.wide 1 []), .pair .bit_or (.wide 3 []) (.ldr 23), .pair .shl (.ldr 27) (.wide 12 []), .pair .bit_or (.ldr 37) (.ldr 38), .sel (.ldr 36) (.wide 15 []) (.ldr 39), .sel (.ldr 32) (.wide 15 []) (.ldr 40), .pair .eq (.ldr 1) (.wide 58 []), .pair .gt (.ldr 3) (.wide 0 []), .sel (.ldr 43) (.ldr 41) (.wide 15 []), .pair .eq (.ldr 8) (.wide 1 []), .pair .lt (.ldr 3) (.wide 60 []), .pair .bit_or (.wide 2 []) (.ldr 23), .pair .wadd (.ldr 3) (.wide 1 []), .pair .shl (.ldr 48) (.wide 4 []), .pair .bit_or (.ldr 47) (.ldr 49), .pair .shl (.ldr 15) (.wide 12 []), .pair .shl (.ldr 22) (.wide 13 []), .pair .bit_or (.ldr 51) (.ldr 52), .pair .bit_or (.ldr 50) (.ldr 53), .sel (.ldr 46) (.ldr 54) (.wide 15 []), .sel (.ldr 45) (.ldr 55) (.wide 15 []), .sel (.ldr 42) (.ldr 44) (.ldr 56)]
def source54240 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 4), .pair .bit_and (.ref 2) (.imm 255), .call 54020 [(.ref 1)], .call 54132 [(.ref 1)], .pair .eq (.ref 1) (.imm 45), .sel (.ref 6) (.imm 1) (.imm 0), .pair .bit_or (.ref 5) (.ref 7), .call 53536 [(.ref 3)], .pair .eq (.ref 4) (.ref 9), .pair .lt (.ref 3) (.imm 14), .pair .ushr (.ref 0) (.imm 12), .pair .bit_and (.ref 12) (.imm 1), .sel (.ref 11) (.ref 13) (.imm 0), .sel (.ref 10) (.ref 14) (.imm 0), .call 53692 [(.ref 3)], .pair .eq (.ref 4) (.ref 16), .pair .lt (.ref 3) (.imm 17), .pair .ushr (.ref 0) (.imm 13), .pair .bit_and (.ref 19) (.imm 1), .sel (.ref 18) (.ref 20) (.imm 0), .sel (.ref 17) (.ref 21) (.imm 0), .pair .bit_and (.ref 0) (.imm 281474976694272), .pair .eq (.ref 3) (.imm 14), .pair .ushr (.ref 0) (.imm 12), .pair .bit_and (.ref 25) (.imm 1), .sel (.ref 24) (.ref 26) (.imm 0), .pair .eq (.ref 3) (.imm 17), .pair .ushr (.ref 0) (.imm 13), .pair .bit_and (.ref 29) (.imm 1), .sel (.ref 28) (.ref 30) (.imm 0), .pair .eq (.ref 31) (.imm 1), .pair .ushr (.ref 0) (.imm 14), .pair .bit_and (.ref 33) (.imm 1), .pair .bit_and (.ref 27) (.ref 34), .pair .eq (.ref 35) (.imm 1), .pair .bit_or (.imm 3) (.ref 23), .pair .shl (.ref 27) (.imm 12), .pair .bit_or (.ref 37) (.ref 38), .sel (.ref 36) (.imm 15) (.ref 39), .sel (.ref 32) (.imm 15) (.ref 40), .pair .eq (.ref 1) (.imm 58), .pair .gt (.ref 3) (.imm 0), .sel (.ref 43) (.ref 41) (.imm 15), .pair .eq (.ref 8) (.imm 1), .pair .lt (.ref 3) (.imm 60), .pair .bit_or (.imm 2) (.ref 23), .pair .wadd (.ref 3) (.imm 1), .pair .shl (.ref 48) (.imm 4), .pair .bit_or (.ref 47) (.ref 49), .pair .shl (.ref 15) (.imm 12), .pair .shl (.ref 22) (.imm 13), .pair .bit_or (.ref 51) (.ref 52), .pair .bit_or (.ref 50) (.ref 53), .sel (.ref 46) (.ref 54) (.imm 15), .sel (.ref 45) (.ref 55) (.imm 15), .sel (.ref 42) (.ref 44) (.ref 56)]
def machineProc54240 : Proc Load := ⟨2, native54240, (.ldr 57), 480⟩
def vmProc54240 : Proc Arg := ⟨2, source54240, (.ref 57), 480⟩
theorem checked54240 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 480 native54240 (.ldr 57) =
      (vm calls (.ref 57) source54240 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 480 native54240 (.ldr 57)
    source54240 (.ref 57) rfl rfl
#print axioms checked54240

def native55332 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 12 []), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 15 []), .pair .ushr (.ldr 0) (.wide 48 []), .pair .bit_and (.ldr 6) (.wide 15 []), .pair .eq (.ldr 1) (.wide 32 []), .pair .eq (.ldr 1) (.wide 9 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.ldr 10), .call 53896 [(.ldr 1), (.wide 48 []), (.wide 57 [])], .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 13) (.wide 65535 []), .pair .wmul (.ldr 14) (.wide 10 []), .pair .wsub (.ldr 1) (.wide 48 []), .pair .wadd (.ldr 15) (.ldr 16), .pair .eq (.ldr 12) (.wide 1 []), .pair .lt (.ldr 7) (.wide 4 []), .pair .bit_or (.wide 4 []) (.wide 4096 []), .pair .shl (.ldr 17) (.wide 16 []), .pair .bit_or (.ldr 20) (.ldr 21), .pair .wadd (.ldr 7) (.wide 1 []), .pair .shl (.ldr 23) (.wide 48 []), .pair .bit_or (.ldr 22) (.ldr 24), .sel (.ldr 19) (.ldr 25) (.wide 15 []), .sel (.ldr 18) (.ldr 26) (.wide 15 []), .pair .eq (.ldr 11) (.wide 1 []), .pair .eq (.ldr 1) (.wide 127 []), .pair .ge (.ldr 1) (.wide 32 []), .sel (.ldr 30) (.wide 1 []) (.wide 0 []), .sel (.ldr 29) (.wide 0 []) (.ldr 31), .sel (.ldr 28) (.wide 1 []) (.ldr 32), .pair .bit_and (.ldr 0) (.wide 49152 [⟨1, 65535⟩, ⟨2, 65535⟩]), .pair .eq (.ldr 3) (.wide 1 []), .pair .gt (.ldr 7) (.wide 0 []), .pair .bit_or (.wide 5 []) (.wide 16384 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 38) (.wide 65535 []), .pair .shl (.ldr 39) (.wide 16 []), .pair .bit_or (.ldr 37) (.ldr 40), .sel (.ldr 36) (.ldr 41) (.wide 15 []), .pair .bit_or (.wide 5 []) (.ldr 34), .sel (.ldr 35) (.ldr 42) (.ldr 43), .pair .eq (.ldr 1) (.wide 13 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 11) (.wide 1 []), .pair .eq (.ldr 5) (.wide 3 []), .sel (.ldr 48) (.ldr 0) (.wide 15 []), .sel (.ldr 47) (.ldr 49) (.ldr 27), .pair .eq (.ldr 33) (.wide 1 []), .pair .bit_or (.wide 4 []) (.ldr 34), .sel (.ldr 51) (.ldr 52) (.wide 15 []), .sel (.ldr 46) (.ldr 50) (.ldr 53), .sel (.ldr 45) (.ldr 44) (.ldr 54)]
def source55332 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 12), .pair .bit_and (.ref 2) (.imm 1), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 15), .pair .ushr (.ref 0) (.imm 48), .pair .bit_and (.ref 6) (.imm 15), .pair .eq (.ref 1) (.imm 32), .pair .eq (.ref 1) (.imm 9), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.imm 1) (.ref 10), .call 53896 [(.ref 1), (.imm 48), (.imm 57)], .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 13) (.imm 65535), .pair .wmul (.ref 14) (.imm 10), .pair .wsub (.ref 1) (.imm 48), .pair .wadd (.ref 15) (.ref 16), .pair .eq (.ref 12) (.imm 1), .pair .lt (.ref 7) (.imm 4), .pair .bit_or (.imm 4) (.imm 4096), .pair .shl (.ref 17) (.imm 16), .pair .bit_or (.ref 20) (.ref 21), .pair .wadd (.ref 7) (.imm 1), .pair .shl (.ref 23) (.imm 48), .pair .bit_or (.ref 22) (.ref 24), .sel (.ref 19) (.ref 25) (.imm 15), .sel (.ref 18) (.ref 26) (.imm 15), .pair .eq (.ref 11) (.imm 1), .pair .eq (.ref 1) (.imm 127), .pair .ge (.ref 1) (.imm 32), .sel (.ref 30) (.imm 1) (.imm 0), .sel (.ref 29) (.imm 0) (.ref 31), .sel (.ref 28) (.imm 1) (.ref 32), .pair .bit_and (.ref 0) (.imm 281474976694272), .pair .eq (.ref 3) (.imm 1), .pair .gt (.ref 7) (.imm 0), .pair .bit_or (.imm 5) (.imm 16384), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 38) (.imm 65535), .pair .shl (.ref 39) (.imm 16), .pair .bit_or (.ref 37) (.ref 40), .sel (.ref 36) (.ref 41) (.imm 15), .pair .bit_or (.imm 5) (.ref 34), .sel (.ref 35) (.ref 42) (.ref 43), .pair .eq (.ref 1) (.imm 13), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 11) (.imm 1), .pair .eq (.ref 5) (.imm 3), .sel (.ref 48) (.ref 0) (.imm 15), .sel (.ref 47) (.ref 49) (.ref 27), .pair .eq (.ref 33) (.imm 1), .pair .bit_or (.imm 4) (.ref 34), .sel (.ref 51) (.ref 52) (.imm 15), .sel (.ref 46) (.ref 50) (.ref 53), .sel (.ref 45) (.ref 44) (.ref 54)]
def machineProc55332 : Proc Load := ⟨2, native55332, (.ldr 55), 464⟩
def vmProc55332 : Proc Arg := ⟨2, source55332, (.ref 55), 464⟩
theorem checked55332 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 464 native55332 (.ldr 55) =
      (vm calls (.ref 55) source55332 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 464 native55332 (.ldr 55)
    source55332 (.ref 55) rfl rfl
#print axioms checked55332

def native56412 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 2) (.wide 15 []), .pair .ushr (.ldr 0) (.wide 4 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .bit_and (.ldr 0) (.wide 49152 [⟨1, 65535⟩, ⟨2, 65535⟩]), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 7) (.wide 65535 []), .pair .wadd (.ldr 8) (.wide 1 []), .call 53332 [(.ldr 5)], .pair .eq (.ldr 1) (.ldr 10), .pair .eq (.ldr 5) (.wide 16 []), .pair .wadd (.ldr 5) (.wide 1 []), .pair .shl (.ldr 13) (.wide 4 []), .sel (.ldr 12) (.wide 1 []) (.ldr 14), .sel (.ldr 11) (.ldr 15) (.wide 15 []), .pair .eq (.ldr 1) (.wide 13 []), .pair .bit_or (.wide 6 []) (.ldr 6), .pair .bit_or (.wide 2 []) (.ldr 6), .pair .bit_or (.ldr 19) (.wide 12288 []), .call 54240 [(.ldr 20), (.ldr 1)], .sel (.ldr 17) (.ldr 18) (.ldr 21), .pair .eq (.ldr 1) (.wide 10 []), .pair .ushr (.ldr 0) (.wide 14 []), .pair .bit_and (.ldr 24) (.wide 1 []), .pair .eq (.ldr 25) (.wide 1 []), .pair .bit_or (.wide 7 []) (.ldr 6), .sel (.ldr 26) (.ldr 27) (.wide 15 []), .sel (.ldr 23) (.ldr 28) (.wide 15 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 30) (.wide 65535 []), .pair .le (.ldr 9) (.ldr 31), .pair .bit_and (.ldr 0) (.wide 16384 [⟨1, 65535⟩]), .pair .bit_or (.wide 7 []) (.ldr 33), .pair .shl (.ldr 9) (.wide 32 []), .pair .bit_or (.ldr 34) (.ldr 35), .sel (.ldr 32) (.ldr 36) (.wide 15 []), .pair .lt (.ldr 3) (.wide 2 []), .pair .eq (.ldr 3) (.wide 0 []), .sel (.ldr 39) (.ldr 16) (.ldr 22), .pair .lt (.ldr 3) (.wide 5 []), .pair .eq (.ldr 3) (.wide 2 []), .call 54240 [(.ldr 0), (.ldr 1)], .call 55332 [(.ldr 0), (.ldr 1)], .sel (.ldr 42) (.ldr 43) (.ldr 44), .pair .eq (.ldr 3) (.wide 5 []), .pair .eq (.ldr 1) (.wide 10 []), .pair .bit_or (.wide 1 []) (.ldr 6), .sel (.ldr 47) (.ldr 48) (.wide 15 []), .pair .eq (.ldr 3) (.wide 6 []), .pair .eq (.ldr 3) (.wide 7 []), .sel (.ldr 51) (.ldr 37) (.wide 15 []), .sel (.ldr 50) (.ldr 29) (.ldr 52), .sel (.ldr 46) (.ldr 49) (.ldr 53), .sel (.ldr 41) (.ldr 45) (.ldr 54), .sel (.ldr 38) (.ldr 40) (.ldr 55)]
def source56412 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 2) (.imm 15), .pair .ushr (.ref 0) (.imm 4), .pair .bit_and (.ref 4) (.imm 255), .pair .bit_and (.ref 0) (.imm 281474976694272), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 7) (.imm 65535), .pair .wadd (.ref 8) (.imm 1), .call 53332 [(.ref 5)], .pair .eq (.ref 1) (.ref 10), .pair .eq (.ref 5) (.imm 16), .pair .wadd (.ref 5) (.imm 1), .pair .shl (.ref 13) (.imm 4), .sel (.ref 12) (.imm 1) (.ref 14), .sel (.ref 11) (.ref 15) (.imm 15), .pair .eq (.ref 1) (.imm 13), .pair .bit_or (.imm 6) (.ref 6), .pair .bit_or (.imm 2) (.ref 6), .pair .bit_or (.ref 19) (.imm 12288), .call 54240 [(.ref 20), (.ref 1)], .sel (.ref 17) (.ref 18) (.ref 21), .pair .eq (.ref 1) (.imm 10), .pair .ushr (.ref 0) (.imm 14), .pair .bit_and (.ref 24) (.imm 1), .pair .eq (.ref 25) (.imm 1), .pair .bit_or (.imm 7) (.ref 6), .sel (.ref 26) (.ref 27) (.imm 15), .sel (.ref 23) (.ref 28) (.imm 15), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 30) (.imm 65535), .pair .le (.ref 9) (.ref 31), .pair .bit_and (.ref 0) (.imm 4294918144), .pair .bit_or (.imm 7) (.ref 33), .pair .shl (.ref 9) (.imm 32), .pair .bit_or (.ref 34) (.ref 35), .sel (.ref 32) (.ref 36) (.imm 15), .pair .lt (.ref 3) (.imm 2), .pair .eq (.ref 3) (.imm 0), .sel (.ref 39) (.ref 16) (.ref 22), .pair .lt (.ref 3) (.imm 5), .pair .eq (.ref 3) (.imm 2), .call 54240 [(.ref 0), (.ref 1)], .call 55332 [(.ref 0), (.ref 1)], .sel (.ref 42) (.ref 43) (.ref 44), .pair .eq (.ref 3) (.imm 5), .pair .eq (.ref 1) (.imm 10), .pair .bit_or (.imm 1) (.ref 6), .sel (.ref 47) (.ref 48) (.imm 15), .pair .eq (.ref 3) (.imm 6), .pair .eq (.ref 3) (.imm 7), .sel (.ref 51) (.ref 37) (.imm 15), .sel (.ref 50) (.ref 29) (.ref 52), .sel (.ref 46) (.ref 49) (.ref 53), .sel (.ref 41) (.ref 45) (.ref 54), .sel (.ref 38) (.ref 40) (.ref 55)]
def machineProc56412 : Proc Load := ⟨2, native56412, (.ldr 56), 464⟩
def vmProc56412 : Proc Arg := ⟨2, source56412, (.ref 56), 464⟩
theorem checked56412 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 464 native56412 (.ldr 56) =
      (vm calls (.ref 56) source56412 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 464 native56412 (.ldr 56)
    source56412 (.ref 56) rfl rfl
#print axioms checked56412

def native57516 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 1) (.wide 15 []), .pair .eq (.ldr 2) (.wide 15 []), .pair .eq (.ldr 2) (.wide 7 []), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 7) (.wide 65535 []), .pair .eq (.ldr 6) (.ldr 8), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 4) (.ldr 10) (.wide 0 []), .sel (.ldr 3) (.wide 2 []) (.ldr 11)]
def source57516 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 1) (.imm 15), .pair .eq (.ref 2) (.imm 15), .pair .eq (.ref 2) (.imm 7), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 5) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 7) (.imm 65535), .pair .eq (.ref 6) (.ref 8), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 4) (.ref 10) (.imm 0), .sel (.ref 3) (.imm 2) (.ref 11)]
def machineProc57516 : Proc Load := ⟨1, native57516, (.ldr 12), 112⟩
def vmProc57516 : Proc Arg := ⟨1, source57516, (.ref 12), 112⟩
theorem checked57516 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native57516 (.ldr 12) =
      (vm calls (.ref 12) source57516 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native57516 (.ldr 12)
    source57516 (.ref 12) rfl rfl
#print axioms checked57516

def native57772 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .call 53896 [(.ldr 1), (.wide 16 []), (.wide 120 [])], .pair .eq (.ldr 1) (.wide 10 []), .pair .eq (.ldr 1) (.wide 19 []), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 4) (.wide 1 []) (.ldr 6), .sel (.ldr 2) (.ldr 3) (.ldr 7)]
def source57772 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .call 53896 [(.ref 1), (.imm 16), (.imm 120)], .pair .eq (.ref 1) (.imm 10), .pair .eq (.ref 1) (.imm 19), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 4) (.imm 1) (.ref 6), .sel (.ref 2) (.ref 3) (.ref 7)]
def machineProc57772 : Proc Load := ⟨2, native57772, (.ldr 8), 80⟩
def vmProc57772 : Proc Arg := ⟨2, source57772, (.ref 8), 80⟩
theorem checked57772 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native57772 (.ldr 8) =
      (vm calls (.ref 8) source57772 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native57772 (.ldr 8)
    source57772 (.ref 8) rfl rfl
#print axioms checked57772

def native57960 : List (Row Load) := [.pair .eq (.ldr 2) (.wide 43 []), .pair .eq (.ldr 2) (.wide 45 []), .pair .eq (.ldr 2) (.wide 47 []), .pair .eq (.ldr 2) (.wide 61 []), .pair .eq (.ldr 2) (.wide 95 []), .sel (.ldr 7) (.wide 1 []) (.wide 0 []), .sel (.ldr 6) (.wide 1 []) (.ldr 8), .sel (.ldr 5) (.wide 1 []) (.ldr 9), .sel (.ldr 4) (.wide 1 []) (.ldr 10), .sel (.ldr 3) (.wide 1 []) (.ldr 11), .call 54132 [(.ldr 2)], .pair .bit_or (.ldr 13) (.ldr 12), .call 53896 [(.ldr 2), (.wide 48 []), (.wide 57 [])], .call 53896 [(.ldr 2), (.wide 97 []), (.wide 102 [])], .pair .bit_or (.ldr 15) (.ldr 16), .pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 2) (.wide 105 []), .sel (.ldr 19) (.wide 1 []) (.wide 0 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 45 []), .sel (.ldr 22) (.wide 1 []) (.wide 0 []), .sel (.ldr 21) (.ldr 23) (.ldr 17), .sel (.ldr 18) (.ldr 20) (.ldr 24), .pair .eq (.ldr 0) (.wide 1 []), .sel (.ldr 26) (.ldr 14) (.ldr 25)]
def source57960 : List (Row Arg) := [.pair .eq (.ref 2) (.imm 43), .pair .eq (.ref 2) (.imm 45), .pair .eq (.ref 2) (.imm 47), .pair .eq (.ref 2) (.imm 61), .pair .eq (.ref 2) (.imm 95), .sel (.ref 7) (.imm 1) (.imm 0), .sel (.ref 6) (.imm 1) (.ref 8), .sel (.ref 5) (.imm 1) (.ref 9), .sel (.ref 4) (.imm 1) (.ref 10), .sel (.ref 3) (.imm 1) (.ref 11), .call 54132 [(.ref 2)], .pair .bit_or (.ref 13) (.ref 12), .call 53896 [(.ref 2), (.imm 48), (.imm 57)], .call 53896 [(.ref 2), (.imm 97), (.imm 102)], .pair .bit_or (.ref 15) (.ref 16), .pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 2) (.imm 105), .sel (.ref 19) (.imm 1) (.imm 0), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 45), .sel (.ref 22) (.imm 1) (.imm 0), .sel (.ref 21) (.ref 23) (.ref 17), .sel (.ref 18) (.ref 20) (.ref 24), .pair .eq (.ref 0) (.imm 1), .sel (.ref 26) (.ref 14) (.ref 25)]
def machineProc57960 : Proc Load := ⟨3, native57960, (.ldr 27), 240⟩
def vmProc57960 : Proc Arg := ⟨3, source57960, (.ref 27), 240⟩
theorem checked57960 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native57960 (.ldr 27) =
      (vm calls (.ref 27) source57960 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native57960 (.ldr 27)
    source57960 (.ref 27) rfl rfl
#print axioms checked57960

def native58532 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 1 []), .pair .lt (.ldr 0) (.wide 50 []), .pair .ge (.ldr 0) (.wide 1600 []), .pair .shl (.ldr 0) (.wide 1 []), .sel (.ldr 4) (.wide 3200 []) (.ldr 5), .sel (.ldr 3) (.wide 50 []) (.ldr 6), .sel (.ldr 2) (.wide 3200 []) (.ldr 7)]
def source58532 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 1), .pair .lt (.ref 0) (.imm 50), .pair .ge (.ref 0) (.imm 1600), .pair .shl (.ref 0) (.imm 1), .sel (.ref 4) (.imm 3200) (.ref 5), .sel (.ref 3) (.imm 50) (.ref 6), .sel (.ref 2) (.imm 3200) (.ref 7)]
def machineProc58532 : Proc Load := ⟨2, native58532, (.ldr 8), 80⟩
def vmProc58532 : Proc Arg := ⟨2, source58532, (.ref 8), 80⟩
theorem checked58532 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native58532 (.ldr 8) =
      (vm calls (.ref 8) source58532 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native58532 (.ldr 8)
    source58532 (.ref 8) rfl rfl
#print axioms checked58532

def native58712 : List (Row Load) := [.pair .gt (.ldr 3) (.wide 16320 []), .sel (.ldr 4) (.wide 16320 []) (.ldr 3), .pair .gt (.ldr 5) (.ldr 2), .pair .wsub (.ldr 5) (.ldr 2), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .gt (.ldr 0) (.ldr 1), .pair .wsub (.ldr 0) (.ldr 1), .sel (.ldr 9) (.ldr 10) (.wide 0 []), .pair .lt (.ldr 11) (.wide 1360 []), .sel (.ldr 12) (.ldr 11) (.wide 1360 []), .pair .eq (.ldr 2) (.wide 0 []), .sel (.ldr 14) (.ldr 8) (.wide 0 []), .pair .le (.ldr 13) (.ldr 8), .sel (.ldr 16) (.ldr 13) (.ldr 15), .pair .gt (.ldr 17) (.wide 0 []), .pair .wadd (.ldr 1) (.ldr 17), .pair .eq (.ldr 19) (.ldr 0), .pair .lt (.ldr 17) (.ldr 8), .sel (.ldr 21) (.wide 1 []) (.wide 0 []), .sel (.ldr 20) (.ldr 22) (.wide 0 []), .sel (.ldr 18) (.ldr 23) (.wide 0 []), .pair .bit_and (.ldr 17) (.wide 65535 []), .pair .shl (.ldr 24) (.wide 16 []), .pair .bit_or (.ldr 25) (.ldr 26)]
def source58712 : List (Row Arg) := [.pair .gt (.ref 3) (.imm 16320), .sel (.ref 4) (.imm 16320) (.ref 3), .pair .gt (.ref 5) (.ref 2), .pair .wsub (.ref 5) (.ref 2), .sel (.ref 6) (.ref 7) (.imm 0), .pair .gt (.ref 0) (.ref 1), .pair .wsub (.ref 0) (.ref 1), .sel (.ref 9) (.ref 10) (.imm 0), .pair .lt (.ref 11) (.imm 1360), .sel (.ref 12) (.ref 11) (.imm 1360), .pair .eq (.ref 2) (.imm 0), .sel (.ref 14) (.ref 8) (.imm 0), .pair .le (.ref 13) (.ref 8), .sel (.ref 16) (.ref 13) (.ref 15), .pair .gt (.ref 17) (.imm 0), .pair .wadd (.ref 1) (.ref 17), .pair .eq (.ref 19) (.ref 0), .pair .lt (.ref 17) (.ref 8), .sel (.ref 21) (.imm 1) (.imm 0), .sel (.ref 20) (.ref 22) (.imm 0), .sel (.ref 18) (.ref 23) (.imm 0), .pair .bit_and (.ref 17) (.imm 65535), .pair .shl (.ref 24) (.imm 16), .pair .bit_or (.ref 25) (.ref 26)]
def machineProc58712 : Proc Load := ⟨4, native58712, (.ldr 27), 240⟩
def vmProc58712 : Proc Arg := ⟨4, source58712, (.ref 27), 240⟩
theorem checked58712 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native58712 (.ldr 27) =
      (vm calls (.ref 27) source58712 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native58712 (.ldr 27)
    source58712 (.ref 27) rfl rfl
#print axioms checked58712

def native59244 : List (Row Load) := [.pair .wadd (.ldr 0) (.ldr 1), .pair .gt (.ldr 3) (.ldr 2), .pair .lt (.ldr 3) (.wide 0 []), .sel (.ldr 5) (.wide 0 []) (.ldr 3), .sel (.ldr 4) (.ldr 2) (.ldr 6)]
def source59244 : List (Row Arg) := [.pair .wadd (.ref 0) (.ref 1), .pair .gt (.ref 3) (.ref 2), .pair .lt (.ref 3) (.imm 0), .sel (.ref 5) (.imm 0) (.ref 3), .sel (.ref 4) (.ref 2) (.ref 6)]
def machineProc59244 : Proc Load := ⟨3, native59244, (.ldr 7), 80⟩
def vmProc59244 : Proc Arg := ⟨3, source59244, (.ref 7), 80⟩
theorem checked59244 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native59244 (.ldr 7) =
      (vm calls (.ref 7) source59244 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native59244 (.ldr 7)
    source59244 (.ref 7) rfl rfl
#print axioms checked59244

def native59384 : List (Row Load) := [.pair .ushr (.ldr 2) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 1 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 2 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .eq (.ldr 1) (.wide 80 []), .pair .eq (.ldr 1) (.wide 443 []), .sel (.ldr 10) (.wide 1 []) (.ldr 11), .pair .eq (.ldr 9) (.wide 1 []), .pair .gt (.ldr 3) (.wide 0 []), .sel (.ldr 13) (.ldr 14) (.wide 1 []), .sel (.ldr 15) (.wide 1 []) (.wide 2 []), .pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 19) (.wide 1 []) (.ldr 16), .sel (.ldr 12) (.ldr 20) (.wide 0 []), .sel (.ldr 18) (.wide 0 []) (.ldr 21), .sel (.ldr 17) (.wide 1 []) (.ldr 22)]
def source59384 : List (Row Arg) := [.pair .ushr (.ref 2) (.imm 0), .pair .bit_and (.ref 4) (.imm 1), .pair .ushr (.ref 2) (.imm 1), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 2) (.imm 2), .pair .bit_and (.ref 8) (.imm 1), .pair .eq (.ref 1) (.imm 80), .pair .eq (.ref 1) (.imm 443), .sel (.ref 10) (.imm 1) (.ref 11), .pair .eq (.ref 9) (.imm 1), .pair .gt (.ref 3) (.imm 0), .sel (.ref 13) (.ref 14) (.imm 1), .sel (.ref 15) (.imm 1) (.imm 2), .pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 5) (.imm 1), .pair .eq (.ref 7) (.imm 1), .sel (.ref 19) (.imm 1) (.ref 16), .sel (.ref 12) (.ref 20) (.imm 0), .sel (.ref 18) (.imm 0) (.ref 21), .sel (.ref 17) (.imm 1) (.ref 22)]
def machineProc59384 : Proc Load := ⟨4, native59384, (.ldr 23), 208⟩
def vmProc59384 : Proc Arg := ⟨4, source59384, (.ref 23), 208⟩
theorem checked59384 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native59384 (.ldr 23) =
      (vm calls (.ref 23) source59384 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native59384 (.ldr 23)
    source59384 (.ref 23) rfl rfl
#print axioms checked59384

def native59828 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 3) (.wide 1 []), .pair .bit_and (.ldr 3) (.ldr 4), .pair .eq (.ldr 5) (.wide 0 []), .pair .ushr (.ldr 2) (.wide 24 []), .pair .bit_and (.ldr 7) (.wide 255 []), .pair .eq (.ldr 8) (.wide 255 []), .pair .eq (.ldr 2) (.wide 0 []), .sel (.ldr 6) (.ldr 9) (.wide 0 []), .sel (.ldr 10) (.wide 1 []) (.ldr 11), .pair .lt (.ldr 1) (.wide 16 []), .pair .gt (.ldr 1) (.wide 65535 []), .sel (.ldr 14) (.wide 0 []) (.wide 1 []), .sel (.ldr 13) (.wide 0 []) (.ldr 15), .sel (.ldr 16) (.wide 1 []) (.wide 0 []), .sel (.ldr 12) (.ldr 17) (.wide 0 [])]
def source59828 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_xor (.ref 2) (.imm 4294967295), .pair .wadd (.ref 3) (.imm 1), .pair .bit_and (.ref 3) (.ref 4), .pair .eq (.ref 5) (.imm 0), .pair .ushr (.ref 2) (.imm 24), .pair .bit_and (.ref 7) (.imm 255), .pair .eq (.ref 8) (.imm 255), .pair .eq (.ref 2) (.imm 0), .sel (.ref 6) (.ref 9) (.imm 0), .sel (.ref 10) (.imm 1) (.ref 11), .pair .lt (.ref 1) (.imm 16), .pair .gt (.ref 1) (.imm 65535), .sel (.ref 14) (.imm 0) (.imm 1), .sel (.ref 13) (.imm 0) (.ref 15), .sel (.ref 16) (.imm 1) (.imm 0), .sel (.ref 12) (.ref 17) (.imm 0)]
def machineProc59828 : Proc Load := ⟨2, native59828, (.ldr 18), 160⟩
def vmProc59828 : Proc Arg := ⟨2, source59828, (.ref 18), 160⟩
theorem checked59828 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native59828 (.ldr 18) =
      (vm calls (.ref 18) source59828 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native59828 (.ldr 18)
    source59828 (.ref 18) rfl rfl
#print axioms checked59828

def native60208 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 4 []), .sel (.ldr 4) (.wide 3 []) (.wide 7 []), .pair .le (.ldr 2) (.wide 0 []), .pair .le (.ldr 1) (.wide 0 []), .pair .gt (.ldr 1) (.ldr 2), .pair .lt (.ldr 0) (.ldr 3), .pair .wsub (.ldr 2) (.ldr 1), .pair .gt (.ldr 0) (.ldr 10), .pair .bit_and (.ldr 0) (.ldr 5), .pair .eq (.ldr 12) (.wide 0 []), .sel (.ldr 13) (.wide 1 []) (.wide 0 []), .sel (.ldr 11) (.wide 0 []) (.ldr 14), .sel (.ldr 9) (.wide 0 []) (.ldr 15), .sel (.ldr 8) (.wide 0 []) (.ldr 16), .sel (.ldr 7) (.wide 0 []) (.ldr 17), .sel (.ldr 6) (.wide 0 []) (.ldr 18)]
def source60208 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 4), .sel (.ref 4) (.imm 3) (.imm 7), .pair .le (.ref 2) (.imm 0), .pair .le (.ref 1) (.imm 0), .pair .gt (.ref 1) (.ref 2), .pair .lt (.ref 0) (.ref 3), .pair .wsub (.ref 2) (.ref 1), .pair .gt (.ref 0) (.ref 10), .pair .bit_and (.ref 0) (.ref 5), .pair .eq (.ref 12) (.imm 0), .sel (.ref 13) (.imm 1) (.imm 0), .sel (.ref 11) (.imm 0) (.ref 14), .sel (.ref 9) (.imm 0) (.ref 15), .sel (.ref 8) (.imm 0) (.ref 16), .sel (.ref 7) (.imm 0) (.ref 17), .sel (.ref 6) (.imm 0) (.ref 18)]
def machineProc60208 : Proc Load := ⟨4, native60208, (.ldr 19), 176⟩
def vmProc60208 : Proc Arg := ⟨4, source60208, (.ref 19), 176⟩
theorem checked60208 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native60208 (.ldr 19) =
      (vm calls (.ref 19) source60208 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native60208 (.ldr 19)
    source60208 (.ref 19) rfl rfl
#print axioms checked60208

def native60588 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 0 []), .pair .ge (.ldr 0) (.ldr 2), .pair .ge (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 0) (.wide 31 []), .pair .ushr (.ldr 1) (.ldr 6), .pair .bit_and (.ldr 7) (.wide 1 []), .sel (.ldr 5) (.wide 0 []) (.ldr 8), .sel (.ldr 4) (.wide 0 []) (.ldr 9), .sel (.ldr 3) (.wide 0 []) (.ldr 10)]
def source60588 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 0), .pair .ge (.ref 0) (.ref 2), .pair .ge (.ref 0) (.imm 32), .pair .bit_and (.ref 0) (.imm 31), .pair .ushr (.ref 1) (.ref 6), .pair .bit_and (.ref 7) (.imm 1), .sel (.ref 5) (.imm 0) (.ref 8), .sel (.ref 4) (.imm 0) (.ref 9), .sel (.ref 3) (.imm 0) (.ref 10)]
def machineProc60588 : Proc Load := ⟨3, native60588, (.ldr 11), 112⟩
def vmProc60588 : Proc Arg := ⟨3, source60588, (.ref 11), 112⟩
theorem checked60588 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native60588 (.ldr 11) =
      (vm calls (.ref 11) source60588 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native60588 (.ldr 11)
    source60588 (.ref 11) rfl rfl
#print axioms checked60588

def native60804 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 4095 []), .pair .bit_and (.ldr 1) (.wide 4095 []), .pair .eq (.ldr 2) (.ldr 3), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 5) (.wide 255 []), .pair .eq (.ldr 6) (.wide 0 []), .sel (.ldr 7) (.wide 1 []) (.wide 2 []), .sel (.ldr 4) (.ldr 8) (.wide 0 [])]
def source60804 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4095), .pair .bit_and (.ref 1) (.imm 4095), .pair .eq (.ref 2) (.ref 3), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 5) (.imm 255), .pair .eq (.ref 6) (.imm 0), .sel (.ref 7) (.imm 1) (.imm 2), .sel (.ref 4) (.ref 8) (.imm 0)]
def machineProc60804 : Proc Load := ⟨2, native60804, (.ldr 9), 96⟩
def vmProc60804 : Proc Arg := ⟨2, source60804, (.ref 9), 96⟩
theorem checked60804 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native60804 (.ldr 9) =
      (vm calls (.ref 9) source60804 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native60804 (.ldr 9)
    source60804 (.ref 9) rfl rfl
#print axioms checked60804

def native60988 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 3 []), .pair .ge (.ldr 1) (.wide 14 []), .pair .ge (.ldr 2) (.wide 0 []), .pair .wadd (.ldr 1) (.ldr 2), .pair .le (.ldr 7) (.ldr 3), .sel (.ldr 8) (.wide 1 []) (.wide 0 []), .sel (.ldr 6) (.ldr 9) (.wide 0 []), .sel (.ldr 5) (.ldr 10) (.wide 0 []), .sel (.ldr 4) (.ldr 11) (.wide 0 [])]
def source60988 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 3), .pair .ge (.ref 1) (.imm 14), .pair .ge (.ref 2) (.imm 0), .pair .wadd (.ref 1) (.ref 2), .pair .le (.ref 7) (.ref 3), .sel (.ref 8) (.imm 1) (.imm 0), .sel (.ref 6) (.ref 9) (.imm 0), .sel (.ref 5) (.ref 10) (.imm 0), .sel (.ref 4) (.ref 11) (.imm 0)]
def machineProc60988 : Proc Load := ⟨4, native60988, (.ldr 12), 112⟩
def vmProc60988 : Proc Arg := ⟨4, source60988, (.ref 12), 112⟩
theorem checked60988 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native60988 (.ldr 12) =
      (vm calls (.ref 12) source60988 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native60988 (.ldr 12)
    source60988 (.ref 12) rfl rfl
#print axioms checked60988

def native61220 : List (Row Load) := [.pair .ushr (.ldr 1) (.wide 48 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .eq (.ldr 7) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 16 []), .pair .bit_and (.ldr 9) (.wide 1 []), .pair .eq (.ldr 10) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 33 []), .pair .bit_and (.ldr 12) (.wide 1 []), .pair .eq (.ldr 13) (.wide 1 []), .sel (.ldr 11) (.ldr 14) (.wide 0 []), .sel (.ldr 8) (.ldr 15) (.wide 0 []), .pair .eq (.ldr 3) (.wide 0 []), .pair .ge (.ldr 3) (.wide 128 []), .sel (.ldr 17) (.wide 1 []) (.ldr 18), .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .gt (.ldr 20) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 32 []), .pair .ge (.ldr 22) (.ldr 2), .sel (.ldr 19) (.ldr 23) (.wide 0 []), .sel (.ldr 21) (.ldr 24) (.wide 0 []), .pair .wsub (.wide 0 []) (.ldr 5), .pair .bit_and (.ldr 5) (.ldr 26), .sel (.ldr 25) (.ldr 27) (.wide 0 []), .sel (.ldr 16) (.ldr 28) (.wide 0 [])]
def source61220 : List (Row Arg) := [.pair .ushr (.ref 1) (.imm 48), .pair .bit_and (.ref 4) (.imm 65535), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 6) (.imm 1), .pair .eq (.ref 7) (.imm 1), .pair .ushr (.ref 1) (.imm 16), .pair .bit_and (.ref 9) (.imm 1), .pair .eq (.ref 10) (.imm 1), .pair .ushr (.ref 1) (.imm 33), .pair .bit_and (.ref 12) (.imm 1), .pair .eq (.ref 13) (.imm 1), .sel (.ref 11) (.ref 14) (.imm 0), .sel (.ref 8) (.ref 15) (.imm 0), .pair .eq (.ref 3) (.imm 0), .pair .ge (.ref 3) (.imm 128), .sel (.ref 17) (.imm 1) (.ref 18), .pair .bit_and (.ref 0) (.imm 4294967295), .pair .gt (.ref 20) (.imm 0), .pair .ushr (.ref 0) (.imm 32), .pair .ge (.ref 22) (.ref 2), .sel (.ref 19) (.ref 23) (.imm 0), .sel (.ref 21) (.ref 24) (.imm 0), .pair .wsub (.imm 0) (.ref 5), .pair .bit_and (.ref 5) (.ref 26), .sel (.ref 25) (.ref 27) (.imm 0), .sel (.ref 16) (.ref 28) (.imm 0)]
def machineProc61220 : Proc Load := ⟨4, native61220, (.ldr 29), 256⟩
def vmProc61220 : Proc Arg := ⟨4, source61220, (.ref 29), 256⟩
theorem checked61220 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 256 native61220 (.ldr 29) =
      (vm calls (.ref 29) source61220 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 256 native61220 (.ldr 29)
    source61220 (.ref 29) rfl rfl
#print axioms checked61220

def native61764 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .bit_and (.ldr 1) (.wide 65535 []), .pair .eq (.ldr 4) (.ldr 5), .pair .ushr (.ldr 2) (.wide 15 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 9 []), .pair .bit_and (.ldr 9) (.wide 1 []), .pair .bit_and (.ldr 2) (.wide 15 []), .pair .eq (.ldr 8) (.wide 1 []), .pair .eq (.ldr 10) (.wide 0 []), .pair .eq (.ldr 11) (.wide 0 []), .pair .gt (.ldr 3) (.wide 0 []), .sel (.ldr 15) (.wide 1 []) (.wide 0 []), .pair .eq (.ldr 11) (.wide 3 []), .sel (.ldr 17) (.wide 3 []) (.wide 0 []), .sel (.ldr 14) (.ldr 16) (.ldr 18), .sel (.ldr 13) (.ldr 19) (.wide 0 []), .sel (.ldr 12) (.ldr 20) (.wide 0 []), .sel (.ldr 6) (.ldr 21) (.wide 0 [])]
def source61764 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .bit_and (.ref 1) (.imm 65535), .pair .eq (.ref 4) (.ref 5), .pair .ushr (.ref 2) (.imm 15), .pair .bit_and (.ref 7) (.imm 1), .pair .ushr (.ref 2) (.imm 9), .pair .bit_and (.ref 9) (.imm 1), .pair .bit_and (.ref 2) (.imm 15), .pair .eq (.ref 8) (.imm 1), .pair .eq (.ref 10) (.imm 0), .pair .eq (.ref 11) (.imm 0), .pair .gt (.ref 3) (.imm 0), .sel (.ref 15) (.imm 1) (.imm 0), .pair .eq (.ref 11) (.imm 3), .sel (.ref 17) (.imm 3) (.imm 0), .sel (.ref 14) (.ref 16) (.ref 18), .sel (.ref 13) (.ref 19) (.imm 0), .sel (.ref 12) (.ref 20) (.imm 0), .sel (.ref 6) (.ref 21) (.imm 0)]
def machineProc61764 : Proc Load := ⟨4, native61764, (.ldr 22), 192⟩
def vmProc61764 : Proc Arg := ⟨4, source61764, (.ref 22), 192⟩
theorem checked61764 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native61764 (.ldr 22) =
      (vm calls (.ref 22) source61764 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native61764 (.ldr 22)
    source61764 (.ref 22) rfl rfl
#print axioms checked61764

def native62180 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 1 []), .pair .gt (.ldr 0) (.wide 6 []), .sel (.ldr 2) (.wide 0 []) (.ldr 0), .sel (.ldr 1) (.wide 0 []) (.ldr 3)]
def source62180 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 1), .pair .gt (.ref 0) (.imm 6), .sel (.ref 2) (.imm 0) (.ref 0), .sel (.ref 1) (.imm 0) (.ref 3)]
def machineProc62180 : Proc Load := ⟨1, native62180, (.ldr 4), 48⟩
def vmProc62180 : Proc Arg := ⟨1, source62180, (.ref 4), 48⟩
theorem checked62180 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native62180 (.ldr 4) =
      (vm calls (.ref 4) source62180 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native62180 (.ldr 4)
    source62180 (.ref 4) rfl rfl
#print axioms checked62180

def native62296 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .bit_or (.ldr 1) (.ldr 2), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 6) (.wide 1 []), .pair .eq (.ldr 7) (.wide 0 []), .pair .gt (.ldr 3) (.wide 0 []), .sel (.ldr 11) (.wide 1 []) (.wide 0 []), .sel (.ldr 10) (.ldr 12) (.wide 0 []), .sel (.ldr 9) (.ldr 13) (.wide 0 []), .sel (.ldr 8) (.ldr 14) (.wide 0 [])]
def source62296 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 1), .pair .ushr (.ref 0) (.imm 1), .pair .bit_and (.ref 5) (.imm 1), .pair .bit_or (.ref 1) (.ref 2), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 6) (.imm 1), .pair .eq (.ref 7) (.imm 0), .pair .gt (.ref 3) (.imm 0), .sel (.ref 11) (.imm 1) (.imm 0), .sel (.ref 10) (.ref 12) (.imm 0), .sel (.ref 9) (.ref 13) (.imm 0), .sel (.ref 8) (.ref 14) (.imm 0)]
def machineProc62296 : Proc Load := ⟨4, native62296, (.ldr 15), 144⟩
def vmProc62296 : Proc Arg := ⟨4, source62296, (.ref 15), 144⟩
theorem checked62296 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native62296 (.ldr 15) =
      (vm calls (.ref 15) source62296 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native62296 (.ldr 15)
    source62296 (.ref 15) rfl rfl
#print axioms checked62296

def native62576 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 63 []), .pair .ushr (.wide 0 [⟨2, 27898⟩, ⟨3, 1023⟩]) (.ldr 1), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .bit_and (.ldr 0) (.wide 63 []), .pair .ushr (.wide 65534 [⟨1, 51199⟩, ⟨2, 65535⟩, ⟨3, 22527⟩]) (.ldr 4), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .lt (.ldr 0) (.wide 0 []), .pair .lt (.ldr 0) (.wide 64 []), .pair .lt (.ldr 0) (.wide 128 []), .sel (.ldr 9) (.ldr 6) (.wide 0 []), .sel (.ldr 8) (.ldr 3) (.ldr 10), .sel (.ldr 7) (.wide 0 []) (.ldr 11)]
def source62576 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 63), .pair .ushr (.imm 288068722172624896) (.ref 1), .pair .bit_and (.ref 2) (.imm 1), .pair .bit_and (.ref 0) (.imm 63), .pair .ushr (.imm 6341068274398134270) (.ref 4), .pair .bit_and (.ref 5) (.imm 1), .pair .lt (.ref 0) (.imm 0), .pair .lt (.ref 0) (.imm 64), .pair .lt (.ref 0) (.imm 128), .sel (.ref 9) (.ref 6) (.imm 0), .sel (.ref 8) (.ref 3) (.ref 10), .sel (.ref 7) (.imm 0) (.ref 11)]
def machineProc62576 : Proc Load := ⟨1, native62576, (.ldr 12), 112⟩
def vmProc62576 : Proc Arg := ⟨1, source62576, (.ref 12), 112⟩
theorem checked62576 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native62576 (.ldr 12) =
      (vm calls (.ref 12) source62576 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native62576 (.ldr 12)
    source62576 (.ref 12) rfl rfl
#print axioms checked62576

def native62852 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 9 []), .pair .lt (.ldr 0) (.wide 32 []), .pair .eq (.ldr 0) (.wide 127 []), .pair .lt (.ldr 0) (.wide 256 []), .sel (.ldr 4) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.wide 0 []) (.ldr 5), .sel (.ldr 2) (.wide 0 []) (.ldr 6), .sel (.ldr 1) (.wide 1 []) (.ldr 7)]
def source62852 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 9), .pair .lt (.ref 0) (.imm 32), .pair .eq (.ref 0) (.imm 127), .pair .lt (.ref 0) (.imm 256), .sel (.ref 4) (.imm 1) (.imm 0), .sel (.ref 3) (.imm 0) (.ref 5), .sel (.ref 2) (.imm 0) (.ref 6), .sel (.ref 1) (.imm 1) (.ref 7)]
def machineProc62852 : Proc Load := ⟨1, native62852, (.ldr 8), 80⟩
def vmProc62852 : Proc Arg := ⟨1, source62852, (.ref 8), 80⟩
theorem checked62852 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native62852 (.ldr 8) =
      (vm calls (.ref 8) source62852 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native62852 (.ldr 8)
    source62852 (.ref 8) rfl rfl
#print axioms checked62852

def native63056 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 33 []), .pair .gt (.ldr 0) (.wide 126 []), .pair .eq (.ldr 0) (.wide 35 []), .sel (.ldr 3) (.wide 0 []) (.wide 1 []), .sel (.ldr 2) (.wide 0 []) (.ldr 4), .sel (.ldr 1) (.wide 0 []) (.ldr 5)]
def source63056 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 33), .pair .gt (.ref 0) (.imm 126), .pair .eq (.ref 0) (.imm 35), .sel (.ref 3) (.imm 0) (.imm 1), .sel (.ref 2) (.imm 0) (.ref 4), .sel (.ref 1) (.imm 0) (.ref 5)]
def machineProc63056 : Proc Load := ⟨1, native63056, (.ldr 6), 64⟩
def vmProc63056 : Proc Arg := ⟨1, source63056, (.ref 6), 64⟩
theorem checked63056 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native63056 (.ldr 6) =
      (vm calls (.ref 6) source63056 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native63056 (.ldr 6)
    source63056 (.ref 6) rfl rfl
#print axioms checked63056

def native63216 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 63 []), .pair .ushr (.wide 0 [⟨2, 24576⟩, ⟨3, 1023⟩]) (.ldr 1), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .bit_and (.ldr 0) (.wide 63 []), .pair .ushr (.wide 65534 [⟨1, 2047⟩, ⟨2, 65534⟩, ⟨3, 2047⟩]) (.ldr 4), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .lt (.ldr 0) (.wide 0 []), .pair .lt (.ldr 0) (.wide 64 []), .pair .lt (.ldr 0) (.wide 128 []), .sel (.ldr 9) (.ldr 6) (.wide 0 []), .sel (.ldr 8) (.ldr 3) (.ldr 10), .sel (.ldr 7) (.wide 0 []) (.ldr 11)]
def source63216 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 63), .pair .ushr (.imm 288054454291267584) (.ref 1), .pair .bit_and (.ref 2) (.imm 1), .pair .bit_and (.ref 0) (.imm 63), .pair .ushr (.imm 576460743847706622) (.ref 4), .pair .bit_and (.ref 5) (.imm 1), .pair .lt (.ref 0) (.imm 0), .pair .lt (.ref 0) (.imm 64), .pair .lt (.ref 0) (.imm 128), .sel (.ref 9) (.ref 6) (.imm 0), .sel (.ref 8) (.ref 3) (.ref 10), .sel (.ref 7) (.imm 0) (.ref 11)]
def machineProc63216 : Proc Load := ⟨1, native63216, (.ldr 12), 112⟩
def vmProc63216 : Proc Arg := ⟨1, source63216, (.ref 12), 112⟩
theorem checked63216 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native63216 (.ldr 12) =
      (vm calls (.ref 12) source63216 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native63216 (.ldr 12)
    source63216 (.ref 12) rfl rfl
#print axioms checked63216

def native63492 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 46 []), .pair .ge (.ldr 0) (.wide 48 []), .pair .le (.ldr 0) (.wide 58 []), .sel (.ldr 2) (.ldr 3) (.wide 0 []), .pair .ge (.ldr 0) (.wide 65 []), .pair .le (.ldr 0) (.wide 70 []), .sel (.ldr 5) (.ldr 6) (.wide 0 []), .pair .ge (.ldr 0) (.wide 97 []), .pair .le (.ldr 0) (.wide 102 []), .sel (.ldr 8) (.ldr 9) (.wide 0 []), .sel (.ldr 10) (.wide 1 []) (.wide 0 []), .sel (.ldr 7) (.wide 1 []) (.ldr 11), .sel (.ldr 4) (.wide 1 []) (.ldr 12), .sel (.ldr 1) (.wide 1 []) (.ldr 13)]
def source63492 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 46), .pair .ge (.ref 0) (.imm 48), .pair .le (.ref 0) (.imm 58), .sel (.ref 2) (.ref 3) (.imm 0), .pair .ge (.ref 0) (.imm 65), .pair .le (.ref 0) (.imm 70), .sel (.ref 5) (.ref 6) (.imm 0), .pair .ge (.ref 0) (.imm 97), .pair .le (.ref 0) (.imm 102), .sel (.ref 8) (.ref 9) (.imm 0), .sel (.ref 10) (.imm 1) (.imm 0), .sel (.ref 7) (.imm 1) (.ref 11), .sel (.ref 4) (.imm 1) (.ref 12), .sel (.ref 1) (.imm 1) (.ref 13)]
def machineProc63492 : Proc Load := ⟨1, native63492, (.ldr 14), 128⟩
def vmProc63492 : Proc Arg := ⟨1, source63492, (.ref 14), 128⟩
theorem checked63492 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native63492 (.ldr 14) =
      (vm calls (.ref 14) source63492 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native63492 (.ldr 14)
    source63492 (.ref 14) rfl rfl
#print axioms checked63492

def native63828 : List (Row Load) := [.pair .wsub (.ldr 1) (.wide 48 []), .pair .ge (.ldr 2) (.wide 0 []), .pair .le (.ldr 2) (.wide 9 []), .sel (.ldr 3) (.ldr 4) (.wide 0 []), .pair .ge (.ldr 0) (.wide 0 []), .pair .lt (.ldr 0) (.wide 59392 [⟨1, 18550⟩, ⟨2, 23⟩]), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .wmul (.ldr 0) (.wide 10 []), .pair .wadd (.ldr 9) (.ldr 2), .sel (.ldr 8) (.ldr 10) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .sel (.ldr 5) (.ldr 11) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩])]
def source63828 : List (Row Arg) := [.pair .wsub (.ref 1) (.imm 48), .pair .ge (.ref 2) (.imm 0), .pair .le (.ref 2) (.imm 9), .sel (.ref 3) (.ref 4) (.imm 0), .pair .ge (.ref 0) (.imm 0), .pair .lt (.ref 0) (.imm 100000000000), .sel (.ref 6) (.ref 7) (.imm 0), .pair .wmul (.ref 0) (.imm 10), .pair .wadd (.ref 9) (.ref 2), .sel (.ref 8) (.ref 10) (.imm 18446744073709551615), .sel (.ref 5) (.ref 11) (.imm 18446744073709551615)]
def machineProc63828 : Proc Load := ⟨2, native63828, (.ldr 12), 112⟩
def vmProc63828 : Proc Arg := ⟨2, source63828, (.ref 12), 112⟩
theorem checked63828 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native63828 (.ldr 12) =
      (vm calls (.ref 12) source63828 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native63828 (.ldr 12)
    source63828 (.ref 12) rfl rfl
#print axioms checked63828

def native64116 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 2 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .eq (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 3 []), .pair .bit_and (.ldr 10) (.wide 1 []), .pair .eq (.ldr 11) (.wide 1 []), .sel (.ldr 9) (.ldr 12) (.wide 0 []), .sel (.ldr 6) (.ldr 13) (.wide 0 []), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .eq (.ldr 15) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 4 []), .pair .bit_and (.ldr 17) (.wide 1 []), .pair .eq (.ldr 18) (.wide 1 []), .sel (.ldr 16) (.ldr 19) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 8 []), .pair .bit_and (.ldr 21) (.wide 255 []), .pair .le (.ldr 22) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 16 []), .pair .bit_and (.ldr 24) (.wide 255 []), .pair .le (.ldr 25) (.wide 1 []), .sel (.ldr 23) (.ldr 26) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 28) (.wide 1 []), .pair .eq (.ldr 29) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 31) (.wide 1 []), .pair .eq (.ldr 32) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 5 []), .pair .bit_and (.ldr 34) (.wide 1 []), .pair .eq (.ldr 35) (.wide 1 []), .pair .lt (.ldr 2) (.wide 0 []), .pair .gt (.ldr 2) (.ldr 3), .sel (.ldr 38) (.wide 413 []) (.wide 200 []), .sel (.ldr 37) (.wide 400 []) (.ldr 39), .sel (.ldr 36) (.wide 400 []) (.ldr 40), .sel (.ldr 27) (.ldr 41) (.wide 400 []), .sel (.ldr 20) (.ldr 42) (.wide 400 []), .sel (.ldr 14) (.ldr 43) (.wide 400 []), .sel (.ldr 33) (.wide 505 []) (.ldr 44), .sel (.ldr 30) (.wide 400 []) (.ldr 45)]
def source64116 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 1), .pair .eq (.ref 5) (.imm 1), .pair .ushr (.ref 0) (.imm 2), .pair .bit_and (.ref 7) (.imm 1), .pair .eq (.ref 8) (.imm 1), .pair .ushr (.ref 0) (.imm 3), .pair .bit_and (.ref 10) (.imm 1), .pair .eq (.ref 11) (.imm 1), .sel (.ref 9) (.ref 12) (.imm 0), .sel (.ref 6) (.ref 13) (.imm 0), .pair .bit_and (.ref 1) (.imm 255), .pair .eq (.ref 15) (.imm 1), .pair .ushr (.ref 0) (.imm 4), .pair .bit_and (.ref 17) (.imm 1), .pair .eq (.ref 18) (.imm 1), .sel (.ref 16) (.ref 19) (.imm 0), .pair .ushr (.ref 1) (.imm 8), .pair .bit_and (.ref 21) (.imm 255), .pair .le (.ref 22) (.imm 1), .pair .ushr (.ref 1) (.imm 16), .pair .bit_and (.ref 24) (.imm 255), .pair .le (.ref 25) (.imm 1), .sel (.ref 23) (.ref 26) (.imm 0), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 28) (.imm 1), .pair .eq (.ref 29) (.imm 0), .pair .ushr (.ref 0) (.imm 1), .pair .bit_and (.ref 31) (.imm 1), .pair .eq (.ref 32) (.imm 0), .pair .ushr (.ref 0) (.imm 5), .pair .bit_and (.ref 34) (.imm 1), .pair .eq (.ref 35) (.imm 1), .pair .lt (.ref 2) (.imm 0), .pair .gt (.ref 2) (.ref 3), .sel (.ref 38) (.imm 413) (.imm 200), .sel (.ref 37) (.imm 400) (.ref 39), .sel (.ref 36) (.imm 400) (.ref 40), .sel (.ref 27) (.ref 41) (.imm 400), .sel (.ref 20) (.ref 42) (.imm 400), .sel (.ref 14) (.ref 43) (.imm 400), .sel (.ref 33) (.imm 505) (.ref 44), .sel (.ref 30) (.imm 400) (.ref 45)]
def machineProc64116 : Proc Load := ⟨4, native64116, (.ldr 46), 384⟩
def vmProc64116 : Proc Arg := ⟨4, source64116, (.ref 46), 384⟩
theorem checked64116 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 384 native64116 (.ldr 46) =
      (vm calls (.ref 46) source64116 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 384 native64116 (.ldr 46)
    source64116 (.ref 46) rfl rfl
#print axioms checked64116

def native64988 : List (Row Load) := [.pair .lt (.ldr 1) (.ldr 0), .pair .eq (.ldr 1) (.ldr 0), .sel (.ldr 3) (.wide 1 []) (.wide 2 []), .sel (.ldr 2) (.wide 0 []) (.ldr 4)]
def source64988 : List (Row Arg) := [.pair .lt (.ref 1) (.ref 0), .pair .eq (.ref 1) (.ref 0), .sel (.ref 3) (.imm 1) (.imm 2), .sel (.ref 2) (.imm 0) (.ref 4)]
def machineProc64988 : Proc Load := ⟨2, native64988, (.ldr 5), 64⟩
def vmProc64988 : Proc Arg := ⟨2, source64988, (.ref 5), 64⟩
theorem checked64988 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native64988 (.ldr 5) =
      (vm calls (.ref 5) source64988 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native64988 (.ldr 5)
    source64988 (.ref 5) rfl rfl
#print axioms checked64988

def native65108 : List (Row Load) := [.pair .eq (.ldr 2) (.wide 1 []), .pair .ne (.ldr 0) (.wide 0 []), .pair .ne (.ldr 1) (.wide 0 []), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 4) (.wide 1 []) (.ldr 6), .sel (.ldr 3) (.wide 0 []) (.ldr 7)]
def source65108 : List (Row Arg) := [.pair .eq (.ref 2) (.imm 1), .pair .ne (.ref 0) (.imm 0), .pair .ne (.ref 1) (.imm 0), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 4) (.imm 1) (.ref 6), .sel (.ref 3) (.imm 0) (.ref 7)]
def machineProc65108 : Proc Load := ⟨3, native65108, (.ldr 8), 80⟩
def vmProc65108 : Proc Arg := ⟨3, source65108, (.ref 8), 80⟩
theorem checked65108 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native65108 (.ldr 8) =
      (vm calls (.ref 8) source65108 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native65108 (.ldr 8)
    source65108 (.ref 8) rfl rfl
#print axioms checked65108

def native65276 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 0 []), .pair .wsub (.ldr 2) (.ldr 1), .pair .le (.ldr 0) (.ldr 4), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.wide 0 []) (.ldr 6)]
def source65276 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 0), .pair .wsub (.ref 2) (.ref 1), .pair .le (.ref 0) (.ref 4), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 3) (.imm 0) (.ref 6)]
def machineProc65276 : Proc Load := ⟨3, native65276, (.ldr 7), 80⟩
def vmProc65276 : Proc Arg := ⟨3, source65276, (.ref 7), 80⟩
theorem checked65276 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native65276 (.ldr 7) =
      (vm calls (.ref 7) source65276 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native65276 (.ldr 7)
    source65276 (.ref 7) rfl rfl
#print axioms checked65276

def native65416 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 3) (.wide 1 []) (.wide 0 []), .sel (.ldr 2) (.ldr 4) (.wide 0 [])]
def source65416 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 1), .sel (.ref 3) (.imm 1) (.imm 0), .sel (.ref 2) (.ref 4) (.imm 0)]
def machineProc65416 : Proc Load := ⟨2, native65416, (.ldr 5), 64⟩
def vmProc65416 : Proc Arg := ⟨2, source65416, (.ref 5), 64⟩
theorem checked65416 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native65416 (.ldr 5) =
      (vm calls (.ref 5) source65416 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native65416 (.ldr 5)
    source65416 (.ref 5) rfl rfl
#print axioms checked65416

def native65536 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 1 []), .pair .gt (.ldr 0) (.wide 15 []), .sel (.ldr 2) (.wide 0 []) (.ldr 0), .sel (.ldr 1) (.wide 0 []) (.ldr 3)]
def source65536 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 1), .pair .gt (.ref 0) (.imm 15), .sel (.ref 2) (.imm 0) (.ref 0), .sel (.ref 1) (.imm 0) (.ref 3)]
def machineProc65536 : Proc Load := ⟨1, native65536, (.ldr 4), 48⟩
def vmProc65536 : Proc Arg := ⟨1, source65536, (.ref 4), 48⟩
theorem checked65536 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native65536 (.ldr 4) =
      (vm calls (.ref 4) source65536 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native65536 (.ldr 4)
    source65536 (.ref 4) rfl rfl
#print axioms checked65536

def native65652 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 4) (.wide 16 []) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 6) (.wide 32 []) (.wide 0 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 8) (.wide 128 []) (.wide 0 []), .pair .bit_or (.wide 15 []) (.ldr 5), .pair .bit_or (.ldr 7) (.ldr 9), .pair .bit_or (.ldr 10) (.ldr 11), .pair .eq (.ldr 0) (.wide 200 []), .pair .bit_or (.ldr 12) (.wide 64 []), .pair .eq (.ldr 0) (.wide 201 []), .pair .bit_or (.ldr 12) (.wide 96 []), .pair .eq (.ldr 0) (.wide 204 []), .pair .bit_or (.ldr 12) (.wide 96 []), .pair .eq (.ldr 0) (.wide 301 []), .pair .eq (.ldr 0) (.wide 304 []), .pair .bit_or (.ldr 12) (.wide 96 []), .sel (.ldr 20) (.ldr 12) (.ldr 21), .sel (.ldr 19) (.ldr 12) (.ldr 22), .sel (.ldr 17) (.ldr 18) (.ldr 23), .sel (.ldr 15) (.ldr 16) (.ldr 24), .sel (.ldr 13) (.ldr 14) (.ldr 25)]
def source65652 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 1), .sel (.ref 4) (.imm 16) (.imm 0), .pair .eq (.ref 2) (.imm 1), .sel (.ref 6) (.imm 32) (.imm 0), .pair .eq (.ref 3) (.imm 1), .sel (.ref 8) (.imm 128) (.imm 0), .pair .bit_or (.imm 15) (.ref 5), .pair .bit_or (.ref 7) (.ref 9), .pair .bit_or (.ref 10) (.ref 11), .pair .eq (.ref 0) (.imm 200), .pair .bit_or (.ref 12) (.imm 64), .pair .eq (.ref 0) (.imm 201), .pair .bit_or (.ref 12) (.imm 96), .pair .eq (.ref 0) (.imm 204), .pair .bit_or (.ref 12) (.imm 96), .pair .eq (.ref 0) (.imm 301), .pair .eq (.ref 0) (.imm 304), .pair .bit_or (.ref 12) (.imm 96), .sel (.ref 20) (.ref 12) (.ref 21), .sel (.ref 19) (.ref 12) (.ref 22), .sel (.ref 17) (.ref 18) (.ref 23), .sel (.ref 15) (.ref 16) (.ref 24), .sel (.ref 13) (.ref 14) (.ref 25)]
def machineProc65652 : Proc Load := ⟨4, native65652, (.ldr 26), 224⟩
def vmProc65652 : Proc Arg := ⟨4, source65652, (.ref 26), 224⟩
theorem checked65652 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native65652 (.ldr 26) =
      (vm calls (.ref 26) source65652 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native65652 (.ldr 26)
    source65652 (.ref 26) rfl rfl
#print axioms checked65652

def native66156 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65280⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 5) (.wide 255 []), .pair .shl (.ldr 7) (.wide 16 []), .pair .bit_or (.ldr 6) (.ldr 8), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .bit_and (.ldr 9) (.wide 65535 [⟨1, 65279⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 10) (.wide 1 []), .pair .shl (.ldr 12) (.wide 24 []), .pair .bit_or (.ldr 11) (.ldr 13), .pair .bit_and (.ldr 3) (.wide 255 []), .pair .bit_and (.ldr 14) (.wide 65535 [⟨1, 511⟩, ⟨2, 65534⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 15) (.wide 255 []), .pair .shl (.ldr 17) (.wide 25 []), .pair .bit_or (.ldr 16) (.ldr 18)]
def source66156 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .bit_and (.ref 1) (.imm 255), .pair .bit_and (.ref 4) (.imm 18446744073692839935), .pair .bit_and (.ref 5) (.imm 255), .pair .shl (.ref 7) (.imm 16), .pair .bit_or (.ref 6) (.ref 8), .pair .bit_and (.ref 2) (.imm 1), .pair .bit_and (.ref 9) (.imm 18446744073692774399), .pair .bit_and (.ref 10) (.imm 1), .pair .shl (.ref 12) (.imm 24), .pair .bit_or (.ref 11) (.ref 13), .pair .bit_and (.ref 3) (.imm 255), .pair .bit_and (.ref 14) (.imm 18446744065153171455), .pair .bit_and (.ref 15) (.imm 255), .pair .shl (.ref 17) (.imm 25), .pair .bit_or (.ref 16) (.ref 18)]
def machineProc66156 : Proc Load := ⟨4, native66156, (.ldr 19), 176⟩
def vmProc66156 : Proc Arg := ⟨4, source66156, (.ref 19), 176⟩
theorem checked66156 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native66156 (.ldr 19) =
      (vm calls (.ref 19) source66156 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native66156 (.ldr 19)
    source66156 (.ref 19) rfl rfl
#print axioms checked66156

def native66488 : List (Row Load) := [.call 65652 [(.wide 200 []), (.wide 1 []), (.wide 0 []), (.ldr 2)], .call 65652 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .pair .eq (.ldr 0) (.wide 1 []), .call 66156 [(.wide 200 []), (.wide 4 []), (.ldr 1), (.ldr 3)], .pair .eq (.ldr 0) (.wide 2 []), .call 66156 [(.wide 200 []), (.wide 5 []), (.ldr 1), (.ldr 3)], .pair .eq (.ldr 0) (.wide 3 []), .call 66156 [(.wide 200 []), (.wide 6 []), (.ldr 1), (.ldr 4)], .call 66156 [(.wide 200 []), (.wide 7 []), (.ldr 1), (.ldr 3)], .sel (.ldr 9) (.ldr 10) (.ldr 11), .sel (.ldr 7) (.ldr 8) (.ldr 12), .sel (.ldr 5) (.ldr 6) (.ldr 13)]
def source66488 : List (Row Arg) := [.call 65652 [(.imm 200), (.imm 1), (.imm 0), (.ref 2)], .call 65652 [(.imm 200), (.imm 1), (.imm 1), (.ref 2)], .pair .eq (.ref 0) (.imm 1), .call 66156 [(.imm 200), (.imm 4), (.ref 1), (.ref 3)], .pair .eq (.ref 0) (.imm 2), .call 66156 [(.imm 200), (.imm 5), (.ref 1), (.ref 3)], .pair .eq (.ref 0) (.imm 3), .call 66156 [(.imm 200), (.imm 6), (.ref 1), (.ref 4)], .call 66156 [(.imm 200), (.imm 7), (.ref 1), (.ref 3)], .sel (.ref 9) (.ref 10) (.ref 11), .sel (.ref 7) (.ref 8) (.ref 12), .sel (.ref 5) (.ref 6) (.ref 13)]
def machineProc66488 : Proc Load := ⟨3, native66488, (.ldr 14), 128⟩
def vmProc66488 : Proc Arg := ⟨3, source66488, (.ref 14), 128⟩
theorem checked66488 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native66488 (.ldr 14) =
      (vm calls (.ref 14) source66488 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native66488 (.ldr 14)
    source66488 (.ref 14) rfl rfl
#print axioms checked66488

def native66824 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 2 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 4 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 5 []), .pair .bit_and (.ldr 10) (.wide 1 []), .call 65416 [(.ldr 3), (.ldr 9)], .call 65652 [(.wide 200 []), (.wide 1 []), (.wide 0 []), (.ldr 11)], .call 65652 [(.wide 301 []), (.wide 1 []), (.wide 0 []), (.ldr 11)], .call 65652 [(.wide 304 []), (.wide 1 []), (.wide 0 []), (.ldr 11)], .call 65652 [(.wide 404 []), (.wide 1 []), (.wide 0 []), (.ldr 11)], .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 7) (.wide 1 []), .call 66156 [(.wide 404 []), (.wide 3 []), (.ldr 1), (.ldr 16)], .pair .eq (.ldr 12) (.wide 1 []), .call 66156 [(.wide 304 []), (.wide 1 []), (.wide 0 []), (.ldr 15)], .call 66156 [(.wide 200 []), (.wide 1 []), (.ldr 1), (.ldr 13)], .sel (.ldr 20) (.ldr 21) (.ldr 22), .sel (.ldr 18) (.ldr 19) (.ldr 23), .pair .eq (.ldr 5) (.wide 1 []), .call 66156 [(.wide 301 []), (.wide 2 []), (.wide 0 []), (.ldr 14)], .call 66156 [(.wide 404 []), (.wide 3 []), (.ldr 1), (.ldr 16)], .sel (.ldr 25) (.ldr 26) (.ldr 27), .sel (.ldr 17) (.ldr 24) (.ldr 28)]
def source66824 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 2) (.imm 1), .pair .ushr (.ref 0) (.imm 1), .pair .bit_and (.ref 4) (.imm 1), .pair .ushr (.ref 0) (.imm 2), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 0) (.imm 4), .pair .bit_and (.ref 8) (.imm 1), .pair .ushr (.ref 0) (.imm 5), .pair .bit_and (.ref 10) (.imm 1), .call 65416 [(.ref 3), (.ref 9)], .call 65652 [(.imm 200), (.imm 1), (.imm 0), (.ref 11)], .call 65652 [(.imm 301), (.imm 1), (.imm 0), (.ref 11)], .call 65652 [(.imm 304), (.imm 1), (.imm 0), (.ref 11)], .call 65652 [(.imm 404), (.imm 1), (.imm 0), (.ref 11)], .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 7) (.imm 1), .call 66156 [(.imm 404), (.imm 3), (.ref 1), (.ref 16)], .pair .eq (.ref 12) (.imm 1), .call 66156 [(.imm 304), (.imm 1), (.imm 0), (.ref 15)], .call 66156 [(.imm 200), (.imm 1), (.ref 1), (.ref 13)], .sel (.ref 20) (.ref 21) (.ref 22), .sel (.ref 18) (.ref 19) (.ref 23), .pair .eq (.ref 5) (.imm 1), .call 66156 [(.imm 301), (.imm 2), (.imm 0), (.ref 14)], .call 66156 [(.imm 404), (.imm 3), (.ref 1), (.ref 16)], .sel (.ref 25) (.ref 26) (.ref 27), .sel (.ref 17) (.ref 24) (.ref 28)]
def machineProc66824 : Proc Load := ⟨2, native66824, (.ldr 29), 256⟩
def vmProc66824 : Proc Arg := ⟨2, source66824, (.ref 29), 256⟩
theorem checked66824 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 256 native66824 (.ldr 29) =
      (vm calls (.ref 29) source66824 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 256 native66824 (.ldr 29)
    source66824 (.ref 29) rfl rfl
#print axioms checked66824

def native67464 : List (Row Load) := [.call 62180 [(.ldr 0)], .pair .eq (.ldr 3) (.wide 2 []), .sel (.ldr 4) (.wide 0 []) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 5 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 3) (.wide 2 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.ldr 10), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 3) (.wide 3 []), .sel (.ldr 13) (.wide 1 []) (.wide 0 []), .sel (.ldr 12) (.wide 1 []) (.ldr 14), .call 65652 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 65652 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .pair .gt (.ldr 2) (.wide 0 []), .call 66488 [(.ldr 2), (.ldr 5), (.ldr 7)], .call 66824 [(.ldr 1), (.ldr 5)], .sel (.ldr 18) (.ldr 19) (.ldr 20), .pair .eq (.ldr 3) (.wide 6 []), .call 65652 [(.wide 204 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 66156 [(.wide 204 []), (.wide 19 []), (.wide 0 []), (.ldr 23)], .pair .eq (.ldr 2) (.wide 5 []), .pair .eq (.ldr 15) (.wide 1 []), .call 66156 [(.wide 200 []), (.wide 8 []), (.ldr 5), (.ldr 16)], .call 66156 [(.wide 405 []), (.wide 30 []), (.wide 0 []), (.ldr 17)], .sel (.ldr 26) (.ldr 27) (.ldr 28), .pair .eq (.ldr 11) (.wide 1 []), .call 66156 [(.wide 405 []), (.wide 30 []), (.wide 0 []), (.ldr 17)], .sel (.ldr 30) (.ldr 21) (.ldr 31), .sel (.ldr 25) (.ldr 29) (.ldr 32), .sel (.ldr 22) (.ldr 24) (.ldr 33)]
def source67464 : List (Row Arg) := [.call 62180 [(.ref 0)], .pair .eq (.ref 3) (.imm 2), .sel (.ref 4) (.imm 0) (.imm 1), .pair .ushr (.ref 1) (.imm 5), .pair .bit_and (.ref 6) (.imm 1), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 3) (.imm 2), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.imm 1) (.ref 10), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 3) (.imm 3), .sel (.ref 13) (.imm 1) (.imm 0), .sel (.ref 12) (.imm 1) (.ref 14), .call 65652 [(.imm 200), (.imm 1), (.imm 1), (.ref 7)], .call 65652 [(.imm 405), (.imm 1), (.imm 1), (.ref 7)], .pair .gt (.ref 2) (.imm 0), .call 66488 [(.ref 2), (.ref 5), (.ref 7)], .call 66824 [(.ref 1), (.ref 5)], .sel (.ref 18) (.ref 19) (.ref 20), .pair .eq (.ref 3) (.imm 6), .call 65652 [(.imm 204), (.imm 1), (.imm 1), (.ref 7)], .call 66156 [(.imm 204), (.imm 19), (.imm 0), (.ref 23)], .pair .eq (.ref 2) (.imm 5), .pair .eq (.ref 15) (.imm 1), .call 66156 [(.imm 200), (.imm 8), (.ref 5), (.ref 16)], .call 66156 [(.imm 405), (.imm 30), (.imm 0), (.ref 17)], .sel (.ref 26) (.ref 27) (.ref 28), .pair .eq (.ref 11) (.imm 1), .call 66156 [(.imm 405), (.imm 30), (.imm 0), (.ref 17)], .sel (.ref 30) (.ref 21) (.ref 31), .sel (.ref 25) (.ref 29) (.ref 32), .sel (.ref 22) (.ref 24) (.ref 33)]
def machineProc67464 : Proc Load := ⟨3, native67464, (.ldr 34), 288⟩
def vmProc67464 : Proc Arg := ⟨3, source67464, (.ref 34), 288⟩
theorem checked67464 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 288 native67464 (.ldr 34) =
      (vm calls (.ref 34) source67464 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 288 native67464 (.ldr 34)
    source67464 (.ref 34) rfl rfl
#print axioms checked67464

def native68228 : List (Row Load) := [.pair .eq (.ldr 2) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 0 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 5) (.ldr 7) (.wide 0 []), .sel (.ldr 4) (.wide 1 []) (.ldr 8), .sel (.ldr 3) (.wide 0 []) (.ldr 9)]
def source68228 : List (Row Arg) := [.pair .eq (.ref 2) (.imm 1), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 0), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 5) (.ref 7) (.imm 0), .sel (.ref 4) (.imm 1) (.ref 8), .sel (.ref 3) (.imm 0) (.ref 9)]
def machineProc68228 : Proc Load := ⟨3, native68228, (.ldr 10), 96⟩
def vmProc68228 : Proc Arg := ⟨3, source68228, (.ref 10), 96⟩
theorem checked68228 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native68228 (.ldr 10) =
      (vm calls (.ref 10) source68228 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native68228 (.ldr 10)
    source68228 (.ref 10) rfl rfl
#print axioms checked68228

def native68440 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 255⟩]), .pair .gt (.ldr 4) (.wide 0 []), .pair .wsub (.ldr 4) (.wide 1 []), .pair .ge (.ldr 2) (.wide 0 []), .pair .ge (.ldr 3) (.ldr 2), .pair .lt (.ldr 2) (.ldr 4), .sel (.ldr 8) (.ldr 9) (.wide 0 []), .sel (.ldr 7) (.ldr 10) (.wide 0 []), .sel (.ldr 5) (.ldr 11) (.wide 0 []), .pair .lt (.ldr 3) (.ldr 6), .sel (.ldr 13) (.ldr 3) (.ldr 6), .pair .wsub (.ldr 14) (.ldr 2), .pair .wadd (.ldr 15) (.wide 1 []), .pair .ge (.ldr 2) (.wide 0 []), .pair .lt (.ldr 2) (.ldr 4), .sel (.ldr 17) (.ldr 18) (.wide 0 []), .sel (.ldr 5) (.ldr 19) (.wide 0 []), .pair .wsub (.ldr 4) (.ldr 2), .pair .gt (.ldr 2) (.wide 0 []), .sel (.ldr 5) (.ldr 22) (.wide 0 []), .pair .lt (.ldr 2) (.ldr 4), .sel (.ldr 24) (.ldr 2) (.ldr 4), .pair .wsub (.ldr 4) (.ldr 25), .pair .eq (.ldr 1) (.wide 0 []), .pair .bit_and (.wide 200 []) (.wide 65535 [⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 0 []) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 29) (.wide 16 []), .pair .bit_or (.ldr 28) (.ldr 30), .pair .bit_and (.ldr 31) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩]), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 33) (.wide 40 []), .pair .bit_or (.ldr 32) (.ldr 34), .pair .eq (.ldr 1) (.wide 1 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.wide 206 []) (.wide 65535 [⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 37) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 39) (.wide 16 []), .pair .bit_or (.ldr 38) (.ldr 40), .pair .bit_and (.ldr 16) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.ldr 41) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩]), .pair .bit_and (.ldr 42) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 44) (.wide 40 []), .pair .bit_or (.ldr 43) (.ldr 45), .sel (.ldr 12) (.ldr 46) (.wide 416 []), .pair .eq (.ldr 1) (.wide 2 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.wide 206 []) (.wide 65535 [⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 49) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 51) (.wide 16 []), .pair .bit_or (.ldr 50) (.ldr 52), .pair .bit_and (.ldr 21) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.ldr 53) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩]), .pair .bit_and (.ldr 54) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 56) (.wide 40 []), .pair .bit_or (.ldr 55) (.ldr 57), .sel (.ldr 20) (.ldr 58) (.wide 416 []), .pair .eq (.ldr 1) (.wide 3 []), .pair .bit_and (.ldr 26) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.wide 206 []) (.wide 65535 [⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 61) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 63) (.wide 16 []), .pair .bit_or (.ldr 62) (.ldr 64), .pair .bit_and (.ldr 25) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.ldr 65) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩]), .pair .bit_and (.ldr 66) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 68) (.wide 40 []), .pair .bit_or (.ldr 67) (.ldr 69), .sel (.ldr 23) (.ldr 70) (.wide 416 []), .sel (.ldr 60) (.ldr 71) (.wide 416 []), .sel (.ldr 48) (.ldr 59) (.ldr 72), .sel (.ldr 36) (.ldr 47) (.ldr 73), .sel (.ldr 27) (.ldr 35) (.ldr 74)]
def source68440 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 16777215), .pair .gt (.ref 4) (.imm 0), .pair .wsub (.ref 4) (.imm 1), .pair .ge (.ref 2) (.imm 0), .pair .ge (.ref 3) (.ref 2), .pair .lt (.ref 2) (.ref 4), .sel (.ref 8) (.ref 9) (.imm 0), .sel (.ref 7) (.ref 10) (.imm 0), .sel (.ref 5) (.ref 11) (.imm 0), .pair .lt (.ref 3) (.ref 6), .sel (.ref 13) (.ref 3) (.ref 6), .pair .wsub (.ref 14) (.ref 2), .pair .wadd (.ref 15) (.imm 1), .pair .ge (.ref 2) (.imm 0), .pair .lt (.ref 2) (.ref 4), .sel (.ref 17) (.ref 18) (.imm 0), .sel (.ref 5) (.ref 19) (.imm 0), .pair .wsub (.ref 4) (.ref 2), .pair .gt (.ref 2) (.imm 0), .sel (.ref 5) (.ref 22) (.imm 0), .pair .lt (.ref 2) (.ref 4), .sel (.ref 24) (.ref 2) (.ref 4), .pair .wsub (.ref 4) (.ref 25), .pair .eq (.ref 1) (.imm 0), .pair .bit_and (.imm 200) (.imm 18446742974197989375), .pair .bit_and (.imm 0) (.imm 16777215), .pair .shl (.ref 29) (.imm 16), .pair .bit_or (.ref 28) (.ref 30), .pair .bit_and (.ref 31) (.imm 1099511627775), .pair .bit_and (.ref 4) (.imm 16777215), .pair .shl (.ref 33) (.imm 40), .pair .bit_or (.ref 32) (.ref 34), .pair .eq (.ref 1) (.imm 1), .pair .bit_and (.ref 2) (.imm 16777215), .pair .bit_and (.imm 206) (.imm 18446742974197989375), .pair .bit_and (.ref 37) (.imm 16777215), .pair .shl (.ref 39) (.imm 16), .pair .bit_or (.ref 38) (.ref 40), .pair .bit_and (.ref 16) (.imm 16777215), .pair .bit_and (.ref 41) (.imm 1099511627775), .pair .bit_and (.ref 42) (.imm 16777215), .pair .shl (.ref 44) (.imm 40), .pair .bit_or (.ref 43) (.ref 45), .sel (.ref 12) (.ref 46) (.imm 416), .pair .eq (.ref 1) (.imm 2), .pair .bit_and (.ref 2) (.imm 16777215), .pair .bit_and (.imm 206) (.imm 18446742974197989375), .pair .bit_and (.ref 49) (.imm 16777215), .pair .shl (.ref 51) (.imm 16), .pair .bit_or (.ref 50) (.ref 52), .pair .bit_and (.ref 21) (.imm 16777215), .pair .bit_and (.ref 53) (.imm 1099511627775), .pair .bit_and (.ref 54) (.imm 16777215), .pair .shl (.ref 56) (.imm 40), .pair .bit_or (.ref 55) (.ref 57), .sel (.ref 20) (.ref 58) (.imm 416), .pair .eq (.ref 1) (.imm 3), .pair .bit_and (.ref 26) (.imm 16777215), .pair .bit_and (.imm 206) (.imm 18446742974197989375), .pair .bit_and (.ref 61) (.imm 16777215), .pair .shl (.ref 63) (.imm 16), .pair .bit_or (.ref 62) (.ref 64), .pair .bit_and (.ref 25) (.imm 16777215), .pair .bit_and (.ref 65) (.imm 1099511627775), .pair .bit_and (.ref 66) (.imm 16777215), .pair .shl (.ref 68) (.imm 40), .pair .bit_or (.ref 67) (.ref 69), .sel (.ref 23) (.ref 70) (.imm 416), .sel (.ref 60) (.ref 71) (.imm 416), .sel (.ref 48) (.ref 59) (.ref 72), .sel (.ref 36) (.ref 47) (.ref 73), .sel (.ref 27) (.ref 35) (.ref 74)]
def machineProc68440 : Proc Load := ⟨4, native68440, (.ldr 75), 624⟩
def vmProc68440 : Proc Arg := ⟨4, source68440, (.ref 75), 624⟩
theorem checked68440 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 624 native68440 (.ldr 75) =
      (vm calls (.ref 75) source68440 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 624 native68440 (.ldr 75)
    source68440 (.ref 75) rfl rfl
#print axioms checked68440

def native69928 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 2) (.wide 0 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 7) (.wide 422 []) (.wide 200 []), .sel (.ldr 6) (.wide 422 []) (.ldr 8), .sel (.ldr 5) (.wide 401 []) (.ldr 9), .sel (.ldr 4) (.wide 400 []) (.ldr 10)]
def source69928 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 2) (.imm 0), .pair .eq (.ref 3) (.imm 1), .sel (.ref 7) (.imm 422) (.imm 200), .sel (.ref 6) (.imm 422) (.ref 8), .sel (.ref 5) (.imm 401) (.ref 9), .sel (.ref 4) (.imm 400) (.ref 10)]
def machineProc69928 : Proc Load := ⟨4, native69928, (.ldr 11), 112⟩
def vmProc69928 : Proc Arg := ⟨4, source69928, (.ref 11), 112⟩
theorem checked69928 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native69928 (.ldr 11) =
      (vm calls (.ref 11) source69928 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native69928 (.ldr 11)
    source69928 (.ref 11) rfl rfl
#print axioms checked69928

def native70144 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 0 []), .pair .lt (.ldr 0) (.ldr 1), .sel (.ldr 3) (.wide 1 []) (.wide 0 []), .sel (.ldr 2) (.ldr 4) (.wide 0 [])]
def source70144 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 0), .pair .lt (.ref 0) (.ref 1), .sel (.ref 3) (.imm 1) (.imm 0), .sel (.ref 2) (.ref 4) (.imm 0)]
def machineProc70144 : Proc Load := ⟨2, native70144, (.ldr 5), 64⟩
def vmProc70144 : Proc Arg := ⟨2, source70144, (.ref 5), 64⟩
theorem checked70144 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native70144 (.ldr 5) =
      (vm calls (.ref 5) source70144 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native70144 (.ldr 5)
    source70144 (.ref 5) rfl rfl
#print axioms checked70144

def native70264 : List (Row Load) := [.pair .bit_xor (.ldr 1) (.ldr 2), .pair .wmul (.ldr 3) (.wide 435 [⟨2, 256⟩]), .pair .bit_xor (.ldr 4) (.wide 8997 [⟨1, 33826⟩, ⟨2, 40164⟩, ⟨3, 52210⟩]), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.ldr 2), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .wadd (.ldr 1) (.ldr 2), .pair .eq (.ldr 0) (.wide 2 []), .pair .wadd (.ldr 2) (.wide 1 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .bit_and (.ldr 5) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 32767⟩]), .pair .eq (.ldr 0) (.wide 4 []), .pair .wmul (.ldr 1) (.ldr 2), .pair .eq (.ldr 0) (.wide 5 []), .pair .lt (.ldr 1) (.wide 0 []), .pair .gt (.ldr 1) (.ldr 2), .sel (.ldr 19) (.ldr 2) (.ldr 1), .sel (.ldr 18) (.wide 0 []) (.ldr 20), .pair .eq (.ldr 0) (.wide 6 []), .pair .gt (.ldr 1) (.ldr 2), .sel (.ldr 23) (.ldr 1) (.ldr 2), .pair .eq (.ldr 0) (.wide 7 []), .pair .wsub (.ldr 2) (.ldr 1), .sel (.ldr 8) (.ldr 26) (.ldr 2), .sel (.ldr 25) (.ldr 27) (.ldr 2), .sel (.ldr 22) (.ldr 24) (.ldr 28), .sel (.ldr 17) (.ldr 21) (.ldr 29), .sel (.ldr 15) (.ldr 16) (.ldr 30), .sel (.ldr 13) (.ldr 14) (.ldr 31), .sel (.ldr 11) (.ldr 12) (.ldr 32), .sel (.ldr 9) (.ldr 10) (.ldr 33)]
def source70264 : List (Row Arg) := [.pair .bit_xor (.ref 1) (.ref 2), .pair .wmul (.ref 3) (.imm 1099511628211), .pair .bit_xor (.ref 4) (.imm 14695981039346656037), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.ref 2), .sel (.ref 6) (.ref 7) (.imm 0), .pair .eq (.ref 0) (.imm 1), .pair .wadd (.ref 1) (.ref 2), .pair .eq (.ref 0) (.imm 2), .pair .wadd (.ref 2) (.imm 1), .pair .eq (.ref 0) (.imm 3), .pair .bit_and (.ref 5) (.imm 9223372036854775807), .pair .eq (.ref 0) (.imm 4), .pair .wmul (.ref 1) (.ref 2), .pair .eq (.ref 0) (.imm 5), .pair .lt (.ref 1) (.imm 0), .pair .gt (.ref 1) (.ref 2), .sel (.ref 19) (.ref 2) (.ref 1), .sel (.ref 18) (.imm 0) (.ref 20), .pair .eq (.ref 0) (.imm 6), .pair .gt (.ref 1) (.ref 2), .sel (.ref 23) (.ref 1) (.ref 2), .pair .eq (.ref 0) (.imm 7), .pair .wsub (.ref 2) (.ref 1), .sel (.ref 8) (.ref 26) (.ref 2), .sel (.ref 25) (.ref 27) (.ref 2), .sel (.ref 22) (.ref 24) (.ref 28), .sel (.ref 17) (.ref 21) (.ref 29), .sel (.ref 15) (.ref 16) (.ref 30), .sel (.ref 13) (.ref 14) (.ref 31), .sel (.ref 11) (.ref 12) (.ref 32), .sel (.ref 9) (.ref 10) (.ref 33)]
def machineProc70264 : Proc Load := ⟨3, native70264, (.ldr 34), 288⟩
def vmProc70264 : Proc Arg := ⟨3, source70264, (.ref 34), 288⟩
theorem checked70264 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 288 native70264 (.ldr 34) =
      (vm calls (.ref 34) source70264 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 288 native70264 (.ldr 34)
    source70264 (.ref 34) rfl rfl
#print axioms checked70264

def native70984 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .sel (.ldr 1) (.wide 1 []) (.ldr 2), .pair .eq (.ldr 0) (.wide 6 []), .pair .eq (.ldr 0) (.wide 7 []), .sel (.ldr 4) (.wide 1 []) (.ldr 5), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.wide 1 []) (.ldr 7)]
def source70984 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 2), .sel (.ref 1) (.imm 1) (.ref 2), .pair .eq (.ref 0) (.imm 6), .pair .eq (.ref 0) (.imm 7), .sel (.ref 4) (.imm 1) (.ref 5), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 3) (.imm 1) (.ref 7)]
def machineProc70984 : Proc Load := ⟨1, native70984, (.ldr 8), 80⟩
def vmProc70984 : Proc Arg := ⟨1, source70984, (.ref 8), 80⟩
theorem checked70984 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native70984 (.ldr 8) =
      (vm calls (.ref 8) source70984 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native70984 (.ldr 8)
    source70984 (.ref 8) rfl rfl
#print axioms checked70984

def native71188 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 3) (.wide 15 []), .pair .eq (.ldr 5) (.wide 14 []), .pair .ge (.ldr 0) (.wide 1 []), .pair .le (.ldr 0) (.wide 7 []), .sel (.ldr 7) (.ldr 8) (.wide 0 []), .sel (.ldr 4) (.ldr 6) (.ldr 9), .pair .ge (.ldr 1) (.wide 6 []), .pair .le (.ldr 1) (.wide 63 []), .sel (.ldr 11) (.ldr 12) (.wide 0 []), .pair .ge (.ldr 2) (.wide 0 []), .pair .le (.ldr 2) (.wide 63 []), .sel (.ldr 14) (.ldr 15) (.wide 0 []), .pair .ge (.ldr 3) (.wide 0 []), .pair .le (.ldr 3) (.wide 15 []), .sel (.ldr 17) (.ldr 18) (.wide 0 []), .pair .ne (.ldr 2) (.wide 0 []), .pair .bit_and (.ldr 3) (.wide 12 []), .pair .ne (.ldr 21) (.wide 0 []), .sel (.ldr 22) (.wide 0 []) (.wide 1 []), .sel (.ldr 20) (.ldr 22) (.ldr 23), .sel (.ldr 24) (.wide 1 []) (.wide 0 []), .sel (.ldr 19) (.ldr 25) (.wide 0 []), .sel (.ldr 16) (.ldr 26) (.wide 0 []), .sel (.ldr 13) (.ldr 27) (.wide 0 []), .sel (.ldr 10) (.ldr 28) (.wide 0 [])]
def source71188 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 8), .pair .bit_and (.ref 3) (.imm 15), .pair .eq (.ref 5) (.imm 14), .pair .ge (.ref 0) (.imm 1), .pair .le (.ref 0) (.imm 7), .sel (.ref 7) (.ref 8) (.imm 0), .sel (.ref 4) (.ref 6) (.ref 9), .pair .ge (.ref 1) (.imm 6), .pair .le (.ref 1) (.imm 63), .sel (.ref 11) (.ref 12) (.imm 0), .pair .ge (.ref 2) (.imm 0), .pair .le (.ref 2) (.imm 63), .sel (.ref 14) (.ref 15) (.imm 0), .pair .ge (.ref 3) (.imm 0), .pair .le (.ref 3) (.imm 15), .sel (.ref 17) (.ref 18) (.imm 0), .pair .ne (.ref 2) (.imm 0), .pair .bit_and (.ref 3) (.imm 12), .pair .ne (.ref 21) (.imm 0), .sel (.ref 22) (.imm 0) (.imm 1), .sel (.ref 20) (.ref 22) (.ref 23), .sel (.ref 24) (.imm 1) (.imm 0), .sel (.ref 19) (.ref 25) (.imm 0), .sel (.ref 16) (.ref 26) (.imm 0), .sel (.ref 13) (.ref 27) (.imm 0), .sel (.ref 10) (.ref 28) (.imm 0)]
def machineProc71188 : Proc Load := ⟨4, native71188, (.ldr 29), 256⟩
def vmProc71188 : Proc Arg := ⟨4, source71188, (.ref 29), 256⟩
theorem checked71188 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 256 native71188 (.ldr 29) =
      (vm calls (.ref 29) source71188 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 256 native71188 (.ldr 29)
    source71188 (.ref 29) rfl rfl
#print axioms checked71188

def native71788 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 3) (.wide 52 []) (.wide 51 [])]
def source71788 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 1), .sel (.ref 3) (.imm 52) (.imm 51)]
def machineProc71788 : Proc Load := ⟨1, native71788, (.ldr 4), 48⟩
def vmProc71788 : Proc Arg := ⟨1, source71788, (.ref 4), 48⟩
theorem checked71788 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native71788 (.ldr 4) =
      (vm calls (.ref 4) source71788 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native71788 (.ldr 4)
    source71788 (.ref 4) rfl rfl
#print axioms checked71788

def native71892 : List (Row Load) := [.call 62180 [(.ldr 0)], .pair .bit_and (.ldr 3) (.wide 1 []), .pair .eq (.ldr 1) (.wide 39 []), .pair .eq (.ldr 1) (.wide 57 []), .pair .eq (.ldr 1) (.wide 60 []), .pair .eq (.ldr 1) (.wide 61 []), .pair .eq (.ldr 1) (.wide 62 []), .sel (.ldr 10) (.wide 22 []) (.ldr 1), .sel (.ldr 9) (.wide 22 []) (.ldr 11), .sel (.ldr 8) (.wide 22 []) (.ldr 12), .sel (.ldr 7) (.wide 7 []) (.ldr 13), .sel (.ldr 6) (.wide 8 []) (.ldr 14), .call 65652 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .call 65652 [(.wide 204 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .call 65652 [(.wide 400 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .call 65652 [(.wide 401 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .call 65652 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .pair .eq (.ldr 4) (.wide 6 []), .call 66156 [(.wide 204 []), (.wide 19 []), (.wide 0 []), (.ldr 17)], .pair .ne (.ldr 4) (.wide 3 []), .call 66156 [(.wide 405 []), (.wide 20 []), (.wide 1 []), (.ldr 20)], .pair .lt (.ldr 15) (.wide 1 []), .call 66156 [(.wide 400 []), (.wide 24 []), (.wide 1 []), (.ldr 18)], .pair .gt (.ldr 15) (.wide 31 []), .call 66156 [(.wide 400 []), (.wide 24 []), (.wide 1 []), (.ldr 18)], .pair .eq (.ldr 15) (.wide 2 []), .call 66156 [(.wide 202 []), (.wide 21 []), (.wide 0 []), (.ldr 17)], .pair .le (.ldr 15) (.wide 5 []), .call 66156 [(.wide 200 []), (.wide 21 []), (.wide 1 []), (.ldr 16)], .pair .ge (.ldr 15) (.wide 27 []), .call 66156 [(.wide 200 []), (.wide 21 []), (.wide 1 []), (.ldr 16)], .pair .eq (.ldr 2) (.wide 1 []), .call 66156 [(.wide 200 []), (.wide 22 []), (.wide 1 []), (.ldr 16)], .call 66156 [(.wide 401 []), (.wide 23 []), (.wide 1 []), (.ldr 19)], .sel (.ldr 35) (.ldr 36) (.ldr 37), .sel (.ldr 33) (.ldr 34) (.ldr 38), .sel (.ldr 31) (.ldr 32) (.ldr 39), .sel (.ldr 29) (.ldr 30) (.ldr 40), .sel (.ldr 27) (.ldr 28) (.ldr 41), .sel (.ldr 25) (.ldr 26) (.ldr 42), .sel (.ldr 23) (.ldr 24) (.ldr 43), .sel (.ldr 21) (.ldr 22) (.ldr 44)]
def source71892 : List (Row Arg) := [.call 62180 [(.ref 0)], .pair .bit_and (.ref 3) (.imm 1), .pair .eq (.ref 1) (.imm 39), .pair .eq (.ref 1) (.imm 57), .pair .eq (.ref 1) (.imm 60), .pair .eq (.ref 1) (.imm 61), .pair .eq (.ref 1) (.imm 62), .sel (.ref 10) (.imm 22) (.ref 1), .sel (.ref 9) (.imm 22) (.ref 11), .sel (.ref 8) (.imm 22) (.ref 12), .sel (.ref 7) (.imm 7) (.ref 13), .sel (.ref 6) (.imm 8) (.ref 14), .call 65652 [(.imm 200), (.imm 1), (.imm 1), (.ref 5)], .call 65652 [(.imm 204), (.imm 1), (.imm 1), (.ref 5)], .call 65652 [(.imm 400), (.imm 1), (.imm 1), (.ref 5)], .call 65652 [(.imm 401), (.imm 1), (.imm 1), (.ref 5)], .call 65652 [(.imm 405), (.imm 1), (.imm 1), (.ref 5)], .pair .eq (.ref 4) (.imm 6), .call 66156 [(.imm 204), (.imm 19), (.imm 0), (.ref 17)], .pair .ne (.ref 4) (.imm 3), .call 66156 [(.imm 405), (.imm 20), (.imm 1), (.ref 20)], .pair .lt (.ref 15) (.imm 1), .call 66156 [(.imm 400), (.imm 24), (.imm 1), (.ref 18)], .pair .gt (.ref 15) (.imm 31), .call 66156 [(.imm 400), (.imm 24), (.imm 1), (.ref 18)], .pair .eq (.ref 15) (.imm 2), .call 66156 [(.imm 202), (.imm 21), (.imm 0), (.ref 17)], .pair .le (.ref 15) (.imm 5), .call 66156 [(.imm 200), (.imm 21), (.imm 1), (.ref 16)], .pair .ge (.ref 15) (.imm 27), .call 66156 [(.imm 200), (.imm 21), (.imm 1), (.ref 16)], .pair .eq (.ref 2) (.imm 1), .call 66156 [(.imm 200), (.imm 22), (.imm 1), (.ref 16)], .call 66156 [(.imm 401), (.imm 23), (.imm 1), (.ref 19)], .sel (.ref 35) (.ref 36) (.ref 37), .sel (.ref 33) (.ref 34) (.ref 38), .sel (.ref 31) (.ref 32) (.ref 39), .sel (.ref 29) (.ref 30) (.ref 40), .sel (.ref 27) (.ref 28) (.ref 41), .sel (.ref 25) (.ref 26) (.ref 42), .sel (.ref 23) (.ref 24) (.ref 43), .sel (.ref 21) (.ref 22) (.ref 44)]
def machineProc71892 : Proc Load := ⟨4, native71892, (.ldr 45), 384⟩
def vmProc71892 : Proc Arg := ⟨4, source71892, (.ref 45), 384⟩
theorem checked71892 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 384 native71892 (.ldr 45) =
      (vm calls (.ref 45) source71892 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 384 native71892 (.ldr 45)
    source71892 (.ref 45) rfl rfl
#print axioms checked71892

def native72928 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .sel (.ldr 1) (.wide 1 []) (.wide 0 [])]
def source72928 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .sel (.ref 1) (.imm 1) (.imm 0)]
def machineProc72928 : Proc Load := ⟨1, native72928, (.ldr 2), 32⟩
def vmProc72928 : Proc Arg := ⟨1, source72928, (.ref 2), 32⟩
theorem checked72928 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native72928 (.ldr 2) =
      (vm calls (.ref 2) source72928 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native72928 (.ldr 2)
    source72928 (.ref 2) rfl rfl
#print axioms checked72928

def native73000 : List (Row Load) := [.call 65652 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .call 65652 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 5) (.wide 1 []) (.ldr 7), .pair .eq (.ldr 0) (.wide 4 []), .call 66156 [(.wide 200 []), (.wide 13 []), (.wide 1 []), (.ldr 3)], .pair .eq (.ldr 0) (.wide 5 []), .call 66156 [(.wide 200 []), (.wide 14 []), (.wide 1 []), (.ldr 3)], .pair .eq (.ldr 8) (.wide 1 []), .call 66156 [(.wide 200 []), (.wide 15 []), (.ldr 1), (.ldr 3)], .call 66156 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 4)], .sel (.ldr 13) (.ldr 14) (.ldr 15), .sel (.ldr 11) (.ldr 12) (.ldr 16), .sel (.ldr 9) (.ldr 10) (.ldr 17)]
def source73000 : List (Row Arg) := [.call 65652 [(.imm 200), (.imm 1), (.imm 1), (.ref 2)], .call 65652 [(.imm 405), (.imm 1), (.imm 1), (.ref 2)], .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 2), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 5) (.imm 1) (.ref 7), .pair .eq (.ref 0) (.imm 4), .call 66156 [(.imm 200), (.imm 13), (.imm 1), (.ref 3)], .pair .eq (.ref 0) (.imm 5), .call 66156 [(.imm 200), (.imm 14), (.imm 1), (.ref 3)], .pair .eq (.ref 8) (.imm 1), .call 66156 [(.imm 200), (.imm 15), (.ref 1), (.ref 3)], .call 66156 [(.imm 405), (.imm 30), (.imm 1), (.ref 4)], .sel (.ref 13) (.ref 14) (.ref 15), .sel (.ref 11) (.ref 12) (.ref 16), .sel (.ref 9) (.ref 10) (.ref 17)]
def machineProc73000 : Proc Load := ⟨3, native73000, (.ldr 18), 160⟩
def vmProc73000 : Proc Arg := ⟨3, source73000, (.ref 18), 160⟩
theorem checked73000 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native73000 (.ldr 18) =
      (vm calls (.ref 18) source73000 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native73000 (.ldr 18)
    source73000 (.ref 18) rfl rfl
#print axioms checked73000

def native73424 : List (Row Load) := [.call 65652 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .call 65652 [(.wide 404 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .call 65652 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .pair .eq (.ldr 0) (.wide 7 []), .pair .eq (.ldr 1) (.wide 4 []), .call 66156 [(.wide 200 []), (.wide 25 []), (.wide 1 []), (.ldr 3)], .pair .eq (.ldr 1) (.wide 1 []), .call 66156 [(.wide 200 []), (.wide 26 []), (.wide 1 []), (.ldr 3)], .call 66156 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 9) (.ldr 10) (.ldr 11), .sel (.ldr 7) (.ldr 8) (.ldr 12), .pair .eq (.ldr 0) (.wide 8 []), .pair .eq (.ldr 1) (.wide 4 []), .call 66156 [(.wide 200 []), (.wide 27 []), (.wide 1 []), (.ldr 3)], .call 66156 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 15) (.ldr 16) (.ldr 17), .pair .eq (.ldr 0) (.wide 9 []), .pair .eq (.ldr 1) (.wide 3 []), .call 66156 [(.wide 200 []), (.wide 28 []), (.wide 1 []), (.ldr 3)], .call 66156 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 20) (.ldr 21) (.ldr 22), .call 66156 [(.wide 404 []), (.wide 3 []), (.wide 1 []), (.ldr 4)], .sel (.ldr 19) (.ldr 23) (.ldr 24), .sel (.ldr 14) (.ldr 18) (.ldr 25), .sel (.ldr 6) (.ldr 13) (.ldr 26)]
def source73424 : List (Row Arg) := [.call 65652 [(.imm 200), (.imm 1), (.imm 1), (.ref 2)], .call 65652 [(.imm 404), (.imm 1), (.imm 1), (.ref 2)], .call 65652 [(.imm 405), (.imm 1), (.imm 1), (.ref 2)], .pair .eq (.ref 0) (.imm 7), .pair .eq (.ref 1) (.imm 4), .call 66156 [(.imm 200), (.imm 25), (.imm 1), (.ref 3)], .pair .eq (.ref 1) (.imm 1), .call 66156 [(.imm 200), (.imm 26), (.imm 1), (.ref 3)], .call 66156 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 9) (.ref 10) (.ref 11), .sel (.ref 7) (.ref 8) (.ref 12), .pair .eq (.ref 0) (.imm 8), .pair .eq (.ref 1) (.imm 4), .call 66156 [(.imm 200), (.imm 27), (.imm 1), (.ref 3)], .call 66156 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 15) (.ref 16) (.ref 17), .pair .eq (.ref 0) (.imm 9), .pair .eq (.ref 1) (.imm 3), .call 66156 [(.imm 200), (.imm 28), (.imm 1), (.ref 3)], .call 66156 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 20) (.ref 21) (.ref 22), .call 66156 [(.imm 404), (.imm 3), (.imm 1), (.ref 4)], .sel (.ref 19) (.ref 23) (.ref 24), .sel (.ref 14) (.ref 18) (.ref 25), .sel (.ref 6) (.ref 13) (.ref 26)]
def machineProc73424 : Proc Load := ⟨3, native73424, (.ldr 27), 240⟩
def vmProc73424 : Proc Arg := ⟨3, source73424, (.ref 27), 240⟩
theorem checked73424 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native73424 (.ldr 27) =
      (vm calls (.ref 27) source73424 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native73424 (.ldr 27)
    source73424 (.ref 27) rfl rfl
#print axioms checked73424

def native74076 : List (Row Load) := [.call 65652 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 3)], .call 65652 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 3)], .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 1) (.wide 2 []), .sel (.ldr 7) (.wide 1 []) (.wide 0 []), .sel (.ldr 6) (.wide 1 []) (.ldr 8), .pair .eq (.ldr 0) (.wide 4 []), .pair .eq (.ldr 0) (.wide 5 []), .sel (.ldr 11) (.wide 17 []) (.wide 18 []), .sel (.ldr 10) (.wide 16 []) (.ldr 12), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 9) (.wide 1 []), .call 66156 [(.wide 200 []), (.wide 12 []), (.ldr 2), (.ldr 4)], .call 66156 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 15) (.ldr 16) (.ldr 17), .pair .eq (.ldr 0) (.wide 3 []), .call 73000 [(.ldr 1), (.ldr 2), (.ldr 3)], .pair .ge (.ldr 0) (.wide 4 []), .pair .le (.ldr 0) (.wide 6 []), .sel (.ldr 21) (.ldr 22) (.wide 0 []), .pair .eq (.ldr 1) (.wide 3 []), .call 66156 [(.wide 200 []), (.ldr 13), (.wide 1 []), (.ldr 4)], .call 66156 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 24) (.ldr 25) (.ldr 26), .call 73424 [(.ldr 0), (.ldr 1), (.ldr 3)], .sel (.ldr 23) (.ldr 27) (.ldr 28), .sel (.ldr 19) (.ldr 20) (.ldr 29), .sel (.ldr 14) (.ldr 18) (.ldr 30)]
def source74076 : List (Row Arg) := [.call 65652 [(.imm 200), (.imm 1), (.imm 1), (.ref 3)], .call 65652 [(.imm 405), (.imm 1), (.imm 1), (.ref 3)], .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 1) (.imm 2), .sel (.ref 7) (.imm 1) (.imm 0), .sel (.ref 6) (.imm 1) (.ref 8), .pair .eq (.ref 0) (.imm 4), .pair .eq (.ref 0) (.imm 5), .sel (.ref 11) (.imm 17) (.imm 18), .sel (.ref 10) (.imm 16) (.ref 12), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 9) (.imm 1), .call 66156 [(.imm 200), (.imm 12), (.ref 2), (.ref 4)], .call 66156 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 15) (.ref 16) (.ref 17), .pair .eq (.ref 0) (.imm 3), .call 73000 [(.ref 1), (.ref 2), (.ref 3)], .pair .ge (.ref 0) (.imm 4), .pair .le (.ref 0) (.imm 6), .sel (.ref 21) (.ref 22) (.imm 0), .pair .eq (.ref 1) (.imm 3), .call 66156 [(.imm 200), (.ref 13), (.imm 1), (.ref 4)], .call 66156 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 24) (.ref 25) (.ref 26), .call 73424 [(.ref 0), (.ref 1), (.ref 3)], .sel (.ref 23) (.ref 27) (.ref 28), .sel (.ref 19) (.ref 20) (.ref 29), .sel (.ref 14) (.ref 18) (.ref 30)]
def machineProc74076 : Proc Load := ⟨4, native74076, (.ldr 31), 272⟩
def vmProc74076 : Proc Arg := ⟨4, source74076, (.ref 31), 272⟩
theorem checked74076 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native74076 (.ldr 31) =
      (vm calls (.ref 31) source74076 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native74076 (.ldr 31)
    source74076 (.ref 31) rfl rfl
#print axioms checked74076

def native74772 : List (Row Load) := [.call 62180 [(.ldr 1)], .pair .eq (.ldr 4) (.wide 2 []), .sel (.ldr 5) (.wide 0 []) (.wide 1 []), .pair .bit_and (.ldr 3) (.wide 1 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 4) (.wide 2 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.ldr 10), .call 65652 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 65652 [(.wide 204 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 65652 [(.wide 401 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 65652 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .pair .eq (.ldr 4) (.wide 6 []), .call 66156 [(.wide 204 []), (.wide 19 []), (.wide 0 []), (.ldr 13)], .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 11) (.wide 1 []), .call 66156 [(.wide 200 []), (.wide 10 []), (.ldr 6), (.ldr 12)], .call 66156 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 15)], .sel (.ldr 19) (.ldr 20) (.ldr 21), .pair .eq (.ldr 2) (.wide 0 []), .call 66156 [(.wide 401 []), (.wide 11 []), (.wide 1 []), (.ldr 14)], .call 74076 [(.ldr 0), (.ldr 4), (.ldr 6), (.ldr 7)], .sel (.ldr 23) (.ldr 24) (.ldr 25), .sel (.ldr 18) (.ldr 22) (.ldr 26), .sel (.ldr 16) (.ldr 17) (.ldr 27)]
def source74772 : List (Row Arg) := [.call 62180 [(.ref 1)], .pair .eq (.ref 4) (.imm 2), .sel (.ref 5) (.imm 0) (.imm 1), .pair .bit_and (.ref 3) (.imm 1), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 4) (.imm 2), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.imm 1) (.ref 10), .call 65652 [(.imm 200), (.imm 1), (.imm 1), (.ref 7)], .call 65652 [(.imm 204), (.imm 1), (.imm 1), (.ref 7)], .call 65652 [(.imm 401), (.imm 1), (.imm 1), (.ref 7)], .call 65652 [(.imm 405), (.imm 1), (.imm 1), (.ref 7)], .pair .eq (.ref 4) (.imm 6), .call 66156 [(.imm 204), (.imm 19), (.imm 0), (.ref 13)], .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 11) (.imm 1), .call 66156 [(.imm 200), (.imm 10), (.ref 6), (.ref 12)], .call 66156 [(.imm 405), (.imm 30), (.imm 1), (.ref 15)], .sel (.ref 19) (.ref 20) (.ref 21), .pair .eq (.ref 2) (.imm 0), .call 66156 [(.imm 401), (.imm 11), (.imm 1), (.ref 14)], .call 74076 [(.ref 0), (.ref 4), (.ref 6), (.ref 7)], .sel (.ref 23) (.ref 24) (.ref 25), .sel (.ref 18) (.ref 22) (.ref 26), .sel (.ref 16) (.ref 17) (.ref 27)]
def machineProc74772 : Proc Load := ⟨4, native74772, (.ldr 28), 240⟩
def vmProc74772 : Proc Arg := ⟨4, source74772, (.ref 28), 240⟩
theorem checked74772 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native74772 (.ldr 28) =
      (vm calls (.ref 28) source74772 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native74772 (.ldr 28)
    source74772 (.ref 28) rfl rfl
#print axioms checked74772

def native75404 : List (Row Load) := [.pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 3) (.wide 1 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65023⟩]), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .shl (.ldr 9) (.wide 57 []), .pair .bit_or (.ldr 8) (.ldr 10), .sel (.ldr 5) (.ldr 11) (.ldr 0), .pair .ushr (.ldr 1) (.wide 1 []), .pair .bit_and (.ldr 13) (.wide 1 []), .pair .eq (.ldr 14) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 1 []), .pair .bit_and (.ldr 16) (.wide 3 []), .pair .bit_and (.ldr 12) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 62463⟩]), .pair .bit_and (.ldr 17) (.wide 3 []), .pair .shl (.ldr 19) (.wide 58 []), .pair .bit_or (.ldr 18) (.ldr 20), .sel (.ldr 15) (.ldr 21) (.ldr 12), .pair .ushr (.ldr 1) (.wide 2 []), .pair .bit_and (.ldr 23) (.wide 1 []), .pair .eq (.ldr 24) (.wide 1 []), .pair .bit_and (.ldr 22) (.wide 65535 [⟨1, 65295⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 3 []) (.wide 15 []), .pair .shl (.ldr 27) (.wide 20 []), .pair .bit_or (.ldr 26) (.ldr 28), .sel (.ldr 25) (.ldr 29) (.ldr 22), .pair .ushr (.ldr 1) (.wide 3 []), .pair .bit_and (.ldr 31) (.wide 1 []), .pair .eq (.ldr 32) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 3 []), .pair .bit_and (.ldr 34) (.wide 1 []), .pair .bit_and (.ldr 30) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 61439⟩]), .pair .bit_and (.ldr 35) (.wide 1 []), .pair .shl (.ldr 37) (.wide 60 []), .pair .bit_or (.ldr 36) (.ldr 38), .sel (.ldr 33) (.ldr 39) (.ldr 30), .pair .bit_and (.ldr 1) (.wide 15 []), .pair .gt (.ldr 41) (.wide 0 []), .pair .bit_and (.ldr 40) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65279⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 44) (.wide 56 []), .pair .bit_or (.ldr 43) (.ldr 45), .sel (.ldr 42) (.ldr 46) (.ldr 40)]
def source75404 : List (Row Arg) := [.pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 3) (.imm 1), .pair .eq (.ref 4) (.imm 1), .pair .ushr (.ref 2) (.imm 0), .pair .bit_and (.ref 6) (.imm 1), .pair .bit_and (.ref 0) (.imm 18302628885633695743), .pair .bit_and (.ref 7) (.imm 1), .pair .shl (.ref 9) (.imm 57), .pair .bit_or (.ref 8) (.ref 10), .sel (.ref 5) (.ref 11) (.ref 0), .pair .ushr (.ref 1) (.imm 1), .pair .bit_and (.ref 13) (.imm 1), .pair .eq (.ref 14) (.imm 1), .pair .ushr (.ref 2) (.imm 1), .pair .bit_and (.ref 16) (.imm 3), .pair .bit_and (.ref 12) (.imm 17582052945254416383), .pair .bit_and (.ref 17) (.imm 3), .pair .shl (.ref 19) (.imm 58), .pair .bit_or (.ref 18) (.ref 20), .sel (.ref 15) (.ref 21) (.ref 12), .pair .ushr (.ref 1) (.imm 2), .pair .bit_and (.ref 23) (.imm 1), .pair .eq (.ref 24) (.imm 1), .pair .bit_and (.ref 22) (.imm 18446744073693822975), .pair .bit_and (.imm 3) (.imm 15), .pair .shl (.ref 27) (.imm 20), .pair .bit_or (.ref 26) (.ref 28), .sel (.ref 25) (.ref 29) (.ref 22), .pair .ushr (.ref 1) (.imm 3), .pair .bit_and (.ref 31) (.imm 1), .pair .eq (.ref 32) (.imm 1), .pair .ushr (.ref 2) (.imm 3), .pair .bit_and (.ref 34) (.imm 1), .pair .bit_and (.ref 30) (.imm 17293822569102704639), .pair .bit_and (.ref 35) (.imm 1), .pair .shl (.ref 37) (.imm 60), .pair .bit_or (.ref 36) (.ref 38), .sel (.ref 33) (.ref 39) (.ref 30), .pair .bit_and (.ref 1) (.imm 15), .pair .gt (.ref 41) (.imm 0), .pair .bit_and (.ref 40) (.imm 18374686479671623679), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 44) (.imm 56), .pair .bit_or (.ref 43) (.ref 45), .sel (.ref 42) (.ref 46) (.ref 40)]
def machineProc75404 : Proc Load := ⟨3, native75404, (.ldr 47), 400⟩
def vmProc75404 : Proc Arg := ⟨3, source75404, (.ref 47), 400⟩
theorem checked75404 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 400 native75404 (.ldr 47) =
      (vm calls (.ref 47) source75404 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 400 native75404 (.ldr 47)
    source75404 (.ref 47) rfl rfl
#print axioms checked75404

def native76280 : List (Row Load) := [.pair .bit_and (.ldr 1) (.wide 3 []), .pair .eq (.ldr 3) (.wide 3 []), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 5) (.wide 32767 []), .call 23868 [(.ldr 6)], .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 7) (.wide 65535 []), .pair .shl (.ldr 9) (.wide 32 []), .pair .bit_or (.ldr 8) (.ldr 10), .pair .bit_and (.ldr 2) (.wide 255 []), .pair .bit_and (.ldr 11) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65280⟩]), .pair .bit_and (.ldr 12) (.wide 255 []), .pair .shl (.ldr 14) (.wide 48 []), .pair .bit_or (.ldr 13) (.ldr 15), .pair .bit_and (.ldr 16) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65279⟩]), .pair .bit_and (.wide 0 []) (.wide 1 []), .pair .shl (.ldr 18) (.wide 56 []), .pair .bit_or (.ldr 17) (.ldr 19), .sel (.ldr 4) (.ldr 20) (.ldr 0)]
def source76280 : List (Row Arg) := [.pair .bit_and (.ref 1) (.imm 3), .pair .eq (.ref 3) (.imm 3), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 5) (.imm 32767), .call 23868 [(.ref 6)], .pair .bit_and (.ref 0) (.imm 18446462603027808255), .pair .bit_and (.ref 7) (.imm 65535), .pair .shl (.ref 9) (.imm 32), .pair .bit_or (.ref 8) (.ref 10), .pair .bit_and (.ref 2) (.imm 255), .pair .bit_and (.ref 11) (.imm 18374967954648334335), .pair .bit_and (.ref 12) (.imm 255), .pair .shl (.ref 14) (.imm 48), .pair .bit_or (.ref 13) (.ref 15), .pair .bit_and (.ref 16) (.imm 18374686479671623679), .pair .bit_and (.imm 0) (.imm 1), .pair .shl (.ref 18) (.imm 56), .pair .bit_or (.ref 17) (.ref 19), .sel (.ref 4) (.ref 20) (.ref 0)]
def machineProc76280 : Proc Load := ⟨3, native76280, (.ldr 21), 192⟩
def vmProc76280 : Proc Arg := ⟨3, source76280, (.ref 21), 192⟩
theorem checked76280 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native76280 (.ldr 21) =
      (vm calls (.ref 21) source76280 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native76280 (.ldr 21)
    source76280 (.ref 21) rfl rfl
#print axioms checked76280

def native76664 : List (Row Load) := [.call 22744 [(.ldr 0), (.ldr 1)], .call 22744 [(.ldr 3), (.ldr 2)]]
def source76664 : List (Row Arg) := [.call 22744 [(.ref 0), (.ref 1)], .call 22744 [(.ref 3), (.ref 2)]]
def machineProc76664 : Proc Load := ⟨3, native76664, (.ldr 4), 48⟩
def vmProc76664 : Proc Arg := ⟨3, source76664, (.ref 4), 48⟩
theorem checked76664 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native76664 (.ldr 4) =
      (vm calls (.ref 4) source76664 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native76664 (.ldr 4)
    source76664 (.ref 4) rfl rfl
#print axioms checked76664

def native76740 : List (Row Load) := [.pair .gt (.ldr 0) (.wide 0 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 5) (.wide 14464 [⟨1, 1⟩]) (.wide 40000 []), .pair .wadd (.ldr 0) (.ldr 6), .sel (.ldr 4) (.ldr 7) (.ldr 0), .sel (.ldr 3) (.ldr 8) (.wide 0 [])]
def source76740 : List (Row Arg) := [.pair .gt (.ref 0) (.imm 0), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 1), .sel (.ref 5) (.imm 80000) (.imm 40000), .pair .wadd (.ref 0) (.ref 6), .sel (.ref 4) (.ref 7) (.ref 0), .sel (.ref 3) (.ref 8) (.imm 0)]
def machineProc76740 : Proc Load := ⟨3, native76740, (.ldr 9), 96⟩
def vmProc76740 : Proc Arg := ⟨3, source76740, (.ref 9), 96⟩
theorem checked76740 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native76740 (.ldr 9) =
      (vm calls (.ref 9) source76740 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native76740 (.ldr 9)
    source76740 (.ref 9) rfl rfl
#print axioms checked76740

def native76928 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 26 []), .pair .bit_and (.ldr 2) (.wide 63 []), .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 1023⟩]), .pair .bit_and (.ldr 4) (.wide 4095 []), .pair .shl (.ldr 5) (.wide 10 []), .pair .ushr (.ldr 4) (.wide 5 []), .pair .bit_and (.ldr 7) (.wide 4095 []), .pair .shl (.ldr 8) (.wide 10 []), .pair .bit_and (.ldr 4) (.wide 31 []), .pair .bit_or (.ldr 9) (.ldr 10), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 127⟩]), .pair .wsub (.ldr 4) (.ldr 1), .pair .bit_and (.ldr 13) (.wide 65535 [⟨1, 1023⟩]), .pair .bit_and (.ldr 4) (.wide 15 []), .pair .bit_xor (.ldr 15) (.wide 1 []), .pair .shl (.ldr 16) (.wide 12 []), .pair .eq (.ldr 3) (.wide 14 []), .pair .eq (.ldr 3) (.wide 15 []), .pair .eq (.ldr 3) (.wide 16 []), .pair .eq (.ldr 3) (.wide 17 []), .pair .eq (.ldr 3) (.wide 18 []), .pair .eq (.ldr 3) (.wide 19 []), .pair .eq (.ldr 3) (.wide 20 []), .pair .eq (.ldr 3) (.wide 21 []), .pair .eq (.ldr 3) (.wide 22 []), .sel (.ldr 26) (.wide 9513 [⟨1, 39626⟩]) (.wide 0 []), .sel (.ldr 25) (.wide 10537 [⟨1, 39626⟩]) (.ldr 27), .sel (.ldr 24) (.wide 8489 [⟨1, 39626⟩]) (.ldr 28), .sel (.ldr 23) (.wide 32041 [⟨1, 39690⟩]) (.ldr 29), .sel (.ldr 22) (.wide 297 [⟨1, 51978⟩]) (.ldr 30), .sel (.ldr 21) (.wide 297 [⟨1, 35594⟩]) (.ldr 31), .sel (.ldr 20) (.wide 297 [⟨1, 51722⟩]) (.ldr 32), .sel (.ldr 19) (.wide 297 [⟨1, 43530⟩]) (.ldr 33), .sel (.ldr 18) (.wide 297 [⟨1, 35338⟩]) (.ldr 34), .pair .eq (.ldr 3) (.wide 7 []), .pair .bit_or (.wide 0 [⟨1, 37888⟩]) (.ldr 14), .pair .eq (.ldr 3) (.wide 8 []), .pair .eq (.ldr 3) (.wide 9 []), .pair .eq (.ldr 3) (.wide 10 []), .pair .eq (.ldr 3) (.wide 11 []), .pair .eq (.ldr 3) (.wide 12 []), .pair .bit_or (.wide 2025 [⟨1, 39583⟩]) (.ldr 17), .pair .eq (.ldr 3) (.wide 13 []), .sel (.ldr 44) (.wide 960 [⟨1, 54879⟩]) (.ldr 35), .sel (.ldr 42) (.ldr 43) (.ldr 45), .sel (.ldr 41) (.wide 319 [⟨1, 60170⟩]) (.ldr 46), .sel (.ldr 40) (.wide 4425 [⟨1, 39563⟩]) (.ldr 47), .sel (.ldr 39) (.wide 319 [⟨1, 61696⟩]) (.ldr 48), .sel (.ldr 38) (.wide 1001 [⟨1, 43520⟩]) (.ldr 49), .sel (.ldr 36) (.ldr 37) (.ldr 50), .pair .eq (.ldr 3) (.wide 1 []), .pair .bit_or (.wide 1023 [⟨1, 53504⟩]) (.ldr 6), .pair .eq (.ldr 3) (.wide 2 []), .pair .bit_or (.wide 1023 [⟨1, 37120⟩]) (.ldr 6), .pair .eq (.ldr 3) (.wide 3 []), .pair .bit_or (.wide 992 [⟨1, 63744⟩]) (.ldr 11), .pair .eq (.ldr 3) (.wide 4 []), .pair .bit_or (.wide 992 [⟨1, 63808⟩]) (.ldr 11), .pair .eq (.ldr 3) (.wide 5 []), .pair .bit_or (.wide 0 [⟨1, 53888⟩]) (.ldr 12), .pair .eq (.ldr 3) (.wide 6 []), .pair .bit_or (.wide 0 [⟨1, 62080⟩]) (.ldr 12), .sel (.ldr 62) (.ldr 63) (.ldr 51), .sel (.ldr 60) (.ldr 61) (.ldr 64), .sel (.ldr 58) (.ldr 59) (.ldr 65), .sel (.ldr 56) (.ldr 57) (.ldr 66), .sel (.ldr 54) (.ldr 55) (.ldr 67), .sel (.ldr 52) (.ldr 53) (.ldr 68)]
def source76928 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 26), .pair .bit_and (.ref 2) (.imm 63), .pair .bit_and (.ref 0) (.imm 67108863), .pair .bit_and (.ref 4) (.imm 4095), .pair .shl (.ref 5) (.imm 10), .pair .ushr (.ref 4) (.imm 5), .pair .bit_and (.ref 7) (.imm 4095), .pair .shl (.ref 8) (.imm 10), .pair .bit_and (.ref 4) (.imm 31), .pair .bit_or (.ref 9) (.ref 10), .pair .bit_and (.ref 4) (.imm 8388607), .pair .wsub (.ref 4) (.ref 1), .pair .bit_and (.ref 13) (.imm 67108863), .pair .bit_and (.ref 4) (.imm 15), .pair .bit_xor (.ref 15) (.imm 1), .pair .shl (.ref 16) (.imm 12), .pair .eq (.ref 3) (.imm 14), .pair .eq (.ref 3) (.imm 15), .pair .eq (.ref 3) (.imm 16), .pair .eq (.ref 3) (.imm 17), .pair .eq (.ref 3) (.imm 18), .pair .eq (.ref 3) (.imm 19), .pair .eq (.ref 3) (.imm 20), .pair .eq (.ref 3) (.imm 21), .pair .eq (.ref 3) (.imm 22), .sel (.ref 26) (.imm 2596939049) (.imm 0), .sel (.ref 25) (.imm 2596940073) (.ref 27), .sel (.ref 24) (.imm 2596938025) (.ref 28), .sel (.ref 23) (.imm 2601155881) (.ref 29), .sel (.ref 22) (.imm 3406430505) (.ref 30), .sel (.ref 21) (.imm 2332688681) (.ref 31), .sel (.ref 20) (.imm 3389653289) (.ref 32), .sel (.ref 19) (.imm 2852782377) (.ref 33), .sel (.ref 18) (.imm 2315911465) (.ref 34), .pair .eq (.ref 3) (.imm 7), .pair .bit_or (.imm 2483027968) (.ref 14), .pair .eq (.ref 3) (.imm 8), .pair .eq (.ref 3) (.imm 9), .pair .eq (.ref 3) (.imm 10), .pair .eq (.ref 3) (.imm 11), .pair .eq (.ref 3) (.imm 12), .pair .bit_or (.imm 2594113513) (.ref 17), .pair .eq (.ref 3) (.imm 13), .sel (.ref 44) (.imm 3596551104) (.ref 35), .sel (.ref 42) (.ref 43) (.ref 45), .sel (.ref 41) (.imm 3943301439) (.ref 46), .sel (.ref 40) (.imm 2592805193) (.ref 47), .sel (.ref 39) (.imm 4043309375) (.ref 48), .sel (.ref 38) (.imm 2852127721) (.ref 49), .sel (.ref 36) (.ref 37) (.ref 50), .pair .eq (.ref 3) (.imm 1), .pair .bit_or (.imm 3506439167) (.ref 6), .pair .eq (.ref 3) (.imm 2), .pair .bit_or (.imm 2432697343) (.ref 6), .pair .eq (.ref 3) (.imm 3), .pair .bit_or (.imm 4177527776) (.ref 11), .pair .eq (.ref 3) (.imm 4), .pair .bit_or (.imm 4181722080) (.ref 11), .pair .eq (.ref 3) (.imm 5), .pair .bit_or (.imm 3531603968) (.ref 12), .pair .eq (.ref 3) (.imm 6), .pair .bit_or (.imm 4068474880) (.ref 12), .sel (.ref 62) (.ref 63) (.ref 51), .sel (.ref 60) (.ref 61) (.ref 64), .sel (.ref 58) (.ref 59) (.ref 65), .sel (.ref 56) (.ref 57) (.ref 66), .sel (.ref 54) (.ref 55) (.ref 67), .sel (.ref 52) (.ref 53) (.ref 68)]
def machineProc76928 : Proc Load := ⟨2, native76928, (.ldr 69), 576⟩
def vmProc76928 : Proc Arg := ⟨2, source76928, (.ref 69), 576⟩
theorem checked76928 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 576 native76928 (.ldr 69) =
      (vm calls (.ref 69) source76928 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 576 native76928 (.ldr 69)
    source76928 (.ref 69) rfl rfl
#print axioms checked76928

def compiled : Program Load := [(0,machineProc0), (556,machineProc556), (1116,machineProc1116), (1788,machineProc1788), (2032,machineProc2032), (2216,machineProc2216), (2696,machineProc2696), (3088,machineProc3088), (3308,machineProc3308), (3624,machineProc3624), (4032,machineProc4032), (4300,machineProc4300), (4676,machineProc4676), (5020,machineProc5020), (5296,machineProc5296), (5468,machineProc5468), (5572,machineProc5572), (5936,machineProc5936), (6256,machineProc6256), (6420,machineProc6420), (6540,machineProc6540), (6684,machineProc6684), (7076,machineProc7076), (7304,machineProc7304), (7512,machineProc7512), (7572,machineProc7572), (7712,machineProc7712), (7964,machineProc7964), (8104,machineProc8104), (8236,machineProc8236), (8424,machineProc8424), (8680,machineProc8680), (8984,machineProc8984), (9456,machineProc9456), (9620,machineProc9620), (9836,machineProc9836), (10084,machineProc10084), (10388,machineProc10388), (10804,machineProc10804), (11092,machineProc11092), (11256,machineProc11256), (11520,machineProc11520), (12744,machineProc12744), (12888,machineProc12888), (13416,machineProc13416), (13660,machineProc13660), (14136,machineProc14136), (14428,machineProc14428), (14576,machineProc14576), (18752,machineProc18752), (20196,machineProc20196), (20256,machineProc20256), (20548,machineProc20548), (21060,machineProc21060), (21328,machineProc21328), (21644,machineProc21644), (22120,machineProc22120), (22396,machineProc22396), (22744,machineProc22744), (22812,machineProc22812), (23100,machineProc23100), (23624,machineProc23624), (23868,machineProc23868), (23988,machineProc23988), (24060,machineProc24060), (24456,machineProc24456), (25024,machineProc25024), (25444,machineProc25444), (25616,machineProc25616), (25760,machineProc25760), (26040,machineProc26040), (26528,machineProc26528), (26776,machineProc26776), (27080,machineProc27080), (27448,machineProc27448), (27976,machineProc27976), (28116,machineProc28116), (28364,machineProc28364), (28516,machineProc28516), (28732,machineProc28732), (28988,machineProc28988), (29228,machineProc29228), (29432,machineProc29432), (29700,machineProc29700), (29932,machineProc29932), (30316,machineProc30316), (30536,machineProc30536), (30708,machineProc30708), (31372,machineProc31372), (31572,machineProc31572), (31788,machineProc31788), (32032,machineProc32032), (32332,machineProc32332), (32996,machineProc32996), (33104,machineProc33104), (33288,machineProc33288), (33380,machineProc33380), (33456,machineProc33456), (33624,machineProc33624), (33760,machineProc33760), (33896,machineProc33896), (34076,machineProc34076), (34196,machineProc34196), (34316,machineProc34316), (34500,machineProc34500), (34696,machineProc34696), (35004,machineProc35004), (35204,machineProc35204), (35336,machineProc35336), (35504,machineProc35504), (36000,machineProc36000), (36460,machineProc36460), (36516,machineProc36516), (36572,machineProc36572), (36620,machineProc36620), (36700,machineProc36700), (36816,machineProc36816), (36872,machineProc36872), (36948,machineProc36948), (37012,machineProc37012), (37076,machineProc37076), (37140,machineProc37140), (38000,machineProc38000), (38392,machineProc38392), (38508,machineProc38508), (38984,machineProc38984), (39696,machineProc39696), (39812,machineProc39812), (39932,machineProc39932), (40004,machineProc40004), (40144,machineProc40144), (40192,machineProc40192), (40448,machineProc40448), (40560,machineProc40560), (40716,machineProc40716), (40912,machineProc40912), (41116,machineProc41116), (41620,machineProc41620), (42128,machineProc42128), (42336,machineProc42336), (42756,machineProc42756), (43584,machineProc43584), (43888,machineProc43888), (44008,machineProc44008), (44216,machineProc44216), (44824,machineProc44824), (44972,machineProc44972), (45228,machineProc45228), (45484,machineProc45484), (45944,machineProc45944), (46660,machineProc46660), (46776,machineProc46776), (46932,machineProc46932), (47212,machineProc47212), (47724,machineProc47724), (48200,machineProc48200), (48808,machineProc48808), (49452,machineProc49452), (50480,machineProc50480), (50616,machineProc50616), (51328,machineProc51328), (51932,machineProc51932), (52240,machineProc52240), (52380,machineProc52380), (53332,machineProc53332), (53536,machineProc53536), (53692,machineProc53692), (53896,machineProc53896), (54020,machineProc54020), (54132,machineProc54132), (54240,machineProc54240), (55332,machineProc55332), (56412,machineProc56412), (57516,machineProc57516), (57772,machineProc57772), (57960,machineProc57960), (58532,machineProc58532), (58712,machineProc58712), (59244,machineProc59244), (59384,machineProc59384), (59828,machineProc59828), (60208,machineProc60208), (60588,machineProc60588), (60804,machineProc60804), (60988,machineProc60988), (61220,machineProc61220), (61764,machineProc61764), (62180,machineProc62180), (62296,machineProc62296), (62576,machineProc62576), (62852,machineProc62852), (63056,machineProc63056), (63216,machineProc63216), (63492,machineProc63492), (63828,machineProc63828), (64116,machineProc64116), (64988,machineProc64988), (65108,machineProc65108), (65276,machineProc65276), (65416,machineProc65416), (65536,machineProc65536), (65652,machineProc65652), (66156,machineProc66156), (66488,machineProc66488), (66824,machineProc66824), (67464,machineProc67464), (68228,machineProc68228), (68440,machineProc68440), (69928,machineProc69928), (70144,machineProc70144), (70264,machineProc70264), (70984,machineProc70984), (71188,machineProc71188), (71788,machineProc71788), (71892,machineProc71892), (72928,machineProc72928), (73000,machineProc73000), (73424,machineProc73424), (74076,machineProc74076), (74772,machineProc74772), (75404,machineProc75404), (76280,machineProc76280), (76664,machineProc76664), (76740,machineProc76740), (76928,machineProc76928)]
def expected : Program Arg := [(0,vmProc0), (556,vmProc556), (1116,vmProc1116), (1788,vmProc1788), (2032,vmProc2032), (2216,vmProc2216), (2696,vmProc2696), (3088,vmProc3088), (3308,vmProc3308), (3624,vmProc3624), (4032,vmProc4032), (4300,vmProc4300), (4676,vmProc4676), (5020,vmProc5020), (5296,vmProc5296), (5468,vmProc5468), (5572,vmProc5572), (5936,vmProc5936), (6256,vmProc6256), (6420,vmProc6420), (6540,vmProc6540), (6684,vmProc6684), (7076,vmProc7076), (7304,vmProc7304), (7512,vmProc7512), (7572,vmProc7572), (7712,vmProc7712), (7964,vmProc7964), (8104,vmProc8104), (8236,vmProc8236), (8424,vmProc8424), (8680,vmProc8680), (8984,vmProc8984), (9456,vmProc9456), (9620,vmProc9620), (9836,vmProc9836), (10084,vmProc10084), (10388,vmProc10388), (10804,vmProc10804), (11092,vmProc11092), (11256,vmProc11256), (11520,vmProc11520), (12744,vmProc12744), (12888,vmProc12888), (13416,vmProc13416), (13660,vmProc13660), (14136,vmProc14136), (14428,vmProc14428), (14576,vmProc14576), (18752,vmProc18752), (20196,vmProc20196), (20256,vmProc20256), (20548,vmProc20548), (21060,vmProc21060), (21328,vmProc21328), (21644,vmProc21644), (22120,vmProc22120), (22396,vmProc22396), (22744,vmProc22744), (22812,vmProc22812), (23100,vmProc23100), (23624,vmProc23624), (23868,vmProc23868), (23988,vmProc23988), (24060,vmProc24060), (24456,vmProc24456), (25024,vmProc25024), (25444,vmProc25444), (25616,vmProc25616), (25760,vmProc25760), (26040,vmProc26040), (26528,vmProc26528), (26776,vmProc26776), (27080,vmProc27080), (27448,vmProc27448), (27976,vmProc27976), (28116,vmProc28116), (28364,vmProc28364), (28516,vmProc28516), (28732,vmProc28732), (28988,vmProc28988), (29228,vmProc29228), (29432,vmProc29432), (29700,vmProc29700), (29932,vmProc29932), (30316,vmProc30316), (30536,vmProc30536), (30708,vmProc30708), (31372,vmProc31372), (31572,vmProc31572), (31788,vmProc31788), (32032,vmProc32032), (32332,vmProc32332), (32996,vmProc32996), (33104,vmProc33104), (33288,vmProc33288), (33380,vmProc33380), (33456,vmProc33456), (33624,vmProc33624), (33760,vmProc33760), (33896,vmProc33896), (34076,vmProc34076), (34196,vmProc34196), (34316,vmProc34316), (34500,vmProc34500), (34696,vmProc34696), (35004,vmProc35004), (35204,vmProc35204), (35336,vmProc35336), (35504,vmProc35504), (36000,vmProc36000), (36460,vmProc36460), (36516,vmProc36516), (36572,vmProc36572), (36620,vmProc36620), (36700,vmProc36700), (36816,vmProc36816), (36872,vmProc36872), (36948,vmProc36948), (37012,vmProc37012), (37076,vmProc37076), (37140,vmProc37140), (38000,vmProc38000), (38392,vmProc38392), (38508,vmProc38508), (38984,vmProc38984), (39696,vmProc39696), (39812,vmProc39812), (39932,vmProc39932), (40004,vmProc40004), (40144,vmProc40144), (40192,vmProc40192), (40448,vmProc40448), (40560,vmProc40560), (40716,vmProc40716), (40912,vmProc40912), (41116,vmProc41116), (41620,vmProc41620), (42128,vmProc42128), (42336,vmProc42336), (42756,vmProc42756), (43584,vmProc43584), (43888,vmProc43888), (44008,vmProc44008), (44216,vmProc44216), (44824,vmProc44824), (44972,vmProc44972), (45228,vmProc45228), (45484,vmProc45484), (45944,vmProc45944), (46660,vmProc46660), (46776,vmProc46776), (46932,vmProc46932), (47212,vmProc47212), (47724,vmProc47724), (48200,vmProc48200), (48808,vmProc48808), (49452,vmProc49452), (50480,vmProc50480), (50616,vmProc50616), (51328,vmProc51328), (51932,vmProc51932), (52240,vmProc52240), (52380,vmProc52380), (53332,vmProc53332), (53536,vmProc53536), (53692,vmProc53692), (53896,vmProc53896), (54020,vmProc54020), (54132,vmProc54132), (54240,vmProc54240), (55332,vmProc55332), (56412,vmProc56412), (57516,vmProc57516), (57772,vmProc57772), (57960,vmProc57960), (58532,vmProc58532), (58712,vmProc58712), (59244,vmProc59244), (59384,vmProc59384), (59828,vmProc59828), (60208,vmProc60208), (60588,vmProc60588), (60804,vmProc60804), (60988,vmProc60988), (61220,vmProc61220), (61764,vmProc61764), (62180,vmProc62180), (62296,vmProc62296), (62576,vmProc62576), (62852,vmProc62852), (63056,vmProc63056), (63216,vmProc63216), (63492,vmProc63492), (63828,vmProc63828), (64116,vmProc64116), (64988,vmProc64988), (65108,vmProc65108), (65276,vmProc65276), (65416,vmProc65416), (65536,vmProc65536), (65652,vmProc65652), (66156,vmProc66156), (66488,vmProc66488), (66824,vmProc66824), (67464,vmProc67464), (68228,vmProc68228), (68440,vmProc68440), (69928,vmProc69928), (70144,vmProc70144), (70264,vmProc70264), (70984,vmProc70984), (71188,vmProc71188), (71788,vmProc71788), (71892,vmProc71892), (72928,vmProc72928), (73000,vmProc73000), (73424,vmProc73424), (74076,vmProc74076), (74772,vmProc74772), (75404,vmProc75404), (76280,vmProc76280), (76664,vmProc76664), (76740,vmProc76740), (76928,vmProc76928)]
theorem checked_program (resume : Nat → Nat → Word) (depth : Nat) (sp lr : Word)
    (target : Nat) (args : List Word) :
    enter compiled resume depth sp lr target args =
      (invoke expected depth target args).map (fun v => (v,lr,sp)) :=
  linked_correct compiled resume depth sp lr target args
#print axioms checked_program
end BAIFAIProver.Arm64
