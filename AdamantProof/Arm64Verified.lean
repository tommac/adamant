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

def native0 : List (Row Load) := [.pair .le (.ldr 0) (.ldr 1), .pair .wsub (.ldr 0) (.wide 1 []), .pair .wsub (.ldr 3) (.ldr 1), .pair .bit_and (.ldr 4) (.wide 63 []), .pair .wsub (.ldr 0) (.ldr 5), .sel (.ldr 2) (.wide 0 []) (.ldr 6)]
def source0 : List (Row Arg) := [.pair .le (.ref 0) (.ref 1), .pair .wsub (.ref 0) (.imm 1), .pair .wsub (.ref 3) (.ref 1), .pair .bit_and (.ref 4) (.imm 63), .pair .wsub (.ref 0) (.ref 5), .sel (.ref 2) (.imm 0) (.ref 6)]
def machineProc0 : Proc Load := ⟨2, native0, (.ldr 7), 80⟩
def vmProc0 : Proc Arg := ⟨2, source0, (.ref 7), 80⟩
theorem checked0 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native0 (.ldr 7) =
      (vm calls (.ref 7) source0 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native0 (.ldr 7)
    source0 (.ref 7) rfl rfl
#print axioms checked0

def native140 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 0 []), .pair .gt (.ldr 0) (.wide 5 []), .sel (.ldr 2) (.wide 5 []) (.ldr 0), .sel (.ldr 1) (.wide 0 []) (.ldr 3), .pair .shl (.wide 100 []) (.ldr 4)]
def source140 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 0), .pair .gt (.ref 0) (.imm 5), .sel (.ref 2) (.imm 5) (.ref 0), .sel (.ref 1) (.imm 0) (.ref 3), .pair .shl (.imm 100) (.ref 4)]
def machineProc140 : Proc Load := ⟨1, native140, (.ldr 5), 64⟩
def vmProc140 : Proc Arg := ⟨1, source140, (.ref 5), 64⟩
theorem checked140 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native140 (.ldr 5) =
      (vm calls (.ref 5) source140 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native140 (.ldr 5)
    source140 (.ref 5) rfl rfl
#print axioms checked140

def native272 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 16 []), .pair .lt (.ldr 2) (.wide 2 []), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .eq (.ldr 7) (.wide 1 []), .pair .eq (.ldr 3) (.wide 3 []), .pair .gt (.ldr 3) (.wide 0 []), .sel (.ldr 8) (.ldr 9) (.ldr 10), .sel (.ldr 5) (.ldr 11) (.wide 0 []), .sel (.ldr 4) (.ldr 12) (.wide 0 []), .pair .eq (.ldr 2) (.wide 0 []), .sel (.ldr 13) (.ldr 14) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 16) (.wide 65535 [⟨1, 255⟩]), .pair .eq (.ldr 17) (.wide 0 []), .pair .ge (.ldr 3) (.wide 2 []), .sel (.ldr 15) (.ldr 19) (.wide 0 []), .pair .eq (.ldr 3) (.wide 2 []), .sel (.ldr 18) (.ldr 21) (.wide 0 []), .sel (.ldr 15) (.ldr 22) (.wide 0 []), .sel (.ldr 15) (.wide 1 []) (.wide 0 []), .sel (.ldr 20) (.wide 2 []) (.wide 0 []), .pair .bit_or (.ldr 24) (.ldr 25), .pair .eq (.ldr 3) (.wide 3 []), .sel (.ldr 27) (.wide 4 []) (.wide 0 []), .sel (.ldr 13) (.ldr 28) (.wide 0 []), .sel (.ldr 23) (.wide 8 []) (.wide 0 []), .pair .bit_or (.ldr 29) (.ldr 30), .pair .bit_or (.ldr 26) (.ldr 31)]
def source272 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 16), .pair .lt (.ref 2) (.imm 2), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 6) (.imm 255), .pair .eq (.ref 7) (.imm 1), .pair .eq (.ref 3) (.imm 3), .pair .gt (.ref 3) (.imm 0), .sel (.ref 8) (.ref 9) (.ref 10), .sel (.ref 5) (.ref 11) (.imm 0), .sel (.ref 4) (.ref 12) (.imm 0), .pair .eq (.ref 2) (.imm 0), .sel (.ref 13) (.ref 14) (.imm 0), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 16) (.imm 16777215), .pair .eq (.ref 17) (.imm 0), .pair .ge (.ref 3) (.imm 2), .sel (.ref 15) (.ref 19) (.imm 0), .pair .eq (.ref 3) (.imm 2), .sel (.ref 18) (.ref 21) (.imm 0), .sel (.ref 15) (.ref 22) (.imm 0), .sel (.ref 15) (.imm 1) (.imm 0), .sel (.ref 20) (.imm 2) (.imm 0), .pair .bit_or (.ref 24) (.ref 25), .pair .eq (.ref 3) (.imm 3), .sel (.ref 27) (.imm 4) (.imm 0), .sel (.ref 13) (.ref 28) (.imm 0), .sel (.ref 23) (.imm 8) (.imm 0), .pair .bit_or (.ref 29) (.ref 30), .pair .bit_or (.ref 26) (.ref 31)]
def machineProc272 : Proc Load := ⟨4, native272, (.ldr 32), 272⟩
def vmProc272 : Proc Arg := ⟨4, source272, (.ref 32), 272⟩
theorem checked272 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native272 (.ldr 32) =
      (vm calls (.ref 32) source272 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native272 (.ldr 32)
    source272 (.ref 32) rfl rfl
#print axioms checked272

def native916 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 2) (.wide 0 []), .sel (.ldr 5) (.wide 0 []) (.wide 1538 []), .pair .eq (.ldr 1) (.wide 2 []), .pair .eq (.ldr 0) (.wide 1 []), .sel (.ldr 8) (.wide 1 []) (.wide 2 []), .sel (.ldr 7) (.ldr 9) (.wide 1538 []), .sel (.ldr 4) (.ldr 6) (.ldr 10), .sel (.ldr 3) (.wide 0 []) (.ldr 11)]
def source916 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 2) (.imm 0), .sel (.ref 5) (.imm 0) (.imm 1538), .pair .eq (.ref 1) (.imm 2), .pair .eq (.ref 0) (.imm 1), .sel (.ref 8) (.imm 1) (.imm 2), .sel (.ref 7) (.ref 9) (.imm 1538), .sel (.ref 4) (.ref 6) (.ref 10), .sel (.ref 3) (.imm 0) (.ref 11)]
def machineProc916 : Proc Load := ⟨3, native916, (.ldr 12), 112⟩
def vmProc916 : Proc Arg := ⟨3, source916, (.ref 12), 112⟩
theorem checked916 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native916 (.ldr 12) =
      (vm calls (.ref 12) source916 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native916 (.ldr 12)
    source916 (.ref 12) rfl rfl
#print axioms checked916

def native1172 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 1 []), .pair .le (.ldr 0) (.wide 7 []), .sel (.ldr 4) (.ldr 5) (.wide 0 []), .pair .ge (.ldr 1) (.wide 6 []), .pair .le (.ldr 1) (.wide 63 []), .sel (.ldr 7) (.ldr 8) (.wide 0 []), .pair .ge (.ldr 2) (.wide 0 []), .pair .le (.ldr 2) (.wide 63 []), .sel (.ldr 10) (.ldr 11) (.wide 0 []), .pair .ge (.ldr 3) (.wide 0 []), .pair .le (.ldr 3) (.wide 15 []), .sel (.ldr 13) (.ldr 14) (.wide 0 []), .pair .ne (.ldr 2) (.wide 0 []), .pair .bit_and (.ldr 3) (.wide 12 []), .pair .ne (.ldr 17) (.wide 0 []), .sel (.ldr 18) (.wide 0 []) (.wide 1 []), .sel (.ldr 16) (.ldr 18) (.ldr 19), .sel (.ldr 20) (.wide 1 []) (.wide 0 []), .sel (.ldr 15) (.ldr 21) (.wide 0 []), .sel (.ldr 12) (.ldr 22) (.wide 0 []), .sel (.ldr 9) (.ldr 23) (.wide 0 []), .sel (.ldr 6) (.ldr 24) (.wide 0 [])]
def source1172 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 1), .pair .le (.ref 0) (.imm 7), .sel (.ref 4) (.ref 5) (.imm 0), .pair .ge (.ref 1) (.imm 6), .pair .le (.ref 1) (.imm 63), .sel (.ref 7) (.ref 8) (.imm 0), .pair .ge (.ref 2) (.imm 0), .pair .le (.ref 2) (.imm 63), .sel (.ref 10) (.ref 11) (.imm 0), .pair .ge (.ref 3) (.imm 0), .pair .le (.ref 3) (.imm 15), .sel (.ref 13) (.ref 14) (.imm 0), .pair .ne (.ref 2) (.imm 0), .pair .bit_and (.ref 3) (.imm 12), .pair .ne (.ref 17) (.imm 0), .sel (.ref 18) (.imm 0) (.imm 1), .sel (.ref 16) (.ref 18) (.ref 19), .sel (.ref 20) (.imm 1) (.imm 0), .sel (.ref 15) (.ref 21) (.imm 0), .sel (.ref 12) (.ref 22) (.imm 0), .sel (.ref 9) (.ref 23) (.imm 0), .sel (.ref 6) (.ref 24) (.imm 0)]
def machineProc1172 : Proc Load := ⟨4, native1172, (.ldr 25), 224⟩
def vmProc1172 : Proc Arg := ⟨4, source1172, (.ref 25), 224⟩
theorem checked1172 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native1172 (.ldr 25) =
      (vm calls (.ref 25) source1172 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native1172 (.ldr 25)
    source1172 (.ref 25) rfl rfl
#print axioms checked1172

def native1692 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 4095⟩, ⟨2, 65532⟩, ⟨3, 4095⟩])]
def source1692 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 1152921487695413247)]
def machineProc1692 : Proc Load := ⟨1, native1692, (.ldr 1), 32⟩
def vmProc1692 : Proc Arg := ⟨1, source1692, (.ref 1), 32⟩
theorem checked1692 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native1692 (.ldr 1) =
      (vm calls (.ref 1) source1692 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native1692 (.ldr 1)
    source1692 (.ref 1) rfl rfl
#print axioms checked1692

def native1748 : List (Row Load) := [.call 63032 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .call 63032 [(.wide 404 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .call 63032 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .pair .eq (.ldr 0) (.wide 7 []), .pair .eq (.ldr 1) (.wide 4 []), .call 63904 [(.wide 200 []), (.wide 25 []), (.wide 1 []), (.ldr 3)], .pair .eq (.ldr 1) (.wide 1 []), .call 63904 [(.wide 200 []), (.wide 26 []), (.wide 1 []), (.ldr 3)], .call 63904 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 9) (.ldr 10) (.ldr 11), .sel (.ldr 7) (.ldr 8) (.ldr 12), .pair .eq (.ldr 0) (.wide 8 []), .pair .eq (.ldr 1) (.wide 4 []), .call 63904 [(.wide 200 []), (.wide 27 []), (.wide 1 []), (.ldr 3)], .call 63904 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 15) (.ldr 16) (.ldr 17), .pair .eq (.ldr 0) (.wide 9 []), .pair .eq (.ldr 1) (.wide 3 []), .call 63904 [(.wide 200 []), (.wide 28 []), (.wide 1 []), (.ldr 3)], .call 63904 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 20) (.ldr 21) (.ldr 22), .call 63904 [(.wide 404 []), (.wide 3 []), (.wide 1 []), (.ldr 4)], .sel (.ldr 19) (.ldr 23) (.ldr 24), .sel (.ldr 14) (.ldr 18) (.ldr 25), .sel (.ldr 6) (.ldr 13) (.ldr 26)]
def source1748 : List (Row Arg) := [.call 63032 [(.imm 200), (.imm 1), (.imm 1), (.ref 2)], .call 63032 [(.imm 404), (.imm 1), (.imm 1), (.ref 2)], .call 63032 [(.imm 405), (.imm 1), (.imm 1), (.ref 2)], .pair .eq (.ref 0) (.imm 7), .pair .eq (.ref 1) (.imm 4), .call 63904 [(.imm 200), (.imm 25), (.imm 1), (.ref 3)], .pair .eq (.ref 1) (.imm 1), .call 63904 [(.imm 200), (.imm 26), (.imm 1), (.ref 3)], .call 63904 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 9) (.ref 10) (.ref 11), .sel (.ref 7) (.ref 8) (.ref 12), .pair .eq (.ref 0) (.imm 8), .pair .eq (.ref 1) (.imm 4), .call 63904 [(.imm 200), (.imm 27), (.imm 1), (.ref 3)], .call 63904 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 15) (.ref 16) (.ref 17), .pair .eq (.ref 0) (.imm 9), .pair .eq (.ref 1) (.imm 3), .call 63904 [(.imm 200), (.imm 28), (.imm 1), (.ref 3)], .call 63904 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 20) (.ref 21) (.ref 22), .call 63904 [(.imm 404), (.imm 3), (.imm 1), (.ref 4)], .sel (.ref 19) (.ref 23) (.ref 24), .sel (.ref 14) (.ref 18) (.ref 25), .sel (.ref 6) (.ref 13) (.ref 26)]
def machineProc1748 : Proc Load := ⟨3, native1748, (.ldr 27), 240⟩
def vmProc1748 : Proc Arg := ⟨3, source1748, (.ref 27), 240⟩
theorem checked1748 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native1748 (.ldr 27) =
      (vm calls (.ref 27) source1748 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native1748 (.ldr 27)
    source1748 (.ref 27) rfl rfl
#print axioms checked1748

def native2400 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 3 []), .pair .ge (.ldr 1) (.wide 14 []), .pair .ge (.ldr 2) (.wide 0 []), .pair .wadd (.ldr 1) (.ldr 2), .pair .le (.ldr 7) (.ldr 3), .sel (.ldr 8) (.wide 1 []) (.wide 0 []), .sel (.ldr 6) (.ldr 9) (.wide 0 []), .sel (.ldr 5) (.ldr 10) (.wide 0 []), .sel (.ldr 4) (.ldr 11) (.wide 0 [])]
def source2400 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 3), .pair .ge (.ref 1) (.imm 14), .pair .ge (.ref 2) (.imm 0), .pair .wadd (.ref 1) (.ref 2), .pair .le (.ref 7) (.ref 3), .sel (.ref 8) (.imm 1) (.imm 0), .sel (.ref 6) (.ref 9) (.imm 0), .sel (.ref 5) (.ref 10) (.imm 0), .sel (.ref 4) (.ref 11) (.imm 0)]
def machineProc2400 : Proc Load := ⟨4, native2400, (.ldr 12), 112⟩
def vmProc2400 : Proc Arg := ⟨4, source2400, (.ref 12), 112⟩
theorem checked2400 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native2400 (.ldr 12) =
      (vm calls (.ref 12) source2400 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native2400 (.ldr 12)
    source2400 (.ref 12) rfl rfl
#print axioms checked2400

def native2632 : List (Row Load) := [.pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 16 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .eq (.ldr 8) (.wide 1 []), .pair .ge (.ldr 5) (.wide 1 []), .pair .le (.ldr 5) (.wide 64 []), .pair .ge (.ldr 2) (.wide 1 []), .pair .le (.ldr 2) (.ldr 3), .sel (.ldr 13) (.wide 1 []) (.wide 0 []), .sel (.ldr 12) (.ldr 14) (.wide 0 []), .sel (.ldr 11) (.ldr 15) (.wide 0 []), .sel (.ldr 10) (.ldr 16) (.wide 0 []), .sel (.ldr 9) (.ldr 17) (.wide 0 []), .sel (.ldr 6) (.ldr 18) (.wide 0 [])]
def source2632 : List (Row Arg) := [.pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .eq (.ref 0) (.imm 1), .pair .ushr (.ref 1) (.imm 16), .pair .bit_and (.ref 7) (.imm 1), .pair .eq (.ref 8) (.imm 1), .pair .ge (.ref 5) (.imm 1), .pair .le (.ref 5) (.imm 64), .pair .ge (.ref 2) (.imm 1), .pair .le (.ref 2) (.ref 3), .sel (.ref 13) (.imm 1) (.imm 0), .sel (.ref 12) (.ref 14) (.imm 0), .sel (.ref 11) (.ref 15) (.imm 0), .sel (.ref 10) (.ref 16) (.imm 0), .sel (.ref 9) (.ref 17) (.imm 0), .sel (.ref 6) (.ref 18) (.imm 0)]
def machineProc2632 : Proc Load := ⟨4, native2632, (.ldr 19), 176⟩
def vmProc2632 : Proc Arg := ⟨4, source2632, (.ref 19), 176⟩
theorem checked2632 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native2632 (.ldr 19) =
      (vm calls (.ref 19) source2632 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native2632 (.ldr 19)
    source2632 (.ref 19) rfl rfl
#print axioms checked2632

def native3000 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 3) (.wide 0 []), .pair .wadd (.ldr 0) (.ldr 1), .pair .le (.ldr 6) (.ldr 2), .pair .wadd (.ldr 2) (.ldr 3), .pair .le (.ldr 8) (.ldr 0), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 7) (.wide 1 []) (.ldr 10), .sel (.ldr 5) (.wide 1 []) (.ldr 11), .sel (.ldr 4) (.wide 1 []) (.ldr 12)]
def source3000 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 3) (.imm 0), .pair .wadd (.ref 0) (.ref 1), .pair .le (.ref 6) (.ref 2), .pair .wadd (.ref 2) (.ref 3), .pair .le (.ref 8) (.ref 0), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 7) (.imm 1) (.ref 10), .sel (.ref 5) (.imm 1) (.ref 11), .sel (.ref 4) (.imm 1) (.ref 12)]
def machineProc3000 : Proc Load := ⟨4, native3000, (.ldr 13), 128⟩
def vmProc3000 : Proc Arg := ⟨4, source3000, (.ref 13), 128⟩
theorem checked3000 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native3000 (.ldr 13) =
      (vm calls (.ref 13) source3000 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native3000 (.ldr 13)
    source3000 (.ref 13) rfl rfl
#print axioms checked3000

def native3248 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 1 []), .pair .le (.ldr 0) (.wide 8 []), .sel (.ldr 2) (.ldr 3) (.wide 0 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 1) (.wide 2 []), .sel (.ldr 7) (.wide 49 []) (.wide 42 []), .sel (.ldr 6) (.wide 48 []) (.ldr 8), .pair .wadd (.ldr 0) (.wide 39 []), .sel (.ldr 5) (.ldr 9) (.ldr 10), .sel (.ldr 4) (.ldr 11) (.wide 21 [])]
def source3248 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 1), .pair .le (.ref 0) (.imm 8), .sel (.ref 2) (.ref 3) (.imm 0), .pair .eq (.ref 0) (.imm 3), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 1) (.imm 2), .sel (.ref 7) (.imm 49) (.imm 42), .sel (.ref 6) (.imm 48) (.ref 8), .pair .wadd (.ref 0) (.imm 39), .sel (.ref 5) (.ref 9) (.ref 10), .sel (.ref 4) (.ref 11) (.imm 21)]
def machineProc3248 : Proc Load := ⟨2, native3248, (.ldr 12), 112⟩
def vmProc3248 : Proc Arg := ⟨2, source3248, (.ref 12), 112⟩
theorem checked3248 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native3248 (.ldr 12) =
      (vm calls (.ref 12) source3248 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native3248 (.ldr 12)
    source3248 (.ref 12) rfl rfl
#print axioms checked3248

def native3516 : List (Row Load) := [.pair .bit_and (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 4) (.wide 511 []), .pair .ushr (.ldr 0) (.wide 24 []), .pair .bit_and (.ldr 6) (.wide 255 []), .call 73164 [(.ldr 7), (.ldr 2), (.wide 0 [])], .pair .bit_and (.ldr 3) (.wide 65535 []), .call 22736 [(.ldr 5), (.wide 9 []), (.ldr 8), (.ldr 9)]]
def source3516 : List (Row Arg) := [.pair .bit_and (.ref 0) (.ref 1), .pair .bit_and (.ref 4) (.imm 511), .pair .ushr (.ref 0) (.imm 24), .pair .bit_and (.ref 6) (.imm 255), .call 73164 [(.ref 7), (.ref 2), (.imm 0)], .pair .bit_and (.ref 3) (.imm 65535), .call 22736 [(.ref 5), (.imm 9), (.ref 8), (.ref 9)]]
def machineProc3516 : Proc Load := ⟨4, native3516, (.ldr 10), 96⟩
def vmProc3516 : Proc Arg := ⟨4, source3516, (.ref 10), 96⟩
theorem checked3516 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native3516 (.ldr 10) =
      (vm calls (.ref 10) source3516 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native3516 (.ldr 10)
    source3516 (.ref 10) rfl rfl
#print axioms checked3516

def native3688 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 10 []), .pair .eq (.ldr 0) (.wide 12 []), .pair .eq (.ldr 0) (.wide 13 []), .pair .eq (.ldr 0) (.wide 14 []), .pair .eq (.ldr 0) (.wide 15 []), .pair .eq (.ldr 0) (.wide 16 []), .pair .eq (.ldr 0) (.wide 17 []), .pair .eq (.ldr 0) (.wide 18 []), .pair .eq (.ldr 0) (.wide 25 []), .pair .eq (.ldr 0) (.wide 26 []), .pair .eq (.ldr 0) (.wide 28 []), .sel (.ldr 11) (.wide 20 []) (.wide 0 []), .sel (.ldr 10) (.wide 15 []) (.ldr 12), .sel (.ldr 9) (.wide 16 []) (.ldr 13), .sel (.ldr 8) (.wide 12 []) (.ldr 14), .sel (.ldr 7) (.wide 11 []) (.ldr 15), .sel (.ldr 6) (.wide 10 []) (.ldr 16), .sel (.ldr 5) (.wide 7 []) (.ldr 17), .sel (.ldr 4) (.wide 9 []) (.ldr 18), .sel (.ldr 3) (.wide 8 []) (.ldr 19), .sel (.ldr 2) (.wide 6 []) (.ldr 20), .sel (.ldr 1) (.wide 5 []) (.ldr 21)]
def source3688 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 10), .pair .eq (.ref 0) (.imm 12), .pair .eq (.ref 0) (.imm 13), .pair .eq (.ref 0) (.imm 14), .pair .eq (.ref 0) (.imm 15), .pair .eq (.ref 0) (.imm 16), .pair .eq (.ref 0) (.imm 17), .pair .eq (.ref 0) (.imm 18), .pair .eq (.ref 0) (.imm 25), .pair .eq (.ref 0) (.imm 26), .pair .eq (.ref 0) (.imm 28), .sel (.ref 11) (.imm 20) (.imm 0), .sel (.ref 10) (.imm 15) (.ref 12), .sel (.ref 9) (.imm 16) (.ref 13), .sel (.ref 8) (.imm 12) (.ref 14), .sel (.ref 7) (.imm 11) (.ref 15), .sel (.ref 6) (.imm 10) (.ref 16), .sel (.ref 5) (.imm 7) (.ref 17), .sel (.ref 4) (.imm 9) (.ref 18), .sel (.ref 3) (.imm 8) (.ref 19), .sel (.ref 2) (.imm 6) (.ref 20), .sel (.ref 1) (.imm 5) (.ref 21)]
def machineProc3688 : Proc Load := ⟨1, native3688, (.ldr 22), 192⟩
def vmProc3688 : Proc Arg := ⟨1, source3688, (.ref 22), 192⟩
theorem checked3688 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native3688 (.ldr 22) =
      (vm calls (.ref 22) source3688 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native3688 (.ldr 22)
    source3688 (.ref 22) rfl rfl
#print axioms checked3688

def native4200 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 33 []), .pair .gt (.ldr 0) (.wide 126 []), .pair .eq (.ldr 0) (.wide 35 []), .sel (.ldr 3) (.wide 0 []) (.wide 1 []), .sel (.ldr 2) (.wide 0 []) (.ldr 4), .sel (.ldr 1) (.wide 0 []) (.ldr 5)]
def source4200 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 33), .pair .gt (.ref 0) (.imm 126), .pair .eq (.ref 0) (.imm 35), .sel (.ref 3) (.imm 0) (.imm 1), .sel (.ref 2) (.imm 0) (.ref 4), .sel (.ref 1) (.imm 0) (.ref 5)]
def machineProc4200 : Proc Load := ⟨1, native4200, (.ldr 6), 64⟩
def vmProc4200 : Proc Arg := ⟨1, source4200, (.ref 6), 64⟩
theorem checked4200 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native4200 (.ldr 6) =
      (vm calls (.ref 6) source4200 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native4200 (.ldr 6)
    source4200 (.ref 6) rfl rfl
#print axioms checked4200

def native4360 : List (Row Load) := [.pair .ge (.ldr 2) (.wide 1 []), .pair .le (.ldr 2) (.wide 4 []), .sel (.ldr 3) (.ldr 4) (.wide 0 []), .pair .ge (.ldr 1) (.wide 128 []), .pair .le (.ldr 1) (.wide 6144 []), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .eq (.ldr 0) (.wide 0 []), .sel (.ldr 8) (.wide 200 []) (.wide 400 []), .sel (.ldr 5) (.ldr 10) (.wide 400 []), .sel (.ldr 9) (.wide 401 []) (.ldr 11)]
def source4360 : List (Row Arg) := [.pair .ge (.ref 2) (.imm 1), .pair .le (.ref 2) (.imm 4), .sel (.ref 3) (.ref 4) (.imm 0), .pair .ge (.ref 1) (.imm 128), .pair .le (.ref 1) (.imm 6144), .sel (.ref 6) (.ref 7) (.imm 0), .pair .eq (.ref 0) (.imm 0), .sel (.ref 8) (.imm 200) (.imm 400), .sel (.ref 5) (.ref 10) (.imm 400), .sel (.ref 9) (.imm 401) (.ref 11)]
def machineProc4360 : Proc Load := ⟨3, native4360, (.ldr 12), 112⟩
def vmProc4360 : Proc Arg := ⟨3, source4360, (.ref 12), 112⟩
theorem checked4360 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native4360 (.ldr 12) =
      (vm calls (.ref 12) source4360 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native4360 (.ldr 12)
    source4360 (.ref 12) rfl rfl
#print axioms checked4360

def native4616 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 16383⟩]), .pair .bit_or (.ldr 1) (.wide 0 [⟨3, 16384⟩])]
def source4616 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4611686018427387903), .pair .bit_or (.ref 1) (.imm 4611686018427387904)]
def machineProc4616 : Proc Load := ⟨1, native4616, (.ldr 2), 32⟩
def vmProc4616 : Proc Arg := ⟨1, source4616, (.ref 2), 32⟩
theorem checked4616 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native4616 (.ldr 2) =
      (vm calls (.ref 2) source4616 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native4616 (.ldr 2)
    source4616 (.ref 2) rfl rfl
#print axioms checked4616

def native4692 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 26 []), .pair .bit_and (.ldr 2) (.wide 63 []), .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 1023⟩]), .pair .bit_and (.ldr 4) (.wide 4095 []), .pair .shl (.ldr 5) (.wide 10 []), .pair .ushr (.ldr 4) (.wide 5 []), .pair .bit_and (.ldr 7) (.wide 4095 []), .pair .shl (.ldr 8) (.wide 10 []), .pair .bit_and (.ldr 4) (.wide 31 []), .pair .bit_or (.ldr 9) (.ldr 10), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 127⟩]), .pair .wsub (.ldr 4) (.ldr 1), .pair .bit_and (.ldr 13) (.wide 65535 [⟨1, 1023⟩]), .pair .bit_and (.ldr 4) (.wide 15 []), .pair .bit_xor (.ldr 15) (.wide 1 []), .pair .shl (.ldr 16) (.wide 12 []), .pair .eq (.ldr 3) (.wide 14 []), .pair .eq (.ldr 3) (.wide 15 []), .pair .eq (.ldr 3) (.wide 16 []), .pair .eq (.ldr 3) (.wide 17 []), .pair .eq (.ldr 3) (.wide 18 []), .pair .eq (.ldr 3) (.wide 19 []), .pair .eq (.ldr 3) (.wide 20 []), .pair .eq (.ldr 3) (.wide 21 []), .pair .eq (.ldr 3) (.wide 22 []), .sel (.ldr 26) (.wide 9513 [⟨1, 39626⟩]) (.wide 0 []), .sel (.ldr 25) (.wide 10537 [⟨1, 39626⟩]) (.ldr 27), .sel (.ldr 24) (.wide 8489 [⟨1, 39626⟩]) (.ldr 28), .sel (.ldr 23) (.wide 32041 [⟨1, 39690⟩]) (.ldr 29), .sel (.ldr 22) (.wide 297 [⟨1, 51978⟩]) (.ldr 30), .sel (.ldr 21) (.wide 297 [⟨1, 35594⟩]) (.ldr 31), .sel (.ldr 20) (.wide 297 [⟨1, 51722⟩]) (.ldr 32), .sel (.ldr 19) (.wide 297 [⟨1, 43530⟩]) (.ldr 33), .sel (.ldr 18) (.wide 297 [⟨1, 35338⟩]) (.ldr 34), .pair .eq (.ldr 3) (.wide 7 []), .pair .bit_or (.wide 0 [⟨1, 37888⟩]) (.ldr 14), .pair .eq (.ldr 3) (.wide 8 []), .pair .eq (.ldr 3) (.wide 9 []), .pair .eq (.ldr 3) (.wide 10 []), .pair .eq (.ldr 3) (.wide 11 []), .pair .eq (.ldr 3) (.wide 12 []), .pair .bit_or (.wide 2025 [⟨1, 39583⟩]) (.ldr 17), .pair .eq (.ldr 3) (.wide 13 []), .sel (.ldr 44) (.wide 960 [⟨1, 54879⟩]) (.ldr 35), .sel (.ldr 42) (.ldr 43) (.ldr 45), .sel (.ldr 41) (.wide 319 [⟨1, 60170⟩]) (.ldr 46), .sel (.ldr 40) (.wide 4425 [⟨1, 39563⟩]) (.ldr 47), .sel (.ldr 39) (.wide 319 [⟨1, 61696⟩]) (.ldr 48), .sel (.ldr 38) (.wide 1001 [⟨1, 43520⟩]) (.ldr 49), .sel (.ldr 36) (.ldr 37) (.ldr 50), .pair .eq (.ldr 3) (.wide 1 []), .pair .bit_or (.wide 1023 [⟨1, 53504⟩]) (.ldr 6), .pair .eq (.ldr 3) (.wide 2 []), .pair .bit_or (.wide 1023 [⟨1, 37120⟩]) (.ldr 6), .pair .eq (.ldr 3) (.wide 3 []), .pair .bit_or (.wide 992 [⟨1, 63744⟩]) (.ldr 11), .pair .eq (.ldr 3) (.wide 4 []), .pair .bit_or (.wide 992 [⟨1, 63808⟩]) (.ldr 11), .pair .eq (.ldr 3) (.wide 5 []), .pair .bit_or (.wide 0 [⟨1, 53888⟩]) (.ldr 12), .pair .eq (.ldr 3) (.wide 6 []), .pair .bit_or (.wide 0 [⟨1, 62080⟩]) (.ldr 12), .sel (.ldr 62) (.ldr 63) (.ldr 51), .sel (.ldr 60) (.ldr 61) (.ldr 64), .sel (.ldr 58) (.ldr 59) (.ldr 65), .sel (.ldr 56) (.ldr 57) (.ldr 66), .sel (.ldr 54) (.ldr 55) (.ldr 67), .sel (.ldr 52) (.ldr 53) (.ldr 68)]
def source4692 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 26), .pair .bit_and (.ref 2) (.imm 63), .pair .bit_and (.ref 0) (.imm 67108863), .pair .bit_and (.ref 4) (.imm 4095), .pair .shl (.ref 5) (.imm 10), .pair .ushr (.ref 4) (.imm 5), .pair .bit_and (.ref 7) (.imm 4095), .pair .shl (.ref 8) (.imm 10), .pair .bit_and (.ref 4) (.imm 31), .pair .bit_or (.ref 9) (.ref 10), .pair .bit_and (.ref 4) (.imm 8388607), .pair .wsub (.ref 4) (.ref 1), .pair .bit_and (.ref 13) (.imm 67108863), .pair .bit_and (.ref 4) (.imm 15), .pair .bit_xor (.ref 15) (.imm 1), .pair .shl (.ref 16) (.imm 12), .pair .eq (.ref 3) (.imm 14), .pair .eq (.ref 3) (.imm 15), .pair .eq (.ref 3) (.imm 16), .pair .eq (.ref 3) (.imm 17), .pair .eq (.ref 3) (.imm 18), .pair .eq (.ref 3) (.imm 19), .pair .eq (.ref 3) (.imm 20), .pair .eq (.ref 3) (.imm 21), .pair .eq (.ref 3) (.imm 22), .sel (.ref 26) (.imm 2596939049) (.imm 0), .sel (.ref 25) (.imm 2596940073) (.ref 27), .sel (.ref 24) (.imm 2596938025) (.ref 28), .sel (.ref 23) (.imm 2601155881) (.ref 29), .sel (.ref 22) (.imm 3406430505) (.ref 30), .sel (.ref 21) (.imm 2332688681) (.ref 31), .sel (.ref 20) (.imm 3389653289) (.ref 32), .sel (.ref 19) (.imm 2852782377) (.ref 33), .sel (.ref 18) (.imm 2315911465) (.ref 34), .pair .eq (.ref 3) (.imm 7), .pair .bit_or (.imm 2483027968) (.ref 14), .pair .eq (.ref 3) (.imm 8), .pair .eq (.ref 3) (.imm 9), .pair .eq (.ref 3) (.imm 10), .pair .eq (.ref 3) (.imm 11), .pair .eq (.ref 3) (.imm 12), .pair .bit_or (.imm 2594113513) (.ref 17), .pair .eq (.ref 3) (.imm 13), .sel (.ref 44) (.imm 3596551104) (.ref 35), .sel (.ref 42) (.ref 43) (.ref 45), .sel (.ref 41) (.imm 3943301439) (.ref 46), .sel (.ref 40) (.imm 2592805193) (.ref 47), .sel (.ref 39) (.imm 4043309375) (.ref 48), .sel (.ref 38) (.imm 2852127721) (.ref 49), .sel (.ref 36) (.ref 37) (.ref 50), .pair .eq (.ref 3) (.imm 1), .pair .bit_or (.imm 3506439167) (.ref 6), .pair .eq (.ref 3) (.imm 2), .pair .bit_or (.imm 2432697343) (.ref 6), .pair .eq (.ref 3) (.imm 3), .pair .bit_or (.imm 4177527776) (.ref 11), .pair .eq (.ref 3) (.imm 4), .pair .bit_or (.imm 4181722080) (.ref 11), .pair .eq (.ref 3) (.imm 5), .pair .bit_or (.imm 3531603968) (.ref 12), .pair .eq (.ref 3) (.imm 6), .pair .bit_or (.imm 4068474880) (.ref 12), .sel (.ref 62) (.ref 63) (.ref 51), .sel (.ref 60) (.ref 61) (.ref 64), .sel (.ref 58) (.ref 59) (.ref 65), .sel (.ref 56) (.ref 57) (.ref 66), .sel (.ref 54) (.ref 55) (.ref 67), .sel (.ref 52) (.ref 53) (.ref 68)]
def machineProc4692 : Proc Load := ⟨2, native4692, (.ldr 69), 576⟩
def vmProc4692 : Proc Arg := ⟨2, source4692, (.ref 69), 576⟩
theorem checked4692 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 576 native4692 (.ldr 69) =
      (vm calls (.ref 69) source4692 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 576 native4692 (.ldr 69)
    source4692 (.ref 69) rfl rfl
#print axioms checked4692

def native6176 : List (Row Load) := [.pair .bit_or (.ldr 0) (.wide 1792 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 4 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .eq (.ldr 8) (.wide 0 []), .sel (.ldr 6) (.ldr 9) (.wide 0 []), .sel (.ldr 5) (.ldr 10) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 2 []), .pair .bit_and (.ldr 12) (.wide 1 []), .pair .eq (.ldr 13) (.wide 1 []), .pair .eq (.ldr 2) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 16) (.ldr 4) (.ldr 0), .sel (.ldr 15) (.wide 0 []) (.ldr 17), .pair .ushr (.ldr 1) (.wide 1 []), .pair .bit_and (.ldr 19) (.wide 1 []), .pair .eq (.ldr 20) (.wide 1 []), .pair .bit_or (.ldr 0) (.wide 1536 []), .sel (.ldr 11) (.ldr 22) (.ldr 4), .sel (.ldr 21) (.ldr 23) (.ldr 0), .sel (.ldr 14) (.ldr 18) (.ldr 24)]
def source6176 : List (Row Arg) := [.pair .bit_or (.ref 0) (.imm 1792), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 3) (.imm 1), .pair .ushr (.ref 1) (.imm 4), .pair .bit_and (.ref 7) (.imm 1), .pair .eq (.ref 8) (.imm 0), .sel (.ref 6) (.ref 9) (.imm 0), .sel (.ref 5) (.ref 10) (.imm 0), .pair .ushr (.ref 1) (.imm 2), .pair .bit_and (.ref 12) (.imm 1), .pair .eq (.ref 13) (.imm 1), .pair .eq (.ref 2) (.imm 0), .pair .eq (.ref 2) (.imm 1), .sel (.ref 16) (.ref 4) (.ref 0), .sel (.ref 15) (.imm 0) (.ref 17), .pair .ushr (.ref 1) (.imm 1), .pair .bit_and (.ref 19) (.imm 1), .pair .eq (.ref 20) (.imm 1), .pair .bit_or (.ref 0) (.imm 1536), .sel (.ref 11) (.ref 22) (.ref 4), .sel (.ref 21) (.ref 23) (.ref 0), .sel (.ref 14) (.ref 18) (.ref 24)]
def machineProc6176 : Proc Load := ⟨4, native6176, (.ldr 25), 224⟩
def vmProc6176 : Proc Arg := ⟨4, source6176, (.ref 25), 224⟩
theorem checked6176 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native6176 (.ldr 25) =
      (vm calls (.ref 25) source6176 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native6176 (.ldr 25)
    source6176 (.ref 25) rfl rfl
#print axioms checked6176

def native6652 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 1 []), .pair .lt (.ldr 0) (.wide 50 []), .pair .ge (.ldr 0) (.wide 1600 []), .pair .shl (.ldr 0) (.wide 1 []), .sel (.ldr 4) (.wide 3200 []) (.ldr 5), .sel (.ldr 3) (.wide 50 []) (.ldr 6), .sel (.ldr 2) (.wide 3200 []) (.ldr 7)]
def source6652 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 1), .pair .lt (.ref 0) (.imm 50), .pair .ge (.ref 0) (.imm 1600), .pair .shl (.ref 0) (.imm 1), .sel (.ref 4) (.imm 3200) (.ref 5), .sel (.ref 3) (.imm 50) (.ref 6), .sel (.ref 2) (.imm 3200) (.ref 7)]
def machineProc6652 : Proc Load := ⟨2, native6652, (.ldr 8), 80⟩
def vmProc6652 : Proc Arg := ⟨2, source6652, (.ref 8), 80⟩
theorem checked6652 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native6652 (.ldr 8) =
      (vm calls (.ref 8) source6652 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native6652 (.ldr 8)
    source6652 (.ref 8) rfl rfl
#print axioms checked6652

def native6832 : List (Row Load) := [.pair .gt (.ldr 0) (.wide 32 []), .sel (.ldr 1) (.wide 266 []) (.wide 0 [])]
def source6832 : List (Row Arg) := [.pair .gt (.ref 0) (.imm 32), .sel (.ref 1) (.imm 266) (.imm 0)]
def machineProc6832 : Proc Load := ⟨1, native6832, (.ldr 2), 32⟩
def vmProc6832 : Proc Arg := ⟨1, source6832, (.ref 2), 32⟩
theorem checked6832 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native6832 (.ldr 2) =
      (vm calls (.ref 2) source6832 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native6832 (.ldr 2)
    source6832 (.ref 2) rfl rfl
#print axioms checked6832

def native6904 : List (Row Load) := [.pair .wmul (.ldr 1) (.wide 38 []), .pair .wadd (.ldr 0) (.ldr 2)]
def source6904 : List (Row Arg) := [.pair .wmul (.ref 1) (.imm 38), .pair .wadd (.ref 0) (.ref 2)]
def machineProc6904 : Proc Load := ⟨2, native6904, (.ldr 3), 48⟩
def vmProc6904 : Proc Arg := ⟨2, source6904, (.ref 3), 48⟩
theorem checked6904 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native6904 (.ldr 3) =
      (vm calls (.ref 3) source6904 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native6904 (.ldr 3)
    source6904 (.ref 3) rfl rfl
#print axioms checked6904

def native6968 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 32767 []), .pair .wadd (.ldr 1) (.wide 1 []), .pair .bit_and (.ldr 2) (.wide 32767 []), .pair .eq (.ldr 3) (.wide 0 []), .sel (.ldr 4) (.wide 1 []) (.ldr 3)]
def source6968 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 32767), .pair .wadd (.ref 1) (.imm 1), .pair .bit_and (.ref 2) (.imm 32767), .pair .eq (.ref 3) (.imm 0), .sel (.ref 4) (.imm 1) (.ref 3)]
def machineProc6968 : Proc Load := ⟨1, native6968, (.ldr 5), 64⟩
def vmProc6968 : Proc Arg := ⟨1, source6968, (.ref 5), 64⟩
theorem checked6968 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native6968 (.ldr 5) =
      (vm calls (.ref 5) source6968 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native6968 (.ldr 5)
    source6968 (.ref 5) rfl rfl
#print axioms checked6968

def native7088 : List (Row Load) := [.pair .ushr (.ldr 1) (.wide 26 []), .pair .wmul (.ldr 2) (.wide 5 []), .pair .wadd (.ldr 0) (.ldr 3)]
def source7088 : List (Row Arg) := [.pair .ushr (.ref 1) (.imm 26), .pair .wmul (.ref 2) (.imm 5), .pair .wadd (.ref 0) (.ref 3)]
def machineProc7088 : Proc Load := ⟨2, native7088, (.ldr 4), 48⟩
def vmProc7088 : Proc Arg := ⟨2, source7088, (.ref 4), 48⟩
theorem checked7088 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native7088 (.ldr 4) =
      (vm calls (.ref 4) source7088 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native7088 (.ldr 4)
    source7088 (.ref 4) rfl rfl
#print axioms checked7088

def native7168 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 3) (.wide 0 []), .pair .eq (.ldr 2) (.ldr 3), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 5) (.wide 1 []) (.ldr 7), .sel (.ldr 4) (.wide 1 []) (.ldr 8)]
def source7168 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .eq (.ref 2) (.imm 4294967295), .pair .eq (.ref 3) (.imm 0), .pair .eq (.ref 2) (.ref 3), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 5) (.imm 1) (.ref 7), .sel (.ref 4) (.imm 1) (.ref 8)]
def machineProc7168 : Proc Load := ⟨2, native7168, (.ldr 9), 96⟩
def vmProc7168 : Proc Arg := ⟨2, source7168, (.ref 9), 96⟩
theorem checked7168 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native7168 (.ldr 9) =
      (vm calls (.ref 9) source7168 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native7168 (.ldr 9)
    source7168 (.ref 9) rfl rfl
#print axioms checked7168

def native7376 : List (Row Load) := [.pair .bit_and (.ldr 2) (.wide 1 []), .pair .wsub (.wide 0 []) (.ldr 3), .pair .bit_xor (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 4) (.ldr 5), .pair .bit_xor (.ldr 0) (.ldr 6)]
def source7376 : List (Row Arg) := [.pair .bit_and (.ref 2) (.imm 1), .pair .wsub (.imm 0) (.ref 3), .pair .bit_xor (.ref 0) (.ref 1), .pair .bit_and (.ref 4) (.ref 5), .pair .bit_xor (.ref 0) (.ref 6)]
def machineProc7376 : Proc Load := ⟨3, native7376, (.ldr 7), 80⟩
def vmProc7376 : Proc Arg := ⟨3, source7376, (.ref 7), 80⟩
theorem checked7376 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native7376 (.ldr 7) =
      (vm calls (.ref 7) source7376 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native7376 (.ldr 7)
    source7376 (.ref 7) rfl rfl
#print axioms checked7376

def native7492 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 255 []), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .eq (.ldr 3) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 1 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .eq (.ldr 6) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 2 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .eq (.ldr 9) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 3 []), .pair .bit_and (.ldr 11) (.wide 1 []), .pair .eq (.ldr 12) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 4 []), .pair .bit_and (.ldr 14) (.wide 1 []), .pair .eq (.ldr 15) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 5 []), .pair .bit_and (.ldr 17) (.wide 1 []), .pair .eq (.ldr 18) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 6 []), .pair .bit_and (.ldr 20) (.wide 1 []), .pair .eq (.ldr 21) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 7 []), .pair .bit_and (.ldr 23) (.wide 1 []), .pair .eq (.ldr 24) (.wide 0 []), .sel (.ldr 25) (.wide 7 []) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .sel (.ldr 22) (.wide 6 []) (.ldr 26), .sel (.ldr 19) (.wide 5 []) (.ldr 27), .sel (.ldr 16) (.wide 4 []) (.ldr 28), .sel (.ldr 13) (.wide 3 []) (.ldr 29), .sel (.ldr 10) (.wide 2 []) (.ldr 30), .sel (.ldr 7) (.wide 1 []) (.ldr 31), .sel (.ldr 4) (.wide 0 []) (.ldr 32)]
def source7492 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 255), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 2) (.imm 1), .pair .eq (.ref 3) (.imm 0), .pair .ushr (.ref 1) (.imm 1), .pair .bit_and (.ref 5) (.imm 1), .pair .eq (.ref 6) (.imm 0), .pair .ushr (.ref 1) (.imm 2), .pair .bit_and (.ref 8) (.imm 1), .pair .eq (.ref 9) (.imm 0), .pair .ushr (.ref 1) (.imm 3), .pair .bit_and (.ref 11) (.imm 1), .pair .eq (.ref 12) (.imm 0), .pair .ushr (.ref 1) (.imm 4), .pair .bit_and (.ref 14) (.imm 1), .pair .eq (.ref 15) (.imm 0), .pair .ushr (.ref 1) (.imm 5), .pair .bit_and (.ref 17) (.imm 1), .pair .eq (.ref 18) (.imm 0), .pair .ushr (.ref 1) (.imm 6), .pair .bit_and (.ref 20) (.imm 1), .pair .eq (.ref 21) (.imm 0), .pair .ushr (.ref 1) (.imm 7), .pair .bit_and (.ref 23) (.imm 1), .pair .eq (.ref 24) (.imm 0), .sel (.ref 25) (.imm 7) (.imm 18446744073709551615), .sel (.ref 22) (.imm 6) (.ref 26), .sel (.ref 19) (.imm 5) (.ref 27), .sel (.ref 16) (.imm 4) (.ref 28), .sel (.ref 13) (.imm 3) (.ref 29), .sel (.ref 10) (.imm 2) (.ref 30), .sel (.ref 7) (.imm 1) (.ref 31), .sel (.ref 4) (.imm 0) (.ref 32)]
def machineProc7492 : Proc Load := ⟨1, native7492, (.ldr 33), 288⟩
def vmProc7492 : Proc Arg := ⟨1, source7492, (.ref 33), 288⟩
theorem checked7492 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 288 native7492 (.ldr 33) =
      (vm calls (.ref 33) source7492 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 288 native7492 (.ldr 33)
    source7492 (.ref 33) rfl rfl
#print axioms checked7492

def native8156 : List (Row Load) := [.pair .wsub (.ldr 0) (.ldr 2), .pair .ge (.ldr 1) (.wide 0 []), .pair .ge (.ldr 0) (.ldr 2), .pair .le (.ldr 4) (.ldr 3), .pair .wsub (.ldr 3) (.ldr 4), .pair .le (.ldr 1) (.ldr 8), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 7) (.ldr 10) (.wide 0 []), .sel (.ldr 6) (.ldr 11) (.wide 0 []), .sel (.ldr 5) (.ldr 12) (.wide 0 [])]
def source8156 : List (Row Arg) := [.pair .wsub (.ref 0) (.ref 2), .pair .ge (.ref 1) (.imm 0), .pair .ge (.ref 0) (.ref 2), .pair .le (.ref 4) (.ref 3), .pair .wsub (.ref 3) (.ref 4), .pair .le (.ref 1) (.ref 8), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 7) (.ref 10) (.imm 0), .sel (.ref 6) (.ref 11) (.imm 0), .sel (.ref 5) (.ref 12) (.imm 0)]
def machineProc8156 : Proc Load := ⟨4, native8156, (.ldr 13), 128⟩
def vmProc8156 : Proc Arg := ⟨4, source8156, (.ref 13), 128⟩
theorem checked8156 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native8156 (.ldr 13) =
      (vm calls (.ref 13) source8156 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native8156 (.ldr 13)
    source8156 (.ref 13) rfl rfl
#print axioms checked8156

def native8404 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 1 []), .pair .gt (.ldr 0) (.wide 15 []), .sel (.ldr 2) (.wide 0 []) (.ldr 0), .sel (.ldr 1) (.wide 0 []) (.ldr 3)]
def source8404 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 1), .pair .gt (.ref 0) (.imm 15), .sel (.ref 2) (.imm 0) (.ref 0), .sel (.ref 1) (.imm 0) (.ref 3)]
def machineProc8404 : Proc Load := ⟨1, native8404, (.ldr 4), 48⟩
def vmProc8404 : Proc Arg := ⟨1, source8404, (.ref 4), 48⟩
theorem checked8404 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native8404 (.ldr 4) =
      (vm calls (.ref 4) source8404 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native8404 (.ldr 4)
    source8404 (.ref 4) rfl rfl
#print axioms checked8404

def native8520 : List (Row Load) := [.pair .bit_and (.ldr 1) (.wide 65535 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .shl (.ldr 4) (.wide 16 []), .pair .bit_and (.ldr 2) (.wide 255 []), .pair .shl (.ldr 6) (.wide 24 []), .pair .bit_or (.ldr 5) (.ldr 7), .pair .bit_or (.ldr 3) (.ldr 8)]
def source8520 : List (Row Arg) := [.pair .bit_and (.ref 1) (.imm 65535), .pair .bit_and (.ref 0) (.imm 255), .pair .shl (.ref 4) (.imm 16), .pair .bit_and (.ref 2) (.imm 255), .pair .shl (.ref 6) (.imm 24), .pair .bit_or (.ref 5) (.ref 7), .pair .bit_or (.ref 3) (.ref 8)]
def machineProc8520 : Proc Load := ⟨3, native8520, (.ldr 9), 96⟩
def vmProc8520 : Proc Arg := ⟨3, source8520, (.ref 9), 96⟩
theorem checked8520 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native8520 (.ldr 9) =
      (vm calls (.ref 9) source8520 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native8520 (.ldr 9)
    source8520 (.ref 9) rfl rfl
#print axioms checked8520

def native8668 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 1023⟩])]
def source8668 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 67108863)]
def machineProc8668 : Proc Load := ⟨1, native8668, (.ldr 1), 32⟩
def vmProc8668 : Proc Arg := ⟨1, source8668, (.ref 1), 32⟩
theorem checked8668 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native8668 (.ldr 1) =
      (vm calls (.ref 1) source8668 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native8668 (.ldr 1)
    source8668 (.ref 1) rfl rfl
#print axioms checked8668

def native8716 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .wadd (.ldr 1) (.ldr 2), .pair .le (.ldr 4) (.wide 17408 []), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.ldr 6) (.wide 0 [])]
def source8716 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .wadd (.ref 1) (.ref 2), .pair .le (.ref 4) (.imm 17408), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 3) (.ref 6) (.imm 0)]
def machineProc8716 : Proc Load := ⟨3, native8716, (.ldr 7), 80⟩
def vmProc8716 : Proc Arg := ⟨3, source8716, (.ref 7), 80⟩
theorem checked8716 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native8716 (.ldr 7) =
      (vm calls (.ref 7) source8716 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native8716 (.ldr 7)
    source8716 (.ref 7) rfl rfl
#print axioms checked8716

def native8856 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 46 []), .pair .ge (.ldr 0) (.wide 48 []), .pair .le (.ldr 0) (.wide 58 []), .sel (.ldr 2) (.ldr 3) (.wide 0 []), .pair .ge (.ldr 0) (.wide 65 []), .pair .le (.ldr 0) (.wide 70 []), .sel (.ldr 5) (.ldr 6) (.wide 0 []), .pair .ge (.ldr 0) (.wide 97 []), .pair .le (.ldr 0) (.wide 102 []), .sel (.ldr 8) (.ldr 9) (.wide 0 []), .sel (.ldr 10) (.wide 1 []) (.wide 0 []), .sel (.ldr 7) (.wide 1 []) (.ldr 11), .sel (.ldr 4) (.wide 1 []) (.ldr 12), .sel (.ldr 1) (.wide 1 []) (.ldr 13)]
def source8856 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 46), .pair .ge (.ref 0) (.imm 48), .pair .le (.ref 0) (.imm 58), .sel (.ref 2) (.ref 3) (.imm 0), .pair .ge (.ref 0) (.imm 65), .pair .le (.ref 0) (.imm 70), .sel (.ref 5) (.ref 6) (.imm 0), .pair .ge (.ref 0) (.imm 97), .pair .le (.ref 0) (.imm 102), .sel (.ref 8) (.ref 9) (.imm 0), .sel (.ref 10) (.imm 1) (.imm 0), .sel (.ref 7) (.imm 1) (.ref 11), .sel (.ref 4) (.imm 1) (.ref 12), .sel (.ref 1) (.imm 1) (.ref 13)]
def machineProc8856 : Proc Load := ⟨1, native8856, (.ldr 14), 128⟩
def vmProc8856 : Proc Arg := ⟨1, source8856, (.ref 14), 128⟩
theorem checked8856 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native8856 (.ldr 14) =
      (vm calls (.ref 14) source8856 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native8856 (.ldr 14)
    source8856 (.ref 14) rfl rfl
#print axioms checked8856

def native9192 : List (Row Load) := [.call 62808 [(.ldr 1)], .pair .eq (.ldr 4) (.wide 2 []), .sel (.ldr 5) (.wide 0 []) (.wide 1 []), .pair .bit_and (.ldr 3) (.wide 1 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 4) (.wide 2 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.ldr 10), .call 63032 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 63032 [(.wide 204 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 63032 [(.wide 401 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 63032 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .pair .eq (.ldr 4) (.wide 6 []), .call 63904 [(.wide 204 []), (.wide 19 []), (.wide 0 []), (.ldr 13)], .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 11) (.wide 1 []), .call 63904 [(.wide 200 []), (.wide 10 []), (.ldr 6), (.ldr 12)], .call 63904 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 15)], .sel (.ldr 19) (.ldr 20) (.ldr 21), .pair .eq (.ldr 2) (.wide 0 []), .call 63904 [(.wide 401 []), (.wide 11 []), (.wide 1 []), (.ldr 14)], .call 70272 [(.ldr 0), (.ldr 4), (.ldr 6), (.ldr 7)], .sel (.ldr 23) (.ldr 24) (.ldr 25), .sel (.ldr 18) (.ldr 22) (.ldr 26), .sel (.ldr 16) (.ldr 17) (.ldr 27)]
def source9192 : List (Row Arg) := [.call 62808 [(.ref 1)], .pair .eq (.ref 4) (.imm 2), .sel (.ref 5) (.imm 0) (.imm 1), .pair .bit_and (.ref 3) (.imm 1), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 4) (.imm 2), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.imm 1) (.ref 10), .call 63032 [(.imm 200), (.imm 1), (.imm 1), (.ref 7)], .call 63032 [(.imm 204), (.imm 1), (.imm 1), (.ref 7)], .call 63032 [(.imm 401), (.imm 1), (.imm 1), (.ref 7)], .call 63032 [(.imm 405), (.imm 1), (.imm 1), (.ref 7)], .pair .eq (.ref 4) (.imm 6), .call 63904 [(.imm 204), (.imm 19), (.imm 0), (.ref 13)], .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 11) (.imm 1), .call 63904 [(.imm 200), (.imm 10), (.ref 6), (.ref 12)], .call 63904 [(.imm 405), (.imm 30), (.imm 1), (.ref 15)], .sel (.ref 19) (.ref 20) (.ref 21), .pair .eq (.ref 2) (.imm 0), .call 63904 [(.imm 401), (.imm 11), (.imm 1), (.ref 14)], .call 70272 [(.ref 0), (.ref 4), (.ref 6), (.ref 7)], .sel (.ref 23) (.ref 24) (.ref 25), .sel (.ref 18) (.ref 22) (.ref 26), .sel (.ref 16) (.ref 17) (.ref 27)]
def machineProc9192 : Proc Load := ⟨4, native9192, (.ldr 28), 240⟩
def vmProc9192 : Proc Arg := ⟨4, source9192, (.ref 28), 240⟩
theorem checked9192 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native9192 (.ldr 28) =
      (vm calls (.ref 28) source9192 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native9192 (.ldr 28)
    source9192 (.ref 28) rfl rfl
#print axioms checked9192

def native9824 : List (Row Load) := [.pair .gt (.ldr 3) (.wide 16320 []), .sel (.ldr 4) (.wide 16320 []) (.ldr 3), .pair .gt (.ldr 5) (.ldr 2), .pair .wsub (.ldr 5) (.ldr 2), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .gt (.ldr 0) (.ldr 1), .pair .wsub (.ldr 0) (.ldr 1), .sel (.ldr 9) (.ldr 10) (.wide 0 []), .pair .lt (.ldr 11) (.wide 1360 []), .sel (.ldr 12) (.ldr 11) (.wide 1360 []), .pair .eq (.ldr 2) (.wide 0 []), .sel (.ldr 14) (.ldr 8) (.wide 0 []), .pair .le (.ldr 13) (.ldr 8), .sel (.ldr 16) (.ldr 13) (.ldr 15), .pair .gt (.ldr 17) (.wide 0 []), .pair .wadd (.ldr 1) (.ldr 17), .pair .eq (.ldr 19) (.ldr 0), .pair .lt (.ldr 17) (.ldr 8), .sel (.ldr 21) (.wide 1 []) (.wide 0 []), .sel (.ldr 20) (.ldr 22) (.wide 0 []), .sel (.ldr 18) (.ldr 23) (.wide 0 []), .pair .bit_and (.ldr 17) (.wide 65535 []), .pair .shl (.ldr 24) (.wide 16 []), .pair .bit_or (.ldr 25) (.ldr 26)]
def source9824 : List (Row Arg) := [.pair .gt (.ref 3) (.imm 16320), .sel (.ref 4) (.imm 16320) (.ref 3), .pair .gt (.ref 5) (.ref 2), .pair .wsub (.ref 5) (.ref 2), .sel (.ref 6) (.ref 7) (.imm 0), .pair .gt (.ref 0) (.ref 1), .pair .wsub (.ref 0) (.ref 1), .sel (.ref 9) (.ref 10) (.imm 0), .pair .lt (.ref 11) (.imm 1360), .sel (.ref 12) (.ref 11) (.imm 1360), .pair .eq (.ref 2) (.imm 0), .sel (.ref 14) (.ref 8) (.imm 0), .pair .le (.ref 13) (.ref 8), .sel (.ref 16) (.ref 13) (.ref 15), .pair .gt (.ref 17) (.imm 0), .pair .wadd (.ref 1) (.ref 17), .pair .eq (.ref 19) (.ref 0), .pair .lt (.ref 17) (.ref 8), .sel (.ref 21) (.imm 1) (.imm 0), .sel (.ref 20) (.ref 22) (.imm 0), .sel (.ref 18) (.ref 23) (.imm 0), .pair .bit_and (.ref 17) (.imm 65535), .pair .shl (.ref 24) (.imm 16), .pair .bit_or (.ref 25) (.ref 26)]
def machineProc9824 : Proc Load := ⟨4, native9824, (.ldr 27), 240⟩
def vmProc9824 : Proc Arg := ⟨4, source9824, (.ref 27), 240⟩
theorem checked9824 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native9824 (.ldr 27) =
      (vm calls (.ref 27) source9824 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native9824 (.ldr 27)
    source9824 (.ref 27) rfl rfl
#print axioms checked9824

def native10356 : List (Row Load) := [.pair .bit_and (.ldr 1) (.wide 3 []), .pair .eq (.ldr 3) (.wide 3 []), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 5) (.wide 32767 []), .call 6968 [(.ldr 6)], .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 7) (.wide 65535 []), .pair .shl (.ldr 9) (.wide 32 []), .pair .bit_or (.ldr 8) (.ldr 10), .pair .bit_and (.ldr 2) (.wide 255 []), .pair .bit_and (.ldr 11) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65280⟩]), .pair .bit_and (.ldr 12) (.wide 255 []), .pair .shl (.ldr 14) (.wide 48 []), .pair .bit_or (.ldr 13) (.ldr 15), .pair .bit_and (.ldr 16) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65279⟩]), .pair .bit_and (.wide 0 []) (.wide 1 []), .pair .shl (.ldr 18) (.wide 56 []), .pair .bit_or (.ldr 17) (.ldr 19), .sel (.ldr 4) (.ldr 20) (.ldr 0)]
def source10356 : List (Row Arg) := [.pair .bit_and (.ref 1) (.imm 3), .pair .eq (.ref 3) (.imm 3), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 5) (.imm 32767), .call 6968 [(.ref 6)], .pair .bit_and (.ref 0) (.imm 18446462603027808255), .pair .bit_and (.ref 7) (.imm 65535), .pair .shl (.ref 9) (.imm 32), .pair .bit_or (.ref 8) (.ref 10), .pair .bit_and (.ref 2) (.imm 255), .pair .bit_and (.ref 11) (.imm 18374967954648334335), .pair .bit_and (.ref 12) (.imm 255), .pair .shl (.ref 14) (.imm 48), .pair .bit_or (.ref 13) (.ref 15), .pair .bit_and (.ref 16) (.imm 18374686479671623679), .pair .bit_and (.imm 0) (.imm 1), .pair .shl (.ref 18) (.imm 56), .pair .bit_or (.ref 17) (.ref 19), .sel (.ref 4) (.ref 20) (.ref 0)]
def machineProc10356 : Proc Load := ⟨3, native10356, (.ldr 21), 192⟩
def vmProc10356 : Proc Arg := ⟨3, source10356, (.ref 21), 192⟩
theorem checked10356 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native10356 (.ldr 21) =
      (vm calls (.ref 21) source10356 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native10356 (.ldr 21)
    source10356 (.ref 21) rfl rfl
#print axioms checked10356

def native10740 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 1) (.ldr 2), .pair .ge (.ldr 3) (.wide 0 []), .pair .le (.ldr 3) (.wide 0 [⟨1, 94⟩]), .pair .bit_and (.ldr 3) (.wide 7 []), .pair .eq (.ldr 8) (.wide 0 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 7) (.ldr 10) (.wide 0 []), .sel (.ldr 6) (.ldr 11) (.wide 0 []), .sel (.ldr 5) (.ldr 12) (.wide 0 []), .sel (.ldr 4) (.ldr 13) (.wide 0 [])]
def source10740 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 1) (.ref 2), .pair .ge (.ref 3) (.imm 0), .pair .le (.ref 3) (.imm 6160384), .pair .bit_and (.ref 3) (.imm 7), .pair .eq (.ref 8) (.imm 0), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 7) (.ref 10) (.imm 0), .sel (.ref 6) (.ref 11) (.imm 0), .sel (.ref 5) (.ref 12) (.imm 0), .sel (.ref 4) (.ref 13) (.imm 0)]
def machineProc10740 : Proc Load := ⟨4, native10740, (.ldr 14), 128⟩
def vmProc10740 : Proc Arg := ⟨4, source10740, (.ref 14), 128⟩
theorem checked10740 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native10740 (.ldr 14) =
      (vm calls (.ref 14) source10740 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native10740 (.ldr 14)
    source10740 (.ref 14) rfl rfl
#print axioms checked10740

def native11020 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 3) (.ldr 4), .pair .bit_xor (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 7) (.ldr 5), .pair .bit_xor (.ldr 6) (.ldr 8), .pair .bit_and (.ldr 9) (.wide 65535 [⟨1, 65535⟩])]
def source11020 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .bit_and (.ref 3) (.ref 4), .pair .bit_xor (.ref 3) (.imm 4294967295), .pair .bit_and (.ref 7) (.ref 5), .pair .bit_xor (.ref 6) (.ref 8), .pair .bit_and (.ref 9) (.imm 4294967295)]
def machineProc11020 : Proc Load := ⟨3, native11020, (.ldr 10), 96⟩
def vmProc11020 : Proc Arg := ⟨3, source11020, (.ref 10), 96⟩
theorem checked11020 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native11020 (.ldr 10) =
      (vm calls (.ref 10) source11020 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native11020 (.ldr 10)
    source11020 (.ref 10) rfl rfl
#print axioms checked11020

def native11204 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 5) (.ldr 7) (.wide 0 []), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 1) (.wide 0 []), .sel (.ldr 10) (.wide 1 []) (.wide 0 []), .sel (.ldr 9) (.ldr 11) (.wide 0 []), .sel (.ldr 4) (.ldr 8) (.ldr 12), .sel (.ldr 3) (.wide 1 []) (.ldr 13)]
def source11204 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 1), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 5) (.ref 7) (.imm 0), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 1) (.imm 0), .sel (.ref 10) (.imm 1) (.imm 0), .sel (.ref 9) (.ref 11) (.imm 0), .sel (.ref 4) (.ref 8) (.ref 12), .sel (.ref 3) (.imm 1) (.ref 13)]
def machineProc11204 : Proc Load := ⟨3, native11204, (.ldr 14), 128⟩
def vmProc11204 : Proc Arg := ⟨3, source11204, (.ref 14), 128⟩
theorem checked11204 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native11204 (.ldr 14) =
      (vm calls (.ref 14) source11204 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native11204 (.ldr 14)
    source11204 (.ref 14) rfl rfl
#print axioms checked11204

def native11504 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .call 33468 [(.ldr 1), (.wide 16 []), (.wide 120 [])], .pair .eq (.ldr 1) (.wide 10 []), .pair .eq (.ldr 1) (.wide 19 []), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 4) (.wide 1 []) (.ldr 6), .sel (.ldr 2) (.ldr 3) (.ldr 7)]
def source11504 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .call 33468 [(.ref 1), (.imm 16), (.imm 120)], .pair .eq (.ref 1) (.imm 10), .pair .eq (.ref 1) (.imm 19), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 4) (.imm 1) (.ref 6), .sel (.ref 2) (.ref 3) (.ref 7)]
def machineProc11504 : Proc Load := ⟨2, native11504, (.ldr 8), 80⟩
def vmProc11504 : Proc Arg := ⟨2, source11504, (.ref 8), 80⟩
theorem checked11504 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native11504 (.ldr 8) =
      (vm calls (.ref 8) source11504 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native11504 (.ldr 8)
    source11504 (.ref 8) rfl rfl
#print axioms checked11504

def native11692 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 20 []), .pair .le (.ldr 0) (.wide 95 []), .sel (.ldr 2) (.ldr 3) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 1 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .eq (.ldr 6) (.wide 1 []), .pair .eq (.ldr 0) (.wide 43 []), .pair .ushr (.ldr 1) (.wide 2 []), .pair .bit_and (.ldr 9) (.wide 1 []), .pair .eq (.ldr 10) (.wide 1 []), .sel (.ldr 8) (.ldr 11) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 13) (.wide 1 []), .pair .eq (.ldr 14) (.wide 1 []), .sel (.ldr 12) (.wide 0 []) (.wide 1 []), .sel (.ldr 7) (.wide 0 []) (.ldr 16), .sel (.ldr 4) (.ldr 17) (.wide 0 []), .sel (.ldr 15) (.ldr 18) (.wide 0 [])]
def source11692 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 20), .pair .le (.ref 0) (.imm 95), .sel (.ref 2) (.ref 3) (.imm 0), .pair .ushr (.ref 1) (.imm 1), .pair .bit_and (.ref 5) (.imm 1), .pair .eq (.ref 6) (.imm 1), .pair .eq (.ref 0) (.imm 43), .pair .ushr (.ref 1) (.imm 2), .pair .bit_and (.ref 9) (.imm 1), .pair .eq (.ref 10) (.imm 1), .sel (.ref 8) (.ref 11) (.imm 0), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 13) (.imm 1), .pair .eq (.ref 14) (.imm 1), .sel (.ref 12) (.imm 0) (.imm 1), .sel (.ref 7) (.imm 0) (.ref 16), .sel (.ref 4) (.ref 17) (.imm 0), .sel (.ref 15) (.ref 18) (.imm 0)]
def machineProc11692 : Proc Load := ⟨2, native11692, (.ldr 19), 176⟩
def vmProc11692 : Proc Arg := ⟨2, source11692, (.ref 19), 176⟩
theorem checked11692 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native11692 (.ldr 19) =
      (vm calls (.ref 19) source11692 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native11692 (.ldr 19)
    source11692 (.ref 19) rfl rfl
#print axioms checked11692

def native12084 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 0) (.ldr 1), .pair .ushr (.ldr 0) (.wide 40 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .eq (.ldr 5) (.wide 0 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.wide 0 []) (.ldr 7), .sel (.ldr 2) (.wide 0 []) (.ldr 8)]
def source12084 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 0) (.ref 1), .pair .ushr (.ref 0) (.imm 40), .pair .bit_and (.ref 4) (.imm 1), .pair .eq (.ref 5) (.imm 0), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 3) (.imm 0) (.ref 7), .sel (.ref 2) (.imm 0) (.ref 8)]
def machineProc12084 : Proc Load := ⟨2, native12084, (.ldr 9), 96⟩
def vmProc12084 : Proc Arg := ⟨2, source12084, (.ref 9), 96⟩
theorem checked12084 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native12084 (.ldr 9) =
      (vm calls (.ref 9) source12084 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native12084 (.ldr 9)
    source12084 (.ref 9) rfl rfl
#print axioms checked12084

def native12280 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .call 32528 [(.ldr 3)], .call 36312 [(.ldr 3), (.ldr 5), (.ldr 6)], .pair .wadd (.ldr 7) (.ldr 8), .pair .bit_and (.ldr 9) (.wide 65535 [⟨1, 65535⟩])]
def source12280 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 4294967295), .call 32528 [(.ref 3)], .call 36312 [(.ref 3), (.ref 5), (.ref 6)], .pair .wadd (.ref 7) (.ref 8), .pair .bit_and (.ref 9) (.imm 4294967295)]
def machineProc12280 : Proc Load := ⟨2, native12280, (.ldr 10), 96⟩
def vmProc12280 : Proc Arg := ⟨2, source12280, (.ref 10), 96⟩
theorem checked12280 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native12280 (.ldr 10) =
      (vm calls (.ref 10) source12280 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native12280 (.ldr 10)
    source12280 (.ref 10) rfl rfl
#print axioms checked12280

def native12480 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 6) (.wide 65535 [⟨1, 255⟩]), .pair .ushr (.ldr 0) (.wide 32 []), .pair .wmul (.ldr 3) (.wide 5 []), .pair .ge (.ldr 1) (.ldr 9), .pair .wmul (.ldr 3) (.wide 10 []), .pair .ge (.ldr 2) (.ldr 11), .pair .ushr (.ldr 8) (.wide 13 []), .pair .wadd (.wide 20 []) (.ldr 13), .pair .wmul (.ldr 3) (.ldr 14), .pair .ge (.ldr 1) (.ldr 15), .pair .ushr (.ldr 7) (.wide 13 []), .pair .wadd (.wide 30 []) (.ldr 17), .pair .wmul (.ldr 3) (.ldr 18), .pair .ge (.ldr 1) (.ldr 19), .pair .le (.ldr 3) (.wide 0 []), .pair .eq (.ldr 5) (.wide 0 []), .pair .eq (.ldr 5) (.wide 1 []), .sel (.ldr 10) (.wide 1 []) (.wide 0 []), .pair .gt (.ldr 7) (.wide 0 []), .sel (.ldr 20) (.wide 2 []) (.wide 0 []), .sel (.ldr 16) (.wide 2 []) (.wide 0 []), .sel (.ldr 12) (.wide 2 []) (.ldr 27), .sel (.ldr 25) (.ldr 26) (.ldr 28), .sel (.ldr 23) (.ldr 24) (.ldr 29), .sel (.ldr 22) (.wide 0 []) (.ldr 30), .sel (.ldr 21) (.wide 0 []) (.ldr 31)]
def source12480 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 6) (.imm 16777215), .pair .ushr (.ref 0) (.imm 32), .pair .wmul (.ref 3) (.imm 5), .pair .ge (.ref 1) (.ref 9), .pair .wmul (.ref 3) (.imm 10), .pair .ge (.ref 2) (.ref 11), .pair .ushr (.ref 8) (.imm 13), .pair .wadd (.imm 20) (.ref 13), .pair .wmul (.ref 3) (.ref 14), .pair .ge (.ref 1) (.ref 15), .pair .ushr (.ref 7) (.imm 13), .pair .wadd (.imm 30) (.ref 17), .pair .wmul (.ref 3) (.ref 18), .pair .ge (.ref 1) (.ref 19), .pair .le (.ref 3) (.imm 0), .pair .eq (.ref 5) (.imm 0), .pair .eq (.ref 5) (.imm 1), .sel (.ref 10) (.imm 1) (.imm 0), .pair .gt (.ref 7) (.imm 0), .sel (.ref 20) (.imm 2) (.imm 0), .sel (.ref 16) (.imm 2) (.imm 0), .sel (.ref 12) (.imm 2) (.ref 27), .sel (.ref 25) (.ref 26) (.ref 28), .sel (.ref 23) (.ref 24) (.ref 29), .sel (.ref 22) (.imm 0) (.ref 30), .sel (.ref 21) (.imm 0) (.ref 31)]
def machineProc12480 : Proc Load := ⟨4, native12480, (.ldr 32), 272⟩
def vmProc12480 : Proc Arg := ⟨4, source12480, (.ref 32), 272⟩
theorem checked12480 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native12480 (.ldr 32) =
      (vm calls (.ref 32) source12480 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native12480 (.ldr 32)
    source12480 (.ref 32) rfl rfl
#print axioms checked12480

def native13084 : List (Row Load) := [.pair .le (.ldr 0) (.ldr 1), .sel (.ldr 2) (.wide 1 []) (.wide 0 [])]
def source13084 : List (Row Arg) := [.pair .le (.ref 0) (.ref 1), .sel (.ref 2) (.imm 1) (.imm 0)]
def machineProc13084 : Proc Load := ⟨2, native13084, (.ldr 3), 48⟩
def vmProc13084 : Proc Arg := ⟨2, source13084, (.ref 3), 48⟩
theorem checked13084 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native13084 (.ldr 3) =
      (vm calls (.ref 3) source13084 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native13084 (.ldr 3)
    source13084 (.ref 3) rfl rfl
#print axioms checked13084

def native13160 : List (Row Load) := [.pair .eq (.ldr 2) (.wide 1 []), .pair .ne (.ldr 0) (.wide 0 []), .pair .ne (.ldr 1) (.wide 0 []), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 4) (.wide 1 []) (.ldr 6), .sel (.ldr 3) (.wide 0 []) (.ldr 7)]
def source13160 : List (Row Arg) := [.pair .eq (.ref 2) (.imm 1), .pair .ne (.ref 0) (.imm 0), .pair .ne (.ref 1) (.imm 0), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 4) (.imm 1) (.ref 6), .sel (.ref 3) (.imm 0) (.ref 7)]
def machineProc13160 : Proc Load := ⟨3, native13160, (.ldr 8), 80⟩
def vmProc13160 : Proc Arg := ⟨3, source13160, (.ref 8), 80⟩
theorem checked13160 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native13160 (.ldr 8) =
      (vm calls (.ref 8) source13160 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native13160 (.ldr 8)
    source13160 (.ref 8) rfl rfl
#print axioms checked13160

def native13328 : List (Row Load) := [.pair .le (.ldr 0) (.ldr 1), .pair .lt (.ldr 1) (.wide 0 [⟨1, 2⟩]), .pair .ge (.ldr 0) (.wide 0 [⟨1, 6⟩]), .sel (.ldr 4) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.wide 1 []) (.ldr 5), .sel (.ldr 2) (.ldr 6) (.wide 0 [])]
def source13328 : List (Row Arg) := [.pair .le (.ref 0) (.ref 1), .pair .lt (.ref 1) (.imm 131072), .pair .ge (.ref 0) (.imm 393216), .sel (.ref 4) (.imm 1) (.imm 0), .sel (.ref 3) (.imm 1) (.ref 5), .sel (.ref 2) (.ref 6) (.imm 0)]
def machineProc13328 : Proc Load := ⟨2, native13328, (.ldr 7), 80⟩
def vmProc13328 : Proc Arg := ⟨2, source13328, (.ref 7), 80⟩
theorem checked13328 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native13328 (.ldr 7) =
      (vm calls (.ref 7) source13328 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native13328 (.ldr 7)
    source13328 (.ref 7) rfl rfl
#print axioms checked13328

def native13500 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 2 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .eq (.ldr 5) (.ldr 7), .pair .eq (.ldr 5) (.wide 0 []), .pair .eq (.ldr 1) (.ldr 2), .sel (.ldr 11) (.wide 1 []) (.ldr 12), .sel (.ldr 10) (.ldr 13) (.wide 0 []), .pair .eq (.ldr 7) (.wide 1 []), .pair .eq (.ldr 9) (.wide 0 []), .pair .eq (.ldr 2) (.ldr 3), .sel (.ldr 16) (.ldr 17) (.wide 0 []), .pair .eq (.ldr 9) (.wide 1 []), .sel (.ldr 15) (.ldr 18) (.ldr 19), .sel (.ldr 20) (.wide 1 []) (.wide 0 []), .sel (.ldr 14) (.wide 1 []) (.ldr 21)]
def source13500 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 1), .pair .ushr (.ref 0) (.imm 1), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 0) (.imm 2), .pair .bit_and (.ref 8) (.imm 1), .pair .eq (.ref 5) (.ref 7), .pair .eq (.ref 5) (.imm 0), .pair .eq (.ref 1) (.ref 2), .sel (.ref 11) (.imm 1) (.ref 12), .sel (.ref 10) (.ref 13) (.imm 0), .pair .eq (.ref 7) (.imm 1), .pair .eq (.ref 9) (.imm 0), .pair .eq (.ref 2) (.ref 3), .sel (.ref 16) (.ref 17) (.imm 0), .pair .eq (.ref 9) (.imm 1), .sel (.ref 15) (.ref 18) (.ref 19), .sel (.ref 20) (.imm 1) (.imm 0), .sel (.ref 14) (.imm 1) (.ref 21)]
def machineProc13500 : Proc Load := ⟨4, native13500, (.ldr 22), 192⟩
def vmProc13500 : Proc Arg := ⟨4, source13500, (.ref 22), 192⟩
theorem checked13500 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native13500 (.ldr 22) =
      (vm calls (.ref 22) source13500 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native13500 (.ldr 22)
    source13500 (.ref 22) rfl rfl
#print axioms checked13500

def native13920 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .lt (.ldr 1) (.ldr 0), .sel (.ldr 3) (.wide 1 []) (.wide 0 []), .sel (.ldr 2) (.wide 1 []) (.ldr 4)]
def source13920 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .lt (.ref 1) (.ref 0), .sel (.ref 3) (.imm 1) (.imm 0), .sel (.ref 2) (.imm 1) (.ref 4)]
def machineProc13920 : Proc Load := ⟨2, native13920, (.ldr 5), 64⟩
def vmProc13920 : Proc Arg := ⟨2, source13920, (.ref 5), 64⟩
theorem checked13920 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native13920 (.ldr 5) =
      (vm calls (.ref 5) source13920 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native13920 (.ldr 5)
    source13920 (.ref 5) rfl rfl
#print axioms checked13920

def native14040 : List (Row Load) := [.pair .eq (.ldr 3) (.wide 42 []), .pair .wsub (.ldr 1) (.wide 1 []), .pair .ge (.ldr 0) (.ldr 5), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .pair .eq (.ldr 3) (.wide 47 []), .pair .ge (.ldr 0) (.ldr 1), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .pair .eq (.ldr 0) (.ldr 1), .pair .eq (.ldr 2) (.ldr 1), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 11) (.ldr 13) (.wide 0 []), .sel (.ldr 8) (.ldr 10) (.ldr 14), .sel (.ldr 4) (.ldr 7) (.ldr 15)]
def source14040 : List (Row Arg) := [.pair .eq (.ref 3) (.imm 42), .pair .wsub (.ref 1) (.imm 1), .pair .ge (.ref 0) (.ref 5), .sel (.ref 6) (.imm 1) (.imm 0), .pair .eq (.ref 3) (.imm 47), .pair .ge (.ref 0) (.ref 1), .sel (.ref 9) (.imm 1) (.imm 0), .pair .eq (.ref 0) (.ref 1), .pair .eq (.ref 2) (.ref 1), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 11) (.ref 13) (.imm 0), .sel (.ref 8) (.ref 10) (.ref 14), .sel (.ref 4) (.ref 7) (.ref 15)]
def machineProc14040 : Proc Load := ⟨4, native14040, (.ldr 16), 144⟩
def vmProc14040 : Proc Arg := ⟨4, source14040, (.ref 16), 144⟩
theorem checked14040 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native14040 (.ldr 16) =
      (vm calls (.ref 16) source14040 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native14040 (.ldr 16)
    source14040 (.ref 16) rfl rfl
#print axioms checked14040

def native14360 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 3) (.wide 52 []) (.wide 51 [])]
def source14360 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 1), .sel (.ref 3) (.imm 52) (.imm 51)]
def machineProc14360 : Proc Load := ⟨1, native14360, (.ldr 4), 48⟩
def vmProc14360 : Proc Arg := ⟨1, source14360, (.ref 4), 48⟩
theorem checked14360 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native14360 (.ldr 4) =
      (vm calls (.ref 4) source14360 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native14360 (.ldr 4)
    source14360 (.ref 4) rfl rfl
#print axioms checked14360

def native14464 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .call 8520 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 2 []), .call 8520 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 3 []), .call 8520 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 4 []), .call 8520 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 5 []), .call 8520 [(.wide 0 []), (.wide 0 []), (.wide 6 [])], .pair .eq (.ldr 0) (.wide 6 []), .call 8520 [(.wide 1 []), (.wide 1 []), (.wide 128 [])], .pair .eq (.ldr 0) (.wide 7 []), .call 8520 [(.wide 1 []), (.wide 1 []), (.wide 128 [])], .pair .eq (.ldr 0) (.wide 8 []), .call 8520 [(.wide 1 []), (.wide 2 []), (.wide 144 [])], .pair .eq (.ldr 0) (.wide 9 []), .call 8520 [(.wide 1 []), (.wide 2 []), (.wide 144 [])], .pair .eq (.ldr 0) (.wide 10 []), .call 8520 [(.wide 128 []), (.wide 64 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 11 []), .call 8520 [(.wide 187 []), (.wide 8 []), (.wide 240 [])], .pair .eq (.ldr 0) (.wide 12 []), .call 8520 [(.wide 1 []), (.wide 2 []), (.wide 144 [])], .pair .eq (.ldr 0) (.wide 13 []), .call 8520 [(.wide 4 []), (.wide 8 []), (.wide 48 [])], .pair .eq (.ldr 0) (.wide 14 []), .call 8520 [(.wide 39 []), (.wide 72 []), (.wide 48 [])], .pair .eq (.ldr 0) (.wide 15 []), .call 8520 [(.wide 2 []), (.wide 1 []), (.wide 128 [])], .pair .eq (.ldr 0) (.wide 16 []), .call 8520 [(.wide 2 []), (.wide 2 []), (.wide 144 [])], .pair .eq (.ldr 0) (.wide 17 []), .call 8520 [(.wide 32 []), (.wide 4 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 18 []), .call 8520 [(.wide 16 []), (.wide 64 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 19 []), .call 8520 [(.wide 128 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 20 []), .call 8520 [(.wide 128 []), (.wide 128 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 21 []), .call 8520 [(.wide 255 []), (.wide 1 []), (.wide 192 [])], .pair .eq (.ldr 0) (.wide 22 []), .call 8520 [(.wide 8 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 23 []), .call 8520 [(.wide 32 []), (.wide 4 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 24 []), .call 8520 [(.wide 64 []), (.wide 2 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 25 []), .call 8520 [(.wide 2 []), (.wide 1 []), (.wide 128 [])], .pair .eq (.ldr 0) (.wide 26 []), .call 8520 [(.wide 8 []), (.wide 66 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 27 []), .call 8520 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 28 []), .call 8520 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 29 []), .call 8520 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 30 []), .call 8520 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 31 []), .call 8520 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 32 []), .call 8520 [(.wide 0 []), (.wide 8 []), (.wide 176 [])], .pair .eq (.ldr 0) (.wide 33 []), .call 8520 [(.wide 8 []), (.wide 256 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 34 []), .call 8520 [(.wide 8 []), (.wide 256 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 35 []), .call 8520 [(.wide 8 []), (.wide 64 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 36 []), .call 8520 [(.wide 0 []), (.wide 0 []), (.wide 17 [])], .pair .eq (.ldr 0) (.wide 37 []), .call 8520 [(.wide 0 []), (.wide 0 []), (.wide 25 [])], .pair .eq (.ldr 0) (.wide 38 []), .call 8520 [(.wide 16 []), (.wide 64 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 39 []), .call 8520 [(.wide 1 []), (.wide 3 []), (.wide 144 [])], .pair .eq (.ldr 0) (.wide 40 []), .call 8520 [(.wide 1 []), (.wide 1 []), (.wide 128 [])], .pair .eq (.ldr 0) (.wide 41 []), .call 8520 [(.wide 2 []), (.wide 1 []), (.wide 128 [])], .pair .eq (.ldr 0) (.wide 42 []), .call 8520 [(.wide 4 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 43 []), .call 8520 [(.wide 8 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 44 []), .call 8520 [(.wide 16 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 45 []), .call 8520 [(.wide 32 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 46 []), .call 8520 [(.wide 64 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 47 []), .call 8520 [(.wide 128 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 48 []), .call 8520 [(.wide 5 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 49 []), .call 8520 [(.wide 6 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 50 []), .call 8520 [(.wide 0 []), (.wide 2 []), (.wide 144 [])], .pair .eq (.ldr 0) (.wide 51 []), .call 8520 [(.wide 32 []), (.wide 4 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 52 []), .call 8520 [(.wide 0 []), (.wide 0 []), (.wide 6 [])], .pair .eq (.ldr 0) (.wide 53 []), .call 8520 [(.wide 32 []), (.wide 64 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 54 []), .call 8520 [(.wide 64 []), (.wide 4 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 55 []), .call 8520 [(.wide 1 []), (.wide 72 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 56 []), .call 8520 [(.wide 255 []), (.wide 0 []), (.wide 80 [])], .pair .eq (.ldr 0) (.wide 57 []), .call 8520 [(.wide 1 []), (.wide 1 []), (.wide 128 [])], .pair .eq (.ldr 0) (.wide 60 []), .call 8520 [(.wide 0 []), (.wide 0 []), (.wide 144 [])], .sel (.ldr 115) (.ldr 116) (.wide 0 []), .sel (.ldr 113) (.ldr 114) (.ldr 117), .sel (.ldr 111) (.ldr 112) (.ldr 118), .sel (.ldr 109) (.ldr 110) (.ldr 119), .sel (.ldr 107) (.ldr 108) (.ldr 120), .sel (.ldr 105) (.ldr 106) (.ldr 121), .sel (.ldr 103) (.ldr 104) (.ldr 122), .sel (.ldr 101) (.ldr 102) (.ldr 123), .sel (.ldr 99) (.ldr 100) (.ldr 124), .sel (.ldr 97) (.ldr 98) (.ldr 125), .sel (.ldr 95) (.ldr 96) (.ldr 126), .sel (.ldr 93) (.ldr 94) (.ldr 127), .sel (.ldr 91) (.ldr 92) (.ldr 128), .sel (.ldr 89) (.ldr 90) (.ldr 129), .sel (.ldr 87) (.ldr 88) (.ldr 130), .sel (.ldr 85) (.ldr 86) (.ldr 131), .sel (.ldr 83) (.ldr 84) (.ldr 132), .sel (.ldr 81) (.ldr 82) (.ldr 133), .sel (.ldr 79) (.ldr 80) (.ldr 134), .sel (.ldr 77) (.ldr 78) (.ldr 135), .sel (.ldr 75) (.ldr 76) (.ldr 136), .sel (.ldr 73) (.ldr 74) (.ldr 137), .sel (.ldr 71) (.ldr 72) (.ldr 138), .sel (.ldr 69) (.ldr 70) (.ldr 139), .sel (.ldr 67) (.ldr 68) (.ldr 140), .sel (.ldr 65) (.ldr 66) (.ldr 141), .sel (.ldr 63) (.ldr 64) (.ldr 142), .sel (.ldr 61) (.ldr 62) (.ldr 143), .sel (.ldr 59) (.ldr 60) (.ldr 144), .sel (.ldr 57) (.ldr 58) (.ldr 145), .sel (.ldr 55) (.ldr 56) (.ldr 146), .sel (.ldr 53) (.ldr 54) (.ldr 147), .sel (.ldr 51) (.ldr 52) (.ldr 148), .sel (.ldr 49) (.ldr 50) (.ldr 149), .sel (.ldr 47) (.ldr 48) (.ldr 150), .sel (.ldr 45) (.ldr 46) (.ldr 151), .sel (.ldr 43) (.ldr 44) (.ldr 152), .sel (.ldr 41) (.ldr 42) (.ldr 153), .sel (.ldr 39) (.ldr 40) (.ldr 154), .sel (.ldr 37) (.ldr 38) (.ldr 155), .sel (.ldr 35) (.ldr 36) (.ldr 156), .sel (.ldr 33) (.ldr 34) (.ldr 157), .sel (.ldr 31) (.ldr 32) (.ldr 158), .sel (.ldr 29) (.ldr 30) (.ldr 159), .sel (.ldr 27) (.ldr 28) (.ldr 160), .sel (.ldr 25) (.ldr 26) (.ldr 161), .sel (.ldr 23) (.ldr 24) (.ldr 162), .sel (.ldr 21) (.ldr 22) (.ldr 163), .sel (.ldr 19) (.ldr 20) (.ldr 164), .sel (.ldr 17) (.ldr 18) (.ldr 165), .sel (.ldr 15) (.ldr 16) (.ldr 166), .sel (.ldr 13) (.ldr 14) (.ldr 167), .sel (.ldr 11) (.ldr 12) (.ldr 168), .sel (.ldr 9) (.ldr 10) (.ldr 169), .sel (.ldr 7) (.ldr 8) (.ldr 170), .sel (.ldr 5) (.ldr 6) (.ldr 171), .sel (.ldr 3) (.ldr 4) (.ldr 172), .sel (.ldr 1) (.ldr 2) (.ldr 173)]
def source14464 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .call 8520 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 2), .call 8520 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 3), .call 8520 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 4), .call 8520 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 5), .call 8520 [(.imm 0), (.imm 0), (.imm 6)], .pair .eq (.ref 0) (.imm 6), .call 8520 [(.imm 1), (.imm 1), (.imm 128)], .pair .eq (.ref 0) (.imm 7), .call 8520 [(.imm 1), (.imm 1), (.imm 128)], .pair .eq (.ref 0) (.imm 8), .call 8520 [(.imm 1), (.imm 2), (.imm 144)], .pair .eq (.ref 0) (.imm 9), .call 8520 [(.imm 1), (.imm 2), (.imm 144)], .pair .eq (.ref 0) (.imm 10), .call 8520 [(.imm 128), (.imm 64), (.imm 16)], .pair .eq (.ref 0) (.imm 11), .call 8520 [(.imm 187), (.imm 8), (.imm 240)], .pair .eq (.ref 0) (.imm 12), .call 8520 [(.imm 1), (.imm 2), (.imm 144)], .pair .eq (.ref 0) (.imm 13), .call 8520 [(.imm 4), (.imm 8), (.imm 48)], .pair .eq (.ref 0) (.imm 14), .call 8520 [(.imm 39), (.imm 72), (.imm 48)], .pair .eq (.ref 0) (.imm 15), .call 8520 [(.imm 2), (.imm 1), (.imm 128)], .pair .eq (.ref 0) (.imm 16), .call 8520 [(.imm 2), (.imm 2), (.imm 144)], .pair .eq (.ref 0) (.imm 17), .call 8520 [(.imm 32), (.imm 4), (.imm 16)], .pair .eq (.ref 0) (.imm 18), .call 8520 [(.imm 16), (.imm 64), (.imm 16)], .pair .eq (.ref 0) (.imm 19), .call 8520 [(.imm 128), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 20), .call 8520 [(.imm 128), (.imm 128), (.imm 16)], .pair .eq (.ref 0) (.imm 21), .call 8520 [(.imm 255), (.imm 1), (.imm 192)], .pair .eq (.ref 0) (.imm 22), .call 8520 [(.imm 8), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 23), .call 8520 [(.imm 32), (.imm 4), (.imm 16)], .pair .eq (.ref 0) (.imm 24), .call 8520 [(.imm 64), (.imm 2), (.imm 16)], .pair .eq (.ref 0) (.imm 25), .call 8520 [(.imm 2), (.imm 1), (.imm 128)], .pair .eq (.ref 0) (.imm 26), .call 8520 [(.imm 8), (.imm 66), (.imm 16)], .pair .eq (.ref 0) (.imm 27), .call 8520 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 28), .call 8520 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 29), .call 8520 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 30), .call 8520 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 31), .call 8520 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 32), .call 8520 [(.imm 0), (.imm 8), (.imm 176)], .pair .eq (.ref 0) (.imm 33), .call 8520 [(.imm 8), (.imm 256), (.imm 16)], .pair .eq (.ref 0) (.imm 34), .call 8520 [(.imm 8), (.imm 256), (.imm 16)], .pair .eq (.ref 0) (.imm 35), .call 8520 [(.imm 8), (.imm 64), (.imm 16)], .pair .eq (.ref 0) (.imm 36), .call 8520 [(.imm 0), (.imm 0), (.imm 17)], .pair .eq (.ref 0) (.imm 37), .call 8520 [(.imm 0), (.imm 0), (.imm 25)], .pair .eq (.ref 0) (.imm 38), .call 8520 [(.imm 16), (.imm 64), (.imm 16)], .pair .eq (.ref 0) (.imm 39), .call 8520 [(.imm 1), (.imm 3), (.imm 144)], .pair .eq (.ref 0) (.imm 40), .call 8520 [(.imm 1), (.imm 1), (.imm 128)], .pair .eq (.ref 0) (.imm 41), .call 8520 [(.imm 2), (.imm 1), (.imm 128)], .pair .eq (.ref 0) (.imm 42), .call 8520 [(.imm 4), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 43), .call 8520 [(.imm 8), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 44), .call 8520 [(.imm 16), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 45), .call 8520 [(.imm 32), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 46), .call 8520 [(.imm 64), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 47), .call 8520 [(.imm 128), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 48), .call 8520 [(.imm 5), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 49), .call 8520 [(.imm 6), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 50), .call 8520 [(.imm 0), (.imm 2), (.imm 144)], .pair .eq (.ref 0) (.imm 51), .call 8520 [(.imm 32), (.imm 4), (.imm 16)], .pair .eq (.ref 0) (.imm 52), .call 8520 [(.imm 0), (.imm 0), (.imm 6)], .pair .eq (.ref 0) (.imm 53), .call 8520 [(.imm 32), (.imm 64), (.imm 16)], .pair .eq (.ref 0) (.imm 54), .call 8520 [(.imm 64), (.imm 4), (.imm 16)], .pair .eq (.ref 0) (.imm 55), .call 8520 [(.imm 1), (.imm 72), (.imm 16)], .pair .eq (.ref 0) (.imm 56), .call 8520 [(.imm 255), (.imm 0), (.imm 80)], .pair .eq (.ref 0) (.imm 57), .call 8520 [(.imm 1), (.imm 1), (.imm 128)], .pair .eq (.ref 0) (.imm 60), .call 8520 [(.imm 0), (.imm 0), (.imm 144)], .sel (.ref 115) (.ref 116) (.imm 0), .sel (.ref 113) (.ref 114) (.ref 117), .sel (.ref 111) (.ref 112) (.ref 118), .sel (.ref 109) (.ref 110) (.ref 119), .sel (.ref 107) (.ref 108) (.ref 120), .sel (.ref 105) (.ref 106) (.ref 121), .sel (.ref 103) (.ref 104) (.ref 122), .sel (.ref 101) (.ref 102) (.ref 123), .sel (.ref 99) (.ref 100) (.ref 124), .sel (.ref 97) (.ref 98) (.ref 125), .sel (.ref 95) (.ref 96) (.ref 126), .sel (.ref 93) (.ref 94) (.ref 127), .sel (.ref 91) (.ref 92) (.ref 128), .sel (.ref 89) (.ref 90) (.ref 129), .sel (.ref 87) (.ref 88) (.ref 130), .sel (.ref 85) (.ref 86) (.ref 131), .sel (.ref 83) (.ref 84) (.ref 132), .sel (.ref 81) (.ref 82) (.ref 133), .sel (.ref 79) (.ref 80) (.ref 134), .sel (.ref 77) (.ref 78) (.ref 135), .sel (.ref 75) (.ref 76) (.ref 136), .sel (.ref 73) (.ref 74) (.ref 137), .sel (.ref 71) (.ref 72) (.ref 138), .sel (.ref 69) (.ref 70) (.ref 139), .sel (.ref 67) (.ref 68) (.ref 140), .sel (.ref 65) (.ref 66) (.ref 141), .sel (.ref 63) (.ref 64) (.ref 142), .sel (.ref 61) (.ref 62) (.ref 143), .sel (.ref 59) (.ref 60) (.ref 144), .sel (.ref 57) (.ref 58) (.ref 145), .sel (.ref 55) (.ref 56) (.ref 146), .sel (.ref 53) (.ref 54) (.ref 147), .sel (.ref 51) (.ref 52) (.ref 148), .sel (.ref 49) (.ref 50) (.ref 149), .sel (.ref 47) (.ref 48) (.ref 150), .sel (.ref 45) (.ref 46) (.ref 151), .sel (.ref 43) (.ref 44) (.ref 152), .sel (.ref 41) (.ref 42) (.ref 153), .sel (.ref 39) (.ref 40) (.ref 154), .sel (.ref 37) (.ref 38) (.ref 155), .sel (.ref 35) (.ref 36) (.ref 156), .sel (.ref 33) (.ref 34) (.ref 157), .sel (.ref 31) (.ref 32) (.ref 158), .sel (.ref 29) (.ref 30) (.ref 159), .sel (.ref 27) (.ref 28) (.ref 160), .sel (.ref 25) (.ref 26) (.ref 161), .sel (.ref 23) (.ref 24) (.ref 162), .sel (.ref 21) (.ref 22) (.ref 163), .sel (.ref 19) (.ref 20) (.ref 164), .sel (.ref 17) (.ref 18) (.ref 165), .sel (.ref 15) (.ref 16) (.ref 166), .sel (.ref 13) (.ref 14) (.ref 167), .sel (.ref 11) (.ref 12) (.ref 168), .sel (.ref 9) (.ref 10) (.ref 169), .sel (.ref 7) (.ref 8) (.ref 170), .sel (.ref 5) (.ref 6) (.ref 171), .sel (.ref 3) (.ref 4) (.ref 172), .sel (.ref 1) (.ref 2) (.ref 173)]
def machineProc14464 : Proc Load := ⟨1, native14464, (.ldr 174), 1408⟩
def vmProc14464 : Proc Arg := ⟨1, source14464, (.ref 174), 1408⟩
theorem checked14464 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 1408 native14464 (.ldr 174) =
      (vm calls (.ref 174) source14464 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 1408 native14464 (.ldr 174)
    source14464 (.ref 174) rfl rfl
#print axioms checked14464

def native18436 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .bit_and (.ldr 2) (.wide 255 []), .pair .bit_or (.ldr 5) (.ldr 7), .sel (.ldr 6) (.ldr 8) (.ldr 5), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .bit_and (.ldr 0) (.wide 65280 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 10) (.wide 255 []), .pair .shl (.ldr 12) (.wide 0 []), .pair .bit_or (.ldr 11) (.ldr 13), .pair .bit_and (.ldr 14) (.wide 255 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 9) (.wide 255 []), .pair .shl (.ldr 16) (.wide 8 []), .pair .bit_or (.ldr 15) (.ldr 17)]
def source18436 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 4) (.imm 255), .pair .eq (.ref 3) (.imm 1), .pair .bit_and (.ref 2) (.imm 255), .pair .bit_or (.ref 5) (.ref 7), .sel (.ref 6) (.ref 8) (.ref 5), .pair .bit_and (.ref 1) (.imm 255), .pair .bit_and (.ref 0) (.imm 18446744073709551360), .pair .bit_and (.ref 10) (.imm 255), .pair .shl (.ref 12) (.imm 0), .pair .bit_or (.ref 11) (.ref 13), .pair .bit_and (.ref 14) (.imm 18446744073709486335), .pair .bit_and (.ref 9) (.imm 255), .pair .shl (.ref 16) (.imm 8), .pair .bit_or (.ref 15) (.ref 17)]
def machineProc18436 : Proc Load := ⟨4, native18436, (.ldr 18), 160⟩
def vmProc18436 : Proc Arg := ⟨4, source18436, (.ref 18), 160⟩
theorem checked18436 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native18436 (.ldr 18) =
      (vm calls (.ref 18) source18436 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native18436 (.ldr 18)
    source18436 (.ref 18) rfl rfl
#print axioms checked18436

def native18752 : List (Row Load) := [.pair .gt (.ldr 0) (.wide 0 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 5) (.wide 14464 [⟨1, 1⟩]) (.wide 40000 []), .pair .wadd (.ldr 0) (.ldr 6), .sel (.ldr 4) (.ldr 7) (.ldr 0), .sel (.ldr 3) (.ldr 8) (.wide 0 [])]
def source18752 : List (Row Arg) := [.pair .gt (.ref 0) (.imm 0), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 1), .sel (.ref 5) (.imm 80000) (.imm 40000), .pair .wadd (.ref 0) (.ref 6), .sel (.ref 4) (.ref 7) (.ref 0), .sel (.ref 3) (.ref 8) (.imm 0)]
def machineProc18752 : Proc Load := ⟨3, native18752, (.ldr 9), 96⟩
def vmProc18752 : Proc Arg := ⟨3, source18752, (.ref 9), 96⟩
theorem checked18752 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native18752 (.ldr 9) =
      (vm calls (.ref 9) source18752 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native18752 (.ldr 9)
    source18752 (.ref 9) rfl rfl
#print axioms checked18752

def native18940 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 8 []), .pair .lt (.ldr 0) (.wide 16 []), .sel (.ldr 2) (.wide 25901 [⟨1, 25454⟩, ⟨2, 25711⟩, ⟨3, 28265⟩]) (.wide 103 []), .sel (.ldr 1) (.wide 29300 [⟨1, 28257⟩, ⟨2, 26227⟩, ⟨3, 29285⟩]) (.ldr 3), .pair .bit_and (.ldr 0) (.wide 7 []), .pair .shl (.ldr 5) (.wide 3 []), .pair .ushr (.ldr 4) (.ldr 6), .pair .bit_and (.ldr 7) (.wide 255 [])]
def source18940 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 8), .pair .lt (.ref 0) (.imm 16), .sel (.ref 2) (.imm 7956000646299018541) (.imm 103), .sel (.ref 1) (.imm 8243107338930713204) (.ref 3), .pair .bit_and (.ref 0) (.imm 7), .pair .shl (.ref 5) (.imm 3), .pair .ushr (.ref 4) (.ref 6), .pair .bit_and (.ref 7) (.imm 255)]
def machineProc18940 : Proc Load := ⟨1, native18940, (.ldr 8), 80⟩
def vmProc18940 : Proc Arg := ⟨1, source18940, (.ref 8), 80⟩
theorem checked18940 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native18940 (.ldr 8) =
      (vm calls (.ref 8) source18940 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native18940 (.ldr 8)
    source18940 (.ref 8) rfl rfl
#print axioms checked18940

def native19144 : List (Row Load) := [.pair .wadd (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 1) (.wide 15 [])]
def source19144 : List (Row Arg) := [.pair .wadd (.ref 0) (.imm 1), .pair .bit_and (.ref 1) (.imm 15)]
def machineProc19144 : Proc Load := ⟨1, native19144, (.ldr 2), 32⟩
def vmProc19144 : Proc Arg := ⟨1, source19144, (.ref 2), 32⟩
theorem checked19144 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native19144 (.ldr 2) =
      (vm calls (.ref 2) source19144 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native19144 (.ldr 2)
    source19144 (.ref 2) rfl rfl
#print axioms checked19144

def native19204 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 2 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 4 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 5 []), .pair .bit_and (.ldr 10) (.wide 1 []), .call 62688 [(.ldr 3), (.ldr 9)], .call 63032 [(.wide 200 []), (.wide 1 []), (.wide 0 []), (.ldr 11)], .call 63032 [(.wide 301 []), (.wide 1 []), (.wide 0 []), (.ldr 11)], .call 63032 [(.wide 304 []), (.wide 1 []), (.wide 0 []), (.ldr 11)], .call 63032 [(.wide 404 []), (.wide 1 []), (.wide 0 []), (.ldr 11)], .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 7) (.wide 1 []), .call 63904 [(.wide 404 []), (.wide 3 []), (.ldr 1), (.ldr 16)], .pair .eq (.ldr 12) (.wide 1 []), .call 63904 [(.wide 304 []), (.wide 1 []), (.wide 0 []), (.ldr 15)], .call 63904 [(.wide 200 []), (.wide 1 []), (.ldr 1), (.ldr 13)], .sel (.ldr 20) (.ldr 21) (.ldr 22), .sel (.ldr 18) (.ldr 19) (.ldr 23), .pair .eq (.ldr 5) (.wide 1 []), .call 63904 [(.wide 301 []), (.wide 2 []), (.wide 0 []), (.ldr 14)], .call 63904 [(.wide 404 []), (.wide 3 []), (.ldr 1), (.ldr 16)], .sel (.ldr 25) (.ldr 26) (.ldr 27), .sel (.ldr 17) (.ldr 24) (.ldr 28)]
def source19204 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 2) (.imm 1), .pair .ushr (.ref 0) (.imm 1), .pair .bit_and (.ref 4) (.imm 1), .pair .ushr (.ref 0) (.imm 2), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 0) (.imm 4), .pair .bit_and (.ref 8) (.imm 1), .pair .ushr (.ref 0) (.imm 5), .pair .bit_and (.ref 10) (.imm 1), .call 62688 [(.ref 3), (.ref 9)], .call 63032 [(.imm 200), (.imm 1), (.imm 0), (.ref 11)], .call 63032 [(.imm 301), (.imm 1), (.imm 0), (.ref 11)], .call 63032 [(.imm 304), (.imm 1), (.imm 0), (.ref 11)], .call 63032 [(.imm 404), (.imm 1), (.imm 0), (.ref 11)], .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 7) (.imm 1), .call 63904 [(.imm 404), (.imm 3), (.ref 1), (.ref 16)], .pair .eq (.ref 12) (.imm 1), .call 63904 [(.imm 304), (.imm 1), (.imm 0), (.ref 15)], .call 63904 [(.imm 200), (.imm 1), (.ref 1), (.ref 13)], .sel (.ref 20) (.ref 21) (.ref 22), .sel (.ref 18) (.ref 19) (.ref 23), .pair .eq (.ref 5) (.imm 1), .call 63904 [(.imm 301), (.imm 2), (.imm 0), (.ref 14)], .call 63904 [(.imm 404), (.imm 3), (.ref 1), (.ref 16)], .sel (.ref 25) (.ref 26) (.ref 27), .sel (.ref 17) (.ref 24) (.ref 28)]
def machineProc19204 : Proc Load := ⟨2, native19204, (.ldr 29), 256⟩
def vmProc19204 : Proc Arg := ⟨2, source19204, (.ref 29), 256⟩
theorem checked19204 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 256 native19204 (.ldr 29) =
      (vm calls (.ref 29) source19204 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 256 native19204 (.ldr 29)
    source19204 (.ref 29) rfl rfl
#print axioms checked19204

def native19844 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 1) (.wide 2 []), .sel (.ldr 5) (.wide 2 []) (.wide 306 []), .sel (.ldr 4) (.wide 266 []) (.ldr 6), .pair .eq (.ldr 2) (.wide 2 []), .sel (.ldr 8) (.wide 3 []) (.wide 266 []), .pair .eq (.ldr 0) (.wide 21 []), .pair .eq (.ldr 0) (.wide 23 []), .sel (.ldr 11) (.ldr 9) (.wide 266 []), .sel (.ldr 10) (.ldr 7) (.ldr 12), .pair .eq (.ldr 0) (.wide 22 []), .pair .eq (.ldr 1) (.wide 0 []), .sel (.ldr 15) (.wide 266 []) (.wide 1 []), .pair .eq (.ldr 3) (.wide 0 []), .sel (.ldr 17) (.ldr 13) (.wide 266 []), .sel (.ldr 14) (.ldr 16) (.ldr 18)]
def source19844 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 1) (.imm 2), .sel (.ref 5) (.imm 2) (.imm 306), .sel (.ref 4) (.imm 266) (.ref 6), .pair .eq (.ref 2) (.imm 2), .sel (.ref 8) (.imm 3) (.imm 266), .pair .eq (.ref 0) (.imm 21), .pair .eq (.ref 0) (.imm 23), .sel (.ref 11) (.ref 9) (.imm 266), .sel (.ref 10) (.ref 7) (.ref 12), .pair .eq (.ref 0) (.imm 22), .pair .eq (.ref 1) (.imm 0), .sel (.ref 15) (.imm 266) (.imm 1), .pair .eq (.ref 3) (.imm 0), .sel (.ref 17) (.ref 13) (.imm 266), .sel (.ref 14) (.ref 16) (.ref 18)]
def machineProc19844 : Proc Load := ⟨4, native19844, (.ldr 19), 176⟩
def vmProc19844 : Proc Arg := ⟨4, source19844, (.ref 19), 176⟩
theorem checked19844 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native19844 (.ldr 19) =
      (vm calls (.ref 19) source19844 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native19844 (.ldr 19)
    source19844 (.ref 19) rfl rfl
#print axioms checked19844

def native20236 : List (Row Load) := [.call 39808 [(.ldr 0)], .call 39808 [(.ldr 1)], .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 65535 []), .pair .gt (.ldr 7) (.ldr 5), .pair .eq (.ldr 2) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 8) (.wide 2 []) (.wide 1 []), .sel (.ldr 10) (.ldr 11) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 13) (.wide 2 []) (.wide 0 []), .sel (.ldr 9) (.ldr 12) (.ldr 14)]
def source20236 : List (Row Arg) := [.call 39808 [(.ref 0)], .call 39808 [(.ref 1)], .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 6) (.imm 65535), .pair .gt (.ref 7) (.ref 5), .pair .eq (.ref 2) (.imm 1), .pair .eq (.ref 3) (.imm 1), .sel (.ref 8) (.imm 2) (.imm 1), .sel (.ref 10) (.ref 11) (.imm 1), .pair .eq (.ref 3) (.imm 1), .sel (.ref 13) (.imm 2) (.imm 0), .sel (.ref 9) (.ref 12) (.ref 14)]
def machineProc20236 : Proc Load := ⟨2, native20236, (.ldr 15), 144⟩
def vmProc20236 : Proc Arg := ⟨2, source20236, (.ref 15), 144⟩
theorem checked20236 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native20236 (.ldr 15) =
      (vm calls (.ref 15) source20236 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native20236 (.ldr 15)
    source20236 (.ref 15) rfl rfl
#print axioms checked20236

def native20540 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 0 []), .pair .ge (.ldr 0) (.ldr 2), .pair .ge (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 0) (.wide 31 []), .pair .ushr (.ldr 1) (.ldr 6), .pair .bit_and (.ldr 7) (.wide 1 []), .sel (.ldr 5) (.wide 0 []) (.ldr 8), .sel (.ldr 4) (.wide 0 []) (.ldr 9), .sel (.ldr 3) (.wide 0 []) (.ldr 10)]
def source20540 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 0), .pair .ge (.ref 0) (.ref 2), .pair .ge (.ref 0) (.imm 32), .pair .bit_and (.ref 0) (.imm 31), .pair .ushr (.ref 1) (.ref 6), .pair .bit_and (.ref 7) (.imm 1), .sel (.ref 5) (.imm 0) (.ref 8), .sel (.ref 4) (.imm 0) (.ref 9), .sel (.ref 3) (.imm 0) (.ref 10)]
def machineProc20540 : Proc Load := ⟨3, native20540, (.ldr 11), 112⟩
def vmProc20540 : Proc Arg := ⟨3, source20540, (.ref 11), 112⟩
theorem checked20540 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native20540 (.ldr 11) =
      (vm calls (.ref 11) source20540 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native20540 (.ldr 11)
    source20540 (.ref 11) rfl rfl
#print axioms checked20540

def native20756 : List (Row Load) := [.call 62808 [(.ldr 0)], .pair .bit_and (.ldr 3) (.wide 1 []), .pair .eq (.ldr 1) (.wide 39 []), .pair .eq (.ldr 1) (.wide 57 []), .pair .eq (.ldr 1) (.wide 60 []), .sel (.ldr 8) (.wide 22 []) (.ldr 1), .sel (.ldr 7) (.wide 7 []) (.ldr 9), .sel (.ldr 6) (.wide 8 []) (.ldr 10), .call 63032 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .call 63032 [(.wide 204 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .call 63032 [(.wide 400 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .call 63032 [(.wide 401 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .call 63032 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .pair .eq (.ldr 4) (.wide 6 []), .call 63904 [(.wide 204 []), (.wide 19 []), (.wide 0 []), (.ldr 13)], .pair .ne (.ldr 4) (.wide 3 []), .call 63904 [(.wide 405 []), (.wide 20 []), (.wide 1 []), (.ldr 16)], .pair .lt (.ldr 11) (.wide 1 []), .call 63904 [(.wide 400 []), (.wide 24 []), (.wide 1 []), (.ldr 14)], .pair .gt (.ldr 11) (.wide 31 []), .call 63904 [(.wide 400 []), (.wide 24 []), (.wide 1 []), (.ldr 14)], .pair .eq (.ldr 11) (.wide 2 []), .call 63904 [(.wide 202 []), (.wide 21 []), (.wide 0 []), (.ldr 13)], .pair .le (.ldr 11) (.wide 5 []), .call 63904 [(.wide 200 []), (.wide 21 []), (.wide 1 []), (.ldr 12)], .pair .ge (.ldr 11) (.wide 27 []), .call 63904 [(.wide 200 []), (.wide 21 []), (.wide 1 []), (.ldr 12)], .pair .eq (.ldr 2) (.wide 1 []), .call 63904 [(.wide 200 []), (.wide 22 []), (.wide 1 []), (.ldr 12)], .call 63904 [(.wide 401 []), (.wide 23 []), (.wide 1 []), (.ldr 15)], .sel (.ldr 31) (.ldr 32) (.ldr 33), .sel (.ldr 29) (.ldr 30) (.ldr 34), .sel (.ldr 27) (.ldr 28) (.ldr 35), .sel (.ldr 25) (.ldr 26) (.ldr 36), .sel (.ldr 23) (.ldr 24) (.ldr 37), .sel (.ldr 21) (.ldr 22) (.ldr 38), .sel (.ldr 19) (.ldr 20) (.ldr 39), .sel (.ldr 17) (.ldr 18) (.ldr 40)]
def source20756 : List (Row Arg) := [.call 62808 [(.ref 0)], .pair .bit_and (.ref 3) (.imm 1), .pair .eq (.ref 1) (.imm 39), .pair .eq (.ref 1) (.imm 57), .pair .eq (.ref 1) (.imm 60), .sel (.ref 8) (.imm 22) (.ref 1), .sel (.ref 7) (.imm 7) (.ref 9), .sel (.ref 6) (.imm 8) (.ref 10), .call 63032 [(.imm 200), (.imm 1), (.imm 1), (.ref 5)], .call 63032 [(.imm 204), (.imm 1), (.imm 1), (.ref 5)], .call 63032 [(.imm 400), (.imm 1), (.imm 1), (.ref 5)], .call 63032 [(.imm 401), (.imm 1), (.imm 1), (.ref 5)], .call 63032 [(.imm 405), (.imm 1), (.imm 1), (.ref 5)], .pair .eq (.ref 4) (.imm 6), .call 63904 [(.imm 204), (.imm 19), (.imm 0), (.ref 13)], .pair .ne (.ref 4) (.imm 3), .call 63904 [(.imm 405), (.imm 20), (.imm 1), (.ref 16)], .pair .lt (.ref 11) (.imm 1), .call 63904 [(.imm 400), (.imm 24), (.imm 1), (.ref 14)], .pair .gt (.ref 11) (.imm 31), .call 63904 [(.imm 400), (.imm 24), (.imm 1), (.ref 14)], .pair .eq (.ref 11) (.imm 2), .call 63904 [(.imm 202), (.imm 21), (.imm 0), (.ref 13)], .pair .le (.ref 11) (.imm 5), .call 63904 [(.imm 200), (.imm 21), (.imm 1), (.ref 12)], .pair .ge (.ref 11) (.imm 27), .call 63904 [(.imm 200), (.imm 21), (.imm 1), (.ref 12)], .pair .eq (.ref 2) (.imm 1), .call 63904 [(.imm 200), (.imm 22), (.imm 1), (.ref 12)], .call 63904 [(.imm 401), (.imm 23), (.imm 1), (.ref 15)], .sel (.ref 31) (.ref 32) (.ref 33), .sel (.ref 29) (.ref 30) (.ref 34), .sel (.ref 27) (.ref 28) (.ref 35), .sel (.ref 25) (.ref 26) (.ref 36), .sel (.ref 23) (.ref 24) (.ref 37), .sel (.ref 21) (.ref 22) (.ref 38), .sel (.ref 19) (.ref 20) (.ref 39), .sel (.ref 17) (.ref 18) (.ref 40)]
def machineProc20756 : Proc Load := ⟨4, native20756, (.ldr 41), 352⟩
def vmProc20756 : Proc Arg := ⟨4, source20756, (.ref 41), 352⟩
theorem checked20756 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 352 native20756 (.ldr 41) =
      (vm calls (.ref 41) source20756 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 352 native20756 (.ldr 41)
    source20756 (.ref 41) rfl rfl
#print axioms checked20756

def native21704 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 57 []), .pair .bit_and (.ldr 3) (.wide 1 []), .pair .eq (.ldr 4) (.wide 0 []), .pair .eq (.ldr 2) (.wide 0 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 1) (.wide 2 []), .sel (.ldr 9) (.wide 1 []) (.ldr 10), .pair .ushr (.ldr 0) (.wide 24 []), .pair .bit_and (.ldr 12) (.wide 65535 []), .pair .eq (.ldr 13) (.ldr 1), .sel (.ldr 14) (.wide 1 []) (.wide 0 []), .sel (.ldr 11) (.ldr 15) (.wide 0 []), .sel (.ldr 8) (.ldr 16) (.wide 0 []), .sel (.ldr 5) (.ldr 7) (.ldr 17)]
def source21704 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 57), .pair .bit_and (.ref 3) (.imm 1), .pair .eq (.ref 4) (.imm 0), .pair .eq (.ref 2) (.imm 0), .sel (.ref 6) (.imm 1) (.imm 0), .pair .eq (.ref 2) (.imm 1), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 1) (.imm 2), .sel (.ref 9) (.imm 1) (.ref 10), .pair .ushr (.ref 0) (.imm 24), .pair .bit_and (.ref 12) (.imm 65535), .pair .eq (.ref 13) (.ref 1), .sel (.ref 14) (.imm 1) (.imm 0), .sel (.ref 11) (.ref 15) (.imm 0), .sel (.ref 8) (.ref 16) (.imm 0), .sel (.ref 5) (.ref 7) (.ref 17)]
def machineProc21704 : Proc Load := ⟨3, native21704, (.ldr 18), 160⟩
def vmProc21704 : Proc Arg := ⟨3, source21704, (.ref 18), 160⟩
theorem checked21704 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native21704 (.ldr 18) =
      (vm calls (.ref 18) source21704 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native21704 (.ldr 18)
    source21704 (.ref 18) rfl rfl
#print axioms checked21704

def native22068 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 5) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 32 []), .pair .bit_and (.ldr 7) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 9) (.wide 65535 [⟨1, 65535⟩]), .call 35220 [(.ldr 4)], .pair .wadd (.ldr 10) (.ldr 11), .call 11020 [(.ldr 4), (.ldr 6), (.ldr 8)], .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 13) (.ldr 14), .pair .wadd (.ldr 12) (.ldr 15), .pair .bit_and (.ldr 16) (.wide 65535 [⟨1, 65535⟩])]
def source22068 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 3) (.imm 4294967295), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 5) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 32), .pair .bit_and (.ref 7) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 9) (.imm 4294967295), .call 35220 [(.ref 4)], .pair .wadd (.ref 10) (.ref 11), .call 11020 [(.ref 4), (.ref 6), (.ref 8)], .pair .bit_and (.ref 2) (.imm 4294967295), .pair .wadd (.ref 13) (.ref 14), .pair .wadd (.ref 12) (.ref 15), .pair .bit_and (.ref 16) (.imm 4294967295)]
def machineProc22068 : Proc Load := ⟨3, native22068, (.ldr 17), 160⟩
def vmProc22068 : Proc Arg := ⟨3, source22068, (.ref 17), 160⟩
theorem checked22068 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native22068 (.ldr 17) =
      (vm calls (.ref 17) source22068 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native22068 (.ldr 17)
    source22068 (.ref 17) rfl rfl
#print axioms checked22068

def native22376 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 8 []), .pair .lt (.ldr 0) (.wide 16 []), .sel (.ldr 2) (.wide 12832 [⟨1, 12336⟩, ⟨2, 20256⟩, ⟨3, 3403⟩]) (.wide 10 []), .sel (.ldr 1) (.wide 21576 [⟨1, 20564⟩, ⟨2, 12591⟩, ⟨3, 12590⟩]) (.ldr 3), .pair .bit_and (.ldr 0) (.wide 7 []), .pair .shl (.ldr 5) (.wide 3 []), .pair .ushr (.ldr 4) (.ldr 6), .pair .bit_and (.ldr 7) (.wide 255 [])]
def source22376 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 8), .pair .lt (.ref 0) (.imm 16), .sel (.ref 2) (.imm 957946345412375072) (.imm 10), .sel (.ref 1) (.imm 3543824036068086856) (.ref 3), .pair .bit_and (.ref 0) (.imm 7), .pair .shl (.ref 5) (.imm 3), .pair .ushr (.ref 4) (.ref 6), .pair .bit_and (.ref 7) (.imm 255)]
def machineProc22376 : Proc Load := ⟨1, native22376, (.ldr 8), 80⟩
def vmProc22376 : Proc Arg := ⟨1, source22376, (.ref 8), 80⟩
theorem checked22376 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native22376 (.ldr 8) =
      (vm calls (.ref 8) source22376 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native22376 (.ldr 8)
    source22376 (.ref 8) rfl rfl
#print axioms checked22376

def native22580 : List (Row Load) := [.pair .wsub (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 3) (.wide 0 []), .pair .lt (.ldr 3) (.wide 65535 []), .sel (.ldr 5) (.wide 1 []) (.wide 2 []), .sel (.ldr 4) (.wide 0 []) (.ldr 6)]
def source22580 : List (Row Arg) := [.pair .wsub (.ref 0) (.ref 1), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .eq (.ref 3) (.imm 0), .pair .lt (.ref 3) (.imm 65535), .sel (.ref 5) (.imm 1) (.imm 2), .sel (.ref 4) (.imm 0) (.ref 6)]
def machineProc22580 : Proc Load := ⟨2, native22580, (.ldr 7), 80⟩
def vmProc22580 : Proc Arg := ⟨2, source22580, (.ref 7), 80⟩
theorem checked22580 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native22580 (.ldr 7) =
      (vm calls (.ref 7) source22580 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native22580 (.ldr 7)
    source22580 (.ref 7) rfl rfl
#print axioms checked22580

def native22736 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65280⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 5) (.wide 255 []), .pair .shl (.ldr 7) (.wide 16 []), .pair .bit_or (.ldr 6) (.ldr 8), .pair .bit_and (.ldr 2) (.wide 65535 []), .pair .bit_and (.ldr 9) (.wide 65535 [⟨1, 255⟩, ⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 10) (.wide 65535 []), .pair .shl (.ldr 12) (.wide 24 []), .pair .bit_or (.ldr 11) (.ldr 13), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .bit_and (.ldr 14) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩, ⟨3, 65280⟩]), .pair .bit_and (.ldr 15) (.wide 65535 []), .pair .shl (.ldr 17) (.wide 40 []), .pair .bit_or (.ldr 16) (.ldr 18), .pair .bit_and (.ldr 19) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65279⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 21) (.wide 56 []), .pair .bit_or (.ldr 20) (.ldr 22)]
def source22736 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .bit_and (.ref 1) (.imm 255), .pair .bit_and (.ref 4) (.imm 18446744073692839935), .pair .bit_and (.ref 5) (.imm 255), .pair .shl (.ref 7) (.imm 16), .pair .bit_or (.ref 6) (.ref 8), .pair .bit_and (.ref 2) (.imm 65535), .pair .bit_and (.ref 9) (.imm 18446742974214701055), .pair .bit_and (.ref 10) (.imm 65535), .pair .shl (.ref 12) (.imm 24), .pair .bit_or (.ref 11) (.ref 13), .pair .bit_and (.ref 3) (.imm 65535), .pair .bit_and (.ref 14) (.imm 18374687579183251455), .pair .bit_and (.ref 15) (.imm 65535), .pair .shl (.ref 17) (.imm 40), .pair .bit_or (.ref 16) (.ref 18), .pair .bit_and (.ref 19) (.imm 18374686479671623679), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 21) (.imm 56), .pair .bit_or (.ref 20) (.ref 22)]
def machineProc22736 : Proc Load := ⟨4, native22736, (.ldr 23), 208⟩
def vmProc22736 : Proc Arg := ⟨4, source22736, (.ref 23), 208⟩
theorem checked22736 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native22736 (.ldr 23) =
      (vm calls (.ref 23) source22736 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native22736 (.ldr 23)
    source22736 (.ref 23) rfl rfl
#print axioms checked22736

def native23144 : List (Row Load) := [.pair .bit_xor (.ldr 0) (.ldr 1)]
def source23144 : List (Row Arg) := [.pair .bit_xor (.ref 0) (.ref 1)]
def machineProc23144 : Proc Load := ⟨2, native23144, (.ldr 2), 32⟩
def vmProc23144 : Proc Arg := ⟨2, source23144, (.ref 2), 32⟩
theorem checked23144 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native23144 (.ldr 2) =
      (vm calls (.ref 2) source23144 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native23144 (.ldr 2)
    source23144 (.ref 2) rfl rfl
#print axioms checked23144

def native23192 : List (Row Load) := [.pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 4) (.wide 2 []) (.wide 0 []), .pair .le (.ldr 0) (.wide 31 []), .pair .eq (.ldr 0) (.wide 39 []), .pair .eq (.ldr 0) (.wide 57 []), .sel (.ldr 8) (.wide 57 []) (.wide 0 []), .sel (.ldr 7) (.wide 39 []) (.ldr 9), .sel (.ldr 6) (.ldr 0) (.ldr 10), .call 14464 [(.ldr 11)], .call 22736 [(.ldr 2), (.wide 9 []), (.ldr 1), (.wide 0 [])], .pair .bit_or (.ldr 5) (.wide 4 []), .call 33592 [(.ldr 12), (.ldr 13), (.ldr 14)], .pair .bit_and (.ldr 15) (.wide 65535 [])]
def source23192 : List (Row Arg) := [.pair .eq (.ref 3) (.imm 1), .sel (.ref 4) (.imm 2) (.imm 0), .pair .le (.ref 0) (.imm 31), .pair .eq (.ref 0) (.imm 39), .pair .eq (.ref 0) (.imm 57), .sel (.ref 8) (.imm 57) (.imm 0), .sel (.ref 7) (.imm 39) (.ref 9), .sel (.ref 6) (.ref 0) (.ref 10), .call 14464 [(.ref 11)], .call 22736 [(.ref 2), (.imm 9), (.ref 1), (.imm 0)], .pair .bit_or (.ref 5) (.imm 4), .call 33592 [(.ref 12), (.ref 13), (.ref 14)], .pair .bit_and (.ref 15) (.imm 65535)]
def machineProc23192 : Proc Load := ⟨4, native23192, (.ldr 16), 144⟩
def vmProc23192 : Proc Arg := ⟨4, source23192, (.ref 16), 144⟩
theorem checked23192 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native23192 (.ldr 16) =
      (vm calls (.ref 16) source23192 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native23192 (.ldr 16)
    source23192 (.ref 16) rfl rfl
#print axioms checked23192

def native23508 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .shl (.ldr 1) (.wide 1 []), .pair .gt (.ldr 0) (.ldr 3), .sel (.ldr 4) (.wide 1 []) (.wide 0 []), .sel (.ldr 2) (.wide 0 []) (.ldr 5)]
def source23508 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .shl (.ref 1) (.imm 1), .pair .gt (.ref 0) (.ref 3), .sel (.ref 4) (.imm 1) (.imm 0), .sel (.ref 2) (.imm 0) (.ref 5)]
def machineProc23508 : Proc Load := ⟨2, native23508, (.ldr 6), 64⟩
def vmProc23508 : Proc Arg := ⟨2, source23508, (.ref 6), 64⟩
theorem checked23508 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native23508 (.ldr 6) =
      (vm calls (.ref 6) source23508 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native23508 (.ldr 6)
    source23508 (.ref 6) rfl rfl
#print axioms checked23508

def native23644 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 0 [⟨1, 1⟩]), .pair .lt (.ldr 0) (.wide 4096 [⟨1, 1⟩]), .pair .gt (.ldr 1) (.wide 0 []), .pair .le (.ldr 2) (.wide 0 [⟨1, 256⟩]), .pair .wsub (.ldr 0) (.wide 0 [⟨1, 1⟩]), .pair .wmul (.ldr 7) (.wide 4096 []), .pair .wsub (.ldr 2) (.ldr 8), .pair .le (.ldr 1) (.ldr 9), .pair .wsub (.ldr 0) (.wide 0 [⟨1, 1⟩]), .pair .wmul (.ldr 11) (.wide 4096 []), .sel (.ldr 10) (.ldr 12) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .sel (.ldr 6) (.ldr 13) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .sel (.ldr 5) (.ldr 14) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .sel (.ldr 4) (.ldr 15) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .sel (.ldr 3) (.ldr 16) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩])]
def source23644 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 65536), .pair .lt (.ref 0) (.imm 69632), .pair .gt (.ref 1) (.imm 0), .pair .le (.ref 2) (.imm 16777216), .pair .wsub (.ref 0) (.imm 65536), .pair .wmul (.ref 7) (.imm 4096), .pair .wsub (.ref 2) (.ref 8), .pair .le (.ref 1) (.ref 9), .pair .wsub (.ref 0) (.imm 65536), .pair .wmul (.ref 11) (.imm 4096), .sel (.ref 10) (.ref 12) (.imm 18446744073709551615), .sel (.ref 6) (.ref 13) (.imm 18446744073709551615), .sel (.ref 5) (.ref 14) (.imm 18446744073709551615), .sel (.ref 4) (.ref 15) (.imm 18446744073709551615), .sel (.ref 3) (.ref 16) (.imm 18446744073709551615)]
def machineProc23644 : Proc Load := ⟨3, native23644, (.ldr 17), 160⟩
def vmProc23644 : Proc Arg := ⟨3, source23644, (.ref 17), 160⟩
theorem checked23644 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native23644 (.ldr 17) =
      (vm calls (.ref 17) source23644 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native23644 (.ldr 17)
    source23644 (.ref 17) rfl rfl
#print axioms checked23644

def native24060 : List (Row Load) := [.pair .ushr (.ldr 1) (.wide 48 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .eq (.ldr 7) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 16 []), .pair .bit_and (.ldr 9) (.wide 1 []), .pair .eq (.ldr 10) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 33 []), .pair .bit_and (.ldr 12) (.wide 1 []), .pair .eq (.ldr 13) (.wide 1 []), .sel (.ldr 11) (.ldr 14) (.wide 0 []), .sel (.ldr 8) (.ldr 15) (.wide 0 []), .pair .eq (.ldr 3) (.wide 0 []), .pair .ge (.ldr 3) (.wide 128 []), .sel (.ldr 17) (.wide 1 []) (.ldr 18), .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .gt (.ldr 20) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 32 []), .pair .ge (.ldr 22) (.ldr 2), .sel (.ldr 19) (.ldr 23) (.wide 0 []), .sel (.ldr 21) (.ldr 24) (.wide 0 []), .pair .wsub (.wide 0 []) (.ldr 5), .pair .bit_and (.ldr 5) (.ldr 26), .sel (.ldr 25) (.ldr 27) (.wide 0 []), .sel (.ldr 16) (.ldr 28) (.wide 0 [])]
def source24060 : List (Row Arg) := [.pair .ushr (.ref 1) (.imm 48), .pair .bit_and (.ref 4) (.imm 65535), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 6) (.imm 1), .pair .eq (.ref 7) (.imm 1), .pair .ushr (.ref 1) (.imm 16), .pair .bit_and (.ref 9) (.imm 1), .pair .eq (.ref 10) (.imm 1), .pair .ushr (.ref 1) (.imm 33), .pair .bit_and (.ref 12) (.imm 1), .pair .eq (.ref 13) (.imm 1), .sel (.ref 11) (.ref 14) (.imm 0), .sel (.ref 8) (.ref 15) (.imm 0), .pair .eq (.ref 3) (.imm 0), .pair .ge (.ref 3) (.imm 128), .sel (.ref 17) (.imm 1) (.ref 18), .pair .bit_and (.ref 0) (.imm 4294967295), .pair .gt (.ref 20) (.imm 0), .pair .ushr (.ref 0) (.imm 32), .pair .ge (.ref 22) (.ref 2), .sel (.ref 19) (.ref 23) (.imm 0), .sel (.ref 21) (.ref 24) (.imm 0), .pair .wsub (.imm 0) (.ref 5), .pair .bit_and (.ref 5) (.ref 26), .sel (.ref 25) (.ref 27) (.imm 0), .sel (.ref 16) (.ref 28) (.imm 0)]
def machineProc24060 : Proc Load := ⟨4, native24060, (.ldr 29), 256⟩
def vmProc24060 : Proc Arg := ⟨4, source24060, (.ref 29), 256⟩
theorem checked24060 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 256 native24060 (.ldr 29) =
      (vm calls (.ref 29) source24060 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 256 native24060 (.ldr 29)
    source24060 (.ref 29) rfl rfl
#print axioms checked24060

def native24604 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 64 []), .pair .eq (.ldr 0) (.wide 21 []), .pair .eq (.ldr 1) (.wide 128 []), .sel (.ldr 4) (.wide 1 []) (.wide 2 []), .sel (.ldr 3) (.ldr 5) (.wide 2 []), .sel (.ldr 2) (.wide 3 []) (.ldr 6)]
def source24604 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 64), .pair .eq (.ref 0) (.imm 21), .pair .eq (.ref 1) (.imm 128), .sel (.ref 4) (.imm 1) (.imm 2), .sel (.ref 3) (.ref 5) (.imm 2), .sel (.ref 2) (.imm 3) (.ref 6)]
def machineProc24604 : Proc Load := ⟨2, native24604, (.ldr 7), 80⟩
def vmProc24604 : Proc Arg := ⟨2, source24604, (.ref 7), 80⟩
theorem checked24604 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native24604 (.ldr 7) =
      (vm calls (.ref 7) source24604 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native24604 (.ldr 7)
    source24604 (.ref 7) rfl rfl
#print axioms checked24604

def native24768 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 24 []), .pair .bit_and (.ldr 8) (.wide 65535 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .eq (.ldr 9) (.wide 65535 []), .pair .bit_and (.ldr 2) (.wide 65535 []), .pair .eq (.ldr 9) (.ldr 12), .sel (.ldr 11) (.wide 1 []) (.ldr 13), .pair .bit_and (.ldr 5) (.ldr 10), .pair .eq (.ldr 15) (.ldr 10), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .eq (.ldr 7) (.ldr 17), .sel (.ldr 16) (.wide 1 []) (.wide 0 []), .sel (.ldr 14) (.ldr 19) (.wide 0 []), .sel (.ldr 18) (.ldr 20) (.wide 0 [])]
def source24768 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 6) (.imm 255), .pair .ushr (.ref 0) (.imm 24), .pair .bit_and (.ref 8) (.imm 65535), .pair .bit_and (.ref 3) (.imm 65535), .pair .eq (.ref 9) (.imm 65535), .pair .bit_and (.ref 2) (.imm 65535), .pair .eq (.ref 9) (.ref 12), .sel (.ref 11) (.imm 1) (.ref 13), .pair .bit_and (.ref 5) (.ref 10), .pair .eq (.ref 15) (.ref 10), .pair .bit_and (.ref 1) (.imm 255), .pair .eq (.ref 7) (.ref 17), .sel (.ref 16) (.imm 1) (.imm 0), .sel (.ref 14) (.ref 19) (.imm 0), .sel (.ref 18) (.ref 20) (.imm 0)]
def machineProc24768 : Proc Load := ⟨4, native24768, (.ldr 21), 192⟩
def vmProc24768 : Proc Arg := ⟨4, source24768, (.ref 21), 192⟩
theorem checked24768 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native24768 (.ldr 21) =
      (vm calls (.ref 21) source24768 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native24768 (.ldr 21)
    source24768 (.ref 21) rfl rfl
#print axioms checked24768

def native25144 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 17 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 18 []), .pair .bit_and (.ldr 10) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 26 []), .pair .bit_and (.ldr 12) (.wide 1 []), .pair .ge (.ldr 5) (.wide 1 []), .pair .le (.ldr 5) (.wide 64 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 15) (.ldr 16) (.wide 0 []), .sel (.ldr 14) (.ldr 17) (.wide 0 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 16384 []), .sel (.ldr 19) (.ldr 20) (.wide 0 []), .call 11204 [(.ldr 2), (.ldr 9), (.ldr 3)], .pair .eq (.ldr 22) (.wide 1 []), .pair .eq (.ldr 13) (.wide 1 []), .pair .eq (.ldr 9) (.wide 1 []), .pair .lt (.ldr 11) (.wide 64 []), .sel (.ldr 25) (.wide 1 []) (.ldr 26), .sel (.ldr 24) (.ldr 27) (.wide 0 []), .pair .eq (.ldr 9) (.wide 1 []), .sel (.ldr 29) (.wide 200 []) (.wide 201 []), .sel (.ldr 28) (.ldr 30) (.wide 507 []), .sel (.ldr 23) (.ldr 31) (.wide 409 []), .sel (.ldr 21) (.ldr 32) (.wide 413 []), .sel (.ldr 18) (.ldr 33) (.wide 400 [])]
def source25144 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 0) (.imm 17), .pair .bit_and (.ref 8) (.imm 1), .pair .ushr (.ref 0) (.imm 18), .pair .bit_and (.ref 10) (.imm 255), .pair .ushr (.ref 0) (.imm 26), .pair .bit_and (.ref 12) (.imm 1), .pair .ge (.ref 5) (.imm 1), .pair .le (.ref 5) (.imm 64), .pair .eq (.ref 7) (.imm 1), .sel (.ref 15) (.ref 16) (.imm 0), .sel (.ref 14) (.ref 17) (.imm 0), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 16384), .sel (.ref 19) (.ref 20) (.imm 0), .call 11204 [(.ref 2), (.ref 9), (.ref 3)], .pair .eq (.ref 22) (.imm 1), .pair .eq (.ref 13) (.imm 1), .pair .eq (.ref 9) (.imm 1), .pair .lt (.ref 11) (.imm 64), .sel (.ref 25) (.imm 1) (.ref 26), .sel (.ref 24) (.ref 27) (.imm 0), .pair .eq (.ref 9) (.imm 1), .sel (.ref 29) (.imm 200) (.imm 201), .sel (.ref 28) (.ref 30) (.imm 507), .sel (.ref 23) (.ref 31) (.imm 409), .sel (.ref 21) (.ref 32) (.imm 413), .sel (.ref 18) (.ref 33) (.imm 400)]
def machineProc25144 : Proc Load := ⟨4, native25144, (.ldr 34), 288⟩
def vmProc25144 : Proc Arg := ⟨4, source25144, (.ref 34), 288⟩
theorem checked25144 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 288 native25144 (.ldr 34) =
      (vm calls (.ref 34) source25144 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 288 native25144 (.ldr 34)
    source25144 (.ref 34) rfl rfl
#print axioms checked25144

def native25808 : List (Row Load) := [.call 39560 [(.ldr 0)], .call 39560 [(.ldr 1)], .pair .ge (.ldr 2) (.ldr 3), .sel (.ldr 4) (.ldr 0) (.ldr 1), .pair .eq (.ldr 5) (.wide 7 []), .sel (.ldr 6) (.wide 2 []) (.ldr 5)]
def source25808 : List (Row Arg) := [.call 39560 [(.ref 0)], .call 39560 [(.ref 1)], .pair .ge (.ref 2) (.ref 3), .sel (.ref 4) (.ref 0) (.ref 1), .pair .eq (.ref 5) (.imm 7), .sel (.ref 6) (.imm 2) (.ref 5)]
def machineProc25808 : Proc Load := ⟨2, native25808, (.ldr 7), 80⟩
def vmProc25808 : Proc Arg := ⟨2, source25808, (.ref 7), 80⟩
theorem checked25808 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native25808 (.ldr 7) =
      (vm calls (.ref 7) source25808 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native25808 (.ldr 7)
    source25808 (.ref 7) rfl rfl
#print axioms checked25808

def native25960 : List (Row Load) := [.pair .bit_xor (.ldr 1) (.ldr 2), .pair .wmul (.ldr 3) (.wide 435 [⟨2, 256⟩]), .pair .bit_xor (.ldr 4) (.wide 8997 [⟨1, 33826⟩, ⟨2, 40164⟩, ⟨3, 52210⟩]), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.ldr 2), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .wadd (.ldr 1) (.ldr 2), .pair .eq (.ldr 0) (.wide 2 []), .pair .wadd (.ldr 2) (.wide 1 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .bit_and (.ldr 5) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 32767⟩]), .pair .eq (.ldr 0) (.wide 4 []), .pair .wmul (.ldr 1) (.ldr 2), .pair .eq (.ldr 0) (.wide 5 []), .pair .lt (.ldr 1) (.wide 0 []), .pair .gt (.ldr 1) (.ldr 2), .sel (.ldr 19) (.ldr 2) (.ldr 1), .sel (.ldr 18) (.wide 0 []) (.ldr 20), .pair .eq (.ldr 0) (.wide 6 []), .pair .gt (.ldr 1) (.ldr 2), .sel (.ldr 23) (.ldr 1) (.ldr 2), .pair .eq (.ldr 0) (.wide 7 []), .pair .wsub (.ldr 2) (.ldr 1), .sel (.ldr 8) (.ldr 26) (.ldr 2), .sel (.ldr 25) (.ldr 27) (.ldr 2), .sel (.ldr 22) (.ldr 24) (.ldr 28), .sel (.ldr 17) (.ldr 21) (.ldr 29), .sel (.ldr 15) (.ldr 16) (.ldr 30), .sel (.ldr 13) (.ldr 14) (.ldr 31), .sel (.ldr 11) (.ldr 12) (.ldr 32), .sel (.ldr 9) (.ldr 10) (.ldr 33)]
def source25960 : List (Row Arg) := [.pair .bit_xor (.ref 1) (.ref 2), .pair .wmul (.ref 3) (.imm 1099511628211), .pair .bit_xor (.ref 4) (.imm 14695981039346656037), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.ref 2), .sel (.ref 6) (.ref 7) (.imm 0), .pair .eq (.ref 0) (.imm 1), .pair .wadd (.ref 1) (.ref 2), .pair .eq (.ref 0) (.imm 2), .pair .wadd (.ref 2) (.imm 1), .pair .eq (.ref 0) (.imm 3), .pair .bit_and (.ref 5) (.imm 9223372036854775807), .pair .eq (.ref 0) (.imm 4), .pair .wmul (.ref 1) (.ref 2), .pair .eq (.ref 0) (.imm 5), .pair .lt (.ref 1) (.imm 0), .pair .gt (.ref 1) (.ref 2), .sel (.ref 19) (.ref 2) (.ref 1), .sel (.ref 18) (.imm 0) (.ref 20), .pair .eq (.ref 0) (.imm 6), .pair .gt (.ref 1) (.ref 2), .sel (.ref 23) (.ref 1) (.ref 2), .pair .eq (.ref 0) (.imm 7), .pair .wsub (.ref 2) (.ref 1), .sel (.ref 8) (.ref 26) (.ref 2), .sel (.ref 25) (.ref 27) (.ref 2), .sel (.ref 22) (.ref 24) (.ref 28), .sel (.ref 17) (.ref 21) (.ref 29), .sel (.ref 15) (.ref 16) (.ref 30), .sel (.ref 13) (.ref 14) (.ref 31), .sel (.ref 11) (.ref 12) (.ref 32), .sel (.ref 9) (.ref 10) (.ref 33)]
def machineProc25960 : Proc Load := ⟨3, native25960, (.ldr 34), 288⟩
def vmProc25960 : Proc Arg := ⟨3, source25960, (.ref 34), 288⟩
theorem checked25960 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 288 native25960 (.ldr 34) =
      (vm calls (.ref 34) source25960 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 288 native25960 (.ldr 34)
    source25960 (.ref 34) rfl rfl
#print axioms checked25960

def native26680 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 8) (.wide 65535 []), .pair .ushr (.ldr 1) (.wide 32 []), .pair .ushr (.ldr 2) (.wide 32 []), .pair .bit_and (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 7) (.wide 22 []), .pair .eq (.ldr 13) (.wide 16 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .bit_or (.ldr 9) (.ldr 15), .pair .eq (.ldr 16) (.wide 0 []), .pair .wadd (.ldr 2) (.wide 65535 []), .call 49168 [(.ldr 1), (.ldr 18)], .sel (.ldr 17) (.ldr 19) (.wide 0 []), .sel (.ldr 14) (.ldr 20) (.wide 0 []), .pair .eq (.ldr 21) (.wide 1 []), .call 22580 [(.ldr 1), (.ldr 2)], .sel (.ldr 22) (.wide 1 []) (.ldr 23), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 25) (.wide 65535 []), .call 35340 [(.ldr 10), (.ldr 12), (.ldr 11), (.ldr 26)], .pair .bit_and (.ldr 7) (.wide 1 []), .pair .shl (.ldr 28) (.wide 8 []), .pair .bit_or (.ldr 5) (.ldr 29), .pair .shl (.ldr 9) (.wide 16 []), .pair .bit_or (.ldr 30) (.ldr 31), .pair .ushr (.ldr 3) (.wide 32 []), .pair .bit_and (.ldr 33) (.wide 1 []), .call 49168 [(.ldr 10), (.ldr 11)], .pair .shl (.ldr 35) (.wide 1 []), .pair .bit_or (.ldr 34) (.ldr 36), .pair .ushr (.ldr 7) (.wide 2 []), .pair .bit_and (.ldr 38) (.wide 1 []), .pair .eq (.ldr 39) (.wide 1 []), .pair .bit_and (.ldr 7) (.wide 23 []), .pair .eq (.ldr 41) (.wide 2 []), .sel (.ldr 42) (.wide 513 [⟨1, 1⟩]) (.wide 256 []), .sel (.ldr 40) (.wide 0 []) (.ldr 43), .pair .eq (.ldr 13) (.wide 16 []), .call 44752 [(.ldr 32), (.ldr 24), (.ldr 27), (.ldr 37)], .pair .wadd (.ldr 1) (.wide 1 []), .call 49168 [(.ldr 47), (.ldr 2)], .call 6176 [(.ldr 5), (.ldr 7), (.ldr 24), (.ldr 48)], .sel (.ldr 45) (.ldr 46) (.ldr 49), .pair .eq (.ldr 5) (.wide 0 []), .call 272 [(.ldr 32), (.ldr 13), (.ldr 24), (.ldr 27)], .pair .shl (.ldr 52) (.wide 16 []), .pair .bit_or (.ldr 50) (.ldr 53), .sel (.ldr 51) (.ldr 44) (.ldr 54)]
def source26680 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 6) (.imm 255), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 8) (.imm 65535), .pair .ushr (.ref 1) (.imm 32), .pair .ushr (.ref 2) (.imm 32), .pair .bit_and (.ref 3) (.imm 4294967295), .pair .bit_and (.ref 7) (.imm 22), .pair .eq (.ref 13) (.imm 16), .pair .bit_and (.ref 7) (.imm 1), .pair .bit_or (.ref 9) (.ref 15), .pair .eq (.ref 16) (.imm 0), .pair .wadd (.ref 2) (.imm 65535), .call 49168 [(.ref 1), (.ref 18)], .sel (.ref 17) (.ref 19) (.imm 0), .sel (.ref 14) (.ref 20) (.imm 0), .pair .eq (.ref 21) (.imm 1), .call 22580 [(.ref 1), (.ref 2)], .sel (.ref 22) (.imm 1) (.ref 23), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 25) (.imm 65535), .call 35340 [(.ref 10), (.ref 12), (.ref 11), (.ref 26)], .pair .bit_and (.ref 7) (.imm 1), .pair .shl (.ref 28) (.imm 8), .pair .bit_or (.ref 5) (.ref 29), .pair .shl (.ref 9) (.imm 16), .pair .bit_or (.ref 30) (.ref 31), .pair .ushr (.ref 3) (.imm 32), .pair .bit_and (.ref 33) (.imm 1), .call 49168 [(.ref 10), (.ref 11)], .pair .shl (.ref 35) (.imm 1), .pair .bit_or (.ref 34) (.ref 36), .pair .ushr (.ref 7) (.imm 2), .pair .bit_and (.ref 38) (.imm 1), .pair .eq (.ref 39) (.imm 1), .pair .bit_and (.ref 7) (.imm 23), .pair .eq (.ref 41) (.imm 2), .sel (.ref 42) (.imm 66049) (.imm 256), .sel (.ref 40) (.imm 0) (.ref 43), .pair .eq (.ref 13) (.imm 16), .call 44752 [(.ref 32), (.ref 24), (.ref 27), (.ref 37)], .pair .wadd (.ref 1) (.imm 1), .call 49168 [(.ref 47), (.ref 2)], .call 6176 [(.ref 5), (.ref 7), (.ref 24), (.ref 48)], .sel (.ref 45) (.ref 46) (.ref 49), .pair .eq (.ref 5) (.imm 0), .call 272 [(.ref 32), (.ref 13), (.ref 24), (.ref 27)], .pair .shl (.ref 52) (.imm 16), .pair .bit_or (.ref 50) (.ref 53), .sel (.ref 51) (.ref 44) (.ref 54)]
def machineProc26680 : Proc Load := ⟨4, native26680, (.ldr 55), 464⟩
def vmProc26680 : Proc Arg := ⟨4, source26680, (.ref 55), 464⟩
theorem checked26680 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 464 native26680 (.ldr 55) =
      (vm calls (.ref 55) source26680 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 464 native26680 (.ldr 55)
    source26680 (.ref 55) rfl rfl
#print axioms checked26680

def native27708 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 24 []), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .bit_and (.ldr 1) (.wide 65535 []), .pair .bit_and (.ldr 4) (.ldr 7), .pair .eq (.ldr 6) (.wide 65535 []), .pair .bit_and (.ldr 2) (.wide 65535 []), .sel (.ldr 9) (.ldr 10) (.ldr 6), .pair .bit_and (.ldr 0) (.wide 0 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 8) (.wide 65535 []), .pair .shl (.ldr 13) (.wide 0 []), .pair .bit_or (.ldr 12) (.ldr 14), .pair .bit_and (.ldr 15) (.wide 65535 [⟨1, 255⟩, ⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 11) (.wide 65535 []), .pair .shl (.ldr 17) (.wide 24 []), .pair .bit_or (.ldr 16) (.ldr 18)]
def source27708 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 3) (.imm 65535), .pair .ushr (.ref 0) (.imm 24), .pair .bit_and (.ref 5) (.imm 65535), .pair .bit_and (.ref 1) (.imm 65535), .pair .bit_and (.ref 4) (.ref 7), .pair .eq (.ref 6) (.imm 65535), .pair .bit_and (.ref 2) (.imm 65535), .sel (.ref 9) (.ref 10) (.ref 6), .pair .bit_and (.ref 0) (.imm 18446744073709486080), .pair .bit_and (.ref 8) (.imm 65535), .pair .shl (.ref 13) (.imm 0), .pair .bit_or (.ref 12) (.ref 14), .pair .bit_and (.ref 15) (.imm 18446742974214701055), .pair .bit_and (.ref 11) (.imm 65535), .pair .shl (.ref 17) (.imm 24), .pair .bit_or (.ref 16) (.ref 18)]
def machineProc27708 : Proc Load := ⟨3, native27708, (.ldr 19), 176⟩
def vmProc27708 : Proc Arg := ⟨3, source27708, (.ref 19), 176⟩
theorem checked27708 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native27708 (.ldr 19) =
      (vm calls (.ref 19) source27708 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native27708 (.ldr 19)
    source27708 (.ref 19) rfl rfl
#print axioms checked27708

def native28052 : List (Row Load) := [.call 63032 [(.wide 200 []), (.wide 1 []), (.wide 0 []), (.ldr 2)], .call 63032 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .pair .eq (.ldr 0) (.wide 1 []), .call 63904 [(.wide 200 []), (.wide 4 []), (.ldr 1), (.ldr 3)], .pair .eq (.ldr 0) (.wide 2 []), .call 63904 [(.wide 200 []), (.wide 5 []), (.ldr 1), (.ldr 3)], .pair .eq (.ldr 0) (.wide 3 []), .call 63904 [(.wide 200 []), (.wide 6 []), (.ldr 1), (.ldr 4)], .call 63904 [(.wide 200 []), (.wide 7 []), (.ldr 1), (.ldr 3)], .sel (.ldr 9) (.ldr 10) (.ldr 11), .sel (.ldr 7) (.ldr 8) (.ldr 12), .sel (.ldr 5) (.ldr 6) (.ldr 13)]
def source28052 : List (Row Arg) := [.call 63032 [(.imm 200), (.imm 1), (.imm 0), (.ref 2)], .call 63032 [(.imm 200), (.imm 1), (.imm 1), (.ref 2)], .pair .eq (.ref 0) (.imm 1), .call 63904 [(.imm 200), (.imm 4), (.ref 1), (.ref 3)], .pair .eq (.ref 0) (.imm 2), .call 63904 [(.imm 200), (.imm 5), (.ref 1), (.ref 3)], .pair .eq (.ref 0) (.imm 3), .call 63904 [(.imm 200), (.imm 6), (.ref 1), (.ref 4)], .call 63904 [(.imm 200), (.imm 7), (.ref 1), (.ref 3)], .sel (.ref 9) (.ref 10) (.ref 11), .sel (.ref 7) (.ref 8) (.ref 12), .sel (.ref 5) (.ref 6) (.ref 13)]
def machineProc28052 : Proc Load := ⟨3, native28052, (.ldr 14), 128⟩
def vmProc28052 : Proc Arg := ⟨3, source28052, (.ref 14), 128⟩
theorem checked28052 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native28052 (.ldr 14) =
      (vm calls (.ref 14) source28052 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native28052 (.ldr 14)
    source28052 (.ref 14) rfl rfl
#print axioms checked28052

def native28388 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .eq (.ldr 0) (.wide 4 []), .pair .eq (.ldr 0) (.wide 5 []), .pair .eq (.ldr 0) (.wide 6 []), .sel (.ldr 6) (.wide 11 []) (.wide 0 []), .sel (.ldr 5) (.wide 33 []) (.ldr 7), .sel (.ldr 4) (.wide 23 []) (.ldr 8), .sel (.ldr 3) (.wide 16 []) (.ldr 9), .sel (.ldr 2) (.wide 15 []) (.ldr 10), .sel (.ldr 1) (.wide 5 []) (.ldr 11)]
def source28388 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 0) (.imm 3), .pair .eq (.ref 0) (.imm 4), .pair .eq (.ref 0) (.imm 5), .pair .eq (.ref 0) (.imm 6), .sel (.ref 6) (.imm 11) (.imm 0), .sel (.ref 5) (.imm 33) (.ref 7), .sel (.ref 4) (.imm 23) (.ref 8), .sel (.ref 3) (.imm 16) (.ref 9), .sel (.ref 2) (.imm 15) (.ref 10), .sel (.ref 1) (.imm 5) (.ref 11)]
def machineProc28388 : Proc Load := ⟨1, native28388, (.ldr 12), 112⟩
def vmProc28388 : Proc Arg := ⟨1, source28388, (.ref 12), 112⟩
theorem checked28388 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native28388 (.ldr 12) =
      (vm calls (.ref 12) source28388 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native28388 (.ldr 12)
    source28388 (.ref 12) rfl rfl
#print axioms checked28388

def native28680 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .wadd (.ldr 1) (.ldr 2), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .ushr (.ldr 3) (.wide 16 []), .pair .wadd (.ldr 4) (.ldr 5), .pair .bit_xor (.ldr 6) (.wide 65535 []), .pair .bit_and (.ldr 7) (.wide 65535 [])]
def source28680 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .wadd (.ref 1) (.ref 2), .pair .bit_and (.ref 3) (.imm 65535), .pair .ushr (.ref 3) (.imm 16), .pair .wadd (.ref 4) (.ref 5), .pair .bit_xor (.ref 6) (.imm 65535), .pair .bit_and (.ref 7) (.imm 65535)]
def machineProc28680 : Proc Load := ⟨1, native28680, (.ldr 8), 80⟩
def vmProc28680 : Proc Arg := ⟨1, source28680, (.ref 8), 80⟩
theorem checked28680 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native28680 (.ldr 8) =
      (vm calls (.ref 8) source28680 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native28680 (.ldr 8)
    source28680 (.ref 8) rfl rfl
#print axioms checked28680

def native28836 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 0 []), .pair .lt (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 32767⟩]), .pair .wadd (.ldr 0) (.wide 1 []), .sel (.ldr 2) (.ldr 3) (.wide 0 []), .sel (.ldr 1) (.ldr 4) (.wide 0 [])]
def source28836 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 0), .pair .lt (.ref 0) (.imm 9223372036854775807), .pair .wadd (.ref 0) (.imm 1), .sel (.ref 2) (.ref 3) (.imm 0), .sel (.ref 1) (.ref 4) (.imm 0)]
def machineProc28836 : Proc Load := ⟨1, native28836, (.ldr 5), 64⟩
def vmProc28836 : Proc Arg := ⟨1, source28836, (.ref 5), 64⟩
theorem checked28836 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native28836 (.ldr 5) =
      (vm calls (.ref 5) source28836 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native28836 (.ldr 5)
    source28836 (.ref 5) rfl rfl
#print axioms checked28836

def native28980 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 2048 []), .pair .le (.ldr 1) (.wide 1472 []), .sel (.ldr 3) (.wide 1 []) (.wide 0 []), .sel (.ldr 2) (.ldr 4) (.wide 0 [])]
def source28980 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 2048), .pair .le (.ref 1) (.imm 1472), .sel (.ref 3) (.imm 1) (.imm 0), .sel (.ref 2) (.ref 4) (.imm 0)]
def machineProc28980 : Proc Load := ⟨2, native28980, (.ldr 5), 64⟩
def vmProc28980 : Proc Arg := ⟨2, source28980, (.ref 5), 64⟩
theorem checked28980 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native28980 (.ldr 5) =
      (vm calls (.ref 5) source28980 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native28980 (.ldr 5)
    source28980 (.ref 5) rfl rfl
#print axioms checked28980

def native29100 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 0 []), .pair .wsub (.ldr 2) (.ldr 1), .pair .le (.ldr 0) (.ldr 4), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.wide 0 []) (.ldr 6)]
def source29100 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 0), .pair .wsub (.ref 2) (.ref 1), .pair .le (.ref 0) (.ref 4), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 3) (.imm 0) (.ref 6)]
def machineProc29100 : Proc Load := ⟨3, native29100, (.ldr 7), 80⟩
def vmProc29100 : Proc Arg := ⟨3, source29100, (.ref 7), 80⟩
theorem checked29100 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native29100 (.ldr 7) =
      (vm calls (.ref 7) source29100 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native29100 (.ldr 7)
    source29100 (.ref 7) rfl rfl
#print axioms checked29100

def native29240 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65532 [⟨1, 4095⟩, ⟨2, 65532⟩, ⟨3, 4095⟩])]
def source29240 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 1152921487695413244)]
def machineProc29240 : Proc Load := ⟨1, native29240, (.ldr 1), 32⟩
def vmProc29240 : Proc Arg := ⟨1, source29240, (.ref 1), 32⟩
theorem checked29240 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native29240 (.ldr 1) =
      (vm calls (.ref 1) source29240 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native29240 (.ldr 1)
    source29240 (.ref 1) rfl rfl
#print axioms checked29240

def native29296 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .eq (.ldr 5) (.ldr 1), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 7) (.wide 65535 []), .pair .eq (.ldr 8) (.ldr 2), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 10) (.wide 65535 []), .pair .lt (.ldr 11) (.ldr 3), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 9) (.ldr 13) (.wide 0 []), .sel (.ldr 6) (.ldr 14) (.wide 0 [])]
def source29296 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 4) (.imm 65535), .pair .eq (.ref 5) (.ref 1), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 7) (.imm 65535), .pair .eq (.ref 8) (.ref 2), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 10) (.imm 65535), .pair .lt (.ref 11) (.ref 3), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 9) (.ref 13) (.imm 0), .sel (.ref 6) (.ref 14) (.imm 0)]
def machineProc29296 : Proc Load := ⟨4, native29296, (.ldr 15), 144⟩
def vmProc29296 : Proc Arg := ⟨4, source29296, (.ref 15), 144⟩
theorem checked29296 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native29296 (.ldr 15) =
      (vm calls (.ref 15) source29296 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native29296 (.ldr 15)
    source29296 (.ref 15) rfl rfl
#print axioms checked29296

def native29564 : List (Row Load) := [.call 62808 [(.ldr 0)], .pair .eq (.ldr 3) (.wide 2 []), .sel (.ldr 4) (.wide 0 []) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 5 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 3) (.wide 2 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.ldr 10), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 3) (.wide 3 []), .sel (.ldr 13) (.wide 1 []) (.wide 0 []), .sel (.ldr 12) (.wide 1 []) (.ldr 14), .call 63032 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 63032 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .pair .gt (.ldr 2) (.wide 0 []), .call 28052 [(.ldr 2), (.ldr 5), (.ldr 7)], .call 19204 [(.ldr 1), (.ldr 5)], .sel (.ldr 18) (.ldr 19) (.ldr 20), .pair .eq (.ldr 3) (.wide 6 []), .call 63032 [(.wide 204 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 63904 [(.wide 204 []), (.wide 19 []), (.wide 0 []), (.ldr 23)], .pair .eq (.ldr 2) (.wide 5 []), .pair .eq (.ldr 15) (.wide 1 []), .call 63904 [(.wide 200 []), (.wide 8 []), (.ldr 5), (.ldr 16)], .call 63904 [(.wide 405 []), (.wide 30 []), (.wide 0 []), (.ldr 17)], .sel (.ldr 26) (.ldr 27) (.ldr 28), .pair .eq (.ldr 11) (.wide 1 []), .call 63904 [(.wide 405 []), (.wide 30 []), (.wide 0 []), (.ldr 17)], .sel (.ldr 30) (.ldr 21) (.ldr 31), .sel (.ldr 25) (.ldr 29) (.ldr 32), .sel (.ldr 22) (.ldr 24) (.ldr 33)]
def source29564 : List (Row Arg) := [.call 62808 [(.ref 0)], .pair .eq (.ref 3) (.imm 2), .sel (.ref 4) (.imm 0) (.imm 1), .pair .ushr (.ref 1) (.imm 5), .pair .bit_and (.ref 6) (.imm 1), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 3) (.imm 2), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.imm 1) (.ref 10), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 3) (.imm 3), .sel (.ref 13) (.imm 1) (.imm 0), .sel (.ref 12) (.imm 1) (.ref 14), .call 63032 [(.imm 200), (.imm 1), (.imm 1), (.ref 7)], .call 63032 [(.imm 405), (.imm 1), (.imm 1), (.ref 7)], .pair .gt (.ref 2) (.imm 0), .call 28052 [(.ref 2), (.ref 5), (.ref 7)], .call 19204 [(.ref 1), (.ref 5)], .sel (.ref 18) (.ref 19) (.ref 20), .pair .eq (.ref 3) (.imm 6), .call 63032 [(.imm 204), (.imm 1), (.imm 1), (.ref 7)], .call 63904 [(.imm 204), (.imm 19), (.imm 0), (.ref 23)], .pair .eq (.ref 2) (.imm 5), .pair .eq (.ref 15) (.imm 1), .call 63904 [(.imm 200), (.imm 8), (.ref 5), (.ref 16)], .call 63904 [(.imm 405), (.imm 30), (.imm 0), (.ref 17)], .sel (.ref 26) (.ref 27) (.ref 28), .pair .eq (.ref 11) (.imm 1), .call 63904 [(.imm 405), (.imm 30), (.imm 0), (.ref 17)], .sel (.ref 30) (.ref 21) (.ref 31), .sel (.ref 25) (.ref 29) (.ref 32), .sel (.ref 22) (.ref 24) (.ref 33)]
def machineProc29564 : Proc Load := ⟨3, native29564, (.ldr 34), 288⟩
def vmProc29564 : Proc Arg := ⟨3, source29564, (.ref 34), 288⟩
theorem checked29564 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 288 native29564 (.ldr 34) =
      (vm calls (.ref 34) source29564 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 288 native29564 (.ldr 34)
    source29564 (.ref 34) rfl rfl
#print axioms checked29564

def native30328 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .gt (.ldr 3) (.wide 0 []), .pair .shl (.ldr 3) (.wide 3 []), .pair .ge (.ldr 2) (.ldr 7), .sel (.ldr 6) (.ldr 8) (.wide 0 []), .sel (.ldr 9) (.wide 3 []) (.wide 4 []), .pair .ushr (.ldr 3) (.wide 3 []), .pair .lt (.ldr 2) (.ldr 11), .pair .shl (.ldr 3) (.wide 1 []), .pair .lt (.ldr 2) (.ldr 13), .pair .gt (.ldr 3) (.wide 0 []), .sel (.ldr 14) (.wide 3 []) (.wide 1 []), .sel (.ldr 12) (.wide 4 []) (.ldr 16), .sel (.ldr 15) (.ldr 17) (.wide 1 []), .pair .eq (.ldr 5) (.wide 0 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .eq (.ldr 5) (.wide 3 []), .pair .eq (.ldr 1) (.wide 0 []), .sel (.ldr 22) (.wide 2 []) (.ldr 10), .sel (.ldr 21) (.ldr 23) (.ldr 10), .sel (.ldr 20) (.ldr 18) (.ldr 24), .sel (.ldr 19) (.wide 0 []) (.ldr 25), .pair .ushr (.ldr 0) (.wide 9 []), .pair .bit_and (.ldr 27) (.wide 1 []), .pair .eq (.ldr 28) (.wide 0 []), .pair .eq (.ldr 5) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 31) (.wide 1 []), .pair .eq (.ldr 32) (.wide 1 []), .sel (.ldr 33) (.ldr 26) (.wide 4 []), .sel (.ldr 30) (.wide 4 []) (.ldr 34), .sel (.ldr 29) (.ldr 26) (.ldr 35)]
def source30328 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .gt (.ref 3) (.imm 0), .pair .shl (.ref 3) (.imm 3), .pair .ge (.ref 2) (.ref 7), .sel (.ref 6) (.ref 8) (.imm 0), .sel (.ref 9) (.imm 3) (.imm 4), .pair .ushr (.ref 3) (.imm 3), .pair .lt (.ref 2) (.ref 11), .pair .shl (.ref 3) (.imm 1), .pair .lt (.ref 2) (.ref 13), .pair .gt (.ref 3) (.imm 0), .sel (.ref 14) (.imm 3) (.imm 1), .sel (.ref 12) (.imm 4) (.ref 16), .sel (.ref 15) (.ref 17) (.imm 1), .pair .eq (.ref 5) (.imm 0), .pair .eq (.ref 5) (.imm 1), .pair .eq (.ref 5) (.imm 3), .pair .eq (.ref 1) (.imm 0), .sel (.ref 22) (.imm 2) (.ref 10), .sel (.ref 21) (.ref 23) (.ref 10), .sel (.ref 20) (.ref 18) (.ref 24), .sel (.ref 19) (.imm 0) (.ref 25), .pair .ushr (.ref 0) (.imm 9), .pair .bit_and (.ref 27) (.imm 1), .pair .eq (.ref 28) (.imm 0), .pair .eq (.ref 5) (.imm 0), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 31) (.imm 1), .pair .eq (.ref 32) (.imm 1), .sel (.ref 33) (.ref 26) (.imm 4), .sel (.ref 30) (.imm 4) (.ref 34), .sel (.ref 29) (.ref 26) (.ref 35)]
def machineProc30328 : Proc Load := ⟨4, native30328, (.ldr 36), 304⟩
def vmProc30328 : Proc Arg := ⟨4, source30328, (.ref 36), 304⟩
theorem checked30328 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 304 native30328 (.ldr 36) =
      (vm calls (.ref 36) source30328 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 304 native30328 (.ldr 36)
    source30328 (.ref 36) rfl rfl
#print axioms checked30328

def native31040 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 255⟩]), .pair .gt (.ldr 4) (.wide 0 []), .pair .wsub (.ldr 4) (.wide 1 []), .pair .ge (.ldr 2) (.wide 0 []), .pair .ge (.ldr 3) (.ldr 2), .pair .lt (.ldr 2) (.ldr 4), .sel (.ldr 8) (.ldr 9) (.wide 0 []), .sel (.ldr 7) (.ldr 10) (.wide 0 []), .sel (.ldr 5) (.ldr 11) (.wide 0 []), .pair .lt (.ldr 3) (.ldr 6), .sel (.ldr 13) (.ldr 3) (.ldr 6), .pair .wsub (.ldr 14) (.ldr 2), .pair .wadd (.ldr 15) (.wide 1 []), .pair .ge (.ldr 2) (.wide 0 []), .pair .lt (.ldr 2) (.ldr 4), .sel (.ldr 17) (.ldr 18) (.wide 0 []), .sel (.ldr 5) (.ldr 19) (.wide 0 []), .pair .wsub (.ldr 4) (.ldr 2), .pair .gt (.ldr 2) (.wide 0 []), .sel (.ldr 5) (.ldr 22) (.wide 0 []), .pair .lt (.ldr 2) (.ldr 4), .sel (.ldr 24) (.ldr 2) (.ldr 4), .pair .wsub (.ldr 4) (.ldr 25), .pair .eq (.ldr 1) (.wide 0 []), .pair .bit_and (.wide 200 []) (.wide 65535 [⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 0 []) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 29) (.wide 16 []), .pair .bit_or (.ldr 28) (.ldr 30), .pair .bit_and (.ldr 31) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩]), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 33) (.wide 40 []), .pair .bit_or (.ldr 32) (.ldr 34), .pair .eq (.ldr 1) (.wide 1 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.wide 206 []) (.wide 65535 [⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 37) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 39) (.wide 16 []), .pair .bit_or (.ldr 38) (.ldr 40), .pair .bit_and (.ldr 16) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.ldr 41) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩]), .pair .bit_and (.ldr 42) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 44) (.wide 40 []), .pair .bit_or (.ldr 43) (.ldr 45), .sel (.ldr 12) (.ldr 46) (.wide 416 []), .pair .eq (.ldr 1) (.wide 2 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.wide 206 []) (.wide 65535 [⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 49) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 51) (.wide 16 []), .pair .bit_or (.ldr 50) (.ldr 52), .pair .bit_and (.ldr 21) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.ldr 53) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩]), .pair .bit_and (.ldr 54) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 56) (.wide 40 []), .pair .bit_or (.ldr 55) (.ldr 57), .sel (.ldr 20) (.ldr 58) (.wide 416 []), .pair .eq (.ldr 1) (.wide 3 []), .pair .bit_and (.ldr 26) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.wide 206 []) (.wide 65535 [⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 61) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 63) (.wide 16 []), .pair .bit_or (.ldr 62) (.ldr 64), .pair .bit_and (.ldr 25) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.ldr 65) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩]), .pair .bit_and (.ldr 66) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 68) (.wide 40 []), .pair .bit_or (.ldr 67) (.ldr 69), .sel (.ldr 23) (.ldr 70) (.wide 416 []), .sel (.ldr 60) (.ldr 71) (.wide 416 []), .sel (.ldr 48) (.ldr 59) (.ldr 72), .sel (.ldr 36) (.ldr 47) (.ldr 73), .sel (.ldr 27) (.ldr 35) (.ldr 74)]
def source31040 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 16777215), .pair .gt (.ref 4) (.imm 0), .pair .wsub (.ref 4) (.imm 1), .pair .ge (.ref 2) (.imm 0), .pair .ge (.ref 3) (.ref 2), .pair .lt (.ref 2) (.ref 4), .sel (.ref 8) (.ref 9) (.imm 0), .sel (.ref 7) (.ref 10) (.imm 0), .sel (.ref 5) (.ref 11) (.imm 0), .pair .lt (.ref 3) (.ref 6), .sel (.ref 13) (.ref 3) (.ref 6), .pair .wsub (.ref 14) (.ref 2), .pair .wadd (.ref 15) (.imm 1), .pair .ge (.ref 2) (.imm 0), .pair .lt (.ref 2) (.ref 4), .sel (.ref 17) (.ref 18) (.imm 0), .sel (.ref 5) (.ref 19) (.imm 0), .pair .wsub (.ref 4) (.ref 2), .pair .gt (.ref 2) (.imm 0), .sel (.ref 5) (.ref 22) (.imm 0), .pair .lt (.ref 2) (.ref 4), .sel (.ref 24) (.ref 2) (.ref 4), .pair .wsub (.ref 4) (.ref 25), .pair .eq (.ref 1) (.imm 0), .pair .bit_and (.imm 200) (.imm 18446742974197989375), .pair .bit_and (.imm 0) (.imm 16777215), .pair .shl (.ref 29) (.imm 16), .pair .bit_or (.ref 28) (.ref 30), .pair .bit_and (.ref 31) (.imm 1099511627775), .pair .bit_and (.ref 4) (.imm 16777215), .pair .shl (.ref 33) (.imm 40), .pair .bit_or (.ref 32) (.ref 34), .pair .eq (.ref 1) (.imm 1), .pair .bit_and (.ref 2) (.imm 16777215), .pair .bit_and (.imm 206) (.imm 18446742974197989375), .pair .bit_and (.ref 37) (.imm 16777215), .pair .shl (.ref 39) (.imm 16), .pair .bit_or (.ref 38) (.ref 40), .pair .bit_and (.ref 16) (.imm 16777215), .pair .bit_and (.ref 41) (.imm 1099511627775), .pair .bit_and (.ref 42) (.imm 16777215), .pair .shl (.ref 44) (.imm 40), .pair .bit_or (.ref 43) (.ref 45), .sel (.ref 12) (.ref 46) (.imm 416), .pair .eq (.ref 1) (.imm 2), .pair .bit_and (.ref 2) (.imm 16777215), .pair .bit_and (.imm 206) (.imm 18446742974197989375), .pair .bit_and (.ref 49) (.imm 16777215), .pair .shl (.ref 51) (.imm 16), .pair .bit_or (.ref 50) (.ref 52), .pair .bit_and (.ref 21) (.imm 16777215), .pair .bit_and (.ref 53) (.imm 1099511627775), .pair .bit_and (.ref 54) (.imm 16777215), .pair .shl (.ref 56) (.imm 40), .pair .bit_or (.ref 55) (.ref 57), .sel (.ref 20) (.ref 58) (.imm 416), .pair .eq (.ref 1) (.imm 3), .pair .bit_and (.ref 26) (.imm 16777215), .pair .bit_and (.imm 206) (.imm 18446742974197989375), .pair .bit_and (.ref 61) (.imm 16777215), .pair .shl (.ref 63) (.imm 16), .pair .bit_or (.ref 62) (.ref 64), .pair .bit_and (.ref 25) (.imm 16777215), .pair .bit_and (.ref 65) (.imm 1099511627775), .pair .bit_and (.ref 66) (.imm 16777215), .pair .shl (.ref 68) (.imm 40), .pair .bit_or (.ref 67) (.ref 69), .sel (.ref 23) (.ref 70) (.imm 416), .sel (.ref 60) (.ref 71) (.imm 416), .sel (.ref 48) (.ref 59) (.ref 72), .sel (.ref 36) (.ref 47) (.ref 73), .sel (.ref 27) (.ref 35) (.ref 74)]
def machineProc31040 : Proc Load := ⟨4, native31040, (.ldr 75), 624⟩
def vmProc31040 : Proc Arg := ⟨4, source31040, (.ref 75), 624⟩
theorem checked31040 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 624 native31040 (.ldr 75) =
      (vm calls (.ref 75) source31040 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 624 native31040 (.ldr 75)
    source31040 (.ref 75) rfl rfl
#print axioms checked31040

def native32528 : List (Row Load) := [.call 63644 [(.ldr 0), (.wide 2 [])], .call 63644 [(.ldr 0), (.wide 13 [])], .pair .bit_xor (.ldr 1) (.ldr 2), .call 63644 [(.ldr 0), (.wide 22 [])], .pair .bit_xor (.ldr 3) (.ldr 4)]
def source32528 : List (Row Arg) := [.call 63644 [(.ref 0), (.imm 2)], .call 63644 [(.ref 0), (.imm 13)], .pair .bit_xor (.ref 1) (.ref 2), .call 63644 [(.ref 0), (.imm 22)], .pair .bit_xor (.ref 3) (.ref 4)]
def machineProc32528 : Proc Load := ⟨1, native32528, (.ldr 5), 64⟩
def vmProc32528 : Proc Arg := ⟨1, source32528, (.ref 5), 64⟩
theorem checked32528 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native32528 (.ldr 5) =
      (vm calls (.ref 5) source32528 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native32528 (.ldr 5)
    source32528 (.ref 5) rfl rfl
#print axioms checked32528

def native32648 : List (Row Load) := [.pair .ushr (.ldr 1) (.wide 17 []), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 14 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .eq (.ldr 0) (.wide 5 []), .pair .eq (.ldr 0) (.wide 6 []), .sel (.ldr 6) (.wide 1 []) (.ldr 7), .pair .eq (.ldr 0) (.wide 11 []), .pair .eq (.ldr 0) (.wide 12 []), .sel (.ldr 9) (.wide 1 []) (.ldr 10), .pair .ushr (.ldr 1) (.wide 63 []), .pair .bit_and (.ldr 12) (.wide 1 []), .pair .eq (.ldr 13) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 5) (.wide 1 []), .sel (.ldr 16) (.wide 2 []) (.wide 1 []), .pair .eq (.ldr 5) (.wide 1 []), .sel (.ldr 18) (.wide 3 []) (.wide 0 []), .sel (.ldr 15) (.ldr 17) (.ldr 19), .sel (.ldr 11) (.wide 4 []) (.wide 0 []), .sel (.ldr 8) (.ldr 20) (.ldr 21), .sel (.ldr 14) (.ldr 22) (.wide 0 [])]
def source32648 : List (Row Arg) := [.pair .ushr (.ref 1) (.imm 17), .pair .bit_and (.ref 2) (.imm 1), .pair .ushr (.ref 1) (.imm 14), .pair .bit_and (.ref 4) (.imm 1), .pair .eq (.ref 0) (.imm 5), .pair .eq (.ref 0) (.imm 6), .sel (.ref 6) (.imm 1) (.ref 7), .pair .eq (.ref 0) (.imm 11), .pair .eq (.ref 0) (.imm 12), .sel (.ref 9) (.imm 1) (.ref 10), .pair .ushr (.ref 1) (.imm 63), .pair .bit_and (.ref 12) (.imm 1), .pair .eq (.ref 13) (.imm 1), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 5) (.imm 1), .sel (.ref 16) (.imm 2) (.imm 1), .pair .eq (.ref 5) (.imm 1), .sel (.ref 18) (.imm 3) (.imm 0), .sel (.ref 15) (.ref 17) (.ref 19), .sel (.ref 11) (.imm 4) (.imm 0), .sel (.ref 8) (.ref 20) (.ref 21), .sel (.ref 14) (.ref 22) (.imm 0)]
def machineProc32648 : Proc Load := ⟨2, native32648, (.ldr 23), 208⟩
def vmProc32648 : Proc Arg := ⟨2, source32648, (.ref 23), 208⟩
theorem checked32648 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native32648 (.ldr 23) =
      (vm calls (.ref 23) source32648 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native32648 (.ldr 23)
    source32648 (.ref 23) rfl rfl
#print axioms checked32648

def native33128 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .sel (.ldr 1) (.wide 1 []) (.ldr 2), .pair .eq (.ldr 0) (.wide 6 []), .pair .eq (.ldr 0) (.wide 7 []), .sel (.ldr 4) (.wide 1 []) (.ldr 5), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.wide 1 []) (.ldr 7)]
def source33128 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 2), .sel (.ref 1) (.imm 1) (.ref 2), .pair .eq (.ref 0) (.imm 6), .pair .eq (.ref 0) (.imm 7), .sel (.ref 4) (.imm 1) (.ref 5), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 3) (.imm 1) (.ref 7)]
def machineProc33128 : Proc Load := ⟨1, native33128, (.ldr 8), 80⟩
def vmProc33128 : Proc Arg := ⟨1, source33128, (.ref 8), 80⟩
theorem checked33128 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native33128 (.ldr 8) =
      (vm calls (.ref 8) source33128 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native33128 (.ldr 8)
    source33128 (.ref 8) rfl rfl
#print axioms checked33128

def native33332 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .call 63644 [(.ldr 1), (.wide 17 [])], .call 63644 [(.ldr 1), (.wide 19 [])], .pair .bit_xor (.ldr 2) (.ldr 3), .pair .ushr (.ldr 1) (.wide 10 []), .pair .bit_xor (.ldr 4) (.ldr 5)]
def source33332 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .call 63644 [(.ref 1), (.imm 17)], .call 63644 [(.ref 1), (.imm 19)], .pair .bit_xor (.ref 2) (.ref 3), .pair .ushr (.ref 1) (.imm 10), .pair .bit_xor (.ref 4) (.ref 5)]
def machineProc33332 : Proc Load := ⟨1, native33332, (.ldr 6), 64⟩
def vmProc33332 : Proc Arg := ⟨1, source33332, (.ref 6), 64⟩
theorem checked33332 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native33332 (.ldr 6) =
      (vm calls (.ref 6) source33332 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native33332 (.ldr 6)
    source33332 (.ref 6) rfl rfl
#print axioms checked33332

def native33468 : List (Row Load) := [.pair .ge (.ldr 0) (.ldr 1), .pair .le (.ldr 0) (.ldr 2), .sel (.ldr 4) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.ldr 5) (.wide 0 [])]
def source33468 : List (Row Arg) := [.pair .ge (.ref 0) (.ref 1), .pair .le (.ref 0) (.ref 2), .sel (.ref 4) (.imm 1) (.imm 0), .sel (.ref 3) (.ref 5) (.imm 0)]
def machineProc33468 : Proc Load := ⟨3, native33468, (.ldr 6), 64⟩
def vmProc33468 : Proc Arg := ⟨3, source33468, (.ref 6), 64⟩
theorem checked33468 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native33468 (.ldr 6) =
      (vm calls (.ref 6) source33468 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native33468 (.ldr 6)
    source33468 (.ref 6) rfl rfl
#print axioms checked33468

def native33592 : List (Row Load) := [.pair .bit_and (.ldr 2) (.wide 3 []), .pair .ushr (.ldr 0) (.wide 24 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .bit_and (.ldr 5) (.wide 2 []), .pair .eq (.ldr 6) (.wide 2 []), .pair .ushr (.ldr 2) (.wide 2 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .eq (.ldr 9) (.wide 1 []), .pair .bit_and (.ldr 5) (.wide 6 []), .pair .eq (.ldr 11) (.wide 2 []), .sel (.ldr 10) (.wide 1 []) (.ldr 12), .pair .ushr (.ldr 1) (.wide 24 []), .pair .bit_and (.ldr 14) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 16) (.wide 255 []), .pair .bit_and (.ldr 15) (.ldr 17), .pair .bit_and (.ldr 5) (.wide 64 []), .pair .eq (.ldr 19) (.wide 64 []), .pair .ne (.ldr 18) (.wide 0 []), .pair .eq (.ldr 18) (.ldr 17), .sel (.ldr 20) (.ldr 21) (.ldr 22), .pair .bit_and (.ldr 0) (.wide 65535 []), .pair .bit_and (.ldr 1) (.ldr 24), .pair .bit_and (.ldr 0) (.wide 65535 []), .pair .eq (.ldr 25) (.ldr 26), .pair .bit_and (.ldr 5) (.wide 32 []), .pair .eq (.ldr 28) (.wide 32 []), .pair .ushr (.ldr 2) (.wide 8 []), .pair .bit_and (.ldr 30) (.wide 255 []), .pair .bit_xor (.ldr 15) (.wide 255 []), .pair .bit_and (.ldr 31) (.ldr 32), .pair .eq (.ldr 33) (.wide 0 []), .sel (.ldr 29) (.ldr 34) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 57 []), .pair .bit_and (.ldr 36) (.wide 1 []), .pair .eq (.ldr 37) (.wide 0 []), .pair .bit_and (.ldr 5) (.wide 128 []), .pair .eq (.ldr 39) (.wide 128 []), .sel (.ldr 38) (.wide 1 []) (.ldr 40), .pair .ushr (.ldr 1) (.wide 16 []), .pair .bit_and (.ldr 42) (.wide 255 []), .pair .eq (.ldr 43) (.wide 9 []), .pair .ushr (.ldr 1) (.wide 32 []), .pair .bit_and (.ldr 45) (.wide 255 []), .pair .eq (.ldr 46) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 56 []), .pair .bit_and (.ldr 48) (.wide 1 []), .pair .eq (.ldr 49) (.wide 1 []), .sel (.ldr 47) (.ldr 50) (.wide 0 []), .sel (.ldr 44) (.ldr 51) (.wide 0 []), .pair .eq (.ldr 3) (.wide 0 []), .pair .eq (.ldr 3) (.wide 3 []), .pair .bit_and (.ldr 5) (.wide 8 []), .pair .eq (.ldr 55) (.wide 8 []), .sel (.ldr 56) (.wide 200 []) (.wide 401 [⟨1, 3⟩]), .pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .eq (.ldr 60) (.wide 1 []), .sel (.ldr 35) (.wide 200 []) (.wide 403 [⟨1, 8⟩]), .sel (.ldr 41) (.ldr 62) (.wide 403 [⟨1, 10⟩]), .sel (.ldr 27) (.ldr 63) (.wide 403 [⟨1, 7⟩]), .sel (.ldr 23) (.ldr 64) (.wide 404 [⟨1, 6⟩]), .sel (.ldr 61) (.wide 403 [⟨1, 5⟩]) (.ldr 65), .sel (.ldr 52) (.ldr 66) (.wide 403 [⟨1, 4⟩]), .sel (.ldr 59) (.wide 200 []) (.ldr 67), .sel (.ldr 58) (.wide 404 [⟨1, 9⟩]) (.ldr 68), .sel (.ldr 54) (.ldr 57) (.ldr 69), .sel (.ldr 53) (.wide 401 [⟨1, 2⟩]) (.ldr 70), .sel (.ldr 7) (.wide 200 []) (.ldr 71), .sel (.ldr 13) (.ldr 72) (.wide 403 [⟨1, 1⟩])]
def source33592 : List (Row Arg) := [.pair .bit_and (.ref 2) (.imm 3), .pair .ushr (.ref 0) (.imm 24), .pair .bit_and (.ref 4) (.imm 255), .pair .bit_and (.ref 5) (.imm 2), .pair .eq (.ref 6) (.imm 2), .pair .ushr (.ref 2) (.imm 2), .pair .bit_and (.ref 8) (.imm 1), .pair .eq (.ref 9) (.imm 1), .pair .bit_and (.ref 5) (.imm 6), .pair .eq (.ref 11) (.imm 2), .sel (.ref 10) (.imm 1) (.ref 12), .pair .ushr (.ref 1) (.imm 24), .pair .bit_and (.ref 14) (.imm 255), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 16) (.imm 255), .pair .bit_and (.ref 15) (.ref 17), .pair .bit_and (.ref 5) (.imm 64), .pair .eq (.ref 19) (.imm 64), .pair .ne (.ref 18) (.imm 0), .pair .eq (.ref 18) (.ref 17), .sel (.ref 20) (.ref 21) (.ref 22), .pair .bit_and (.ref 0) (.imm 65535), .pair .bit_and (.ref 1) (.ref 24), .pair .bit_and (.ref 0) (.imm 65535), .pair .eq (.ref 25) (.ref 26), .pair .bit_and (.ref 5) (.imm 32), .pair .eq (.ref 28) (.imm 32), .pair .ushr (.ref 2) (.imm 8), .pair .bit_and (.ref 30) (.imm 255), .pair .bit_xor (.ref 15) (.imm 255), .pair .bit_and (.ref 31) (.ref 32), .pair .eq (.ref 33) (.imm 0), .sel (.ref 29) (.ref 34) (.imm 1), .pair .ushr (.ref 1) (.imm 57), .pair .bit_and (.ref 36) (.imm 1), .pair .eq (.ref 37) (.imm 0), .pair .bit_and (.ref 5) (.imm 128), .pair .eq (.ref 39) (.imm 128), .sel (.ref 38) (.imm 1) (.ref 40), .pair .ushr (.ref 1) (.imm 16), .pair .bit_and (.ref 42) (.imm 255), .pair .eq (.ref 43) (.imm 9), .pair .ushr (.ref 1) (.imm 32), .pair .bit_and (.ref 45) (.imm 255), .pair .eq (.ref 46) (.imm 0), .pair .ushr (.ref 1) (.imm 56), .pair .bit_and (.ref 48) (.imm 1), .pair .eq (.ref 49) (.imm 1), .sel (.ref 47) (.ref 50) (.imm 0), .sel (.ref 44) (.ref 51) (.imm 0), .pair .eq (.ref 3) (.imm 0), .pair .eq (.ref 3) (.imm 3), .pair .bit_and (.ref 5) (.imm 8), .pair .eq (.ref 55) (.imm 8), .sel (.ref 56) (.imm 200) (.imm 197009), .pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 3) (.imm 1), .pair .bit_and (.ref 5) (.imm 1), .pair .eq (.ref 60) (.imm 1), .sel (.ref 35) (.imm 200) (.imm 524691), .sel (.ref 41) (.ref 62) (.imm 655763), .sel (.ref 27) (.ref 63) (.imm 459155), .sel (.ref 23) (.ref 64) (.imm 393620), .sel (.ref 61) (.imm 328083) (.ref 65), .sel (.ref 52) (.ref 66) (.imm 262547), .sel (.ref 59) (.imm 200) (.ref 67), .sel (.ref 58) (.imm 590228) (.ref 68), .sel (.ref 54) (.ref 57) (.ref 69), .sel (.ref 53) (.imm 131473) (.ref 70), .sel (.ref 7) (.imm 200) (.ref 71), .sel (.ref 13) (.ref 72) (.imm 65939)]
def machineProc33592 : Proc Load := ⟨3, native33592, (.ldr 73), 608⟩
def vmProc33592 : Proc Arg := ⟨3, source33592, (.ref 73), 608⟩
theorem checked33592 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 608 native33592 (.ldr 73) =
      (vm calls (.ref 73) source33592 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 608 native33592 (.ldr 73)
    source33592 (.ref 73) rfl rfl
#print axioms checked33592

def native35036 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 4095 []), .pair .bit_and (.ldr 1) (.wide 4095 []), .pair .eq (.ldr 2) (.ldr 3), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 5) (.wide 255 []), .pair .eq (.ldr 6) (.wide 0 []), .sel (.ldr 7) (.wide 1 []) (.wide 2 []), .sel (.ldr 4) (.ldr 8) (.wide 0 [])]
def source35036 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4095), .pair .bit_and (.ref 1) (.imm 4095), .pair .eq (.ref 2) (.ref 3), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 5) (.imm 255), .pair .eq (.ref 6) (.imm 0), .sel (.ref 7) (.imm 1) (.imm 2), .sel (.ref 4) (.ref 8) (.imm 0)]
def machineProc35036 : Proc Load := ⟨2, native35036, (.ldr 9), 96⟩
def vmProc35036 : Proc Arg := ⟨2, source35036, (.ref 9), 96⟩
theorem checked35036 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native35036 (.ldr 9) =
      (vm calls (.ref 9) source35036 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native35036 (.ldr 9)
    source35036 (.ref 9) rfl rfl
#print axioms checked35036

def native35220 : List (Row Load) := [.call 63644 [(.ldr 0), (.wide 6 [])], .call 63644 [(.ldr 0), (.wide 11 [])], .pair .bit_xor (.ldr 1) (.ldr 2), .call 63644 [(.ldr 0), (.wide 25 [])], .pair .bit_xor (.ldr 3) (.ldr 4)]
def source35220 : List (Row Arg) := [.call 63644 [(.ref 0), (.imm 6)], .call 63644 [(.ref 0), (.imm 11)], .pair .bit_xor (.ref 1) (.ref 2), .call 63644 [(.ref 0), (.imm 25)], .pair .bit_xor (.ref 3) (.ref 4)]
def machineProc35220 : Proc Load := ⟨1, native35220, (.ldr 5), 64⟩
def vmProc35220 : Proc Arg := ⟨1, source35220, (.ref 5), 64⟩
theorem checked35220 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native35220 (.ldr 5) =
      (vm calls (.ref 5) source35220 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native35220 (.ldr 5)
    source35220 (.ref 5) rfl rfl
#print axioms checked35220

def native35340 : List (Row Load) := [.pair .wsub (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65535⟩]), .pair .wsub (.ldr 2) (.ldr 1), .pair .bit_and (.ldr 6) (.wide 65535 [⟨1, 65535⟩]), .pair .wsub (.ldr 1) (.ldr 0), .pair .bit_and (.ldr 8) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 5) (.wide 0 []), .pair .le (.ldr 5) (.ldr 7), .pair .le (.ldr 9) (.ldr 3), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 11) (.wide 3 []) (.ldr 13), .sel (.ldr 10) (.wide 2 []) (.ldr 14)]
def source35340 : List (Row Arg) := [.pair .wsub (.ref 0) (.ref 1), .pair .bit_and (.ref 4) (.imm 4294967295), .pair .wsub (.ref 2) (.ref 1), .pair .bit_and (.ref 6) (.imm 4294967295), .pair .wsub (.ref 1) (.ref 0), .pair .bit_and (.ref 8) (.imm 4294967295), .pair .eq (.ref 5) (.imm 0), .pair .le (.ref 5) (.ref 7), .pair .le (.ref 9) (.ref 3), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 11) (.imm 3) (.ref 13), .sel (.ref 10) (.imm 2) (.ref 14)]
def machineProc35340 : Proc Load := ⟨4, native35340, (.ldr 15), 144⟩
def vmProc35340 : Proc Arg := ⟨4, source35340, (.ref 15), 144⟩
theorem checked35340 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native35340 (.ldr 15) =
      (vm calls (.ref 15) source35340 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native35340 (.ldr 15)
    source35340 (.ref 15) rfl rfl
#print axioms checked35340

def native35620 : List (Row Load) := [.pair .wadd (.ldr 0) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .pair .ge (.ldr 3) (.ldr 1), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 4) (.ldr 6) (.wide 0 [])]
def source35620 : List (Row Arg) := [.pair .wadd (.ref 0) (.imm 1), .pair .eq (.ref 2) (.imm 1), .pair .ge (.ref 3) (.ref 1), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 4) (.ref 6) (.imm 0)]
def machineProc35620 : Proc Load := ⟨3, native35620, (.ldr 7), 80⟩
def vmProc35620 : Proc Arg := ⟨3, source35620, (.ref 7), 80⟩
theorem checked35620 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native35620 (.ldr 7) =
      (vm calls (.ref 7) source35620 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native35620 (.ldr 7)
    source35620 (.ref 7) rfl rfl
#print axioms checked35620

def native35760 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 63 []), .pair .ushr (.wide 0 [⟨2, 24576⟩, ⟨3, 1023⟩]) (.ldr 1), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .bit_and (.ldr 0) (.wide 63 []), .pair .ushr (.wide 65534 [⟨1, 2047⟩, ⟨2, 65534⟩, ⟨3, 2047⟩]) (.ldr 4), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .lt (.ldr 0) (.wide 0 []), .pair .lt (.ldr 0) (.wide 64 []), .pair .lt (.ldr 0) (.wide 128 []), .sel (.ldr 9) (.ldr 6) (.wide 0 []), .sel (.ldr 8) (.ldr 3) (.ldr 10), .sel (.ldr 7) (.wide 0 []) (.ldr 11)]
def source35760 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 63), .pair .ushr (.imm 288054454291267584) (.ref 1), .pair .bit_and (.ref 2) (.imm 1), .pair .bit_and (.ref 0) (.imm 63), .pair .ushr (.imm 576460743847706622) (.ref 4), .pair .bit_and (.ref 5) (.imm 1), .pair .lt (.ref 0) (.imm 0), .pair .lt (.ref 0) (.imm 64), .pair .lt (.ref 0) (.imm 128), .sel (.ref 9) (.ref 6) (.imm 0), .sel (.ref 8) (.ref 3) (.ref 10), .sel (.ref 7) (.imm 0) (.ref 11)]
def machineProc35760 : Proc Load := ⟨1, native35760, (.ldr 12), 112⟩
def vmProc35760 : Proc Arg := ⟨1, source35760, (.ref 12), 112⟩
theorem checked35760 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native35760 (.ldr 12) =
      (vm calls (.ref 12) source35760 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native35760 (.ldr 12)
    source35760 (.ref 12) rfl rfl
#print axioms checked35760

def native36036 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 2 []), .pair .bit_and (.ldr 3) (.wide 1 []), .pair .eq (.ldr 4) (.wide 0 []), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 5) (.wide 1 []) (.ldr 6), .pair .ushr (.ldr 0) (.wide 3 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .eq (.ldr 9) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 10) (.wide 1 []) (.ldr 11), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 7) (.ldr 13) (.wide 0 [])]
def source36036 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 2), .pair .bit_and (.ref 3) (.imm 1), .pair .eq (.ref 4) (.imm 0), .pair .eq (.ref 1) (.imm 1), .sel (.ref 5) (.imm 1) (.ref 6), .pair .ushr (.ref 0) (.imm 3), .pair .bit_and (.ref 8) (.imm 1), .pair .eq (.ref 9) (.imm 0), .pair .eq (.ref 2) (.imm 1), .sel (.ref 10) (.imm 1) (.ref 11), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 7) (.ref 13) (.imm 0)]
def machineProc36036 : Proc Load := ⟨3, native36036, (.ldr 14), 128⟩
def vmProc36036 : Proc Arg := ⟨3, source36036, (.ref 14), 128⟩
theorem checked36036 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native36036 (.ldr 14) =
      (vm calls (.ref 14) source36036 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native36036 (.ldr 14)
    source36036 (.ref 14) rfl rfl
#print axioms checked36036

def native36312 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 3) (.ldr 4), .pair .bit_and (.ldr 3) (.ldr 5), .pair .bit_xor (.ldr 6) (.ldr 7), .pair .bit_and (.ldr 4) (.ldr 5), .pair .bit_xor (.ldr 8) (.ldr 9), .pair .bit_and (.ldr 10) (.wide 65535 [⟨1, 65535⟩])]
def source36312 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .bit_and (.ref 3) (.ref 4), .pair .bit_and (.ref 3) (.ref 5), .pair .bit_xor (.ref 6) (.ref 7), .pair .bit_and (.ref 4) (.ref 5), .pair .bit_xor (.ref 8) (.ref 9), .pair .bit_and (.ref 10) (.imm 4294967295)]
def machineProc36312 : Proc Load := ⟨3, native36312, (.ldr 11), 112⟩
def vmProc36312 : Proc Arg := ⟨3, source36312, (.ref 11), 112⟩
theorem checked36312 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native36312 (.ldr 11) =
      (vm calls (.ref 11) source36312 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native36312 (.ldr 11)
    source36312 (.ref 11) rfl rfl
#print axioms checked36312

def native36508 : List (Row Load) := [.pair .wadd (.ldr 0) (.ldr 1), .pair .ushr (.ldr 3) (.wide 16 []), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .ushr (.ldr 3) (.wide 0 []), .pair .bit_and (.ldr 7) (.wide 65535 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 4) (.ldr 2), .sel (.ldr 9) (.ldr 10) (.wide 0 []), .pair .le (.ldr 6) (.ldr 8), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 11) (.ldr 13) (.wide 0 [])]
def source36508 : List (Row Arg) := [.pair .wadd (.ref 0) (.ref 1), .pair .ushr (.ref 3) (.imm 16), .pair .bit_and (.ref 5) (.imm 65535), .pair .ushr (.ref 3) (.imm 0), .pair .bit_and (.ref 7) (.imm 65535), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 4) (.ref 2), .sel (.ref 9) (.ref 10) (.imm 0), .pair .le (.ref 6) (.ref 8), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 11) (.ref 13) (.imm 0)]
def machineProc36508 : Proc Load := ⟨4, native36508, (.ldr 14), 128⟩
def vmProc36508 : Proc Arg := ⟨4, source36508, (.ref 14), 128⟩
theorem checked36508 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native36508 (.ldr 14) =
      (vm calls (.ref 14) source36508 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native36508 (.ldr 14)
    source36508 (.ref 14) rfl rfl
#print axioms checked36508

def native36760 : List (Row Load) := [.pair .bit_xor (.ldr 0) (.ldr 1), .pair .wmul (.ldr 2) (.wide 435 [⟨2, 256⟩])]
def source36760 : List (Row Arg) := [.pair .bit_xor (.ref 0) (.ref 1), .pair .wmul (.ref 2) (.imm 1099511628211)]
def machineProc36760 : Proc Load := ⟨2, native36760, (.ldr 3), 48⟩
def vmProc36760 : Proc Arg := ⟨2, source36760, (.ref 3), 48⟩
theorem checked36760 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native36760 (.ldr 3) =
      (vm calls (.ref 3) source36760 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native36760 (.ldr 3)
    source36760 (.ref 3) rfl rfl
#print axioms checked36760

def native36828 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 32767 []), .pair .bit_and (.ldr 1) (.wide 65535 []), .pair .bit_and (.ldr 2) (.wide 255 []), .pair .bit_and (.ldr 3) (.wide 511 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .ushr (.ldr 7) (.wide 1 []), .pair .bit_and (.ldr 4) (.wide 32767 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .shl (.ldr 11) (.wide 15 []), .pair .bit_or (.ldr 10) (.ldr 12), .pair .bit_and (.ldr 13) (.wide 65535 [⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .shl (.ldr 15) (.wide 16 []), .pair .bit_or (.ldr 14) (.ldr 16), .pair .bit_and (.ldr 17) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .shl (.ldr 19) (.wide 32 []), .pair .bit_or (.ldr 18) (.ldr 20), .pair .bit_and (.ldr 21) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 9) (.wide 255 []), .pair .shl (.ldr 23) (.wide 40 []), .pair .bit_or (.ldr 22) (.ldr 24), .call 66456 [(.ldr 25)], .pair .bit_and (.ldr 25) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩]), .pair .bit_and (.ldr 26) (.wide 65535 []), .pair .shl (.ldr 28) (.wide 48 []), .pair .bit_or (.ldr 27) (.ldr 29)]
def source36828 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 32767), .pair .bit_and (.ref 1) (.imm 65535), .pair .bit_and (.ref 2) (.imm 255), .pair .bit_and (.ref 3) (.imm 511), .pair .bit_and (.ref 7) (.imm 1), .pair .ushr (.ref 7) (.imm 1), .pair .bit_and (.ref 4) (.imm 18446744073709518847), .pair .bit_and (.ref 8) (.imm 1), .pair .shl (.ref 11) (.imm 15), .pair .bit_or (.ref 10) (.ref 12), .pair .bit_and (.ref 13) (.imm 18446744069414649855), .pair .bit_and (.ref 5) (.imm 65535), .pair .shl (.ref 15) (.imm 16), .pair .bit_or (.ref 14) (.ref 16), .pair .bit_and (.ref 17) (.imm 18446742978492891135), .pair .bit_and (.ref 6) (.imm 255), .pair .shl (.ref 19) (.imm 32), .pair .bit_or (.ref 18) (.ref 20), .pair .bit_and (.ref 21) (.imm 18446463698244468735), .pair .bit_and (.ref 9) (.imm 255), .pair .shl (.ref 23) (.imm 40), .pair .bit_or (.ref 22) (.ref 24), .call 66456 [(.ref 25)], .pair .bit_and (.ref 25) (.imm 281474976710655), .pair .bit_and (.ref 26) (.imm 65535), .pair .shl (.ref 28) (.imm 48), .pair .bit_or (.ref 27) (.ref 29)]
def machineProc36828 : Proc Load := ⟨4, native36828, (.ldr 30), 256⟩
def vmProc36828 : Proc Arg := ⟨4, source36828, (.ref 30), 256⟩
theorem checked36828 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 256 native36828 (.ldr 30) =
      (vm calls (.ref 30) source36828 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 256 native36828 (.ldr 30)
    source36828 (.ref 30) rfl rfl
#print axioms checked36828

def native37352 : List (Row Load) := [.pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 15 []), .sel (.ldr 4) (.ldr 5) (.wide 0 []), .pair .ushr (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .eq (.ldr 8) (.wide 1 []), .sel (.ldr 6) (.ldr 9) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .pair .lt (.ldr 3) (.wide 64 []), .sel (.ldr 12) (.wide 200 []) (.wide 429 []), .sel (.ldr 11) (.ldr 13) (.wide 403 []), .sel (.ldr 10) (.ldr 14) (.wide 404 [])]
def source37352 : List (Row Arg) := [.pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 15), .sel (.ref 4) (.ref 5) (.imm 0), .pair .ushr (.ref 0) (.ref 1), .pair .bit_and (.ref 7) (.imm 1), .pair .eq (.ref 8) (.imm 1), .sel (.ref 6) (.ref 9) (.imm 0), .pair .eq (.ref 2) (.imm 1), .pair .lt (.ref 3) (.imm 64), .sel (.ref 12) (.imm 200) (.imm 429), .sel (.ref 11) (.ref 13) (.imm 403), .sel (.ref 10) (.ref 14) (.imm 404)]
def machineProc37352 : Proc Load := ⟨4, native37352, (.ldr 15), 144⟩
def vmProc37352 : Proc Arg := ⟨4, source37352, (.ref 15), 144⟩
theorem checked37352 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native37352 (.ldr 15) =
      (vm calls (.ref 15) source37352 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native37352 (.ldr 15)
    source37352 (.ref 15) rfl rfl
#print axioms checked37352

def native37644 : List (Row Load) := [.pair .ushr (.ldr 2) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .ge (.ldr 1) (.wide 1 []), .pair .le (.ldr 1) (.wide 7 []), .pair .ushr (.ldr 2) (.wide 16 []), .pair .bit_and (.ldr 9) (.wide 3 []), .pair .eq (.ldr 10) (.wide 3 []), .pair .ge (.ldr 5) (.wide 6 []), .pair .le (.ldr 5) (.wide 63 []), .pair .ushr (.ldr 3) (.wide 0 []), .pair .bit_and (.ldr 14) (.wide 65535 [⟨1, 65535⟩]), .pair .le (.ldr 15) (.wide 63 []), .pair .ushr (.ldr 3) (.wide 32 []), .pair .bit_and (.ldr 17) (.wide 65535 [⟨1, 65535⟩]), .pair .le (.ldr 18) (.wide 255 []), .sel (.ldr 19) (.wide 1 []) (.wide 0 []), .sel (.ldr 16) (.ldr 20) (.wide 0 []), .sel (.ldr 13) (.ldr 21) (.wide 0 []), .sel (.ldr 12) (.ldr 22) (.wide 0 []), .sel (.ldr 11) (.ldr 23) (.wide 0 []), .sel (.ldr 8) (.ldr 24) (.wide 0 []), .sel (.ldr 7) (.ldr 25) (.wide 0 []), .sel (.ldr 6) (.ldr 26) (.wide 0 [])]
def source37644 : List (Row Arg) := [.pair .ushr (.ref 2) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .eq (.ref 0) (.imm 1), .pair .ge (.ref 1) (.imm 1), .pair .le (.ref 1) (.imm 7), .pair .ushr (.ref 2) (.imm 16), .pair .bit_and (.ref 9) (.imm 3), .pair .eq (.ref 10) (.imm 3), .pair .ge (.ref 5) (.imm 6), .pair .le (.ref 5) (.imm 63), .pair .ushr (.ref 3) (.imm 0), .pair .bit_and (.ref 14) (.imm 4294967295), .pair .le (.ref 15) (.imm 63), .pair .ushr (.ref 3) (.imm 32), .pair .bit_and (.ref 17) (.imm 4294967295), .pair .le (.ref 18) (.imm 255), .sel (.ref 19) (.imm 1) (.imm 0), .sel (.ref 16) (.ref 20) (.imm 0), .sel (.ref 13) (.ref 21) (.imm 0), .sel (.ref 12) (.ref 22) (.imm 0), .sel (.ref 11) (.ref 23) (.imm 0), .sel (.ref 8) (.ref 24) (.imm 0), .sel (.ref 7) (.ref 25) (.imm 0), .sel (.ref 6) (.ref 26) (.imm 0)]
def machineProc37644 : Proc Load := ⟨4, native37644, (.ldr 27), 240⟩
def vmProc37644 : Proc Arg := ⟨4, source37644, (.ref 27), 240⟩
theorem checked37644 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native37644 (.ldr 27) =
      (vm calls (.ref 27) source37644 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native37644 (.ldr 27)
    source37644 (.ref 27) rfl rfl
#print axioms checked37644

def native38172 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .gt (.ldr 2) (.ldr 0), .sel (.ldr 6) (.wide 2 []) (.wide 1 []), .sel (.ldr 5) (.ldr 7) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 9) (.wide 2 []) (.wide 0 []), .sel (.ldr 4) (.ldr 8) (.ldr 10)]
def source38172 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 3) (.imm 1), .pair .gt (.ref 2) (.ref 0), .sel (.ref 6) (.imm 2) (.imm 1), .sel (.ref 5) (.ref 7) (.imm 1), .pair .eq (.ref 3) (.imm 1), .sel (.ref 9) (.imm 2) (.imm 0), .sel (.ref 4) (.ref 8) (.ref 10)]
def machineProc38172 : Proc Load := ⟨4, native38172, (.ldr 11), 112⟩
def vmProc38172 : Proc Arg := ⟨4, source38172, (.ref 11), 112⟩
theorem checked38172 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native38172 (.ldr 11) =
      (vm calls (.ref 11) source38172 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native38172 (.ldr 11)
    source38172 (.ref 11) rfl rfl
#print axioms checked38172

def native38388 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 15 []), .pair .shl (.wide 4 []) (.ldr 3), .pair .wmul (.wide 3 []) (.ldr 4), .pair .wadd (.ldr 5) (.wide 4 []), .pair .wadd (.wide 4096 []) (.ldr 6), .pair .le (.ldr 7) (.ldr 1), .pair .le (.ldr 7) (.ldr 2), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.ldr 10) (.wide 0 [])]
def source38388 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 15), .pair .shl (.imm 4) (.ref 3), .pair .wmul (.imm 3) (.ref 4), .pair .wadd (.ref 5) (.imm 4), .pair .wadd (.imm 4096) (.ref 6), .pair .le (.ref 7) (.ref 1), .pair .le (.ref 7) (.ref 2), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.ref 10) (.imm 0)]
def machineProc38388 : Proc Load := ⟨3, native38388, (.ldr 11), 112⟩
def vmProc38388 : Proc Arg := ⟨3, source38388, (.ref 11), 112⟩
theorem checked38388 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native38388 (.ldr 11) =
      (vm calls (.ref 11) source38388 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native38388 (.ldr 11)
    source38388 (.ref 11) rfl rfl
#print axioms checked38388

def native38592 : List (Row Load) := [.pair .wadd (.ldr 0) (.ldr 1), .pair .shr (.ldr 2) (.wide 16 [])]
def source38592 : List (Row Arg) := [.pair .wadd (.ref 0) (.ref 1), .pair .shr (.ref 2) (.imm 16)]
def machineProc38592 : Proc Load := ⟨2, native38592, (.ldr 3), 48⟩
def vmProc38592 : Proc Arg := ⟨2, source38592, (.ref 3), 48⟩
theorem checked38592 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native38592 (.ldr 3) =
      (vm calls (.ref 3) source38592 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native38592 (.ldr 3)
    source38592 (.ref 3) rfl rfl
#print axioms checked38592

def native38656 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .gt (.ldr 0) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .wadd (.wide 16 []) (.ldr 5), .pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 0) (.wide 1 []), .sel (.ldr 8) (.wide 2 []) (.wide 1 []), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .wadd (.wide 16 []) (.ldr 10), .sel (.ldr 7) (.ldr 9) (.ldr 11), .sel (.ldr 3) (.ldr 6) (.ldr 12), .sel (.ldr 2) (.wide 0 []) (.ldr 13)]
def source38656 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .gt (.ref 0) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 4) (.imm 255), .pair .wadd (.imm 16) (.ref 5), .pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 0) (.imm 1), .sel (.ref 8) (.imm 2) (.imm 1), .pair .bit_and (.ref 1) (.imm 255), .pair .wadd (.imm 16) (.ref 10), .sel (.ref 7) (.ref 9) (.ref 11), .sel (.ref 3) (.ref 6) (.ref 12), .sel (.ref 2) (.imm 0) (.ref 13)]
def machineProc38656 : Proc Load := ⟨2, native38656, (.ldr 14), 128⟩
def vmProc38656 : Proc Arg := ⟨2, source38656, (.ref 14), 128⟩
theorem checked38656 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native38656 (.ldr 14) =
      (vm calls (.ref 14) source38656 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native38656 (.ldr 14)
    source38656 (.ref 14) rfl rfl
#print axioms checked38656

def native38944 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65528 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩])]
def source38944 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 18446744073709551608)]
def machineProc38944 : Proc Load := ⟨1, native38944, (.ldr 1), 32⟩
def vmProc38944 : Proc Arg := ⟨1, source38944, (.ref 1), 32⟩
theorem checked38944 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native38944 (.ldr 1) =
      (vm calls (.ref 1) source38944 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native38944 (.ldr 1)
    source38944 (.ref 1) rfl rfl
#print axioms checked38944

def native39000 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .bit_and (.ldr 1) (.wide 65535 []), .pair .eq (.ldr 4) (.ldr 5), .pair .ushr (.ldr 2) (.wide 15 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 9 []), .pair .bit_and (.ldr 9) (.wide 1 []), .pair .bit_and (.ldr 2) (.wide 15 []), .pair .eq (.ldr 8) (.wide 1 []), .pair .eq (.ldr 10) (.wide 0 []), .pair .eq (.ldr 11) (.wide 0 []), .pair .gt (.ldr 3) (.wide 0 []), .sel (.ldr 15) (.wide 1 []) (.wide 0 []), .pair .eq (.ldr 11) (.wide 3 []), .sel (.ldr 17) (.wide 3 []) (.wide 0 []), .sel (.ldr 14) (.ldr 16) (.ldr 18), .sel (.ldr 13) (.ldr 19) (.wide 0 []), .sel (.ldr 12) (.ldr 20) (.wide 0 []), .sel (.ldr 6) (.ldr 21) (.wide 0 [])]
def source39000 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .bit_and (.ref 1) (.imm 65535), .pair .eq (.ref 4) (.ref 5), .pair .ushr (.ref 2) (.imm 15), .pair .bit_and (.ref 7) (.imm 1), .pair .ushr (.ref 2) (.imm 9), .pair .bit_and (.ref 9) (.imm 1), .pair .bit_and (.ref 2) (.imm 15), .pair .eq (.ref 8) (.imm 1), .pair .eq (.ref 10) (.imm 0), .pair .eq (.ref 11) (.imm 0), .pair .gt (.ref 3) (.imm 0), .sel (.ref 15) (.imm 1) (.imm 0), .pair .eq (.ref 11) (.imm 3), .sel (.ref 17) (.imm 3) (.imm 0), .sel (.ref 14) (.ref 16) (.ref 18), .sel (.ref 13) (.ref 19) (.imm 0), .sel (.ref 12) (.ref 20) (.imm 0), .sel (.ref 6) (.ref 21) (.imm 0)]
def machineProc39000 : Proc Load := ⟨4, native39000, (.ldr 22), 192⟩
def vmProc39000 : Proc Arg := ⟨4, source39000, (.ref 22), 192⟩
theorem checked39000 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native39000 (.ldr 22) =
      (vm calls (.ref 22) source39000 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native39000 (.ldr 22)
    source39000 (.ref 22) rfl rfl
#print axioms checked39000

def native39416 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 1 []), .pair .lt (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 32767⟩]), .pair .wadd (.ldr 0) (.wide 1 []), .sel (.ldr 2) (.ldr 3) (.wide 0 []), .sel (.ldr 1) (.ldr 4) (.wide 0 [])]
def source39416 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 1), .pair .lt (.ref 0) (.imm 9223372036854775807), .pair .wadd (.ref 0) (.imm 1), .sel (.ref 2) (.ref 3) (.imm 0), .sel (.ref 1) (.ref 4) (.imm 0)]
def machineProc39416 : Proc Load := ⟨1, native39416, (.ldr 5), 64⟩
def vmProc39416 : Proc Arg := ⟨1, source39416, (.ref 5), 64⟩
theorem checked39416 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native39416 (.ldr 5) =
      (vm calls (.ref 5) source39416 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native39416 (.ldr 5)
    source39416 (.ref 5) rfl rfl
#print axioms checked39416

def native39560 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 4 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 6 []), .pair .eq (.ldr 0) (.wide 2 []), .sel (.ldr 5) (.wide 2 []) (.wide 1 []), .sel (.ldr 4) (.wide 3 []) (.ldr 6), .sel (.ldr 3) (.wide 4 []) (.ldr 7), .sel (.ldr 2) (.wide 5 []) (.ldr 8), .sel (.ldr 1) (.wide 6 []) (.ldr 9)]
def source39560 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 4), .pair .eq (.ref 0) (.imm 3), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 6), .pair .eq (.ref 0) (.imm 2), .sel (.ref 5) (.imm 2) (.imm 1), .sel (.ref 4) (.imm 3) (.ref 6), .sel (.ref 3) (.imm 4) (.ref 7), .sel (.ref 2) (.imm 5) (.ref 8), .sel (.ref 1) (.imm 6) (.ref 9)]
def machineProc39560 : Proc Load := ⟨1, native39560, (.ldr 10), 96⟩
def vmProc39560 : Proc Arg := ⟨1, source39560, (.ref 10), 96⟩
theorem checked39560 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native39560 (.ldr 10) =
      (vm calls (.ref 10) source39560 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native39560 (.ldr 10)
    source39560 (.ref 10) rfl rfl
#print axioms checked39560

def native39808 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 1) (.wide 15 []), .pair .ushr (.ldr 0) (.wide 20 []), .pair .bit_and (.ldr 3) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 21 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .eq (.ldr 6) (.wide 1 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .gt (.ldr 2) (.wide 0 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.ldr 10), .sel (.ldr 7) (.ldr 11) (.wide 0 [])]
def source39808 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 1) (.imm 15), .pair .ushr (.ref 0) (.imm 20), .pair .bit_and (.ref 3) (.imm 1), .pair .ushr (.ref 0) (.imm 21), .pair .bit_and (.ref 5) (.imm 1), .pair .eq (.ref 6) (.imm 1), .pair .eq (.ref 4) (.imm 1), .pair .gt (.ref 2) (.imm 0), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.imm 1) (.ref 10), .sel (.ref 7) (.ref 11) (.imm 0)]
def machineProc39808 : Proc Load := ⟨1, native39808, (.ldr 12), 112⟩
def vmProc39808 : Proc Arg := ⟨1, source39808, (.ref 12), 112⟩
theorem checked39808 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native39808 (.ldr 12) =
      (vm calls (.ref 12) source39808 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native39808 (.ldr 12)
    source39808 (.ref 12) rfl rfl
#print axioms checked39808

def native40064 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 2) (.wide 0 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 7) (.wide 422 []) (.wide 200 []), .sel (.ldr 6) (.wide 422 []) (.ldr 8), .sel (.ldr 5) (.wide 401 []) (.ldr 9), .sel (.ldr 4) (.wide 400 []) (.ldr 10)]
def source40064 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 2) (.imm 0), .pair .eq (.ref 3) (.imm 1), .sel (.ref 7) (.imm 422) (.imm 200), .sel (.ref 6) (.imm 422) (.ref 8), .sel (.ref 5) (.imm 401) (.ref 9), .sel (.ref 4) (.imm 400) (.ref 10)]
def machineProc40064 : Proc Load := ⟨4, native40064, (.ldr 11), 112⟩
def vmProc40064 : Proc Arg := ⟨4, source40064, (.ref 11), 112⟩
theorem checked40064 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native40064 (.ldr 11) =
      (vm calls (.ref 11) source40064 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native40064 (.ldr 11)
    source40064 (.ref 11) rfl rfl
#print axioms checked40064

def native40280 : List (Row Load) := [.pair .lt (.ldr 1) (.wide 0 []), .pair .gt (.ldr 1) (.wide 16960 [⟨1, 15⟩]), .sel (.ldr 5) (.wide 16960 [⟨1, 15⟩]) (.ldr 1), .sel (.ldr 4) (.wide 0 []) (.ldr 6), .pair .bit_and (.ldr 2) (.wide 31 []), .pair .ushr (.ldr 7) (.ldr 8), .pair .wadd (.ldr 0) (.ldr 9), .pair .lt (.ldr 3) (.ldr 10), .sel (.ldr 11) (.ldr 3) (.ldr 10)]
def source40280 : List (Row Arg) := [.pair .lt (.ref 1) (.imm 0), .pair .gt (.ref 1) (.imm 1000000), .sel (.ref 5) (.imm 1000000) (.ref 1), .sel (.ref 4) (.imm 0) (.ref 6), .pair .bit_and (.ref 2) (.imm 31), .pair .ushr (.ref 7) (.ref 8), .pair .wadd (.ref 0) (.ref 9), .pair .lt (.ref 3) (.ref 10), .sel (.ref 11) (.ref 3) (.ref 10)]
def machineProc40280 : Proc Load := ⟨4, native40280, (.ldr 12), 112⟩
def vmProc40280 : Proc Arg := ⟨4, source40280, (.ref 12), 112⟩
theorem checked40280 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native40280 (.ldr 12) =
      (vm calls (.ref 12) source40280 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native40280 (.ldr 12)
    source40280 (.ref 12) rfl rfl
#print axioms checked40280

def native40508 : List (Row Load) := [.pair .eq (.ldr 2) (.wide 1 []), .pair .eq (.ldr 2) (.wide 2 []), .sel (.ldr 4) (.wide 1 []) (.ldr 5), .pair .eq (.ldr 2) (.wide 1 []), .pair .eq (.ldr 2) (.wide 3 []), .sel (.ldr 7) (.wide 1 []) (.ldr 8), .pair .eq (.ldr 0) (.wide 2054 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .pair .eq (.ldr 0) (.wide 2048 []), .sel (.ldr 6) (.wide 2 []) (.wide 0 []), .pair .eq (.ldr 0) (.wide 34525 []), .sel (.ldr 9) (.wide 3 []) (.wide 0 []), .sel (.ldr 14) (.ldr 15) (.wide 0 []), .sel (.ldr 12) (.ldr 13) (.ldr 16), .sel (.ldr 10) (.ldr 11) (.ldr 17), .pair .lt (.ldr 1) (.wide 14 []), .pair .gt (.ldr 1) (.wide 9014 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 21) (.ldr 18) (.wide 0 []), .sel (.ldr 20) (.wide 0 []) (.ldr 22), .sel (.ldr 19) (.wide 0 []) (.ldr 23)]
def source40508 : List (Row Arg) := [.pair .eq (.ref 2) (.imm 1), .pair .eq (.ref 2) (.imm 2), .sel (.ref 4) (.imm 1) (.ref 5), .pair .eq (.ref 2) (.imm 1), .pair .eq (.ref 2) (.imm 3), .sel (.ref 7) (.imm 1) (.ref 8), .pair .eq (.ref 0) (.imm 2054), .sel (.ref 6) (.imm 1) (.imm 0), .pair .eq (.ref 0) (.imm 2048), .sel (.ref 6) (.imm 2) (.imm 0), .pair .eq (.ref 0) (.imm 34525), .sel (.ref 9) (.imm 3) (.imm 0), .sel (.ref 14) (.ref 15) (.imm 0), .sel (.ref 12) (.ref 13) (.ref 16), .sel (.ref 10) (.ref 11) (.ref 17), .pair .lt (.ref 1) (.imm 14), .pair .gt (.ref 1) (.imm 9014), .pair .eq (.ref 3) (.imm 1), .sel (.ref 21) (.ref 18) (.imm 0), .sel (.ref 20) (.imm 0) (.ref 22), .sel (.ref 19) (.imm 0) (.ref 23)]
def machineProc40508 : Proc Load := ⟨4, native40508, (.ldr 24), 208⟩
def vmProc40508 : Proc Arg := ⟨4, source40508, (.ref 24), 208⟩
theorem checked40508 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native40508 (.ldr 24) =
      (vm calls (.ref 24) source40508 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native40508 (.ldr 24)
    source40508 (.ref 24) rfl rfl
#print axioms checked40508

def native41012 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 0) (.wide 1 []), .sel (.ldr 2) (.wide 1 []) (.wide 303 []), .sel (.ldr 1) (.wide 0 []) (.ldr 3)]
def source41012 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 0) (.imm 1), .sel (.ref 2) (.imm 1) (.imm 303), .sel (.ref 1) (.imm 0) (.ref 3)]
def machineProc41012 : Proc Load := ⟨1, native41012, (.ldr 4), 48⟩
def vmProc41012 : Proc Arg := ⟨1, source41012, (.ref 4), 48⟩
theorem checked41012 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native41012 (.ldr 4) =
      (vm calls (.ref 4) source41012 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native41012 (.ldr 4)
    source41012 (.ref 4) rfl rfl
#print axioms checked41012

def native41128 : List (Row Load) := [.pair .bit_or (.ldr 2) (.ldr 3), .pair .bit_or (.ldr 1) (.ldr 4), .pair .bit_and (.ldr 0) (.wide 4109 [⟨1, 8⟩]), .pair .eq (.ldr 6) (.wide 4109 [⟨1, 8⟩]), .pair .eq (.ldr 5) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.wide 0 []), .sel (.ldr 7) (.ldr 9) (.wide 0 [])]
def source41128 : List (Row Arg) := [.pair .bit_or (.ref 2) (.ref 3), .pair .bit_or (.ref 1) (.ref 4), .pair .bit_and (.ref 0) (.imm 528397), .pair .eq (.ref 6) (.imm 528397), .pair .eq (.ref 5) (.imm 0), .sel (.ref 8) (.imm 1) (.imm 0), .sel (.ref 7) (.ref 9) (.imm 0)]
def machineProc41128 : Proc Load := ⟨4, native41128, (.ldr 10), 96⟩
def vmProc41128 : Proc Arg := ⟨4, source41128, (.ref 10), 96⟩
theorem checked41128 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native41128 (.ldr 10) =
      (vm calls (.ref 10) source41128 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native41128 (.ldr 10)
    source41128 (.ref 10) rfl rfl
#print axioms checked41128

def native41312 : List (Row Load) := [.pair .ge (.ldr 2) (.wide 1 []), .pair .le (.ldr 2) (.wide 512 []), .sel (.ldr 3) (.ldr 4) (.wide 0 []), .pair .ge (.ldr 2) (.wide 1 []), .pair .le (.ldr 2) (.wide 1024 []), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .eq (.ldr 0) (.wide 4 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 0) (.wide 2 []), .sel (.ldr 5) (.wide 200 []) (.wide 400 []), .pair .eq (.ldr 0) (.wide 5 []), .sel (.ldr 8) (.wide 200 []) (.wide 400 []), .pair .eq (.ldr 0) (.wide 3 []), .sel (.ldr 16) (.wide 200 []) (.wide 400 []), .sel (.ldr 14) (.ldr 15) (.ldr 17), .sel (.ldr 12) (.ldr 13) (.ldr 18), .sel (.ldr 11) (.wide 401 []) (.ldr 19), .sel (.ldr 10) (.wide 200 []) (.ldr 20), .sel (.ldr 9) (.wide 403 []) (.ldr 21)]
def source41312 : List (Row Arg) := [.pair .ge (.ref 2) (.imm 1), .pair .le (.ref 2) (.imm 512), .sel (.ref 3) (.ref 4) (.imm 0), .pair .ge (.ref 2) (.imm 1), .pair .le (.ref 2) (.imm 1024), .sel (.ref 6) (.ref 7) (.imm 0), .pair .eq (.ref 0) (.imm 4), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 0) (.imm 2), .sel (.ref 5) (.imm 200) (.imm 400), .pair .eq (.ref 0) (.imm 5), .sel (.ref 8) (.imm 200) (.imm 400), .pair .eq (.ref 0) (.imm 3), .sel (.ref 16) (.imm 200) (.imm 400), .sel (.ref 14) (.ref 15) (.ref 17), .sel (.ref 12) (.ref 13) (.ref 18), .sel (.ref 11) (.imm 401) (.ref 19), .sel (.ref 10) (.imm 200) (.ref 20), .sel (.ref 9) (.imm 403) (.ref 21)]
def machineProc41312 : Proc Load := ⟨3, native41312, (.ldr 22), 192⟩
def vmProc41312 : Proc Arg := ⟨3, source41312, (.ref 22), 192⟩
theorem checked41312 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native41312 (.ldr 22) =
      (vm calls (.ref 22) source41312 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native41312 (.ldr 22)
    source41312 (.ref 22) rfl rfl
#print axioms checked41312

def native41788 : List (Row Load) := [.pair .gt (.ldr 0) (.ldr 1), .sel (.ldr 2) (.ldr 0) (.ldr 1), .pair .ge (.ldr 3) (.wide 0 []), .pair .lt (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 3) (.wide 1 []), .sel (.ldr 5) (.ldr 6) (.wide 0 []), .sel (.ldr 4) (.ldr 7) (.wide 0 [])]
def source41788 : List (Row Arg) := [.pair .gt (.ref 0) (.ref 1), .sel (.ref 2) (.ref 0) (.ref 1), .pair .ge (.ref 3) (.imm 0), .pair .lt (.ref 3) (.imm 4294967295), .pair .wadd (.ref 3) (.imm 1), .sel (.ref 5) (.ref 6) (.imm 0), .sel (.ref 4) (.ref 7) (.imm 0)]
def machineProc41788 : Proc Load := ⟨2, native41788, (.ldr 8), 80⟩
def vmProc41788 : Proc Arg := ⟨2, source41788, (.ref 8), 80⟩
theorem checked41788 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native41788 (.ldr 8) =
      (vm calls (.ref 8) source41788 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native41788 (.ldr 8)
    source41788 (.ref 8) rfl rfl
#print axioms checked41788

def native41972 : List (Row Load) := [.pair .lt (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .gt (.ldr 1) (.wide 7 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .shl (.wide 1 []) (.ldr 1), .pair .bit_xor (.wide 255 []) (.ldr 7), .pair .bit_and (.ldr 6) (.ldr 8), .sel (.ldr 4) (.ldr 5) (.ldr 9), .sel (.ldr 2) (.ldr 3) (.ldr 10)]
def source41972 : List (Row Arg) := [.pair .lt (.ref 1) (.imm 0), .pair .bit_and (.ref 0) (.imm 255), .pair .gt (.ref 1) (.imm 7), .pair .bit_and (.ref 0) (.imm 255), .pair .bit_and (.ref 0) (.imm 255), .pair .shl (.imm 1) (.ref 1), .pair .bit_xor (.imm 255) (.ref 7), .pair .bit_and (.ref 6) (.ref 8), .sel (.ref 4) (.ref 5) (.ref 9), .sel (.ref 2) (.ref 3) (.ref 10)]
def machineProc41972 : Proc Load := ⟨2, native41972, (.ldr 11), 112⟩
def vmProc41972 : Proc Arg := ⟨2, source41972, (.ref 11), 112⟩
theorem checked41972 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native41972 (.ldr 11) =
      (vm calls (.ref 11) source41972 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native41972 (.ldr 11)
    source41972 (.ref 11) rfl rfl
#print axioms checked41972

def native42188 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 32768 []), .pair .le (.ldr 1) (.wide 1232 []), .sel (.ldr 3) (.wide 1 []) (.wide 0 []), .pair .eq (.ldr 0) (.wide 34560 []), .pair .ge (.ldr 1) (.wide 16 []), .sel (.ldr 6) (.wide 2 []) (.wide 0 []), .sel (.ldr 5) (.ldr 7) (.wide 0 []), .sel (.ldr 2) (.ldr 4) (.ldr 8)]
def source42188 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 32768), .pair .le (.ref 1) (.imm 1232), .sel (.ref 3) (.imm 1) (.imm 0), .pair .eq (.ref 0) (.imm 34560), .pair .ge (.ref 1) (.imm 16), .sel (.ref 6) (.imm 2) (.imm 0), .sel (.ref 5) (.ref 7) (.imm 0), .sel (.ref 2) (.ref 4) (.ref 8)]
def machineProc42188 : Proc Load := ⟨2, native42188, (.ldr 9), 96⟩
def vmProc42188 : Proc Arg := ⟨2, source42188, (.ref 9), 96⟩
theorem checked42188 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native42188 (.ldr 9) =
      (vm calls (.ref 9) source42188 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native42188 (.ldr 9)
    source42188 (.ref 9) rfl rfl
#print axioms checked42188

def native42396 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 1) (.wide 15 []), .pair .eq (.ldr 2) (.wide 15 []), .pair .eq (.ldr 2) (.wide 7 []), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 7) (.wide 65535 []), .pair .eq (.ldr 6) (.ldr 8), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 4) (.ldr 10) (.wide 0 []), .sel (.ldr 3) (.wide 2 []) (.ldr 11)]
def source42396 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 1) (.imm 15), .pair .eq (.ref 2) (.imm 15), .pair .eq (.ref 2) (.imm 7), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 5) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 7) (.imm 65535), .pair .eq (.ref 6) (.ref 8), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 4) (.ref 10) (.imm 0), .sel (.ref 3) (.imm 2) (.ref 11)]
def machineProc42396 : Proc Load := ⟨1, native42396, (.ldr 12), 112⟩
def vmProc42396 : Proc Arg := ⟨1, source42396, (.ref 12), 112⟩
theorem checked42396 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native42396 (.ldr 12) =
      (vm calls (.ref 12) source42396 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native42396 (.ldr 12)
    source42396 (.ref 12) rfl rfl
#print axioms checked42396

def native42652 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 3 []), .pair .eq (.ldr 1) (.wide 3 []), .pair .ushr (.ldr 0) (.wide 2 []), .pair .bit_and (.ldr 3) (.wide 7 []), .pair .ushr (.ldr 0) (.wide 7 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .eq (.ldr 6) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 53 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 54 []), .pair .bit_and (.ldr 10) (.wide 1 []), .pair .bit_and (.ldr 9) (.ldr 11), .pair .eq (.ldr 12) (.wide 1 []), .sel (.ldr 13) (.wide 1 []) (.wide 0 []), .sel (.ldr 7) (.ldr 14) (.wide 1 []), .pair .eq (.ldr 11) (.wide 0 []), .pair .eq (.ldr 9) (.wide 1 []), .sel (.ldr 17) (.wide 1 []) (.wide 0 []), .sel (.ldr 16) (.ldr 18) (.wide 1 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 4) (.wide 0 []), .pair .eq (.ldr 4) (.wide 2 []), .sel (.ldr 22) (.ldr 12) (.wide 0 []), .sel (.ldr 21) (.ldr 12) (.ldr 23), .sel (.ldr 20) (.wide 1 []) (.ldr 24), .pair .eq (.ldr 15) (.wide 1 []), .pair .eq (.ldr 19) (.wide 1 []), .sel (.ldr 27) (.ldr 25) (.wide 0 []), .sel (.ldr 26) (.ldr 28) (.wide 0 []), .pair .eq (.ldr 0) (.wide 0 []), .sel (.ldr 30) (.wide 1 []) (.wide 0 []), .sel (.ldr 2) (.ldr 29) (.ldr 31)]
def source42652 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 3), .pair .eq (.ref 1) (.imm 3), .pair .ushr (.ref 0) (.imm 2), .pair .bit_and (.ref 3) (.imm 7), .pair .ushr (.ref 0) (.imm 7), .pair .bit_and (.ref 5) (.imm 1), .pair .eq (.ref 6) (.imm 0), .pair .ushr (.ref 0) (.imm 53), .pair .bit_and (.ref 8) (.imm 1), .pair .ushr (.ref 0) (.imm 54), .pair .bit_and (.ref 10) (.imm 1), .pair .bit_and (.ref 9) (.ref 11), .pair .eq (.ref 12) (.imm 1), .sel (.ref 13) (.imm 1) (.imm 0), .sel (.ref 7) (.ref 14) (.imm 1), .pair .eq (.ref 11) (.imm 0), .pair .eq (.ref 9) (.imm 1), .sel (.ref 17) (.imm 1) (.imm 0), .sel (.ref 16) (.ref 18) (.imm 1), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 4) (.imm 0), .pair .eq (.ref 4) (.imm 2), .sel (.ref 22) (.ref 12) (.imm 0), .sel (.ref 21) (.ref 12) (.ref 23), .sel (.ref 20) (.imm 1) (.ref 24), .pair .eq (.ref 15) (.imm 1), .pair .eq (.ref 19) (.imm 1), .sel (.ref 27) (.ref 25) (.imm 0), .sel (.ref 26) (.ref 28) (.imm 0), .pair .eq (.ref 0) (.imm 0), .sel (.ref 30) (.imm 1) (.imm 0), .sel (.ref 2) (.ref 29) (.ref 31)]
def machineProc42652 : Proc Load := ⟨1, native42652, (.ldr 32), 272⟩
def vmProc42652 : Proc Arg := ⟨1, source42652, (.ref 32), 272⟩
theorem checked42652 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native42652 (.ldr 32) =
      (vm calls (.ref 32) source42652 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native42652 (.ldr 32)
    source42652 (.ref 32) rfl rfl
#print axioms checked42652

def native43324 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 8 []), .sel (.ldr 1) (.wide 28515 [⟨1, 29806⟩, ⟨2, 28261⟩, ⟨3, 11636⟩]) (.wide 25964 [⟨1, 26478⟩, ⟨2, 26740⟩]), .pair .bit_and (.ldr 0) (.wide 7 []), .pair .shl (.ldr 3) (.wide 3 []), .pair .ushr (.ldr 2) (.ldr 4), .pair .bit_and (.ldr 5) (.wide 255 [])]
def source43324 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 8), .sel (.ref 1) (.imm 3275364211029340003) (.imm 114849160783212), .pair .bit_and (.ref 0) (.imm 7), .pair .shl (.ref 3) (.imm 3), .pair .ushr (.ref 2) (.ref 4), .pair .bit_and (.ref 5) (.imm 255)]
def machineProc43324 : Proc Load := ⟨1, native43324, (.ldr 6), 64⟩
def vmProc43324 : Proc Arg := ⟨1, source43324, (.ref 6), 64⟩
theorem checked43324 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native43324 (.ldr 6) =
      (vm calls (.ref 6) source43324 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native43324 (.ldr 6)
    source43324 (.ref 6) rfl rfl
#print axioms checked43324

def native43480 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 28 []), .pair .bit_and (.ldr 1) (.wide 1 [])]
def source43480 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 28), .pair .bit_and (.ref 1) (.imm 1)]
def machineProc43480 : Proc Load := ⟨1, native43480, (.ldr 2), 32⟩
def vmProc43480 : Proc Arg := ⟨1, source43480, (.ref 2), 32⟩
theorem checked43480 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native43480 (.ldr 2) =
      (vm calls (.ref 2) source43480 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native43480 (.ldr 2)
    source43480 (.ref 2) rfl rfl
#print axioms checked43480

def native43540 : List (Row Load) := [.pair .bit_and (.ldr 2) (.wide 7 []), .call 14464 [(.ldr 0)], .call 33592 [(.ldr 4), (.ldr 1), (.ldr 3)], .pair .eq (.ldr 5) (.wide 200 []), .call 14464 [(.wide 33 [])], .call 33592 [(.ldr 7), (.ldr 1), (.ldr 3)], .pair .eq (.ldr 8) (.wide 200 []), .call 14464 [(.wide 35 [])], .call 33592 [(.ldr 10), (.ldr 1), (.ldr 3)], .pair .eq (.ldr 11) (.wide 200 []), .pair .eq (.ldr 0) (.wide 22 []), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 9) (.wide 1 []) (.ldr 14), .sel (.ldr 13) (.ldr 15) (.wide 0 []), .sel (.ldr 6) (.wide 1 []) (.ldr 16)]
def source43540 : List (Row Arg) := [.pair .bit_and (.ref 2) (.imm 7), .call 14464 [(.ref 0)], .call 33592 [(.ref 4), (.ref 1), (.ref 3)], .pair .eq (.ref 5) (.imm 200), .call 14464 [(.imm 33)], .call 33592 [(.ref 7), (.ref 1), (.ref 3)], .pair .eq (.ref 8) (.imm 200), .call 14464 [(.imm 35)], .call 33592 [(.ref 10), (.ref 1), (.ref 3)], .pair .eq (.ref 11) (.imm 200), .pair .eq (.ref 0) (.imm 22), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 9) (.imm 1) (.ref 14), .sel (.ref 13) (.ref 15) (.imm 0), .sel (.ref 6) (.imm 1) (.ref 16)]
def machineProc43540 : Proc Load := ⟨3, native43540, (.ldr 17), 160⟩
def vmProc43540 : Proc Arg := ⟨3, source43540, (.ref 17), 160⟩
theorem checked43540 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native43540 (.ldr 17) =
      (vm calls (.ref 17) source43540 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native43540 (.ldr 17)
    source43540 (.ref 17) rfl rfl
#print axioms checked43540

def native43888 : List (Row Load) := [.pair .ushr (.ldr 2) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 1 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 2 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .eq (.ldr 1) (.wide 80 []), .pair .eq (.ldr 1) (.wide 443 []), .sel (.ldr 10) (.wide 1 []) (.ldr 11), .pair .eq (.ldr 9) (.wide 1 []), .pair .gt (.ldr 3) (.wide 0 []), .sel (.ldr 13) (.ldr 14) (.wide 1 []), .sel (.ldr 15) (.wide 1 []) (.wide 2 []), .pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 19) (.wide 1 []) (.ldr 16), .sel (.ldr 12) (.ldr 20) (.wide 0 []), .sel (.ldr 18) (.wide 0 []) (.ldr 21), .sel (.ldr 17) (.wide 1 []) (.ldr 22)]
def source43888 : List (Row Arg) := [.pair .ushr (.ref 2) (.imm 0), .pair .bit_and (.ref 4) (.imm 1), .pair .ushr (.ref 2) (.imm 1), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 2) (.imm 2), .pair .bit_and (.ref 8) (.imm 1), .pair .eq (.ref 1) (.imm 80), .pair .eq (.ref 1) (.imm 443), .sel (.ref 10) (.imm 1) (.ref 11), .pair .eq (.ref 9) (.imm 1), .pair .gt (.ref 3) (.imm 0), .sel (.ref 13) (.ref 14) (.imm 1), .sel (.ref 15) (.imm 1) (.imm 2), .pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 5) (.imm 1), .pair .eq (.ref 7) (.imm 1), .sel (.ref 19) (.imm 1) (.ref 16), .sel (.ref 12) (.ref 20) (.imm 0), .sel (.ref 18) (.imm 0) (.ref 21), .sel (.ref 17) (.imm 1) (.ref 22)]
def machineProc43888 : Proc Load := ⟨4, native43888, (.ldr 23), 208⟩
def vmProc43888 : Proc Arg := ⟨4, source43888, (.ref 23), 208⟩
theorem checked43888 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native43888 (.ldr 23) =
      (vm calls (.ref 23) source43888 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native43888 (.ldr 23)
    source43888 (.ref 23) rfl rfl
#print axioms checked43888

def native44332 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 3) (.wide 24 []), .pair .ushr (.ldr 3) (.wide 16 []), .pair .eq (.ldr 5) (.wide 43518 []), .pair .eq (.ldr 3) (.wide 43518 [⟨1, 43518⟩]), .pair .eq (.ldr 2) (.wide 6 []), .sel (.ldr 7) (.ldr 8) (.wide 0 []), .pair .eq (.ldr 4) (.wide 0 []), .pair .eq (.ldr 4) (.wide 127 []), .pair .ge (.ldr 4) (.wide 224 []), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 3) (.ldr 13), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 6) (.ldr 15) (.wide 1 []), .sel (.ldr 14) (.wide 0 []) (.ldr 16), .sel (.ldr 12) (.wide 0 []) (.ldr 17), .sel (.ldr 11) (.wide 0 []) (.ldr 18), .sel (.ldr 10) (.wide 0 []) (.ldr 19)]
def source44332 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .ushr (.ref 3) (.imm 24), .pair .ushr (.ref 3) (.imm 16), .pair .eq (.ref 5) (.imm 43518), .pair .eq (.ref 3) (.imm 2852039166), .pair .eq (.ref 2) (.imm 6), .sel (.ref 7) (.ref 8) (.imm 0), .pair .eq (.ref 4) (.imm 0), .pair .eq (.ref 4) (.imm 127), .pair .ge (.ref 4) (.imm 224), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .eq (.ref 3) (.ref 13), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 6) (.ref 15) (.imm 1), .sel (.ref 14) (.imm 0) (.ref 16), .sel (.ref 12) (.imm 0) (.ref 17), .sel (.ref 11) (.imm 0) (.ref 18), .sel (.ref 10) (.imm 0) (.ref 19)]
def machineProc44332 : Proc Load := ⟨3, native44332, (.ldr 20), 176⟩
def vmProc44332 : Proc Arg := ⟨3, source44332, (.ref 20), 176⟩
theorem checked44332 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native44332 (.ldr 20) =
      (vm calls (.ref 20) source44332 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native44332 (.ldr 20)
    source44332 (.ref 20) rfl rfl
#print axioms checked44332

def native44752 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 8) (.wide 65535 []), .pair .gt (.ldr 9) (.wide 0 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 10) (.wide 1 []) (.ldr 11), .pair .eq (.ldr 5) (.wide 1 []), .sel (.ldr 13) (.wide 2 []) (.ldr 5), .pair .bit_or (.ldr 5) (.wide 768 []), .pair .bit_or (.ldr 5) (.wide 1792 []), .sel (.ldr 12) (.ldr 15) (.ldr 16), .sel (.ldr 13) (.wide 1793 []) (.ldr 17), .pair .bit_or (.ldr 14) (.wide 768 []), .sel (.ldr 12) (.ldr 19) (.ldr 14), .pair .eq (.ldr 1) (.wide 0 []), .call 61164 [(.ldr 14), (.ldr 7), (.ldr 9), (.ldr 3)], .sel (.ldr 21) (.ldr 22) (.ldr 20), .pair .eq (.ldr 1) (.wide 2 []), .pair .eq (.ldr 2) (.wide 3 []), .sel (.ldr 25) (.ldr 23) (.wide 1 []), .pair .eq (.ldr 2) (.wide 0 []), .pair .bit_or (.ldr 5) (.wide 1792 []), .sel (.ldr 27) (.ldr 28) (.ldr 23), .sel (.ldr 13) (.ldr 26) (.ldr 29), .sel (.ldr 24) (.ldr 18) (.ldr 30)]
def source44752 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 8) (.imm 65535), .pair .gt (.ref 9) (.imm 0), .pair .eq (.ref 7) (.imm 1), .sel (.ref 10) (.imm 1) (.ref 11), .pair .eq (.ref 5) (.imm 1), .sel (.ref 13) (.imm 2) (.ref 5), .pair .bit_or (.ref 5) (.imm 768), .pair .bit_or (.ref 5) (.imm 1792), .sel (.ref 12) (.ref 15) (.ref 16), .sel (.ref 13) (.imm 1793) (.ref 17), .pair .bit_or (.ref 14) (.imm 768), .sel (.ref 12) (.ref 19) (.ref 14), .pair .eq (.ref 1) (.imm 0), .call 61164 [(.ref 14), (.ref 7), (.ref 9), (.ref 3)], .sel (.ref 21) (.ref 22) (.ref 20), .pair .eq (.ref 1) (.imm 2), .pair .eq (.ref 2) (.imm 3), .sel (.ref 25) (.ref 23) (.imm 1), .pair .eq (.ref 2) (.imm 0), .pair .bit_or (.ref 5) (.imm 1792), .sel (.ref 27) (.ref 28) (.ref 23), .sel (.ref 13) (.ref 26) (.ref 29), .sel (.ref 24) (.ref 18) (.ref 30)]
def machineProc44752 : Proc Load := ⟨4, native44752, (.ldr 31), 272⟩
def vmProc44752 : Proc Arg := ⟨4, source44752, (.ref 31), 272⟩
theorem checked44752 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native44752 (.ldr 31) =
      (vm calls (.ref 31) source44752 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native44752 (.ldr 31)
    source44752 (.ref 31) rfl rfl
#print axioms checked44752

def native45360 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 2) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 24 []), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 8) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 40 []), .pair .bit_and (.ldr 10) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 48 []), .pair .bit_and (.ldr 12) (.wide 255 []), .pair .le (.ldr 5) (.wide 2 []), .pair .wsub (.ldr 3) (.wide 1 []), .sel (.ldr 14) (.ldr 15) (.ldr 3), .pair .wadd (.ldr 5) (.wide 9 []), .pair .wsub (.ldr 5) (.wide 3 []), .sel (.ldr 14) (.ldr 17) (.ldr 18), .pair .wmul (.ldr 16) (.wide 5243 []), .pair .shr (.ldr 20) (.wide 19 []), .pair .wmul (.wide 365 []) (.ldr 16), .pair .shr (.ldr 16) (.wide 2 []), .pair .wadd (.ldr 22) (.ldr 23), .pair .wsub (.ldr 24) (.ldr 21), .pair .shr (.ldr 21) (.wide 2 []), .pair .wadd (.ldr 25) (.ldr 26), .pair .wmul (.wide 979 []) (.ldr 19), .pair .wadd (.ldr 28) (.wide 18 []), .pair .shr (.ldr 29) (.wide 5 []), .pair .wsub (.ldr 7) (.wide 64109 [⟨1, 10⟩]), .pair .wadd (.ldr 30) (.ldr 31), .pair .wadd (.ldr 27) (.ldr 32), .pair .eq (.ldr 1) (.wide 2047 []), .sel (.ldr 34) (.wide 0 []) (.ldr 1), .pair .ge (.ldr 3) (.wide 2026 []), .pair .le (.ldr 3) (.wide 2199 []), .pair .ge (.ldr 5) (.wide 1 []), .pair .le (.ldr 5) (.wide 12 []), .pair .ge (.ldr 7) (.wide 1 []), .pair .le (.ldr 7) (.wide 31 []), .sel (.ldr 40) (.ldr 41) (.wide 0 []), .sel (.ldr 39) (.ldr 42) (.wide 0 []), .sel (.ldr 38) (.ldr 43) (.wide 0 []), .sel (.ldr 37) (.ldr 44) (.wide 0 []), .sel (.ldr 36) (.ldr 45) (.wide 0 []), .pair .le (.ldr 9) (.wide 23 []), .pair .le (.ldr 11) (.wide 59 []), .pair .le (.ldr 13) (.wide 59 []), .sel (.ldr 48) (.ldr 49) (.wide 0 []), .sel (.ldr 47) (.ldr 50) (.wide 0 []), .pair .ge (.ldr 35) (.wide 64096 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .le (.ldr 35) (.wide 1440 []), .sel (.ldr 52) (.ldr 53) (.wide 0 []), .pair .wmul (.ldr 33) (.wide 20864 [⟨1, 1⟩]), .pair .wmul (.ldr 9) (.wide 3600 []), .pair .wadd (.ldr 55) (.ldr 56), .pair .wadd (.ldr 11) (.ldr 35), .pair .wmul (.ldr 58) (.wide 60 []), .pair .wadd (.ldr 59) (.ldr 13), .pair .wadd (.ldr 57) (.ldr 60), .sel (.ldr 54) (.ldr 61) (.wide 0 []), .sel (.ldr 51) (.ldr 62) (.wide 0 []), .sel (.ldr 46) (.ldr 63) (.wide 0 [])]
def source45360 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 2) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 24), .pair .bit_and (.ref 6) (.imm 255), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 8) (.imm 255), .pair .ushr (.ref 0) (.imm 40), .pair .bit_and (.ref 10) (.imm 255), .pair .ushr (.ref 0) (.imm 48), .pair .bit_and (.ref 12) (.imm 255), .pair .le (.ref 5) (.imm 2), .pair .wsub (.ref 3) (.imm 1), .sel (.ref 14) (.ref 15) (.ref 3), .pair .wadd (.ref 5) (.imm 9), .pair .wsub (.ref 5) (.imm 3), .sel (.ref 14) (.ref 17) (.ref 18), .pair .wmul (.ref 16) (.imm 5243), .pair .shr (.ref 20) (.imm 19), .pair .wmul (.imm 365) (.ref 16), .pair .shr (.ref 16) (.imm 2), .pair .wadd (.ref 22) (.ref 23), .pair .wsub (.ref 24) (.ref 21), .pair .shr (.ref 21) (.imm 2), .pair .wadd (.ref 25) (.ref 26), .pair .wmul (.imm 979) (.ref 19), .pair .wadd (.ref 28) (.imm 18), .pair .shr (.ref 29) (.imm 5), .pair .wsub (.ref 7) (.imm 719469), .pair .wadd (.ref 30) (.ref 31), .pair .wadd (.ref 27) (.ref 32), .pair .eq (.ref 1) (.imm 2047), .sel (.ref 34) (.imm 0) (.ref 1), .pair .ge (.ref 3) (.imm 2026), .pair .le (.ref 3) (.imm 2199), .pair .ge (.ref 5) (.imm 1), .pair .le (.ref 5) (.imm 12), .pair .ge (.ref 7) (.imm 1), .pair .le (.ref 7) (.imm 31), .sel (.ref 40) (.ref 41) (.imm 0), .sel (.ref 39) (.ref 42) (.imm 0), .sel (.ref 38) (.ref 43) (.imm 0), .sel (.ref 37) (.ref 44) (.imm 0), .sel (.ref 36) (.ref 45) (.imm 0), .pair .le (.ref 9) (.imm 23), .pair .le (.ref 11) (.imm 59), .pair .le (.ref 13) (.imm 59), .sel (.ref 48) (.ref 49) (.imm 0), .sel (.ref 47) (.ref 50) (.imm 0), .pair .ge (.ref 35) (.imm 18446744073709550176), .pair .le (.ref 35) (.imm 1440), .sel (.ref 52) (.ref 53) (.imm 0), .pair .wmul (.ref 33) (.imm 86400), .pair .wmul (.ref 9) (.imm 3600), .pair .wadd (.ref 55) (.ref 56), .pair .wadd (.ref 11) (.ref 35), .pair .wmul (.ref 58) (.imm 60), .pair .wadd (.ref 59) (.ref 13), .pair .wadd (.ref 57) (.ref 60), .sel (.ref 54) (.ref 61) (.imm 0), .sel (.ref 51) (.ref 62) (.imm 0), .sel (.ref 46) (.ref 63) (.imm 0)]
def machineProc45360 : Proc Load := ⟨2, native45360, (.ldr 64), 528⟩
def vmProc45360 : Proc Arg := ⟨2, source45360, (.ref 64), 528⟩
theorem checked45360 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 528 native45360 (.ldr 64) =
      (vm calls (.ref 64) source45360 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 528 native45360 (.ldr 64)
    source45360 (.ref 64) rfl rfl
#print axioms checked45360

def native46584 : List (Row Load) := [.pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 0) (.ldr 4), .pair .bit_and (.ldr 0) (.ldr 2), .pair .bit_and (.ldr 1) (.ldr 2), .pair .eq (.ldr 6) (.ldr 7), .pair .eq (.ldr 5) (.wide 0 []), .pair .eq (.ldr 5) (.ldr 4), .sel (.ldr 10) (.wide 0 []) (.wide 1 []), .sel (.ldr 9) (.wide 0 []) (.ldr 11), .sel (.ldr 8) (.ldr 12) (.wide 0 [])]
def source46584 : List (Row Arg) := [.pair .bit_and (.ref 2) (.imm 4294967295), .pair .bit_xor (.ref 3) (.imm 4294967295), .pair .bit_and (.ref 0) (.ref 4), .pair .bit_and (.ref 0) (.ref 2), .pair .bit_and (.ref 1) (.ref 2), .pair .eq (.ref 6) (.ref 7), .pair .eq (.ref 5) (.imm 0), .pair .eq (.ref 5) (.ref 4), .sel (.ref 10) (.imm 0) (.imm 1), .sel (.ref 9) (.imm 0) (.ref 11), .sel (.ref 8) (.ref 12) (.imm 0)]
def machineProc46584 : Proc Load := ⟨3, native46584, (.ldr 13), 128⟩
def vmProc46584 : Proc Arg := ⟨3, source46584, (.ref 13), 128⟩
theorem checked46584 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native46584 (.ldr 13) =
      (vm calls (.ref 13) source46584 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native46584 (.ldr 13)
    source46584 (.ref 13) rfl rfl
#print axioms checked46584

def native46840 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .call 49284 [(.ldr 1)], .pair .wadd (.ldr 4) (.ldr 5), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .call 33332 [(.ldr 3)], .pair .wadd (.ldr 7) (.ldr 8), .pair .wadd (.ldr 6) (.ldr 9), .pair .bit_and (.ldr 10) (.wide 65535 [⟨1, 65535⟩])]
def source46840 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .call 49284 [(.ref 1)], .pair .wadd (.ref 4) (.ref 5), .pair .bit_and (.ref 2) (.imm 4294967295), .call 33332 [(.ref 3)], .pair .wadd (.ref 7) (.ref 8), .pair .wadd (.ref 6) (.ref 9), .pair .bit_and (.ref 10) (.imm 4294967295)]
def machineProc46840 : Proc Load := ⟨4, native46840, (.ldr 11), 112⟩
def vmProc46840 : Proc Arg := ⟨4, source46840, (.ref 11), 112⟩
theorem checked46840 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native46840 (.ldr 11) =
      (vm calls (.ref 11) source46840 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native46840 (.ldr 11)
    source46840 (.ref 11) rfl rfl
#print axioms checked46840

def native47020 : List (Row Load) := [.pair .wsub (.ldr 0) (.ldr 1), .pair .eq (.ldr 3) (.wide 1 []), .pair .gt (.ldr 2) (.wide 0 []), .pair .ge (.ldr 4) (.ldr 2), .sel (.ldr 7) (.wide 1 []) (.wide 0 []), .sel (.ldr 6) (.ldr 8) (.wide 0 []), .sel (.ldr 5) (.ldr 9) (.wide 0 [])]
def source47020 : List (Row Arg) := [.pair .wsub (.ref 0) (.ref 1), .pair .eq (.ref 3) (.imm 1), .pair .gt (.ref 2) (.imm 0), .pair .ge (.ref 4) (.ref 2), .sel (.ref 7) (.imm 1) (.imm 0), .sel (.ref 6) (.ref 8) (.imm 0), .sel (.ref 5) (.ref 9) (.imm 0)]
def machineProc47020 : Proc Load := ⟨4, native47020, (.ldr 10), 96⟩
def vmProc47020 : Proc Arg := ⟨4, source47020, (.ref 10), 96⟩
theorem checked47020 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native47020 (.ldr 10) =
      (vm calls (.ref 10) source47020 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native47020 (.ldr 10)
    source47020 (.ref 10) rfl rfl
#print axioms checked47020

def native47208 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65023⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 2) (.wide 57 []), .pair .bit_or (.ldr 1) (.ldr 3)]
def source47208 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 18302628885633695743), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 2) (.imm 57), .pair .bit_or (.ref 1) (.ref 3)]
def machineProc47208 : Proc Load := ⟨1, native47208, (.ldr 4), 48⟩
def vmProc47208 : Proc Arg := ⟨1, source47208, (.ref 4), 48⟩
theorem checked47208 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native47208 (.ldr 4) =
      (vm calls (.ref 4) source47208 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native47208 (.ldr 4)
    source47208 (.ref 4) rfl rfl
#print axioms checked47208

def native47312 : List (Row Load) := [.call 33468 [(.ldr 0), (.wide 65 []), (.wide 90 [])], .pair .eq (.ldr 1) (.wide 1 []), .pair .bit_or (.ldr 0) (.wide 32 []), .sel (.ldr 2) (.ldr 3) (.ldr 0)]
def source47312 : List (Row Arg) := [.call 33468 [(.ref 0), (.imm 65), (.imm 90)], .pair .eq (.ref 1) (.imm 1), .pair .bit_or (.ref 0) (.imm 32), .sel (.ref 2) (.ref 3) (.ref 0)]
def machineProc47312 : Proc Load := ⟨1, native47312, (.ldr 4), 48⟩
def vmProc47312 : Proc Arg := ⟨1, source47312, (.ref 4), 48⟩
theorem checked47312 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native47312 (.ldr 4) =
      (vm calls (.ref 4) source47312 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native47312 (.ldr 4)
    source47312 (.ref 4) rfl rfl
#print axioms checked47312

def native47424 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 1 []), .pair .le (.ldr 0) (.wide 8 []), .sel (.ldr 4) (.ldr 5) (.wide 0 []), .pair .wsub (.ldr 0) (.wide 1 []), .pair .ushr (.ldr 2) (.ldr 7), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .eq (.ldr 9) (.wide 1 []), .sel (.ldr 6) (.ldr 10) (.wide 0 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 12) (.ldr 13) (.wide 0 []), .pair .eq (.ldr 1) (.wide 3 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 18) (.wide 200 []) (.wide 401 []), .sel (.ldr 17) (.ldr 19) (.wide 405 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 21) (.wide 200 []) (.wide 401 []), .sel (.ldr 14) (.wide 200 []) (.ldr 22), .sel (.ldr 16) (.ldr 20) (.ldr 23), .sel (.ldr 11) (.ldr 24) (.wide 404 []), .sel (.ldr 15) (.wide 403 []) (.ldr 25)]
def source47424 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 1), .pair .le (.ref 0) (.imm 8), .sel (.ref 4) (.ref 5) (.imm 0), .pair .wsub (.ref 0) (.imm 1), .pair .ushr (.ref 2) (.ref 7), .pair .bit_and (.ref 8) (.imm 1), .pair .eq (.ref 9) (.imm 1), .sel (.ref 6) (.ref 10) (.imm 0), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 1), .sel (.ref 12) (.ref 13) (.imm 0), .pair .eq (.ref 1) (.imm 3), .pair .eq (.ref 0) (.imm 3), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 3) (.imm 1), .sel (.ref 18) (.imm 200) (.imm 401), .sel (.ref 17) (.ref 19) (.imm 405), .pair .eq (.ref 3) (.imm 1), .sel (.ref 21) (.imm 200) (.imm 401), .sel (.ref 14) (.imm 200) (.ref 22), .sel (.ref 16) (.ref 20) (.ref 23), .sel (.ref 11) (.ref 24) (.imm 404), .sel (.ref 15) (.imm 403) (.ref 25)]
def machineProc47424 : Proc Load := ⟨4, native47424, (.ldr 26), 224⟩
def vmProc47424 : Proc Arg := ⟨4, source47424, (.ref 26), 224⟩
theorem checked47424 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native47424 (.ldr 26) =
      (vm calls (.ref 26) source47424 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native47424 (.ldr 26)
    source47424 (.ref 26) rfl rfl
#print axioms checked47424

def native47952 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 24 []), .pair .bit_and (.ldr 5) (.wide 255 []), .pair .eq (.ldr 4) (.wide 43518 []), .pair .eq (.ldr 6) (.wide 127 []), .pair .eq (.ldr 6) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.ldr 9), .sel (.ldr 10) (.wide 0 []) (.ldr 2), .sel (.ldr 7) (.wide 0 []) (.ldr 11), .pair .eq (.ldr 1) (.wide 0 []), .sel (.ldr 13) (.wide 1 []) (.ldr 12)]
def source47952 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 3) (.imm 65535), .pair .ushr (.ref 0) (.imm 24), .pair .bit_and (.ref 5) (.imm 255), .pair .eq (.ref 4) (.imm 43518), .pair .eq (.ref 6) (.imm 127), .pair .eq (.ref 6) (.imm 0), .sel (.ref 8) (.imm 1) (.ref 9), .sel (.ref 10) (.imm 0) (.ref 2), .sel (.ref 7) (.imm 0) (.ref 11), .pair .eq (.ref 1) (.imm 0), .sel (.ref 13) (.imm 1) (.ref 12)]
def machineProc47952 : Proc Load := ⟨3, native47952, (.ldr 14), 128⟩
def vmProc47952 : Proc Arg := ⟨3, source47952, (.ref 14), 128⟩
theorem checked47952 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native47952 (.ldr 14) =
      (vm calls (.ref 14) source47952 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native47952 (.ldr 14)
    source47952 (.ref 14) rfl rfl
#print axioms checked47952

def native48228 : List (Row Load) := [.pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 7 []), .sel (.ldr 3) (.ldr 4) (.wide 0 []), .pair .ushr (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 5) (.ldr 8) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 10) (.wide 1 []) (.wide 0 []), .sel (.ldr 9) (.ldr 11) (.wide 0 [])]
def source48228 : List (Row Arg) := [.pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 7), .sel (.ref 3) (.ref 4) (.imm 0), .pair .ushr (.ref 0) (.ref 1), .pair .bit_and (.ref 6) (.imm 1), .pair .eq (.ref 7) (.imm 1), .sel (.ref 5) (.ref 8) (.imm 0), .pair .eq (.ref 2) (.imm 1), .sel (.ref 10) (.imm 1) (.imm 0), .sel (.ref 9) (.ref 11) (.imm 0)]
def machineProc48228 : Proc Load := ⟨3, native48228, (.ldr 12), 112⟩
def vmProc48228 : Proc Arg := ⟨3, source48228, (.ref 12), 112⟩
theorem checked48228 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native48228 (.ldr 12) =
      (vm calls (.ref 12) source48228 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native48228 (.ldr 12)
    source48228 (.ref 12) rfl rfl
#print axioms checked48228

def native48472 : List (Row Load) := [.pair .lt (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .gt (.ldr 1) (.wide 7 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .shl (.wide 1 []) (.ldr 1), .pair .bit_or (.ldr 6) (.ldr 7), .sel (.ldr 4) (.ldr 5) (.ldr 8), .sel (.ldr 2) (.ldr 3) (.ldr 9)]
def source48472 : List (Row Arg) := [.pair .lt (.ref 1) (.imm 0), .pair .bit_and (.ref 0) (.imm 255), .pair .gt (.ref 1) (.imm 7), .pair .bit_and (.ref 0) (.imm 255), .pair .bit_and (.ref 0) (.imm 255), .pair .shl (.imm 1) (.ref 1), .pair .bit_or (.ref 6) (.ref 7), .sel (.ref 4) (.ref 5) (.ref 8), .sel (.ref 2) (.ref 3) (.ref 9)]
def machineProc48472 : Proc Load := ⟨2, native48472, (.ldr 10), 96⟩
def vmProc48472 : Proc Arg := ⟨2, source48472, (.ref 10), 96⟩
theorem checked48472 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native48472 (.ldr 10) =
      (vm calls (.ref 10) source48472 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native48472 (.ldr 10)
    source48472 (.ref 10) rfl rfl
#print axioms checked48472

def native48672 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 0) (.wide 90 []), .sel (.ldr 2) (.wide 2 []) (.wide 3 []), .sel (.ldr 1) (.wide 1 []) (.ldr 3)]
def source48672 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 0) (.imm 90), .sel (.ref 2) (.imm 2) (.imm 3), .sel (.ref 1) (.imm 1) (.ref 3)]
def machineProc48672 : Proc Load := ⟨1, native48672, (.ldr 4), 48⟩
def vmProc48672 : Proc Arg := ⟨1, source48672, (.ref 4), 48⟩
theorem checked48672 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native48672 (.ldr 4) =
      (vm calls (.ref 4) source48672 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native48672 (.ldr 4)
    source48672 (.ref 4) rfl rfl
#print axioms checked48672

def native48788 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 4 []), .sel (.ldr 4) (.wide 3 []) (.wide 7 []), .pair .le (.ldr 2) (.wide 0 []), .pair .le (.ldr 1) (.wide 0 []), .pair .gt (.ldr 1) (.ldr 2), .pair .lt (.ldr 0) (.ldr 3), .pair .wsub (.ldr 2) (.ldr 1), .pair .gt (.ldr 0) (.ldr 10), .pair .bit_and (.ldr 0) (.ldr 5), .pair .eq (.ldr 12) (.wide 0 []), .sel (.ldr 13) (.wide 1 []) (.wide 0 []), .sel (.ldr 11) (.wide 0 []) (.ldr 14), .sel (.ldr 9) (.wide 0 []) (.ldr 15), .sel (.ldr 8) (.wide 0 []) (.ldr 16), .sel (.ldr 7) (.wide 0 []) (.ldr 17), .sel (.ldr 6) (.wide 0 []) (.ldr 18)]
def source48788 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 4), .sel (.ref 4) (.imm 3) (.imm 7), .pair .le (.ref 2) (.imm 0), .pair .le (.ref 1) (.imm 0), .pair .gt (.ref 1) (.ref 2), .pair .lt (.ref 0) (.ref 3), .pair .wsub (.ref 2) (.ref 1), .pair .gt (.ref 0) (.ref 10), .pair .bit_and (.ref 0) (.ref 5), .pair .eq (.ref 12) (.imm 0), .sel (.ref 13) (.imm 1) (.imm 0), .sel (.ref 11) (.imm 0) (.ref 14), .sel (.ref 9) (.imm 0) (.ref 15), .sel (.ref 8) (.imm 0) (.ref 16), .sel (.ref 7) (.imm 0) (.ref 17), .sel (.ref 6) (.imm 0) (.ref 18)]
def machineProc48788 : Proc Load := ⟨4, native48788, (.ldr 19), 176⟩
def vmProc48788 : Proc Arg := ⟨4, source48788, (.ref 19), 176⟩
theorem checked48788 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native48788 (.ldr 19) =
      (vm calls (.ref 19) source48788 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native48788 (.ldr 19)
    source48788 (.ref 19) rfl rfl
#print axioms checked48788

def native49168 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 2) (.ldr 3), .sel (.ldr 4) (.wide 1 []) (.wide 0 [])]
def source49168 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .eq (.ref 2) (.ref 3), .sel (.ref 4) (.imm 1) (.imm 0)]
def machineProc49168 : Proc Load := ⟨2, native49168, (.ldr 5), 64⟩
def vmProc49168 : Proc Arg := ⟨2, source49168, (.ref 5), 64⟩
theorem checked49168 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native49168 (.ldr 5) =
      (vm calls (.ref 5) source49168 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native49168 (.ldr 5)
    source49168 (.ref 5) rfl rfl
#print axioms checked49168

def native49284 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .call 63644 [(.ldr 1), (.wide 7 [])], .call 63644 [(.ldr 1), (.wide 18 [])], .pair .bit_xor (.ldr 2) (.ldr 3), .pair .ushr (.ldr 1) (.wide 3 []), .pair .bit_xor (.ldr 4) (.ldr 5)]
def source49284 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .call 63644 [(.ref 1), (.imm 7)], .call 63644 [(.ref 1), (.imm 18)], .pair .bit_xor (.ref 2) (.ref 3), .pair .ushr (.ref 1) (.imm 3), .pair .bit_xor (.ref 4) (.ref 5)]
def machineProc49284 : Proc Load := ⟨1, native49284, (.ldr 6), 64⟩
def vmProc49284 : Proc Arg := ⟨1, source49284, (.ref 6), 64⟩
theorem checked49284 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native49284 (.ldr 6) =
      (vm calls (.ref 6) source49284 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native49284 (.ldr 6)
    source49284 (.ref 6) rfl rfl
#print axioms checked49284

def native49420 : List (Row Load) := [.pair .wadd (.ldr 0) (.ldr 1), .pair .gt (.ldr 3) (.ldr 2), .pair .lt (.ldr 3) (.wide 0 []), .sel (.ldr 5) (.wide 0 []) (.ldr 3), .sel (.ldr 4) (.ldr 2) (.ldr 6)]
def source49420 : List (Row Arg) := [.pair .wadd (.ref 0) (.ref 1), .pair .gt (.ref 3) (.ref 2), .pair .lt (.ref 3) (.imm 0), .sel (.ref 5) (.imm 0) (.ref 3), .sel (.ref 4) (.ref 2) (.ref 6)]
def machineProc49420 : Proc Load := ⟨3, native49420, (.ldr 7), 80⟩
def vmProc49420 : Proc Arg := ⟨3, source49420, (.ref 7), 80⟩
theorem checked49420 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native49420 (.ldr 7) =
      (vm calls (.ref 7) source49420 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native49420 (.ldr 7)
    source49420 (.ref 7) rfl rfl
#print axioms checked49420

def native49560 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .sel (.ldr 1) (.wide 2 []) (.wide 1 [])]
def source49560 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .sel (.ref 1) (.imm 2) (.imm 1)]
def machineProc49560 : Proc Load := ⟨1, native49560, (.ldr 2), 32⟩
def vmProc49560 : Proc Arg := ⟨1, source49560, (.ref 2), 32⟩
theorem checked49560 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native49560 (.ldr 2) =
      (vm calls (.ref 2) source49560 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native49560 (.ldr 2)
    source49560 (.ref 2) rfl rfl
#print axioms checked49560

def native49632 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 1) (.wide 0 []), .pair .lt (.ldr 1) (.ldr 0), .sel (.ldr 4) (.ldr 1) (.ldr 0), .sel (.ldr 3) (.ldr 0) (.ldr 5), .sel (.ldr 2) (.ldr 1) (.ldr 6)]
def source49632 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 1) (.imm 0), .pair .lt (.ref 1) (.ref 0), .sel (.ref 4) (.ref 1) (.ref 0), .sel (.ref 3) (.ref 0) (.ref 5), .sel (.ref 2) (.ref 1) (.ref 6)]
def machineProc49632 : Proc Load := ⟨2, native49632, (.ldr 7), 80⟩
def vmProc49632 : Proc Arg := ⟨2, source49632, (.ref 7), 80⟩
theorem checked49632 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native49632 (.ldr 7) =
      (vm calls (.ref 7) source49632 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native49632 (.ldr 7)
    source49632 (.ref 7) rfl rfl
#print axioms checked49632

def native49796 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 12 []), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 15 []), .pair .ushr (.ldr 0) (.wide 48 []), .pair .bit_and (.ldr 6) (.wide 15 []), .pair .eq (.ldr 1) (.wide 32 []), .pair .eq (.ldr 1) (.wide 9 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.ldr 10), .call 33468 [(.ldr 1), (.wide 48 []), (.wide 57 [])], .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 13) (.wide 65535 []), .pair .wmul (.ldr 14) (.wide 10 []), .pair .wsub (.ldr 1) (.wide 48 []), .pair .wadd (.ldr 15) (.ldr 16), .pair .eq (.ldr 12) (.wide 1 []), .pair .lt (.ldr 7) (.wide 4 []), .pair .bit_or (.wide 4 []) (.wide 4096 []), .pair .shl (.ldr 17) (.wide 16 []), .pair .bit_or (.ldr 20) (.ldr 21), .pair .wadd (.ldr 7) (.wide 1 []), .pair .shl (.ldr 23) (.wide 48 []), .pair .bit_or (.ldr 22) (.ldr 24), .sel (.ldr 19) (.ldr 25) (.wide 15 []), .sel (.ldr 18) (.ldr 26) (.wide 15 []), .pair .eq (.ldr 11) (.wide 1 []), .pair .eq (.ldr 1) (.wide 127 []), .pair .ge (.ldr 1) (.wide 32 []), .sel (.ldr 30) (.wide 1 []) (.wide 0 []), .sel (.ldr 29) (.wide 0 []) (.ldr 31), .sel (.ldr 28) (.wide 1 []) (.ldr 32), .pair .bit_and (.ldr 0) (.wide 49152 [⟨1, 65535⟩, ⟨2, 65535⟩]), .pair .eq (.ldr 3) (.wide 1 []), .pair .gt (.ldr 7) (.wide 0 []), .pair .bit_or (.wide 5 []) (.wide 16384 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 38) (.wide 65535 []), .pair .shl (.ldr 39) (.wide 16 []), .pair .bit_or (.ldr 37) (.ldr 40), .sel (.ldr 36) (.ldr 41) (.wide 15 []), .pair .bit_or (.wide 5 []) (.ldr 34), .sel (.ldr 35) (.ldr 42) (.ldr 43), .pair .eq (.ldr 1) (.wide 13 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 11) (.wide 1 []), .pair .eq (.ldr 5) (.wide 3 []), .sel (.ldr 48) (.ldr 0) (.wide 15 []), .sel (.ldr 47) (.ldr 49) (.ldr 27), .pair .eq (.ldr 33) (.wide 1 []), .pair .bit_or (.wide 4 []) (.ldr 34), .sel (.ldr 51) (.ldr 52) (.wide 15 []), .sel (.ldr 46) (.ldr 50) (.ldr 53), .sel (.ldr 45) (.ldr 44) (.ldr 54)]
def source49796 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 12), .pair .bit_and (.ref 2) (.imm 1), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 15), .pair .ushr (.ref 0) (.imm 48), .pair .bit_and (.ref 6) (.imm 15), .pair .eq (.ref 1) (.imm 32), .pair .eq (.ref 1) (.imm 9), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.imm 1) (.ref 10), .call 33468 [(.ref 1), (.imm 48), (.imm 57)], .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 13) (.imm 65535), .pair .wmul (.ref 14) (.imm 10), .pair .wsub (.ref 1) (.imm 48), .pair .wadd (.ref 15) (.ref 16), .pair .eq (.ref 12) (.imm 1), .pair .lt (.ref 7) (.imm 4), .pair .bit_or (.imm 4) (.imm 4096), .pair .shl (.ref 17) (.imm 16), .pair .bit_or (.ref 20) (.ref 21), .pair .wadd (.ref 7) (.imm 1), .pair .shl (.ref 23) (.imm 48), .pair .bit_or (.ref 22) (.ref 24), .sel (.ref 19) (.ref 25) (.imm 15), .sel (.ref 18) (.ref 26) (.imm 15), .pair .eq (.ref 11) (.imm 1), .pair .eq (.ref 1) (.imm 127), .pair .ge (.ref 1) (.imm 32), .sel (.ref 30) (.imm 1) (.imm 0), .sel (.ref 29) (.imm 0) (.ref 31), .sel (.ref 28) (.imm 1) (.ref 32), .pair .bit_and (.ref 0) (.imm 281474976694272), .pair .eq (.ref 3) (.imm 1), .pair .gt (.ref 7) (.imm 0), .pair .bit_or (.imm 5) (.imm 16384), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 38) (.imm 65535), .pair .shl (.ref 39) (.imm 16), .pair .bit_or (.ref 37) (.ref 40), .sel (.ref 36) (.ref 41) (.imm 15), .pair .bit_or (.imm 5) (.ref 34), .sel (.ref 35) (.ref 42) (.ref 43), .pair .eq (.ref 1) (.imm 13), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 11) (.imm 1), .pair .eq (.ref 5) (.imm 3), .sel (.ref 48) (.ref 0) (.imm 15), .sel (.ref 47) (.ref 49) (.ref 27), .pair .eq (.ref 33) (.imm 1), .pair .bit_or (.imm 4) (.ref 34), .sel (.ref 51) (.ref 52) (.imm 15), .sel (.ref 46) (.ref 50) (.ref 53), .sel (.ref 45) (.ref 44) (.ref 54)]
def machineProc49796 : Proc Load := ⟨2, native49796, (.ldr 55), 464⟩
def vmProc49796 : Proc Arg := ⟨2, source49796, (.ref 55), 464⟩
theorem checked49796 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 464 native49796 (.ldr 55) =
      (vm calls (.ref 55) source49796 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 464 native49796 (.ldr 55)
    source49796 (.ref 55) rfl rfl
#print axioms checked49796

def native50876 : List (Row Load) := [.pair .gt (.ldr 0) (.wide 0 []), .pair .eq (.ldr 2) (.wide 0 []), .pair .gt (.ldr 3) (.wide 0 []), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 7) (.wide 1 []) (.wide 2 []), .sel (.ldr 6) (.ldr 8) (.wide 3 []), .sel (.ldr 5) (.ldr 9) (.wide 3 []), .sel (.ldr 4) (.wide 0 []) (.ldr 10)]
def source50876 : List (Row Arg) := [.pair .gt (.ref 0) (.imm 0), .pair .eq (.ref 2) (.imm 0), .pair .gt (.ref 3) (.imm 0), .pair .eq (.ref 1) (.imm 1), .sel (.ref 7) (.imm 1) (.imm 2), .sel (.ref 6) (.ref 8) (.imm 3), .sel (.ref 5) (.ref 9) (.imm 3), .sel (.ref 4) (.imm 0) (.ref 10)]
def machineProc50876 : Proc Load := ⟨4, native50876, (.ldr 11), 112⟩
def vmProc50876 : Proc Arg := ⟨4, source50876, (.ref 11), 112⟩
theorem checked50876 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native50876 (.ldr 11) =
      (vm calls (.ref 11) source50876 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native50876 (.ldr 11)
    source50876 (.ref 11) rfl rfl
#print axioms checked50876

def native51092 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 1 []), .pair .ge (.ldr 0) (.wide 0 [⟨1, 2⟩]), .pair .le (.ldr 0) (.wide 65528 [⟨1, 5⟩]), .pair .bit_and (.ldr 0) (.wide 7 []), .pair .eq (.ldr 5) (.wide 0 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 4) (.ldr 7) (.wide 0 []), .sel (.ldr 3) (.ldr 8) (.wide 0 []), .sel (.ldr 2) (.ldr 9) (.wide 0 [])]
def source51092 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 1), .pair .ge (.ref 0) (.imm 131072), .pair .le (.ref 0) (.imm 393208), .pair .bit_and (.ref 0) (.imm 7), .pair .eq (.ref 5) (.imm 0), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 4) (.ref 7) (.imm 0), .sel (.ref 3) (.ref 8) (.imm 0), .sel (.ref 2) (.ref 9) (.imm 0)]
def machineProc51092 : Proc Load := ⟨2, native51092, (.ldr 10), 96⟩
def vmProc51092 : Proc Arg := ⟨2, source51092, (.ref 10), 96⟩
theorem checked51092 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native51092 (.ldr 10) =
      (vm calls (.ref 10) source51092 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native51092 (.ldr 10)
    source51092 (.ref 10) rfl rfl
#print axioms checked51092

def native51324 : List (Row Load) := [.pair .ge (.ldr 3) (.wide 0 []), .pair .le (.ldr 3) (.wide 0 [⟨1, 94⟩]), .pair .bit_and (.ldr 3) (.wide 7 []), .pair .eq (.ldr 6) (.wide 0 []), .sel (.ldr 5) (.ldr 7) (.wide 0 []), .sel (.ldr 4) (.ldr 8) (.wide 0 []), .pair .ge (.ldr 0) (.wide 0 []), .pair .le (.ldr 0) (.ldr 3), .pair .bit_and (.ldr 0) (.wide 7 []), .pair .eq (.ldr 12) (.wide 0 []), .sel (.ldr 11) (.ldr 13) (.wide 0 []), .sel (.ldr 10) (.ldr 14) (.wide 0 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.ldr 2), .sel (.ldr 16) (.ldr 17) (.wide 0 []), .pair .wsub (.ldr 3) (.ldr 0), .pair .le (.ldr 1) (.ldr 19), .sel (.ldr 20) (.wide 1 []) (.wide 0 []), .sel (.ldr 18) (.ldr 21) (.wide 0 []), .sel (.ldr 15) (.ldr 22) (.wide 0 []), .sel (.ldr 9) (.ldr 23) (.wide 0 [])]
def source51324 : List (Row Arg) := [.pair .ge (.ref 3) (.imm 0), .pair .le (.ref 3) (.imm 6160384), .pair .bit_and (.ref 3) (.imm 7), .pair .eq (.ref 6) (.imm 0), .sel (.ref 5) (.ref 7) (.imm 0), .sel (.ref 4) (.ref 8) (.imm 0), .pair .ge (.ref 0) (.imm 0), .pair .le (.ref 0) (.ref 3), .pair .bit_and (.ref 0) (.imm 7), .pair .eq (.ref 12) (.imm 0), .sel (.ref 11) (.ref 13) (.imm 0), .sel (.ref 10) (.ref 14) (.imm 0), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.ref 2), .sel (.ref 16) (.ref 17) (.imm 0), .pair .wsub (.ref 3) (.ref 0), .pair .le (.ref 1) (.ref 19), .sel (.ref 20) (.imm 1) (.imm 0), .sel (.ref 18) (.ref 21) (.imm 0), .sel (.ref 15) (.ref 22) (.imm 0), .sel (.ref 9) (.ref 23) (.imm 0)]
def machineProc51324 : Proc Load := ⟨4, native51324, (.ldr 24), 208⟩
def vmProc51324 : Proc Arg := ⟨4, source51324, (.ref 24), 208⟩
theorem checked51324 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native51324 (.ldr 24) =
      (vm calls (.ref 24) source51324 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native51324 (.ldr 24)
    source51324 (.ref 24) rfl rfl
#print axioms checked51324

def native51812 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 68 []), .pair .eq (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 0) (.wide 136 []), .pair .eq (.ldr 3) (.wide 0 []), .sel (.ldr 4) (.wide 0 []) (.wide 1 []), .sel (.ldr 2) (.ldr 5) (.wide 0 [])]
def source51812 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 68), .pair .eq (.ref 1) (.imm 0), .pair .bit_and (.ref 0) (.imm 136), .pair .eq (.ref 3) (.imm 0), .sel (.ref 4) (.imm 0) (.imm 1), .sel (.ref 2) (.ref 5) (.imm 0)]
def machineProc51812 : Proc Load := ⟨1, native51812, (.ldr 6), 64⟩
def vmProc51812 : Proc Arg := ⟨1, source51812, (.ref 6), 64⟩
theorem checked51812 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native51812 (.ldr 6) =
      (vm calls (.ref 6) source51812 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native51812 (.ldr 6)
    source51812 (.ref 6) rfl rfl
#print axioms checked51812

def native51960 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 3) (.wide 255 []), .pair .lt (.ldr 4) (.wide 5 []), .sel (.ldr 5) (.ldr 4) (.wide 5 []), .pair .le (.ldr 2) (.wide 0 []), .pair .ushr (.ldr 2) (.wide 2 []), .pair .shl (.ldr 8) (.ldr 6), .pair .lt (.ldr 1) (.ldr 9), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 11) (.wide 255 []), .pair .ge (.ldr 4) (.ldr 12), .sel (.ldr 13) (.wide 2 []) (.wide 1 []), .sel (.ldr 10) (.wide 0 []) (.ldr 14), .sel (.ldr 7) (.wide 0 []) (.ldr 15)]
def source51960 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 3) (.imm 255), .pair .lt (.ref 4) (.imm 5), .sel (.ref 5) (.ref 4) (.imm 5), .pair .le (.ref 2) (.imm 0), .pair .ushr (.ref 2) (.imm 2), .pair .shl (.ref 8) (.ref 6), .pair .lt (.ref 1) (.ref 9), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 11) (.imm 255), .pair .ge (.ref 4) (.ref 12), .sel (.ref 13) (.imm 2) (.imm 1), .sel (.ref 10) (.imm 0) (.ref 14), .sel (.ref 7) (.imm 0) (.ref 15)]
def machineProc51960 : Proc Load := ⟨3, native51960, (.ldr 16), 144⟩
def vmProc51960 : Proc Arg := ⟨3, source51960, (.ref 16), 144⟩
theorem checked51960 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native51960 (.ldr 16) =
      (vm calls (.ref 16) source51960 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native51960 (.ldr 16)
    source51960 (.ref 16) rfl rfl
#print axioms checked51960

def native52268 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 2) (.wide 255 []), .pair .eq (.ldr 3) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .ge (.ldr 6) (.wide 24 []), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 8) (.wide 3 []), .pair .eq (.ldr 9) (.wide 3 []), .sel (.ldr 7) (.ldr 10) (.wide 0 []), .sel (.ldr 4) (.ldr 11) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 3 []), .pair .bit_and (.ldr 13) (.wide 3 []), .pair .eq (.ldr 14) (.wide 2 []), .pair .ushr (.ldr 1) (.wide 5 []), .pair .bit_and (.ldr 16) (.wide 1 []), .pair .eq (.ldr 17) (.wide 0 []), .sel (.ldr 15) (.ldr 18) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 6 []), .pair .bit_and (.ldr 20) (.wide 1 []), .pair .eq (.ldr 21) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 2 []), .pair .bit_and (.ldr 23) (.wide 1 []), .pair .eq (.ldr 24) (.wide 1 []), .sel (.ldr 19) (.wide 2 []) (.wide 0 []), .pair .eq (.ldr 14) (.wide 0 []), .sel (.ldr 27) (.wide 0 []) (.wide 1 []), .sel (.ldr 25) (.ldr 26) (.ldr 28), .sel (.ldr 22) (.wide 0 []) (.ldr 29), .sel (.ldr 12) (.ldr 30) (.wide 0 [])]
def source52268 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 2) (.imm 255), .pair .eq (.ref 3) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 5) (.imm 65535), .pair .ge (.ref 6) (.imm 24), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 8) (.imm 3), .pair .eq (.ref 9) (.imm 3), .sel (.ref 7) (.ref 10) (.imm 0), .sel (.ref 4) (.ref 11) (.imm 0), .pair .ushr (.ref 1) (.imm 3), .pair .bit_and (.ref 13) (.imm 3), .pair .eq (.ref 14) (.imm 2), .pair .ushr (.ref 1) (.imm 5), .pair .bit_and (.ref 16) (.imm 1), .pair .eq (.ref 17) (.imm 0), .sel (.ref 15) (.ref 18) (.imm 0), .pair .ushr (.ref 1) (.imm 6), .pair .bit_and (.ref 20) (.imm 1), .pair .eq (.ref 21) (.imm 1), .pair .ushr (.ref 1) (.imm 2), .pair .bit_and (.ref 23) (.imm 1), .pair .eq (.ref 24) (.imm 1), .sel (.ref 19) (.imm 2) (.imm 0), .pair .eq (.ref 14) (.imm 0), .sel (.ref 27) (.imm 0) (.imm 1), .sel (.ref 25) (.ref 26) (.ref 28), .sel (.ref 22) (.imm 0) (.ref 29), .sel (.ref 12) (.ref 30) (.imm 0)]
def machineProc52268 : Proc Load := ⟨2, native52268, (.ldr 31), 272⟩
def vmProc52268 : Proc Arg := ⟨2, source52268, (.ref 31), 272⟩
theorem checked52268 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native52268 (.ldr 31) =
      (vm calls (.ref 31) source52268 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native52268 (.ldr 31)
    source52268 (.ref 31) rfl rfl
#print axioms checked52268

def native52876 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 24 []), .pair .eq (.ldr 2) (.wide 0 []), .pair .eq (.ldr 2) (.wide 127 []), .pair .ge (.ldr 2) (.wide 224 []), .pair .ushr (.ldr 1) (.wide 16 []), .pair .eq (.ldr 6) (.wide 43518 []), .sel (.ldr 7) (.wide 0 []) (.wide 1 []), .sel (.ldr 5) (.wide 0 []) (.ldr 8), .sel (.ldr 4) (.wide 0 []) (.ldr 9), .sel (.ldr 3) (.wide 0 []) (.ldr 10)]
def source52876 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 24), .pair .eq (.ref 2) (.imm 0), .pair .eq (.ref 2) (.imm 127), .pair .ge (.ref 2) (.imm 224), .pair .ushr (.ref 1) (.imm 16), .pair .eq (.ref 6) (.imm 43518), .sel (.ref 7) (.imm 0) (.imm 1), .sel (.ref 5) (.imm 0) (.ref 8), .sel (.ref 4) (.imm 0) (.ref 9), .sel (.ref 3) (.imm 0) (.ref 10)]
def machineProc52876 : Proc Load := ⟨1, native52876, (.ldr 11), 112⟩
def vmProc52876 : Proc Arg := ⟨1, source52876, (.ref 11), 112⟩
theorem checked52876 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native52876 (.ldr 11) =
      (vm calls (.ref 11) source52876 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native52876 (.ldr 11)
    source52876 (.ref 11) rfl rfl
#print axioms checked52876

def native53132 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 15 []), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 48 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .call 66456 [(.ldr 0)], .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 5) (.ldr 6), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.ldr 10) (.wide 0 []), .sel (.ldr 7) (.ldr 11) (.wide 0 [])]
def source53132 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 15), .pair .bit_and (.ref 2) (.imm 1), .pair .ushr (.ref 0) (.imm 48), .pair .bit_and (.ref 4) (.imm 65535), .call 66456 [(.ref 0)], .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 5) (.ref 6), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.ref 10) (.imm 0), .sel (.ref 7) (.ref 11) (.imm 0)]
def machineProc53132 : Proc Load := ⟨2, native53132, (.ldr 12), 112⟩
def vmProc53132 : Proc Arg := ⟨2, source53132, (.ref 12), 112⟩
theorem checked53132 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native53132 (.ldr 12) =
      (vm calls (.ref 12) source53132 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native53132 (.ldr 12)
    source53132 (.ref 12) rfl rfl
#print axioms checked53132

def native53376 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 65535 []), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 8) (.wide 255 []), .pair .ushr (.ldr 1) (.wide 8 []), .pair .bit_and (.ldr 10) (.wide 7 []), .pair .eq (.ldr 11) (.wide 5 []), .call 7168 [(.ldr 2), (.ldr 3)], .pair .ushr (.ldr 2) (.wide 32 []), .call 44332 [(.ldr 14), (.ldr 3), (.ldr 9)], .pair .bit_and (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 16) (.wide 0 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 18) (.ldr 16), .pair .ushr (.ldr 1) (.wide 11 []), .pair .bit_and (.ldr 20) (.wide 1 []), .pair .eq (.ldr 21) (.wide 0 []), .sel (.ldr 22) (.wide 1 []) (.wide 0 []), .sel (.ldr 19) (.ldr 23) (.wide 0 []), .sel (.ldr 17) (.wide 0 []) (.ldr 24), .pair .eq (.ldr 9) (.wide 17 []), .pair .eq (.ldr 13) (.wide 1 []), .sel (.ldr 27) (.wide 17 []) (.wide 0 []), .pair .eq (.ldr 25) (.wide 1 []), .pair .eq (.ldr 9) (.wide 1 []), .pair .eq (.ldr 9) (.wide 6 []), .sel (.ldr 31) (.wide 6 []) (.wide 0 []), .sel (.ldr 30) (.wide 1 []) (.ldr 32), .sel (.ldr 29) (.ldr 33) (.wide 0 []), .sel (.ldr 26) (.ldr 28) (.ldr 34), .pair .eq (.ldr 5) (.wide 69 []), .pair .ge (.ldr 7) (.wide 20 []), .pair .eq (.ldr 15) (.wide 1 []), .sel (.ldr 38) (.ldr 35) (.wide 0 []), .sel (.ldr 12) (.ldr 39) (.wide 0 []), .sel (.ldr 37) (.ldr 40) (.wide 0 []), .sel (.ldr 36) (.ldr 41) (.wide 0 [])]
def source53376 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 6) (.imm 65535), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 8) (.imm 255), .pair .ushr (.ref 1) (.imm 8), .pair .bit_and (.ref 10) (.imm 7), .pair .eq (.ref 11) (.imm 5), .call 7168 [(.ref 2), (.ref 3)], .pair .ushr (.ref 2) (.imm 32), .call 44332 [(.ref 14), (.ref 3), (.ref 9)], .pair .bit_and (.ref 3) (.imm 4294967295), .pair .eq (.ref 16) (.imm 0), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .eq (.ref 18) (.ref 16), .pair .ushr (.ref 1) (.imm 11), .pair .bit_and (.ref 20) (.imm 1), .pair .eq (.ref 21) (.imm 0), .sel (.ref 22) (.imm 1) (.imm 0), .sel (.ref 19) (.ref 23) (.imm 0), .sel (.ref 17) (.imm 0) (.ref 24), .pair .eq (.ref 9) (.imm 17), .pair .eq (.ref 13) (.imm 1), .sel (.ref 27) (.imm 17) (.imm 0), .pair .eq (.ref 25) (.imm 1), .pair .eq (.ref 9) (.imm 1), .pair .eq (.ref 9) (.imm 6), .sel (.ref 31) (.imm 6) (.imm 0), .sel (.ref 30) (.imm 1) (.ref 32), .sel (.ref 29) (.ref 33) (.imm 0), .sel (.ref 26) (.ref 28) (.ref 34), .pair .eq (.ref 5) (.imm 69), .pair .ge (.ref 7) (.imm 20), .pair .eq (.ref 15) (.imm 1), .sel (.ref 38) (.ref 35) (.imm 0), .sel (.ref 12) (.ref 39) (.imm 0), .sel (.ref 37) (.ref 40) (.imm 0), .sel (.ref 36) (.ref 41) (.imm 0)]
def machineProc53376 : Proc Load := ⟨4, native53376, (.ldr 42), 352⟩
def vmProc53376 : Proc Arg := ⟨4, source53376, (.ref 42), 352⟩
theorem checked53376 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 352 native53376 (.ldr 42) =
      (vm calls (.ref 42) source53376 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 352 native53376 (.ldr 42)
    source53376 (.ref 42) rfl rfl
#print axioms checked53376

def native54204 : List (Row Load) := [.pair .shl (.wide 1 []) (.wide 53 []), .pair .shl (.wide 1 []) (.wide 54 []), .pair .bit_or (.ldr 1) (.ldr 2), .pair .bit_or (.wide 1799 []) (.wide 128 []), .pair .bit_or (.ldr 4) (.ldr 2), .pair .bit_or (.wide 1799 []) (.wide 128 []), .pair .bit_or (.ldr 6) (.ldr 3), .pair .bit_or (.wide 1799 []) (.ldr 3), .pair .bit_or (.wide 1027 []) (.ldr 3), .pair .bit_or (.wide 1799 []) (.wide 192 []), .pair .bit_or (.ldr 10) (.ldr 1), .pair .bit_or (.wide 1799 []) (.wide 64 []), .pair .bit_or (.ldr 12) (.ldr 3), .pair .bit_or (.wide 1803 []) (.ldr 3), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .eq (.ldr 0) (.wide 4 []), .pair .eq (.ldr 0) (.wide 5 []), .pair .eq (.ldr 0) (.wide 6 []), .pair .eq (.ldr 0) (.wide 7 []), .sel (.ldr 21) (.ldr 14) (.wide 0 []), .sel (.ldr 20) (.ldr 13) (.ldr 22), .sel (.ldr 19) (.ldr 11) (.ldr 23), .sel (.ldr 18) (.ldr 9) (.ldr 24), .sel (.ldr 17) (.ldr 8) (.ldr 25), .sel (.ldr 16) (.ldr 7) (.ldr 26), .sel (.ldr 15) (.ldr 5) (.ldr 27)]
def source54204 : List (Row Arg) := [.pair .shl (.imm 1) (.imm 53), .pair .shl (.imm 1) (.imm 54), .pair .bit_or (.ref 1) (.ref 2), .pair .bit_or (.imm 1799) (.imm 128), .pair .bit_or (.ref 4) (.ref 2), .pair .bit_or (.imm 1799) (.imm 128), .pair .bit_or (.ref 6) (.ref 3), .pair .bit_or (.imm 1799) (.ref 3), .pair .bit_or (.imm 1027) (.ref 3), .pair .bit_or (.imm 1799) (.imm 192), .pair .bit_or (.ref 10) (.ref 1), .pair .bit_or (.imm 1799) (.imm 64), .pair .bit_or (.ref 12) (.ref 3), .pair .bit_or (.imm 1803) (.ref 3), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 0) (.imm 3), .pair .eq (.ref 0) (.imm 4), .pair .eq (.ref 0) (.imm 5), .pair .eq (.ref 0) (.imm 6), .pair .eq (.ref 0) (.imm 7), .sel (.ref 21) (.ref 14) (.imm 0), .sel (.ref 20) (.ref 13) (.ref 22), .sel (.ref 19) (.ref 11) (.ref 23), .sel (.ref 18) (.ref 9) (.ref 24), .sel (.ref 17) (.ref 8) (.ref 25), .sel (.ref 16) (.ref 7) (.ref 26), .sel (.ref 15) (.ref 5) (.ref 27)]
def machineProc54204 : Proc Load := ⟨1, native54204, (.ldr 28), 240⟩
def vmProc54204 : Proc Arg := ⟨1, source54204, (.ref 28), 240⟩
theorem checked54204 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native54204 (.ldr 28) =
      (vm calls (.ref 28) source54204 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native54204 (.ldr 28)
    source54204 (.ref 28) rfl rfl
#print axioms checked54204

def native54764 : List (Row Load) := [.pair .bit_and (.wide 0 []) (.wide 255 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 1 []) (.wide 255 []), .pair .shl (.ldr 1) (.wide 8 []), .pair .bit_or (.ldr 0) (.ldr 2), .pair .bit_and (.ldr 3) (.wide 65535 [⟨1, 61695⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 1 []) (.wide 15 []), .pair .shl (.ldr 5) (.wide 24 []), .pair .bit_or (.ldr 4) (.ldr 6), .pair .bit_and (.ldr 7) (.wide 65535 [⟨1, 4095⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 1 []) (.wide 15 []), .pair .shl (.ldr 9) (.wide 28 []), .pair .bit_or (.ldr 8) (.ldr 10), .pair .bit_and (.ldr 11) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65280⟩]), .pair .bit_and (.wide 4 []) (.wide 255 []), .pair .shl (.ldr 13) (.wide 48 []), .pair .bit_or (.ldr 12) (.ldr 14), .pair .bit_and (.ldr 15) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65023⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 17) (.wide 57 []), .pair .bit_or (.ldr 16) (.ldr 18), .pair .bit_and (.ldr 19) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 61439⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 21) (.wide 60 []), .pair .bit_or (.ldr 20) (.ldr 22), .pair .bit_and (.ldr 23) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 57343⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 25) (.wide 61 []), .pair .bit_or (.ldr 24) (.ldr 26)]
def source54764 : List (Row Arg) := [.pair .bit_and (.imm 0) (.imm 18446744073709486335), .pair .bit_and (.imm 1) (.imm 255), .pair .shl (.ref 1) (.imm 8), .pair .bit_or (.ref 0) (.ref 2), .pair .bit_and (.ref 3) (.imm 18446744073457893375), .pair .bit_and (.imm 1) (.imm 15), .pair .shl (.ref 5) (.imm 24), .pair .bit_or (.ref 4) (.ref 6), .pair .bit_and (.ref 7) (.imm 18446744069683019775), .pair .bit_and (.imm 1) (.imm 15), .pair .shl (.ref 9) (.imm 28), .pair .bit_or (.ref 8) (.ref 10), .pair .bit_and (.ref 11) (.imm 18374967954648334335), .pair .bit_and (.imm 4) (.imm 255), .pair .shl (.ref 13) (.imm 48), .pair .bit_or (.ref 12) (.ref 14), .pair .bit_and (.ref 15) (.imm 18302628885633695743), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 17) (.imm 57), .pair .bit_or (.ref 16) (.ref 18), .pair .bit_and (.ref 19) (.imm 17293822569102704639), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 21) (.imm 60), .pair .bit_or (.ref 20) (.ref 22), .pair .bit_and (.ref 23) (.imm 16140901064495857663), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 25) (.imm 61), .pair .bit_or (.ref 24) (.ref 26)]
def machineProc54764 : Proc Load := ⟨0, native54764, (.ldr 27), 240⟩
def vmProc54764 : Proc Arg := ⟨0, source54764, (.ref 27), 240⟩
theorem checked54764 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native54764 (.ldr 27) =
      (vm calls (.ref 27) source54764 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native54764 (.ldr 27)
    source54764 (.ref 27) rfl rfl
#print axioms checked54764

def native55320 : List (Row Load) := [.pair .wsub (.ldr 1) (.wide 48 []), .pair .ge (.ldr 2) (.wide 0 []), .pair .le (.ldr 2) (.wide 9 []), .sel (.ldr 3) (.ldr 4) (.wide 0 []), .pair .ge (.ldr 0) (.wide 0 []), .pair .lt (.ldr 0) (.wide 59392 [⟨1, 18550⟩, ⟨2, 23⟩]), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .wmul (.ldr 0) (.wide 10 []), .pair .wadd (.ldr 9) (.ldr 2), .sel (.ldr 8) (.ldr 10) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .sel (.ldr 5) (.ldr 11) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩])]
def source55320 : List (Row Arg) := [.pair .wsub (.ref 1) (.imm 48), .pair .ge (.ref 2) (.imm 0), .pair .le (.ref 2) (.imm 9), .sel (.ref 3) (.ref 4) (.imm 0), .pair .ge (.ref 0) (.imm 0), .pair .lt (.ref 0) (.imm 100000000000), .sel (.ref 6) (.ref 7) (.imm 0), .pair .wmul (.ref 0) (.imm 10), .pair .wadd (.ref 9) (.ref 2), .sel (.ref 8) (.ref 10) (.imm 18446744073709551615), .sel (.ref 5) (.ref 11) (.imm 18446744073709551615)]
def machineProc55320 : Proc Load := ⟨2, native55320, (.ldr 12), 112⟩
def vmProc55320 : Proc Arg := ⟨2, source55320, (.ref 12), 112⟩
theorem checked55320 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native55320 (.ldr 12) =
      (vm calls (.ref 12) source55320 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native55320 (.ldr 12)
    source55320 (.ref 12) rfl rfl
#print axioms checked55320

def native55608 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .sel (.ldr 1) (.wide 1 []) (.wide 0 [])]
def source55608 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .sel (.ref 1) (.imm 1) (.imm 0)]
def machineProc55608 : Proc Load := ⟨1, native55608, (.ldr 2), 32⟩
def vmProc55608 : Proc Arg := ⟨1, source55608, (.ref 2), 32⟩
theorem checked55608 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native55608 (.ldr 2) =
      (vm calls (.ref 2) source55608 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native55608 (.ldr 2)
    source55608 (.ref 2) rfl rfl
#print axioms checked55608

def native55680 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 4) (.ldr 5) (.wide 0 []), .pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 3) (.wide 2 []), .sel (.ldr 7) (.ldr 8) (.wide 0 []), .pair .eq (.ldr 0) (.wide 64 []), .pair .eq (.ldr 0) (.wide 21 []), .pair .eq (.ldr 2) (.wide 0 []), .sel (.ldr 12) (.wide 1 []) (.wide 2 []), .pair .eq (.ldr 0) (.wide 50 []), .sel (.ldr 14) (.wide 3 []) (.wide 2 []), .sel (.ldr 11) (.ldr 13) (.ldr 15), .sel (.ldr 9) (.wide 4 []) (.wide 7 []), .sel (.ldr 6) (.ldr 16) (.ldr 17), .sel (.ldr 10) (.wide 7 []) (.ldr 18)]
def source55680 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 3) (.imm 1), .sel (.ref 4) (.ref 5) (.imm 0), .pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 3) (.imm 2), .sel (.ref 7) (.ref 8) (.imm 0), .pair .eq (.ref 0) (.imm 64), .pair .eq (.ref 0) (.imm 21), .pair .eq (.ref 2) (.imm 0), .sel (.ref 12) (.imm 1) (.imm 2), .pair .eq (.ref 0) (.imm 50), .sel (.ref 14) (.imm 3) (.imm 2), .sel (.ref 11) (.ref 13) (.ref 15), .sel (.ref 9) (.imm 4) (.imm 7), .sel (.ref 6) (.ref 16) (.ref 17), .sel (.ref 10) (.imm 7) (.ref 18)]
def machineProc55680 : Proc Load := ⟨4, native55680, (.ldr 19), 176⟩
def vmProc55680 : Proc Arg := ⟨4, source55680, (.ref 19), 176⟩
theorem checked55680 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native55680 (.ldr 19) =
      (vm calls (.ref 19) source55680 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native55680 (.ldr 19)
    source55680 (.ref 19) rfl rfl
#print axioms checked55680

def native56072 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 7) (.wide 0 [⟨1, 1⟩]), .pair .ge (.ldr 5) (.wide 92 []), .pair .le (.ldr 5) (.wide 512 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 2 []), .pair .eq (.ldr 3) (.wide 128 [⟨2, 128⟩]), .sel (.ldr 13) (.wide 1 []) (.wide 0 []), .sel (.ldr 12) (.ldr 14) (.wide 0 []), .sel (.ldr 11) (.ldr 15) (.wide 0 []), .sel (.ldr 10) (.ldr 16) (.wide 0 []), .sel (.ldr 9) (.ldr 17) (.wide 0 []), .sel (.ldr 8) (.ldr 18) (.wide 0 [])]
def source56072 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 4) (.imm 4294967295), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 6) (.imm 4294967295), .pair .eq (.ref 7) (.imm 65536), .pair .ge (.ref 5) (.imm 92), .pair .le (.ref 5) (.imm 512), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 2), .pair .eq (.ref 3) (.imm 549755814016), .sel (.ref 13) (.imm 1) (.imm 0), .sel (.ref 12) (.ref 14) (.imm 0), .sel (.ref 11) (.ref 15) (.imm 0), .sel (.ref 10) (.ref 16) (.imm 0), .sel (.ref 9) (.ref 17) (.imm 0), .sel (.ref 8) (.ref 18) (.imm 0)]
def machineProc56072 : Proc Load := ⟨4, native56072, (.ldr 19), 176⟩
def vmProc56072 : Proc Arg := ⟨4, source56072, (.ref 19), 176⟩
theorem checked56072 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native56072 (.ldr 19) =
      (vm calls (.ref 19) source56072 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native56072 (.ldr 19)
    source56072 (.ref 19) rfl rfl
#print axioms checked56072

def native56456 : List (Row Load) := [.pair .eq (.ldr 0) (.ldr 1), .pair .eq (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩]), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .eq (.ldr 5) (.wide 13107 []), .sel (.ldr 6) (.wide 3 []) (.wide 0 []), .sel (.ldr 3) (.wide 2 []) (.ldr 7), .sel (.ldr 2) (.wide 1 []) (.ldr 8)]
def source56456 : List (Row Arg) := [.pair .eq (.ref 0) (.ref 1), .pair .eq (.ref 0) (.imm 281474976710655), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 4) (.imm 65535), .pair .eq (.ref 5) (.imm 13107), .sel (.ref 6) (.imm 3) (.imm 0), .sel (.ref 3) (.imm 2) (.ref 7), .sel (.ref 2) (.imm 1) (.ref 8)]
def machineProc56456 : Proc Load := ⟨2, native56456, (.ldr 9), 96⟩
def vmProc56456 : Proc Arg := ⟨2, source56456, (.ref 9), 96⟩
theorem checked56456 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native56456 (.ldr 9) =
      (vm calls (.ref 9) source56456 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native56456 (.ldr 9)
    source56456 (.ref 9) rfl rfl
#print axioms checked56456

def native56660 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 2 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .eq (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 3 []), .pair .bit_and (.ldr 10) (.wide 1 []), .pair .eq (.ldr 11) (.wide 1 []), .sel (.ldr 9) (.ldr 12) (.wide 0 []), .sel (.ldr 6) (.ldr 13) (.wide 0 []), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .eq (.ldr 15) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 4 []), .pair .bit_and (.ldr 17) (.wide 1 []), .pair .eq (.ldr 18) (.wide 1 []), .sel (.ldr 16) (.ldr 19) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 8 []), .pair .bit_and (.ldr 21) (.wide 255 []), .pair .le (.ldr 22) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 16 []), .pair .bit_and (.ldr 24) (.wide 255 []), .pair .le (.ldr 25) (.wide 1 []), .sel (.ldr 23) (.ldr 26) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 28) (.wide 1 []), .pair .eq (.ldr 29) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 31) (.wide 1 []), .pair .eq (.ldr 32) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 5 []), .pair .bit_and (.ldr 34) (.wide 1 []), .pair .eq (.ldr 35) (.wide 1 []), .pair .lt (.ldr 2) (.wide 0 []), .pair .gt (.ldr 2) (.ldr 3), .sel (.ldr 38) (.wide 413 []) (.wide 200 []), .sel (.ldr 37) (.wide 400 []) (.ldr 39), .sel (.ldr 36) (.wide 400 []) (.ldr 40), .sel (.ldr 27) (.ldr 41) (.wide 400 []), .sel (.ldr 20) (.ldr 42) (.wide 400 []), .sel (.ldr 14) (.ldr 43) (.wide 400 []), .sel (.ldr 33) (.wide 505 []) (.ldr 44), .sel (.ldr 30) (.wide 400 []) (.ldr 45)]
def source56660 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 1), .pair .eq (.ref 5) (.imm 1), .pair .ushr (.ref 0) (.imm 2), .pair .bit_and (.ref 7) (.imm 1), .pair .eq (.ref 8) (.imm 1), .pair .ushr (.ref 0) (.imm 3), .pair .bit_and (.ref 10) (.imm 1), .pair .eq (.ref 11) (.imm 1), .sel (.ref 9) (.ref 12) (.imm 0), .sel (.ref 6) (.ref 13) (.imm 0), .pair .bit_and (.ref 1) (.imm 255), .pair .eq (.ref 15) (.imm 1), .pair .ushr (.ref 0) (.imm 4), .pair .bit_and (.ref 17) (.imm 1), .pair .eq (.ref 18) (.imm 1), .sel (.ref 16) (.ref 19) (.imm 0), .pair .ushr (.ref 1) (.imm 8), .pair .bit_and (.ref 21) (.imm 255), .pair .le (.ref 22) (.imm 1), .pair .ushr (.ref 1) (.imm 16), .pair .bit_and (.ref 24) (.imm 255), .pair .le (.ref 25) (.imm 1), .sel (.ref 23) (.ref 26) (.imm 0), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 28) (.imm 1), .pair .eq (.ref 29) (.imm 0), .pair .ushr (.ref 0) (.imm 1), .pair .bit_and (.ref 31) (.imm 1), .pair .eq (.ref 32) (.imm 0), .pair .ushr (.ref 0) (.imm 5), .pair .bit_and (.ref 34) (.imm 1), .pair .eq (.ref 35) (.imm 1), .pair .lt (.ref 2) (.imm 0), .pair .gt (.ref 2) (.ref 3), .sel (.ref 38) (.imm 413) (.imm 200), .sel (.ref 37) (.imm 400) (.ref 39), .sel (.ref 36) (.imm 400) (.ref 40), .sel (.ref 27) (.ref 41) (.imm 400), .sel (.ref 20) (.ref 42) (.imm 400), .sel (.ref 14) (.ref 43) (.imm 400), .sel (.ref 33) (.imm 505) (.ref 44), .sel (.ref 30) (.imm 400) (.ref 45)]
def machineProc56660 : Proc Load := ⟨4, native56660, (.ldr 46), 384⟩
def vmProc56660 : Proc Arg := ⟨4, source56660, (.ref 46), 384⟩
theorem checked56660 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 384 native56660 (.ldr 46) =
      (vm calls (.ref 46) source56660 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 384 native56660 (.ldr 46)
    source56660 (.ref 46) rfl rfl
#print axioms checked56660

def native57532 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .eq (.ldr 0) (.wide 4 []), .sel (.ldr 4) (.wide 3 [⟨1, 50176⟩]) (.wide 0 []), .sel (.ldr 3) (.wide 9 [⟨1, 33792⟩]) (.ldr 5), .sel (.ldr 2) (.wide 8 [⟨1, 33792⟩]) (.ldr 6), .sel (.ldr 1) (.wide 0 [⟨1, 33792⟩]) (.ldr 7)]
def source57532 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 0) (.imm 3), .pair .eq (.ref 0) (.imm 4), .sel (.ref 4) (.imm 3288334339) (.imm 0), .sel (.ref 3) (.imm 2214592521) (.ref 5), .sel (.ref 2) (.imm 2214592520) (.ref 6), .sel (.ref 1) (.imm 2214592512) (.ref 7)]
def machineProc57532 : Proc Load := ⟨1, native57532, (.ldr 8), 80⟩
def vmProc57532 : Proc Arg := ⟨1, source57532, (.ref 8), 80⟩
theorem checked57532 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native57532 (.ldr 8) =
      (vm calls (.ref 8) source57532 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native57532 (.ldr 8)
    source57532 (.ref 8) rfl rfl
#print axioms checked57532

def native57752 : List (Row Load) := [.pair .bit_or (.ldr 0) (.ldr 1), .pair .bit_or (.ldr 2) (.ldr 3), .pair .bit_or (.ldr 4) (.ldr 5), .pair .eq (.ldr 6) (.wide 0 []), .sel (.ldr 7) (.wide 1 []) (.wide 0 [])]
def source57752 : List (Row Arg) := [.pair .bit_or (.ref 0) (.ref 1), .pair .bit_or (.ref 2) (.ref 3), .pair .bit_or (.ref 4) (.ref 5), .pair .eq (.ref 6) (.imm 0), .sel (.ref 7) (.imm 1) (.imm 0)]
def machineProc57752 : Proc Load := ⟨4, native57752, (.ldr 8), 80⟩
def vmProc57752 : Proc Arg := ⟨4, source57752, (.ref 8), 80⟩
theorem checked57752 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native57752 (.ldr 8) =
      (vm calls (.ref 8) source57752 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native57752 (.ldr 8)
    source57752 (.ref 8) rfl rfl
#print axioms checked57752

def native57884 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 17 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 18 []), .pair .bit_and (.ldr 10) (.wide 255 []), .pair .ge (.ldr 5) (.wide 2 []), .pair .le (.ldr 5) (.wide 124 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 13) (.ldr 14) (.wide 0 []), .sel (.ldr 12) (.ldr 15) (.wide 0 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 0 [⟨1, 64⟩]), .sel (.ldr 17) (.ldr 18) (.wide 0 []), .pair .le (.ldr 2) (.ldr 3), .pair .eq (.ldr 9) (.wide 1 []), .pair .lt (.ldr 11) (.wide 255 []), .sel (.ldr 21) (.wide 1 []) (.ldr 22), .sel (.ldr 20) (.ldr 23) (.wide 0 []), .pair .eq (.ldr 9) (.wide 1 []), .sel (.ldr 25) (.wide 200 []) (.wide 201 []), .sel (.ldr 24) (.ldr 26) (.wide 507 []), .sel (.ldr 19) (.ldr 27) (.wide 413 []), .sel (.ldr 16) (.ldr 28) (.wide 400 [])]
def source57884 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 0) (.imm 17), .pair .bit_and (.ref 8) (.imm 1), .pair .ushr (.ref 0) (.imm 18), .pair .bit_and (.ref 10) (.imm 255), .pair .ge (.ref 5) (.imm 2), .pair .le (.ref 5) (.imm 124), .pair .eq (.ref 7) (.imm 1), .sel (.ref 13) (.ref 14) (.imm 0), .sel (.ref 12) (.ref 15) (.imm 0), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 4194304), .sel (.ref 17) (.ref 18) (.imm 0), .pair .le (.ref 2) (.ref 3), .pair .eq (.ref 9) (.imm 1), .pair .lt (.ref 11) (.imm 255), .sel (.ref 21) (.imm 1) (.ref 22), .sel (.ref 20) (.ref 23) (.imm 0), .pair .eq (.ref 9) (.imm 1), .sel (.ref 25) (.imm 200) (.imm 201), .sel (.ref 24) (.ref 26) (.imm 507), .sel (.ref 19) (.ref 27) (.imm 413), .sel (.ref 16) (.ref 28) (.imm 400)]
def machineProc57884 : Proc Load := ⟨4, native57884, (.ldr 29), 256⟩
def vmProc57884 : Proc Arg := ⟨4, source57884, (.ref 29), 256⟩
theorem checked57884 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 256 native57884 (.ldr 29) =
      (vm calls (.ref 29) source57884 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 256 native57884 (.ldr 29)
    source57884 (.ref 29) rfl rfl
#print axioms checked57884

def native58452 : List (Row Load) := [.pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 4) (.wide 1 []), .pair .bit_and (.ldr 4) (.ldr 5), .pair .eq (.ldr 6) (.wide 0 []), .pair .ge (.ldr 4) (.wide 3 []), .pair .le (.ldr 4) (.wide 65535 [⟨1, 255⟩]), .sel (.ldr 8) (.ldr 9) (.wide 0 []), .call 52876 [(.ldr 0)], .call 52876 [(.ldr 2)], .pair .bit_and (.ldr 11) (.ldr 12), .call 46584 [(.ldr 0), (.ldr 0), (.ldr 3)], .call 46584 [(.ldr 2), (.ldr 0), (.ldr 3)], .pair .bit_and (.ldr 14) (.ldr 15), .pair .bit_and (.ldr 13) (.ldr 16), .pair .eq (.ldr 17) (.wide 1 []), .pair .eq (.ldr 0) (.ldr 2), .sel (.ldr 19) (.wide 0 []) (.wide 1 []), .sel (.ldr 18) (.ldr 20) (.wide 0 []), .sel (.ldr 10) (.ldr 21) (.wide 0 []), .sel (.ldr 7) (.ldr 22) (.wide 0 [])]
def source58452 : List (Row Arg) := [.pair .bit_and (.ref 1) (.imm 4294967295), .pair .bit_xor (.ref 3) (.imm 4294967295), .pair .wadd (.ref 4) (.imm 1), .pair .bit_and (.ref 4) (.ref 5), .pair .eq (.ref 6) (.imm 0), .pair .ge (.ref 4) (.imm 3), .pair .le (.ref 4) (.imm 16777215), .sel (.ref 8) (.ref 9) (.imm 0), .call 52876 [(.ref 0)], .call 52876 [(.ref 2)], .pair .bit_and (.ref 11) (.ref 12), .call 46584 [(.ref 0), (.ref 0), (.ref 3)], .call 46584 [(.ref 2), (.ref 0), (.ref 3)], .pair .bit_and (.ref 14) (.ref 15), .pair .bit_and (.ref 13) (.ref 16), .pair .eq (.ref 17) (.imm 1), .pair .eq (.ref 0) (.ref 2), .sel (.ref 19) (.imm 0) (.imm 1), .sel (.ref 18) (.ref 20) (.imm 0), .sel (.ref 10) (.ref 21) (.imm 0), .sel (.ref 7) (.ref 22) (.imm 0)]
def machineProc58452 : Proc Load := ⟨3, native58452, (.ldr 23), 208⟩
def vmProc58452 : Proc Arg := ⟨3, source58452, (.ref 23), 208⟩
theorem checked58452 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native58452 (.ldr 23) =
      (vm calls (.ref 23) source58452 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native58452 (.ldr 23)
    source58452 (.ref 23) rfl rfl
#print axioms checked58452

def native58912 : List (Row Load) := [.pair .eq (.ldr 2) (.wide 43 []), .pair .eq (.ldr 2) (.wide 45 []), .pair .eq (.ldr 2) (.wide 47 []), .pair .eq (.ldr 2) (.wide 61 []), .pair .eq (.ldr 2) (.wide 95 []), .sel (.ldr 7) (.wide 1 []) (.wide 0 []), .sel (.ldr 6) (.wide 1 []) (.ldr 8), .sel (.ldr 5) (.wide 1 []) (.ldr 9), .sel (.ldr 4) (.wide 1 []) (.ldr 10), .sel (.ldr 3) (.wide 1 []) (.ldr 11), .call 62924 [(.ldr 2)], .pair .bit_or (.ldr 13) (.ldr 12), .call 33468 [(.ldr 2), (.wide 48 []), (.wide 57 [])], .call 33468 [(.ldr 2), (.wide 97 []), (.wide 102 [])], .pair .bit_or (.ldr 15) (.ldr 16), .pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 2) (.wide 105 []), .sel (.ldr 19) (.wide 1 []) (.wide 0 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 45 []), .sel (.ldr 22) (.wide 1 []) (.wide 0 []), .sel (.ldr 21) (.ldr 23) (.ldr 17), .sel (.ldr 18) (.ldr 20) (.ldr 24), .pair .eq (.ldr 0) (.wide 1 []), .sel (.ldr 26) (.ldr 14) (.ldr 25)]
def source58912 : List (Row Arg) := [.pair .eq (.ref 2) (.imm 43), .pair .eq (.ref 2) (.imm 45), .pair .eq (.ref 2) (.imm 47), .pair .eq (.ref 2) (.imm 61), .pair .eq (.ref 2) (.imm 95), .sel (.ref 7) (.imm 1) (.imm 0), .sel (.ref 6) (.imm 1) (.ref 8), .sel (.ref 5) (.imm 1) (.ref 9), .sel (.ref 4) (.imm 1) (.ref 10), .sel (.ref 3) (.imm 1) (.ref 11), .call 62924 [(.ref 2)], .pair .bit_or (.ref 13) (.ref 12), .call 33468 [(.ref 2), (.imm 48), (.imm 57)], .call 33468 [(.ref 2), (.imm 97), (.imm 102)], .pair .bit_or (.ref 15) (.ref 16), .pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 2) (.imm 105), .sel (.ref 19) (.imm 1) (.imm 0), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 45), .sel (.ref 22) (.imm 1) (.imm 0), .sel (.ref 21) (.ref 23) (.ref 17), .sel (.ref 18) (.ref 20) (.ref 24), .pair .eq (.ref 0) (.imm 1), .sel (.ref 26) (.ref 14) (.ref 25)]
def machineProc58912 : Proc Load := ⟨3, native58912, (.ldr 27), 240⟩
def vmProc58912 : Proc Arg := ⟨3, source58912, (.ref 27), 240⟩
theorem checked58912 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native58912 (.ldr 27) =
      (vm calls (.ref 27) source58912 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native58912 (.ldr 27)
    source58912 (.ref 27) rfl rfl
#print axioms checked58912

def native59484 : List (Row Load) := [.pair .bit_and (.ldr 1) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .eq (.ldr 5) (.wide 0 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .sel (.ldr 6) (.wide 2 []) (.wide 0 []), .sel (.ldr 8) (.ldr 9) (.wide 0 []), .sel (.ldr 7) (.wide 1 []) (.ldr 10), .sel (.ldr 4) (.ldr 11) (.wide 0 [])]
def source59484 : List (Row Arg) := [.pair .bit_and (.ref 1) (.imm 1), .pair .eq (.ref 3) (.imm 1), .pair .bit_and (.ref 2) (.imm 1), .pair .eq (.ref 5) (.imm 0), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 2), .sel (.ref 6) (.imm 2) (.imm 0), .sel (.ref 8) (.ref 9) (.imm 0), .sel (.ref 7) (.imm 1) (.ref 10), .sel (.ref 4) (.ref 11) (.imm 0)]
def machineProc59484 : Proc Load := ⟨3, native59484, (.ldr 12), 112⟩
def vmProc59484 : Proc Arg := ⟨3, source59484, (.ref 12), 112⟩
theorem checked59484 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native59484 (.ldr 12) =
      (vm calls (.ref 12) source59484 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native59484 (.ldr 12)
    source59484 (.ref 12) rfl rfl
#print axioms checked59484

def native59728 : List (Row Load) := [.pair .wadd (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 2) (.wide 65535 [])]
def source59728 : List (Row Arg) := [.pair .wadd (.ref 0) (.ref 1), .pair .bit_and (.ref 2) (.imm 65535)]
def machineProc59728 : Proc Load := ⟨2, native59728, (.ldr 3), 48⟩
def vmProc59728 : Proc Arg := ⟨2, source59728, (.ref 3), 48⟩
theorem checked59728 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native59728 (.ldr 3) =
      (vm calls (.ref 3) source59728 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native59728 (.ldr 3)
    source59728 (.ref 3) rfl rfl
#print axioms checked59728

def native59792 : List (Row Load) := [.pair .eq (.ldr 2) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 0 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 5) (.ldr 7) (.wide 0 []), .sel (.ldr 4) (.wide 1 []) (.ldr 8), .sel (.ldr 3) (.wide 0 []) (.ldr 9)]
def source59792 : List (Row Arg) := [.pair .eq (.ref 2) (.imm 1), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 0), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 5) (.ref 7) (.imm 0), .sel (.ref 4) (.imm 1) (.ref 8), .sel (.ref 3) (.imm 0) (.ref 9)]
def machineProc59792 : Proc Load := ⟨3, native59792, (.ldr 10), 96⟩
def vmProc59792 : Proc Arg := ⟨3, source59792, (.ref 10), 96⟩
theorem checked59792 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native59792 (.ldr 10) =
      (vm calls (.ref 10) source59792 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native59792 (.ldr 10)
    source59792 (.ref 10) rfl rfl
#print axioms checked59792

def native60004 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 63 []), .pair .ushr (.wide 0 [⟨2, 27898⟩, ⟨3, 1023⟩]) (.ldr 1), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .bit_and (.ldr 0) (.wide 63 []), .pair .ushr (.wide 65534 [⟨1, 51199⟩, ⟨2, 65535⟩, ⟨3, 22527⟩]) (.ldr 4), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .lt (.ldr 0) (.wide 0 []), .pair .lt (.ldr 0) (.wide 64 []), .pair .lt (.ldr 0) (.wide 128 []), .sel (.ldr 9) (.ldr 6) (.wide 0 []), .sel (.ldr 8) (.ldr 3) (.ldr 10), .sel (.ldr 7) (.wide 0 []) (.ldr 11)]
def source60004 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 63), .pair .ushr (.imm 288068722172624896) (.ref 1), .pair .bit_and (.ref 2) (.imm 1), .pair .bit_and (.ref 0) (.imm 63), .pair .ushr (.imm 6341068274398134270) (.ref 4), .pair .bit_and (.ref 5) (.imm 1), .pair .lt (.ref 0) (.imm 0), .pair .lt (.ref 0) (.imm 64), .pair .lt (.ref 0) (.imm 128), .sel (.ref 9) (.ref 6) (.imm 0), .sel (.ref 8) (.ref 3) (.ref 10), .sel (.ref 7) (.imm 0) (.ref 11)]
def machineProc60004 : Proc Load := ⟨1, native60004, (.ldr 12), 112⟩
def vmProc60004 : Proc Arg := ⟨1, source60004, (.ref 12), 112⟩
theorem checked60004 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native60004 (.ldr 12) =
      (vm calls (.ref 12) source60004 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native60004 (.ldr 12)
    source60004 (.ref 12) rfl rfl
#print axioms checked60004

def native60280 : List (Row Load) := [.call 53132 [(.ldr 0), (.ldr 1)], .call 53132 [(.ldr 2), (.ldr 3)], .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 32767 []), .pair .ushr (.ldr 2) (.wide 0 []), .pair .bit_and (.ldr 8) (.wide 32767 []), .pair .wsub (.ldr 9) (.ldr 7), .pair .bit_and (.ldr 10) (.wide 32767 []), .pair .gt (.ldr 11) (.wide 0 []), .pair .lt (.ldr 11) (.wide 16384 []), .sel (.ldr 12) (.ldr 13) (.wide 0 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 5) (.wide 1 []), .sel (.ldr 14) (.wide 2 []) (.wide 1 []), .sel (.ldr 16) (.ldr 17) (.wide 1 []), .pair .eq (.ldr 5) (.wide 1 []), .sel (.ldr 19) (.wide 2 []) (.wide 0 []), .sel (.ldr 15) (.ldr 18) (.ldr 20)]
def source60280 : List (Row Arg) := [.call 53132 [(.ref 0), (.ref 1)], .call 53132 [(.ref 2), (.ref 3)], .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 6) (.imm 32767), .pair .ushr (.ref 2) (.imm 0), .pair .bit_and (.ref 8) (.imm 32767), .pair .wsub (.ref 9) (.ref 7), .pair .bit_and (.ref 10) (.imm 32767), .pair .gt (.ref 11) (.imm 0), .pair .lt (.ref 11) (.imm 16384), .sel (.ref 12) (.ref 13) (.imm 0), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 5) (.imm 1), .sel (.ref 14) (.imm 2) (.imm 1), .sel (.ref 16) (.ref 17) (.imm 1), .pair .eq (.ref 5) (.imm 1), .sel (.ref 19) (.imm 2) (.imm 0), .sel (.ref 15) (.ref 18) (.ref 20)]
def machineProc60280 : Proc Load := ⟨4, native60280, (.ldr 21), 192⟩
def vmProc60280 : Proc Arg := ⟨4, source60280, (.ref 21), 192⟩
theorem checked60280 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native60280 (.ldr 21) =
      (vm calls (.ref 21) source60280 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native60280 (.ldr 21)
    source60280 (.ref 21) rfl rfl
#print axioms checked60280

def native60676 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 31 []), .pair .shl (.ldr 2) (.ldr 3), .pair .wsub (.wide 32 []) (.ldr 3), .pair .bit_and (.ldr 5) (.wide 31 []), .pair .ushr (.ldr 2) (.ldr 6), .pair .bit_or (.ldr 4) (.ldr 7), .pair .bit_and (.ldr 8) (.wide 65535 [⟨1, 65535⟩])]
def source60676 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 31), .pair .shl (.ref 2) (.ref 3), .pair .wsub (.imm 32) (.ref 3), .pair .bit_and (.ref 5) (.imm 31), .pair .ushr (.ref 2) (.ref 6), .pair .bit_or (.ref 4) (.ref 7), .pair .bit_and (.ref 8) (.imm 4294967295)]
def machineProc60676 : Proc Load := ⟨2, native60676, (.ldr 9), 96⟩
def vmProc60676 : Proc Arg := ⟨2, source60676, (.ref 9), 96⟩
theorem checked60676 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native60676 (.ldr 9) =
      (vm calls (.ref 9) source60676 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native60676 (.ldr 9)
    source60676 (.ref 9) rfl rfl
#print axioms checked60676

def native60844 : List (Row Load) := [.pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 7 []), .sel (.ldr 3) (.ldr 4) (.wide 0 []), .pair .ushr (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 5) (.ldr 8) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 10) (.wide 200 []) (.wide 500 []), .sel (.ldr 9) (.ldr 11) (.wide 404 [])]
def source60844 : List (Row Arg) := [.pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 7), .sel (.ref 3) (.ref 4) (.imm 0), .pair .ushr (.ref 0) (.ref 1), .pair .bit_and (.ref 6) (.imm 1), .pair .eq (.ref 7) (.imm 1), .sel (.ref 5) (.ref 8) (.imm 0), .pair .eq (.ref 2) (.imm 1), .sel (.ref 10) (.imm 200) (.imm 500), .sel (.ref 9) (.ref 11) (.imm 404)]
def machineProc60844 : Proc Load := ⟨3, native60844, (.ldr 12), 112⟩
def vmProc60844 : Proc Arg := ⟨3, source60844, (.ref 12), 112⟩
theorem checked60844 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native60844 (.ldr 12) =
      (vm calls (.ref 12) source60844 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native60844 (.ldr 12)
    source60844 (.ref 12) rfl rfl
#print axioms checked60844

def native61088 : List (Row Load) := [.call 36760 [(.ldr 0), (.ldr 1)], .call 36760 [(.ldr 3), (.ldr 2)]]
def source61088 : List (Row Arg) := [.call 36760 [(.ref 0), (.ref 1)], .call 36760 [(.ref 3), (.ref 2)]]
def machineProc61088 : Proc Load := ⟨3, native61088, (.ldr 4), 48⟩
def vmProc61088 : Proc Arg := ⟨3, source61088, (.ref 4), 48⟩
theorem checked61088 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native61088 (.ldr 4) =
      (vm calls (.ref 4) source61088 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native61088 (.ldr 4)
    source61088 (.ref 4) rfl rfl
#print axioms checked61088

def native61164 : List (Row Load) := [.pair .ushr (.ldr 3) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .ushr (.ldr 3) (.wide 1 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .eq (.ldr 8) (.wide 1 []), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 9) (.wide 0 []) (.wide 3 []), .pair .bit_or (.ldr 11) (.wide 2048 []), .sel (.ldr 9) (.wide 0 []) (.wide 3 []), .sel (.ldr 10) (.ldr 12) (.ldr 13), .pair .bit_or (.ldr 0) (.wide 2048 []), .sel (.ldr 10) (.ldr 15) (.ldr 0), .sel (.ldr 10) (.wide 1283 []) (.wide 2 []), .pair .gt (.ldr 2) (.wide 0 []), .pair .bit_or (.ldr 0) (.wide 768 []), .pair .eq (.ldr 0) (.wide 3 []), .sel (.ldr 20) (.wide 256 []) (.wide 1026 []), .sel (.ldr 6) (.ldr 19) (.ldr 21), .pair .eq (.ldr 0) (.wide 3 []), .sel (.ldr 23) (.ldr 14) (.ldr 17), .sel (.ldr 6) (.ldr 16) (.ldr 24), .sel (.ldr 18) (.ldr 22) (.ldr 25)]
def source61164 : List (Row Arg) := [.pair .ushr (.ref 3) (.imm 0), .pair .bit_and (.ref 4) (.imm 1), .pair .eq (.ref 5) (.imm 1), .pair .ushr (.ref 3) (.imm 1), .pair .bit_and (.ref 7) (.imm 1), .pair .eq (.ref 8) (.imm 1), .pair .eq (.ref 1) (.imm 1), .sel (.ref 9) (.imm 0) (.imm 3), .pair .bit_or (.ref 11) (.imm 2048), .sel (.ref 9) (.imm 0) (.imm 3), .sel (.ref 10) (.ref 12) (.ref 13), .pair .bit_or (.ref 0) (.imm 2048), .sel (.ref 10) (.ref 15) (.ref 0), .sel (.ref 10) (.imm 1283) (.imm 2), .pair .gt (.ref 2) (.imm 0), .pair .bit_or (.ref 0) (.imm 768), .pair .eq (.ref 0) (.imm 3), .sel (.ref 20) (.imm 256) (.imm 1026), .sel (.ref 6) (.ref 19) (.ref 21), .pair .eq (.ref 0) (.imm 3), .sel (.ref 23) (.ref 14) (.ref 17), .sel (.ref 6) (.ref 16) (.ref 24), .sel (.ref 18) (.ref 22) (.ref 25)]
def machineProc61164 : Proc Load := ⟨4, native61164, (.ldr 26), 224⟩
def vmProc61164 : Proc Arg := ⟨4, source61164, (.ref 26), 224⟩
theorem checked61164 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native61164 (.ldr 26) =
      (vm calls (.ref 26) source61164 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native61164 (.ldr 26)
    source61164 (.ref 26) rfl rfl
#print axioms checked61164

def native61676 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .bit_or (.ldr 1) (.ldr 2), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 6) (.wide 1 []), .pair .eq (.ldr 7) (.wide 0 []), .pair .gt (.ldr 3) (.wide 0 []), .sel (.ldr 11) (.wide 1 []) (.wide 0 []), .sel (.ldr 10) (.ldr 12) (.wide 0 []), .sel (.ldr 9) (.ldr 13) (.wide 0 []), .sel (.ldr 8) (.ldr 14) (.wide 0 [])]
def source61676 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 1), .pair .ushr (.ref 0) (.imm 1), .pair .bit_and (.ref 5) (.imm 1), .pair .bit_or (.ref 1) (.ref 2), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 6) (.imm 1), .pair .eq (.ref 7) (.imm 0), .pair .gt (.ref 3) (.imm 0), .sel (.ref 11) (.imm 1) (.imm 0), .sel (.ref 10) (.ref 12) (.imm 0), .sel (.ref 9) (.ref 13) (.imm 0), .sel (.ref 8) (.ref 14) (.imm 0)]
def machineProc61676 : Proc Load := ⟨4, native61676, (.ldr 15), 144⟩
def vmProc61676 : Proc Arg := ⟨4, source61676, (.ref 15), 144⟩
theorem checked61676 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native61676 (.ldr 15) =
      (vm calls (.ref 15) source61676 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native61676 (.ldr 15)
    source61676 (.ref 15) rfl rfl
#print axioms checked61676

def native61956 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 9 []), .pair .lt (.ldr 0) (.wide 32 []), .pair .eq (.ldr 0) (.wide 127 []), .pair .lt (.ldr 0) (.wide 256 []), .sel (.ldr 4) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.wide 0 []) (.ldr 5), .sel (.ldr 2) (.wide 0 []) (.ldr 6), .sel (.ldr 1) (.wide 1 []) (.ldr 7)]
def source61956 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 9), .pair .lt (.ref 0) (.imm 32), .pair .eq (.ref 0) (.imm 127), .pair .lt (.ref 0) (.imm 256), .sel (.ref 4) (.imm 1) (.imm 0), .sel (.ref 3) (.imm 0) (.ref 5), .sel (.ref 2) (.imm 0) (.ref 6), .sel (.ref 1) (.imm 1) (.ref 7)]
def machineProc61956 : Proc Load := ⟨1, native61956, (.ldr 8), 80⟩
def vmProc61956 : Proc Arg := ⟨1, source61956, (.ref 8), 80⟩
theorem checked61956 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native61956 (.ldr 8) =
      (vm calls (.ref 8) source61956 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native61956 (.ldr 8)
    source61956 (.ref 8) rfl rfl
#print axioms checked61956

def native62160 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 0 []), .pair .ge (.ldr 0) (.wide 0 [⟨2, 1⟩]), .sel (.ldr 2) (.wide 1 []) (.wide 0 []), .sel (.ldr 1) (.wide 2 []) (.ldr 3)]
def source62160 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 0), .pair .ge (.ref 0) (.imm 4294967296), .sel (.ref 2) (.imm 1) (.imm 0), .sel (.ref 1) (.imm 2) (.ref 3)]
def machineProc62160 : Proc Load := ⟨1, native62160, (.ldr 4), 48⟩
def vmProc62160 : Proc Arg := ⟨1, source62160, (.ref 4), 48⟩
theorem checked62160 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native62160 (.ldr 4) =
      (vm calls (.ref 4) source62160 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native62160 (.ldr 4)
    source62160 (.ref 4) rfl rfl
#print axioms checked62160

def native62280 : List (Row Load) := [.pair .wadd (.ldr 0) (.wide 1 []), .pair .le (.ldr 3) (.ldr 1), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 5) (.wide 2 []) (.wide 3 []), .sel (.ldr 4) (.wide 1 []) (.ldr 6)]
def source62280 : List (Row Arg) := [.pair .wadd (.ref 0) (.imm 1), .pair .le (.ref 3) (.ref 1), .pair .eq (.ref 2) (.imm 1), .sel (.ref 5) (.imm 2) (.imm 3), .sel (.ref 4) (.imm 1) (.ref 6)]
def machineProc62280 : Proc Load := ⟨3, native62280, (.ldr 7), 80⟩
def vmProc62280 : Proc Arg := ⟨3, source62280, (.ref 7), 80⟩
theorem checked62280 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native62280 (.ldr 7) =
      (vm calls (.ref 7) source62280 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native62280 (.ldr 7)
    source62280 (.ref 7) rfl rfl
#print axioms checked62280

def native62420 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 56 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 40 []), .pair .bit_and (.ldr 6) (.wide 65535 []), .pair .bit_xor (.ldr 1) (.ldr 2), .pair .eq (.ldr 5) (.wide 1 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .eq (.ldr 7) (.ldr 10), .pair .eq (.ldr 8) (.wide 0 []), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 11) (.ldr 13) (.wide 0 []), .sel (.ldr 9) (.ldr 14) (.wide 0 [])]
def source62420 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 56), .pair .bit_and (.ref 4) (.imm 1), .pair .ushr (.ref 0) (.imm 40), .pair .bit_and (.ref 6) (.imm 65535), .pair .bit_xor (.ref 1) (.ref 2), .pair .eq (.ref 5) (.imm 1), .pair .bit_and (.ref 3) (.imm 65535), .pair .eq (.ref 7) (.ref 10), .pair .eq (.ref 8) (.imm 0), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 11) (.ref 13) (.imm 0), .sel (.ref 9) (.ref 14) (.imm 0)]
def machineProc62420 : Proc Load := ⟨4, native62420, (.ldr 15), 144⟩
def vmProc62420 : Proc Arg := ⟨4, source62420, (.ref 15), 144⟩
theorem checked62420 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native62420 (.ldr 15) =
      (vm calls (.ref 15) source62420 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native62420 (.ldr 15)
    source62420 (.ref 15) rfl rfl
#print axioms checked62420

def native62688 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 3) (.wide 1 []) (.wide 0 []), .sel (.ldr 2) (.ldr 4) (.wide 0 [])]
def source62688 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 1), .sel (.ref 3) (.imm 1) (.imm 0), .sel (.ref 2) (.ref 4) (.imm 0)]
def machineProc62688 : Proc Load := ⟨2, native62688, (.ldr 5), 64⟩
def vmProc62688 : Proc Arg := ⟨2, source62688, (.ref 5), 64⟩
theorem checked62688 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native62688 (.ldr 5) =
      (vm calls (.ref 5) source62688 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native62688 (.ldr 5)
    source62688 (.ref 5) rfl rfl
#print axioms checked62688

def native62808 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 1 []), .pair .gt (.ldr 0) (.wide 6 []), .sel (.ldr 2) (.wide 0 []) (.ldr 0), .sel (.ldr 1) (.wide 0 []) (.ldr 3)]
def source62808 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 1), .pair .gt (.ref 0) (.imm 6), .sel (.ref 2) (.imm 0) (.ref 0), .sel (.ref 1) (.imm 0) (.ref 3)]
def machineProc62808 : Proc Load := ⟨1, native62808, (.ldr 4), 48⟩
def vmProc62808 : Proc Arg := ⟨1, source62808, (.ref 4), 48⟩
theorem checked62808 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native62808 (.ldr 4) =
      (vm calls (.ref 4) source62808 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native62808 (.ldr 4)
    source62808 (.ref 4) rfl rfl
#print axioms checked62808

def native62924 : List (Row Load) := [.call 47312 [(.ldr 0)], .call 33468 [(.ldr 1), (.wide 97 []), (.wide 122 [])], .call 33468 [(.ldr 1), (.wide 48 []), (.wide 57 [])], .pair .bit_or (.ldr 2) (.ldr 3)]
def source62924 : List (Row Arg) := [.call 47312 [(.ref 0)], .call 33468 [(.ref 1), (.imm 97), (.imm 122)], .call 33468 [(.ref 1), (.imm 48), (.imm 57)], .pair .bit_or (.ref 2) (.ref 3)]
def machineProc62924 : Proc Load := ⟨1, native62924, (.ldr 4), 48⟩
def vmProc62924 : Proc Arg := ⟨1, source62924, (.ref 4), 48⟩
theorem checked62924 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native62924 (.ldr 4) =
      (vm calls (.ref 4) source62924 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native62924 (.ldr 4)
    source62924 (.ref 4) rfl rfl
#print axioms checked62924

def native63032 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 4) (.wide 16 []) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 6) (.wide 32 []) (.wide 0 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 8) (.wide 128 []) (.wide 0 []), .pair .bit_or (.wide 15 []) (.ldr 5), .pair .bit_or (.ldr 7) (.ldr 9), .pair .bit_or (.ldr 10) (.ldr 11), .pair .eq (.ldr 0) (.wide 200 []), .pair .bit_or (.ldr 12) (.wide 64 []), .pair .eq (.ldr 0) (.wide 201 []), .pair .bit_or (.ldr 12) (.wide 96 []), .pair .eq (.ldr 0) (.wide 204 []), .pair .bit_or (.ldr 12) (.wide 96 []), .pair .eq (.ldr 0) (.wide 301 []), .pair .eq (.ldr 0) (.wide 304 []), .pair .bit_or (.ldr 12) (.wide 96 []), .sel (.ldr 20) (.ldr 12) (.ldr 21), .sel (.ldr 19) (.ldr 12) (.ldr 22), .sel (.ldr 17) (.ldr 18) (.ldr 23), .sel (.ldr 15) (.ldr 16) (.ldr 24), .sel (.ldr 13) (.ldr 14) (.ldr 25)]
def source63032 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 1), .sel (.ref 4) (.imm 16) (.imm 0), .pair .eq (.ref 2) (.imm 1), .sel (.ref 6) (.imm 32) (.imm 0), .pair .eq (.ref 3) (.imm 1), .sel (.ref 8) (.imm 128) (.imm 0), .pair .bit_or (.imm 15) (.ref 5), .pair .bit_or (.ref 7) (.ref 9), .pair .bit_or (.ref 10) (.ref 11), .pair .eq (.ref 0) (.imm 200), .pair .bit_or (.ref 12) (.imm 64), .pair .eq (.ref 0) (.imm 201), .pair .bit_or (.ref 12) (.imm 96), .pair .eq (.ref 0) (.imm 204), .pair .bit_or (.ref 12) (.imm 96), .pair .eq (.ref 0) (.imm 301), .pair .eq (.ref 0) (.imm 304), .pair .bit_or (.ref 12) (.imm 96), .sel (.ref 20) (.ref 12) (.ref 21), .sel (.ref 19) (.ref 12) (.ref 22), .sel (.ref 17) (.ref 18) (.ref 23), .sel (.ref 15) (.ref 16) (.ref 24), .sel (.ref 13) (.ref 14) (.ref 25)]
def machineProc63032 : Proc Load := ⟨4, native63032, (.ldr 26), 224⟩
def vmProc63032 : Proc Arg := ⟨4, source63032, (.ref 26), 224⟩
theorem checked63032 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native63032 (.ldr 26) =
      (vm calls (.ref 26) source63032 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native63032 (.ldr 26)
    source63032 (.ref 26) rfl rfl
#print axioms checked63032

def native63536 : List (Row Load) := [.pair .wadd (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 2) (.wide 0 []), .sel (.ldr 3) (.wide 1 []) (.ldr 2)]
def source63536 : List (Row Arg) := [.pair .wadd (.ref 0) (.imm 1), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .eq (.ref 2) (.imm 0), .sel (.ref 3) (.imm 1) (.ref 2)]
def machineProc63536 : Proc Load := ⟨1, native63536, (.ldr 4), 48⟩
def vmProc63536 : Proc Arg := ⟨1, source63536, (.ref 4), 48⟩
theorem checked63536 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native63536 (.ldr 4) =
      (vm calls (.ref 4) source63536 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native63536 (.ldr 4)
    source63536 (.ref 4) rfl rfl
#print axioms checked63536

def native63644 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 31 []), .pair .ushr (.ldr 2) (.ldr 3), .pair .wsub (.wide 32 []) (.ldr 3), .pair .bit_and (.ldr 5) (.wide 31 []), .pair .shl (.ldr 2) (.ldr 6), .pair .bit_or (.ldr 4) (.ldr 7), .pair .bit_and (.ldr 8) (.wide 65535 [⟨1, 65535⟩])]
def source63644 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 31), .pair .ushr (.ref 2) (.ref 3), .pair .wsub (.imm 32) (.ref 3), .pair .bit_and (.ref 5) (.imm 31), .pair .shl (.ref 2) (.ref 6), .pair .bit_or (.ref 4) (.ref 7), .pair .bit_and (.ref 8) (.imm 4294967295)]
def machineProc63644 : Proc Load := ⟨2, native63644, (.ldr 9), 96⟩
def vmProc63644 : Proc Arg := ⟨2, source63644, (.ref 9), 96⟩
theorem checked63644 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native63644 (.ldr 9) =
      (vm calls (.ref 9) source63644 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native63644 (.ldr 9)
    source63644 (.ref 9) rfl rfl
#print axioms checked63644

def native63812 : List (Row Load) := [.pair .wadd (.ldr 0) (.wide 4096 []), .pair .gt (.ldr 2) (.ldr 1), .sel (.ldr 3) (.ldr 2) (.ldr 1)]
def source63812 : List (Row Arg) := [.pair .wadd (.ref 0) (.imm 4096), .pair .gt (.ref 2) (.ref 1), .sel (.ref 3) (.ref 2) (.ref 1)]
def machineProc63812 : Proc Load := ⟨2, native63812, (.ldr 4), 48⟩
def vmProc63812 : Proc Arg := ⟨2, source63812, (.ref 4), 48⟩
theorem checked63812 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native63812 (.ldr 4) =
      (vm calls (.ref 4) source63812 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native63812 (.ldr 4)
    source63812 (.ref 4) rfl rfl
#print axioms checked63812

def native63904 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65280⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 5) (.wide 255 []), .pair .shl (.ldr 7) (.wide 16 []), .pair .bit_or (.ldr 6) (.ldr 8), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .bit_and (.ldr 9) (.wide 65535 [⟨1, 65279⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 10) (.wide 1 []), .pair .shl (.ldr 12) (.wide 24 []), .pair .bit_or (.ldr 11) (.ldr 13), .pair .bit_and (.ldr 3) (.wide 255 []), .pair .bit_and (.ldr 14) (.wide 65535 [⟨1, 511⟩, ⟨2, 65534⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 15) (.wide 255 []), .pair .shl (.ldr 17) (.wide 25 []), .pair .bit_or (.ldr 16) (.ldr 18)]
def source63904 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .bit_and (.ref 1) (.imm 255), .pair .bit_and (.ref 4) (.imm 18446744073692839935), .pair .bit_and (.ref 5) (.imm 255), .pair .shl (.ref 7) (.imm 16), .pair .bit_or (.ref 6) (.ref 8), .pair .bit_and (.ref 2) (.imm 1), .pair .bit_and (.ref 9) (.imm 18446744073692774399), .pair .bit_and (.ref 10) (.imm 1), .pair .shl (.ref 12) (.imm 24), .pair .bit_or (.ref 11) (.ref 13), .pair .bit_and (.ref 3) (.imm 255), .pair .bit_and (.ref 14) (.imm 18446744065153171455), .pair .bit_and (.ref 15) (.imm 255), .pair .shl (.ref 17) (.imm 25), .pair .bit_or (.ref 16) (.ref 18)]
def machineProc63904 : Proc Load := ⟨4, native63904, (.ldr 19), 176⟩
def vmProc63904 : Proc Arg := ⟨4, source63904, (.ref 19), 176⟩
theorem checked63904 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native63904 (.ldr 19) =
      (vm calls (.ref 19) source63904 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native63904 (.ldr 19)
    source63904 (.ref 19) rfl rfl
#print axioms checked63904

def native64236 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 15 []), .pair .ge (.ldr 2) (.wide 2 []), .pair .le (.ldr 2) (.wide 124 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.ldr 10) (.wide 0 []), .sel (.ldr 7) (.ldr 11) (.wide 0 []), .sel (.ldr 6) (.ldr 12) (.wide 0 []), .sel (.ldr 5) (.ldr 13) (.wide 0 []), .sel (.ldr 4) (.ldr 14) (.wide 0 [])]
def source64236 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 15), .pair .ge (.ref 2) (.imm 2), .pair .le (.ref 2) (.imm 124), .pair .eq (.ref 3) (.imm 1), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.ref 10) (.imm 0), .sel (.ref 7) (.ref 11) (.imm 0), .sel (.ref 6) (.ref 12) (.imm 0), .sel (.ref 5) (.ref 13) (.imm 0), .sel (.ref 4) (.ref 14) (.imm 0)]
def machineProc64236 : Proc Load := ⟨4, native64236, (.ldr 15), 144⟩
def vmProc64236 : Proc Arg := ⟨4, source64236, (.ref 15), 144⟩
theorem checked64236 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native64236 (.ldr 15) =
      (vm calls (.ref 15) source64236 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native64236 (.ldr 15)
    source64236 (.ref 15) rfl rfl
#print axioms checked64236

def native64540 : List (Row Load) := [.pair .eq (.ldr 2) (.wide 1 []), .pair .le (.ldr 0) (.wide 64 []), .pair .le (.ldr 1) (.wide 0 [⟨1, 48⟩]), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 4) (.ldr 6) (.wide 0 []), .sel (.ldr 3) (.wide 1 []) (.ldr 7)]
def source64540 : List (Row Arg) := [.pair .eq (.ref 2) (.imm 1), .pair .le (.ref 0) (.imm 64), .pair .le (.ref 1) (.imm 3145728), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 4) (.ref 6) (.imm 0), .sel (.ref 3) (.imm 1) (.ref 7)]
def machineProc64540 : Proc Load := ⟨3, native64540, (.ldr 8), 80⟩
def vmProc64540 : Proc Arg := ⟨3, source64540, (.ref 8), 80⟩
theorem checked64540 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native64540 (.ldr 8) =
      (vm calls (.ref 8) source64540 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native64540 (.ldr 8)
    source64540 (.ref 8) rfl rfl
#print axioms checked64540

def native64712 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 3) (.wide 1 []), .pair .bit_and (.ldr 3) (.ldr 4), .pair .eq (.ldr 5) (.wide 0 []), .pair .ushr (.ldr 2) (.wide 24 []), .pair .bit_and (.ldr 7) (.wide 255 []), .pair .eq (.ldr 8) (.wide 255 []), .pair .eq (.ldr 2) (.wide 0 []), .sel (.ldr 6) (.ldr 9) (.wide 0 []), .sel (.ldr 10) (.wide 1 []) (.ldr 11), .pair .lt (.ldr 1) (.wide 16 []), .pair .gt (.ldr 1) (.wide 65535 []), .sel (.ldr 14) (.wide 0 []) (.wide 1 []), .sel (.ldr 13) (.wide 0 []) (.ldr 15), .sel (.ldr 16) (.wide 1 []) (.wide 0 []), .sel (.ldr 12) (.ldr 17) (.wide 0 [])]
def source64712 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_xor (.ref 2) (.imm 4294967295), .pair .wadd (.ref 3) (.imm 1), .pair .bit_and (.ref 3) (.ref 4), .pair .eq (.ref 5) (.imm 0), .pair .ushr (.ref 2) (.imm 24), .pair .bit_and (.ref 7) (.imm 255), .pair .eq (.ref 8) (.imm 255), .pair .eq (.ref 2) (.imm 0), .sel (.ref 6) (.ref 9) (.imm 0), .sel (.ref 10) (.imm 1) (.ref 11), .pair .lt (.ref 1) (.imm 16), .pair .gt (.ref 1) (.imm 65535), .sel (.ref 14) (.imm 0) (.imm 1), .sel (.ref 13) (.imm 0) (.ref 15), .sel (.ref 16) (.imm 1) (.imm 0), .sel (.ref 12) (.ref 17) (.imm 0)]
def machineProc64712 : Proc Load := ⟨2, native64712, (.ldr 18), 160⟩
def vmProc64712 : Proc Arg := ⟨2, source64712, (.ref 18), 160⟩
theorem checked64712 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native64712 (.ldr 18) =
      (vm calls (.ref 18) source64712 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native64712 (.ldr 18)
    source64712 (.ref 18) rfl rfl
#print axioms checked64712

def native65092 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .ushr (.ldr 2) (.wide 1 []), .pair .ge (.ldr 1) (.ldr 4), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.wide 1 []) (.ldr 6)]
def source65092 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .ushr (.ref 2) (.imm 1), .pair .ge (.ref 1) (.ref 4), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 3) (.imm 1) (.ref 6)]
def machineProc65092 : Proc Load := ⟨3, native65092, (.ldr 7), 80⟩
def vmProc65092 : Proc Arg := ⟨3, source65092, (.ref 7), 80⟩
theorem checked65092 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native65092 (.ldr 7) =
      (vm calls (.ref 7) source65092 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native65092 (.ldr 7)
    source65092 (.ref 7) rfl rfl
#print axioms checked65092

def native65232 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 4) (.wide 7 []), .pair .eq (.ldr 5) (.wide 6 []), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 32 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 2) (.wide 32 []), .pair .gt (.ldr 9) (.wide 0 []), .pair .eq (.ldr 7) (.ldr 9), .pair .ne (.ldr 8) (.ldr 9), .sel (.ldr 12) (.ldr 13) (.wide 0 []), .sel (.ldr 11) (.ldr 14) (.wide 0 []), .pair .gt (.ldr 10) (.wide 0 []), .pair .eq (.ldr 8) (.ldr 10), .sel (.ldr 16) (.ldr 17) (.wide 0 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 3) (.wide 2 []), .sel (.ldr 6) (.wide 2 []) (.wide 0 []), .sel (.ldr 18) (.ldr 21) (.wide 0 []), .sel (.ldr 20) (.ldr 22) (.wide 0 []), .sel (.ldr 19) (.wide 1 []) (.ldr 23), .sel (.ldr 15) (.ldr 24) (.wide 0 [])]
def source65232 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 4) (.imm 7), .pair .eq (.ref 5) (.imm 6), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 32), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .ushr (.ref 2) (.imm 32), .pair .gt (.ref 9) (.imm 0), .pair .eq (.ref 7) (.ref 9), .pair .ne (.ref 8) (.ref 9), .sel (.ref 12) (.ref 13) (.imm 0), .sel (.ref 11) (.ref 14) (.imm 0), .pair .gt (.ref 10) (.imm 0), .pair .eq (.ref 8) (.ref 10), .sel (.ref 16) (.ref 17) (.imm 0), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 3) (.imm 2), .sel (.ref 6) (.imm 2) (.imm 0), .sel (.ref 18) (.ref 21) (.imm 0), .sel (.ref 20) (.ref 22) (.imm 0), .sel (.ref 19) (.imm 1) (.ref 23), .sel (.ref 15) (.ref 24) (.imm 0)]
def machineProc65232 : Proc Load := ⟨3, native65232, (.ldr 25), 224⟩
def vmProc65232 : Proc Arg := ⟨3, source65232, (.ref 25), 224⟩
theorem checked65232 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native65232 (.ldr 25) =
      (vm calls (.ref 25) source65232 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native65232 (.ldr 25)
    source65232 (.ref 25) rfl rfl
#print axioms checked65232

def native65740 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .le (.ldr 1) (.wide 12284 []), .sel (.ldr 4) (.wide 1 []) (.wide 303 []), .sel (.ldr 3) (.ldr 5) (.wide 266 []), .pair .eq (.ldr 0) (.wide 20 []), .pair .eq (.ldr 1) (.wide 32 []), .sel (.ldr 8) (.wide 2 []) (.wide 306 []), .sel (.ldr 7) (.ldr 9) (.wide 266 []), .pair .eq (.ldr 0) (.wide 24 []), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 12) (.wide 3 []) (.wide 306 []), .sel (.ldr 11) (.ldr 13) (.wide 266 []), .pair .eq (.ldr 2) (.wide 0 []), .pair .eq (.ldr 2) (.wide 4 []), .pair .eq (.ldr 2) (.wide 1 []), .pair .eq (.ldr 2) (.wide 2 []), .sel (.ldr 18) (.ldr 14) (.wide 266 []), .sel (.ldr 17) (.ldr 10) (.ldr 19), .sel (.ldr 16) (.ldr 6) (.ldr 20), .sel (.ldr 15) (.ldr 6) (.ldr 21)]
def source65740 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .le (.ref 1) (.imm 12284), .sel (.ref 4) (.imm 1) (.imm 303), .sel (.ref 3) (.ref 5) (.imm 266), .pair .eq (.ref 0) (.imm 20), .pair .eq (.ref 1) (.imm 32), .sel (.ref 8) (.imm 2) (.imm 306), .sel (.ref 7) (.ref 9) (.imm 266), .pair .eq (.ref 0) (.imm 24), .pair .eq (.ref 1) (.imm 1), .sel (.ref 12) (.imm 3) (.imm 306), .sel (.ref 11) (.ref 13) (.imm 266), .pair .eq (.ref 2) (.imm 0), .pair .eq (.ref 2) (.imm 4), .pair .eq (.ref 2) (.imm 1), .pair .eq (.ref 2) (.imm 2), .sel (.ref 18) (.ref 14) (.imm 266), .sel (.ref 17) (.ref 10) (.ref 19), .sel (.ref 16) (.ref 6) (.ref 20), .sel (.ref 15) (.ref 6) (.ref 21)]
def machineProc65740 : Proc Load := ⟨3, native65740, (.ldr 22), 192⟩
def vmProc65740 : Proc Arg := ⟨3, source65740, (.ref 22), 192⟩
theorem checked65740 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native65740 (.ldr 22) =
      (vm calls (.ref 22) source65740 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native65740 (.ldr 22)
    source65740 (.ref 22) rfl rfl
#print axioms checked65740

def native66216 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 1) (.wide 65535 []), .pair .wadd (.ldr 2) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 48 []), .pair .bit_and (.ldr 4) (.wide 15 []), .pair .eq (.ldr 5) (.wide 0 []), .pair .lt (.ldr 3) (.wide 2 []), .pair .lt (.ldr 3) (.wide 16 []), .sel (.ldr 8) (.ldr 3) (.wide 16 []), .sel (.ldr 7) (.wide 0 []) (.ldr 9), .sel (.ldr 6) (.ldr 10) (.wide 0 [])]
def source66216 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 1) (.imm 65535), .pair .wadd (.ref 2) (.imm 1), .pair .ushr (.ref 0) (.imm 48), .pair .bit_and (.ref 4) (.imm 15), .pair .eq (.ref 5) (.imm 0), .pair .lt (.ref 3) (.imm 2), .pair .lt (.ref 3) (.imm 16), .sel (.ref 8) (.ref 3) (.imm 16), .sel (.ref 7) (.imm 0) (.ref 9), .sel (.ref 6) (.ref 10) (.imm 0)]
def machineProc66216 : Proc Load := ⟨1, native66216, (.ldr 11), 112⟩
def vmProc66216 : Proc Arg := ⟨1, source66216, (.ref 11), 112⟩
theorem checked66216 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native66216 (.ldr 11) =
      (vm calls (.ref 11) source66216 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native66216 (.ldr 11)
    source66216 (.ref 11) rfl rfl
#print axioms checked66216

def native66456 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 1) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .wadd (.ldr 2) (.wide 40503 []), .pair .shl (.ldr 4) (.wide 1 []), .pair .shl (.ldr 6) (.wide 3 []), .pair .bit_xor (.ldr 8) (.ldr 9), .pair .bit_xor (.ldr 7) (.ldr 10), .pair .wmul (.ldr 11) (.wide 62557 [⟨1, 1126⟩]), .pair .ushr (.ldr 12) (.wide 16 []), .pair .bit_xor (.ldr 12) (.ldr 13), .pair .ushr (.ldr 14) (.wide 0 []), .pair .bit_and (.ldr 15) (.wide 65535 [])]
def source66456 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 1) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 3) (.imm 65535), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 5) (.imm 65535), .pair .wadd (.ref 2) (.imm 40503), .pair .shl (.ref 4) (.imm 1), .pair .shl (.ref 6) (.imm 3), .pair .bit_xor (.ref 8) (.ref 9), .pair .bit_xor (.ref 7) (.ref 10), .pair .wmul (.ref 11) (.imm 73856093), .pair .ushr (.ref 12) (.imm 16), .pair .bit_xor (.ref 12) (.ref 13), .pair .ushr (.ref 14) (.imm 0), .pair .bit_and (.ref 15) (.imm 65535)]
def machineProc66456 : Proc Load := ⟨1, native66456, (.ldr 16), 144⟩
def vmProc66456 : Proc Arg := ⟨1, source66456, (.ref 16), 144⟩
theorem checked66456 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native66456 (.ldr 16) =
      (vm calls (.ref 16) source66456 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native66456 (.ldr 16)
    source66456 (.ref 16) rfl rfl
#print axioms checked66456

def native66744 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 4 []), .pair .bit_and (.ldr 2) (.wide 255 []), .call 47312 [(.ldr 1)], .call 62924 [(.ldr 1)], .pair .eq (.ldr 1) (.wide 45 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .pair .bit_or (.ldr 5) (.ldr 7), .call 43324 [(.ldr 3)], .pair .eq (.ldr 4) (.ldr 9), .pair .lt (.ldr 3) (.wide 14 []), .pair .ushr (.ldr 0) (.wide 12 []), .pair .bit_and (.ldr 12) (.wide 1 []), .sel (.ldr 11) (.ldr 13) (.wide 0 []), .sel (.ldr 10) (.ldr 14) (.wide 0 []), .call 18940 [(.ldr 3)], .pair .eq (.ldr 4) (.ldr 16), .pair .lt (.ldr 3) (.wide 17 []), .pair .ushr (.ldr 0) (.wide 13 []), .pair .bit_and (.ldr 19) (.wide 1 []), .sel (.ldr 18) (.ldr 20) (.wide 0 []), .sel (.ldr 17) (.ldr 21) (.wide 0 []), .pair .bit_and (.ldr 0) (.wide 49152 [⟨1, 65535⟩, ⟨2, 65535⟩]), .pair .eq (.ldr 3) (.wide 14 []), .pair .ushr (.ldr 0) (.wide 12 []), .pair .bit_and (.ldr 25) (.wide 1 []), .sel (.ldr 24) (.ldr 26) (.wide 0 []), .pair .eq (.ldr 3) (.wide 17 []), .pair .ushr (.ldr 0) (.wide 13 []), .pair .bit_and (.ldr 29) (.wide 1 []), .sel (.ldr 28) (.ldr 30) (.wide 0 []), .pair .eq (.ldr 31) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 14 []), .pair .bit_and (.ldr 33) (.wide 1 []), .pair .bit_and (.ldr 27) (.ldr 34), .pair .eq (.ldr 35) (.wide 1 []), .pair .bit_or (.wide 3 []) (.ldr 23), .pair .shl (.ldr 27) (.wide 12 []), .pair .bit_or (.ldr 37) (.ldr 38), .sel (.ldr 36) (.wide 15 []) (.ldr 39), .sel (.ldr 32) (.wide 15 []) (.ldr 40), .pair .eq (.ldr 1) (.wide 58 []), .pair .gt (.ldr 3) (.wide 0 []), .sel (.ldr 43) (.ldr 41) (.wide 15 []), .pair .eq (.ldr 8) (.wide 1 []), .pair .lt (.ldr 3) (.wide 60 []), .pair .bit_or (.wide 2 []) (.ldr 23), .pair .wadd (.ldr 3) (.wide 1 []), .pair .shl (.ldr 48) (.wide 4 []), .pair .bit_or (.ldr 47) (.ldr 49), .pair .shl (.ldr 15) (.wide 12 []), .pair .shl (.ldr 22) (.wide 13 []), .pair .bit_or (.ldr 51) (.ldr 52), .pair .bit_or (.ldr 50) (.ldr 53), .sel (.ldr 46) (.ldr 54) (.wide 15 []), .sel (.ldr 45) (.ldr 55) (.wide 15 []), .sel (.ldr 42) (.ldr 44) (.ldr 56)]
def source66744 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 4), .pair .bit_and (.ref 2) (.imm 255), .call 47312 [(.ref 1)], .call 62924 [(.ref 1)], .pair .eq (.ref 1) (.imm 45), .sel (.ref 6) (.imm 1) (.imm 0), .pair .bit_or (.ref 5) (.ref 7), .call 43324 [(.ref 3)], .pair .eq (.ref 4) (.ref 9), .pair .lt (.ref 3) (.imm 14), .pair .ushr (.ref 0) (.imm 12), .pair .bit_and (.ref 12) (.imm 1), .sel (.ref 11) (.ref 13) (.imm 0), .sel (.ref 10) (.ref 14) (.imm 0), .call 18940 [(.ref 3)], .pair .eq (.ref 4) (.ref 16), .pair .lt (.ref 3) (.imm 17), .pair .ushr (.ref 0) (.imm 13), .pair .bit_and (.ref 19) (.imm 1), .sel (.ref 18) (.ref 20) (.imm 0), .sel (.ref 17) (.ref 21) (.imm 0), .pair .bit_and (.ref 0) (.imm 281474976694272), .pair .eq (.ref 3) (.imm 14), .pair .ushr (.ref 0) (.imm 12), .pair .bit_and (.ref 25) (.imm 1), .sel (.ref 24) (.ref 26) (.imm 0), .pair .eq (.ref 3) (.imm 17), .pair .ushr (.ref 0) (.imm 13), .pair .bit_and (.ref 29) (.imm 1), .sel (.ref 28) (.ref 30) (.imm 0), .pair .eq (.ref 31) (.imm 1), .pair .ushr (.ref 0) (.imm 14), .pair .bit_and (.ref 33) (.imm 1), .pair .bit_and (.ref 27) (.ref 34), .pair .eq (.ref 35) (.imm 1), .pair .bit_or (.imm 3) (.ref 23), .pair .shl (.ref 27) (.imm 12), .pair .bit_or (.ref 37) (.ref 38), .sel (.ref 36) (.imm 15) (.ref 39), .sel (.ref 32) (.imm 15) (.ref 40), .pair .eq (.ref 1) (.imm 58), .pair .gt (.ref 3) (.imm 0), .sel (.ref 43) (.ref 41) (.imm 15), .pair .eq (.ref 8) (.imm 1), .pair .lt (.ref 3) (.imm 60), .pair .bit_or (.imm 2) (.ref 23), .pair .wadd (.ref 3) (.imm 1), .pair .shl (.ref 48) (.imm 4), .pair .bit_or (.ref 47) (.ref 49), .pair .shl (.ref 15) (.imm 12), .pair .shl (.ref 22) (.imm 13), .pair .bit_or (.ref 51) (.ref 52), .pair .bit_or (.ref 50) (.ref 53), .sel (.ref 46) (.ref 54) (.imm 15), .sel (.ref 45) (.ref 55) (.imm 15), .sel (.ref 42) (.ref 44) (.ref 56)]
def machineProc66744 : Proc Load := ⟨2, native66744, (.ldr 57), 480⟩
def vmProc66744 : Proc Arg := ⟨2, source66744, (.ref 57), 480⟩
theorem checked66744 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 480 native66744 (.ldr 57) =
      (vm calls (.ref 57) source66744 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 480 native66744 (.ldr 57)
    source66744 (.ref 57) rfl rfl
#print axioms checked66744

def native67836 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 2) (.wide 15 []), .pair .ushr (.ldr 0) (.wide 20 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .gt (.ldr 3) (.wide 0 []), .pair .wsub (.ldr 3) (.wide 1 []), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65520⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 8) (.wide 15 []), .pair .shl (.ldr 11) (.wide 16 []), .pair .bit_or (.ldr 10) (.ldr 12), .sel (.ldr 9) (.ldr 0) (.ldr 13), .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65519⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 16) (.wide 20 []), .pair .bit_or (.ldr 15) (.ldr 17), .pair .bit_and (.ldr 18) (.wide 65535 [⟨1, 65520⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 0 []) (.wide 15 []), .pair .shl (.ldr 20) (.wide 16 []), .pair .bit_or (.ldr 19) (.ldr 21), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 23) (.ldr 22) (.ldr 14)]
def source67836 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 2) (.imm 15), .pair .ushr (.ref 0) (.imm 20), .pair .bit_and (.ref 4) (.imm 1), .pair .gt (.ref 3) (.imm 0), .pair .wsub (.ref 3) (.imm 1), .sel (.ref 6) (.ref 7) (.imm 0), .pair .eq (.ref 5) (.imm 1), .pair .bit_and (.ref 0) (.imm 18446744073708568575), .pair .bit_and (.ref 8) (.imm 15), .pair .shl (.ref 11) (.imm 16), .pair .bit_or (.ref 10) (.ref 12), .sel (.ref 9) (.ref 0) (.ref 13), .pair .bit_and (.ref 0) (.imm 18446744073708503039), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 16) (.imm 20), .pair .bit_or (.ref 15) (.ref 17), .pair .bit_and (.ref 18) (.imm 18446744073708568575), .pair .bit_and (.imm 0) (.imm 15), .pair .shl (.ref 20) (.imm 16), .pair .bit_or (.ref 19) (.ref 21), .pair .eq (.ref 1) (.imm 1), .sel (.ref 23) (.ref 22) (.ref 14)]
def machineProc67836 : Proc Load := ⟨2, native67836, (.ldr 24), 208⟩
def vmProc67836 : Proc Arg := ⟨2, source67836, (.ref 24), 208⟩
theorem checked67836 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native67836 (.ldr 24) =
      (vm calls (.ref 24) source67836 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native67836 (.ldr 24)
    source67836 (.ref 24) rfl rfl
#print axioms checked67836

def native68308 : List (Row Load) := [.pair .bit_and (.ldr 3) (.wide 255 []), .pair .ushr (.ldr 3) (.wide 8 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .eq (.ldr 0) (.wide 23 []), .sel (.ldr 7) (.wide 16640 []) (.wide 16384 []), .pair .eq (.ldr 4) (.wide 0 []), .pair .eq (.ldr 4) (.wide 4 []), .sel (.ldr 9) (.wide 1 []) (.ldr 10), .sel (.ldr 11) (.wide 1 []) (.wide 266 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 4) (.wide 4 []), .sel (.ldr 14) (.wide 2 []) (.wide 266 []), .sel (.ldr 13) (.wide 2 []) (.ldr 15), .sel (.ldr 11) (.wide 5 []) (.wide 6 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 4) (.wide 2 []), .pair .eq (.ldr 4) (.wide 4 []), .pair .eq (.ldr 6) (.wide 1 []), .sel (.ldr 21) (.wide 7 []) (.wide 266 []), .sel (.ldr 20) (.ldr 22) (.wide 266 []), .sel (.ldr 19) (.wide 4 []) (.ldr 23), .sel (.ldr 18) (.wide 3 []) (.ldr 24), .pair .eq (.ldr 0) (.wide 22 []), .pair .eq (.ldr 0) (.wide 23 []), .pair .eq (.ldr 0) (.wide 20 []), .pair .eq (.ldr 0) (.wide 21 []), .sel (.ldr 29) (.ldr 17) (.wide 266 []), .sel (.ldr 28) (.ldr 16) (.ldr 30), .sel (.ldr 27) (.ldr 25) (.ldr 31), .sel (.ldr 26) (.ldr 12) (.ldr 32), .pair .eq (.ldr 2) (.wide 0 []), .pair .gt (.ldr 2) (.ldr 8), .pair .eq (.ldr 4) (.wide 3 []), .pair .gt (.ldr 4) (.wide 4 []), .sel (.ldr 37) (.wide 336 []) (.ldr 33), .sel (.ldr 36) (.wide 336 []) (.ldr 38), .sel (.ldr 35) (.wide 278 []) (.ldr 39), .sel (.ldr 34) (.wide 266 []) (.ldr 40)]
def source68308 : List (Row Arg) := [.pair .bit_and (.ref 3) (.imm 255), .pair .ushr (.ref 3) (.imm 8), .pair .bit_and (.ref 5) (.imm 1), .pair .eq (.ref 0) (.imm 23), .sel (.ref 7) (.imm 16640) (.imm 16384), .pair .eq (.ref 4) (.imm 0), .pair .eq (.ref 4) (.imm 4), .sel (.ref 9) (.imm 1) (.ref 10), .sel (.ref 11) (.imm 1) (.imm 266), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 4) (.imm 4), .sel (.ref 14) (.imm 2) (.imm 266), .sel (.ref 13) (.imm 2) (.ref 15), .sel (.ref 11) (.imm 5) (.imm 6), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 4) (.imm 2), .pair .eq (.ref 4) (.imm 4), .pair .eq (.ref 6) (.imm 1), .sel (.ref 21) (.imm 7) (.imm 266), .sel (.ref 20) (.ref 22) (.imm 266), .sel (.ref 19) (.imm 4) (.ref 23), .sel (.ref 18) (.imm 3) (.ref 24), .pair .eq (.ref 0) (.imm 22), .pair .eq (.ref 0) (.imm 23), .pair .eq (.ref 0) (.imm 20), .pair .eq (.ref 0) (.imm 21), .sel (.ref 29) (.ref 17) (.imm 266), .sel (.ref 28) (.ref 16) (.ref 30), .sel (.ref 27) (.ref 25) (.ref 31), .sel (.ref 26) (.ref 12) (.ref 32), .pair .eq (.ref 2) (.imm 0), .pair .gt (.ref 2) (.ref 8), .pair .eq (.ref 4) (.imm 3), .pair .gt (.ref 4) (.imm 4), .sel (.ref 37) (.imm 336) (.ref 33), .sel (.ref 36) (.imm 336) (.ref 38), .sel (.ref 35) (.imm 278) (.ref 39), .sel (.ref 34) (.imm 266) (.ref 40)]
def machineProc68308 : Proc Load := ⟨4, native68308, (.ldr 41), 352⟩
def vmProc68308 : Proc Arg := ⟨4, source68308, (.ref 41), 352⟩
theorem checked68308 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 352 native68308 (.ldr 41) =
      (vm calls (.ref 41) source68308 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 352 native68308 (.ldr 41)
    source68308 (.ref 41) rfl rfl
#print axioms checked68308

def native69168 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 2) (.wide 15 []), .pair .ushr (.ldr 0) (.wide 4 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .bit_and (.ldr 0) (.wide 49152 [⟨1, 65535⟩, ⟨2, 65535⟩]), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 7) (.wide 65535 []), .pair .wadd (.ldr 8) (.wide 1 []), .call 22376 [(.ldr 5)], .pair .eq (.ldr 1) (.ldr 10), .pair .eq (.ldr 5) (.wide 16 []), .pair .wadd (.ldr 5) (.wide 1 []), .pair .shl (.ldr 13) (.wide 4 []), .sel (.ldr 12) (.wide 1 []) (.ldr 14), .sel (.ldr 11) (.ldr 15) (.wide 15 []), .pair .eq (.ldr 1) (.wide 13 []), .pair .bit_or (.wide 6 []) (.ldr 6), .pair .bit_or (.wide 2 []) (.ldr 6), .pair .bit_or (.ldr 19) (.wide 12288 []), .call 66744 [(.ldr 20), (.ldr 1)], .sel (.ldr 17) (.ldr 18) (.ldr 21), .pair .eq (.ldr 1) (.wide 10 []), .pair .ushr (.ldr 0) (.wide 14 []), .pair .bit_and (.ldr 24) (.wide 1 []), .pair .eq (.ldr 25) (.wide 1 []), .pair .bit_or (.wide 7 []) (.ldr 6), .sel (.ldr 26) (.ldr 27) (.wide 15 []), .sel (.ldr 23) (.ldr 28) (.wide 15 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 30) (.wide 65535 []), .pair .le (.ldr 9) (.ldr 31), .pair .bit_and (.ldr 0) (.wide 16384 [⟨1, 65535⟩]), .pair .bit_or (.wide 7 []) (.ldr 33), .pair .shl (.ldr 9) (.wide 32 []), .pair .bit_or (.ldr 34) (.ldr 35), .sel (.ldr 32) (.ldr 36) (.wide 15 []), .pair .lt (.ldr 3) (.wide 2 []), .pair .eq (.ldr 3) (.wide 0 []), .sel (.ldr 39) (.ldr 16) (.ldr 22), .pair .lt (.ldr 3) (.wide 5 []), .pair .eq (.ldr 3) (.wide 2 []), .call 66744 [(.ldr 0), (.ldr 1)], .call 49796 [(.ldr 0), (.ldr 1)], .sel (.ldr 42) (.ldr 43) (.ldr 44), .pair .eq (.ldr 3) (.wide 5 []), .pair .eq (.ldr 1) (.wide 10 []), .pair .bit_or (.wide 1 []) (.ldr 6), .sel (.ldr 47) (.ldr 48) (.wide 15 []), .pair .eq (.ldr 3) (.wide 6 []), .pair .eq (.ldr 3) (.wide 7 []), .sel (.ldr 51) (.ldr 37) (.wide 15 []), .sel (.ldr 50) (.ldr 29) (.ldr 52), .sel (.ldr 46) (.ldr 49) (.ldr 53), .sel (.ldr 41) (.ldr 45) (.ldr 54), .sel (.ldr 38) (.ldr 40) (.ldr 55)]
def source69168 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 2) (.imm 15), .pair .ushr (.ref 0) (.imm 4), .pair .bit_and (.ref 4) (.imm 255), .pair .bit_and (.ref 0) (.imm 281474976694272), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 7) (.imm 65535), .pair .wadd (.ref 8) (.imm 1), .call 22376 [(.ref 5)], .pair .eq (.ref 1) (.ref 10), .pair .eq (.ref 5) (.imm 16), .pair .wadd (.ref 5) (.imm 1), .pair .shl (.ref 13) (.imm 4), .sel (.ref 12) (.imm 1) (.ref 14), .sel (.ref 11) (.ref 15) (.imm 15), .pair .eq (.ref 1) (.imm 13), .pair .bit_or (.imm 6) (.ref 6), .pair .bit_or (.imm 2) (.ref 6), .pair .bit_or (.ref 19) (.imm 12288), .call 66744 [(.ref 20), (.ref 1)], .sel (.ref 17) (.ref 18) (.ref 21), .pair .eq (.ref 1) (.imm 10), .pair .ushr (.ref 0) (.imm 14), .pair .bit_and (.ref 24) (.imm 1), .pair .eq (.ref 25) (.imm 1), .pair .bit_or (.imm 7) (.ref 6), .sel (.ref 26) (.ref 27) (.imm 15), .sel (.ref 23) (.ref 28) (.imm 15), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 30) (.imm 65535), .pair .le (.ref 9) (.ref 31), .pair .bit_and (.ref 0) (.imm 4294918144), .pair .bit_or (.imm 7) (.ref 33), .pair .shl (.ref 9) (.imm 32), .pair .bit_or (.ref 34) (.ref 35), .sel (.ref 32) (.ref 36) (.imm 15), .pair .lt (.ref 3) (.imm 2), .pair .eq (.ref 3) (.imm 0), .sel (.ref 39) (.ref 16) (.ref 22), .pair .lt (.ref 3) (.imm 5), .pair .eq (.ref 3) (.imm 2), .call 66744 [(.ref 0), (.ref 1)], .call 49796 [(.ref 0), (.ref 1)], .sel (.ref 42) (.ref 43) (.ref 44), .pair .eq (.ref 3) (.imm 5), .pair .eq (.ref 1) (.imm 10), .pair .bit_or (.imm 1) (.ref 6), .sel (.ref 47) (.ref 48) (.imm 15), .pair .eq (.ref 3) (.imm 6), .pair .eq (.ref 3) (.imm 7), .sel (.ref 51) (.ref 37) (.imm 15), .sel (.ref 50) (.ref 29) (.ref 52), .sel (.ref 46) (.ref 49) (.ref 53), .sel (.ref 41) (.ref 45) (.ref 54), .sel (.ref 38) (.ref 40) (.ref 55)]
def machineProc69168 : Proc Load := ⟨2, native69168, (.ldr 56), 464⟩
def vmProc69168 : Proc Arg := ⟨2, source69168, (.ref 56), 464⟩
theorem checked69168 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 464 native69168 (.ldr 56) =
      (vm calls (.ref 56) source69168 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 464 native69168 (.ldr 56)
    source69168 (.ref 56) rfl rfl
#print axioms checked69168

def native70272 : List (Row Load) := [.call 63032 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 3)], .call 63032 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 3)], .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 1) (.wide 2 []), .sel (.ldr 7) (.wide 1 []) (.wide 0 []), .sel (.ldr 6) (.wide 1 []) (.ldr 8), .pair .eq (.ldr 0) (.wide 4 []), .pair .eq (.ldr 0) (.wide 5 []), .sel (.ldr 11) (.wide 17 []) (.wide 18 []), .sel (.ldr 10) (.wide 16 []) (.ldr 12), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 9) (.wide 1 []), .call 63904 [(.wide 200 []), (.wide 12 []), (.ldr 2), (.ldr 4)], .call 63904 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 15) (.ldr 16) (.ldr 17), .pair .eq (.ldr 0) (.wide 3 []), .call 74896 [(.ldr 1), (.ldr 2), (.ldr 3)], .pair .ge (.ldr 0) (.wide 4 []), .pair .le (.ldr 0) (.wide 6 []), .sel (.ldr 21) (.ldr 22) (.wide 0 []), .pair .eq (.ldr 1) (.wide 3 []), .call 63904 [(.wide 200 []), (.ldr 13), (.wide 1 []), (.ldr 4)], .call 63904 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 24) (.ldr 25) (.ldr 26), .call 1748 [(.ldr 0), (.ldr 1), (.ldr 3)], .sel (.ldr 23) (.ldr 27) (.ldr 28), .sel (.ldr 19) (.ldr 20) (.ldr 29), .sel (.ldr 14) (.ldr 18) (.ldr 30)]
def source70272 : List (Row Arg) := [.call 63032 [(.imm 200), (.imm 1), (.imm 1), (.ref 3)], .call 63032 [(.imm 405), (.imm 1), (.imm 1), (.ref 3)], .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 1) (.imm 2), .sel (.ref 7) (.imm 1) (.imm 0), .sel (.ref 6) (.imm 1) (.ref 8), .pair .eq (.ref 0) (.imm 4), .pair .eq (.ref 0) (.imm 5), .sel (.ref 11) (.imm 17) (.imm 18), .sel (.ref 10) (.imm 16) (.ref 12), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 9) (.imm 1), .call 63904 [(.imm 200), (.imm 12), (.ref 2), (.ref 4)], .call 63904 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 15) (.ref 16) (.ref 17), .pair .eq (.ref 0) (.imm 3), .call 74896 [(.ref 1), (.ref 2), (.ref 3)], .pair .ge (.ref 0) (.imm 4), .pair .le (.ref 0) (.imm 6), .sel (.ref 21) (.ref 22) (.imm 0), .pair .eq (.ref 1) (.imm 3), .call 63904 [(.imm 200), (.ref 13), (.imm 1), (.ref 4)], .call 63904 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 24) (.ref 25) (.ref 26), .call 1748 [(.ref 0), (.ref 1), (.ref 3)], .sel (.ref 23) (.ref 27) (.ref 28), .sel (.ref 19) (.ref 20) (.ref 29), .sel (.ref 14) (.ref 18) (.ref 30)]
def machineProc70272 : Proc Load := ⟨4, native70272, (.ldr 31), 272⟩
def vmProc70272 : Proc Arg := ⟨4, source70272, (.ref 31), 272⟩
theorem checked70272 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native70272 (.ldr 31) =
      (vm calls (.ref 31) source70272 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native70272 (.ldr 31)
    source70272 (.ref 31) rfl rfl
#print axioms checked70272

def native70968 : List (Row Load) := [.pair .ge (.ldr 1) (.wide 1 []), .pair .le (.ldr 1) (.wide 6 []), .sel (.ldr 4) (.ldr 5) (.wide 0 []), .pair .ge (.ldr 3) (.wide 0 []), .pair .le (.ldr 3) (.wide 16384 []), .sel (.ldr 7) (.ldr 8) (.wide 0 []), .pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 12) (.wide 200 []) (.wide 401 []), .sel (.ldr 11) (.wide 200 []) (.ldr 13), .sel (.ldr 9) (.ldr 14) (.wide 413 []), .sel (.ldr 6) (.ldr 15) (.wide 400 []), .sel (.ldr 10) (.wide 400 []) (.ldr 16)]
def source70968 : List (Row Arg) := [.pair .ge (.ref 1) (.imm 1), .pair .le (.ref 1) (.imm 6), .sel (.ref 4) (.ref 5) (.imm 0), .pair .ge (.ref 3) (.imm 0), .pair .le (.ref 3) (.imm 16384), .sel (.ref 7) (.ref 8) (.imm 0), .pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 1), .sel (.ref 12) (.imm 200) (.imm 401), .sel (.ref 11) (.imm 200) (.ref 13), .sel (.ref 9) (.ref 14) (.imm 413), .sel (.ref 6) (.ref 15) (.imm 400), .sel (.ref 10) (.imm 400) (.ref 16)]
def machineProc70968 : Proc Load := ⟨4, native70968, (.ldr 17), 160⟩
def vmProc70968 : Proc Arg := ⟨4, source70968, (.ref 17), 160⟩
theorem checked70968 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native70968 (.ldr 17) =
      (vm calls (.ref 17) source70968 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native70968 (.ldr 17)
    source70968 (.ref 17) rfl rfl
#print axioms checked70968

def native71316 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 32 []), .pair .bit_and (.ldr 6) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 8) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 3) (.ldr 5), .pair .bit_and (.ldr 10) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 9) (.ldr 11), .call 60676 [(.ldr 12), (.wide 16 [])], .pair .wadd (.ldr 7) (.ldr 13), .pair .bit_and (.ldr 14) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 5) (.ldr 15), .call 60676 [(.ldr 16), (.wide 12 [])], .pair .wadd (.ldr 11) (.ldr 17), .pair .bit_and (.ldr 18) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 13) (.ldr 19), .call 60676 [(.ldr 20), (.wide 8 [])], .pair .wadd (.ldr 15) (.ldr 21), .pair .bit_and (.ldr 22) (.wide 65535 [⟨1, 65535⟩]), .pair .shl (.ldr 23) (.wide 32 []), .pair .bit_or (.ldr 24) (.ldr 21)]
def source71316 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 32), .pair .bit_and (.ref 6) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 8) (.imm 4294967295), .pair .wadd (.ref 3) (.ref 5), .pair .bit_and (.ref 10) (.imm 4294967295), .pair .bit_xor (.ref 9) (.ref 11), .call 60676 [(.ref 12), (.imm 16)], .pair .wadd (.ref 7) (.ref 13), .pair .bit_and (.ref 14) (.imm 4294967295), .pair .bit_xor (.ref 5) (.ref 15), .call 60676 [(.ref 16), (.imm 12)], .pair .wadd (.ref 11) (.ref 17), .pair .bit_and (.ref 18) (.imm 4294967295), .pair .bit_xor (.ref 13) (.ref 19), .call 60676 [(.ref 20), (.imm 8)], .pair .wadd (.ref 15) (.ref 21), .pair .bit_and (.ref 22) (.imm 4294967295), .pair .shl (.ref 23) (.imm 32), .pair .bit_or (.ref 24) (.ref 21)]
def machineProc71316 : Proc Load := ⟨2, native71316, (.ldr 25), 224⟩
def vmProc71316 : Proc Arg := ⟨2, source71316, (.ref 25), 224⟩
theorem checked71316 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native71316 (.ldr 25) =
      (vm calls (.ref 25) source71316 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native71316 (.ldr 25)
    source71316 (.ref 25) rfl rfl
#print axioms checked71316

def native71776 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 34 []), .pair .le (.ldr 0) (.wide 0 [⟨1, 2⟩]), .pair .ge (.ldr 1) (.wide 65535 [⟨1, 5⟩]), .pair .lt (.ldr 1) (.ldr 2), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 5) (.ldr 7) (.wide 0 []), .sel (.ldr 4) (.ldr 8) (.wide 0 []), .sel (.ldr 3) (.ldr 9) (.wide 0 [])]
def source71776 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 34), .pair .le (.ref 0) (.imm 131072), .pair .ge (.ref 1) (.imm 393215), .pair .lt (.ref 1) (.ref 2), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 5) (.ref 7) (.imm 0), .sel (.ref 4) (.ref 8) (.imm 0), .sel (.ref 3) (.ref 9) (.imm 0)]
def machineProc71776 : Proc Load := ⟨3, native71776, (.ldr 10), 96⟩
def vmProc71776 : Proc Arg := ⟨3, source71776, (.ref 10), 96⟩
theorem checked71776 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native71776 (.ldr 10) =
      (vm calls (.ref 10) source71776 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native71776 (.ldr 10)
    source71776 (.ref 10) rfl rfl
#print axioms checked71776

def native71996 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 16384 []), .pair .lt (.ldr 0) (.wide 49152 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .wsub (.wide 49152 []) (.ldr 0), .pair .wmul (.ldr 5) (.wide 4096 []), .pair .le (.ldr 1) (.ldr 6), .pair .wmul (.ldr 0) (.wide 8 []), .sel (.ldr 7) (.ldr 8) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .sel (.ldr 4) (.ldr 9) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .sel (.ldr 3) (.ldr 10) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .sel (.ldr 2) (.ldr 11) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩])]
def source71996 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 16384), .pair .lt (.ref 0) (.imm 49152), .pair .ge (.ref 1) (.imm 0), .pair .wsub (.imm 49152) (.ref 0), .pair .wmul (.ref 5) (.imm 4096), .pair .le (.ref 1) (.ref 6), .pair .wmul (.ref 0) (.imm 8), .sel (.ref 7) (.ref 8) (.imm 18446744073709551615), .sel (.ref 4) (.ref 9) (.imm 18446744073709551615), .sel (.ref 3) (.ref 10) (.imm 18446744073709551615), .sel (.ref 2) (.ref 11) (.imm 18446744073709551615)]
def machineProc71996 : Proc Load := ⟨2, native71996, (.ldr 12), 112⟩
def vmProc71996 : Proc Arg := ⟨2, source71996, (.ref 12), 112⟩
theorem checked71996 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native71996 (.ldr 12) =
      (vm calls (.ref 12) source71996 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native71996 (.ldr 12)
    source71996 (.ref 12) rfl rfl
#print axioms checked71996

def native72300 : List (Row Load) := [.pair .eq (.ldr 2) (.wide 6 []), .pair .eq (.ldr 2) (.wide 17 []), .pair .eq (.ldr 2) (.wide 58 []), .sel (.ldr 6) (.wide 58 []) (.wide 0 []), .sel (.ldr 5) (.wide 17 []) (.ldr 7), .sel (.ldr 4) (.wide 6 []) (.ldr 8), .pair .eq (.ldr 0) (.wide 6 []), .pair .le (.ldr 1) (.wide 65535 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 12) (.ldr 9) (.wide 0 []), .sel (.ldr 11) (.ldr 13) (.wide 0 []), .sel (.ldr 10) (.ldr 14) (.wide 0 [])]
def source72300 : List (Row Arg) := [.pair .eq (.ref 2) (.imm 6), .pair .eq (.ref 2) (.imm 17), .pair .eq (.ref 2) (.imm 58), .sel (.ref 6) (.imm 58) (.imm 0), .sel (.ref 5) (.imm 17) (.ref 7), .sel (.ref 4) (.imm 6) (.ref 8), .pair .eq (.ref 0) (.imm 6), .pair .le (.ref 1) (.imm 65535), .pair .eq (.ref 3) (.imm 1), .sel (.ref 12) (.ref 9) (.imm 0), .sel (.ref 11) (.ref 13) (.imm 0), .sel (.ref 10) (.ref 14) (.imm 0)]
def machineProc72300 : Proc Load := ⟨4, native72300, (.ldr 15), 144⟩
def vmProc72300 : Proc Arg := ⟨4, source72300, (.ref 15), 144⟩
theorem checked72300 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native72300 (.ldr 15) =
      (vm calls (.ref 15) source72300 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native72300 (.ldr 15)
    source72300 (.ref 15) rfl rfl
#print axioms checked72300

def native72604 : List (Row Load) := [.pair .bit_and (.ldr 1) (.wide 65535 []), .pair .ushr (.ldr 1) (.wide 16 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .wadd (.ldr 0) (.ldr 4), .pair .wadd (.ldr 5) (.ldr 2)]
def source72604 : List (Row Arg) := [.pair .bit_and (.ref 1) (.imm 65535), .pair .ushr (.ref 1) (.imm 16), .pair .bit_and (.ref 3) (.imm 65535), .pair .wadd (.ref 0) (.ref 4), .pair .wadd (.ref 5) (.ref 2)]
def machineProc72604 : Proc Load := ⟨2, native72604, (.ldr 6), 64⟩
def vmProc72604 : Proc Arg := ⟨2, source72604, (.ref 6), 64⟩
theorem checked72604 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native72604 (.ldr 6) =
      (vm calls (.ref 6) source72604 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native72604 (.ldr 6)
    source72604 (.ref 6) rfl rfl
#print axioms checked72604

def native72716 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .bit_and (.ldr 1) (.wide 15 []), .pair .shl (.ldr 2) (.wide 16 []), .pair .bit_or (.ldr 2) (.ldr 4), .pair .ushr (.ldr 5) (.ldr 3), .pair .wsub (.wide 0 []) (.ldr 6), .pair .bit_and (.ldr 6) (.ldr 7), .pair .shl (.ldr 8) (.ldr 3), .pair .ushr (.ldr 9) (.wide 16 []), .pair .bit_or (.ldr 9) (.ldr 10), .pair .bit_and (.ldr 11) (.wide 65535 [])]
def source72716 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .bit_and (.ref 1) (.imm 15), .pair .shl (.ref 2) (.imm 16), .pair .bit_or (.ref 2) (.ref 4), .pair .ushr (.ref 5) (.ref 3), .pair .wsub (.imm 0) (.ref 6), .pair .bit_and (.ref 6) (.ref 7), .pair .shl (.ref 8) (.ref 3), .pair .ushr (.ref 9) (.imm 16), .pair .bit_or (.ref 9) (.ref 10), .pair .bit_and (.ref 11) (.imm 65535)]
def machineProc72716 : Proc Load := ⟨2, native72716, (.ldr 12), 112⟩
def vmProc72716 : Proc Arg := ⟨2, source72716, (.ref 12), 112⟩
theorem checked72716 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native72716 (.ldr 12) =
      (vm calls (.ref 12) source72716 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native72716 (.ldr 12)
    source72716 (.ref 12) rfl rfl
#print axioms checked72716

def native72924 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 0 []), .pair .lt (.ldr 0) (.ldr 1), .sel (.ldr 3) (.wide 1 []) (.wide 0 []), .sel (.ldr 2) (.ldr 4) (.wide 0 [])]
def source72924 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 0), .pair .lt (.ref 0) (.ref 1), .sel (.ref 3) (.imm 1) (.imm 0), .sel (.ref 2) (.ref 4) (.imm 0)]
def machineProc72924 : Proc Load := ⟨2, native72924, (.ldr 5), 64⟩
def vmProc72924 : Proc Arg := ⟨2, source72924, (.ref 5), 64⟩
theorem checked72924 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native72924 (.ldr 5) =
      (vm calls (.ref 5) source72924 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native72924 (.ldr 5)
    source72924 (.ref 5) rfl rfl
#print axioms checked72924

def native73044 : List (Row Load) := [.pair .lt (.ldr 1) (.ldr 0), .pair .eq (.ldr 1) (.ldr 0), .sel (.ldr 3) (.wide 1 []) (.wide 2 []), .sel (.ldr 2) (.wide 0 []) (.ldr 4)]
def source73044 : List (Row Arg) := [.pair .lt (.ref 1) (.ref 0), .pair .eq (.ref 1) (.ref 0), .sel (.ref 3) (.imm 1) (.imm 2), .sel (.ref 2) (.imm 0) (.ref 4)]
def machineProc73044 : Proc Load := ⟨2, native73044, (.ldr 5), 64⟩
def vmProc73044 : Proc Arg := ⟨2, source73044, (.ref 5), 64⟩
theorem checked73044 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native73044 (.ldr 5) =
      (vm calls (.ref 5) source73044 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native73044 (.ldr 5)
    source73044 (.ref 5) rfl rfl
#print axioms checked73044

def native73164 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 255 []), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .bit_and (.ldr 3) (.ldr 4), .pair .bit_and (.ldr 5) (.wide 111 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 7) (.ldr 6) (.ldr 5)]
def source73164 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 255), .pair .bit_and (.ref 1) (.imm 255), .pair .bit_and (.ref 3) (.ref 4), .pair .bit_and (.ref 5) (.imm 111), .pair .eq (.ref 2) (.imm 1), .sel (.ref 7) (.ref 6) (.ref 5)]
def machineProc73164 : Proc Load := ⟨3, native73164, (.ldr 8), 80⟩
def vmProc73164 : Proc Arg := ⟨3, source73164, (.ref 8), 80⟩
theorem checked73164 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native73164 (.ldr 8) =
      (vm calls (.ref 8) source73164 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native73164 (.ldr 8)
    source73164 (.ref 8) rfl rfl
#print axioms checked73164

def native73308 : List (Row Load) := [.pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 3) (.wide 1 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65023⟩]), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .shl (.ldr 9) (.wide 57 []), .pair .bit_or (.ldr 8) (.ldr 10), .sel (.ldr 5) (.ldr 11) (.ldr 0), .pair .ushr (.ldr 1) (.wide 1 []), .pair .bit_and (.ldr 13) (.wide 1 []), .pair .eq (.ldr 14) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 1 []), .pair .bit_and (.ldr 16) (.wide 3 []), .pair .bit_and (.ldr 12) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 62463⟩]), .pair .bit_and (.ldr 17) (.wide 3 []), .pair .shl (.ldr 19) (.wide 58 []), .pair .bit_or (.ldr 18) (.ldr 20), .sel (.ldr 15) (.ldr 21) (.ldr 12), .pair .ushr (.ldr 1) (.wide 2 []), .pair .bit_and (.ldr 23) (.wide 1 []), .pair .eq (.ldr 24) (.wide 1 []), .pair .bit_and (.ldr 22) (.wide 65535 [⟨1, 65295⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 3 []) (.wide 15 []), .pair .shl (.ldr 27) (.wide 20 []), .pair .bit_or (.ldr 26) (.ldr 28), .sel (.ldr 25) (.ldr 29) (.ldr 22), .pair .ushr (.ldr 1) (.wide 3 []), .pair .bit_and (.ldr 31) (.wide 1 []), .pair .eq (.ldr 32) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 3 []), .pair .bit_and (.ldr 34) (.wide 1 []), .pair .bit_and (.ldr 30) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 61439⟩]), .pair .bit_and (.ldr 35) (.wide 1 []), .pair .shl (.ldr 37) (.wide 60 []), .pair .bit_or (.ldr 36) (.ldr 38), .sel (.ldr 33) (.ldr 39) (.ldr 30), .pair .bit_and (.ldr 1) (.wide 15 []), .pair .gt (.ldr 41) (.wide 0 []), .pair .bit_and (.ldr 40) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65279⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 44) (.wide 56 []), .pair .bit_or (.ldr 43) (.ldr 45), .sel (.ldr 42) (.ldr 46) (.ldr 40)]
def source73308 : List (Row Arg) := [.pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 3) (.imm 1), .pair .eq (.ref 4) (.imm 1), .pair .ushr (.ref 2) (.imm 0), .pair .bit_and (.ref 6) (.imm 1), .pair .bit_and (.ref 0) (.imm 18302628885633695743), .pair .bit_and (.ref 7) (.imm 1), .pair .shl (.ref 9) (.imm 57), .pair .bit_or (.ref 8) (.ref 10), .sel (.ref 5) (.ref 11) (.ref 0), .pair .ushr (.ref 1) (.imm 1), .pair .bit_and (.ref 13) (.imm 1), .pair .eq (.ref 14) (.imm 1), .pair .ushr (.ref 2) (.imm 1), .pair .bit_and (.ref 16) (.imm 3), .pair .bit_and (.ref 12) (.imm 17582052945254416383), .pair .bit_and (.ref 17) (.imm 3), .pair .shl (.ref 19) (.imm 58), .pair .bit_or (.ref 18) (.ref 20), .sel (.ref 15) (.ref 21) (.ref 12), .pair .ushr (.ref 1) (.imm 2), .pair .bit_and (.ref 23) (.imm 1), .pair .eq (.ref 24) (.imm 1), .pair .bit_and (.ref 22) (.imm 18446744073693822975), .pair .bit_and (.imm 3) (.imm 15), .pair .shl (.ref 27) (.imm 20), .pair .bit_or (.ref 26) (.ref 28), .sel (.ref 25) (.ref 29) (.ref 22), .pair .ushr (.ref 1) (.imm 3), .pair .bit_and (.ref 31) (.imm 1), .pair .eq (.ref 32) (.imm 1), .pair .ushr (.ref 2) (.imm 3), .pair .bit_and (.ref 34) (.imm 1), .pair .bit_and (.ref 30) (.imm 17293822569102704639), .pair .bit_and (.ref 35) (.imm 1), .pair .shl (.ref 37) (.imm 60), .pair .bit_or (.ref 36) (.ref 38), .sel (.ref 33) (.ref 39) (.ref 30), .pair .bit_and (.ref 1) (.imm 15), .pair .gt (.ref 41) (.imm 0), .pair .bit_and (.ref 40) (.imm 18374686479671623679), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 44) (.imm 56), .pair .bit_or (.ref 43) (.ref 45), .sel (.ref 42) (.ref 46) (.ref 40)]
def machineProc73308 : Proc Load := ⟨3, native73308, (.ldr 47), 400⟩
def vmProc73308 : Proc Arg := ⟨3, source73308, (.ref 47), 400⟩
theorem checked73308 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 400 native73308 (.ldr 47) =
      (vm calls (.ref 47) source73308 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 400 native73308 (.ldr 47)
    source73308 (.ref 47) rfl rfl
#print axioms checked73308

def native74184 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 6144 []), .pair .eq (.ldr 1) (.wide 2048 []), .sel (.ldr 2) (.wide 0 []) (.wide 1 []), .pair .bit_and (.ldr 0) (.wide 768 []), .pair .eq (.ldr 4) (.wide 256 []), .sel (.ldr 5) (.wide 376 []) (.wide 1 []), .pair .bit_and (.ldr 0) (.wide 1024 []), .pair .eq (.ldr 7) (.wide 1024 []), .pair .bit_and (.ldr 0) (.wide 128 []), .pair .eq (.ldr 9) (.wide 128 []), .sel (.ldr 8) (.wide 303 []) (.wide 2 []), .sel (.ldr 10) (.ldr 6) (.ldr 11), .pair .bit_and (.ldr 0) (.wide 32 []), .pair .eq (.ldr 13) (.wide 32 []), .pair .bit_and (.ldr 0) (.wide 128 []), .pair .eq (.ldr 15) (.wide 128 []), .sel (.ldr 16) (.wide 303 []) (.wide 296 []), .sel (.ldr 14) (.ldr 12) (.ldr 17), .pair .bit_and (.ldr 0) (.wide 64 []), .pair .eq (.ldr 19) (.wide 64 []), .sel (.ldr 20) (.ldr 18) (.wide 296 []), .pair .bit_and (.ldr 0) (.wide 28 []), .pair .eq (.ldr 22) (.wide 28 []), .sel (.ldr 3) (.ldr 21) (.wide 365 []), .sel (.ldr 23) (.ldr 24) (.wide 365 []), .pair .bit_and (.ldr 0) (.wide 9216 []), .pair .eq (.ldr 26) (.wide 9216 []), .sel (.ldr 27) (.wide 303 []) (.ldr 25), .pair .bit_and (.ldr 0) (.wide 2 []), .pair .eq (.ldr 29) (.wide 2 []), .sel (.ldr 30) (.ldr 28) (.wide 296 []), .pair .bit_and (.ldr 0) (.wide 1 []), .pair .eq (.ldr 32) (.wide 1 []), .sel (.ldr 33) (.ldr 31) (.wide 326 [])]
def source74184 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 6144), .pair .eq (.ref 1) (.imm 2048), .sel (.ref 2) (.imm 0) (.imm 1), .pair .bit_and (.ref 0) (.imm 768), .pair .eq (.ref 4) (.imm 256), .sel (.ref 5) (.imm 376) (.imm 1), .pair .bit_and (.ref 0) (.imm 1024), .pair .eq (.ref 7) (.imm 1024), .pair .bit_and (.ref 0) (.imm 128), .pair .eq (.ref 9) (.imm 128), .sel (.ref 8) (.imm 303) (.imm 2), .sel (.ref 10) (.ref 6) (.ref 11), .pair .bit_and (.ref 0) (.imm 32), .pair .eq (.ref 13) (.imm 32), .pair .bit_and (.ref 0) (.imm 128), .pair .eq (.ref 15) (.imm 128), .sel (.ref 16) (.imm 303) (.imm 296), .sel (.ref 14) (.ref 12) (.ref 17), .pair .bit_and (.ref 0) (.imm 64), .pair .eq (.ref 19) (.imm 64), .sel (.ref 20) (.ref 18) (.imm 296), .pair .bit_and (.ref 0) (.imm 28), .pair .eq (.ref 22) (.imm 28), .sel (.ref 3) (.ref 21) (.imm 365), .sel (.ref 23) (.ref 24) (.imm 365), .pair .bit_and (.ref 0) (.imm 9216), .pair .eq (.ref 26) (.imm 9216), .sel (.ref 27) (.imm 303) (.ref 25), .pair .bit_and (.ref 0) (.imm 2), .pair .eq (.ref 29) (.imm 2), .sel (.ref 30) (.ref 28) (.imm 296), .pair .bit_and (.ref 0) (.imm 1), .pair .eq (.ref 32) (.imm 1), .sel (.ref 33) (.ref 31) (.imm 326)]
def machineProc74184 : Proc Load := ⟨1, native74184, (.ldr 34), 288⟩
def vmProc74184 : Proc Arg := ⟨1, source74184, (.ref 34), 288⟩
theorem checked74184 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 288 native74184 (.ldr 34) =
      (vm calls (.ref 34) source74184 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 288 native74184 (.ldr 34)
    source74184 (.ref 34) rfl rfl
#print axioms checked74184

def native74896 : List (Row Load) := [.call 63032 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .call 63032 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 5) (.wide 1 []) (.ldr 7), .pair .eq (.ldr 0) (.wide 4 []), .call 63904 [(.wide 200 []), (.wide 13 []), (.wide 1 []), (.ldr 3)], .pair .eq (.ldr 0) (.wide 5 []), .call 63904 [(.wide 200 []), (.wide 14 []), (.wide 1 []), (.ldr 3)], .pair .eq (.ldr 8) (.wide 1 []), .call 63904 [(.wide 200 []), (.wide 15 []), (.ldr 1), (.ldr 3)], .call 63904 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 4)], .sel (.ldr 13) (.ldr 14) (.ldr 15), .sel (.ldr 11) (.ldr 12) (.ldr 16), .sel (.ldr 9) (.ldr 10) (.ldr 17)]
def source74896 : List (Row Arg) := [.call 63032 [(.imm 200), (.imm 1), (.imm 1), (.ref 2)], .call 63032 [(.imm 405), (.imm 1), (.imm 1), (.ref 2)], .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 2), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 5) (.imm 1) (.ref 7), .pair .eq (.ref 0) (.imm 4), .call 63904 [(.imm 200), (.imm 13), (.imm 1), (.ref 3)], .pair .eq (.ref 0) (.imm 5), .call 63904 [(.imm 200), (.imm 14), (.imm 1), (.ref 3)], .pair .eq (.ref 8) (.imm 1), .call 63904 [(.imm 200), (.imm 15), (.ref 1), (.ref 3)], .call 63904 [(.imm 405), (.imm 30), (.imm 1), (.ref 4)], .sel (.ref 13) (.ref 14) (.ref 15), .sel (.ref 11) (.ref 12) (.ref 16), .sel (.ref 9) (.ref 10) (.ref 17)]
def machineProc74896 : Proc Load := ⟨3, native74896, (.ldr 18), 160⟩
def vmProc74896 : Proc Arg := ⟨3, source74896, (.ref 18), 160⟩
theorem checked74896 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native74896 (.ldr 18) =
      (vm calls (.ref 18) source74896 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native74896 (.ldr 18)
    source74896 (.ref 18) rfl rfl
#print axioms checked74896

def native75320 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .ushr (.ldr 1) (.wide 32 []), .pair .ushr (.ldr 2) (.wide 32 []), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 8) (.ldr 10), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 9) (.ldr 12), .pair .ushr (.ldr 3) (.wide 32 []), .pair .bit_and (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 14) (.ldr 15), .sel (.ldr 13) (.ldr 16) (.wide 0 []), .sel (.ldr 11) (.ldr 17) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 19) (.wide 15 []), .pair .eq (.ldr 20) (.wide 15 []), .call 52876 [(.ldr 8)], .pair .eq (.ldr 22) (.wide 1 []), .call 52876 [(.ldr 9)], .pair .eq (.ldr 24) (.wide 1 []), .sel (.ldr 23) (.ldr 25) (.wide 0 []), .sel (.ldr 21) (.ldr 26) (.wide 0 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .eq (.ldr 7) (.wide 2 []), .sel (.ldr 29) (.wide 2 []) (.wide 0 []), .pair .eq (.ldr 5) (.wide 2 []), .pair .eq (.ldr 7) (.wide 5 []), .sel (.ldr 18) (.wide 3 []) (.wide 0 []), .sel (.ldr 32) (.ldr 33) (.wide 0 []), .sel (.ldr 31) (.ldr 34) (.wide 0 []), .sel (.ldr 28) (.ldr 30) (.ldr 35), .sel (.ldr 27) (.ldr 36) (.wide 0 [])]
def source75320 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 6) (.imm 255), .pair .ushr (.ref 1) (.imm 32), .pair .ushr (.ref 2) (.imm 32), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .eq (.ref 8) (.ref 10), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .eq (.ref 9) (.ref 12), .pair .ushr (.ref 3) (.imm 32), .pair .bit_and (.ref 3) (.imm 4294967295), .pair .eq (.ref 14) (.ref 15), .sel (.ref 13) (.ref 16) (.imm 0), .sel (.ref 11) (.ref 17) (.imm 0), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 19) (.imm 15), .pair .eq (.ref 20) (.imm 15), .call 52876 [(.ref 8)], .pair .eq (.ref 22) (.imm 1), .call 52876 [(.ref 9)], .pair .eq (.ref 24) (.imm 1), .sel (.ref 23) (.ref 25) (.imm 0), .sel (.ref 21) (.ref 26) (.imm 0), .pair .eq (.ref 5) (.imm 1), .pair .eq (.ref 7) (.imm 2), .sel (.ref 29) (.imm 2) (.imm 0), .pair .eq (.ref 5) (.imm 2), .pair .eq (.ref 7) (.imm 5), .sel (.ref 18) (.imm 3) (.imm 0), .sel (.ref 32) (.ref 33) (.imm 0), .sel (.ref 31) (.ref 34) (.imm 0), .sel (.ref 28) (.ref 30) (.ref 35), .sel (.ref 27) (.ref 36) (.imm 0)]
def machineProc75320 : Proc Load := ⟨4, native75320, (.ldr 37), 320⟩
def vmProc75320 : Proc Arg := ⟨4, source75320, (.ref 37), 320⟩
theorem checked75320 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 320 native75320 (.ldr 37) =
      (vm calls (.ref 37) source75320 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 320 native75320 (.ldr 37)
    source75320 (.ref 37) rfl rfl
#print axioms checked75320

def native76036 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 32 []), .pair .bit_and (.ldr 6) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 8) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 3) (.ldr 5), .pair .bit_and (.ldr 10) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 9) (.ldr 11), .call 60676 [(.ldr 12), (.wide 16 [])], .pair .wadd (.ldr 7) (.ldr 13), .pair .bit_and (.ldr 14) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 5) (.ldr 15), .call 60676 [(.ldr 16), (.wide 12 [])], .pair .wadd (.ldr 11) (.ldr 17), .pair .bit_and (.ldr 18) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 13) (.ldr 19), .call 60676 [(.ldr 20), (.wide 8 [])], .pair .wadd (.ldr 15) (.ldr 21), .pair .bit_and (.ldr 22) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 17) (.ldr 23), .call 60676 [(.ldr 24), (.wide 7 [])], .pair .shl (.ldr 19) (.wide 32 []), .pair .bit_or (.ldr 26) (.ldr 25)]
def source76036 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 32), .pair .bit_and (.ref 6) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 8) (.imm 4294967295), .pair .wadd (.ref 3) (.ref 5), .pair .bit_and (.ref 10) (.imm 4294967295), .pair .bit_xor (.ref 9) (.ref 11), .call 60676 [(.ref 12), (.imm 16)], .pair .wadd (.ref 7) (.ref 13), .pair .bit_and (.ref 14) (.imm 4294967295), .pair .bit_xor (.ref 5) (.ref 15), .call 60676 [(.ref 16), (.imm 12)], .pair .wadd (.ref 11) (.ref 17), .pair .bit_and (.ref 18) (.imm 4294967295), .pair .bit_xor (.ref 13) (.ref 19), .call 60676 [(.ref 20), (.imm 8)], .pair .wadd (.ref 15) (.ref 21), .pair .bit_and (.ref 22) (.imm 4294967295), .pair .bit_xor (.ref 17) (.ref 23), .call 60676 [(.ref 24), (.imm 7)], .pair .shl (.ref 19) (.imm 32), .pair .bit_or (.ref 26) (.ref 25)]
def machineProc76036 : Proc Load := ⟨2, native76036, (.ldr 27), 240⟩
def vmProc76036 : Proc Arg := ⟨2, source76036, (.ref 27), 240⟩
theorem checked76036 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native76036 (.ldr 27) =
      (vm calls (.ref 27) source76036 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native76036 (.ldr 27)
    source76036 (.ref 27) rfl rfl
#print axioms checked76036

def native76532 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 6) (.wide 63 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 8) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 10) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 32 []), .pair .ushr (.ldr 2) (.wide 32 []), .pair .eq (.ldr 12) (.ldr 13), .call 22580 [(.ldr 1), (.ldr 2)], .pair .ushr (.ldr 7) (.wide 2 []), .pair .bit_and (.ldr 16) (.wide 1 []), .pair .eq (.ldr 17) (.wide 1 []), .pair .ushr (.ldr 7) (.wide 4 []), .pair .bit_and (.ldr 19) (.wide 1 []), .pair .eq (.ldr 20) (.wide 1 []), .sel (.ldr 21) (.wide 3 []) (.wide 0 []), .pair .eq (.ldr 7) (.wide 18 []), .pair .eq (.ldr 9) (.wide 0 []), .sel (.ldr 24) (.wide 1 []) (.wide 0 []), .sel (.ldr 23) (.ldr 25) (.wide 0 []), .sel (.ldr 18) (.ldr 22) (.ldr 26), .sel (.ldr 14) (.ldr 27) (.wide 0 []), .pair .eq (.ldr 15) (.wide 0 []), .pair .shl (.ldr 11) (.wide 8 []), .pair .bit_or (.wide 2 []) (.ldr 30), .pair .eq (.ldr 15) (.wide 1 []), .sel (.ldr 32) (.wide 4 []) (.wide 0 []), .sel (.ldr 29) (.ldr 31) (.ldr 33), .pair .gt (.ldr 9) (.wide 0 []), .pair .eq (.ldr 11) (.wide 1 []), .sel (.ldr 35) (.wide 1 []) (.ldr 36), .sel (.ldr 14) (.ldr 34) (.wide 0 []), .sel (.ldr 37) (.ldr 38) (.wide 0 []), .pair .eq (.ldr 15) (.wide 0 []), .sel (.ldr 40) (.wide 3 []) (.wide 0 []), .pair .bit_and (.ldr 7) (.wide 18 []), .pair .eq (.ldr 42) (.wide 16 []), .sel (.ldr 43) (.ldr 39) (.wide 0 []), .sel (.ldr 18) (.ldr 41) (.ldr 44), .pair .eq (.ldr 5) (.wide 1 []), .pair .eq (.ldr 5) (.wide 2 []), .sel (.ldr 47) (.ldr 45) (.wide 0 []), .sel (.ldr 46) (.ldr 28) (.ldr 48)]
def source76532 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 6) (.imm 63), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 8) (.imm 65535), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 10) (.imm 1), .pair .ushr (.ref 1) (.imm 32), .pair .ushr (.ref 2) (.imm 32), .pair .eq (.ref 12) (.ref 13), .call 22580 [(.ref 1), (.ref 2)], .pair .ushr (.ref 7) (.imm 2), .pair .bit_and (.ref 16) (.imm 1), .pair .eq (.ref 17) (.imm 1), .pair .ushr (.ref 7) (.imm 4), .pair .bit_and (.ref 19) (.imm 1), .pair .eq (.ref 20) (.imm 1), .sel (.ref 21) (.imm 3) (.imm 0), .pair .eq (.ref 7) (.imm 18), .pair .eq (.ref 9) (.imm 0), .sel (.ref 24) (.imm 1) (.imm 0), .sel (.ref 23) (.ref 25) (.imm 0), .sel (.ref 18) (.ref 22) (.ref 26), .sel (.ref 14) (.ref 27) (.imm 0), .pair .eq (.ref 15) (.imm 0), .pair .shl (.ref 11) (.imm 8), .pair .bit_or (.imm 2) (.ref 30), .pair .eq (.ref 15) (.imm 1), .sel (.ref 32) (.imm 4) (.imm 0), .sel (.ref 29) (.ref 31) (.ref 33), .pair .gt (.ref 9) (.imm 0), .pair .eq (.ref 11) (.imm 1), .sel (.ref 35) (.imm 1) (.ref 36), .sel (.ref 14) (.ref 34) (.imm 0), .sel (.ref 37) (.ref 38) (.imm 0), .pair .eq (.ref 15) (.imm 0), .sel (.ref 40) (.imm 3) (.imm 0), .pair .bit_and (.ref 7) (.imm 18), .pair .eq (.ref 42) (.imm 16), .sel (.ref 43) (.ref 39) (.imm 0), .sel (.ref 18) (.ref 41) (.ref 44), .pair .eq (.ref 5) (.imm 1), .pair .eq (.ref 5) (.imm 2), .sel (.ref 47) (.ref 45) (.imm 0), .sel (.ref 46) (.ref 28) (.ref 48)]
def machineProc76532 : Proc Load := ⟨4, native76532, (.ldr 49), 416⟩
def vmProc76532 : Proc Arg := ⟨4, source76532, (.ref 49), 416⟩
theorem checked76532 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 416 native76532 (.ldr 49) =
      (vm calls (.ref 49) source76532 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 416 native76532 (.ldr 49)
    source76532 (.ref 49) rfl rfl
#print axioms checked76532

def compiled : Program Load := [(0,machineProc0), (140,machineProc140), (272,machineProc272), (916,machineProc916), (1172,machineProc1172), (1692,machineProc1692), (1748,machineProc1748), (2400,machineProc2400), (2632,machineProc2632), (3000,machineProc3000), (3248,machineProc3248), (3516,machineProc3516), (3688,machineProc3688), (4200,machineProc4200), (4360,machineProc4360), (4616,machineProc4616), (4692,machineProc4692), (6176,machineProc6176), (6652,machineProc6652), (6832,machineProc6832), (6904,machineProc6904), (6968,machineProc6968), (7088,machineProc7088), (7168,machineProc7168), (7376,machineProc7376), (7492,machineProc7492), (8156,machineProc8156), (8404,machineProc8404), (8520,machineProc8520), (8668,machineProc8668), (8716,machineProc8716), (8856,machineProc8856), (9192,machineProc9192), (9824,machineProc9824), (10356,machineProc10356), (10740,machineProc10740), (11020,machineProc11020), (11204,machineProc11204), (11504,machineProc11504), (11692,machineProc11692), (12084,machineProc12084), (12280,machineProc12280), (12480,machineProc12480), (13084,machineProc13084), (13160,machineProc13160), (13328,machineProc13328), (13500,machineProc13500), (13920,machineProc13920), (14040,machineProc14040), (14360,machineProc14360), (14464,machineProc14464), (18436,machineProc18436), (18752,machineProc18752), (18940,machineProc18940), (19144,machineProc19144), (19204,machineProc19204), (19844,machineProc19844), (20236,machineProc20236), (20540,machineProc20540), (20756,machineProc20756), (21704,machineProc21704), (22068,machineProc22068), (22376,machineProc22376), (22580,machineProc22580), (22736,machineProc22736), (23144,machineProc23144), (23192,machineProc23192), (23508,machineProc23508), (23644,machineProc23644), (24060,machineProc24060), (24604,machineProc24604), (24768,machineProc24768), (25144,machineProc25144), (25808,machineProc25808), (25960,machineProc25960), (26680,machineProc26680), (27708,machineProc27708), (28052,machineProc28052), (28388,machineProc28388), (28680,machineProc28680), (28836,machineProc28836), (28980,machineProc28980), (29100,machineProc29100), (29240,machineProc29240), (29296,machineProc29296), (29564,machineProc29564), (30328,machineProc30328), (31040,machineProc31040), (32528,machineProc32528), (32648,machineProc32648), (33128,machineProc33128), (33332,machineProc33332), (33468,machineProc33468), (33592,machineProc33592), (35036,machineProc35036), (35220,machineProc35220), (35340,machineProc35340), (35620,machineProc35620), (35760,machineProc35760), (36036,machineProc36036), (36312,machineProc36312), (36508,machineProc36508), (36760,machineProc36760), (36828,machineProc36828), (37352,machineProc37352), (37644,machineProc37644), (38172,machineProc38172), (38388,machineProc38388), (38592,machineProc38592), (38656,machineProc38656), (38944,machineProc38944), (39000,machineProc39000), (39416,machineProc39416), (39560,machineProc39560), (39808,machineProc39808), (40064,machineProc40064), (40280,machineProc40280), (40508,machineProc40508), (41012,machineProc41012), (41128,machineProc41128), (41312,machineProc41312), (41788,machineProc41788), (41972,machineProc41972), (42188,machineProc42188), (42396,machineProc42396), (42652,machineProc42652), (43324,machineProc43324), (43480,machineProc43480), (43540,machineProc43540), (43888,machineProc43888), (44332,machineProc44332), (44752,machineProc44752), (45360,machineProc45360), (46584,machineProc46584), (46840,machineProc46840), (47020,machineProc47020), (47208,machineProc47208), (47312,machineProc47312), (47424,machineProc47424), (47952,machineProc47952), (48228,machineProc48228), (48472,machineProc48472), (48672,machineProc48672), (48788,machineProc48788), (49168,machineProc49168), (49284,machineProc49284), (49420,machineProc49420), (49560,machineProc49560), (49632,machineProc49632), (49796,machineProc49796), (50876,machineProc50876), (51092,machineProc51092), (51324,machineProc51324), (51812,machineProc51812), (51960,machineProc51960), (52268,machineProc52268), (52876,machineProc52876), (53132,machineProc53132), (53376,machineProc53376), (54204,machineProc54204), (54764,machineProc54764), (55320,machineProc55320), (55608,machineProc55608), (55680,machineProc55680), (56072,machineProc56072), (56456,machineProc56456), (56660,machineProc56660), (57532,machineProc57532), (57752,machineProc57752), (57884,machineProc57884), (58452,machineProc58452), (58912,machineProc58912), (59484,machineProc59484), (59728,machineProc59728), (59792,machineProc59792), (60004,machineProc60004), (60280,machineProc60280), (60676,machineProc60676), (60844,machineProc60844), (61088,machineProc61088), (61164,machineProc61164), (61676,machineProc61676), (61956,machineProc61956), (62160,machineProc62160), (62280,machineProc62280), (62420,machineProc62420), (62688,machineProc62688), (62808,machineProc62808), (62924,machineProc62924), (63032,machineProc63032), (63536,machineProc63536), (63644,machineProc63644), (63812,machineProc63812), (63904,machineProc63904), (64236,machineProc64236), (64540,machineProc64540), (64712,machineProc64712), (65092,machineProc65092), (65232,machineProc65232), (65740,machineProc65740), (66216,machineProc66216), (66456,machineProc66456), (66744,machineProc66744), (67836,machineProc67836), (68308,machineProc68308), (69168,machineProc69168), (70272,machineProc70272), (70968,machineProc70968), (71316,machineProc71316), (71776,machineProc71776), (71996,machineProc71996), (72300,machineProc72300), (72604,machineProc72604), (72716,machineProc72716), (72924,machineProc72924), (73044,machineProc73044), (73164,machineProc73164), (73308,machineProc73308), (74184,machineProc74184), (74896,machineProc74896), (75320,machineProc75320), (76036,machineProc76036), (76532,machineProc76532)]
def expected : Program Arg := [(0,vmProc0), (140,vmProc140), (272,vmProc272), (916,vmProc916), (1172,vmProc1172), (1692,vmProc1692), (1748,vmProc1748), (2400,vmProc2400), (2632,vmProc2632), (3000,vmProc3000), (3248,vmProc3248), (3516,vmProc3516), (3688,vmProc3688), (4200,vmProc4200), (4360,vmProc4360), (4616,vmProc4616), (4692,vmProc4692), (6176,vmProc6176), (6652,vmProc6652), (6832,vmProc6832), (6904,vmProc6904), (6968,vmProc6968), (7088,vmProc7088), (7168,vmProc7168), (7376,vmProc7376), (7492,vmProc7492), (8156,vmProc8156), (8404,vmProc8404), (8520,vmProc8520), (8668,vmProc8668), (8716,vmProc8716), (8856,vmProc8856), (9192,vmProc9192), (9824,vmProc9824), (10356,vmProc10356), (10740,vmProc10740), (11020,vmProc11020), (11204,vmProc11204), (11504,vmProc11504), (11692,vmProc11692), (12084,vmProc12084), (12280,vmProc12280), (12480,vmProc12480), (13084,vmProc13084), (13160,vmProc13160), (13328,vmProc13328), (13500,vmProc13500), (13920,vmProc13920), (14040,vmProc14040), (14360,vmProc14360), (14464,vmProc14464), (18436,vmProc18436), (18752,vmProc18752), (18940,vmProc18940), (19144,vmProc19144), (19204,vmProc19204), (19844,vmProc19844), (20236,vmProc20236), (20540,vmProc20540), (20756,vmProc20756), (21704,vmProc21704), (22068,vmProc22068), (22376,vmProc22376), (22580,vmProc22580), (22736,vmProc22736), (23144,vmProc23144), (23192,vmProc23192), (23508,vmProc23508), (23644,vmProc23644), (24060,vmProc24060), (24604,vmProc24604), (24768,vmProc24768), (25144,vmProc25144), (25808,vmProc25808), (25960,vmProc25960), (26680,vmProc26680), (27708,vmProc27708), (28052,vmProc28052), (28388,vmProc28388), (28680,vmProc28680), (28836,vmProc28836), (28980,vmProc28980), (29100,vmProc29100), (29240,vmProc29240), (29296,vmProc29296), (29564,vmProc29564), (30328,vmProc30328), (31040,vmProc31040), (32528,vmProc32528), (32648,vmProc32648), (33128,vmProc33128), (33332,vmProc33332), (33468,vmProc33468), (33592,vmProc33592), (35036,vmProc35036), (35220,vmProc35220), (35340,vmProc35340), (35620,vmProc35620), (35760,vmProc35760), (36036,vmProc36036), (36312,vmProc36312), (36508,vmProc36508), (36760,vmProc36760), (36828,vmProc36828), (37352,vmProc37352), (37644,vmProc37644), (38172,vmProc38172), (38388,vmProc38388), (38592,vmProc38592), (38656,vmProc38656), (38944,vmProc38944), (39000,vmProc39000), (39416,vmProc39416), (39560,vmProc39560), (39808,vmProc39808), (40064,vmProc40064), (40280,vmProc40280), (40508,vmProc40508), (41012,vmProc41012), (41128,vmProc41128), (41312,vmProc41312), (41788,vmProc41788), (41972,vmProc41972), (42188,vmProc42188), (42396,vmProc42396), (42652,vmProc42652), (43324,vmProc43324), (43480,vmProc43480), (43540,vmProc43540), (43888,vmProc43888), (44332,vmProc44332), (44752,vmProc44752), (45360,vmProc45360), (46584,vmProc46584), (46840,vmProc46840), (47020,vmProc47020), (47208,vmProc47208), (47312,vmProc47312), (47424,vmProc47424), (47952,vmProc47952), (48228,vmProc48228), (48472,vmProc48472), (48672,vmProc48672), (48788,vmProc48788), (49168,vmProc49168), (49284,vmProc49284), (49420,vmProc49420), (49560,vmProc49560), (49632,vmProc49632), (49796,vmProc49796), (50876,vmProc50876), (51092,vmProc51092), (51324,vmProc51324), (51812,vmProc51812), (51960,vmProc51960), (52268,vmProc52268), (52876,vmProc52876), (53132,vmProc53132), (53376,vmProc53376), (54204,vmProc54204), (54764,vmProc54764), (55320,vmProc55320), (55608,vmProc55608), (55680,vmProc55680), (56072,vmProc56072), (56456,vmProc56456), (56660,vmProc56660), (57532,vmProc57532), (57752,vmProc57752), (57884,vmProc57884), (58452,vmProc58452), (58912,vmProc58912), (59484,vmProc59484), (59728,vmProc59728), (59792,vmProc59792), (60004,vmProc60004), (60280,vmProc60280), (60676,vmProc60676), (60844,vmProc60844), (61088,vmProc61088), (61164,vmProc61164), (61676,vmProc61676), (61956,vmProc61956), (62160,vmProc62160), (62280,vmProc62280), (62420,vmProc62420), (62688,vmProc62688), (62808,vmProc62808), (62924,vmProc62924), (63032,vmProc63032), (63536,vmProc63536), (63644,vmProc63644), (63812,vmProc63812), (63904,vmProc63904), (64236,vmProc64236), (64540,vmProc64540), (64712,vmProc64712), (65092,vmProc65092), (65232,vmProc65232), (65740,vmProc65740), (66216,vmProc66216), (66456,vmProc66456), (66744,vmProc66744), (67836,vmProc67836), (68308,vmProc68308), (69168,vmProc69168), (70272,vmProc70272), (70968,vmProc70968), (71316,vmProc71316), (71776,vmProc71776), (71996,vmProc71996), (72300,vmProc72300), (72604,vmProc72604), (72716,vmProc72716), (72924,vmProc72924), (73044,vmProc73044), (73164,vmProc73164), (73308,vmProc73308), (74184,vmProc74184), (74896,vmProc74896), (75320,vmProc75320), (76036,vmProc76036), (76532,vmProc76532)]
theorem checked_program (resume : Nat → Nat → Word) (depth : Nat) (sp lr : Word)
    (target : Nat) (args : List Word) :
    enter compiled resume depth sp lr target args =
      (invoke expected depth target args).map (fun v => (v,lr,sp)) :=
  linked_correct compiled resume depth sp lr target args
#print axioms checked_program
end BAIFAIProver.Arm64
