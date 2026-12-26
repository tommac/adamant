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

def native1748 : List (Row Load) := [.call 56144 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .call 56144 [(.wide 404 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .call 56144 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .pair .eq (.ldr 0) (.wide 7 []), .pair .eq (.ldr 1) (.wide 4 []), .call 61236 [(.wide 200 []), (.wide 25 []), (.wide 1 []), (.ldr 3)], .pair .eq (.ldr 1) (.wide 1 []), .call 61236 [(.wide 200 []), (.wide 26 []), (.wide 1 []), (.ldr 3)], .call 61236 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 9) (.ldr 10) (.ldr 11), .sel (.ldr 7) (.ldr 8) (.ldr 12), .pair .eq (.ldr 0) (.wide 8 []), .pair .eq (.ldr 1) (.wide 4 []), .call 61236 [(.wide 200 []), (.wide 27 []), (.wide 1 []), (.ldr 3)], .call 61236 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 15) (.ldr 16) (.ldr 17), .pair .eq (.ldr 0) (.wide 9 []), .pair .eq (.ldr 1) (.wide 3 []), .call 61236 [(.wide 200 []), (.wide 28 []), (.wide 1 []), (.ldr 3)], .call 61236 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 20) (.ldr 21) (.ldr 22), .call 61236 [(.wide 404 []), (.wide 3 []), (.wide 1 []), (.ldr 4)], .sel (.ldr 19) (.ldr 23) (.ldr 24), .sel (.ldr 14) (.ldr 18) (.ldr 25), .sel (.ldr 6) (.ldr 13) (.ldr 26)]
def source1748 : List (Row Arg) := [.call 56144 [(.imm 200), (.imm 1), (.imm 1), (.ref 2)], .call 56144 [(.imm 404), (.imm 1), (.imm 1), (.ref 2)], .call 56144 [(.imm 405), (.imm 1), (.imm 1), (.ref 2)], .pair .eq (.ref 0) (.imm 7), .pair .eq (.ref 1) (.imm 4), .call 61236 [(.imm 200), (.imm 25), (.imm 1), (.ref 3)], .pair .eq (.ref 1) (.imm 1), .call 61236 [(.imm 200), (.imm 26), (.imm 1), (.ref 3)], .call 61236 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 9) (.ref 10) (.ref 11), .sel (.ref 7) (.ref 8) (.ref 12), .pair .eq (.ref 0) (.imm 8), .pair .eq (.ref 1) (.imm 4), .call 61236 [(.imm 200), (.imm 27), (.imm 1), (.ref 3)], .call 61236 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 15) (.ref 16) (.ref 17), .pair .eq (.ref 0) (.imm 9), .pair .eq (.ref 1) (.imm 3), .call 61236 [(.imm 200), (.imm 28), (.imm 1), (.ref 3)], .call 61236 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 20) (.ref 21) (.ref 22), .call 61236 [(.imm 404), (.imm 3), (.imm 1), (.ref 4)], .sel (.ref 19) (.ref 23) (.ref 24), .sel (.ref 14) (.ref 18) (.ref 25), .sel (.ref 6) (.ref 13) (.ref 26)]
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

def native3516 : List (Row Load) := [.pair .bit_and (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 4) (.wide 511 []), .pair .ushr (.ldr 0) (.wide 24 []), .pair .bit_and (.ldr 6) (.wide 255 []), .call 70192 [(.ldr 7), (.ldr 2), (.wide 0 [])], .pair .bit_and (.ldr 3) (.wide 65535 []), .call 17568 [(.ldr 5), (.wide 9 []), (.ldr 8), (.ldr 9)]]
def source3516 : List (Row Arg) := [.pair .bit_and (.ref 0) (.ref 1), .pair .bit_and (.ref 4) (.imm 511), .pair .ushr (.ref 0) (.imm 24), .pair .bit_and (.ref 6) (.imm 255), .call 70192 [(.ref 7), (.ref 2), (.imm 0)], .pair .bit_and (.ref 3) (.imm 65535), .call 17568 [(.ref 5), (.imm 9), (.ref 8), (.ref 9)]]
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

def native8156 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 1 []), .pair .gt (.ldr 0) (.wide 15 []), .sel (.ldr 2) (.wide 0 []) (.ldr 0), .sel (.ldr 1) (.wide 0 []) (.ldr 3)]
def source8156 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 1), .pair .gt (.ref 0) (.imm 15), .sel (.ref 2) (.imm 0) (.ref 0), .sel (.ref 1) (.imm 0) (.ref 3)]
def machineProc8156 : Proc Load := ⟨1, native8156, (.ldr 4), 48⟩
def vmProc8156 : Proc Arg := ⟨1, source8156, (.ref 4), 48⟩
theorem checked8156 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native8156 (.ldr 4) =
      (vm calls (.ref 4) source8156 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native8156 (.ldr 4)
    source8156 (.ref 4) rfl rfl
#print axioms checked8156

def native8272 : List (Row Load) := [.pair .bit_and (.ldr 1) (.wide 65535 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .shl (.ldr 4) (.wide 16 []), .pair .bit_and (.ldr 2) (.wide 255 []), .pair .shl (.ldr 6) (.wide 24 []), .pair .bit_or (.ldr 5) (.ldr 7), .pair .bit_or (.ldr 3) (.ldr 8)]
def source8272 : List (Row Arg) := [.pair .bit_and (.ref 1) (.imm 65535), .pair .bit_and (.ref 0) (.imm 255), .pair .shl (.ref 4) (.imm 16), .pair .bit_and (.ref 2) (.imm 255), .pair .shl (.ref 6) (.imm 24), .pair .bit_or (.ref 5) (.ref 7), .pair .bit_or (.ref 3) (.ref 8)]
def machineProc8272 : Proc Load := ⟨3, native8272, (.ldr 9), 96⟩
def vmProc8272 : Proc Arg := ⟨3, source8272, (.ref 9), 96⟩
theorem checked8272 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native8272 (.ldr 9) =
      (vm calls (.ref 9) source8272 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native8272 (.ldr 9)
    source8272 (.ref 9) rfl rfl
#print axioms checked8272

def native8420 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 1023⟩])]
def source8420 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 67108863)]
def machineProc8420 : Proc Load := ⟨1, native8420, (.ldr 1), 32⟩
def vmProc8420 : Proc Arg := ⟨1, source8420, (.ref 1), 32⟩
theorem checked8420 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native8420 (.ldr 1) =
      (vm calls (.ref 1) source8420 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native8420 (.ldr 1)
    source8420 (.ref 1) rfl rfl
#print axioms checked8420

def native8468 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .wadd (.ldr 1) (.ldr 2), .pair .le (.ldr 4) (.wide 17408 []), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.ldr 6) (.wide 0 [])]
def source8468 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .wadd (.ref 1) (.ref 2), .pair .le (.ref 4) (.imm 17408), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 3) (.ref 6) (.imm 0)]
def machineProc8468 : Proc Load := ⟨3, native8468, (.ldr 7), 80⟩
def vmProc8468 : Proc Arg := ⟨3, source8468, (.ref 7), 80⟩
theorem checked8468 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native8468 (.ldr 7) =
      (vm calls (.ref 7) source8468 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native8468 (.ldr 7)
    source8468 (.ref 7) rfl rfl
#print axioms checked8468

def native8608 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 46 []), .pair .ge (.ldr 0) (.wide 48 []), .pair .le (.ldr 0) (.wide 58 []), .sel (.ldr 2) (.ldr 3) (.wide 0 []), .pair .ge (.ldr 0) (.wide 65 []), .pair .le (.ldr 0) (.wide 70 []), .sel (.ldr 5) (.ldr 6) (.wide 0 []), .pair .ge (.ldr 0) (.wide 97 []), .pair .le (.ldr 0) (.wide 102 []), .sel (.ldr 8) (.ldr 9) (.wide 0 []), .sel (.ldr 10) (.wide 1 []) (.wide 0 []), .sel (.ldr 7) (.wide 1 []) (.ldr 11), .sel (.ldr 4) (.wide 1 []) (.ldr 12), .sel (.ldr 1) (.wide 1 []) (.ldr 13)]
def source8608 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 46), .pair .ge (.ref 0) (.imm 48), .pair .le (.ref 0) (.imm 58), .sel (.ref 2) (.ref 3) (.imm 0), .pair .ge (.ref 0) (.imm 65), .pair .le (.ref 0) (.imm 70), .sel (.ref 5) (.ref 6) (.imm 0), .pair .ge (.ref 0) (.imm 97), .pair .le (.ref 0) (.imm 102), .sel (.ref 8) (.ref 9) (.imm 0), .sel (.ref 10) (.imm 1) (.imm 0), .sel (.ref 7) (.imm 1) (.ref 11), .sel (.ref 4) (.imm 1) (.ref 12), .sel (.ref 1) (.imm 1) (.ref 13)]
def machineProc8608 : Proc Load := ⟨1, native8608, (.ldr 14), 128⟩
def vmProc8608 : Proc Arg := ⟨1, source8608, (.ref 14), 128⟩
theorem checked8608 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native8608 (.ldr 14) =
      (vm calls (.ref 14) source8608 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native8608 (.ldr 14)
    source8608 (.ref 14) rfl rfl
#print axioms checked8608

def native8944 : List (Row Load) := [.call 55920 [(.ldr 1)], .pair .eq (.ldr 4) (.wide 2 []), .sel (.ldr 5) (.wide 0 []) (.wide 1 []), .pair .bit_and (.ldr 3) (.wide 1 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 4) (.wide 2 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.ldr 10), .call 56144 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 56144 [(.wide 204 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 56144 [(.wide 401 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 56144 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .pair .eq (.ldr 4) (.wide 6 []), .call 61236 [(.wide 204 []), (.wide 19 []), (.wide 0 []), (.ldr 13)], .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 11) (.wide 1 []), .call 61236 [(.wide 200 []), (.wide 10 []), (.ldr 6), (.ldr 12)], .call 61236 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 15)], .sel (.ldr 19) (.ldr 20) (.ldr 21), .pair .eq (.ldr 2) (.wide 0 []), .call 61236 [(.wide 401 []), (.wide 11 []), (.wide 1 []), (.ldr 14)], .call 67604 [(.ldr 0), (.ldr 4), (.ldr 6), (.ldr 7)], .sel (.ldr 23) (.ldr 24) (.ldr 25), .sel (.ldr 18) (.ldr 22) (.ldr 26), .sel (.ldr 16) (.ldr 17) (.ldr 27)]
def source8944 : List (Row Arg) := [.call 55920 [(.ref 1)], .pair .eq (.ref 4) (.imm 2), .sel (.ref 5) (.imm 0) (.imm 1), .pair .bit_and (.ref 3) (.imm 1), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 4) (.imm 2), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.imm 1) (.ref 10), .call 56144 [(.imm 200), (.imm 1), (.imm 1), (.ref 7)], .call 56144 [(.imm 204), (.imm 1), (.imm 1), (.ref 7)], .call 56144 [(.imm 401), (.imm 1), (.imm 1), (.ref 7)], .call 56144 [(.imm 405), (.imm 1), (.imm 1), (.ref 7)], .pair .eq (.ref 4) (.imm 6), .call 61236 [(.imm 204), (.imm 19), (.imm 0), (.ref 13)], .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 11) (.imm 1), .call 61236 [(.imm 200), (.imm 10), (.ref 6), (.ref 12)], .call 61236 [(.imm 405), (.imm 30), (.imm 1), (.ref 15)], .sel (.ref 19) (.ref 20) (.ref 21), .pair .eq (.ref 2) (.imm 0), .call 61236 [(.imm 401), (.imm 11), (.imm 1), (.ref 14)], .call 67604 [(.ref 0), (.ref 4), (.ref 6), (.ref 7)], .sel (.ref 23) (.ref 24) (.ref 25), .sel (.ref 18) (.ref 22) (.ref 26), .sel (.ref 16) (.ref 17) (.ref 27)]
def machineProc8944 : Proc Load := ⟨4, native8944, (.ldr 28), 240⟩
def vmProc8944 : Proc Arg := ⟨4, source8944, (.ref 28), 240⟩
theorem checked8944 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native8944 (.ldr 28) =
      (vm calls (.ref 28) source8944 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native8944 (.ldr 28)
    source8944 (.ref 28) rfl rfl
#print axioms checked8944

def native9576 : List (Row Load) := [.pair .gt (.ldr 3) (.wide 16320 []), .sel (.ldr 4) (.wide 16320 []) (.ldr 3), .pair .gt (.ldr 5) (.ldr 2), .pair .wsub (.ldr 5) (.ldr 2), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .gt (.ldr 0) (.ldr 1), .pair .wsub (.ldr 0) (.ldr 1), .sel (.ldr 9) (.ldr 10) (.wide 0 []), .pair .lt (.ldr 11) (.wide 1360 []), .sel (.ldr 12) (.ldr 11) (.wide 1360 []), .pair .eq (.ldr 2) (.wide 0 []), .sel (.ldr 14) (.ldr 8) (.wide 0 []), .pair .le (.ldr 13) (.ldr 8), .sel (.ldr 16) (.ldr 13) (.ldr 15), .pair .gt (.ldr 17) (.wide 0 []), .pair .wadd (.ldr 1) (.ldr 17), .pair .eq (.ldr 19) (.ldr 0), .pair .lt (.ldr 17) (.ldr 8), .sel (.ldr 21) (.wide 1 []) (.wide 0 []), .sel (.ldr 20) (.ldr 22) (.wide 0 []), .sel (.ldr 18) (.ldr 23) (.wide 0 []), .pair .bit_and (.ldr 17) (.wide 65535 []), .pair .shl (.ldr 24) (.wide 16 []), .pair .bit_or (.ldr 25) (.ldr 26)]
def source9576 : List (Row Arg) := [.pair .gt (.ref 3) (.imm 16320), .sel (.ref 4) (.imm 16320) (.ref 3), .pair .gt (.ref 5) (.ref 2), .pair .wsub (.ref 5) (.ref 2), .sel (.ref 6) (.ref 7) (.imm 0), .pair .gt (.ref 0) (.ref 1), .pair .wsub (.ref 0) (.ref 1), .sel (.ref 9) (.ref 10) (.imm 0), .pair .lt (.ref 11) (.imm 1360), .sel (.ref 12) (.ref 11) (.imm 1360), .pair .eq (.ref 2) (.imm 0), .sel (.ref 14) (.ref 8) (.imm 0), .pair .le (.ref 13) (.ref 8), .sel (.ref 16) (.ref 13) (.ref 15), .pair .gt (.ref 17) (.imm 0), .pair .wadd (.ref 1) (.ref 17), .pair .eq (.ref 19) (.ref 0), .pair .lt (.ref 17) (.ref 8), .sel (.ref 21) (.imm 1) (.imm 0), .sel (.ref 20) (.ref 22) (.imm 0), .sel (.ref 18) (.ref 23) (.imm 0), .pair .bit_and (.ref 17) (.imm 65535), .pair .shl (.ref 24) (.imm 16), .pair .bit_or (.ref 25) (.ref 26)]
def machineProc9576 : Proc Load := ⟨4, native9576, (.ldr 27), 240⟩
def vmProc9576 : Proc Arg := ⟨4, source9576, (.ref 27), 240⟩
theorem checked9576 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native9576 (.ldr 27) =
      (vm calls (.ref 27) source9576 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native9576 (.ldr 27)
    source9576 (.ref 27) rfl rfl
#print axioms checked9576

def native10108 : List (Row Load) := [.pair .bit_and (.ldr 1) (.wide 3 []), .pair .eq (.ldr 3) (.wide 3 []), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 5) (.wide 32767 []), .call 6968 [(.ldr 6)], .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 7) (.wide 65535 []), .pair .shl (.ldr 9) (.wide 32 []), .pair .bit_or (.ldr 8) (.ldr 10), .pair .bit_and (.ldr 2) (.wide 255 []), .pair .bit_and (.ldr 11) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65280⟩]), .pair .bit_and (.ldr 12) (.wide 255 []), .pair .shl (.ldr 14) (.wide 48 []), .pair .bit_or (.ldr 13) (.ldr 15), .pair .bit_and (.ldr 16) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65279⟩]), .pair .bit_and (.wide 0 []) (.wide 1 []), .pair .shl (.ldr 18) (.wide 56 []), .pair .bit_or (.ldr 17) (.ldr 19), .sel (.ldr 4) (.ldr 20) (.ldr 0)]
def source10108 : List (Row Arg) := [.pair .bit_and (.ref 1) (.imm 3), .pair .eq (.ref 3) (.imm 3), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 5) (.imm 32767), .call 6968 [(.ref 6)], .pair .bit_and (.ref 0) (.imm 18446462603027808255), .pair .bit_and (.ref 7) (.imm 65535), .pair .shl (.ref 9) (.imm 32), .pair .bit_or (.ref 8) (.ref 10), .pair .bit_and (.ref 2) (.imm 255), .pair .bit_and (.ref 11) (.imm 18374967954648334335), .pair .bit_and (.ref 12) (.imm 255), .pair .shl (.ref 14) (.imm 48), .pair .bit_or (.ref 13) (.ref 15), .pair .bit_and (.ref 16) (.imm 18374686479671623679), .pair .bit_and (.imm 0) (.imm 1), .pair .shl (.ref 18) (.imm 56), .pair .bit_or (.ref 17) (.ref 19), .sel (.ref 4) (.ref 20) (.ref 0)]
def machineProc10108 : Proc Load := ⟨3, native10108, (.ldr 21), 192⟩
def vmProc10108 : Proc Arg := ⟨3, source10108, (.ref 21), 192⟩
theorem checked10108 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native10108 (.ldr 21) =
      (vm calls (.ref 21) source10108 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native10108 (.ldr 21)
    source10108 (.ref 21) rfl rfl
#print axioms checked10108

def native10492 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 1) (.ldr 2), .pair .ge (.ldr 3) (.wide 0 []), .pair .le (.ldr 3) (.wide 0 [⟨1, 94⟩]), .pair .bit_and (.ldr 3) (.wide 7 []), .pair .eq (.ldr 8) (.wide 0 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 7) (.ldr 10) (.wide 0 []), .sel (.ldr 6) (.ldr 11) (.wide 0 []), .sel (.ldr 5) (.ldr 12) (.wide 0 []), .sel (.ldr 4) (.ldr 13) (.wide 0 [])]
def source10492 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 1) (.ref 2), .pair .ge (.ref 3) (.imm 0), .pair .le (.ref 3) (.imm 6160384), .pair .bit_and (.ref 3) (.imm 7), .pair .eq (.ref 8) (.imm 0), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 7) (.ref 10) (.imm 0), .sel (.ref 6) (.ref 11) (.imm 0), .sel (.ref 5) (.ref 12) (.imm 0), .sel (.ref 4) (.ref 13) (.imm 0)]
def machineProc10492 : Proc Load := ⟨4, native10492, (.ldr 14), 128⟩
def vmProc10492 : Proc Arg := ⟨4, source10492, (.ref 14), 128⟩
theorem checked10492 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native10492 (.ldr 14) =
      (vm calls (.ref 14) source10492 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native10492 (.ldr 14)
    source10492 (.ref 14) rfl rfl
#print axioms checked10492

def native10772 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 3) (.ldr 4), .pair .bit_xor (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 7) (.ldr 5), .pair .bit_xor (.ldr 6) (.ldr 8), .pair .bit_and (.ldr 9) (.wide 65535 [⟨1, 65535⟩])]
def source10772 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .bit_and (.ref 3) (.ref 4), .pair .bit_xor (.ref 3) (.imm 4294967295), .pair .bit_and (.ref 7) (.ref 5), .pair .bit_xor (.ref 6) (.ref 8), .pair .bit_and (.ref 9) (.imm 4294967295)]
def machineProc10772 : Proc Load := ⟨3, native10772, (.ldr 10), 96⟩
def vmProc10772 : Proc Arg := ⟨3, source10772, (.ref 10), 96⟩
theorem checked10772 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native10772 (.ldr 10) =
      (vm calls (.ref 10) source10772 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native10772 (.ldr 10)
    source10772 (.ref 10) rfl rfl
#print axioms checked10772

def native10956 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 5) (.ldr 7) (.wide 0 []), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 1) (.wide 0 []), .sel (.ldr 10) (.wide 1 []) (.wide 0 []), .sel (.ldr 9) (.ldr 11) (.wide 0 []), .sel (.ldr 4) (.ldr 8) (.ldr 12), .sel (.ldr 3) (.wide 1 []) (.ldr 13)]
def source10956 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 1), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 5) (.ref 7) (.imm 0), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 1) (.imm 0), .sel (.ref 10) (.imm 1) (.imm 0), .sel (.ref 9) (.ref 11) (.imm 0), .sel (.ref 4) (.ref 8) (.ref 12), .sel (.ref 3) (.imm 1) (.ref 13)]
def machineProc10956 : Proc Load := ⟨3, native10956, (.ldr 14), 128⟩
def vmProc10956 : Proc Arg := ⟨3, source10956, (.ref 14), 128⟩
theorem checked10956 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native10956 (.ldr 14) =
      (vm calls (.ref 14) source10956 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native10956 (.ldr 14)
    source10956 (.ref 14) rfl rfl
#print axioms checked10956

def native11256 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .call 27404 [(.ldr 1), (.wide 16 []), (.wide 120 [])], .pair .eq (.ldr 1) (.wide 10 []), .pair .eq (.ldr 1) (.wide 19 []), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 4) (.wide 1 []) (.ldr 6), .sel (.ldr 2) (.ldr 3) (.ldr 7)]
def source11256 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .call 27404 [(.ref 1), (.imm 16), (.imm 120)], .pair .eq (.ref 1) (.imm 10), .pair .eq (.ref 1) (.imm 19), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 4) (.imm 1) (.ref 6), .sel (.ref 2) (.ref 3) (.ref 7)]
def machineProc11256 : Proc Load := ⟨2, native11256, (.ldr 8), 80⟩
def vmProc11256 : Proc Arg := ⟨2, source11256, (.ref 8), 80⟩
theorem checked11256 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native11256 (.ldr 8) =
      (vm calls (.ref 8) source11256 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native11256 (.ldr 8)
    source11256 (.ref 8) rfl rfl
#print axioms checked11256

def native11444 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 20 []), .pair .le (.ldr 0) (.wide 95 []), .sel (.ldr 2) (.ldr 3) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 1 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .eq (.ldr 6) (.wide 1 []), .pair .eq (.ldr 0) (.wide 43 []), .pair .ushr (.ldr 1) (.wide 2 []), .pair .bit_and (.ldr 9) (.wide 1 []), .pair .eq (.ldr 10) (.wide 1 []), .sel (.ldr 8) (.ldr 11) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 13) (.wide 1 []), .pair .eq (.ldr 14) (.wide 1 []), .sel (.ldr 12) (.wide 0 []) (.wide 1 []), .sel (.ldr 7) (.wide 0 []) (.ldr 16), .sel (.ldr 4) (.ldr 17) (.wide 0 []), .sel (.ldr 15) (.ldr 18) (.wide 0 [])]
def source11444 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 20), .pair .le (.ref 0) (.imm 95), .sel (.ref 2) (.ref 3) (.imm 0), .pair .ushr (.ref 1) (.imm 1), .pair .bit_and (.ref 5) (.imm 1), .pair .eq (.ref 6) (.imm 1), .pair .eq (.ref 0) (.imm 43), .pair .ushr (.ref 1) (.imm 2), .pair .bit_and (.ref 9) (.imm 1), .pair .eq (.ref 10) (.imm 1), .sel (.ref 8) (.ref 11) (.imm 0), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 13) (.imm 1), .pair .eq (.ref 14) (.imm 1), .sel (.ref 12) (.imm 0) (.imm 1), .sel (.ref 7) (.imm 0) (.ref 16), .sel (.ref 4) (.ref 17) (.imm 0), .sel (.ref 15) (.ref 18) (.imm 0)]
def machineProc11444 : Proc Load := ⟨2, native11444, (.ldr 19), 176⟩
def vmProc11444 : Proc Arg := ⟨2, source11444, (.ref 19), 176⟩
theorem checked11444 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native11444 (.ldr 19) =
      (vm calls (.ref 19) source11444 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native11444 (.ldr 19)
    source11444 (.ref 19) rfl rfl
#print axioms checked11444

def native11836 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 0) (.ldr 1), .pair .ushr (.ldr 0) (.wide 40 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .eq (.ldr 5) (.wide 0 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.wide 0 []) (.ldr 7), .sel (.ldr 2) (.wide 0 []) (.ldr 8)]
def source11836 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 0) (.ref 1), .pair .ushr (.ref 0) (.imm 40), .pair .bit_and (.ref 4) (.imm 1), .pair .eq (.ref 5) (.imm 0), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 3) (.imm 0) (.ref 7), .sel (.ref 2) (.imm 0) (.ref 8)]
def machineProc11836 : Proc Load := ⟨2, native11836, (.ldr 9), 96⟩
def vmProc11836 : Proc Arg := ⟨2, source11836, (.ref 9), 96⟩
theorem checked11836 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native11836 (.ldr 9) =
      (vm calls (.ref 9) source11836 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native11836 (.ldr 9)
    source11836 (.ref 9) rfl rfl
#print axioms checked11836

def native12032 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .call 26464 [(.ldr 3)], .call 30248 [(.ldr 3), (.ldr 5), (.ldr 6)], .pair .wadd (.ldr 7) (.ldr 8), .pair .bit_and (.ldr 9) (.wide 65535 [⟨1, 65535⟩])]
def source12032 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 4294967295), .call 26464 [(.ref 3)], .call 30248 [(.ref 3), (.ref 5), (.ref 6)], .pair .wadd (.ref 7) (.ref 8), .pair .bit_and (.ref 9) (.imm 4294967295)]
def machineProc12032 : Proc Load := ⟨2, native12032, (.ldr 10), 96⟩
def vmProc12032 : Proc Arg := ⟨2, source12032, (.ref 10), 96⟩
theorem checked12032 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native12032 (.ldr 10) =
      (vm calls (.ref 10) source12032 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native12032 (.ldr 10)
    source12032 (.ref 10) rfl rfl
#print axioms checked12032

def native12232 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 6) (.wide 65535 [⟨1, 255⟩]), .pair .ushr (.ldr 0) (.wide 32 []), .pair .wmul (.ldr 3) (.wide 5 []), .pair .ge (.ldr 1) (.ldr 9), .pair .wmul (.ldr 3) (.wide 10 []), .pair .ge (.ldr 2) (.ldr 11), .pair .ushr (.ldr 8) (.wide 13 []), .pair .wadd (.wide 20 []) (.ldr 13), .pair .wmul (.ldr 3) (.ldr 14), .pair .ge (.ldr 1) (.ldr 15), .pair .ushr (.ldr 7) (.wide 13 []), .pair .wadd (.wide 30 []) (.ldr 17), .pair .wmul (.ldr 3) (.ldr 18), .pair .ge (.ldr 1) (.ldr 19), .pair .le (.ldr 3) (.wide 0 []), .pair .eq (.ldr 5) (.wide 0 []), .pair .eq (.ldr 5) (.wide 1 []), .sel (.ldr 10) (.wide 1 []) (.wide 0 []), .pair .gt (.ldr 7) (.wide 0 []), .sel (.ldr 20) (.wide 2 []) (.wide 0 []), .sel (.ldr 16) (.wide 2 []) (.wide 0 []), .sel (.ldr 12) (.wide 2 []) (.ldr 27), .sel (.ldr 25) (.ldr 26) (.ldr 28), .sel (.ldr 23) (.ldr 24) (.ldr 29), .sel (.ldr 22) (.wide 0 []) (.ldr 30), .sel (.ldr 21) (.wide 0 []) (.ldr 31)]
def source12232 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 6) (.imm 16777215), .pair .ushr (.ref 0) (.imm 32), .pair .wmul (.ref 3) (.imm 5), .pair .ge (.ref 1) (.ref 9), .pair .wmul (.ref 3) (.imm 10), .pair .ge (.ref 2) (.ref 11), .pair .ushr (.ref 8) (.imm 13), .pair .wadd (.imm 20) (.ref 13), .pair .wmul (.ref 3) (.ref 14), .pair .ge (.ref 1) (.ref 15), .pair .ushr (.ref 7) (.imm 13), .pair .wadd (.imm 30) (.ref 17), .pair .wmul (.ref 3) (.ref 18), .pair .ge (.ref 1) (.ref 19), .pair .le (.ref 3) (.imm 0), .pair .eq (.ref 5) (.imm 0), .pair .eq (.ref 5) (.imm 1), .sel (.ref 10) (.imm 1) (.imm 0), .pair .gt (.ref 7) (.imm 0), .sel (.ref 20) (.imm 2) (.imm 0), .sel (.ref 16) (.imm 2) (.imm 0), .sel (.ref 12) (.imm 2) (.ref 27), .sel (.ref 25) (.ref 26) (.ref 28), .sel (.ref 23) (.ref 24) (.ref 29), .sel (.ref 22) (.imm 0) (.ref 30), .sel (.ref 21) (.imm 0) (.ref 31)]
def machineProc12232 : Proc Load := ⟨4, native12232, (.ldr 32), 272⟩
def vmProc12232 : Proc Arg := ⟨4, source12232, (.ref 32), 272⟩
theorem checked12232 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native12232 (.ldr 32) =
      (vm calls (.ref 32) source12232 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native12232 (.ldr 32)
    source12232 (.ref 32) rfl rfl
#print axioms checked12232

def native12836 : List (Row Load) := [.pair .le (.ldr 0) (.ldr 1), .sel (.ldr 2) (.wide 1 []) (.wide 0 [])]
def source12836 : List (Row Arg) := [.pair .le (.ref 0) (.ref 1), .sel (.ref 2) (.imm 1) (.imm 0)]
def machineProc12836 : Proc Load := ⟨2, native12836, (.ldr 3), 48⟩
def vmProc12836 : Proc Arg := ⟨2, source12836, (.ref 3), 48⟩
theorem checked12836 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native12836 (.ldr 3) =
      (vm calls (.ref 3) source12836 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native12836 (.ldr 3)
    source12836 (.ref 3) rfl rfl
#print axioms checked12836

def native12912 : List (Row Load) := [.pair .eq (.ldr 2) (.wide 1 []), .pair .ne (.ldr 0) (.wide 0 []), .pair .ne (.ldr 1) (.wide 0 []), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 4) (.wide 1 []) (.ldr 6), .sel (.ldr 3) (.wide 0 []) (.ldr 7)]
def source12912 : List (Row Arg) := [.pair .eq (.ref 2) (.imm 1), .pair .ne (.ref 0) (.imm 0), .pair .ne (.ref 1) (.imm 0), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 4) (.imm 1) (.ref 6), .sel (.ref 3) (.imm 0) (.ref 7)]
def machineProc12912 : Proc Load := ⟨3, native12912, (.ldr 8), 80⟩
def vmProc12912 : Proc Arg := ⟨3, source12912, (.ref 8), 80⟩
theorem checked12912 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native12912 (.ldr 8) =
      (vm calls (.ref 8) source12912 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native12912 (.ldr 8)
    source12912 (.ref 8) rfl rfl
#print axioms checked12912

def native13080 : List (Row Load) := [.pair .le (.ldr 0) (.ldr 1), .pair .lt (.ldr 1) (.wide 0 [⟨1, 2⟩]), .pair .ge (.ldr 0) (.wide 0 [⟨1, 6⟩]), .sel (.ldr 4) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.wide 1 []) (.ldr 5), .sel (.ldr 2) (.ldr 6) (.wide 0 [])]
def source13080 : List (Row Arg) := [.pair .le (.ref 0) (.ref 1), .pair .lt (.ref 1) (.imm 131072), .pair .ge (.ref 0) (.imm 393216), .sel (.ref 4) (.imm 1) (.imm 0), .sel (.ref 3) (.imm 1) (.ref 5), .sel (.ref 2) (.ref 6) (.imm 0)]
def machineProc13080 : Proc Load := ⟨2, native13080, (.ldr 7), 80⟩
def vmProc13080 : Proc Arg := ⟨2, source13080, (.ref 7), 80⟩
theorem checked13080 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native13080 (.ldr 7) =
      (vm calls (.ref 7) source13080 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native13080 (.ldr 7)
    source13080 (.ref 7) rfl rfl
#print axioms checked13080

def native13252 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 2 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .eq (.ldr 5) (.ldr 7), .pair .eq (.ldr 5) (.wide 0 []), .pair .eq (.ldr 1) (.ldr 2), .sel (.ldr 11) (.wide 1 []) (.ldr 12), .sel (.ldr 10) (.ldr 13) (.wide 0 []), .pair .eq (.ldr 7) (.wide 1 []), .pair .eq (.ldr 9) (.wide 0 []), .pair .eq (.ldr 2) (.ldr 3), .sel (.ldr 16) (.ldr 17) (.wide 0 []), .pair .eq (.ldr 9) (.wide 1 []), .sel (.ldr 15) (.ldr 18) (.ldr 19), .sel (.ldr 20) (.wide 1 []) (.wide 0 []), .sel (.ldr 14) (.wide 1 []) (.ldr 21)]
def source13252 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 1), .pair .ushr (.ref 0) (.imm 1), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 0) (.imm 2), .pair .bit_and (.ref 8) (.imm 1), .pair .eq (.ref 5) (.ref 7), .pair .eq (.ref 5) (.imm 0), .pair .eq (.ref 1) (.ref 2), .sel (.ref 11) (.imm 1) (.ref 12), .sel (.ref 10) (.ref 13) (.imm 0), .pair .eq (.ref 7) (.imm 1), .pair .eq (.ref 9) (.imm 0), .pair .eq (.ref 2) (.ref 3), .sel (.ref 16) (.ref 17) (.imm 0), .pair .eq (.ref 9) (.imm 1), .sel (.ref 15) (.ref 18) (.ref 19), .sel (.ref 20) (.imm 1) (.imm 0), .sel (.ref 14) (.imm 1) (.ref 21)]
def machineProc13252 : Proc Load := ⟨4, native13252, (.ldr 22), 192⟩
def vmProc13252 : Proc Arg := ⟨4, source13252, (.ref 22), 192⟩
theorem checked13252 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native13252 (.ldr 22) =
      (vm calls (.ref 22) source13252 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native13252 (.ldr 22)
    source13252 (.ref 22) rfl rfl
#print axioms checked13252

def native13672 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .lt (.ldr 1) (.ldr 0), .sel (.ldr 3) (.wide 1 []) (.wide 0 []), .sel (.ldr 2) (.wide 1 []) (.ldr 4)]
def source13672 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .lt (.ref 1) (.ref 0), .sel (.ref 3) (.imm 1) (.imm 0), .sel (.ref 2) (.imm 1) (.ref 4)]
def machineProc13672 : Proc Load := ⟨2, native13672, (.ldr 5), 64⟩
def vmProc13672 : Proc Arg := ⟨2, source13672, (.ref 5), 64⟩
theorem checked13672 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native13672 (.ldr 5) =
      (vm calls (.ref 5) source13672 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native13672 (.ldr 5)
    source13672 (.ref 5) rfl rfl
#print axioms checked13672

def native13792 : List (Row Load) := [.pair .eq (.ldr 3) (.wide 42 []), .pair .wsub (.ldr 1) (.wide 1 []), .pair .ge (.ldr 0) (.ldr 5), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .pair .eq (.ldr 3) (.wide 47 []), .pair .ge (.ldr 0) (.ldr 1), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .pair .eq (.ldr 0) (.ldr 1), .pair .eq (.ldr 2) (.ldr 1), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 11) (.ldr 13) (.wide 0 []), .sel (.ldr 8) (.ldr 10) (.ldr 14), .sel (.ldr 4) (.ldr 7) (.ldr 15)]
def source13792 : List (Row Arg) := [.pair .eq (.ref 3) (.imm 42), .pair .wsub (.ref 1) (.imm 1), .pair .ge (.ref 0) (.ref 5), .sel (.ref 6) (.imm 1) (.imm 0), .pair .eq (.ref 3) (.imm 47), .pair .ge (.ref 0) (.ref 1), .sel (.ref 9) (.imm 1) (.imm 0), .pair .eq (.ref 0) (.ref 1), .pair .eq (.ref 2) (.ref 1), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 11) (.ref 13) (.imm 0), .sel (.ref 8) (.ref 10) (.ref 14), .sel (.ref 4) (.ref 7) (.ref 15)]
def machineProc13792 : Proc Load := ⟨4, native13792, (.ldr 16), 144⟩
def vmProc13792 : Proc Arg := ⟨4, source13792, (.ref 16), 144⟩
theorem checked13792 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native13792 (.ldr 16) =
      (vm calls (.ref 16) source13792 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native13792 (.ldr 16)
    source13792 (.ref 16) rfl rfl
#print axioms checked13792

def native14112 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 3) (.wide 52 []) (.wide 51 [])]
def source14112 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 1), .sel (.ref 3) (.imm 52) (.imm 51)]
def machineProc14112 : Proc Load := ⟨1, native14112, (.ldr 4), 48⟩
def vmProc14112 : Proc Arg := ⟨1, source14112, (.ref 4), 48⟩
theorem checked14112 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native14112 (.ldr 4) =
      (vm calls (.ref 4) source14112 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native14112 (.ldr 4)
    source14112 (.ref 4) rfl rfl
#print axioms checked14112

def native14216 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .bit_and (.ldr 2) (.wide 255 []), .pair .bit_or (.ldr 5) (.ldr 7), .sel (.ldr 6) (.ldr 8) (.ldr 5), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .bit_and (.ldr 0) (.wide 65280 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 10) (.wide 255 []), .pair .shl (.ldr 12) (.wide 0 []), .pair .bit_or (.ldr 11) (.ldr 13), .pair .bit_and (.ldr 14) (.wide 255 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 9) (.wide 255 []), .pair .shl (.ldr 16) (.wide 8 []), .pair .bit_or (.ldr 15) (.ldr 17)]
def source14216 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 4) (.imm 255), .pair .eq (.ref 3) (.imm 1), .pair .bit_and (.ref 2) (.imm 255), .pair .bit_or (.ref 5) (.ref 7), .sel (.ref 6) (.ref 8) (.ref 5), .pair .bit_and (.ref 1) (.imm 255), .pair .bit_and (.ref 0) (.imm 18446744073709551360), .pair .bit_and (.ref 10) (.imm 255), .pair .shl (.ref 12) (.imm 0), .pair .bit_or (.ref 11) (.ref 13), .pair .bit_and (.ref 14) (.imm 18446744073709486335), .pair .bit_and (.ref 9) (.imm 255), .pair .shl (.ref 16) (.imm 8), .pair .bit_or (.ref 15) (.ref 17)]
def machineProc14216 : Proc Load := ⟨4, native14216, (.ldr 18), 160⟩
def vmProc14216 : Proc Arg := ⟨4, source14216, (.ref 18), 160⟩
theorem checked14216 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native14216 (.ldr 18) =
      (vm calls (.ref 18) source14216 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native14216 (.ldr 18)
    source14216 (.ref 18) rfl rfl
#print axioms checked14216

def native14532 : List (Row Load) := [.pair .gt (.ldr 0) (.wide 0 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 5) (.wide 14464 [⟨1, 1⟩]) (.wide 40000 []), .pair .wadd (.ldr 0) (.ldr 6), .sel (.ldr 4) (.ldr 7) (.ldr 0), .sel (.ldr 3) (.ldr 8) (.wide 0 [])]
def source14532 : List (Row Arg) := [.pair .gt (.ref 0) (.imm 0), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 1), .sel (.ref 5) (.imm 80000) (.imm 40000), .pair .wadd (.ref 0) (.ref 6), .sel (.ref 4) (.ref 7) (.ref 0), .sel (.ref 3) (.ref 8) (.imm 0)]
def machineProc14532 : Proc Load := ⟨3, native14532, (.ldr 9), 96⟩
def vmProc14532 : Proc Arg := ⟨3, source14532, (.ref 9), 96⟩
theorem checked14532 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native14532 (.ldr 9) =
      (vm calls (.ref 9) source14532 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native14532 (.ldr 9)
    source14532 (.ref 9) rfl rfl
#print axioms checked14532

def native14720 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 8 []), .pair .lt (.ldr 0) (.wide 16 []), .sel (.ldr 2) (.wide 25901 [⟨1, 25454⟩, ⟨2, 25711⟩, ⟨3, 28265⟩]) (.wide 103 []), .sel (.ldr 1) (.wide 29300 [⟨1, 28257⟩, ⟨2, 26227⟩, ⟨3, 29285⟩]) (.ldr 3), .pair .bit_and (.ldr 0) (.wide 7 []), .pair .shl (.ldr 5) (.wide 3 []), .pair .ushr (.ldr 4) (.ldr 6), .pair .bit_and (.ldr 7) (.wide 255 [])]
def source14720 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 8), .pair .lt (.ref 0) (.imm 16), .sel (.ref 2) (.imm 7956000646299018541) (.imm 103), .sel (.ref 1) (.imm 8243107338930713204) (.ref 3), .pair .bit_and (.ref 0) (.imm 7), .pair .shl (.ref 5) (.imm 3), .pair .ushr (.ref 4) (.ref 6), .pair .bit_and (.ref 7) (.imm 255)]
def machineProc14720 : Proc Load := ⟨1, native14720, (.ldr 8), 80⟩
def vmProc14720 : Proc Arg := ⟨1, source14720, (.ref 8), 80⟩
theorem checked14720 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native14720 (.ldr 8) =
      (vm calls (.ref 8) source14720 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native14720 (.ldr 8)
    source14720 (.ref 8) rfl rfl
#print axioms checked14720

def native14924 : List (Row Load) := [.pair .wadd (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 1) (.wide 15 [])]
def source14924 : List (Row Arg) := [.pair .wadd (.ref 0) (.imm 1), .pair .bit_and (.ref 1) (.imm 15)]
def machineProc14924 : Proc Load := ⟨1, native14924, (.ldr 2), 32⟩
def vmProc14924 : Proc Arg := ⟨1, source14924, (.ref 2), 32⟩
theorem checked14924 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native14924 (.ldr 2) =
      (vm calls (.ref 2) source14924 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native14924 (.ldr 2)
    source14924 (.ref 2) rfl rfl
#print axioms checked14924

def native14984 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 2 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 4 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 5 []), .pair .bit_and (.ldr 10) (.wide 1 []), .call 55800 [(.ldr 3), (.ldr 9)], .call 56144 [(.wide 200 []), (.wide 1 []), (.wide 0 []), (.ldr 11)], .call 56144 [(.wide 301 []), (.wide 1 []), (.wide 0 []), (.ldr 11)], .call 56144 [(.wide 304 []), (.wide 1 []), (.wide 0 []), (.ldr 11)], .call 56144 [(.wide 404 []), (.wide 1 []), (.wide 0 []), (.ldr 11)], .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 7) (.wide 1 []), .call 61236 [(.wide 404 []), (.wide 3 []), (.ldr 1), (.ldr 16)], .pair .eq (.ldr 12) (.wide 1 []), .call 61236 [(.wide 304 []), (.wide 1 []), (.wide 0 []), (.ldr 15)], .call 61236 [(.wide 200 []), (.wide 1 []), (.ldr 1), (.ldr 13)], .sel (.ldr 20) (.ldr 21) (.ldr 22), .sel (.ldr 18) (.ldr 19) (.ldr 23), .pair .eq (.ldr 5) (.wide 1 []), .call 61236 [(.wide 301 []), (.wide 2 []), (.wide 0 []), (.ldr 14)], .call 61236 [(.wide 404 []), (.wide 3 []), (.ldr 1), (.ldr 16)], .sel (.ldr 25) (.ldr 26) (.ldr 27), .sel (.ldr 17) (.ldr 24) (.ldr 28)]
def source14984 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 2) (.imm 1), .pair .ushr (.ref 0) (.imm 1), .pair .bit_and (.ref 4) (.imm 1), .pair .ushr (.ref 0) (.imm 2), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 0) (.imm 4), .pair .bit_and (.ref 8) (.imm 1), .pair .ushr (.ref 0) (.imm 5), .pair .bit_and (.ref 10) (.imm 1), .call 55800 [(.ref 3), (.ref 9)], .call 56144 [(.imm 200), (.imm 1), (.imm 0), (.ref 11)], .call 56144 [(.imm 301), (.imm 1), (.imm 0), (.ref 11)], .call 56144 [(.imm 304), (.imm 1), (.imm 0), (.ref 11)], .call 56144 [(.imm 404), (.imm 1), (.imm 0), (.ref 11)], .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 7) (.imm 1), .call 61236 [(.imm 404), (.imm 3), (.ref 1), (.ref 16)], .pair .eq (.ref 12) (.imm 1), .call 61236 [(.imm 304), (.imm 1), (.imm 0), (.ref 15)], .call 61236 [(.imm 200), (.imm 1), (.ref 1), (.ref 13)], .sel (.ref 20) (.ref 21) (.ref 22), .sel (.ref 18) (.ref 19) (.ref 23), .pair .eq (.ref 5) (.imm 1), .call 61236 [(.imm 301), (.imm 2), (.imm 0), (.ref 14)], .call 61236 [(.imm 404), (.imm 3), (.ref 1), (.ref 16)], .sel (.ref 25) (.ref 26) (.ref 27), .sel (.ref 17) (.ref 24) (.ref 28)]
def machineProc14984 : Proc Load := ⟨2, native14984, (.ldr 29), 256⟩
def vmProc14984 : Proc Arg := ⟨2, source14984, (.ref 29), 256⟩
theorem checked14984 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 256 native14984 (.ldr 29) =
      (vm calls (.ref 29) source14984 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 256 native14984 (.ldr 29)
    source14984 (.ref 29) rfl rfl
#print axioms checked14984

def native15624 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 1) (.wide 2 []), .sel (.ldr 5) (.wide 2 []) (.wide 306 []), .sel (.ldr 4) (.wide 266 []) (.ldr 6), .pair .eq (.ldr 2) (.wide 2 []), .sel (.ldr 8) (.wide 3 []) (.wide 266 []), .pair .eq (.ldr 0) (.wide 21 []), .pair .eq (.ldr 0) (.wide 23 []), .sel (.ldr 11) (.ldr 9) (.wide 266 []), .sel (.ldr 10) (.ldr 7) (.ldr 12), .pair .eq (.ldr 0) (.wide 22 []), .pair .eq (.ldr 1) (.wide 0 []), .sel (.ldr 15) (.wide 266 []) (.wide 1 []), .pair .eq (.ldr 3) (.wide 0 []), .sel (.ldr 17) (.ldr 13) (.wide 266 []), .sel (.ldr 14) (.ldr 16) (.ldr 18)]
def source15624 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 1) (.imm 2), .sel (.ref 5) (.imm 2) (.imm 306), .sel (.ref 4) (.imm 266) (.ref 6), .pair .eq (.ref 2) (.imm 2), .sel (.ref 8) (.imm 3) (.imm 266), .pair .eq (.ref 0) (.imm 21), .pair .eq (.ref 0) (.imm 23), .sel (.ref 11) (.ref 9) (.imm 266), .sel (.ref 10) (.ref 7) (.ref 12), .pair .eq (.ref 0) (.imm 22), .pair .eq (.ref 1) (.imm 0), .sel (.ref 15) (.imm 266) (.imm 1), .pair .eq (.ref 3) (.imm 0), .sel (.ref 17) (.ref 13) (.imm 266), .sel (.ref 14) (.ref 16) (.ref 18)]
def machineProc15624 : Proc Load := ⟨4, native15624, (.ldr 19), 176⟩
def vmProc15624 : Proc Arg := ⟨4, source15624, (.ref 19), 176⟩
theorem checked15624 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native15624 (.ldr 19) =
      (vm calls (.ref 19) source15624 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native15624 (.ldr 19)
    source15624 (.ref 19) rfl rfl
#print axioms checked15624

def native16016 : List (Row Load) := [.call 33456 [(.ldr 0)], .call 33456 [(.ldr 1)], .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 65535 []), .pair .gt (.ldr 7) (.ldr 5), .pair .eq (.ldr 2) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 8) (.wide 2 []) (.wide 1 []), .sel (.ldr 10) (.ldr 11) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 13) (.wide 2 []) (.wide 0 []), .sel (.ldr 9) (.ldr 12) (.ldr 14)]
def source16016 : List (Row Arg) := [.call 33456 [(.ref 0)], .call 33456 [(.ref 1)], .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 6) (.imm 65535), .pair .gt (.ref 7) (.ref 5), .pair .eq (.ref 2) (.imm 1), .pair .eq (.ref 3) (.imm 1), .sel (.ref 8) (.imm 2) (.imm 1), .sel (.ref 10) (.ref 11) (.imm 1), .pair .eq (.ref 3) (.imm 1), .sel (.ref 13) (.imm 2) (.imm 0), .sel (.ref 9) (.ref 12) (.ref 14)]
def machineProc16016 : Proc Load := ⟨2, native16016, (.ldr 15), 144⟩
def vmProc16016 : Proc Arg := ⟨2, source16016, (.ref 15), 144⟩
theorem checked16016 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native16016 (.ldr 15) =
      (vm calls (.ref 15) source16016 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native16016 (.ldr 15)
    source16016 (.ref 15) rfl rfl
#print axioms checked16016

def native16320 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 0 []), .pair .ge (.ldr 0) (.ldr 2), .pair .ge (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 0) (.wide 31 []), .pair .ushr (.ldr 1) (.ldr 6), .pair .bit_and (.ldr 7) (.wide 1 []), .sel (.ldr 5) (.wide 0 []) (.ldr 8), .sel (.ldr 4) (.wide 0 []) (.ldr 9), .sel (.ldr 3) (.wide 0 []) (.ldr 10)]
def source16320 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 0), .pair .ge (.ref 0) (.ref 2), .pair .ge (.ref 0) (.imm 32), .pair .bit_and (.ref 0) (.imm 31), .pair .ushr (.ref 1) (.ref 6), .pair .bit_and (.ref 7) (.imm 1), .sel (.ref 5) (.imm 0) (.ref 8), .sel (.ref 4) (.imm 0) (.ref 9), .sel (.ref 3) (.imm 0) (.ref 10)]
def machineProc16320 : Proc Load := ⟨3, native16320, (.ldr 11), 112⟩
def vmProc16320 : Proc Arg := ⟨3, source16320, (.ref 11), 112⟩
theorem checked16320 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native16320 (.ldr 11) =
      (vm calls (.ref 11) source16320 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native16320 (.ldr 11)
    source16320 (.ref 11) rfl rfl
#print axioms checked16320

def native16536 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 57 []), .pair .bit_and (.ldr 3) (.wide 1 []), .pair .eq (.ldr 4) (.wide 0 []), .pair .eq (.ldr 2) (.wide 0 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 1) (.wide 2 []), .sel (.ldr 9) (.wide 1 []) (.ldr 10), .pair .ushr (.ldr 0) (.wide 24 []), .pair .bit_and (.ldr 12) (.wide 65535 []), .pair .eq (.ldr 13) (.ldr 1), .sel (.ldr 14) (.wide 1 []) (.wide 0 []), .sel (.ldr 11) (.ldr 15) (.wide 0 []), .sel (.ldr 8) (.ldr 16) (.wide 0 []), .sel (.ldr 5) (.ldr 7) (.ldr 17)]
def source16536 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 57), .pair .bit_and (.ref 3) (.imm 1), .pair .eq (.ref 4) (.imm 0), .pair .eq (.ref 2) (.imm 0), .sel (.ref 6) (.imm 1) (.imm 0), .pair .eq (.ref 2) (.imm 1), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 1) (.imm 2), .sel (.ref 9) (.imm 1) (.ref 10), .pair .ushr (.ref 0) (.imm 24), .pair .bit_and (.ref 12) (.imm 65535), .pair .eq (.ref 13) (.ref 1), .sel (.ref 14) (.imm 1) (.imm 0), .sel (.ref 11) (.ref 15) (.imm 0), .sel (.ref 8) (.ref 16) (.imm 0), .sel (.ref 5) (.ref 7) (.ref 17)]
def machineProc16536 : Proc Load := ⟨3, native16536, (.ldr 18), 160⟩
def vmProc16536 : Proc Arg := ⟨3, source16536, (.ref 18), 160⟩
theorem checked16536 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native16536 (.ldr 18) =
      (vm calls (.ref 18) source16536 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native16536 (.ldr 18)
    source16536 (.ref 18) rfl rfl
#print axioms checked16536

def native16900 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 5) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 32 []), .pair .bit_and (.ldr 7) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 9) (.wide 65535 [⟨1, 65535⟩]), .call 29156 [(.ldr 4)], .pair .wadd (.ldr 10) (.ldr 11), .call 10772 [(.ldr 4), (.ldr 6), (.ldr 8)], .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 13) (.ldr 14), .pair .wadd (.ldr 12) (.ldr 15), .pair .bit_and (.ldr 16) (.wide 65535 [⟨1, 65535⟩])]
def source16900 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 3) (.imm 4294967295), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 5) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 32), .pair .bit_and (.ref 7) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 9) (.imm 4294967295), .call 29156 [(.ref 4)], .pair .wadd (.ref 10) (.ref 11), .call 10772 [(.ref 4), (.ref 6), (.ref 8)], .pair .bit_and (.ref 2) (.imm 4294967295), .pair .wadd (.ref 13) (.ref 14), .pair .wadd (.ref 12) (.ref 15), .pair .bit_and (.ref 16) (.imm 4294967295)]
def machineProc16900 : Proc Load := ⟨3, native16900, (.ldr 17), 160⟩
def vmProc16900 : Proc Arg := ⟨3, source16900, (.ref 17), 160⟩
theorem checked16900 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native16900 (.ldr 17) =
      (vm calls (.ref 17) source16900 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native16900 (.ldr 17)
    source16900 (.ref 17) rfl rfl
#print axioms checked16900

def native17208 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 8 []), .pair .lt (.ldr 0) (.wide 16 []), .sel (.ldr 2) (.wide 12832 [⟨1, 12336⟩, ⟨2, 20256⟩, ⟨3, 3403⟩]) (.wide 10 []), .sel (.ldr 1) (.wide 21576 [⟨1, 20564⟩, ⟨2, 12591⟩, ⟨3, 12590⟩]) (.ldr 3), .pair .bit_and (.ldr 0) (.wide 7 []), .pair .shl (.ldr 5) (.wide 3 []), .pair .ushr (.ldr 4) (.ldr 6), .pair .bit_and (.ldr 7) (.wide 255 [])]
def source17208 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 8), .pair .lt (.ref 0) (.imm 16), .sel (.ref 2) (.imm 957946345412375072) (.imm 10), .sel (.ref 1) (.imm 3543824036068086856) (.ref 3), .pair .bit_and (.ref 0) (.imm 7), .pair .shl (.ref 5) (.imm 3), .pair .ushr (.ref 4) (.ref 6), .pair .bit_and (.ref 7) (.imm 255)]
def machineProc17208 : Proc Load := ⟨1, native17208, (.ldr 8), 80⟩
def vmProc17208 : Proc Arg := ⟨1, source17208, (.ref 8), 80⟩
theorem checked17208 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native17208 (.ldr 8) =
      (vm calls (.ref 8) source17208 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native17208 (.ldr 8)
    source17208 (.ref 8) rfl rfl
#print axioms checked17208

def native17412 : List (Row Load) := [.pair .wsub (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 3) (.wide 0 []), .pair .lt (.ldr 3) (.wide 65535 []), .sel (.ldr 5) (.wide 1 []) (.wide 2 []), .sel (.ldr 4) (.wide 0 []) (.ldr 6)]
def source17412 : List (Row Arg) := [.pair .wsub (.ref 0) (.ref 1), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .eq (.ref 3) (.imm 0), .pair .lt (.ref 3) (.imm 65535), .sel (.ref 5) (.imm 1) (.imm 2), .sel (.ref 4) (.imm 0) (.ref 6)]
def machineProc17412 : Proc Load := ⟨2, native17412, (.ldr 7), 80⟩
def vmProc17412 : Proc Arg := ⟨2, source17412, (.ref 7), 80⟩
theorem checked17412 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native17412 (.ldr 7) =
      (vm calls (.ref 7) source17412 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native17412 (.ldr 7)
    source17412 (.ref 7) rfl rfl
#print axioms checked17412

def native17568 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65280⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 5) (.wide 255 []), .pair .shl (.ldr 7) (.wide 16 []), .pair .bit_or (.ldr 6) (.ldr 8), .pair .bit_and (.ldr 2) (.wide 65535 []), .pair .bit_and (.ldr 9) (.wide 65535 [⟨1, 255⟩, ⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 10) (.wide 65535 []), .pair .shl (.ldr 12) (.wide 24 []), .pair .bit_or (.ldr 11) (.ldr 13), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .bit_and (.ldr 14) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩, ⟨3, 65280⟩]), .pair .bit_and (.ldr 15) (.wide 65535 []), .pair .shl (.ldr 17) (.wide 40 []), .pair .bit_or (.ldr 16) (.ldr 18), .pair .bit_and (.ldr 19) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65279⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 21) (.wide 56 []), .pair .bit_or (.ldr 20) (.ldr 22)]
def source17568 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .bit_and (.ref 1) (.imm 255), .pair .bit_and (.ref 4) (.imm 18446744073692839935), .pair .bit_and (.ref 5) (.imm 255), .pair .shl (.ref 7) (.imm 16), .pair .bit_or (.ref 6) (.ref 8), .pair .bit_and (.ref 2) (.imm 65535), .pair .bit_and (.ref 9) (.imm 18446742974214701055), .pair .bit_and (.ref 10) (.imm 65535), .pair .shl (.ref 12) (.imm 24), .pair .bit_or (.ref 11) (.ref 13), .pair .bit_and (.ref 3) (.imm 65535), .pair .bit_and (.ref 14) (.imm 18374687579183251455), .pair .bit_and (.ref 15) (.imm 65535), .pair .shl (.ref 17) (.imm 40), .pair .bit_or (.ref 16) (.ref 18), .pair .bit_and (.ref 19) (.imm 18374686479671623679), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 21) (.imm 56), .pair .bit_or (.ref 20) (.ref 22)]
def machineProc17568 : Proc Load := ⟨4, native17568, (.ldr 23), 208⟩
def vmProc17568 : Proc Arg := ⟨4, source17568, (.ref 23), 208⟩
theorem checked17568 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native17568 (.ldr 23) =
      (vm calls (.ref 23) source17568 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native17568 (.ldr 23)
    source17568 (.ref 23) rfl rfl
#print axioms checked17568

def native17976 : List (Row Load) := [.pair .bit_xor (.ldr 0) (.ldr 1)]
def source17976 : List (Row Arg) := [.pair .bit_xor (.ref 0) (.ref 1)]
def machineProc17976 : Proc Load := ⟨2, native17976, (.ldr 2), 32⟩
def vmProc17976 : Proc Arg := ⟨2, source17976, (.ref 2), 32⟩
theorem checked17976 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native17976 (.ldr 2) =
      (vm calls (.ref 2) source17976 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native17976 (.ldr 2)
    source17976 (.ref 2) rfl rfl
#print axioms checked17976

def native18024 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .shl (.ldr 1) (.wide 1 []), .pair .gt (.ldr 0) (.ldr 3), .sel (.ldr 4) (.wide 1 []) (.wide 0 []), .sel (.ldr 2) (.wide 0 []) (.ldr 5)]
def source18024 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .shl (.ref 1) (.imm 1), .pair .gt (.ref 0) (.ref 3), .sel (.ref 4) (.imm 1) (.imm 0), .sel (.ref 2) (.imm 0) (.ref 5)]
def machineProc18024 : Proc Load := ⟨2, native18024, (.ldr 6), 64⟩
def vmProc18024 : Proc Arg := ⟨2, source18024, (.ref 6), 64⟩
theorem checked18024 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native18024 (.ldr 6) =
      (vm calls (.ref 6) source18024 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native18024 (.ldr 6)
    source18024 (.ref 6) rfl rfl
#print axioms checked18024

def native18160 : List (Row Load) := [.pair .ushr (.ldr 1) (.wide 48 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .eq (.ldr 7) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 16 []), .pair .bit_and (.ldr 9) (.wide 1 []), .pair .eq (.ldr 10) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 33 []), .pair .bit_and (.ldr 12) (.wide 1 []), .pair .eq (.ldr 13) (.wide 1 []), .sel (.ldr 11) (.ldr 14) (.wide 0 []), .sel (.ldr 8) (.ldr 15) (.wide 0 []), .pair .eq (.ldr 3) (.wide 0 []), .pair .ge (.ldr 3) (.wide 128 []), .sel (.ldr 17) (.wide 1 []) (.ldr 18), .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .gt (.ldr 20) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 32 []), .pair .ge (.ldr 22) (.ldr 2), .sel (.ldr 19) (.ldr 23) (.wide 0 []), .sel (.ldr 21) (.ldr 24) (.wide 0 []), .pair .wsub (.wide 0 []) (.ldr 5), .pair .bit_and (.ldr 5) (.ldr 26), .sel (.ldr 25) (.ldr 27) (.wide 0 []), .sel (.ldr 16) (.ldr 28) (.wide 0 [])]
def source18160 : List (Row Arg) := [.pair .ushr (.ref 1) (.imm 48), .pair .bit_and (.ref 4) (.imm 65535), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 6) (.imm 1), .pair .eq (.ref 7) (.imm 1), .pair .ushr (.ref 1) (.imm 16), .pair .bit_and (.ref 9) (.imm 1), .pair .eq (.ref 10) (.imm 1), .pair .ushr (.ref 1) (.imm 33), .pair .bit_and (.ref 12) (.imm 1), .pair .eq (.ref 13) (.imm 1), .sel (.ref 11) (.ref 14) (.imm 0), .sel (.ref 8) (.ref 15) (.imm 0), .pair .eq (.ref 3) (.imm 0), .pair .ge (.ref 3) (.imm 128), .sel (.ref 17) (.imm 1) (.ref 18), .pair .bit_and (.ref 0) (.imm 4294967295), .pair .gt (.ref 20) (.imm 0), .pair .ushr (.ref 0) (.imm 32), .pair .ge (.ref 22) (.ref 2), .sel (.ref 19) (.ref 23) (.imm 0), .sel (.ref 21) (.ref 24) (.imm 0), .pair .wsub (.imm 0) (.ref 5), .pair .bit_and (.ref 5) (.ref 26), .sel (.ref 25) (.ref 27) (.imm 0), .sel (.ref 16) (.ref 28) (.imm 0)]
def machineProc18160 : Proc Load := ⟨4, native18160, (.ldr 29), 256⟩
def vmProc18160 : Proc Arg := ⟨4, source18160, (.ref 29), 256⟩
theorem checked18160 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 256 native18160 (.ldr 29) =
      (vm calls (.ref 29) source18160 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 256 native18160 (.ldr 29)
    source18160 (.ref 29) rfl rfl
#print axioms checked18160

def native18704 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 24 []), .pair .bit_and (.ldr 8) (.wide 65535 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .eq (.ldr 9) (.wide 65535 []), .pair .bit_and (.ldr 2) (.wide 65535 []), .pair .eq (.ldr 9) (.ldr 12), .sel (.ldr 11) (.wide 1 []) (.ldr 13), .pair .bit_and (.ldr 5) (.ldr 10), .pair .eq (.ldr 15) (.ldr 10), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .eq (.ldr 7) (.ldr 17), .sel (.ldr 16) (.wide 1 []) (.wide 0 []), .sel (.ldr 14) (.ldr 19) (.wide 0 []), .sel (.ldr 18) (.ldr 20) (.wide 0 [])]
def source18704 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 6) (.imm 255), .pair .ushr (.ref 0) (.imm 24), .pair .bit_and (.ref 8) (.imm 65535), .pair .bit_and (.ref 3) (.imm 65535), .pair .eq (.ref 9) (.imm 65535), .pair .bit_and (.ref 2) (.imm 65535), .pair .eq (.ref 9) (.ref 12), .sel (.ref 11) (.imm 1) (.ref 13), .pair .bit_and (.ref 5) (.ref 10), .pair .eq (.ref 15) (.ref 10), .pair .bit_and (.ref 1) (.imm 255), .pair .eq (.ref 7) (.ref 17), .sel (.ref 16) (.imm 1) (.imm 0), .sel (.ref 14) (.ref 19) (.imm 0), .sel (.ref 18) (.ref 20) (.imm 0)]
def machineProc18704 : Proc Load := ⟨4, native18704, (.ldr 21), 192⟩
def vmProc18704 : Proc Arg := ⟨4, source18704, (.ref 21), 192⟩
theorem checked18704 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native18704 (.ldr 21) =
      (vm calls (.ref 21) source18704 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native18704 (.ldr 21)
    source18704 (.ref 21) rfl rfl
#print axioms checked18704

def native19080 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 17 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 18 []), .pair .bit_and (.ldr 10) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 26 []), .pair .bit_and (.ldr 12) (.wide 1 []), .pair .ge (.ldr 5) (.wide 1 []), .pair .le (.ldr 5) (.wide 64 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 15) (.ldr 16) (.wide 0 []), .sel (.ldr 14) (.ldr 17) (.wide 0 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 16384 []), .sel (.ldr 19) (.ldr 20) (.wide 0 []), .call 10956 [(.ldr 2), (.ldr 9), (.ldr 3)], .pair .eq (.ldr 22) (.wide 1 []), .pair .eq (.ldr 13) (.wide 1 []), .pair .eq (.ldr 9) (.wide 1 []), .pair .lt (.ldr 11) (.wide 64 []), .sel (.ldr 25) (.wide 1 []) (.ldr 26), .sel (.ldr 24) (.ldr 27) (.wide 0 []), .pair .eq (.ldr 9) (.wide 1 []), .sel (.ldr 29) (.wide 200 []) (.wide 201 []), .sel (.ldr 28) (.ldr 30) (.wide 507 []), .sel (.ldr 23) (.ldr 31) (.wide 409 []), .sel (.ldr 21) (.ldr 32) (.wide 413 []), .sel (.ldr 18) (.ldr 33) (.wide 400 [])]
def source19080 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 0) (.imm 17), .pair .bit_and (.ref 8) (.imm 1), .pair .ushr (.ref 0) (.imm 18), .pair .bit_and (.ref 10) (.imm 255), .pair .ushr (.ref 0) (.imm 26), .pair .bit_and (.ref 12) (.imm 1), .pair .ge (.ref 5) (.imm 1), .pair .le (.ref 5) (.imm 64), .pair .eq (.ref 7) (.imm 1), .sel (.ref 15) (.ref 16) (.imm 0), .sel (.ref 14) (.ref 17) (.imm 0), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 16384), .sel (.ref 19) (.ref 20) (.imm 0), .call 10956 [(.ref 2), (.ref 9), (.ref 3)], .pair .eq (.ref 22) (.imm 1), .pair .eq (.ref 13) (.imm 1), .pair .eq (.ref 9) (.imm 1), .pair .lt (.ref 11) (.imm 64), .sel (.ref 25) (.imm 1) (.ref 26), .sel (.ref 24) (.ref 27) (.imm 0), .pair .eq (.ref 9) (.imm 1), .sel (.ref 29) (.imm 200) (.imm 201), .sel (.ref 28) (.ref 30) (.imm 507), .sel (.ref 23) (.ref 31) (.imm 409), .sel (.ref 21) (.ref 32) (.imm 413), .sel (.ref 18) (.ref 33) (.imm 400)]
def machineProc19080 : Proc Load := ⟨4, native19080, (.ldr 34), 288⟩
def vmProc19080 : Proc Arg := ⟨4, source19080, (.ref 34), 288⟩
theorem checked19080 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 288 native19080 (.ldr 34) =
      (vm calls (.ref 34) source19080 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 288 native19080 (.ldr 34)
    source19080 (.ref 34) rfl rfl
#print axioms checked19080

def native19744 : List (Row Load) := [.call 33208 [(.ldr 0)], .call 33208 [(.ldr 1)], .pair .ge (.ldr 2) (.ldr 3), .sel (.ldr 4) (.ldr 0) (.ldr 1), .pair .eq (.ldr 5) (.wide 7 []), .sel (.ldr 6) (.wide 2 []) (.ldr 5)]
def source19744 : List (Row Arg) := [.call 33208 [(.ref 0)], .call 33208 [(.ref 1)], .pair .ge (.ref 2) (.ref 3), .sel (.ref 4) (.ref 0) (.ref 1), .pair .eq (.ref 5) (.imm 7), .sel (.ref 6) (.imm 2) (.ref 5)]
def machineProc19744 : Proc Load := ⟨2, native19744, (.ldr 7), 80⟩
def vmProc19744 : Proc Arg := ⟨2, source19744, (.ref 7), 80⟩
theorem checked19744 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native19744 (.ldr 7) =
      (vm calls (.ref 7) source19744 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native19744 (.ldr 7)
    source19744 (.ref 7) rfl rfl
#print axioms checked19744

def native19896 : List (Row Load) := [.pair .bit_xor (.ldr 1) (.ldr 2), .pair .wmul (.ldr 3) (.wide 435 [⟨2, 256⟩]), .pair .bit_xor (.ldr 4) (.wide 8997 [⟨1, 33826⟩, ⟨2, 40164⟩, ⟨3, 52210⟩]), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.ldr 2), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .wadd (.ldr 1) (.ldr 2), .pair .eq (.ldr 0) (.wide 2 []), .pair .wadd (.ldr 2) (.wide 1 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .bit_and (.ldr 5) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 32767⟩]), .pair .eq (.ldr 0) (.wide 4 []), .pair .wmul (.ldr 1) (.ldr 2), .pair .eq (.ldr 0) (.wide 5 []), .pair .lt (.ldr 1) (.wide 0 []), .pair .gt (.ldr 1) (.ldr 2), .sel (.ldr 19) (.ldr 2) (.ldr 1), .sel (.ldr 18) (.wide 0 []) (.ldr 20), .pair .eq (.ldr 0) (.wide 6 []), .pair .gt (.ldr 1) (.ldr 2), .sel (.ldr 23) (.ldr 1) (.ldr 2), .pair .eq (.ldr 0) (.wide 7 []), .pair .wsub (.ldr 2) (.ldr 1), .sel (.ldr 8) (.ldr 26) (.ldr 2), .sel (.ldr 25) (.ldr 27) (.ldr 2), .sel (.ldr 22) (.ldr 24) (.ldr 28), .sel (.ldr 17) (.ldr 21) (.ldr 29), .sel (.ldr 15) (.ldr 16) (.ldr 30), .sel (.ldr 13) (.ldr 14) (.ldr 31), .sel (.ldr 11) (.ldr 12) (.ldr 32), .sel (.ldr 9) (.ldr 10) (.ldr 33)]
def source19896 : List (Row Arg) := [.pair .bit_xor (.ref 1) (.ref 2), .pair .wmul (.ref 3) (.imm 1099511628211), .pair .bit_xor (.ref 4) (.imm 14695981039346656037), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.ref 2), .sel (.ref 6) (.ref 7) (.imm 0), .pair .eq (.ref 0) (.imm 1), .pair .wadd (.ref 1) (.ref 2), .pair .eq (.ref 0) (.imm 2), .pair .wadd (.ref 2) (.imm 1), .pair .eq (.ref 0) (.imm 3), .pair .bit_and (.ref 5) (.imm 9223372036854775807), .pair .eq (.ref 0) (.imm 4), .pair .wmul (.ref 1) (.ref 2), .pair .eq (.ref 0) (.imm 5), .pair .lt (.ref 1) (.imm 0), .pair .gt (.ref 1) (.ref 2), .sel (.ref 19) (.ref 2) (.ref 1), .sel (.ref 18) (.imm 0) (.ref 20), .pair .eq (.ref 0) (.imm 6), .pair .gt (.ref 1) (.ref 2), .sel (.ref 23) (.ref 1) (.ref 2), .pair .eq (.ref 0) (.imm 7), .pair .wsub (.ref 2) (.ref 1), .sel (.ref 8) (.ref 26) (.ref 2), .sel (.ref 25) (.ref 27) (.ref 2), .sel (.ref 22) (.ref 24) (.ref 28), .sel (.ref 17) (.ref 21) (.ref 29), .sel (.ref 15) (.ref 16) (.ref 30), .sel (.ref 13) (.ref 14) (.ref 31), .sel (.ref 11) (.ref 12) (.ref 32), .sel (.ref 9) (.ref 10) (.ref 33)]
def machineProc19896 : Proc Load := ⟨3, native19896, (.ldr 34), 288⟩
def vmProc19896 : Proc Arg := ⟨3, source19896, (.ref 34), 288⟩
theorem checked19896 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 288 native19896 (.ldr 34) =
      (vm calls (.ref 34) source19896 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 288 native19896 (.ldr 34)
    source19896 (.ref 34) rfl rfl
#print axioms checked19896

def native20616 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 8) (.wide 65535 []), .pair .ushr (.ldr 1) (.wide 32 []), .pair .ushr (.ldr 2) (.wide 32 []), .pair .bit_and (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 7) (.wide 22 []), .pair .eq (.ldr 13) (.wide 16 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .bit_or (.ldr 9) (.ldr 15), .pair .eq (.ldr 16) (.wide 0 []), .pair .wadd (.ldr 2) (.wide 65535 []), .call 42148 [(.ldr 1), (.ldr 18)], .sel (.ldr 17) (.ldr 19) (.wide 0 []), .sel (.ldr 14) (.ldr 20) (.wide 0 []), .pair .eq (.ldr 21) (.wide 1 []), .call 17412 [(.ldr 1), (.ldr 2)], .sel (.ldr 22) (.wide 1 []) (.ldr 23), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 25) (.wide 65535 []), .call 29276 [(.ldr 10), (.ldr 12), (.ldr 11), (.ldr 26)], .pair .bit_and (.ldr 7) (.wide 1 []), .pair .shl (.ldr 28) (.wide 8 []), .pair .bit_or (.ldr 5) (.ldr 29), .pair .shl (.ldr 9) (.wide 16 []), .pair .bit_or (.ldr 30) (.ldr 31), .pair .ushr (.ldr 3) (.wide 32 []), .pair .bit_and (.ldr 33) (.wide 1 []), .call 42148 [(.ldr 10), (.ldr 11)], .pair .shl (.ldr 35) (.wide 1 []), .pair .bit_or (.ldr 34) (.ldr 36), .pair .ushr (.ldr 7) (.wide 2 []), .pair .bit_and (.ldr 38) (.wide 1 []), .pair .eq (.ldr 39) (.wide 1 []), .pair .bit_and (.ldr 7) (.wide 23 []), .pair .eq (.ldr 41) (.wide 2 []), .sel (.ldr 42) (.wide 513 [⟨1, 1⟩]) (.wide 256 []), .sel (.ldr 40) (.wide 0 []) (.ldr 43), .pair .eq (.ldr 13) (.wide 16 []), .call 38052 [(.ldr 32), (.ldr 24), (.ldr 27), (.ldr 37)], .pair .wadd (.ldr 1) (.wide 1 []), .call 42148 [(.ldr 47), (.ldr 2)], .call 6176 [(.ldr 5), (.ldr 7), (.ldr 24), (.ldr 48)], .sel (.ldr 45) (.ldr 46) (.ldr 49), .pair .eq (.ldr 5) (.wide 0 []), .call 272 [(.ldr 32), (.ldr 13), (.ldr 24), (.ldr 27)], .pair .shl (.ldr 52) (.wide 16 []), .pair .bit_or (.ldr 50) (.ldr 53), .sel (.ldr 51) (.ldr 44) (.ldr 54)]
def source20616 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 6) (.imm 255), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 8) (.imm 65535), .pair .ushr (.ref 1) (.imm 32), .pair .ushr (.ref 2) (.imm 32), .pair .bit_and (.ref 3) (.imm 4294967295), .pair .bit_and (.ref 7) (.imm 22), .pair .eq (.ref 13) (.imm 16), .pair .bit_and (.ref 7) (.imm 1), .pair .bit_or (.ref 9) (.ref 15), .pair .eq (.ref 16) (.imm 0), .pair .wadd (.ref 2) (.imm 65535), .call 42148 [(.ref 1), (.ref 18)], .sel (.ref 17) (.ref 19) (.imm 0), .sel (.ref 14) (.ref 20) (.imm 0), .pair .eq (.ref 21) (.imm 1), .call 17412 [(.ref 1), (.ref 2)], .sel (.ref 22) (.imm 1) (.ref 23), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 25) (.imm 65535), .call 29276 [(.ref 10), (.ref 12), (.ref 11), (.ref 26)], .pair .bit_and (.ref 7) (.imm 1), .pair .shl (.ref 28) (.imm 8), .pair .bit_or (.ref 5) (.ref 29), .pair .shl (.ref 9) (.imm 16), .pair .bit_or (.ref 30) (.ref 31), .pair .ushr (.ref 3) (.imm 32), .pair .bit_and (.ref 33) (.imm 1), .call 42148 [(.ref 10), (.ref 11)], .pair .shl (.ref 35) (.imm 1), .pair .bit_or (.ref 34) (.ref 36), .pair .ushr (.ref 7) (.imm 2), .pair .bit_and (.ref 38) (.imm 1), .pair .eq (.ref 39) (.imm 1), .pair .bit_and (.ref 7) (.imm 23), .pair .eq (.ref 41) (.imm 2), .sel (.ref 42) (.imm 66049) (.imm 256), .sel (.ref 40) (.imm 0) (.ref 43), .pair .eq (.ref 13) (.imm 16), .call 38052 [(.ref 32), (.ref 24), (.ref 27), (.ref 37)], .pair .wadd (.ref 1) (.imm 1), .call 42148 [(.ref 47), (.ref 2)], .call 6176 [(.ref 5), (.ref 7), (.ref 24), (.ref 48)], .sel (.ref 45) (.ref 46) (.ref 49), .pair .eq (.ref 5) (.imm 0), .call 272 [(.ref 32), (.ref 13), (.ref 24), (.ref 27)], .pair .shl (.ref 52) (.imm 16), .pair .bit_or (.ref 50) (.ref 53), .sel (.ref 51) (.ref 44) (.ref 54)]
def machineProc20616 : Proc Load := ⟨4, native20616, (.ldr 55), 464⟩
def vmProc20616 : Proc Arg := ⟨4, source20616, (.ref 55), 464⟩
theorem checked20616 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 464 native20616 (.ldr 55) =
      (vm calls (.ref 55) source20616 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 464 native20616 (.ldr 55)
    source20616 (.ref 55) rfl rfl
#print axioms checked20616

def native21644 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 24 []), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .bit_and (.ldr 1) (.wide 65535 []), .pair .bit_and (.ldr 4) (.ldr 7), .pair .eq (.ldr 6) (.wide 65535 []), .pair .bit_and (.ldr 2) (.wide 65535 []), .sel (.ldr 9) (.ldr 10) (.ldr 6), .pair .bit_and (.ldr 0) (.wide 0 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 8) (.wide 65535 []), .pair .shl (.ldr 13) (.wide 0 []), .pair .bit_or (.ldr 12) (.ldr 14), .pair .bit_and (.ldr 15) (.wide 65535 [⟨1, 255⟩, ⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 11) (.wide 65535 []), .pair .shl (.ldr 17) (.wide 24 []), .pair .bit_or (.ldr 16) (.ldr 18)]
def source21644 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 3) (.imm 65535), .pair .ushr (.ref 0) (.imm 24), .pair .bit_and (.ref 5) (.imm 65535), .pair .bit_and (.ref 1) (.imm 65535), .pair .bit_and (.ref 4) (.ref 7), .pair .eq (.ref 6) (.imm 65535), .pair .bit_and (.ref 2) (.imm 65535), .sel (.ref 9) (.ref 10) (.ref 6), .pair .bit_and (.ref 0) (.imm 18446744073709486080), .pair .bit_and (.ref 8) (.imm 65535), .pair .shl (.ref 13) (.imm 0), .pair .bit_or (.ref 12) (.ref 14), .pair .bit_and (.ref 15) (.imm 18446742974214701055), .pair .bit_and (.ref 11) (.imm 65535), .pair .shl (.ref 17) (.imm 24), .pair .bit_or (.ref 16) (.ref 18)]
def machineProc21644 : Proc Load := ⟨3, native21644, (.ldr 19), 176⟩
def vmProc21644 : Proc Arg := ⟨3, source21644, (.ref 19), 176⟩
theorem checked21644 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native21644 (.ldr 19) =
      (vm calls (.ref 19) source21644 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native21644 (.ldr 19)
    source21644 (.ref 19) rfl rfl
#print axioms checked21644

def native21988 : List (Row Load) := [.call 56144 [(.wide 200 []), (.wide 1 []), (.wide 0 []), (.ldr 2)], .call 56144 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .pair .eq (.ldr 0) (.wide 1 []), .call 61236 [(.wide 200 []), (.wide 4 []), (.ldr 1), (.ldr 3)], .pair .eq (.ldr 0) (.wide 2 []), .call 61236 [(.wide 200 []), (.wide 5 []), (.ldr 1), (.ldr 3)], .pair .eq (.ldr 0) (.wide 3 []), .call 61236 [(.wide 200 []), (.wide 6 []), (.ldr 1), (.ldr 4)], .call 61236 [(.wide 200 []), (.wide 7 []), (.ldr 1), (.ldr 3)], .sel (.ldr 9) (.ldr 10) (.ldr 11), .sel (.ldr 7) (.ldr 8) (.ldr 12), .sel (.ldr 5) (.ldr 6) (.ldr 13)]
def source21988 : List (Row Arg) := [.call 56144 [(.imm 200), (.imm 1), (.imm 0), (.ref 2)], .call 56144 [(.imm 200), (.imm 1), (.imm 1), (.ref 2)], .pair .eq (.ref 0) (.imm 1), .call 61236 [(.imm 200), (.imm 4), (.ref 1), (.ref 3)], .pair .eq (.ref 0) (.imm 2), .call 61236 [(.imm 200), (.imm 5), (.ref 1), (.ref 3)], .pair .eq (.ref 0) (.imm 3), .call 61236 [(.imm 200), (.imm 6), (.ref 1), (.ref 4)], .call 61236 [(.imm 200), (.imm 7), (.ref 1), (.ref 3)], .sel (.ref 9) (.ref 10) (.ref 11), .sel (.ref 7) (.ref 8) (.ref 12), .sel (.ref 5) (.ref 6) (.ref 13)]
def machineProc21988 : Proc Load := ⟨3, native21988, (.ldr 14), 128⟩
def vmProc21988 : Proc Arg := ⟨3, source21988, (.ref 14), 128⟩
theorem checked21988 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native21988 (.ldr 14) =
      (vm calls (.ref 14) source21988 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native21988 (.ldr 14)
    source21988 (.ref 14) rfl rfl
#print axioms checked21988

def native22324 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .eq (.ldr 0) (.wide 4 []), .pair .eq (.ldr 0) (.wide 5 []), .pair .eq (.ldr 0) (.wide 6 []), .sel (.ldr 6) (.wide 11 []) (.wide 0 []), .sel (.ldr 5) (.wide 33 []) (.ldr 7), .sel (.ldr 4) (.wide 23 []) (.ldr 8), .sel (.ldr 3) (.wide 16 []) (.ldr 9), .sel (.ldr 2) (.wide 15 []) (.ldr 10), .sel (.ldr 1) (.wide 5 []) (.ldr 11)]
def source22324 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 0) (.imm 3), .pair .eq (.ref 0) (.imm 4), .pair .eq (.ref 0) (.imm 5), .pair .eq (.ref 0) (.imm 6), .sel (.ref 6) (.imm 11) (.imm 0), .sel (.ref 5) (.imm 33) (.ref 7), .sel (.ref 4) (.imm 23) (.ref 8), .sel (.ref 3) (.imm 16) (.ref 9), .sel (.ref 2) (.imm 15) (.ref 10), .sel (.ref 1) (.imm 5) (.ref 11)]
def machineProc22324 : Proc Load := ⟨1, native22324, (.ldr 12), 112⟩
def vmProc22324 : Proc Arg := ⟨1, source22324, (.ref 12), 112⟩
theorem checked22324 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native22324 (.ldr 12) =
      (vm calls (.ref 12) source22324 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native22324 (.ldr 12)
    source22324 (.ref 12) rfl rfl
#print axioms checked22324

def native22616 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .wadd (.ldr 1) (.ldr 2), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .ushr (.ldr 3) (.wide 16 []), .pair .wadd (.ldr 4) (.ldr 5), .pair .bit_xor (.ldr 6) (.wide 65535 []), .pair .bit_and (.ldr 7) (.wide 65535 [])]
def source22616 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .wadd (.ref 1) (.ref 2), .pair .bit_and (.ref 3) (.imm 65535), .pair .ushr (.ref 3) (.imm 16), .pair .wadd (.ref 4) (.ref 5), .pair .bit_xor (.ref 6) (.imm 65535), .pair .bit_and (.ref 7) (.imm 65535)]
def machineProc22616 : Proc Load := ⟨1, native22616, (.ldr 8), 80⟩
def vmProc22616 : Proc Arg := ⟨1, source22616, (.ref 8), 80⟩
theorem checked22616 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native22616 (.ldr 8) =
      (vm calls (.ref 8) source22616 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native22616 (.ldr 8)
    source22616 (.ref 8) rfl rfl
#print axioms checked22616

def native22772 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 0 []), .pair .lt (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 32767⟩]), .pair .wadd (.ldr 0) (.wide 1 []), .sel (.ldr 2) (.ldr 3) (.wide 0 []), .sel (.ldr 1) (.ldr 4) (.wide 0 [])]
def source22772 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 0), .pair .lt (.ref 0) (.imm 9223372036854775807), .pair .wadd (.ref 0) (.imm 1), .sel (.ref 2) (.ref 3) (.imm 0), .sel (.ref 1) (.ref 4) (.imm 0)]
def machineProc22772 : Proc Load := ⟨1, native22772, (.ldr 5), 64⟩
def vmProc22772 : Proc Arg := ⟨1, source22772, (.ref 5), 64⟩
theorem checked22772 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native22772 (.ldr 5) =
      (vm calls (.ref 5) source22772 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native22772 (.ldr 5)
    source22772 (.ref 5) rfl rfl
#print axioms checked22772

def native22916 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 2048 []), .pair .le (.ldr 1) (.wide 1472 []), .sel (.ldr 3) (.wide 1 []) (.wide 0 []), .sel (.ldr 2) (.ldr 4) (.wide 0 [])]
def source22916 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 2048), .pair .le (.ref 1) (.imm 1472), .sel (.ref 3) (.imm 1) (.imm 0), .sel (.ref 2) (.ref 4) (.imm 0)]
def machineProc22916 : Proc Load := ⟨2, native22916, (.ldr 5), 64⟩
def vmProc22916 : Proc Arg := ⟨2, source22916, (.ref 5), 64⟩
theorem checked22916 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native22916 (.ldr 5) =
      (vm calls (.ref 5) source22916 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native22916 (.ldr 5)
    source22916 (.ref 5) rfl rfl
#print axioms checked22916

def native23036 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 0 []), .pair .wsub (.ldr 2) (.ldr 1), .pair .le (.ldr 0) (.ldr 4), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.wide 0 []) (.ldr 6)]
def source23036 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 0), .pair .wsub (.ref 2) (.ref 1), .pair .le (.ref 0) (.ref 4), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 3) (.imm 0) (.ref 6)]
def machineProc23036 : Proc Load := ⟨3, native23036, (.ldr 7), 80⟩
def vmProc23036 : Proc Arg := ⟨3, source23036, (.ref 7), 80⟩
theorem checked23036 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native23036 (.ldr 7) =
      (vm calls (.ref 7) source23036 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native23036 (.ldr 7)
    source23036 (.ref 7) rfl rfl
#print axioms checked23036

def native23176 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65532 [⟨1, 4095⟩, ⟨2, 65532⟩, ⟨3, 4095⟩])]
def source23176 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 1152921487695413244)]
def machineProc23176 : Proc Load := ⟨1, native23176, (.ldr 1), 32⟩
def vmProc23176 : Proc Arg := ⟨1, source23176, (.ref 1), 32⟩
theorem checked23176 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native23176 (.ldr 1) =
      (vm calls (.ref 1) source23176 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native23176 (.ldr 1)
    source23176 (.ref 1) rfl rfl
#print axioms checked23176

def native23232 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .eq (.ldr 5) (.ldr 1), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 7) (.wide 65535 []), .pair .eq (.ldr 8) (.ldr 2), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 10) (.wide 65535 []), .pair .lt (.ldr 11) (.ldr 3), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 9) (.ldr 13) (.wide 0 []), .sel (.ldr 6) (.ldr 14) (.wide 0 [])]
def source23232 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 4) (.imm 65535), .pair .eq (.ref 5) (.ref 1), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 7) (.imm 65535), .pair .eq (.ref 8) (.ref 2), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 10) (.imm 65535), .pair .lt (.ref 11) (.ref 3), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 9) (.ref 13) (.imm 0), .sel (.ref 6) (.ref 14) (.imm 0)]
def machineProc23232 : Proc Load := ⟨4, native23232, (.ldr 15), 144⟩
def vmProc23232 : Proc Arg := ⟨4, source23232, (.ref 15), 144⟩
theorem checked23232 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native23232 (.ldr 15) =
      (vm calls (.ref 15) source23232 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native23232 (.ldr 15)
    source23232 (.ref 15) rfl rfl
#print axioms checked23232

def native23500 : List (Row Load) := [.call 55920 [(.ldr 0)], .pair .eq (.ldr 3) (.wide 2 []), .sel (.ldr 4) (.wide 0 []) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 5 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 3) (.wide 2 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.ldr 10), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 3) (.wide 3 []), .sel (.ldr 13) (.wide 1 []) (.wide 0 []), .sel (.ldr 12) (.wide 1 []) (.ldr 14), .call 56144 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 56144 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .pair .gt (.ldr 2) (.wide 0 []), .call 21988 [(.ldr 2), (.ldr 5), (.ldr 7)], .call 14984 [(.ldr 1), (.ldr 5)], .sel (.ldr 18) (.ldr 19) (.ldr 20), .pair .eq (.ldr 3) (.wide 6 []), .call 56144 [(.wide 204 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 61236 [(.wide 204 []), (.wide 19 []), (.wide 0 []), (.ldr 23)], .pair .eq (.ldr 2) (.wide 5 []), .pair .eq (.ldr 15) (.wide 1 []), .call 61236 [(.wide 200 []), (.wide 8 []), (.ldr 5), (.ldr 16)], .call 61236 [(.wide 405 []), (.wide 30 []), (.wide 0 []), (.ldr 17)], .sel (.ldr 26) (.ldr 27) (.ldr 28), .pair .eq (.ldr 11) (.wide 1 []), .call 61236 [(.wide 405 []), (.wide 30 []), (.wide 0 []), (.ldr 17)], .sel (.ldr 30) (.ldr 21) (.ldr 31), .sel (.ldr 25) (.ldr 29) (.ldr 32), .sel (.ldr 22) (.ldr 24) (.ldr 33)]
def source23500 : List (Row Arg) := [.call 55920 [(.ref 0)], .pair .eq (.ref 3) (.imm 2), .sel (.ref 4) (.imm 0) (.imm 1), .pair .ushr (.ref 1) (.imm 5), .pair .bit_and (.ref 6) (.imm 1), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 3) (.imm 2), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.imm 1) (.ref 10), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 3) (.imm 3), .sel (.ref 13) (.imm 1) (.imm 0), .sel (.ref 12) (.imm 1) (.ref 14), .call 56144 [(.imm 200), (.imm 1), (.imm 1), (.ref 7)], .call 56144 [(.imm 405), (.imm 1), (.imm 1), (.ref 7)], .pair .gt (.ref 2) (.imm 0), .call 21988 [(.ref 2), (.ref 5), (.ref 7)], .call 14984 [(.ref 1), (.ref 5)], .sel (.ref 18) (.ref 19) (.ref 20), .pair .eq (.ref 3) (.imm 6), .call 56144 [(.imm 204), (.imm 1), (.imm 1), (.ref 7)], .call 61236 [(.imm 204), (.imm 19), (.imm 0), (.ref 23)], .pair .eq (.ref 2) (.imm 5), .pair .eq (.ref 15) (.imm 1), .call 61236 [(.imm 200), (.imm 8), (.ref 5), (.ref 16)], .call 61236 [(.imm 405), (.imm 30), (.imm 0), (.ref 17)], .sel (.ref 26) (.ref 27) (.ref 28), .pair .eq (.ref 11) (.imm 1), .call 61236 [(.imm 405), (.imm 30), (.imm 0), (.ref 17)], .sel (.ref 30) (.ref 21) (.ref 31), .sel (.ref 25) (.ref 29) (.ref 32), .sel (.ref 22) (.ref 24) (.ref 33)]
def machineProc23500 : Proc Load := ⟨3, native23500, (.ldr 34), 288⟩
def vmProc23500 : Proc Arg := ⟨3, source23500, (.ref 34), 288⟩
theorem checked23500 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 288 native23500 (.ldr 34) =
      (vm calls (.ref 34) source23500 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 288 native23500 (.ldr 34)
    source23500 (.ref 34) rfl rfl
#print axioms checked23500

def native24264 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .gt (.ldr 3) (.wide 0 []), .pair .shl (.ldr 3) (.wide 3 []), .pair .ge (.ldr 2) (.ldr 7), .sel (.ldr 6) (.ldr 8) (.wide 0 []), .sel (.ldr 9) (.wide 3 []) (.wide 4 []), .pair .ushr (.ldr 3) (.wide 3 []), .pair .lt (.ldr 2) (.ldr 11), .pair .shl (.ldr 3) (.wide 1 []), .pair .lt (.ldr 2) (.ldr 13), .pair .gt (.ldr 3) (.wide 0 []), .sel (.ldr 14) (.wide 3 []) (.wide 1 []), .sel (.ldr 12) (.wide 4 []) (.ldr 16), .sel (.ldr 15) (.ldr 17) (.wide 1 []), .pair .eq (.ldr 5) (.wide 0 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .eq (.ldr 5) (.wide 3 []), .pair .eq (.ldr 1) (.wide 0 []), .sel (.ldr 22) (.wide 2 []) (.ldr 10), .sel (.ldr 21) (.ldr 23) (.ldr 10), .sel (.ldr 20) (.ldr 18) (.ldr 24), .sel (.ldr 19) (.wide 0 []) (.ldr 25), .pair .ushr (.ldr 0) (.wide 9 []), .pair .bit_and (.ldr 27) (.wide 1 []), .pair .eq (.ldr 28) (.wide 0 []), .pair .eq (.ldr 5) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 31) (.wide 1 []), .pair .eq (.ldr 32) (.wide 1 []), .sel (.ldr 33) (.ldr 26) (.wide 4 []), .sel (.ldr 30) (.wide 4 []) (.ldr 34), .sel (.ldr 29) (.ldr 26) (.ldr 35)]
def source24264 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .gt (.ref 3) (.imm 0), .pair .shl (.ref 3) (.imm 3), .pair .ge (.ref 2) (.ref 7), .sel (.ref 6) (.ref 8) (.imm 0), .sel (.ref 9) (.imm 3) (.imm 4), .pair .ushr (.ref 3) (.imm 3), .pair .lt (.ref 2) (.ref 11), .pair .shl (.ref 3) (.imm 1), .pair .lt (.ref 2) (.ref 13), .pair .gt (.ref 3) (.imm 0), .sel (.ref 14) (.imm 3) (.imm 1), .sel (.ref 12) (.imm 4) (.ref 16), .sel (.ref 15) (.ref 17) (.imm 1), .pair .eq (.ref 5) (.imm 0), .pair .eq (.ref 5) (.imm 1), .pair .eq (.ref 5) (.imm 3), .pair .eq (.ref 1) (.imm 0), .sel (.ref 22) (.imm 2) (.ref 10), .sel (.ref 21) (.ref 23) (.ref 10), .sel (.ref 20) (.ref 18) (.ref 24), .sel (.ref 19) (.imm 0) (.ref 25), .pair .ushr (.ref 0) (.imm 9), .pair .bit_and (.ref 27) (.imm 1), .pair .eq (.ref 28) (.imm 0), .pair .eq (.ref 5) (.imm 0), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 31) (.imm 1), .pair .eq (.ref 32) (.imm 1), .sel (.ref 33) (.ref 26) (.imm 4), .sel (.ref 30) (.imm 4) (.ref 34), .sel (.ref 29) (.ref 26) (.ref 35)]
def machineProc24264 : Proc Load := ⟨4, native24264, (.ldr 36), 304⟩
def vmProc24264 : Proc Arg := ⟨4, source24264, (.ref 36), 304⟩
theorem checked24264 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 304 native24264 (.ldr 36) =
      (vm calls (.ref 36) source24264 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 304 native24264 (.ldr 36)
    source24264 (.ref 36) rfl rfl
#print axioms checked24264

def native24976 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 255⟩]), .pair .gt (.ldr 4) (.wide 0 []), .pair .wsub (.ldr 4) (.wide 1 []), .pair .ge (.ldr 2) (.wide 0 []), .pair .ge (.ldr 3) (.ldr 2), .pair .lt (.ldr 2) (.ldr 4), .sel (.ldr 8) (.ldr 9) (.wide 0 []), .sel (.ldr 7) (.ldr 10) (.wide 0 []), .sel (.ldr 5) (.ldr 11) (.wide 0 []), .pair .lt (.ldr 3) (.ldr 6), .sel (.ldr 13) (.ldr 3) (.ldr 6), .pair .wsub (.ldr 14) (.ldr 2), .pair .wadd (.ldr 15) (.wide 1 []), .pair .ge (.ldr 2) (.wide 0 []), .pair .lt (.ldr 2) (.ldr 4), .sel (.ldr 17) (.ldr 18) (.wide 0 []), .sel (.ldr 5) (.ldr 19) (.wide 0 []), .pair .wsub (.ldr 4) (.ldr 2), .pair .gt (.ldr 2) (.wide 0 []), .sel (.ldr 5) (.ldr 22) (.wide 0 []), .pair .lt (.ldr 2) (.ldr 4), .sel (.ldr 24) (.ldr 2) (.ldr 4), .pair .wsub (.ldr 4) (.ldr 25), .pair .eq (.ldr 1) (.wide 0 []), .pair .bit_and (.wide 200 []) (.wide 65535 [⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 0 []) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 29) (.wide 16 []), .pair .bit_or (.ldr 28) (.ldr 30), .pair .bit_and (.ldr 31) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩]), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 33) (.wide 40 []), .pair .bit_or (.ldr 32) (.ldr 34), .pair .eq (.ldr 1) (.wide 1 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.wide 206 []) (.wide 65535 [⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 37) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 39) (.wide 16 []), .pair .bit_or (.ldr 38) (.ldr 40), .pair .bit_and (.ldr 16) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.ldr 41) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩]), .pair .bit_and (.ldr 42) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 44) (.wide 40 []), .pair .bit_or (.ldr 43) (.ldr 45), .sel (.ldr 12) (.ldr 46) (.wide 416 []), .pair .eq (.ldr 1) (.wide 2 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.wide 206 []) (.wide 65535 [⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 49) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 51) (.wide 16 []), .pair .bit_or (.ldr 50) (.ldr 52), .pair .bit_and (.ldr 21) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.ldr 53) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩]), .pair .bit_and (.ldr 54) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 56) (.wide 40 []), .pair .bit_or (.ldr 55) (.ldr 57), .sel (.ldr 20) (.ldr 58) (.wide 416 []), .pair .eq (.ldr 1) (.wide 3 []), .pair .bit_and (.ldr 26) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.wide 206 []) (.wide 65535 [⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 61) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 63) (.wide 16 []), .pair .bit_or (.ldr 62) (.ldr 64), .pair .bit_and (.ldr 25) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.ldr 65) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩]), .pair .bit_and (.ldr 66) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 68) (.wide 40 []), .pair .bit_or (.ldr 67) (.ldr 69), .sel (.ldr 23) (.ldr 70) (.wide 416 []), .sel (.ldr 60) (.ldr 71) (.wide 416 []), .sel (.ldr 48) (.ldr 59) (.ldr 72), .sel (.ldr 36) (.ldr 47) (.ldr 73), .sel (.ldr 27) (.ldr 35) (.ldr 74)]
def source24976 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 16777215), .pair .gt (.ref 4) (.imm 0), .pair .wsub (.ref 4) (.imm 1), .pair .ge (.ref 2) (.imm 0), .pair .ge (.ref 3) (.ref 2), .pair .lt (.ref 2) (.ref 4), .sel (.ref 8) (.ref 9) (.imm 0), .sel (.ref 7) (.ref 10) (.imm 0), .sel (.ref 5) (.ref 11) (.imm 0), .pair .lt (.ref 3) (.ref 6), .sel (.ref 13) (.ref 3) (.ref 6), .pair .wsub (.ref 14) (.ref 2), .pair .wadd (.ref 15) (.imm 1), .pair .ge (.ref 2) (.imm 0), .pair .lt (.ref 2) (.ref 4), .sel (.ref 17) (.ref 18) (.imm 0), .sel (.ref 5) (.ref 19) (.imm 0), .pair .wsub (.ref 4) (.ref 2), .pair .gt (.ref 2) (.imm 0), .sel (.ref 5) (.ref 22) (.imm 0), .pair .lt (.ref 2) (.ref 4), .sel (.ref 24) (.ref 2) (.ref 4), .pair .wsub (.ref 4) (.ref 25), .pair .eq (.ref 1) (.imm 0), .pair .bit_and (.imm 200) (.imm 18446742974197989375), .pair .bit_and (.imm 0) (.imm 16777215), .pair .shl (.ref 29) (.imm 16), .pair .bit_or (.ref 28) (.ref 30), .pair .bit_and (.ref 31) (.imm 1099511627775), .pair .bit_and (.ref 4) (.imm 16777215), .pair .shl (.ref 33) (.imm 40), .pair .bit_or (.ref 32) (.ref 34), .pair .eq (.ref 1) (.imm 1), .pair .bit_and (.ref 2) (.imm 16777215), .pair .bit_and (.imm 206) (.imm 18446742974197989375), .pair .bit_and (.ref 37) (.imm 16777215), .pair .shl (.ref 39) (.imm 16), .pair .bit_or (.ref 38) (.ref 40), .pair .bit_and (.ref 16) (.imm 16777215), .pair .bit_and (.ref 41) (.imm 1099511627775), .pair .bit_and (.ref 42) (.imm 16777215), .pair .shl (.ref 44) (.imm 40), .pair .bit_or (.ref 43) (.ref 45), .sel (.ref 12) (.ref 46) (.imm 416), .pair .eq (.ref 1) (.imm 2), .pair .bit_and (.ref 2) (.imm 16777215), .pair .bit_and (.imm 206) (.imm 18446742974197989375), .pair .bit_and (.ref 49) (.imm 16777215), .pair .shl (.ref 51) (.imm 16), .pair .bit_or (.ref 50) (.ref 52), .pair .bit_and (.ref 21) (.imm 16777215), .pair .bit_and (.ref 53) (.imm 1099511627775), .pair .bit_and (.ref 54) (.imm 16777215), .pair .shl (.ref 56) (.imm 40), .pair .bit_or (.ref 55) (.ref 57), .sel (.ref 20) (.ref 58) (.imm 416), .pair .eq (.ref 1) (.imm 3), .pair .bit_and (.ref 26) (.imm 16777215), .pair .bit_and (.imm 206) (.imm 18446742974197989375), .pair .bit_and (.ref 61) (.imm 16777215), .pair .shl (.ref 63) (.imm 16), .pair .bit_or (.ref 62) (.ref 64), .pair .bit_and (.ref 25) (.imm 16777215), .pair .bit_and (.ref 65) (.imm 1099511627775), .pair .bit_and (.ref 66) (.imm 16777215), .pair .shl (.ref 68) (.imm 40), .pair .bit_or (.ref 67) (.ref 69), .sel (.ref 23) (.ref 70) (.imm 416), .sel (.ref 60) (.ref 71) (.imm 416), .sel (.ref 48) (.ref 59) (.ref 72), .sel (.ref 36) (.ref 47) (.ref 73), .sel (.ref 27) (.ref 35) (.ref 74)]
def machineProc24976 : Proc Load := ⟨4, native24976, (.ldr 75), 624⟩
def vmProc24976 : Proc Arg := ⟨4, source24976, (.ref 75), 624⟩
theorem checked24976 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 624 native24976 (.ldr 75) =
      (vm calls (.ref 75) source24976 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 624 native24976 (.ldr 75)
    source24976 (.ref 75) rfl rfl
#print axioms checked24976

def native26464 : List (Row Load) := [.call 60976 [(.ldr 0), (.wide 2 [])], .call 60976 [(.ldr 0), (.wide 13 [])], .pair .bit_xor (.ldr 1) (.ldr 2), .call 60976 [(.ldr 0), (.wide 22 [])], .pair .bit_xor (.ldr 3) (.ldr 4)]
def source26464 : List (Row Arg) := [.call 60976 [(.ref 0), (.imm 2)], .call 60976 [(.ref 0), (.imm 13)], .pair .bit_xor (.ref 1) (.ref 2), .call 60976 [(.ref 0), (.imm 22)], .pair .bit_xor (.ref 3) (.ref 4)]
def machineProc26464 : Proc Load := ⟨1, native26464, (.ldr 5), 64⟩
def vmProc26464 : Proc Arg := ⟨1, source26464, (.ref 5), 64⟩
theorem checked26464 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native26464 (.ldr 5) =
      (vm calls (.ref 5) source26464 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native26464 (.ldr 5)
    source26464 (.ref 5) rfl rfl
#print axioms checked26464

def native26584 : List (Row Load) := [.pair .ushr (.ldr 1) (.wide 17 []), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 14 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .eq (.ldr 0) (.wide 5 []), .pair .eq (.ldr 0) (.wide 6 []), .sel (.ldr 6) (.wide 1 []) (.ldr 7), .pair .eq (.ldr 0) (.wide 11 []), .pair .eq (.ldr 0) (.wide 12 []), .sel (.ldr 9) (.wide 1 []) (.ldr 10), .pair .ushr (.ldr 1) (.wide 63 []), .pair .bit_and (.ldr 12) (.wide 1 []), .pair .eq (.ldr 13) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 5) (.wide 1 []), .sel (.ldr 16) (.wide 2 []) (.wide 1 []), .pair .eq (.ldr 5) (.wide 1 []), .sel (.ldr 18) (.wide 3 []) (.wide 0 []), .sel (.ldr 15) (.ldr 17) (.ldr 19), .sel (.ldr 11) (.wide 4 []) (.wide 0 []), .sel (.ldr 8) (.ldr 20) (.ldr 21), .sel (.ldr 14) (.ldr 22) (.wide 0 [])]
def source26584 : List (Row Arg) := [.pair .ushr (.ref 1) (.imm 17), .pair .bit_and (.ref 2) (.imm 1), .pair .ushr (.ref 1) (.imm 14), .pair .bit_and (.ref 4) (.imm 1), .pair .eq (.ref 0) (.imm 5), .pair .eq (.ref 0) (.imm 6), .sel (.ref 6) (.imm 1) (.ref 7), .pair .eq (.ref 0) (.imm 11), .pair .eq (.ref 0) (.imm 12), .sel (.ref 9) (.imm 1) (.ref 10), .pair .ushr (.ref 1) (.imm 63), .pair .bit_and (.ref 12) (.imm 1), .pair .eq (.ref 13) (.imm 1), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 5) (.imm 1), .sel (.ref 16) (.imm 2) (.imm 1), .pair .eq (.ref 5) (.imm 1), .sel (.ref 18) (.imm 3) (.imm 0), .sel (.ref 15) (.ref 17) (.ref 19), .sel (.ref 11) (.imm 4) (.imm 0), .sel (.ref 8) (.ref 20) (.ref 21), .sel (.ref 14) (.ref 22) (.imm 0)]
def machineProc26584 : Proc Load := ⟨2, native26584, (.ldr 23), 208⟩
def vmProc26584 : Proc Arg := ⟨2, source26584, (.ref 23), 208⟩
theorem checked26584 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native26584 (.ldr 23) =
      (vm calls (.ref 23) source26584 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native26584 (.ldr 23)
    source26584 (.ref 23) rfl rfl
#print axioms checked26584

def native27064 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .sel (.ldr 1) (.wide 1 []) (.ldr 2), .pair .eq (.ldr 0) (.wide 6 []), .pair .eq (.ldr 0) (.wide 7 []), .sel (.ldr 4) (.wide 1 []) (.ldr 5), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.wide 1 []) (.ldr 7)]
def source27064 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 2), .sel (.ref 1) (.imm 1) (.ref 2), .pair .eq (.ref 0) (.imm 6), .pair .eq (.ref 0) (.imm 7), .sel (.ref 4) (.imm 1) (.ref 5), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 3) (.imm 1) (.ref 7)]
def machineProc27064 : Proc Load := ⟨1, native27064, (.ldr 8), 80⟩
def vmProc27064 : Proc Arg := ⟨1, source27064, (.ref 8), 80⟩
theorem checked27064 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native27064 (.ldr 8) =
      (vm calls (.ref 8) source27064 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native27064 (.ldr 8)
    source27064 (.ref 8) rfl rfl
#print axioms checked27064

def native27268 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .call 60976 [(.ldr 1), (.wide 17 [])], .call 60976 [(.ldr 1), (.wide 19 [])], .pair .bit_xor (.ldr 2) (.ldr 3), .pair .ushr (.ldr 1) (.wide 10 []), .pair .bit_xor (.ldr 4) (.ldr 5)]
def source27268 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .call 60976 [(.ref 1), (.imm 17)], .call 60976 [(.ref 1), (.imm 19)], .pair .bit_xor (.ref 2) (.ref 3), .pair .ushr (.ref 1) (.imm 10), .pair .bit_xor (.ref 4) (.ref 5)]
def machineProc27268 : Proc Load := ⟨1, native27268, (.ldr 6), 64⟩
def vmProc27268 : Proc Arg := ⟨1, source27268, (.ref 6), 64⟩
theorem checked27268 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native27268 (.ldr 6) =
      (vm calls (.ref 6) source27268 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native27268 (.ldr 6)
    source27268 (.ref 6) rfl rfl
#print axioms checked27268

def native27404 : List (Row Load) := [.pair .ge (.ldr 0) (.ldr 1), .pair .le (.ldr 0) (.ldr 2), .sel (.ldr 4) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.ldr 5) (.wide 0 [])]
def source27404 : List (Row Arg) := [.pair .ge (.ref 0) (.ref 1), .pair .le (.ref 0) (.ref 2), .sel (.ref 4) (.imm 1) (.imm 0), .sel (.ref 3) (.ref 5) (.imm 0)]
def machineProc27404 : Proc Load := ⟨3, native27404, (.ldr 6), 64⟩
def vmProc27404 : Proc Arg := ⟨3, source27404, (.ref 6), 64⟩
theorem checked27404 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native27404 (.ldr 6) =
      (vm calls (.ref 6) source27404 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native27404 (.ldr 6)
    source27404 (.ref 6) rfl rfl
#print axioms checked27404

def native27528 : List (Row Load) := [.pair .bit_and (.ldr 2) (.wide 3 []), .pair .ushr (.ldr 0) (.wide 24 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .bit_and (.ldr 5) (.wide 2 []), .pair .eq (.ldr 6) (.wide 2 []), .pair .ushr (.ldr 2) (.wide 2 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .eq (.ldr 9) (.wide 1 []), .pair .bit_and (.ldr 5) (.wide 6 []), .pair .eq (.ldr 11) (.wide 2 []), .sel (.ldr 10) (.wide 1 []) (.ldr 12), .pair .ushr (.ldr 1) (.wide 24 []), .pair .bit_and (.ldr 14) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 16) (.wide 255 []), .pair .bit_and (.ldr 15) (.ldr 17), .pair .bit_and (.ldr 5) (.wide 64 []), .pair .eq (.ldr 19) (.wide 64 []), .pair .ne (.ldr 18) (.wide 0 []), .pair .eq (.ldr 18) (.ldr 17), .sel (.ldr 20) (.ldr 21) (.ldr 22), .pair .bit_and (.ldr 0) (.wide 65535 []), .pair .bit_and (.ldr 1) (.ldr 24), .pair .bit_and (.ldr 0) (.wide 65535 []), .pair .eq (.ldr 25) (.ldr 26), .pair .bit_and (.ldr 5) (.wide 32 []), .pair .eq (.ldr 28) (.wide 32 []), .pair .ushr (.ldr 2) (.wide 8 []), .pair .bit_and (.ldr 30) (.wide 255 []), .pair .bit_xor (.ldr 15) (.wide 255 []), .pair .bit_and (.ldr 31) (.ldr 32), .pair .eq (.ldr 33) (.wide 0 []), .sel (.ldr 29) (.ldr 34) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 57 []), .pair .bit_and (.ldr 36) (.wide 1 []), .pair .eq (.ldr 37) (.wide 0 []), .pair .bit_and (.ldr 5) (.wide 128 []), .pair .eq (.ldr 39) (.wide 128 []), .sel (.ldr 38) (.wide 1 []) (.ldr 40), .pair .ushr (.ldr 1) (.wide 16 []), .pair .bit_and (.ldr 42) (.wide 255 []), .pair .eq (.ldr 43) (.wide 9 []), .pair .ushr (.ldr 1) (.wide 32 []), .pair .bit_and (.ldr 45) (.wide 255 []), .pair .eq (.ldr 46) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 56 []), .pair .bit_and (.ldr 48) (.wide 1 []), .pair .eq (.ldr 49) (.wide 1 []), .sel (.ldr 47) (.ldr 50) (.wide 0 []), .sel (.ldr 44) (.ldr 51) (.wide 0 []), .pair .eq (.ldr 3) (.wide 0 []), .pair .eq (.ldr 3) (.wide 3 []), .pair .bit_and (.ldr 5) (.wide 8 []), .pair .eq (.ldr 55) (.wide 8 []), .sel (.ldr 56) (.wide 200 []) (.wide 401 [⟨1, 3⟩]), .pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .eq (.ldr 60) (.wide 1 []), .sel (.ldr 35) (.wide 200 []) (.wide 403 [⟨1, 8⟩]), .sel (.ldr 41) (.ldr 62) (.wide 403 [⟨1, 10⟩]), .sel (.ldr 27) (.ldr 63) (.wide 403 [⟨1, 7⟩]), .sel (.ldr 23) (.ldr 64) (.wide 404 [⟨1, 6⟩]), .sel (.ldr 61) (.wide 403 [⟨1, 5⟩]) (.ldr 65), .sel (.ldr 52) (.ldr 66) (.wide 403 [⟨1, 4⟩]), .sel (.ldr 59) (.wide 200 []) (.ldr 67), .sel (.ldr 58) (.wide 404 [⟨1, 9⟩]) (.ldr 68), .sel (.ldr 54) (.ldr 57) (.ldr 69), .sel (.ldr 53) (.wide 401 [⟨1, 2⟩]) (.ldr 70), .sel (.ldr 7) (.wide 200 []) (.ldr 71), .sel (.ldr 13) (.ldr 72) (.wide 403 [⟨1, 1⟩])]
def source27528 : List (Row Arg) := [.pair .bit_and (.ref 2) (.imm 3), .pair .ushr (.ref 0) (.imm 24), .pair .bit_and (.ref 4) (.imm 255), .pair .bit_and (.ref 5) (.imm 2), .pair .eq (.ref 6) (.imm 2), .pair .ushr (.ref 2) (.imm 2), .pair .bit_and (.ref 8) (.imm 1), .pair .eq (.ref 9) (.imm 1), .pair .bit_and (.ref 5) (.imm 6), .pair .eq (.ref 11) (.imm 2), .sel (.ref 10) (.imm 1) (.ref 12), .pair .ushr (.ref 1) (.imm 24), .pair .bit_and (.ref 14) (.imm 255), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 16) (.imm 255), .pair .bit_and (.ref 15) (.ref 17), .pair .bit_and (.ref 5) (.imm 64), .pair .eq (.ref 19) (.imm 64), .pair .ne (.ref 18) (.imm 0), .pair .eq (.ref 18) (.ref 17), .sel (.ref 20) (.ref 21) (.ref 22), .pair .bit_and (.ref 0) (.imm 65535), .pair .bit_and (.ref 1) (.ref 24), .pair .bit_and (.ref 0) (.imm 65535), .pair .eq (.ref 25) (.ref 26), .pair .bit_and (.ref 5) (.imm 32), .pair .eq (.ref 28) (.imm 32), .pair .ushr (.ref 2) (.imm 8), .pair .bit_and (.ref 30) (.imm 255), .pair .bit_xor (.ref 15) (.imm 255), .pair .bit_and (.ref 31) (.ref 32), .pair .eq (.ref 33) (.imm 0), .sel (.ref 29) (.ref 34) (.imm 1), .pair .ushr (.ref 1) (.imm 57), .pair .bit_and (.ref 36) (.imm 1), .pair .eq (.ref 37) (.imm 0), .pair .bit_and (.ref 5) (.imm 128), .pair .eq (.ref 39) (.imm 128), .sel (.ref 38) (.imm 1) (.ref 40), .pair .ushr (.ref 1) (.imm 16), .pair .bit_and (.ref 42) (.imm 255), .pair .eq (.ref 43) (.imm 9), .pair .ushr (.ref 1) (.imm 32), .pair .bit_and (.ref 45) (.imm 255), .pair .eq (.ref 46) (.imm 0), .pair .ushr (.ref 1) (.imm 56), .pair .bit_and (.ref 48) (.imm 1), .pair .eq (.ref 49) (.imm 1), .sel (.ref 47) (.ref 50) (.imm 0), .sel (.ref 44) (.ref 51) (.imm 0), .pair .eq (.ref 3) (.imm 0), .pair .eq (.ref 3) (.imm 3), .pair .bit_and (.ref 5) (.imm 8), .pair .eq (.ref 55) (.imm 8), .sel (.ref 56) (.imm 200) (.imm 197009), .pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 3) (.imm 1), .pair .bit_and (.ref 5) (.imm 1), .pair .eq (.ref 60) (.imm 1), .sel (.ref 35) (.imm 200) (.imm 524691), .sel (.ref 41) (.ref 62) (.imm 655763), .sel (.ref 27) (.ref 63) (.imm 459155), .sel (.ref 23) (.ref 64) (.imm 393620), .sel (.ref 61) (.imm 328083) (.ref 65), .sel (.ref 52) (.ref 66) (.imm 262547), .sel (.ref 59) (.imm 200) (.ref 67), .sel (.ref 58) (.imm 590228) (.ref 68), .sel (.ref 54) (.ref 57) (.ref 69), .sel (.ref 53) (.imm 131473) (.ref 70), .sel (.ref 7) (.imm 200) (.ref 71), .sel (.ref 13) (.ref 72) (.imm 65939)]
def machineProc27528 : Proc Load := ⟨3, native27528, (.ldr 73), 608⟩
def vmProc27528 : Proc Arg := ⟨3, source27528, (.ref 73), 608⟩
theorem checked27528 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 608 native27528 (.ldr 73) =
      (vm calls (.ref 73) source27528 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 608 native27528 (.ldr 73)
    source27528 (.ref 73) rfl rfl
#print axioms checked27528

def native28972 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 4095 []), .pair .bit_and (.ldr 1) (.wide 4095 []), .pair .eq (.ldr 2) (.ldr 3), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 5) (.wide 255 []), .pair .eq (.ldr 6) (.wide 0 []), .sel (.ldr 7) (.wide 1 []) (.wide 2 []), .sel (.ldr 4) (.ldr 8) (.wide 0 [])]
def source28972 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4095), .pair .bit_and (.ref 1) (.imm 4095), .pair .eq (.ref 2) (.ref 3), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 5) (.imm 255), .pair .eq (.ref 6) (.imm 0), .sel (.ref 7) (.imm 1) (.imm 2), .sel (.ref 4) (.ref 8) (.imm 0)]
def machineProc28972 : Proc Load := ⟨2, native28972, (.ldr 9), 96⟩
def vmProc28972 : Proc Arg := ⟨2, source28972, (.ref 9), 96⟩
theorem checked28972 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native28972 (.ldr 9) =
      (vm calls (.ref 9) source28972 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native28972 (.ldr 9)
    source28972 (.ref 9) rfl rfl
#print axioms checked28972

def native29156 : List (Row Load) := [.call 60976 [(.ldr 0), (.wide 6 [])], .call 60976 [(.ldr 0), (.wide 11 [])], .pair .bit_xor (.ldr 1) (.ldr 2), .call 60976 [(.ldr 0), (.wide 25 [])], .pair .bit_xor (.ldr 3) (.ldr 4)]
def source29156 : List (Row Arg) := [.call 60976 [(.ref 0), (.imm 6)], .call 60976 [(.ref 0), (.imm 11)], .pair .bit_xor (.ref 1) (.ref 2), .call 60976 [(.ref 0), (.imm 25)], .pair .bit_xor (.ref 3) (.ref 4)]
def machineProc29156 : Proc Load := ⟨1, native29156, (.ldr 5), 64⟩
def vmProc29156 : Proc Arg := ⟨1, source29156, (.ref 5), 64⟩
theorem checked29156 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native29156 (.ldr 5) =
      (vm calls (.ref 5) source29156 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native29156 (.ldr 5)
    source29156 (.ref 5) rfl rfl
#print axioms checked29156

def native29276 : List (Row Load) := [.pair .wsub (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65535⟩]), .pair .wsub (.ldr 2) (.ldr 1), .pair .bit_and (.ldr 6) (.wide 65535 [⟨1, 65535⟩]), .pair .wsub (.ldr 1) (.ldr 0), .pair .bit_and (.ldr 8) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 5) (.wide 0 []), .pair .le (.ldr 5) (.ldr 7), .pair .le (.ldr 9) (.ldr 3), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 11) (.wide 3 []) (.ldr 13), .sel (.ldr 10) (.wide 2 []) (.ldr 14)]
def source29276 : List (Row Arg) := [.pair .wsub (.ref 0) (.ref 1), .pair .bit_and (.ref 4) (.imm 4294967295), .pair .wsub (.ref 2) (.ref 1), .pair .bit_and (.ref 6) (.imm 4294967295), .pair .wsub (.ref 1) (.ref 0), .pair .bit_and (.ref 8) (.imm 4294967295), .pair .eq (.ref 5) (.imm 0), .pair .le (.ref 5) (.ref 7), .pair .le (.ref 9) (.ref 3), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 11) (.imm 3) (.ref 13), .sel (.ref 10) (.imm 2) (.ref 14)]
def machineProc29276 : Proc Load := ⟨4, native29276, (.ldr 15), 144⟩
def vmProc29276 : Proc Arg := ⟨4, source29276, (.ref 15), 144⟩
theorem checked29276 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native29276 (.ldr 15) =
      (vm calls (.ref 15) source29276 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native29276 (.ldr 15)
    source29276 (.ref 15) rfl rfl
#print axioms checked29276

def native29556 : List (Row Load) := [.pair .wadd (.ldr 0) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .pair .ge (.ldr 3) (.ldr 1), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 4) (.ldr 6) (.wide 0 [])]
def source29556 : List (Row Arg) := [.pair .wadd (.ref 0) (.imm 1), .pair .eq (.ref 2) (.imm 1), .pair .ge (.ref 3) (.ref 1), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 4) (.ref 6) (.imm 0)]
def machineProc29556 : Proc Load := ⟨3, native29556, (.ldr 7), 80⟩
def vmProc29556 : Proc Arg := ⟨3, source29556, (.ref 7), 80⟩
theorem checked29556 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native29556 (.ldr 7) =
      (vm calls (.ref 7) source29556 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native29556 (.ldr 7)
    source29556 (.ref 7) rfl rfl
#print axioms checked29556

def native29696 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 63 []), .pair .ushr (.wide 0 [⟨2, 24576⟩, ⟨3, 1023⟩]) (.ldr 1), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .bit_and (.ldr 0) (.wide 63 []), .pair .ushr (.wide 65534 [⟨1, 2047⟩, ⟨2, 65534⟩, ⟨3, 2047⟩]) (.ldr 4), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .lt (.ldr 0) (.wide 0 []), .pair .lt (.ldr 0) (.wide 64 []), .pair .lt (.ldr 0) (.wide 128 []), .sel (.ldr 9) (.ldr 6) (.wide 0 []), .sel (.ldr 8) (.ldr 3) (.ldr 10), .sel (.ldr 7) (.wide 0 []) (.ldr 11)]
def source29696 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 63), .pair .ushr (.imm 288054454291267584) (.ref 1), .pair .bit_and (.ref 2) (.imm 1), .pair .bit_and (.ref 0) (.imm 63), .pair .ushr (.imm 576460743847706622) (.ref 4), .pair .bit_and (.ref 5) (.imm 1), .pair .lt (.ref 0) (.imm 0), .pair .lt (.ref 0) (.imm 64), .pair .lt (.ref 0) (.imm 128), .sel (.ref 9) (.ref 6) (.imm 0), .sel (.ref 8) (.ref 3) (.ref 10), .sel (.ref 7) (.imm 0) (.ref 11)]
def machineProc29696 : Proc Load := ⟨1, native29696, (.ldr 12), 112⟩
def vmProc29696 : Proc Arg := ⟨1, source29696, (.ref 12), 112⟩
theorem checked29696 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native29696 (.ldr 12) =
      (vm calls (.ref 12) source29696 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native29696 (.ldr 12)
    source29696 (.ref 12) rfl rfl
#print axioms checked29696

def native29972 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 2 []), .pair .bit_and (.ldr 3) (.wide 1 []), .pair .eq (.ldr 4) (.wide 0 []), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 5) (.wide 1 []) (.ldr 6), .pair .ushr (.ldr 0) (.wide 3 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .eq (.ldr 9) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 10) (.wide 1 []) (.ldr 11), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 7) (.ldr 13) (.wide 0 [])]
def source29972 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 2), .pair .bit_and (.ref 3) (.imm 1), .pair .eq (.ref 4) (.imm 0), .pair .eq (.ref 1) (.imm 1), .sel (.ref 5) (.imm 1) (.ref 6), .pair .ushr (.ref 0) (.imm 3), .pair .bit_and (.ref 8) (.imm 1), .pair .eq (.ref 9) (.imm 0), .pair .eq (.ref 2) (.imm 1), .sel (.ref 10) (.imm 1) (.ref 11), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 7) (.ref 13) (.imm 0)]
def machineProc29972 : Proc Load := ⟨3, native29972, (.ldr 14), 128⟩
def vmProc29972 : Proc Arg := ⟨3, source29972, (.ref 14), 128⟩
theorem checked29972 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native29972 (.ldr 14) =
      (vm calls (.ref 14) source29972 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native29972 (.ldr 14)
    source29972 (.ref 14) rfl rfl
#print axioms checked29972

def native30248 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 3) (.ldr 4), .pair .bit_and (.ldr 3) (.ldr 5), .pair .bit_xor (.ldr 6) (.ldr 7), .pair .bit_and (.ldr 4) (.ldr 5), .pair .bit_xor (.ldr 8) (.ldr 9), .pair .bit_and (.ldr 10) (.wide 65535 [⟨1, 65535⟩])]
def source30248 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .bit_and (.ref 3) (.ref 4), .pair .bit_and (.ref 3) (.ref 5), .pair .bit_xor (.ref 6) (.ref 7), .pair .bit_and (.ref 4) (.ref 5), .pair .bit_xor (.ref 8) (.ref 9), .pair .bit_and (.ref 10) (.imm 4294967295)]
def machineProc30248 : Proc Load := ⟨3, native30248, (.ldr 11), 112⟩
def vmProc30248 : Proc Arg := ⟨3, source30248, (.ref 11), 112⟩
theorem checked30248 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native30248 (.ldr 11) =
      (vm calls (.ref 11) source30248 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native30248 (.ldr 11)
    source30248 (.ref 11) rfl rfl
#print axioms checked30248

def native30444 : List (Row Load) := [.pair .wadd (.ldr 0) (.ldr 1), .pair .ushr (.ldr 3) (.wide 16 []), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .ushr (.ldr 3) (.wide 0 []), .pair .bit_and (.ldr 7) (.wide 65535 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 4) (.ldr 2), .sel (.ldr 9) (.ldr 10) (.wide 0 []), .pair .le (.ldr 6) (.ldr 8), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 11) (.ldr 13) (.wide 0 [])]
def source30444 : List (Row Arg) := [.pair .wadd (.ref 0) (.ref 1), .pair .ushr (.ref 3) (.imm 16), .pair .bit_and (.ref 5) (.imm 65535), .pair .ushr (.ref 3) (.imm 0), .pair .bit_and (.ref 7) (.imm 65535), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 4) (.ref 2), .sel (.ref 9) (.ref 10) (.imm 0), .pair .le (.ref 6) (.ref 8), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 11) (.ref 13) (.imm 0)]
def machineProc30444 : Proc Load := ⟨4, native30444, (.ldr 14), 128⟩
def vmProc30444 : Proc Arg := ⟨4, source30444, (.ref 14), 128⟩
theorem checked30444 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native30444 (.ldr 14) =
      (vm calls (.ref 14) source30444 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native30444 (.ldr 14)
    source30444 (.ref 14) rfl rfl
#print axioms checked30444

def native30696 : List (Row Load) := [.pair .bit_xor (.ldr 0) (.ldr 1), .pair .wmul (.ldr 2) (.wide 435 [⟨2, 256⟩])]
def source30696 : List (Row Arg) := [.pair .bit_xor (.ref 0) (.ref 1), .pair .wmul (.ref 2) (.imm 1099511628211)]
def machineProc30696 : Proc Load := ⟨2, native30696, (.ldr 3), 48⟩
def vmProc30696 : Proc Arg := ⟨2, source30696, (.ref 3), 48⟩
theorem checked30696 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native30696 (.ldr 3) =
      (vm calls (.ref 3) source30696 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native30696 (.ldr 3)
    source30696 (.ref 3) rfl rfl
#print axioms checked30696

def native30764 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 32767 []), .pair .bit_and (.ldr 1) (.wide 65535 []), .pair .bit_and (.ldr 2) (.wide 255 []), .pair .bit_and (.ldr 3) (.wide 511 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .ushr (.ldr 7) (.wide 1 []), .pair .bit_and (.ldr 4) (.wide 32767 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .shl (.ldr 11) (.wide 15 []), .pair .bit_or (.ldr 10) (.ldr 12), .pair .bit_and (.ldr 13) (.wide 65535 [⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .shl (.ldr 15) (.wide 16 []), .pair .bit_or (.ldr 14) (.ldr 16), .pair .bit_and (.ldr 17) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .shl (.ldr 19) (.wide 32 []), .pair .bit_or (.ldr 18) (.ldr 20), .pair .bit_and (.ldr 21) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 9) (.wide 255 []), .pair .shl (.ldr 23) (.wide 40 []), .pair .bit_or (.ldr 22) (.ldr 24), .call 63788 [(.ldr 25)], .pair .bit_and (.ldr 25) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩]), .pair .bit_and (.ldr 26) (.wide 65535 []), .pair .shl (.ldr 28) (.wide 48 []), .pair .bit_or (.ldr 27) (.ldr 29)]
def source30764 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 32767), .pair .bit_and (.ref 1) (.imm 65535), .pair .bit_and (.ref 2) (.imm 255), .pair .bit_and (.ref 3) (.imm 511), .pair .bit_and (.ref 7) (.imm 1), .pair .ushr (.ref 7) (.imm 1), .pair .bit_and (.ref 4) (.imm 18446744073709518847), .pair .bit_and (.ref 8) (.imm 1), .pair .shl (.ref 11) (.imm 15), .pair .bit_or (.ref 10) (.ref 12), .pair .bit_and (.ref 13) (.imm 18446744069414649855), .pair .bit_and (.ref 5) (.imm 65535), .pair .shl (.ref 15) (.imm 16), .pair .bit_or (.ref 14) (.ref 16), .pair .bit_and (.ref 17) (.imm 18446742978492891135), .pair .bit_and (.ref 6) (.imm 255), .pair .shl (.ref 19) (.imm 32), .pair .bit_or (.ref 18) (.ref 20), .pair .bit_and (.ref 21) (.imm 18446463698244468735), .pair .bit_and (.ref 9) (.imm 255), .pair .shl (.ref 23) (.imm 40), .pair .bit_or (.ref 22) (.ref 24), .call 63788 [(.ref 25)], .pair .bit_and (.ref 25) (.imm 281474976710655), .pair .bit_and (.ref 26) (.imm 65535), .pair .shl (.ref 28) (.imm 48), .pair .bit_or (.ref 27) (.ref 29)]
def machineProc30764 : Proc Load := ⟨4, native30764, (.ldr 30), 256⟩
def vmProc30764 : Proc Arg := ⟨4, source30764, (.ref 30), 256⟩
theorem checked30764 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 256 native30764 (.ldr 30) =
      (vm calls (.ref 30) source30764 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 256 native30764 (.ldr 30)
    source30764 (.ref 30) rfl rfl
#print axioms checked30764

def native31288 : List (Row Load) := [.pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 15 []), .sel (.ldr 4) (.ldr 5) (.wide 0 []), .pair .ushr (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .eq (.ldr 8) (.wide 1 []), .sel (.ldr 6) (.ldr 9) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .pair .lt (.ldr 3) (.wide 64 []), .sel (.ldr 12) (.wide 200 []) (.wide 429 []), .sel (.ldr 11) (.ldr 13) (.wide 403 []), .sel (.ldr 10) (.ldr 14) (.wide 404 [])]
def source31288 : List (Row Arg) := [.pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 15), .sel (.ref 4) (.ref 5) (.imm 0), .pair .ushr (.ref 0) (.ref 1), .pair .bit_and (.ref 7) (.imm 1), .pair .eq (.ref 8) (.imm 1), .sel (.ref 6) (.ref 9) (.imm 0), .pair .eq (.ref 2) (.imm 1), .pair .lt (.ref 3) (.imm 64), .sel (.ref 12) (.imm 200) (.imm 429), .sel (.ref 11) (.ref 13) (.imm 403), .sel (.ref 10) (.ref 14) (.imm 404)]
def machineProc31288 : Proc Load := ⟨4, native31288, (.ldr 15), 144⟩
def vmProc31288 : Proc Arg := ⟨4, source31288, (.ref 15), 144⟩
theorem checked31288 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native31288 (.ldr 15) =
      (vm calls (.ref 15) source31288 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native31288 (.ldr 15)
    source31288 (.ref 15) rfl rfl
#print axioms checked31288

def native31580 : List (Row Load) := [.pair .ushr (.ldr 2) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .ge (.ldr 1) (.wide 1 []), .pair .le (.ldr 1) (.wide 7 []), .pair .ushr (.ldr 2) (.wide 16 []), .pair .bit_and (.ldr 9) (.wide 3 []), .pair .eq (.ldr 10) (.wide 3 []), .pair .ge (.ldr 5) (.wide 6 []), .pair .le (.ldr 5) (.wide 63 []), .pair .ushr (.ldr 3) (.wide 0 []), .pair .bit_and (.ldr 14) (.wide 65535 [⟨1, 65535⟩]), .pair .le (.ldr 15) (.wide 63 []), .pair .ushr (.ldr 3) (.wide 32 []), .pair .bit_and (.ldr 17) (.wide 65535 [⟨1, 65535⟩]), .pair .le (.ldr 18) (.wide 255 []), .sel (.ldr 19) (.wide 1 []) (.wide 0 []), .sel (.ldr 16) (.ldr 20) (.wide 0 []), .sel (.ldr 13) (.ldr 21) (.wide 0 []), .sel (.ldr 12) (.ldr 22) (.wide 0 []), .sel (.ldr 11) (.ldr 23) (.wide 0 []), .sel (.ldr 8) (.ldr 24) (.wide 0 []), .sel (.ldr 7) (.ldr 25) (.wide 0 []), .sel (.ldr 6) (.ldr 26) (.wide 0 [])]
def source31580 : List (Row Arg) := [.pair .ushr (.ref 2) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .eq (.ref 0) (.imm 1), .pair .ge (.ref 1) (.imm 1), .pair .le (.ref 1) (.imm 7), .pair .ushr (.ref 2) (.imm 16), .pair .bit_and (.ref 9) (.imm 3), .pair .eq (.ref 10) (.imm 3), .pair .ge (.ref 5) (.imm 6), .pair .le (.ref 5) (.imm 63), .pair .ushr (.ref 3) (.imm 0), .pair .bit_and (.ref 14) (.imm 4294967295), .pair .le (.ref 15) (.imm 63), .pair .ushr (.ref 3) (.imm 32), .pair .bit_and (.ref 17) (.imm 4294967295), .pair .le (.ref 18) (.imm 255), .sel (.ref 19) (.imm 1) (.imm 0), .sel (.ref 16) (.ref 20) (.imm 0), .sel (.ref 13) (.ref 21) (.imm 0), .sel (.ref 12) (.ref 22) (.imm 0), .sel (.ref 11) (.ref 23) (.imm 0), .sel (.ref 8) (.ref 24) (.imm 0), .sel (.ref 7) (.ref 25) (.imm 0), .sel (.ref 6) (.ref 26) (.imm 0)]
def machineProc31580 : Proc Load := ⟨4, native31580, (.ldr 27), 240⟩
def vmProc31580 : Proc Arg := ⟨4, source31580, (.ref 27), 240⟩
theorem checked31580 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native31580 (.ldr 27) =
      (vm calls (.ref 27) source31580 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native31580 (.ldr 27)
    source31580 (.ref 27) rfl rfl
#print axioms checked31580

def native32108 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .gt (.ldr 2) (.ldr 0), .sel (.ldr 6) (.wide 2 []) (.wide 1 []), .sel (.ldr 5) (.ldr 7) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 9) (.wide 2 []) (.wide 0 []), .sel (.ldr 4) (.ldr 8) (.ldr 10)]
def source32108 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 3) (.imm 1), .pair .gt (.ref 2) (.ref 0), .sel (.ref 6) (.imm 2) (.imm 1), .sel (.ref 5) (.ref 7) (.imm 1), .pair .eq (.ref 3) (.imm 1), .sel (.ref 9) (.imm 2) (.imm 0), .sel (.ref 4) (.ref 8) (.ref 10)]
def machineProc32108 : Proc Load := ⟨4, native32108, (.ldr 11), 112⟩
def vmProc32108 : Proc Arg := ⟨4, source32108, (.ref 11), 112⟩
theorem checked32108 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native32108 (.ldr 11) =
      (vm calls (.ref 11) source32108 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native32108 (.ldr 11)
    source32108 (.ref 11) rfl rfl
#print axioms checked32108

def native32324 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 15 []), .pair .shl (.wide 4 []) (.ldr 3), .pair .wmul (.wide 3 []) (.ldr 4), .pair .wadd (.ldr 5) (.wide 4 []), .pair .wadd (.wide 4096 []) (.ldr 6), .pair .le (.ldr 7) (.ldr 1), .pair .le (.ldr 7) (.ldr 2), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.ldr 10) (.wide 0 [])]
def source32324 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 15), .pair .shl (.imm 4) (.ref 3), .pair .wmul (.imm 3) (.ref 4), .pair .wadd (.ref 5) (.imm 4), .pair .wadd (.imm 4096) (.ref 6), .pair .le (.ref 7) (.ref 1), .pair .le (.ref 7) (.ref 2), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.ref 10) (.imm 0)]
def machineProc32324 : Proc Load := ⟨3, native32324, (.ldr 11), 112⟩
def vmProc32324 : Proc Arg := ⟨3, source32324, (.ref 11), 112⟩
theorem checked32324 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native32324 (.ldr 11) =
      (vm calls (.ref 11) source32324 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native32324 (.ldr 11)
    source32324 (.ref 11) rfl rfl
#print axioms checked32324

def native32528 : List (Row Load) := [.pair .wadd (.ldr 0) (.ldr 1), .pair .shr (.ldr 2) (.wide 16 [])]
def source32528 : List (Row Arg) := [.pair .wadd (.ref 0) (.ref 1), .pair .shr (.ref 2) (.imm 16)]
def machineProc32528 : Proc Load := ⟨2, native32528, (.ldr 3), 48⟩
def vmProc32528 : Proc Arg := ⟨2, source32528, (.ref 3), 48⟩
theorem checked32528 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native32528 (.ldr 3) =
      (vm calls (.ref 3) source32528 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native32528 (.ldr 3)
    source32528 (.ref 3) rfl rfl
#print axioms checked32528

def native32592 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65528 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩])]
def source32592 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 18446744073709551608)]
def machineProc32592 : Proc Load := ⟨1, native32592, (.ldr 1), 32⟩
def vmProc32592 : Proc Arg := ⟨1, source32592, (.ref 1), 32⟩
theorem checked32592 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native32592 (.ldr 1) =
      (vm calls (.ref 1) source32592 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native32592 (.ldr 1)
    source32592 (.ref 1) rfl rfl
#print axioms checked32592

def native32648 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .bit_and (.ldr 1) (.wide 65535 []), .pair .eq (.ldr 4) (.ldr 5), .pair .ushr (.ldr 2) (.wide 15 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 9 []), .pair .bit_and (.ldr 9) (.wide 1 []), .pair .bit_and (.ldr 2) (.wide 15 []), .pair .eq (.ldr 8) (.wide 1 []), .pair .eq (.ldr 10) (.wide 0 []), .pair .eq (.ldr 11) (.wide 0 []), .pair .gt (.ldr 3) (.wide 0 []), .sel (.ldr 15) (.wide 1 []) (.wide 0 []), .pair .eq (.ldr 11) (.wide 3 []), .sel (.ldr 17) (.wide 3 []) (.wide 0 []), .sel (.ldr 14) (.ldr 16) (.ldr 18), .sel (.ldr 13) (.ldr 19) (.wide 0 []), .sel (.ldr 12) (.ldr 20) (.wide 0 []), .sel (.ldr 6) (.ldr 21) (.wide 0 [])]
def source32648 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .bit_and (.ref 1) (.imm 65535), .pair .eq (.ref 4) (.ref 5), .pair .ushr (.ref 2) (.imm 15), .pair .bit_and (.ref 7) (.imm 1), .pair .ushr (.ref 2) (.imm 9), .pair .bit_and (.ref 9) (.imm 1), .pair .bit_and (.ref 2) (.imm 15), .pair .eq (.ref 8) (.imm 1), .pair .eq (.ref 10) (.imm 0), .pair .eq (.ref 11) (.imm 0), .pair .gt (.ref 3) (.imm 0), .sel (.ref 15) (.imm 1) (.imm 0), .pair .eq (.ref 11) (.imm 3), .sel (.ref 17) (.imm 3) (.imm 0), .sel (.ref 14) (.ref 16) (.ref 18), .sel (.ref 13) (.ref 19) (.imm 0), .sel (.ref 12) (.ref 20) (.imm 0), .sel (.ref 6) (.ref 21) (.imm 0)]
def machineProc32648 : Proc Load := ⟨4, native32648, (.ldr 22), 192⟩
def vmProc32648 : Proc Arg := ⟨4, source32648, (.ref 22), 192⟩
theorem checked32648 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native32648 (.ldr 22) =
      (vm calls (.ref 22) source32648 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native32648 (.ldr 22)
    source32648 (.ref 22) rfl rfl
#print axioms checked32648

def native33064 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 1 []), .pair .lt (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 32767⟩]), .pair .wadd (.ldr 0) (.wide 1 []), .sel (.ldr 2) (.ldr 3) (.wide 0 []), .sel (.ldr 1) (.ldr 4) (.wide 0 [])]
def source33064 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 1), .pair .lt (.ref 0) (.imm 9223372036854775807), .pair .wadd (.ref 0) (.imm 1), .sel (.ref 2) (.ref 3) (.imm 0), .sel (.ref 1) (.ref 4) (.imm 0)]
def machineProc33064 : Proc Load := ⟨1, native33064, (.ldr 5), 64⟩
def vmProc33064 : Proc Arg := ⟨1, source33064, (.ref 5), 64⟩
theorem checked33064 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native33064 (.ldr 5) =
      (vm calls (.ref 5) source33064 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native33064 (.ldr 5)
    source33064 (.ref 5) rfl rfl
#print axioms checked33064

def native33208 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 4 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 6 []), .pair .eq (.ldr 0) (.wide 2 []), .sel (.ldr 5) (.wide 2 []) (.wide 1 []), .sel (.ldr 4) (.wide 3 []) (.ldr 6), .sel (.ldr 3) (.wide 4 []) (.ldr 7), .sel (.ldr 2) (.wide 5 []) (.ldr 8), .sel (.ldr 1) (.wide 6 []) (.ldr 9)]
def source33208 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 4), .pair .eq (.ref 0) (.imm 3), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 6), .pair .eq (.ref 0) (.imm 2), .sel (.ref 5) (.imm 2) (.imm 1), .sel (.ref 4) (.imm 3) (.ref 6), .sel (.ref 3) (.imm 4) (.ref 7), .sel (.ref 2) (.imm 5) (.ref 8), .sel (.ref 1) (.imm 6) (.ref 9)]
def machineProc33208 : Proc Load := ⟨1, native33208, (.ldr 10), 96⟩
def vmProc33208 : Proc Arg := ⟨1, source33208, (.ref 10), 96⟩
theorem checked33208 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native33208 (.ldr 10) =
      (vm calls (.ref 10) source33208 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native33208 (.ldr 10)
    source33208 (.ref 10) rfl rfl
#print axioms checked33208

def native33456 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 1) (.wide 15 []), .pair .ushr (.ldr 0) (.wide 20 []), .pair .bit_and (.ldr 3) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 21 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .eq (.ldr 6) (.wide 1 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .gt (.ldr 2) (.wide 0 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.ldr 10), .sel (.ldr 7) (.ldr 11) (.wide 0 [])]
def source33456 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 1) (.imm 15), .pair .ushr (.ref 0) (.imm 20), .pair .bit_and (.ref 3) (.imm 1), .pair .ushr (.ref 0) (.imm 21), .pair .bit_and (.ref 5) (.imm 1), .pair .eq (.ref 6) (.imm 1), .pair .eq (.ref 4) (.imm 1), .pair .gt (.ref 2) (.imm 0), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.imm 1) (.ref 10), .sel (.ref 7) (.ref 11) (.imm 0)]
def machineProc33456 : Proc Load := ⟨1, native33456, (.ldr 12), 112⟩
def vmProc33456 : Proc Arg := ⟨1, source33456, (.ref 12), 112⟩
theorem checked33456 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native33456 (.ldr 12) =
      (vm calls (.ref 12) source33456 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native33456 (.ldr 12)
    source33456 (.ref 12) rfl rfl
#print axioms checked33456

def native33712 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 2) (.wide 0 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 7) (.wide 422 []) (.wide 200 []), .sel (.ldr 6) (.wide 422 []) (.ldr 8), .sel (.ldr 5) (.wide 401 []) (.ldr 9), .sel (.ldr 4) (.wide 400 []) (.ldr 10)]
def source33712 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 2) (.imm 0), .pair .eq (.ref 3) (.imm 1), .sel (.ref 7) (.imm 422) (.imm 200), .sel (.ref 6) (.imm 422) (.ref 8), .sel (.ref 5) (.imm 401) (.ref 9), .sel (.ref 4) (.imm 400) (.ref 10)]
def machineProc33712 : Proc Load := ⟨4, native33712, (.ldr 11), 112⟩
def vmProc33712 : Proc Arg := ⟨4, source33712, (.ref 11), 112⟩
theorem checked33712 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native33712 (.ldr 11) =
      (vm calls (.ref 11) source33712 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native33712 (.ldr 11)
    source33712 (.ref 11) rfl rfl
#print axioms checked33712

def native33928 : List (Row Load) := [.pair .lt (.ldr 1) (.wide 0 []), .pair .gt (.ldr 1) (.wide 16960 [⟨1, 15⟩]), .sel (.ldr 5) (.wide 16960 [⟨1, 15⟩]) (.ldr 1), .sel (.ldr 4) (.wide 0 []) (.ldr 6), .pair .bit_and (.ldr 2) (.wide 31 []), .pair .ushr (.ldr 7) (.ldr 8), .pair .wadd (.ldr 0) (.ldr 9), .pair .lt (.ldr 3) (.ldr 10), .sel (.ldr 11) (.ldr 3) (.ldr 10)]
def source33928 : List (Row Arg) := [.pair .lt (.ref 1) (.imm 0), .pair .gt (.ref 1) (.imm 1000000), .sel (.ref 5) (.imm 1000000) (.ref 1), .sel (.ref 4) (.imm 0) (.ref 6), .pair .bit_and (.ref 2) (.imm 31), .pair .ushr (.ref 7) (.ref 8), .pair .wadd (.ref 0) (.ref 9), .pair .lt (.ref 3) (.ref 10), .sel (.ref 11) (.ref 3) (.ref 10)]
def machineProc33928 : Proc Load := ⟨4, native33928, (.ldr 12), 112⟩
def vmProc33928 : Proc Arg := ⟨4, source33928, (.ref 12), 112⟩
theorem checked33928 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native33928 (.ldr 12) =
      (vm calls (.ref 12) source33928 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native33928 (.ldr 12)
    source33928 (.ref 12) rfl rfl
#print axioms checked33928

def native34156 : List (Row Load) := [.pair .eq (.ldr 2) (.wide 1 []), .pair .eq (.ldr 2) (.wide 2 []), .sel (.ldr 4) (.wide 1 []) (.ldr 5), .pair .eq (.ldr 2) (.wide 1 []), .pair .eq (.ldr 2) (.wide 3 []), .sel (.ldr 7) (.wide 1 []) (.ldr 8), .pair .eq (.ldr 0) (.wide 2054 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .pair .eq (.ldr 0) (.wide 2048 []), .sel (.ldr 6) (.wide 2 []) (.wide 0 []), .pair .eq (.ldr 0) (.wide 34525 []), .sel (.ldr 9) (.wide 3 []) (.wide 0 []), .sel (.ldr 14) (.ldr 15) (.wide 0 []), .sel (.ldr 12) (.ldr 13) (.ldr 16), .sel (.ldr 10) (.ldr 11) (.ldr 17), .pair .lt (.ldr 1) (.wide 14 []), .pair .gt (.ldr 1) (.wide 9014 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 21) (.ldr 18) (.wide 0 []), .sel (.ldr 20) (.wide 0 []) (.ldr 22), .sel (.ldr 19) (.wide 0 []) (.ldr 23)]
def source34156 : List (Row Arg) := [.pair .eq (.ref 2) (.imm 1), .pair .eq (.ref 2) (.imm 2), .sel (.ref 4) (.imm 1) (.ref 5), .pair .eq (.ref 2) (.imm 1), .pair .eq (.ref 2) (.imm 3), .sel (.ref 7) (.imm 1) (.ref 8), .pair .eq (.ref 0) (.imm 2054), .sel (.ref 6) (.imm 1) (.imm 0), .pair .eq (.ref 0) (.imm 2048), .sel (.ref 6) (.imm 2) (.imm 0), .pair .eq (.ref 0) (.imm 34525), .sel (.ref 9) (.imm 3) (.imm 0), .sel (.ref 14) (.ref 15) (.imm 0), .sel (.ref 12) (.ref 13) (.ref 16), .sel (.ref 10) (.ref 11) (.ref 17), .pair .lt (.ref 1) (.imm 14), .pair .gt (.ref 1) (.imm 9014), .pair .eq (.ref 3) (.imm 1), .sel (.ref 21) (.ref 18) (.imm 0), .sel (.ref 20) (.imm 0) (.ref 22), .sel (.ref 19) (.imm 0) (.ref 23)]
def machineProc34156 : Proc Load := ⟨4, native34156, (.ldr 24), 208⟩
def vmProc34156 : Proc Arg := ⟨4, source34156, (.ref 24), 208⟩
theorem checked34156 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native34156 (.ldr 24) =
      (vm calls (.ref 24) source34156 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native34156 (.ldr 24)
    source34156 (.ref 24) rfl rfl
#print axioms checked34156

def native34660 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 0) (.wide 1 []), .sel (.ldr 2) (.wide 1 []) (.wide 303 []), .sel (.ldr 1) (.wide 0 []) (.ldr 3)]
def source34660 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 0) (.imm 1), .sel (.ref 2) (.imm 1) (.imm 303), .sel (.ref 1) (.imm 0) (.ref 3)]
def machineProc34660 : Proc Load := ⟨1, native34660, (.ldr 4), 48⟩
def vmProc34660 : Proc Arg := ⟨1, source34660, (.ref 4), 48⟩
theorem checked34660 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native34660 (.ldr 4) =
      (vm calls (.ref 4) source34660 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native34660 (.ldr 4)
    source34660 (.ref 4) rfl rfl
#print axioms checked34660

def native34776 : List (Row Load) := [.pair .bit_or (.ldr 2) (.ldr 3), .pair .bit_or (.ldr 1) (.ldr 4), .pair .bit_and (.ldr 0) (.wide 4109 [⟨1, 8⟩]), .pair .eq (.ldr 6) (.wide 4109 [⟨1, 8⟩]), .pair .eq (.ldr 5) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.wide 0 []), .sel (.ldr 7) (.ldr 9) (.wide 0 [])]
def source34776 : List (Row Arg) := [.pair .bit_or (.ref 2) (.ref 3), .pair .bit_or (.ref 1) (.ref 4), .pair .bit_and (.ref 0) (.imm 528397), .pair .eq (.ref 6) (.imm 528397), .pair .eq (.ref 5) (.imm 0), .sel (.ref 8) (.imm 1) (.imm 0), .sel (.ref 7) (.ref 9) (.imm 0)]
def machineProc34776 : Proc Load := ⟨4, native34776, (.ldr 10), 96⟩
def vmProc34776 : Proc Arg := ⟨4, source34776, (.ref 10), 96⟩
theorem checked34776 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native34776 (.ldr 10) =
      (vm calls (.ref 10) source34776 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native34776 (.ldr 10)
    source34776 (.ref 10) rfl rfl
#print axioms checked34776

def native34960 : List (Row Load) := [.pair .ge (.ldr 2) (.wide 1 []), .pair .le (.ldr 2) (.wide 512 []), .sel (.ldr 3) (.ldr 4) (.wide 0 []), .pair .ge (.ldr 2) (.wide 1 []), .pair .le (.ldr 2) (.wide 1024 []), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .eq (.ldr 0) (.wide 4 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 0) (.wide 2 []), .sel (.ldr 5) (.wide 200 []) (.wide 400 []), .pair .eq (.ldr 0) (.wide 5 []), .sel (.ldr 8) (.wide 200 []) (.wide 400 []), .pair .eq (.ldr 0) (.wide 3 []), .sel (.ldr 16) (.wide 200 []) (.wide 400 []), .sel (.ldr 14) (.ldr 15) (.ldr 17), .sel (.ldr 12) (.ldr 13) (.ldr 18), .sel (.ldr 11) (.wide 401 []) (.ldr 19), .sel (.ldr 10) (.wide 200 []) (.ldr 20), .sel (.ldr 9) (.wide 403 []) (.ldr 21)]
def source34960 : List (Row Arg) := [.pair .ge (.ref 2) (.imm 1), .pair .le (.ref 2) (.imm 512), .sel (.ref 3) (.ref 4) (.imm 0), .pair .ge (.ref 2) (.imm 1), .pair .le (.ref 2) (.imm 1024), .sel (.ref 6) (.ref 7) (.imm 0), .pair .eq (.ref 0) (.imm 4), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 0) (.imm 2), .sel (.ref 5) (.imm 200) (.imm 400), .pair .eq (.ref 0) (.imm 5), .sel (.ref 8) (.imm 200) (.imm 400), .pair .eq (.ref 0) (.imm 3), .sel (.ref 16) (.imm 200) (.imm 400), .sel (.ref 14) (.ref 15) (.ref 17), .sel (.ref 12) (.ref 13) (.ref 18), .sel (.ref 11) (.imm 401) (.ref 19), .sel (.ref 10) (.imm 200) (.ref 20), .sel (.ref 9) (.imm 403) (.ref 21)]
def machineProc34960 : Proc Load := ⟨3, native34960, (.ldr 22), 192⟩
def vmProc34960 : Proc Arg := ⟨3, source34960, (.ref 22), 192⟩
theorem checked34960 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native34960 (.ldr 22) =
      (vm calls (.ref 22) source34960 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native34960 (.ldr 22)
    source34960 (.ref 22) rfl rfl
#print axioms checked34960

def native35436 : List (Row Load) := [.pair .gt (.ldr 0) (.ldr 1), .sel (.ldr 2) (.ldr 0) (.ldr 1), .pair .ge (.ldr 3) (.wide 0 []), .pair .lt (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 3) (.wide 1 []), .sel (.ldr 5) (.ldr 6) (.wide 0 []), .sel (.ldr 4) (.ldr 7) (.wide 0 [])]
def source35436 : List (Row Arg) := [.pair .gt (.ref 0) (.ref 1), .sel (.ref 2) (.ref 0) (.ref 1), .pair .ge (.ref 3) (.imm 0), .pair .lt (.ref 3) (.imm 4294967295), .pair .wadd (.ref 3) (.imm 1), .sel (.ref 5) (.ref 6) (.imm 0), .sel (.ref 4) (.ref 7) (.imm 0)]
def machineProc35436 : Proc Load := ⟨2, native35436, (.ldr 8), 80⟩
def vmProc35436 : Proc Arg := ⟨2, source35436, (.ref 8), 80⟩
theorem checked35436 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native35436 (.ldr 8) =
      (vm calls (.ref 8) source35436 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native35436 (.ldr 8)
    source35436 (.ref 8) rfl rfl
#print axioms checked35436

def native35620 : List (Row Load) := [.pair .lt (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .gt (.ldr 1) (.wide 7 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .shl (.wide 1 []) (.ldr 1), .pair .bit_xor (.wide 255 []) (.ldr 7), .pair .bit_and (.ldr 6) (.ldr 8), .sel (.ldr 4) (.ldr 5) (.ldr 9), .sel (.ldr 2) (.ldr 3) (.ldr 10)]
def source35620 : List (Row Arg) := [.pair .lt (.ref 1) (.imm 0), .pair .bit_and (.ref 0) (.imm 255), .pair .gt (.ref 1) (.imm 7), .pair .bit_and (.ref 0) (.imm 255), .pair .bit_and (.ref 0) (.imm 255), .pair .shl (.imm 1) (.ref 1), .pair .bit_xor (.imm 255) (.ref 7), .pair .bit_and (.ref 6) (.ref 8), .sel (.ref 4) (.ref 5) (.ref 9), .sel (.ref 2) (.ref 3) (.ref 10)]
def machineProc35620 : Proc Load := ⟨2, native35620, (.ldr 11), 112⟩
def vmProc35620 : Proc Arg := ⟨2, source35620, (.ref 11), 112⟩
theorem checked35620 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native35620 (.ldr 11) =
      (vm calls (.ref 11) source35620 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native35620 (.ldr 11)
    source35620 (.ref 11) rfl rfl
#print axioms checked35620

def native35836 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 32768 []), .pair .le (.ldr 1) (.wide 1232 []), .sel (.ldr 3) (.wide 1 []) (.wide 0 []), .pair .eq (.ldr 0) (.wide 34560 []), .pair .ge (.ldr 1) (.wide 16 []), .sel (.ldr 6) (.wide 2 []) (.wide 0 []), .sel (.ldr 5) (.ldr 7) (.wide 0 []), .sel (.ldr 2) (.ldr 4) (.ldr 8)]
def source35836 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 32768), .pair .le (.ref 1) (.imm 1232), .sel (.ref 3) (.imm 1) (.imm 0), .pair .eq (.ref 0) (.imm 34560), .pair .ge (.ref 1) (.imm 16), .sel (.ref 6) (.imm 2) (.imm 0), .sel (.ref 5) (.ref 7) (.imm 0), .sel (.ref 2) (.ref 4) (.ref 8)]
def machineProc35836 : Proc Load := ⟨2, native35836, (.ldr 9), 96⟩
def vmProc35836 : Proc Arg := ⟨2, source35836, (.ref 9), 96⟩
theorem checked35836 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native35836 (.ldr 9) =
      (vm calls (.ref 9) source35836 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native35836 (.ldr 9)
    source35836 (.ref 9) rfl rfl
#print axioms checked35836

def native36044 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 1) (.wide 15 []), .pair .eq (.ldr 2) (.wide 15 []), .pair .eq (.ldr 2) (.wide 7 []), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 7) (.wide 65535 []), .pair .eq (.ldr 6) (.ldr 8), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 4) (.ldr 10) (.wide 0 []), .sel (.ldr 3) (.wide 2 []) (.ldr 11)]
def source36044 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 1) (.imm 15), .pair .eq (.ref 2) (.imm 15), .pair .eq (.ref 2) (.imm 7), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 5) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 7) (.imm 65535), .pair .eq (.ref 6) (.ref 8), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 4) (.ref 10) (.imm 0), .sel (.ref 3) (.imm 2) (.ref 11)]
def machineProc36044 : Proc Load := ⟨1, native36044, (.ldr 12), 112⟩
def vmProc36044 : Proc Arg := ⟨1, source36044, (.ref 12), 112⟩
theorem checked36044 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native36044 (.ldr 12) =
      (vm calls (.ref 12) source36044 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native36044 (.ldr 12)
    source36044 (.ref 12) rfl rfl
#print axioms checked36044

def native36300 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 3 []), .pair .eq (.ldr 1) (.wide 3 []), .pair .ushr (.ldr 0) (.wide 2 []), .pair .bit_and (.ldr 3) (.wide 7 []), .pair .ushr (.ldr 0) (.wide 7 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .eq (.ldr 6) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 53 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 54 []), .pair .bit_and (.ldr 10) (.wide 1 []), .pair .bit_and (.ldr 9) (.ldr 11), .pair .eq (.ldr 12) (.wide 1 []), .sel (.ldr 13) (.wide 1 []) (.wide 0 []), .sel (.ldr 7) (.ldr 14) (.wide 1 []), .pair .eq (.ldr 11) (.wide 0 []), .pair .eq (.ldr 9) (.wide 1 []), .sel (.ldr 17) (.wide 1 []) (.wide 0 []), .sel (.ldr 16) (.ldr 18) (.wide 1 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 4) (.wide 0 []), .pair .eq (.ldr 4) (.wide 2 []), .sel (.ldr 22) (.ldr 12) (.wide 0 []), .sel (.ldr 21) (.ldr 12) (.ldr 23), .sel (.ldr 20) (.wide 1 []) (.ldr 24), .pair .eq (.ldr 15) (.wide 1 []), .pair .eq (.ldr 19) (.wide 1 []), .sel (.ldr 27) (.ldr 25) (.wide 0 []), .sel (.ldr 26) (.ldr 28) (.wide 0 []), .pair .eq (.ldr 0) (.wide 0 []), .sel (.ldr 30) (.wide 1 []) (.wide 0 []), .sel (.ldr 2) (.ldr 29) (.ldr 31)]
def source36300 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 3), .pair .eq (.ref 1) (.imm 3), .pair .ushr (.ref 0) (.imm 2), .pair .bit_and (.ref 3) (.imm 7), .pair .ushr (.ref 0) (.imm 7), .pair .bit_and (.ref 5) (.imm 1), .pair .eq (.ref 6) (.imm 0), .pair .ushr (.ref 0) (.imm 53), .pair .bit_and (.ref 8) (.imm 1), .pair .ushr (.ref 0) (.imm 54), .pair .bit_and (.ref 10) (.imm 1), .pair .bit_and (.ref 9) (.ref 11), .pair .eq (.ref 12) (.imm 1), .sel (.ref 13) (.imm 1) (.imm 0), .sel (.ref 7) (.ref 14) (.imm 1), .pair .eq (.ref 11) (.imm 0), .pair .eq (.ref 9) (.imm 1), .sel (.ref 17) (.imm 1) (.imm 0), .sel (.ref 16) (.ref 18) (.imm 1), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 4) (.imm 0), .pair .eq (.ref 4) (.imm 2), .sel (.ref 22) (.ref 12) (.imm 0), .sel (.ref 21) (.ref 12) (.ref 23), .sel (.ref 20) (.imm 1) (.ref 24), .pair .eq (.ref 15) (.imm 1), .pair .eq (.ref 19) (.imm 1), .sel (.ref 27) (.ref 25) (.imm 0), .sel (.ref 26) (.ref 28) (.imm 0), .pair .eq (.ref 0) (.imm 0), .sel (.ref 30) (.imm 1) (.imm 0), .sel (.ref 2) (.ref 29) (.ref 31)]
def machineProc36300 : Proc Load := ⟨1, native36300, (.ldr 32), 272⟩
def vmProc36300 : Proc Arg := ⟨1, source36300, (.ref 32), 272⟩
theorem checked36300 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native36300 (.ldr 32) =
      (vm calls (.ref 32) source36300 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native36300 (.ldr 32)
    source36300 (.ref 32) rfl rfl
#print axioms checked36300

def native36972 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 8 []), .sel (.ldr 1) (.wide 28515 [⟨1, 29806⟩, ⟨2, 28261⟩, ⟨3, 11636⟩]) (.wide 25964 [⟨1, 26478⟩, ⟨2, 26740⟩]), .pair .bit_and (.ldr 0) (.wide 7 []), .pair .shl (.ldr 3) (.wide 3 []), .pair .ushr (.ldr 2) (.ldr 4), .pair .bit_and (.ldr 5) (.wide 255 [])]
def source36972 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 8), .sel (.ref 1) (.imm 3275364211029340003) (.imm 114849160783212), .pair .bit_and (.ref 0) (.imm 7), .pair .shl (.ref 3) (.imm 3), .pair .ushr (.ref 2) (.ref 4), .pair .bit_and (.ref 5) (.imm 255)]
def machineProc36972 : Proc Load := ⟨1, native36972, (.ldr 6), 64⟩
def vmProc36972 : Proc Arg := ⟨1, source36972, (.ref 6), 64⟩
theorem checked36972 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native36972 (.ldr 6) =
      (vm calls (.ref 6) source36972 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native36972 (.ldr 6)
    source36972 (.ref 6) rfl rfl
#print axioms checked36972

def native37128 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 28 []), .pair .bit_and (.ldr 1) (.wide 1 [])]
def source37128 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 28), .pair .bit_and (.ref 1) (.imm 1)]
def machineProc37128 : Proc Load := ⟨1, native37128, (.ldr 2), 32⟩
def vmProc37128 : Proc Arg := ⟨1, source37128, (.ref 2), 32⟩
theorem checked37128 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native37128 (.ldr 2) =
      (vm calls (.ref 2) source37128 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native37128 (.ldr 2)
    source37128 (.ref 2) rfl rfl
#print axioms checked37128

def native37188 : List (Row Load) := [.pair .ushr (.ldr 2) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 1 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 2 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .eq (.ldr 1) (.wide 80 []), .pair .eq (.ldr 1) (.wide 443 []), .sel (.ldr 10) (.wide 1 []) (.ldr 11), .pair .eq (.ldr 9) (.wide 1 []), .pair .gt (.ldr 3) (.wide 0 []), .sel (.ldr 13) (.ldr 14) (.wide 1 []), .sel (.ldr 15) (.wide 1 []) (.wide 2 []), .pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 19) (.wide 1 []) (.ldr 16), .sel (.ldr 12) (.ldr 20) (.wide 0 []), .sel (.ldr 18) (.wide 0 []) (.ldr 21), .sel (.ldr 17) (.wide 1 []) (.ldr 22)]
def source37188 : List (Row Arg) := [.pair .ushr (.ref 2) (.imm 0), .pair .bit_and (.ref 4) (.imm 1), .pair .ushr (.ref 2) (.imm 1), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 2) (.imm 2), .pair .bit_and (.ref 8) (.imm 1), .pair .eq (.ref 1) (.imm 80), .pair .eq (.ref 1) (.imm 443), .sel (.ref 10) (.imm 1) (.ref 11), .pair .eq (.ref 9) (.imm 1), .pair .gt (.ref 3) (.imm 0), .sel (.ref 13) (.ref 14) (.imm 1), .sel (.ref 15) (.imm 1) (.imm 2), .pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 5) (.imm 1), .pair .eq (.ref 7) (.imm 1), .sel (.ref 19) (.imm 1) (.ref 16), .sel (.ref 12) (.ref 20) (.imm 0), .sel (.ref 18) (.imm 0) (.ref 21), .sel (.ref 17) (.imm 1) (.ref 22)]
def machineProc37188 : Proc Load := ⟨4, native37188, (.ldr 23), 208⟩
def vmProc37188 : Proc Arg := ⟨4, source37188, (.ref 23), 208⟩
theorem checked37188 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native37188 (.ldr 23) =
      (vm calls (.ref 23) source37188 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native37188 (.ldr 23)
    source37188 (.ref 23) rfl rfl
#print axioms checked37188

def native37632 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 3) (.wide 24 []), .pair .ushr (.ldr 3) (.wide 16 []), .pair .eq (.ldr 5) (.wide 43518 []), .pair .eq (.ldr 3) (.wide 43518 [⟨1, 43518⟩]), .pair .eq (.ldr 2) (.wide 6 []), .sel (.ldr 7) (.ldr 8) (.wide 0 []), .pair .eq (.ldr 4) (.wide 0 []), .pair .eq (.ldr 4) (.wide 127 []), .pair .ge (.ldr 4) (.wide 224 []), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 3) (.ldr 13), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 6) (.ldr 15) (.wide 1 []), .sel (.ldr 14) (.wide 0 []) (.ldr 16), .sel (.ldr 12) (.wide 0 []) (.ldr 17), .sel (.ldr 11) (.wide 0 []) (.ldr 18), .sel (.ldr 10) (.wide 0 []) (.ldr 19)]
def source37632 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .ushr (.ref 3) (.imm 24), .pair .ushr (.ref 3) (.imm 16), .pair .eq (.ref 5) (.imm 43518), .pair .eq (.ref 3) (.imm 2852039166), .pair .eq (.ref 2) (.imm 6), .sel (.ref 7) (.ref 8) (.imm 0), .pair .eq (.ref 4) (.imm 0), .pair .eq (.ref 4) (.imm 127), .pair .ge (.ref 4) (.imm 224), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .eq (.ref 3) (.ref 13), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 6) (.ref 15) (.imm 1), .sel (.ref 14) (.imm 0) (.ref 16), .sel (.ref 12) (.imm 0) (.ref 17), .sel (.ref 11) (.imm 0) (.ref 18), .sel (.ref 10) (.imm 0) (.ref 19)]
def machineProc37632 : Proc Load := ⟨3, native37632, (.ldr 20), 176⟩
def vmProc37632 : Proc Arg := ⟨3, source37632, (.ref 20), 176⟩
theorem checked37632 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native37632 (.ldr 20) =
      (vm calls (.ref 20) source37632 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native37632 (.ldr 20)
    source37632 (.ref 20) rfl rfl
#print axioms checked37632

def native38052 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 8) (.wide 65535 []), .pair .gt (.ldr 9) (.wide 0 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 10) (.wide 1 []) (.ldr 11), .pair .eq (.ldr 5) (.wide 1 []), .sel (.ldr 13) (.wide 2 []) (.ldr 5), .pair .bit_or (.ldr 5) (.wide 768 []), .pair .bit_or (.ldr 5) (.wide 1792 []), .sel (.ldr 12) (.ldr 15) (.ldr 16), .sel (.ldr 13) (.wide 1793 []) (.ldr 17), .pair .bit_or (.ldr 14) (.wide 768 []), .sel (.ldr 12) (.ldr 19) (.ldr 14), .pair .eq (.ldr 1) (.wide 0 []), .call 54276 [(.ldr 14), (.ldr 7), (.ldr 9), (.ldr 3)], .sel (.ldr 21) (.ldr 22) (.ldr 20), .pair .eq (.ldr 1) (.wide 2 []), .pair .eq (.ldr 2) (.wide 3 []), .sel (.ldr 25) (.ldr 23) (.wide 1 []), .pair .eq (.ldr 2) (.wide 0 []), .pair .bit_or (.ldr 5) (.wide 1792 []), .sel (.ldr 27) (.ldr 28) (.ldr 23), .sel (.ldr 13) (.ldr 26) (.ldr 29), .sel (.ldr 24) (.ldr 18) (.ldr 30)]
def source38052 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 8) (.imm 65535), .pair .gt (.ref 9) (.imm 0), .pair .eq (.ref 7) (.imm 1), .sel (.ref 10) (.imm 1) (.ref 11), .pair .eq (.ref 5) (.imm 1), .sel (.ref 13) (.imm 2) (.ref 5), .pair .bit_or (.ref 5) (.imm 768), .pair .bit_or (.ref 5) (.imm 1792), .sel (.ref 12) (.ref 15) (.ref 16), .sel (.ref 13) (.imm 1793) (.ref 17), .pair .bit_or (.ref 14) (.imm 768), .sel (.ref 12) (.ref 19) (.ref 14), .pair .eq (.ref 1) (.imm 0), .call 54276 [(.ref 14), (.ref 7), (.ref 9), (.ref 3)], .sel (.ref 21) (.ref 22) (.ref 20), .pair .eq (.ref 1) (.imm 2), .pair .eq (.ref 2) (.imm 3), .sel (.ref 25) (.ref 23) (.imm 1), .pair .eq (.ref 2) (.imm 0), .pair .bit_or (.ref 5) (.imm 1792), .sel (.ref 27) (.ref 28) (.ref 23), .sel (.ref 13) (.ref 26) (.ref 29), .sel (.ref 24) (.ref 18) (.ref 30)]
def machineProc38052 : Proc Load := ⟨4, native38052, (.ldr 31), 272⟩
def vmProc38052 : Proc Arg := ⟨4, source38052, (.ref 31), 272⟩
theorem checked38052 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native38052 (.ldr 31) =
      (vm calls (.ref 31) source38052 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native38052 (.ldr 31)
    source38052 (.ref 31) rfl rfl
#print axioms checked38052

def native38660 : List (Row Load) := [.pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 0) (.ldr 4), .pair .bit_and (.ldr 0) (.ldr 2), .pair .bit_and (.ldr 1) (.ldr 2), .pair .eq (.ldr 6) (.ldr 7), .pair .eq (.ldr 5) (.wide 0 []), .pair .eq (.ldr 5) (.ldr 4), .sel (.ldr 10) (.wide 0 []) (.wide 1 []), .sel (.ldr 9) (.wide 0 []) (.ldr 11), .sel (.ldr 8) (.ldr 12) (.wide 0 [])]
def source38660 : List (Row Arg) := [.pair .bit_and (.ref 2) (.imm 4294967295), .pair .bit_xor (.ref 3) (.imm 4294967295), .pair .bit_and (.ref 0) (.ref 4), .pair .bit_and (.ref 0) (.ref 2), .pair .bit_and (.ref 1) (.ref 2), .pair .eq (.ref 6) (.ref 7), .pair .eq (.ref 5) (.imm 0), .pair .eq (.ref 5) (.ref 4), .sel (.ref 10) (.imm 0) (.imm 1), .sel (.ref 9) (.imm 0) (.ref 11), .sel (.ref 8) (.ref 12) (.imm 0)]
def machineProc38660 : Proc Load := ⟨3, native38660, (.ldr 13), 128⟩
def vmProc38660 : Proc Arg := ⟨3, source38660, (.ref 13), 128⟩
theorem checked38660 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native38660 (.ldr 13) =
      (vm calls (.ref 13) source38660 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native38660 (.ldr 13)
    source38660 (.ref 13) rfl rfl
#print axioms checked38660

def native38916 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .call 42264 [(.ldr 1)], .pair .wadd (.ldr 4) (.ldr 5), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .call 27268 [(.ldr 3)], .pair .wadd (.ldr 7) (.ldr 8), .pair .wadd (.ldr 6) (.ldr 9), .pair .bit_and (.ldr 10) (.wide 65535 [⟨1, 65535⟩])]
def source38916 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .call 42264 [(.ref 1)], .pair .wadd (.ref 4) (.ref 5), .pair .bit_and (.ref 2) (.imm 4294967295), .call 27268 [(.ref 3)], .pair .wadd (.ref 7) (.ref 8), .pair .wadd (.ref 6) (.ref 9), .pair .bit_and (.ref 10) (.imm 4294967295)]
def machineProc38916 : Proc Load := ⟨4, native38916, (.ldr 11), 112⟩
def vmProc38916 : Proc Arg := ⟨4, source38916, (.ref 11), 112⟩
theorem checked38916 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native38916 (.ldr 11) =
      (vm calls (.ref 11) source38916 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native38916 (.ldr 11)
    source38916 (.ref 11) rfl rfl
#print axioms checked38916

def native39096 : List (Row Load) := [.pair .wsub (.ldr 0) (.ldr 1), .pair .eq (.ldr 3) (.wide 1 []), .pair .gt (.ldr 2) (.wide 0 []), .pair .ge (.ldr 4) (.ldr 2), .sel (.ldr 7) (.wide 1 []) (.wide 0 []), .sel (.ldr 6) (.ldr 8) (.wide 0 []), .sel (.ldr 5) (.ldr 9) (.wide 0 [])]
def source39096 : List (Row Arg) := [.pair .wsub (.ref 0) (.ref 1), .pair .eq (.ref 3) (.imm 1), .pair .gt (.ref 2) (.imm 0), .pair .ge (.ref 4) (.ref 2), .sel (.ref 7) (.imm 1) (.imm 0), .sel (.ref 6) (.ref 8) (.imm 0), .sel (.ref 5) (.ref 9) (.imm 0)]
def machineProc39096 : Proc Load := ⟨4, native39096, (.ldr 10), 96⟩
def vmProc39096 : Proc Arg := ⟨4, source39096, (.ref 10), 96⟩
theorem checked39096 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native39096 (.ldr 10) =
      (vm calls (.ref 10) source39096 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native39096 (.ldr 10)
    source39096 (.ref 10) rfl rfl
#print axioms checked39096

def native39284 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65023⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 2) (.wide 57 []), .pair .bit_or (.ldr 1) (.ldr 3)]
def source39284 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 18302628885633695743), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 2) (.imm 57), .pair .bit_or (.ref 1) (.ref 3)]
def machineProc39284 : Proc Load := ⟨1, native39284, (.ldr 4), 48⟩
def vmProc39284 : Proc Arg := ⟨1, source39284, (.ref 4), 48⟩
theorem checked39284 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native39284 (.ldr 4) =
      (vm calls (.ref 4) source39284 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native39284 (.ldr 4)
    source39284 (.ref 4) rfl rfl
#print axioms checked39284

def native39388 : List (Row Load) := [.call 27404 [(.ldr 0), (.wide 65 []), (.wide 90 [])], .pair .eq (.ldr 1) (.wide 1 []), .pair .bit_or (.ldr 0) (.wide 32 []), .sel (.ldr 2) (.ldr 3) (.ldr 0)]
def source39388 : List (Row Arg) := [.call 27404 [(.ref 0), (.imm 65), (.imm 90)], .pair .eq (.ref 1) (.imm 1), .pair .bit_or (.ref 0) (.imm 32), .sel (.ref 2) (.ref 3) (.ref 0)]
def machineProc39388 : Proc Load := ⟨1, native39388, (.ldr 4), 48⟩
def vmProc39388 : Proc Arg := ⟨1, source39388, (.ref 4), 48⟩
theorem checked39388 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native39388 (.ldr 4) =
      (vm calls (.ref 4) source39388 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native39388 (.ldr 4)
    source39388 (.ref 4) rfl rfl
#print axioms checked39388

def native39500 : List (Row Load) := [.call 55920 [(.ldr 0)], .pair .bit_and (.ldr 3) (.wide 1 []), .pair .eq (.ldr 1) (.wide 39 []), .pair .eq (.ldr 1) (.wide 57 []), .sel (.ldr 7) (.wide 7 []) (.ldr 1), .sel (.ldr 6) (.wide 8 []) (.ldr 8), .call 56144 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .call 56144 [(.wide 204 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .call 56144 [(.wide 400 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .call 56144 [(.wide 401 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .call 56144 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .pair .eq (.ldr 4) (.wide 6 []), .call 61236 [(.wide 204 []), (.wide 19 []), (.wide 0 []), (.ldr 11)], .pair .ne (.ldr 4) (.wide 3 []), .call 61236 [(.wide 405 []), (.wide 20 []), (.wide 1 []), (.ldr 14)], .pair .lt (.ldr 9) (.wide 1 []), .call 61236 [(.wide 400 []), (.wide 24 []), (.wide 1 []), (.ldr 12)], .pair .gt (.ldr 9) (.wide 31 []), .call 61236 [(.wide 400 []), (.wide 24 []), (.wide 1 []), (.ldr 12)], .pair .eq (.ldr 9) (.wide 2 []), .call 61236 [(.wide 202 []), (.wide 21 []), (.wide 0 []), (.ldr 11)], .pair .le (.ldr 9) (.wide 5 []), .call 61236 [(.wide 200 []), (.wide 21 []), (.wide 1 []), (.ldr 10)], .pair .ge (.ldr 9) (.wide 27 []), .call 61236 [(.wide 200 []), (.wide 21 []), (.wide 1 []), (.ldr 10)], .pair .eq (.ldr 2) (.wide 1 []), .call 61236 [(.wide 200 []), (.wide 22 []), (.wide 1 []), (.ldr 10)], .call 61236 [(.wide 401 []), (.wide 23 []), (.wide 1 []), (.ldr 13)], .sel (.ldr 29) (.ldr 30) (.ldr 31), .sel (.ldr 27) (.ldr 28) (.ldr 32), .sel (.ldr 25) (.ldr 26) (.ldr 33), .sel (.ldr 23) (.ldr 24) (.ldr 34), .sel (.ldr 21) (.ldr 22) (.ldr 35), .sel (.ldr 19) (.ldr 20) (.ldr 36), .sel (.ldr 17) (.ldr 18) (.ldr 37), .sel (.ldr 15) (.ldr 16) (.ldr 38)]
def source39500 : List (Row Arg) := [.call 55920 [(.ref 0)], .pair .bit_and (.ref 3) (.imm 1), .pair .eq (.ref 1) (.imm 39), .pair .eq (.ref 1) (.imm 57), .sel (.ref 7) (.imm 7) (.ref 1), .sel (.ref 6) (.imm 8) (.ref 8), .call 56144 [(.imm 200), (.imm 1), (.imm 1), (.ref 5)], .call 56144 [(.imm 204), (.imm 1), (.imm 1), (.ref 5)], .call 56144 [(.imm 400), (.imm 1), (.imm 1), (.ref 5)], .call 56144 [(.imm 401), (.imm 1), (.imm 1), (.ref 5)], .call 56144 [(.imm 405), (.imm 1), (.imm 1), (.ref 5)], .pair .eq (.ref 4) (.imm 6), .call 61236 [(.imm 204), (.imm 19), (.imm 0), (.ref 11)], .pair .ne (.ref 4) (.imm 3), .call 61236 [(.imm 405), (.imm 20), (.imm 1), (.ref 14)], .pair .lt (.ref 9) (.imm 1), .call 61236 [(.imm 400), (.imm 24), (.imm 1), (.ref 12)], .pair .gt (.ref 9) (.imm 31), .call 61236 [(.imm 400), (.imm 24), (.imm 1), (.ref 12)], .pair .eq (.ref 9) (.imm 2), .call 61236 [(.imm 202), (.imm 21), (.imm 0), (.ref 11)], .pair .le (.ref 9) (.imm 5), .call 61236 [(.imm 200), (.imm 21), (.imm 1), (.ref 10)], .pair .ge (.ref 9) (.imm 27), .call 61236 [(.imm 200), (.imm 21), (.imm 1), (.ref 10)], .pair .eq (.ref 2) (.imm 1), .call 61236 [(.imm 200), (.imm 22), (.imm 1), (.ref 10)], .call 61236 [(.imm 401), (.imm 23), (.imm 1), (.ref 13)], .sel (.ref 29) (.ref 30) (.ref 31), .sel (.ref 27) (.ref 28) (.ref 32), .sel (.ref 25) (.ref 26) (.ref 33), .sel (.ref 23) (.ref 24) (.ref 34), .sel (.ref 21) (.ref 22) (.ref 35), .sel (.ref 19) (.ref 20) (.ref 36), .sel (.ref 17) (.ref 18) (.ref 37), .sel (.ref 15) (.ref 16) (.ref 38)]
def machineProc39500 : Proc Load := ⟨4, native39500, (.ldr 39), 336⟩
def vmProc39500 : Proc Arg := ⟨4, source39500, (.ref 39), 336⟩
theorem checked39500 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 336 native39500 (.ldr 39) =
      (vm calls (.ref 39) source39500 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 336 native39500 (.ldr 39)
    source39500 (.ref 39) rfl rfl
#print axioms checked39500

def native40404 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 1 []), .pair .le (.ldr 0) (.wide 8 []), .sel (.ldr 4) (.ldr 5) (.wide 0 []), .pair .wsub (.ldr 0) (.wide 1 []), .pair .ushr (.ldr 2) (.ldr 7), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .eq (.ldr 9) (.wide 1 []), .sel (.ldr 6) (.ldr 10) (.wide 0 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 12) (.ldr 13) (.wide 0 []), .pair .eq (.ldr 1) (.wide 3 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 18) (.wide 200 []) (.wide 401 []), .sel (.ldr 17) (.ldr 19) (.wide 405 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 21) (.wide 200 []) (.wide 401 []), .sel (.ldr 14) (.wide 200 []) (.ldr 22), .sel (.ldr 16) (.ldr 20) (.ldr 23), .sel (.ldr 11) (.ldr 24) (.wide 404 []), .sel (.ldr 15) (.wide 403 []) (.ldr 25)]
def source40404 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 1), .pair .le (.ref 0) (.imm 8), .sel (.ref 4) (.ref 5) (.imm 0), .pair .wsub (.ref 0) (.imm 1), .pair .ushr (.ref 2) (.ref 7), .pair .bit_and (.ref 8) (.imm 1), .pair .eq (.ref 9) (.imm 1), .sel (.ref 6) (.ref 10) (.imm 0), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 1), .sel (.ref 12) (.ref 13) (.imm 0), .pair .eq (.ref 1) (.imm 3), .pair .eq (.ref 0) (.imm 3), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 3) (.imm 1), .sel (.ref 18) (.imm 200) (.imm 401), .sel (.ref 17) (.ref 19) (.imm 405), .pair .eq (.ref 3) (.imm 1), .sel (.ref 21) (.imm 200) (.imm 401), .sel (.ref 14) (.imm 200) (.ref 22), .sel (.ref 16) (.ref 20) (.ref 23), .sel (.ref 11) (.ref 24) (.imm 404), .sel (.ref 15) (.imm 403) (.ref 25)]
def machineProc40404 : Proc Load := ⟨4, native40404, (.ldr 26), 224⟩
def vmProc40404 : Proc Arg := ⟨4, source40404, (.ref 26), 224⟩
theorem checked40404 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native40404 (.ldr 26) =
      (vm calls (.ref 26) source40404 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native40404 (.ldr 26)
    source40404 (.ref 26) rfl rfl
#print axioms checked40404

def native40932 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 24 []), .pair .bit_and (.ldr 5) (.wide 255 []), .pair .eq (.ldr 4) (.wide 43518 []), .pair .eq (.ldr 6) (.wide 127 []), .pair .eq (.ldr 6) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.ldr 9), .sel (.ldr 10) (.wide 0 []) (.ldr 2), .sel (.ldr 7) (.wide 0 []) (.ldr 11), .pair .eq (.ldr 1) (.wide 0 []), .sel (.ldr 13) (.wide 1 []) (.ldr 12)]
def source40932 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 3) (.imm 65535), .pair .ushr (.ref 0) (.imm 24), .pair .bit_and (.ref 5) (.imm 255), .pair .eq (.ref 4) (.imm 43518), .pair .eq (.ref 6) (.imm 127), .pair .eq (.ref 6) (.imm 0), .sel (.ref 8) (.imm 1) (.ref 9), .sel (.ref 10) (.imm 0) (.ref 2), .sel (.ref 7) (.imm 0) (.ref 11), .pair .eq (.ref 1) (.imm 0), .sel (.ref 13) (.imm 1) (.ref 12)]
def machineProc40932 : Proc Load := ⟨3, native40932, (.ldr 14), 128⟩
def vmProc40932 : Proc Arg := ⟨3, source40932, (.ref 14), 128⟩
theorem checked40932 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native40932 (.ldr 14) =
      (vm calls (.ref 14) source40932 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native40932 (.ldr 14)
    source40932 (.ref 14) rfl rfl
#print axioms checked40932

def native41208 : List (Row Load) := [.pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 7 []), .sel (.ldr 3) (.ldr 4) (.wide 0 []), .pair .ushr (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 5) (.ldr 8) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 10) (.wide 1 []) (.wide 0 []), .sel (.ldr 9) (.ldr 11) (.wide 0 [])]
def source41208 : List (Row Arg) := [.pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 7), .sel (.ref 3) (.ref 4) (.imm 0), .pair .ushr (.ref 0) (.ref 1), .pair .bit_and (.ref 6) (.imm 1), .pair .eq (.ref 7) (.imm 1), .sel (.ref 5) (.ref 8) (.imm 0), .pair .eq (.ref 2) (.imm 1), .sel (.ref 10) (.imm 1) (.imm 0), .sel (.ref 9) (.ref 11) (.imm 0)]
def machineProc41208 : Proc Load := ⟨3, native41208, (.ldr 12), 112⟩
def vmProc41208 : Proc Arg := ⟨3, source41208, (.ref 12), 112⟩
theorem checked41208 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native41208 (.ldr 12) =
      (vm calls (.ref 12) source41208 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native41208 (.ldr 12)
    source41208 (.ref 12) rfl rfl
#print axioms checked41208

def native41452 : List (Row Load) := [.pair .lt (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .gt (.ldr 1) (.wide 7 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .shl (.wide 1 []) (.ldr 1), .pair .bit_or (.ldr 6) (.ldr 7), .sel (.ldr 4) (.ldr 5) (.ldr 8), .sel (.ldr 2) (.ldr 3) (.ldr 9)]
def source41452 : List (Row Arg) := [.pair .lt (.ref 1) (.imm 0), .pair .bit_and (.ref 0) (.imm 255), .pair .gt (.ref 1) (.imm 7), .pair .bit_and (.ref 0) (.imm 255), .pair .bit_and (.ref 0) (.imm 255), .pair .shl (.imm 1) (.ref 1), .pair .bit_or (.ref 6) (.ref 7), .sel (.ref 4) (.ref 5) (.ref 8), .sel (.ref 2) (.ref 3) (.ref 9)]
def machineProc41452 : Proc Load := ⟨2, native41452, (.ldr 10), 96⟩
def vmProc41452 : Proc Arg := ⟨2, source41452, (.ref 10), 96⟩
theorem checked41452 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native41452 (.ldr 10) =
      (vm calls (.ref 10) source41452 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native41452 (.ldr 10)
    source41452 (.ref 10) rfl rfl
#print axioms checked41452

def native41652 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 0) (.wide 90 []), .sel (.ldr 2) (.wide 2 []) (.wide 3 []), .sel (.ldr 1) (.wide 1 []) (.ldr 3)]
def source41652 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 0) (.imm 90), .sel (.ref 2) (.imm 2) (.imm 3), .sel (.ref 1) (.imm 1) (.ref 3)]
def machineProc41652 : Proc Load := ⟨1, native41652, (.ldr 4), 48⟩
def vmProc41652 : Proc Arg := ⟨1, source41652, (.ref 4), 48⟩
theorem checked41652 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native41652 (.ldr 4) =
      (vm calls (.ref 4) source41652 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native41652 (.ldr 4)
    source41652 (.ref 4) rfl rfl
#print axioms checked41652

def native41768 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 4 []), .sel (.ldr 4) (.wide 3 []) (.wide 7 []), .pair .le (.ldr 2) (.wide 0 []), .pair .le (.ldr 1) (.wide 0 []), .pair .gt (.ldr 1) (.ldr 2), .pair .lt (.ldr 0) (.ldr 3), .pair .wsub (.ldr 2) (.ldr 1), .pair .gt (.ldr 0) (.ldr 10), .pair .bit_and (.ldr 0) (.ldr 5), .pair .eq (.ldr 12) (.wide 0 []), .sel (.ldr 13) (.wide 1 []) (.wide 0 []), .sel (.ldr 11) (.wide 0 []) (.ldr 14), .sel (.ldr 9) (.wide 0 []) (.ldr 15), .sel (.ldr 8) (.wide 0 []) (.ldr 16), .sel (.ldr 7) (.wide 0 []) (.ldr 17), .sel (.ldr 6) (.wide 0 []) (.ldr 18)]
def source41768 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 4), .sel (.ref 4) (.imm 3) (.imm 7), .pair .le (.ref 2) (.imm 0), .pair .le (.ref 1) (.imm 0), .pair .gt (.ref 1) (.ref 2), .pair .lt (.ref 0) (.ref 3), .pair .wsub (.ref 2) (.ref 1), .pair .gt (.ref 0) (.ref 10), .pair .bit_and (.ref 0) (.ref 5), .pair .eq (.ref 12) (.imm 0), .sel (.ref 13) (.imm 1) (.imm 0), .sel (.ref 11) (.imm 0) (.ref 14), .sel (.ref 9) (.imm 0) (.ref 15), .sel (.ref 8) (.imm 0) (.ref 16), .sel (.ref 7) (.imm 0) (.ref 17), .sel (.ref 6) (.imm 0) (.ref 18)]
def machineProc41768 : Proc Load := ⟨4, native41768, (.ldr 19), 176⟩
def vmProc41768 : Proc Arg := ⟨4, source41768, (.ref 19), 176⟩
theorem checked41768 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native41768 (.ldr 19) =
      (vm calls (.ref 19) source41768 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native41768 (.ldr 19)
    source41768 (.ref 19) rfl rfl
#print axioms checked41768

def native42148 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 2) (.ldr 3), .sel (.ldr 4) (.wide 1 []) (.wide 0 [])]
def source42148 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .eq (.ref 2) (.ref 3), .sel (.ref 4) (.imm 1) (.imm 0)]
def machineProc42148 : Proc Load := ⟨2, native42148, (.ldr 5), 64⟩
def vmProc42148 : Proc Arg := ⟨2, source42148, (.ref 5), 64⟩
theorem checked42148 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native42148 (.ldr 5) =
      (vm calls (.ref 5) source42148 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native42148 (.ldr 5)
    source42148 (.ref 5) rfl rfl
#print axioms checked42148

def native42264 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .call 60976 [(.ldr 1), (.wide 7 [])], .call 60976 [(.ldr 1), (.wide 18 [])], .pair .bit_xor (.ldr 2) (.ldr 3), .pair .ushr (.ldr 1) (.wide 3 []), .pair .bit_xor (.ldr 4) (.ldr 5)]
def source42264 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .call 60976 [(.ref 1), (.imm 7)], .call 60976 [(.ref 1), (.imm 18)], .pair .bit_xor (.ref 2) (.ref 3), .pair .ushr (.ref 1) (.imm 3), .pair .bit_xor (.ref 4) (.ref 5)]
def machineProc42264 : Proc Load := ⟨1, native42264, (.ldr 6), 64⟩
def vmProc42264 : Proc Arg := ⟨1, source42264, (.ref 6), 64⟩
theorem checked42264 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native42264 (.ldr 6) =
      (vm calls (.ref 6) source42264 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native42264 (.ldr 6)
    source42264 (.ref 6) rfl rfl
#print axioms checked42264

def native42400 : List (Row Load) := [.pair .wadd (.ldr 0) (.ldr 1), .pair .gt (.ldr 3) (.ldr 2), .pair .lt (.ldr 3) (.wide 0 []), .sel (.ldr 5) (.wide 0 []) (.ldr 3), .sel (.ldr 4) (.ldr 2) (.ldr 6)]
def source42400 : List (Row Arg) := [.pair .wadd (.ref 0) (.ref 1), .pair .gt (.ref 3) (.ref 2), .pair .lt (.ref 3) (.imm 0), .sel (.ref 5) (.imm 0) (.ref 3), .sel (.ref 4) (.ref 2) (.ref 6)]
def machineProc42400 : Proc Load := ⟨3, native42400, (.ldr 7), 80⟩
def vmProc42400 : Proc Arg := ⟨3, source42400, (.ref 7), 80⟩
theorem checked42400 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native42400 (.ldr 7) =
      (vm calls (.ref 7) source42400 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native42400 (.ldr 7)
    source42400 (.ref 7) rfl rfl
#print axioms checked42400

def native42540 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .sel (.ldr 1) (.wide 2 []) (.wide 1 [])]
def source42540 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .sel (.ref 1) (.imm 2) (.imm 1)]
def machineProc42540 : Proc Load := ⟨1, native42540, (.ldr 2), 32⟩
def vmProc42540 : Proc Arg := ⟨1, source42540, (.ref 2), 32⟩
theorem checked42540 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native42540 (.ldr 2) =
      (vm calls (.ref 2) source42540 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native42540 (.ldr 2)
    source42540 (.ref 2) rfl rfl
#print axioms checked42540

def native42612 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 1) (.wide 0 []), .pair .lt (.ldr 1) (.ldr 0), .sel (.ldr 4) (.ldr 1) (.ldr 0), .sel (.ldr 3) (.ldr 0) (.ldr 5), .sel (.ldr 2) (.ldr 1) (.ldr 6)]
def source42612 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 1) (.imm 0), .pair .lt (.ref 1) (.ref 0), .sel (.ref 4) (.ref 1) (.ref 0), .sel (.ref 3) (.ref 0) (.ref 5), .sel (.ref 2) (.ref 1) (.ref 6)]
def machineProc42612 : Proc Load := ⟨2, native42612, (.ldr 7), 80⟩
def vmProc42612 : Proc Arg := ⟨2, source42612, (.ref 7), 80⟩
theorem checked42612 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native42612 (.ldr 7) =
      (vm calls (.ref 7) source42612 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native42612 (.ldr 7)
    source42612 (.ref 7) rfl rfl
#print axioms checked42612

def native42776 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 12 []), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 15 []), .pair .ushr (.ldr 0) (.wide 48 []), .pair .bit_and (.ldr 6) (.wide 15 []), .pair .eq (.ldr 1) (.wide 32 []), .pair .eq (.ldr 1) (.wide 9 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.ldr 10), .call 27404 [(.ldr 1), (.wide 48 []), (.wide 57 [])], .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 13) (.wide 65535 []), .pair .wmul (.ldr 14) (.wide 10 []), .pair .wsub (.ldr 1) (.wide 48 []), .pair .wadd (.ldr 15) (.ldr 16), .pair .eq (.ldr 12) (.wide 1 []), .pair .lt (.ldr 7) (.wide 4 []), .pair .bit_or (.wide 4 []) (.wide 4096 []), .pair .shl (.ldr 17) (.wide 16 []), .pair .bit_or (.ldr 20) (.ldr 21), .pair .wadd (.ldr 7) (.wide 1 []), .pair .shl (.ldr 23) (.wide 48 []), .pair .bit_or (.ldr 22) (.ldr 24), .sel (.ldr 19) (.ldr 25) (.wide 15 []), .sel (.ldr 18) (.ldr 26) (.wide 15 []), .pair .eq (.ldr 11) (.wide 1 []), .pair .eq (.ldr 1) (.wide 127 []), .pair .ge (.ldr 1) (.wide 32 []), .sel (.ldr 30) (.wide 1 []) (.wide 0 []), .sel (.ldr 29) (.wide 0 []) (.ldr 31), .sel (.ldr 28) (.wide 1 []) (.ldr 32), .pair .bit_and (.ldr 0) (.wide 49152 [⟨1, 65535⟩, ⟨2, 65535⟩]), .pair .eq (.ldr 3) (.wide 1 []), .pair .gt (.ldr 7) (.wide 0 []), .pair .bit_or (.wide 5 []) (.wide 16384 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 38) (.wide 65535 []), .pair .shl (.ldr 39) (.wide 16 []), .pair .bit_or (.ldr 37) (.ldr 40), .sel (.ldr 36) (.ldr 41) (.wide 15 []), .pair .bit_or (.wide 5 []) (.ldr 34), .sel (.ldr 35) (.ldr 42) (.ldr 43), .pair .eq (.ldr 1) (.wide 13 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 11) (.wide 1 []), .pair .eq (.ldr 5) (.wide 3 []), .sel (.ldr 48) (.ldr 0) (.wide 15 []), .sel (.ldr 47) (.ldr 49) (.ldr 27), .pair .eq (.ldr 33) (.wide 1 []), .pair .bit_or (.wide 4 []) (.ldr 34), .sel (.ldr 51) (.ldr 52) (.wide 15 []), .sel (.ldr 46) (.ldr 50) (.ldr 53), .sel (.ldr 45) (.ldr 44) (.ldr 54)]
def source42776 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 12), .pair .bit_and (.ref 2) (.imm 1), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 15), .pair .ushr (.ref 0) (.imm 48), .pair .bit_and (.ref 6) (.imm 15), .pair .eq (.ref 1) (.imm 32), .pair .eq (.ref 1) (.imm 9), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.imm 1) (.ref 10), .call 27404 [(.ref 1), (.imm 48), (.imm 57)], .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 13) (.imm 65535), .pair .wmul (.ref 14) (.imm 10), .pair .wsub (.ref 1) (.imm 48), .pair .wadd (.ref 15) (.ref 16), .pair .eq (.ref 12) (.imm 1), .pair .lt (.ref 7) (.imm 4), .pair .bit_or (.imm 4) (.imm 4096), .pair .shl (.ref 17) (.imm 16), .pair .bit_or (.ref 20) (.ref 21), .pair .wadd (.ref 7) (.imm 1), .pair .shl (.ref 23) (.imm 48), .pair .bit_or (.ref 22) (.ref 24), .sel (.ref 19) (.ref 25) (.imm 15), .sel (.ref 18) (.ref 26) (.imm 15), .pair .eq (.ref 11) (.imm 1), .pair .eq (.ref 1) (.imm 127), .pair .ge (.ref 1) (.imm 32), .sel (.ref 30) (.imm 1) (.imm 0), .sel (.ref 29) (.imm 0) (.ref 31), .sel (.ref 28) (.imm 1) (.ref 32), .pair .bit_and (.ref 0) (.imm 281474976694272), .pair .eq (.ref 3) (.imm 1), .pair .gt (.ref 7) (.imm 0), .pair .bit_or (.imm 5) (.imm 16384), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 38) (.imm 65535), .pair .shl (.ref 39) (.imm 16), .pair .bit_or (.ref 37) (.ref 40), .sel (.ref 36) (.ref 41) (.imm 15), .pair .bit_or (.imm 5) (.ref 34), .sel (.ref 35) (.ref 42) (.ref 43), .pair .eq (.ref 1) (.imm 13), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 11) (.imm 1), .pair .eq (.ref 5) (.imm 3), .sel (.ref 48) (.ref 0) (.imm 15), .sel (.ref 47) (.ref 49) (.ref 27), .pair .eq (.ref 33) (.imm 1), .pair .bit_or (.imm 4) (.ref 34), .sel (.ref 51) (.ref 52) (.imm 15), .sel (.ref 46) (.ref 50) (.ref 53), .sel (.ref 45) (.ref 44) (.ref 54)]
def machineProc42776 : Proc Load := ⟨2, native42776, (.ldr 55), 464⟩
def vmProc42776 : Proc Arg := ⟨2, source42776, (.ref 55), 464⟩
theorem checked42776 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 464 native42776 (.ldr 55) =
      (vm calls (.ref 55) source42776 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 464 native42776 (.ldr 55)
    source42776 (.ref 55) rfl rfl
#print axioms checked42776

def native43856 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 1 []), .pair .ge (.ldr 0) (.wide 0 [⟨1, 2⟩]), .pair .le (.ldr 0) (.wide 65528 [⟨1, 5⟩]), .pair .bit_and (.ldr 0) (.wide 7 []), .pair .eq (.ldr 5) (.wide 0 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 4) (.ldr 7) (.wide 0 []), .sel (.ldr 3) (.ldr 8) (.wide 0 []), .sel (.ldr 2) (.ldr 9) (.wide 0 [])]
def source43856 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 1), .pair .ge (.ref 0) (.imm 131072), .pair .le (.ref 0) (.imm 393208), .pair .bit_and (.ref 0) (.imm 7), .pair .eq (.ref 5) (.imm 0), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 4) (.ref 7) (.imm 0), .sel (.ref 3) (.ref 8) (.imm 0), .sel (.ref 2) (.ref 9) (.imm 0)]
def machineProc43856 : Proc Load := ⟨2, native43856, (.ldr 10), 96⟩
def vmProc43856 : Proc Arg := ⟨2, source43856, (.ref 10), 96⟩
theorem checked43856 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native43856 (.ldr 10) =
      (vm calls (.ref 10) source43856 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native43856 (.ldr 10)
    source43856 (.ref 10) rfl rfl
#print axioms checked43856

def native44088 : List (Row Load) := [.pair .ge (.ldr 3) (.wide 0 []), .pair .le (.ldr 3) (.wide 0 [⟨1, 94⟩]), .pair .bit_and (.ldr 3) (.wide 7 []), .pair .eq (.ldr 6) (.wide 0 []), .sel (.ldr 5) (.ldr 7) (.wide 0 []), .sel (.ldr 4) (.ldr 8) (.wide 0 []), .pair .ge (.ldr 0) (.wide 0 []), .pair .le (.ldr 0) (.ldr 3), .pair .bit_and (.ldr 0) (.wide 7 []), .pair .eq (.ldr 12) (.wide 0 []), .sel (.ldr 11) (.ldr 13) (.wide 0 []), .sel (.ldr 10) (.ldr 14) (.wide 0 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.ldr 2), .sel (.ldr 16) (.ldr 17) (.wide 0 []), .pair .wsub (.ldr 3) (.ldr 0), .pair .le (.ldr 1) (.ldr 19), .sel (.ldr 20) (.wide 1 []) (.wide 0 []), .sel (.ldr 18) (.ldr 21) (.wide 0 []), .sel (.ldr 15) (.ldr 22) (.wide 0 []), .sel (.ldr 9) (.ldr 23) (.wide 0 [])]
def source44088 : List (Row Arg) := [.pair .ge (.ref 3) (.imm 0), .pair .le (.ref 3) (.imm 6160384), .pair .bit_and (.ref 3) (.imm 7), .pair .eq (.ref 6) (.imm 0), .sel (.ref 5) (.ref 7) (.imm 0), .sel (.ref 4) (.ref 8) (.imm 0), .pair .ge (.ref 0) (.imm 0), .pair .le (.ref 0) (.ref 3), .pair .bit_and (.ref 0) (.imm 7), .pair .eq (.ref 12) (.imm 0), .sel (.ref 11) (.ref 13) (.imm 0), .sel (.ref 10) (.ref 14) (.imm 0), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.ref 2), .sel (.ref 16) (.ref 17) (.imm 0), .pair .wsub (.ref 3) (.ref 0), .pair .le (.ref 1) (.ref 19), .sel (.ref 20) (.imm 1) (.imm 0), .sel (.ref 18) (.ref 21) (.imm 0), .sel (.ref 15) (.ref 22) (.imm 0), .sel (.ref 9) (.ref 23) (.imm 0)]
def machineProc44088 : Proc Load := ⟨4, native44088, (.ldr 24), 208⟩
def vmProc44088 : Proc Arg := ⟨4, source44088, (.ref 24), 208⟩
theorem checked44088 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native44088 (.ldr 24) =
      (vm calls (.ref 24) source44088 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native44088 (.ldr 24)
    source44088 (.ref 24) rfl rfl
#print axioms checked44088

def native44576 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 68 []), .pair .eq (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 0) (.wide 136 []), .pair .eq (.ldr 3) (.wide 0 []), .sel (.ldr 4) (.wide 0 []) (.wide 1 []), .sel (.ldr 2) (.ldr 5) (.wide 0 [])]
def source44576 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 68), .pair .eq (.ref 1) (.imm 0), .pair .bit_and (.ref 0) (.imm 136), .pair .eq (.ref 3) (.imm 0), .sel (.ref 4) (.imm 0) (.imm 1), .sel (.ref 2) (.ref 5) (.imm 0)]
def machineProc44576 : Proc Load := ⟨1, native44576, (.ldr 6), 64⟩
def vmProc44576 : Proc Arg := ⟨1, source44576, (.ref 6), 64⟩
theorem checked44576 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native44576 (.ldr 6) =
      (vm calls (.ref 6) source44576 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native44576 (.ldr 6)
    source44576 (.ref 6) rfl rfl
#print axioms checked44576

def native44724 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 3) (.wide 255 []), .pair .lt (.ldr 4) (.wide 5 []), .sel (.ldr 5) (.ldr 4) (.wide 5 []), .pair .le (.ldr 2) (.wide 0 []), .pair .ushr (.ldr 2) (.wide 2 []), .pair .shl (.ldr 8) (.ldr 6), .pair .lt (.ldr 1) (.ldr 9), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 11) (.wide 255 []), .pair .ge (.ldr 4) (.ldr 12), .sel (.ldr 13) (.wide 2 []) (.wide 1 []), .sel (.ldr 10) (.wide 0 []) (.ldr 14), .sel (.ldr 7) (.wide 0 []) (.ldr 15)]
def source44724 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 3) (.imm 255), .pair .lt (.ref 4) (.imm 5), .sel (.ref 5) (.ref 4) (.imm 5), .pair .le (.ref 2) (.imm 0), .pair .ushr (.ref 2) (.imm 2), .pair .shl (.ref 8) (.ref 6), .pair .lt (.ref 1) (.ref 9), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 11) (.imm 255), .pair .ge (.ref 4) (.ref 12), .sel (.ref 13) (.imm 2) (.imm 1), .sel (.ref 10) (.imm 0) (.ref 14), .sel (.ref 7) (.imm 0) (.ref 15)]
def machineProc44724 : Proc Load := ⟨3, native44724, (.ldr 16), 144⟩
def vmProc44724 : Proc Arg := ⟨3, source44724, (.ref 16), 144⟩
theorem checked44724 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native44724 (.ldr 16) =
      (vm calls (.ref 16) source44724 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native44724 (.ldr 16)
    source44724 (.ref 16) rfl rfl
#print axioms checked44724

def native45032 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 2) (.wide 255 []), .pair .eq (.ldr 3) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .ge (.ldr 6) (.wide 24 []), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 8) (.wide 3 []), .pair .eq (.ldr 9) (.wide 3 []), .sel (.ldr 7) (.ldr 10) (.wide 0 []), .sel (.ldr 4) (.ldr 11) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 3 []), .pair .bit_and (.ldr 13) (.wide 3 []), .pair .eq (.ldr 14) (.wide 2 []), .pair .ushr (.ldr 1) (.wide 5 []), .pair .bit_and (.ldr 16) (.wide 1 []), .pair .eq (.ldr 17) (.wide 0 []), .sel (.ldr 15) (.ldr 18) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 6 []), .pair .bit_and (.ldr 20) (.wide 1 []), .pair .eq (.ldr 21) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 2 []), .pair .bit_and (.ldr 23) (.wide 1 []), .pair .eq (.ldr 24) (.wide 1 []), .sel (.ldr 19) (.wide 2 []) (.wide 0 []), .pair .eq (.ldr 14) (.wide 0 []), .sel (.ldr 27) (.wide 0 []) (.wide 1 []), .sel (.ldr 25) (.ldr 26) (.ldr 28), .sel (.ldr 22) (.wide 0 []) (.ldr 29), .sel (.ldr 12) (.ldr 30) (.wide 0 [])]
def source45032 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 2) (.imm 255), .pair .eq (.ref 3) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 5) (.imm 65535), .pair .ge (.ref 6) (.imm 24), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 8) (.imm 3), .pair .eq (.ref 9) (.imm 3), .sel (.ref 7) (.ref 10) (.imm 0), .sel (.ref 4) (.ref 11) (.imm 0), .pair .ushr (.ref 1) (.imm 3), .pair .bit_and (.ref 13) (.imm 3), .pair .eq (.ref 14) (.imm 2), .pair .ushr (.ref 1) (.imm 5), .pair .bit_and (.ref 16) (.imm 1), .pair .eq (.ref 17) (.imm 0), .sel (.ref 15) (.ref 18) (.imm 0), .pair .ushr (.ref 1) (.imm 6), .pair .bit_and (.ref 20) (.imm 1), .pair .eq (.ref 21) (.imm 1), .pair .ushr (.ref 1) (.imm 2), .pair .bit_and (.ref 23) (.imm 1), .pair .eq (.ref 24) (.imm 1), .sel (.ref 19) (.imm 2) (.imm 0), .pair .eq (.ref 14) (.imm 0), .sel (.ref 27) (.imm 0) (.imm 1), .sel (.ref 25) (.ref 26) (.ref 28), .sel (.ref 22) (.imm 0) (.ref 29), .sel (.ref 12) (.ref 30) (.imm 0)]
def machineProc45032 : Proc Load := ⟨2, native45032, (.ldr 31), 272⟩
def vmProc45032 : Proc Arg := ⟨2, source45032, (.ref 31), 272⟩
theorem checked45032 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native45032 (.ldr 31) =
      (vm calls (.ref 31) source45032 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native45032 (.ldr 31)
    source45032 (.ref 31) rfl rfl
#print axioms checked45032

def native45640 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 24 []), .pair .eq (.ldr 2) (.wide 0 []), .pair .eq (.ldr 2) (.wide 127 []), .pair .ge (.ldr 2) (.wide 224 []), .pair .ushr (.ldr 1) (.wide 16 []), .pair .eq (.ldr 6) (.wide 43518 []), .sel (.ldr 7) (.wide 0 []) (.wide 1 []), .sel (.ldr 5) (.wide 0 []) (.ldr 8), .sel (.ldr 4) (.wide 0 []) (.ldr 9), .sel (.ldr 3) (.wide 0 []) (.ldr 10)]
def source45640 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 24), .pair .eq (.ref 2) (.imm 0), .pair .eq (.ref 2) (.imm 127), .pair .ge (.ref 2) (.imm 224), .pair .ushr (.ref 1) (.imm 16), .pair .eq (.ref 6) (.imm 43518), .sel (.ref 7) (.imm 0) (.imm 1), .sel (.ref 5) (.imm 0) (.ref 8), .sel (.ref 4) (.imm 0) (.ref 9), .sel (.ref 3) (.imm 0) (.ref 10)]
def machineProc45640 : Proc Load := ⟨1, native45640, (.ldr 11), 112⟩
def vmProc45640 : Proc Arg := ⟨1, source45640, (.ref 11), 112⟩
theorem checked45640 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native45640 (.ldr 11) =
      (vm calls (.ref 11) source45640 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native45640 (.ldr 11)
    source45640 (.ref 11) rfl rfl
#print axioms checked45640

def native45896 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 15 []), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 48 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .call 63788 [(.ldr 0)], .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 5) (.ldr 6), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.ldr 10) (.wide 0 []), .sel (.ldr 7) (.ldr 11) (.wide 0 [])]
def source45896 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 15), .pair .bit_and (.ref 2) (.imm 1), .pair .ushr (.ref 0) (.imm 48), .pair .bit_and (.ref 4) (.imm 65535), .call 63788 [(.ref 0)], .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 5) (.ref 6), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.ref 10) (.imm 0), .sel (.ref 7) (.ref 11) (.imm 0)]
def machineProc45896 : Proc Load := ⟨2, native45896, (.ldr 12), 112⟩
def vmProc45896 : Proc Arg := ⟨2, source45896, (.ref 12), 112⟩
theorem checked45896 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native45896 (.ldr 12) =
      (vm calls (.ref 12) source45896 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native45896 (.ldr 12)
    source45896 (.ref 12) rfl rfl
#print axioms checked45896

def native46140 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 65535 []), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 8) (.wide 255 []), .pair .ushr (.ldr 1) (.wide 8 []), .pair .bit_and (.ldr 10) (.wide 7 []), .pair .eq (.ldr 11) (.wide 5 []), .call 7168 [(.ldr 2), (.ldr 3)], .pair .ushr (.ldr 2) (.wide 32 []), .call 37632 [(.ldr 14), (.ldr 3), (.ldr 9)], .pair .bit_and (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 16) (.wide 0 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 18) (.ldr 16), .pair .ushr (.ldr 1) (.wide 11 []), .pair .bit_and (.ldr 20) (.wide 1 []), .pair .eq (.ldr 21) (.wide 0 []), .sel (.ldr 22) (.wide 1 []) (.wide 0 []), .sel (.ldr 19) (.ldr 23) (.wide 0 []), .sel (.ldr 17) (.wide 0 []) (.ldr 24), .pair .eq (.ldr 9) (.wide 17 []), .pair .eq (.ldr 13) (.wide 1 []), .sel (.ldr 27) (.wide 17 []) (.wide 0 []), .pair .eq (.ldr 25) (.wide 1 []), .pair .eq (.ldr 9) (.wide 1 []), .pair .eq (.ldr 9) (.wide 6 []), .sel (.ldr 31) (.wide 6 []) (.wide 0 []), .sel (.ldr 30) (.wide 1 []) (.ldr 32), .sel (.ldr 29) (.ldr 33) (.wide 0 []), .sel (.ldr 26) (.ldr 28) (.ldr 34), .pair .eq (.ldr 5) (.wide 69 []), .pair .ge (.ldr 7) (.wide 20 []), .pair .eq (.ldr 15) (.wide 1 []), .sel (.ldr 38) (.ldr 35) (.wide 0 []), .sel (.ldr 12) (.ldr 39) (.wide 0 []), .sel (.ldr 37) (.ldr 40) (.wide 0 []), .sel (.ldr 36) (.ldr 41) (.wide 0 [])]
def source46140 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 6) (.imm 65535), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 8) (.imm 255), .pair .ushr (.ref 1) (.imm 8), .pair .bit_and (.ref 10) (.imm 7), .pair .eq (.ref 11) (.imm 5), .call 7168 [(.ref 2), (.ref 3)], .pair .ushr (.ref 2) (.imm 32), .call 37632 [(.ref 14), (.ref 3), (.ref 9)], .pair .bit_and (.ref 3) (.imm 4294967295), .pair .eq (.ref 16) (.imm 0), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .eq (.ref 18) (.ref 16), .pair .ushr (.ref 1) (.imm 11), .pair .bit_and (.ref 20) (.imm 1), .pair .eq (.ref 21) (.imm 0), .sel (.ref 22) (.imm 1) (.imm 0), .sel (.ref 19) (.ref 23) (.imm 0), .sel (.ref 17) (.imm 0) (.ref 24), .pair .eq (.ref 9) (.imm 17), .pair .eq (.ref 13) (.imm 1), .sel (.ref 27) (.imm 17) (.imm 0), .pair .eq (.ref 25) (.imm 1), .pair .eq (.ref 9) (.imm 1), .pair .eq (.ref 9) (.imm 6), .sel (.ref 31) (.imm 6) (.imm 0), .sel (.ref 30) (.imm 1) (.ref 32), .sel (.ref 29) (.ref 33) (.imm 0), .sel (.ref 26) (.ref 28) (.ref 34), .pair .eq (.ref 5) (.imm 69), .pair .ge (.ref 7) (.imm 20), .pair .eq (.ref 15) (.imm 1), .sel (.ref 38) (.ref 35) (.imm 0), .sel (.ref 12) (.ref 39) (.imm 0), .sel (.ref 37) (.ref 40) (.imm 0), .sel (.ref 36) (.ref 41) (.imm 0)]
def machineProc46140 : Proc Load := ⟨4, native46140, (.ldr 42), 352⟩
def vmProc46140 : Proc Arg := ⟨4, source46140, (.ref 42), 352⟩
theorem checked46140 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 352 native46140 (.ldr 42) =
      (vm calls (.ref 42) source46140 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 352 native46140 (.ldr 42)
    source46140 (.ref 42) rfl rfl
#print axioms checked46140

def native46968 : List (Row Load) := [.pair .shl (.wide 1 []) (.wide 53 []), .pair .shl (.wide 1 []) (.wide 54 []), .pair .bit_or (.ldr 1) (.ldr 2), .pair .bit_or (.wide 1799 []) (.wide 128 []), .pair .bit_or (.ldr 4) (.ldr 2), .pair .bit_or (.wide 1799 []) (.wide 128 []), .pair .bit_or (.ldr 6) (.ldr 3), .pair .bit_or (.wide 1799 []) (.ldr 3), .pair .bit_or (.wide 1027 []) (.ldr 3), .pair .bit_or (.wide 1799 []) (.wide 192 []), .pair .bit_or (.ldr 10) (.ldr 1), .pair .bit_or (.wide 1799 []) (.wide 64 []), .pair .bit_or (.ldr 12) (.ldr 3), .pair .bit_or (.wide 1803 []) (.ldr 3), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .eq (.ldr 0) (.wide 4 []), .pair .eq (.ldr 0) (.wide 5 []), .pair .eq (.ldr 0) (.wide 6 []), .pair .eq (.ldr 0) (.wide 7 []), .sel (.ldr 21) (.ldr 14) (.wide 0 []), .sel (.ldr 20) (.ldr 13) (.ldr 22), .sel (.ldr 19) (.ldr 11) (.ldr 23), .sel (.ldr 18) (.ldr 9) (.ldr 24), .sel (.ldr 17) (.ldr 8) (.ldr 25), .sel (.ldr 16) (.ldr 7) (.ldr 26), .sel (.ldr 15) (.ldr 5) (.ldr 27)]
def source46968 : List (Row Arg) := [.pair .shl (.imm 1) (.imm 53), .pair .shl (.imm 1) (.imm 54), .pair .bit_or (.ref 1) (.ref 2), .pair .bit_or (.imm 1799) (.imm 128), .pair .bit_or (.ref 4) (.ref 2), .pair .bit_or (.imm 1799) (.imm 128), .pair .bit_or (.ref 6) (.ref 3), .pair .bit_or (.imm 1799) (.ref 3), .pair .bit_or (.imm 1027) (.ref 3), .pair .bit_or (.imm 1799) (.imm 192), .pair .bit_or (.ref 10) (.ref 1), .pair .bit_or (.imm 1799) (.imm 64), .pair .bit_or (.ref 12) (.ref 3), .pair .bit_or (.imm 1803) (.ref 3), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 0) (.imm 3), .pair .eq (.ref 0) (.imm 4), .pair .eq (.ref 0) (.imm 5), .pair .eq (.ref 0) (.imm 6), .pair .eq (.ref 0) (.imm 7), .sel (.ref 21) (.ref 14) (.imm 0), .sel (.ref 20) (.ref 13) (.ref 22), .sel (.ref 19) (.ref 11) (.ref 23), .sel (.ref 18) (.ref 9) (.ref 24), .sel (.ref 17) (.ref 8) (.ref 25), .sel (.ref 16) (.ref 7) (.ref 26), .sel (.ref 15) (.ref 5) (.ref 27)]
def machineProc46968 : Proc Load := ⟨1, native46968, (.ldr 28), 240⟩
def vmProc46968 : Proc Arg := ⟨1, source46968, (.ref 28), 240⟩
theorem checked46968 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native46968 (.ldr 28) =
      (vm calls (.ref 28) source46968 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native46968 (.ldr 28)
    source46968 (.ref 28) rfl rfl
#print axioms checked46968

def native47528 : List (Row Load) := [.pair .bit_and (.wide 0 []) (.wide 255 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 1 []) (.wide 255 []), .pair .shl (.ldr 1) (.wide 8 []), .pair .bit_or (.ldr 0) (.ldr 2), .pair .bit_and (.ldr 3) (.wide 65535 [⟨1, 61695⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 1 []) (.wide 15 []), .pair .shl (.ldr 5) (.wide 24 []), .pair .bit_or (.ldr 4) (.ldr 6), .pair .bit_and (.ldr 7) (.wide 65535 [⟨1, 4095⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 1 []) (.wide 15 []), .pair .shl (.ldr 9) (.wide 28 []), .pair .bit_or (.ldr 8) (.ldr 10), .pair .bit_and (.ldr 11) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65280⟩]), .pair .bit_and (.wide 4 []) (.wide 255 []), .pair .shl (.ldr 13) (.wide 48 []), .pair .bit_or (.ldr 12) (.ldr 14), .pair .bit_and (.ldr 15) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65023⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 17) (.wide 57 []), .pair .bit_or (.ldr 16) (.ldr 18), .pair .bit_and (.ldr 19) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 61439⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 21) (.wide 60 []), .pair .bit_or (.ldr 20) (.ldr 22), .pair .bit_and (.ldr 23) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 57343⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 25) (.wide 61 []), .pair .bit_or (.ldr 24) (.ldr 26)]
def source47528 : List (Row Arg) := [.pair .bit_and (.imm 0) (.imm 18446744073709486335), .pair .bit_and (.imm 1) (.imm 255), .pair .shl (.ref 1) (.imm 8), .pair .bit_or (.ref 0) (.ref 2), .pair .bit_and (.ref 3) (.imm 18446744073457893375), .pair .bit_and (.imm 1) (.imm 15), .pair .shl (.ref 5) (.imm 24), .pair .bit_or (.ref 4) (.ref 6), .pair .bit_and (.ref 7) (.imm 18446744069683019775), .pair .bit_and (.imm 1) (.imm 15), .pair .shl (.ref 9) (.imm 28), .pair .bit_or (.ref 8) (.ref 10), .pair .bit_and (.ref 11) (.imm 18374967954648334335), .pair .bit_and (.imm 4) (.imm 255), .pair .shl (.ref 13) (.imm 48), .pair .bit_or (.ref 12) (.ref 14), .pair .bit_and (.ref 15) (.imm 18302628885633695743), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 17) (.imm 57), .pair .bit_or (.ref 16) (.ref 18), .pair .bit_and (.ref 19) (.imm 17293822569102704639), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 21) (.imm 60), .pair .bit_or (.ref 20) (.ref 22), .pair .bit_and (.ref 23) (.imm 16140901064495857663), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 25) (.imm 61), .pair .bit_or (.ref 24) (.ref 26)]
def machineProc47528 : Proc Load := ⟨0, native47528, (.ldr 27), 240⟩
def vmProc47528 : Proc Arg := ⟨0, source47528, (.ref 27), 240⟩
theorem checked47528 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native47528 (.ldr 27) =
      (vm calls (.ref 27) source47528 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native47528 (.ldr 27)
    source47528 (.ref 27) rfl rfl
#print axioms checked47528

def native48084 : List (Row Load) := [.pair .wsub (.ldr 1) (.wide 48 []), .pair .ge (.ldr 2) (.wide 0 []), .pair .le (.ldr 2) (.wide 9 []), .sel (.ldr 3) (.ldr 4) (.wide 0 []), .pair .ge (.ldr 0) (.wide 0 []), .pair .lt (.ldr 0) (.wide 59392 [⟨1, 18550⟩, ⟨2, 23⟩]), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .wmul (.ldr 0) (.wide 10 []), .pair .wadd (.ldr 9) (.ldr 2), .sel (.ldr 8) (.ldr 10) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .sel (.ldr 5) (.ldr 11) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩])]
def source48084 : List (Row Arg) := [.pair .wsub (.ref 1) (.imm 48), .pair .ge (.ref 2) (.imm 0), .pair .le (.ref 2) (.imm 9), .sel (.ref 3) (.ref 4) (.imm 0), .pair .ge (.ref 0) (.imm 0), .pair .lt (.ref 0) (.imm 100000000000), .sel (.ref 6) (.ref 7) (.imm 0), .pair .wmul (.ref 0) (.imm 10), .pair .wadd (.ref 9) (.ref 2), .sel (.ref 8) (.ref 10) (.imm 18446744073709551615), .sel (.ref 5) (.ref 11) (.imm 18446744073709551615)]
def machineProc48084 : Proc Load := ⟨2, native48084, (.ldr 12), 112⟩
def vmProc48084 : Proc Arg := ⟨2, source48084, (.ref 12), 112⟩
theorem checked48084 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native48084 (.ldr 12) =
      (vm calls (.ref 12) source48084 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native48084 (.ldr 12)
    source48084 (.ref 12) rfl rfl
#print axioms checked48084

def native48372 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .sel (.ldr 1) (.wide 1 []) (.wide 0 [])]
def source48372 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .sel (.ref 1) (.imm 1) (.imm 0)]
def machineProc48372 : Proc Load := ⟨1, native48372, (.ldr 2), 32⟩
def vmProc48372 : Proc Arg := ⟨1, source48372, (.ref 2), 32⟩
theorem checked48372 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native48372 (.ldr 2) =
      (vm calls (.ref 2) source48372 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native48372 (.ldr 2)
    source48372 (.ref 2) rfl rfl
#print axioms checked48372

def native48444 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 4) (.ldr 5) (.wide 0 []), .pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 3) (.wide 2 []), .sel (.ldr 7) (.ldr 8) (.wide 0 []), .pair .eq (.ldr 0) (.wide 64 []), .pair .eq (.ldr 0) (.wide 21 []), .pair .eq (.ldr 2) (.wide 0 []), .sel (.ldr 12) (.wide 1 []) (.wide 2 []), .pair .eq (.ldr 0) (.wide 50 []), .sel (.ldr 14) (.wide 3 []) (.wide 2 []), .sel (.ldr 11) (.ldr 13) (.ldr 15), .sel (.ldr 9) (.wide 4 []) (.wide 7 []), .sel (.ldr 6) (.ldr 16) (.ldr 17), .sel (.ldr 10) (.wide 7 []) (.ldr 18)]
def source48444 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 3) (.imm 1), .sel (.ref 4) (.ref 5) (.imm 0), .pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 3) (.imm 2), .sel (.ref 7) (.ref 8) (.imm 0), .pair .eq (.ref 0) (.imm 64), .pair .eq (.ref 0) (.imm 21), .pair .eq (.ref 2) (.imm 0), .sel (.ref 12) (.imm 1) (.imm 2), .pair .eq (.ref 0) (.imm 50), .sel (.ref 14) (.imm 3) (.imm 2), .sel (.ref 11) (.ref 13) (.ref 15), .sel (.ref 9) (.imm 4) (.imm 7), .sel (.ref 6) (.ref 16) (.ref 17), .sel (.ref 10) (.imm 7) (.ref 18)]
def machineProc48444 : Proc Load := ⟨4, native48444, (.ldr 19), 176⟩
def vmProc48444 : Proc Arg := ⟨4, source48444, (.ref 19), 176⟩
theorem checked48444 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native48444 (.ldr 19) =
      (vm calls (.ref 19) source48444 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native48444 (.ldr 19)
    source48444 (.ref 19) rfl rfl
#print axioms checked48444

def native48836 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 7) (.wide 0 [⟨1, 1⟩]), .pair .ge (.ldr 5) (.wide 92 []), .pair .le (.ldr 5) (.wide 512 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 2 []), .pair .eq (.ldr 3) (.wide 128 [⟨2, 128⟩]), .sel (.ldr 13) (.wide 1 []) (.wide 0 []), .sel (.ldr 12) (.ldr 14) (.wide 0 []), .sel (.ldr 11) (.ldr 15) (.wide 0 []), .sel (.ldr 10) (.ldr 16) (.wide 0 []), .sel (.ldr 9) (.ldr 17) (.wide 0 []), .sel (.ldr 8) (.ldr 18) (.wide 0 [])]
def source48836 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 4) (.imm 4294967295), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 6) (.imm 4294967295), .pair .eq (.ref 7) (.imm 65536), .pair .ge (.ref 5) (.imm 92), .pair .le (.ref 5) (.imm 512), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 2), .pair .eq (.ref 3) (.imm 549755814016), .sel (.ref 13) (.imm 1) (.imm 0), .sel (.ref 12) (.ref 14) (.imm 0), .sel (.ref 11) (.ref 15) (.imm 0), .sel (.ref 10) (.ref 16) (.imm 0), .sel (.ref 9) (.ref 17) (.imm 0), .sel (.ref 8) (.ref 18) (.imm 0)]
def machineProc48836 : Proc Load := ⟨4, native48836, (.ldr 19), 176⟩
def vmProc48836 : Proc Arg := ⟨4, source48836, (.ref 19), 176⟩
theorem checked48836 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native48836 (.ldr 19) =
      (vm calls (.ref 19) source48836 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native48836 (.ldr 19)
    source48836 (.ref 19) rfl rfl
#print axioms checked48836

def native49220 : List (Row Load) := [.pair .eq (.ldr 0) (.ldr 1), .pair .eq (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩]), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .eq (.ldr 5) (.wide 13107 []), .sel (.ldr 6) (.wide 3 []) (.wide 0 []), .sel (.ldr 3) (.wide 2 []) (.ldr 7), .sel (.ldr 2) (.wide 1 []) (.ldr 8)]
def source49220 : List (Row Arg) := [.pair .eq (.ref 0) (.ref 1), .pair .eq (.ref 0) (.imm 281474976710655), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 4) (.imm 65535), .pair .eq (.ref 5) (.imm 13107), .sel (.ref 6) (.imm 3) (.imm 0), .sel (.ref 3) (.imm 2) (.ref 7), .sel (.ref 2) (.imm 1) (.ref 8)]
def machineProc49220 : Proc Load := ⟨2, native49220, (.ldr 9), 96⟩
def vmProc49220 : Proc Arg := ⟨2, source49220, (.ref 9), 96⟩
theorem checked49220 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native49220 (.ldr 9) =
      (vm calls (.ref 9) source49220 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native49220 (.ldr 9)
    source49220 (.ref 9) rfl rfl
#print axioms checked49220

def native49424 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 2 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .eq (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 3 []), .pair .bit_and (.ldr 10) (.wide 1 []), .pair .eq (.ldr 11) (.wide 1 []), .sel (.ldr 9) (.ldr 12) (.wide 0 []), .sel (.ldr 6) (.ldr 13) (.wide 0 []), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .eq (.ldr 15) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 4 []), .pair .bit_and (.ldr 17) (.wide 1 []), .pair .eq (.ldr 18) (.wide 1 []), .sel (.ldr 16) (.ldr 19) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 8 []), .pair .bit_and (.ldr 21) (.wide 255 []), .pair .le (.ldr 22) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 16 []), .pair .bit_and (.ldr 24) (.wide 255 []), .pair .le (.ldr 25) (.wide 1 []), .sel (.ldr 23) (.ldr 26) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 28) (.wide 1 []), .pair .eq (.ldr 29) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 31) (.wide 1 []), .pair .eq (.ldr 32) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 5 []), .pair .bit_and (.ldr 34) (.wide 1 []), .pair .eq (.ldr 35) (.wide 1 []), .pair .lt (.ldr 2) (.wide 0 []), .pair .gt (.ldr 2) (.ldr 3), .sel (.ldr 38) (.wide 413 []) (.wide 200 []), .sel (.ldr 37) (.wide 400 []) (.ldr 39), .sel (.ldr 36) (.wide 400 []) (.ldr 40), .sel (.ldr 27) (.ldr 41) (.wide 400 []), .sel (.ldr 20) (.ldr 42) (.wide 400 []), .sel (.ldr 14) (.ldr 43) (.wide 400 []), .sel (.ldr 33) (.wide 505 []) (.ldr 44), .sel (.ldr 30) (.wide 400 []) (.ldr 45)]
def source49424 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 1), .pair .eq (.ref 5) (.imm 1), .pair .ushr (.ref 0) (.imm 2), .pair .bit_and (.ref 7) (.imm 1), .pair .eq (.ref 8) (.imm 1), .pair .ushr (.ref 0) (.imm 3), .pair .bit_and (.ref 10) (.imm 1), .pair .eq (.ref 11) (.imm 1), .sel (.ref 9) (.ref 12) (.imm 0), .sel (.ref 6) (.ref 13) (.imm 0), .pair .bit_and (.ref 1) (.imm 255), .pair .eq (.ref 15) (.imm 1), .pair .ushr (.ref 0) (.imm 4), .pair .bit_and (.ref 17) (.imm 1), .pair .eq (.ref 18) (.imm 1), .sel (.ref 16) (.ref 19) (.imm 0), .pair .ushr (.ref 1) (.imm 8), .pair .bit_and (.ref 21) (.imm 255), .pair .le (.ref 22) (.imm 1), .pair .ushr (.ref 1) (.imm 16), .pair .bit_and (.ref 24) (.imm 255), .pair .le (.ref 25) (.imm 1), .sel (.ref 23) (.ref 26) (.imm 0), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 28) (.imm 1), .pair .eq (.ref 29) (.imm 0), .pair .ushr (.ref 0) (.imm 1), .pair .bit_and (.ref 31) (.imm 1), .pair .eq (.ref 32) (.imm 0), .pair .ushr (.ref 0) (.imm 5), .pair .bit_and (.ref 34) (.imm 1), .pair .eq (.ref 35) (.imm 1), .pair .lt (.ref 2) (.imm 0), .pair .gt (.ref 2) (.ref 3), .sel (.ref 38) (.imm 413) (.imm 200), .sel (.ref 37) (.imm 400) (.ref 39), .sel (.ref 36) (.imm 400) (.ref 40), .sel (.ref 27) (.ref 41) (.imm 400), .sel (.ref 20) (.ref 42) (.imm 400), .sel (.ref 14) (.ref 43) (.imm 400), .sel (.ref 33) (.imm 505) (.ref 44), .sel (.ref 30) (.imm 400) (.ref 45)]
def machineProc49424 : Proc Load := ⟨4, native49424, (.ldr 46), 384⟩
def vmProc49424 : Proc Arg := ⟨4, source49424, (.ref 46), 384⟩
theorem checked49424 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 384 native49424 (.ldr 46) =
      (vm calls (.ref 46) source49424 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 384 native49424 (.ldr 46)
    source49424 (.ref 46) rfl rfl
#print axioms checked49424

def native50296 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .eq (.ldr 0) (.wide 4 []), .sel (.ldr 4) (.wide 3 [⟨1, 50176⟩]) (.wide 0 []), .sel (.ldr 3) (.wide 9 [⟨1, 33792⟩]) (.ldr 5), .sel (.ldr 2) (.wide 8 [⟨1, 33792⟩]) (.ldr 6), .sel (.ldr 1) (.wide 0 [⟨1, 33792⟩]) (.ldr 7)]
def source50296 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 0) (.imm 3), .pair .eq (.ref 0) (.imm 4), .sel (.ref 4) (.imm 3288334339) (.imm 0), .sel (.ref 3) (.imm 2214592521) (.ref 5), .sel (.ref 2) (.imm 2214592520) (.ref 6), .sel (.ref 1) (.imm 2214592512) (.ref 7)]
def machineProc50296 : Proc Load := ⟨1, native50296, (.ldr 8), 80⟩
def vmProc50296 : Proc Arg := ⟨1, source50296, (.ref 8), 80⟩
theorem checked50296 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native50296 (.ldr 8) =
      (vm calls (.ref 8) source50296 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native50296 (.ldr 8)
    source50296 (.ref 8) rfl rfl
#print axioms checked50296

def native50516 : List (Row Load) := [.pair .bit_or (.ldr 0) (.ldr 1), .pair .bit_or (.ldr 2) (.ldr 3), .pair .bit_or (.ldr 4) (.ldr 5), .pair .eq (.ldr 6) (.wide 0 []), .sel (.ldr 7) (.wide 1 []) (.wide 0 [])]
def source50516 : List (Row Arg) := [.pair .bit_or (.ref 0) (.ref 1), .pair .bit_or (.ref 2) (.ref 3), .pair .bit_or (.ref 4) (.ref 5), .pair .eq (.ref 6) (.imm 0), .sel (.ref 7) (.imm 1) (.imm 0)]
def machineProc50516 : Proc Load := ⟨4, native50516, (.ldr 8), 80⟩
def vmProc50516 : Proc Arg := ⟨4, source50516, (.ref 8), 80⟩
theorem checked50516 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native50516 (.ldr 8) =
      (vm calls (.ref 8) source50516 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native50516 (.ldr 8)
    source50516 (.ref 8) rfl rfl
#print axioms checked50516

def native50648 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 17 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 18 []), .pair .bit_and (.ldr 10) (.wide 255 []), .pair .ge (.ldr 5) (.wide 2 []), .pair .le (.ldr 5) (.wide 124 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 13) (.ldr 14) (.wide 0 []), .sel (.ldr 12) (.ldr 15) (.wide 0 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 0 [⟨1, 64⟩]), .sel (.ldr 17) (.ldr 18) (.wide 0 []), .pair .le (.ldr 2) (.ldr 3), .pair .eq (.ldr 9) (.wide 1 []), .pair .lt (.ldr 11) (.wide 255 []), .sel (.ldr 21) (.wide 1 []) (.ldr 22), .sel (.ldr 20) (.ldr 23) (.wide 0 []), .pair .eq (.ldr 9) (.wide 1 []), .sel (.ldr 25) (.wide 200 []) (.wide 201 []), .sel (.ldr 24) (.ldr 26) (.wide 507 []), .sel (.ldr 19) (.ldr 27) (.wide 413 []), .sel (.ldr 16) (.ldr 28) (.wide 400 [])]
def source50648 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 0) (.imm 17), .pair .bit_and (.ref 8) (.imm 1), .pair .ushr (.ref 0) (.imm 18), .pair .bit_and (.ref 10) (.imm 255), .pair .ge (.ref 5) (.imm 2), .pair .le (.ref 5) (.imm 124), .pair .eq (.ref 7) (.imm 1), .sel (.ref 13) (.ref 14) (.imm 0), .sel (.ref 12) (.ref 15) (.imm 0), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 4194304), .sel (.ref 17) (.ref 18) (.imm 0), .pair .le (.ref 2) (.ref 3), .pair .eq (.ref 9) (.imm 1), .pair .lt (.ref 11) (.imm 255), .sel (.ref 21) (.imm 1) (.ref 22), .sel (.ref 20) (.ref 23) (.imm 0), .pair .eq (.ref 9) (.imm 1), .sel (.ref 25) (.imm 200) (.imm 201), .sel (.ref 24) (.ref 26) (.imm 507), .sel (.ref 19) (.ref 27) (.imm 413), .sel (.ref 16) (.ref 28) (.imm 400)]
def machineProc50648 : Proc Load := ⟨4, native50648, (.ldr 29), 256⟩
def vmProc50648 : Proc Arg := ⟨4, source50648, (.ref 29), 256⟩
theorem checked50648 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 256 native50648 (.ldr 29) =
      (vm calls (.ref 29) source50648 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 256 native50648 (.ldr 29)
    source50648 (.ref 29) rfl rfl
#print axioms checked50648

def native51216 : List (Row Load) := [.pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 4) (.wide 1 []), .pair .bit_and (.ldr 4) (.ldr 5), .pair .eq (.ldr 6) (.wide 0 []), .pair .ge (.ldr 4) (.wide 3 []), .pair .le (.ldr 4) (.wide 65535 [⟨1, 255⟩]), .sel (.ldr 8) (.ldr 9) (.wide 0 []), .call 45640 [(.ldr 0)], .call 45640 [(.ldr 2)], .pair .bit_and (.ldr 11) (.ldr 12), .call 38660 [(.ldr 0), (.ldr 0), (.ldr 3)], .call 38660 [(.ldr 2), (.ldr 0), (.ldr 3)], .pair .bit_and (.ldr 14) (.ldr 15), .pair .bit_and (.ldr 13) (.ldr 16), .pair .eq (.ldr 17) (.wide 1 []), .pair .eq (.ldr 0) (.ldr 2), .sel (.ldr 19) (.wide 0 []) (.wide 1 []), .sel (.ldr 18) (.ldr 20) (.wide 0 []), .sel (.ldr 10) (.ldr 21) (.wide 0 []), .sel (.ldr 7) (.ldr 22) (.wide 0 [])]
def source51216 : List (Row Arg) := [.pair .bit_and (.ref 1) (.imm 4294967295), .pair .bit_xor (.ref 3) (.imm 4294967295), .pair .wadd (.ref 4) (.imm 1), .pair .bit_and (.ref 4) (.ref 5), .pair .eq (.ref 6) (.imm 0), .pair .ge (.ref 4) (.imm 3), .pair .le (.ref 4) (.imm 16777215), .sel (.ref 8) (.ref 9) (.imm 0), .call 45640 [(.ref 0)], .call 45640 [(.ref 2)], .pair .bit_and (.ref 11) (.ref 12), .call 38660 [(.ref 0), (.ref 0), (.ref 3)], .call 38660 [(.ref 2), (.ref 0), (.ref 3)], .pair .bit_and (.ref 14) (.ref 15), .pair .bit_and (.ref 13) (.ref 16), .pair .eq (.ref 17) (.imm 1), .pair .eq (.ref 0) (.ref 2), .sel (.ref 19) (.imm 0) (.imm 1), .sel (.ref 18) (.ref 20) (.imm 0), .sel (.ref 10) (.ref 21) (.imm 0), .sel (.ref 7) (.ref 22) (.imm 0)]
def machineProc51216 : Proc Load := ⟨3, native51216, (.ldr 23), 208⟩
def vmProc51216 : Proc Arg := ⟨3, source51216, (.ref 23), 208⟩
theorem checked51216 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native51216 (.ldr 23) =
      (vm calls (.ref 23) source51216 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native51216 (.ldr 23)
    source51216 (.ref 23) rfl rfl
#print axioms checked51216

def native51676 : List (Row Load) := [.pair .eq (.ldr 2) (.wide 43 []), .pair .eq (.ldr 2) (.wide 45 []), .pair .eq (.ldr 2) (.wide 47 []), .pair .eq (.ldr 2) (.wide 61 []), .pair .eq (.ldr 2) (.wide 95 []), .sel (.ldr 7) (.wide 1 []) (.wide 0 []), .sel (.ldr 6) (.wide 1 []) (.ldr 8), .sel (.ldr 5) (.wide 1 []) (.ldr 9), .sel (.ldr 4) (.wide 1 []) (.ldr 10), .sel (.ldr 3) (.wide 1 []) (.ldr 11), .call 56036 [(.ldr 2)], .pair .bit_or (.ldr 13) (.ldr 12), .call 27404 [(.ldr 2), (.wide 48 []), (.wide 57 [])], .call 27404 [(.ldr 2), (.wide 97 []), (.wide 102 [])], .pair .bit_or (.ldr 15) (.ldr 16), .pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 2) (.wide 105 []), .sel (.ldr 19) (.wide 1 []) (.wide 0 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 45 []), .sel (.ldr 22) (.wide 1 []) (.wide 0 []), .sel (.ldr 21) (.ldr 23) (.ldr 17), .sel (.ldr 18) (.ldr 20) (.ldr 24), .pair .eq (.ldr 0) (.wide 1 []), .sel (.ldr 26) (.ldr 14) (.ldr 25)]
def source51676 : List (Row Arg) := [.pair .eq (.ref 2) (.imm 43), .pair .eq (.ref 2) (.imm 45), .pair .eq (.ref 2) (.imm 47), .pair .eq (.ref 2) (.imm 61), .pair .eq (.ref 2) (.imm 95), .sel (.ref 7) (.imm 1) (.imm 0), .sel (.ref 6) (.imm 1) (.ref 8), .sel (.ref 5) (.imm 1) (.ref 9), .sel (.ref 4) (.imm 1) (.ref 10), .sel (.ref 3) (.imm 1) (.ref 11), .call 56036 [(.ref 2)], .pair .bit_or (.ref 13) (.ref 12), .call 27404 [(.ref 2), (.imm 48), (.imm 57)], .call 27404 [(.ref 2), (.imm 97), (.imm 102)], .pair .bit_or (.ref 15) (.ref 16), .pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 2) (.imm 105), .sel (.ref 19) (.imm 1) (.imm 0), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 45), .sel (.ref 22) (.imm 1) (.imm 0), .sel (.ref 21) (.ref 23) (.ref 17), .sel (.ref 18) (.ref 20) (.ref 24), .pair .eq (.ref 0) (.imm 1), .sel (.ref 26) (.ref 14) (.ref 25)]
def machineProc51676 : Proc Load := ⟨3, native51676, (.ldr 27), 240⟩
def vmProc51676 : Proc Arg := ⟨3, source51676, (.ref 27), 240⟩
theorem checked51676 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native51676 (.ldr 27) =
      (vm calls (.ref 27) source51676 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native51676 (.ldr 27)
    source51676 (.ref 27) rfl rfl
#print axioms checked51676

def native52248 : List (Row Load) := [.pair .bit_and (.ldr 1) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .eq (.ldr 5) (.wide 0 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .sel (.ldr 6) (.wide 2 []) (.wide 0 []), .sel (.ldr 8) (.ldr 9) (.wide 0 []), .sel (.ldr 7) (.wide 1 []) (.ldr 10), .sel (.ldr 4) (.ldr 11) (.wide 0 [])]
def source52248 : List (Row Arg) := [.pair .bit_and (.ref 1) (.imm 1), .pair .eq (.ref 3) (.imm 1), .pair .bit_and (.ref 2) (.imm 1), .pair .eq (.ref 5) (.imm 0), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 2), .sel (.ref 6) (.imm 2) (.imm 0), .sel (.ref 8) (.ref 9) (.imm 0), .sel (.ref 7) (.imm 1) (.ref 10), .sel (.ref 4) (.ref 11) (.imm 0)]
def machineProc52248 : Proc Load := ⟨3, native52248, (.ldr 12), 112⟩
def vmProc52248 : Proc Arg := ⟨3, source52248, (.ref 12), 112⟩
theorem checked52248 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native52248 (.ldr 12) =
      (vm calls (.ref 12) source52248 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native52248 (.ldr 12)
    source52248 (.ref 12) rfl rfl
#print axioms checked52248

def native52492 : List (Row Load) := [.pair .wadd (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 2) (.wide 65535 [])]
def source52492 : List (Row Arg) := [.pair .wadd (.ref 0) (.ref 1), .pair .bit_and (.ref 2) (.imm 65535)]
def machineProc52492 : Proc Load := ⟨2, native52492, (.ldr 3), 48⟩
def vmProc52492 : Proc Arg := ⟨2, source52492, (.ref 3), 48⟩
theorem checked52492 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native52492 (.ldr 3) =
      (vm calls (.ref 3) source52492 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native52492 (.ldr 3)
    source52492 (.ref 3) rfl rfl
#print axioms checked52492

def native52556 : List (Row Load) := [.pair .eq (.ldr 2) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 0 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 5) (.ldr 7) (.wide 0 []), .sel (.ldr 4) (.wide 1 []) (.ldr 8), .sel (.ldr 3) (.wide 0 []) (.ldr 9)]
def source52556 : List (Row Arg) := [.pair .eq (.ref 2) (.imm 1), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 0), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 5) (.ref 7) (.imm 0), .sel (.ref 4) (.imm 1) (.ref 8), .sel (.ref 3) (.imm 0) (.ref 9)]
def machineProc52556 : Proc Load := ⟨3, native52556, (.ldr 10), 96⟩
def vmProc52556 : Proc Arg := ⟨3, source52556, (.ref 10), 96⟩
theorem checked52556 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native52556 (.ldr 10) =
      (vm calls (.ref 10) source52556 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native52556 (.ldr 10)
    source52556 (.ref 10) rfl rfl
#print axioms checked52556

def native52768 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 63 []), .pair .ushr (.wide 0 [⟨2, 27898⟩, ⟨3, 1023⟩]) (.ldr 1), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .bit_and (.ldr 0) (.wide 63 []), .pair .ushr (.wide 65534 [⟨1, 51199⟩, ⟨2, 65535⟩, ⟨3, 22527⟩]) (.ldr 4), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .lt (.ldr 0) (.wide 0 []), .pair .lt (.ldr 0) (.wide 64 []), .pair .lt (.ldr 0) (.wide 128 []), .sel (.ldr 9) (.ldr 6) (.wide 0 []), .sel (.ldr 8) (.ldr 3) (.ldr 10), .sel (.ldr 7) (.wide 0 []) (.ldr 11)]
def source52768 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 63), .pair .ushr (.imm 288068722172624896) (.ref 1), .pair .bit_and (.ref 2) (.imm 1), .pair .bit_and (.ref 0) (.imm 63), .pair .ushr (.imm 6341068274398134270) (.ref 4), .pair .bit_and (.ref 5) (.imm 1), .pair .lt (.ref 0) (.imm 0), .pair .lt (.ref 0) (.imm 64), .pair .lt (.ref 0) (.imm 128), .sel (.ref 9) (.ref 6) (.imm 0), .sel (.ref 8) (.ref 3) (.ref 10), .sel (.ref 7) (.imm 0) (.ref 11)]
def machineProc52768 : Proc Load := ⟨1, native52768, (.ldr 12), 112⟩
def vmProc52768 : Proc Arg := ⟨1, source52768, (.ref 12), 112⟩
theorem checked52768 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native52768 (.ldr 12) =
      (vm calls (.ref 12) source52768 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native52768 (.ldr 12)
    source52768 (.ref 12) rfl rfl
#print axioms checked52768

def native53044 : List (Row Load) := [.call 45896 [(.ldr 0), (.ldr 1)], .call 45896 [(.ldr 2), (.ldr 3)], .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 32767 []), .pair .ushr (.ldr 2) (.wide 0 []), .pair .bit_and (.ldr 8) (.wide 32767 []), .pair .wsub (.ldr 9) (.ldr 7), .pair .bit_and (.ldr 10) (.wide 32767 []), .pair .gt (.ldr 11) (.wide 0 []), .pair .lt (.ldr 11) (.wide 16384 []), .sel (.ldr 12) (.ldr 13) (.wide 0 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 5) (.wide 1 []), .sel (.ldr 14) (.wide 2 []) (.wide 1 []), .sel (.ldr 16) (.ldr 17) (.wide 1 []), .pair .eq (.ldr 5) (.wide 1 []), .sel (.ldr 19) (.wide 2 []) (.wide 0 []), .sel (.ldr 15) (.ldr 18) (.ldr 20)]
def source53044 : List (Row Arg) := [.call 45896 [(.ref 0), (.ref 1)], .call 45896 [(.ref 2), (.ref 3)], .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 6) (.imm 32767), .pair .ushr (.ref 2) (.imm 0), .pair .bit_and (.ref 8) (.imm 32767), .pair .wsub (.ref 9) (.ref 7), .pair .bit_and (.ref 10) (.imm 32767), .pair .gt (.ref 11) (.imm 0), .pair .lt (.ref 11) (.imm 16384), .sel (.ref 12) (.ref 13) (.imm 0), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 5) (.imm 1), .sel (.ref 14) (.imm 2) (.imm 1), .sel (.ref 16) (.ref 17) (.imm 1), .pair .eq (.ref 5) (.imm 1), .sel (.ref 19) (.imm 2) (.imm 0), .sel (.ref 15) (.ref 18) (.ref 20)]
def machineProc53044 : Proc Load := ⟨4, native53044, (.ldr 21), 192⟩
def vmProc53044 : Proc Arg := ⟨4, source53044, (.ref 21), 192⟩
theorem checked53044 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native53044 (.ldr 21) =
      (vm calls (.ref 21) source53044 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native53044 (.ldr 21)
    source53044 (.ref 21) rfl rfl
#print axioms checked53044

def native53440 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 31 []), .pair .shl (.ldr 2) (.ldr 3), .pair .wsub (.wide 32 []) (.ldr 3), .pair .bit_and (.ldr 5) (.wide 31 []), .pair .ushr (.ldr 2) (.ldr 6), .pair .bit_or (.ldr 4) (.ldr 7), .pair .bit_and (.ldr 8) (.wide 65535 [⟨1, 65535⟩])]
def source53440 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 31), .pair .shl (.ref 2) (.ref 3), .pair .wsub (.imm 32) (.ref 3), .pair .bit_and (.ref 5) (.imm 31), .pair .ushr (.ref 2) (.ref 6), .pair .bit_or (.ref 4) (.ref 7), .pair .bit_and (.ref 8) (.imm 4294967295)]
def machineProc53440 : Proc Load := ⟨2, native53440, (.ldr 9), 96⟩
def vmProc53440 : Proc Arg := ⟨2, source53440, (.ref 9), 96⟩
theorem checked53440 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native53440 (.ldr 9) =
      (vm calls (.ref 9) source53440 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native53440 (.ldr 9)
    source53440 (.ref 9) rfl rfl
#print axioms checked53440

def native53608 : List (Row Load) := [.pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 7 []), .sel (.ldr 3) (.ldr 4) (.wide 0 []), .pair .ushr (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 5) (.ldr 8) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 10) (.wide 200 []) (.wide 500 []), .sel (.ldr 9) (.ldr 11) (.wide 404 [])]
def source53608 : List (Row Arg) := [.pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 7), .sel (.ref 3) (.ref 4) (.imm 0), .pair .ushr (.ref 0) (.ref 1), .pair .bit_and (.ref 6) (.imm 1), .pair .eq (.ref 7) (.imm 1), .sel (.ref 5) (.ref 8) (.imm 0), .pair .eq (.ref 2) (.imm 1), .sel (.ref 10) (.imm 200) (.imm 500), .sel (.ref 9) (.ref 11) (.imm 404)]
def machineProc53608 : Proc Load := ⟨3, native53608, (.ldr 12), 112⟩
def vmProc53608 : Proc Arg := ⟨3, source53608, (.ref 12), 112⟩
theorem checked53608 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native53608 (.ldr 12) =
      (vm calls (.ref 12) source53608 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native53608 (.ldr 12)
    source53608 (.ref 12) rfl rfl
#print axioms checked53608

def native53852 : List (Row Load) := [.call 30696 [(.ldr 0), (.ldr 1)], .call 30696 [(.ldr 3), (.ldr 2)]]
def source53852 : List (Row Arg) := [.call 30696 [(.ref 0), (.ref 1)], .call 30696 [(.ref 3), (.ref 2)]]
def machineProc53852 : Proc Load := ⟨3, native53852, (.ldr 4), 48⟩
def vmProc53852 : Proc Arg := ⟨3, source53852, (.ref 4), 48⟩
theorem checked53852 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native53852 (.ldr 4) =
      (vm calls (.ref 4) source53852 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native53852 (.ldr 4)
    source53852 (.ref 4) rfl rfl
#print axioms checked53852

def native53928 : List (Row Load) := [.pair .bit_and (.ldr 2) (.wide 7 []), .call 57072 [(.ldr 0)], .call 27528 [(.ldr 4), (.ldr 1), (.ldr 3)], .pair .eq (.ldr 5) (.wide 200 []), .call 57072 [(.wide 33 [])], .call 27528 [(.ldr 7), (.ldr 1), (.ldr 3)], .pair .eq (.ldr 8) (.wide 200 []), .call 57072 [(.wide 35 [])], .call 27528 [(.ldr 10), (.ldr 1), (.ldr 3)], .pair .eq (.ldr 11) (.wide 200 []), .pair .eq (.ldr 0) (.wide 22 []), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 9) (.wide 1 []) (.ldr 14), .sel (.ldr 13) (.ldr 15) (.wide 0 []), .sel (.ldr 6) (.wide 1 []) (.ldr 16)]
def source53928 : List (Row Arg) := [.pair .bit_and (.ref 2) (.imm 7), .call 57072 [(.ref 0)], .call 27528 [(.ref 4), (.ref 1), (.ref 3)], .pair .eq (.ref 5) (.imm 200), .call 57072 [(.imm 33)], .call 27528 [(.ref 7), (.ref 1), (.ref 3)], .pair .eq (.ref 8) (.imm 200), .call 57072 [(.imm 35)], .call 27528 [(.ref 10), (.ref 1), (.ref 3)], .pair .eq (.ref 11) (.imm 200), .pair .eq (.ref 0) (.imm 22), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 9) (.imm 1) (.ref 14), .sel (.ref 13) (.ref 15) (.imm 0), .sel (.ref 6) (.imm 1) (.ref 16)]
def machineProc53928 : Proc Load := ⟨3, native53928, (.ldr 17), 160⟩
def vmProc53928 : Proc Arg := ⟨3, source53928, (.ref 17), 160⟩
theorem checked53928 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native53928 (.ldr 17) =
      (vm calls (.ref 17) source53928 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native53928 (.ldr 17)
    source53928 (.ref 17) rfl rfl
#print axioms checked53928

def native54276 : List (Row Load) := [.pair .ushr (.ldr 3) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .ushr (.ldr 3) (.wide 1 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .eq (.ldr 8) (.wide 1 []), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 9) (.wide 0 []) (.wide 3 []), .pair .bit_or (.ldr 11) (.wide 2048 []), .sel (.ldr 9) (.wide 0 []) (.wide 3 []), .sel (.ldr 10) (.ldr 12) (.ldr 13), .pair .bit_or (.ldr 0) (.wide 2048 []), .sel (.ldr 10) (.ldr 15) (.ldr 0), .sel (.ldr 10) (.wide 1283 []) (.wide 2 []), .pair .gt (.ldr 2) (.wide 0 []), .pair .bit_or (.ldr 0) (.wide 768 []), .pair .eq (.ldr 0) (.wide 3 []), .sel (.ldr 20) (.wide 256 []) (.wide 1026 []), .sel (.ldr 6) (.ldr 19) (.ldr 21), .pair .eq (.ldr 0) (.wide 3 []), .sel (.ldr 23) (.ldr 14) (.ldr 17), .sel (.ldr 6) (.ldr 16) (.ldr 24), .sel (.ldr 18) (.ldr 22) (.ldr 25)]
def source54276 : List (Row Arg) := [.pair .ushr (.ref 3) (.imm 0), .pair .bit_and (.ref 4) (.imm 1), .pair .eq (.ref 5) (.imm 1), .pair .ushr (.ref 3) (.imm 1), .pair .bit_and (.ref 7) (.imm 1), .pair .eq (.ref 8) (.imm 1), .pair .eq (.ref 1) (.imm 1), .sel (.ref 9) (.imm 0) (.imm 3), .pair .bit_or (.ref 11) (.imm 2048), .sel (.ref 9) (.imm 0) (.imm 3), .sel (.ref 10) (.ref 12) (.ref 13), .pair .bit_or (.ref 0) (.imm 2048), .sel (.ref 10) (.ref 15) (.ref 0), .sel (.ref 10) (.imm 1283) (.imm 2), .pair .gt (.ref 2) (.imm 0), .pair .bit_or (.ref 0) (.imm 768), .pair .eq (.ref 0) (.imm 3), .sel (.ref 20) (.imm 256) (.imm 1026), .sel (.ref 6) (.ref 19) (.ref 21), .pair .eq (.ref 0) (.imm 3), .sel (.ref 23) (.ref 14) (.ref 17), .sel (.ref 6) (.ref 16) (.ref 24), .sel (.ref 18) (.ref 22) (.ref 25)]
def machineProc54276 : Proc Load := ⟨4, native54276, (.ldr 26), 224⟩
def vmProc54276 : Proc Arg := ⟨4, source54276, (.ref 26), 224⟩
theorem checked54276 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native54276 (.ldr 26) =
      (vm calls (.ref 26) source54276 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native54276 (.ldr 26)
    source54276 (.ref 26) rfl rfl
#print axioms checked54276

def native54788 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .bit_or (.ldr 1) (.ldr 2), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 6) (.wide 1 []), .pair .eq (.ldr 7) (.wide 0 []), .pair .gt (.ldr 3) (.wide 0 []), .sel (.ldr 11) (.wide 1 []) (.wide 0 []), .sel (.ldr 10) (.ldr 12) (.wide 0 []), .sel (.ldr 9) (.ldr 13) (.wide 0 []), .sel (.ldr 8) (.ldr 14) (.wide 0 [])]
def source54788 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 1), .pair .ushr (.ref 0) (.imm 1), .pair .bit_and (.ref 5) (.imm 1), .pair .bit_or (.ref 1) (.ref 2), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 6) (.imm 1), .pair .eq (.ref 7) (.imm 0), .pair .gt (.ref 3) (.imm 0), .sel (.ref 11) (.imm 1) (.imm 0), .sel (.ref 10) (.ref 12) (.imm 0), .sel (.ref 9) (.ref 13) (.imm 0), .sel (.ref 8) (.ref 14) (.imm 0)]
def machineProc54788 : Proc Load := ⟨4, native54788, (.ldr 15), 144⟩
def vmProc54788 : Proc Arg := ⟨4, source54788, (.ref 15), 144⟩
theorem checked54788 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native54788 (.ldr 15) =
      (vm calls (.ref 15) source54788 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native54788 (.ldr 15)
    source54788 (.ref 15) rfl rfl
#print axioms checked54788

def native55068 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 9 []), .pair .lt (.ldr 0) (.wide 32 []), .pair .eq (.ldr 0) (.wide 127 []), .pair .lt (.ldr 0) (.wide 256 []), .sel (.ldr 4) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.wide 0 []) (.ldr 5), .sel (.ldr 2) (.wide 0 []) (.ldr 6), .sel (.ldr 1) (.wide 1 []) (.ldr 7)]
def source55068 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 9), .pair .lt (.ref 0) (.imm 32), .pair .eq (.ref 0) (.imm 127), .pair .lt (.ref 0) (.imm 256), .sel (.ref 4) (.imm 1) (.imm 0), .sel (.ref 3) (.imm 0) (.ref 5), .sel (.ref 2) (.imm 0) (.ref 6), .sel (.ref 1) (.imm 1) (.ref 7)]
def machineProc55068 : Proc Load := ⟨1, native55068, (.ldr 8), 80⟩
def vmProc55068 : Proc Arg := ⟨1, source55068, (.ref 8), 80⟩
theorem checked55068 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native55068 (.ldr 8) =
      (vm calls (.ref 8) source55068 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native55068 (.ldr 8)
    source55068 (.ref 8) rfl rfl
#print axioms checked55068

def native55272 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 0 []), .pair .ge (.ldr 0) (.wide 0 [⟨2, 1⟩]), .sel (.ldr 2) (.wide 1 []) (.wide 0 []), .sel (.ldr 1) (.wide 2 []) (.ldr 3)]
def source55272 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 0), .pair .ge (.ref 0) (.imm 4294967296), .sel (.ref 2) (.imm 1) (.imm 0), .sel (.ref 1) (.imm 2) (.ref 3)]
def machineProc55272 : Proc Load := ⟨1, native55272, (.ldr 4), 48⟩
def vmProc55272 : Proc Arg := ⟨1, source55272, (.ref 4), 48⟩
theorem checked55272 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native55272 (.ldr 4) =
      (vm calls (.ref 4) source55272 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native55272 (.ldr 4)
    source55272 (.ref 4) rfl rfl
#print axioms checked55272

def native55392 : List (Row Load) := [.pair .wadd (.ldr 0) (.wide 1 []), .pair .le (.ldr 3) (.ldr 1), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 5) (.wide 2 []) (.wide 3 []), .sel (.ldr 4) (.wide 1 []) (.ldr 6)]
def source55392 : List (Row Arg) := [.pair .wadd (.ref 0) (.imm 1), .pair .le (.ref 3) (.ref 1), .pair .eq (.ref 2) (.imm 1), .sel (.ref 5) (.imm 2) (.imm 3), .sel (.ref 4) (.imm 1) (.ref 6)]
def machineProc55392 : Proc Load := ⟨3, native55392, (.ldr 7), 80⟩
def vmProc55392 : Proc Arg := ⟨3, source55392, (.ref 7), 80⟩
theorem checked55392 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native55392 (.ldr 7) =
      (vm calls (.ref 7) source55392 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native55392 (.ldr 7)
    source55392 (.ref 7) rfl rfl
#print axioms checked55392

def native55532 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 56 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 40 []), .pair .bit_and (.ldr 6) (.wide 65535 []), .pair .bit_xor (.ldr 1) (.ldr 2), .pair .eq (.ldr 5) (.wide 1 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .eq (.ldr 7) (.ldr 10), .pair .eq (.ldr 8) (.wide 0 []), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 11) (.ldr 13) (.wide 0 []), .sel (.ldr 9) (.ldr 14) (.wide 0 [])]
def source55532 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 56), .pair .bit_and (.ref 4) (.imm 1), .pair .ushr (.ref 0) (.imm 40), .pair .bit_and (.ref 6) (.imm 65535), .pair .bit_xor (.ref 1) (.ref 2), .pair .eq (.ref 5) (.imm 1), .pair .bit_and (.ref 3) (.imm 65535), .pair .eq (.ref 7) (.ref 10), .pair .eq (.ref 8) (.imm 0), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 11) (.ref 13) (.imm 0), .sel (.ref 9) (.ref 14) (.imm 0)]
def machineProc55532 : Proc Load := ⟨4, native55532, (.ldr 15), 144⟩
def vmProc55532 : Proc Arg := ⟨4, source55532, (.ref 15), 144⟩
theorem checked55532 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native55532 (.ldr 15) =
      (vm calls (.ref 15) source55532 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native55532 (.ldr 15)
    source55532 (.ref 15) rfl rfl
#print axioms checked55532

def native55800 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 3) (.wide 1 []) (.wide 0 []), .sel (.ldr 2) (.ldr 4) (.wide 0 [])]
def source55800 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 1), .sel (.ref 3) (.imm 1) (.imm 0), .sel (.ref 2) (.ref 4) (.imm 0)]
def machineProc55800 : Proc Load := ⟨2, native55800, (.ldr 5), 64⟩
def vmProc55800 : Proc Arg := ⟨2, source55800, (.ref 5), 64⟩
theorem checked55800 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native55800 (.ldr 5) =
      (vm calls (.ref 5) source55800 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native55800 (.ldr 5)
    source55800 (.ref 5) rfl rfl
#print axioms checked55800

def native55920 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 1 []), .pair .gt (.ldr 0) (.wide 6 []), .sel (.ldr 2) (.wide 0 []) (.ldr 0), .sel (.ldr 1) (.wide 0 []) (.ldr 3)]
def source55920 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 1), .pair .gt (.ref 0) (.imm 6), .sel (.ref 2) (.imm 0) (.ref 0), .sel (.ref 1) (.imm 0) (.ref 3)]
def machineProc55920 : Proc Load := ⟨1, native55920, (.ldr 4), 48⟩
def vmProc55920 : Proc Arg := ⟨1, source55920, (.ref 4), 48⟩
theorem checked55920 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native55920 (.ldr 4) =
      (vm calls (.ref 4) source55920 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native55920 (.ldr 4)
    source55920 (.ref 4) rfl rfl
#print axioms checked55920

def native56036 : List (Row Load) := [.call 39388 [(.ldr 0)], .call 27404 [(.ldr 1), (.wide 97 []), (.wide 122 [])], .call 27404 [(.ldr 1), (.wide 48 []), (.wide 57 [])], .pair .bit_or (.ldr 2) (.ldr 3)]
def source56036 : List (Row Arg) := [.call 39388 [(.ref 0)], .call 27404 [(.ref 1), (.imm 97), (.imm 122)], .call 27404 [(.ref 1), (.imm 48), (.imm 57)], .pair .bit_or (.ref 2) (.ref 3)]
def machineProc56036 : Proc Load := ⟨1, native56036, (.ldr 4), 48⟩
def vmProc56036 : Proc Arg := ⟨1, source56036, (.ref 4), 48⟩
theorem checked56036 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native56036 (.ldr 4) =
      (vm calls (.ref 4) source56036 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native56036 (.ldr 4)
    source56036 (.ref 4) rfl rfl
#print axioms checked56036

def native56144 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 4) (.wide 16 []) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 6) (.wide 32 []) (.wide 0 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 8) (.wide 128 []) (.wide 0 []), .pair .bit_or (.wide 15 []) (.ldr 5), .pair .bit_or (.ldr 7) (.ldr 9), .pair .bit_or (.ldr 10) (.ldr 11), .pair .eq (.ldr 0) (.wide 200 []), .pair .bit_or (.ldr 12) (.wide 64 []), .pair .eq (.ldr 0) (.wide 201 []), .pair .bit_or (.ldr 12) (.wide 96 []), .pair .eq (.ldr 0) (.wide 204 []), .pair .bit_or (.ldr 12) (.wide 96 []), .pair .eq (.ldr 0) (.wide 301 []), .pair .eq (.ldr 0) (.wide 304 []), .pair .bit_or (.ldr 12) (.wide 96 []), .sel (.ldr 20) (.ldr 12) (.ldr 21), .sel (.ldr 19) (.ldr 12) (.ldr 22), .sel (.ldr 17) (.ldr 18) (.ldr 23), .sel (.ldr 15) (.ldr 16) (.ldr 24), .sel (.ldr 13) (.ldr 14) (.ldr 25)]
def source56144 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 1), .sel (.ref 4) (.imm 16) (.imm 0), .pair .eq (.ref 2) (.imm 1), .sel (.ref 6) (.imm 32) (.imm 0), .pair .eq (.ref 3) (.imm 1), .sel (.ref 8) (.imm 128) (.imm 0), .pair .bit_or (.imm 15) (.ref 5), .pair .bit_or (.ref 7) (.ref 9), .pair .bit_or (.ref 10) (.ref 11), .pair .eq (.ref 0) (.imm 200), .pair .bit_or (.ref 12) (.imm 64), .pair .eq (.ref 0) (.imm 201), .pair .bit_or (.ref 12) (.imm 96), .pair .eq (.ref 0) (.imm 204), .pair .bit_or (.ref 12) (.imm 96), .pair .eq (.ref 0) (.imm 301), .pair .eq (.ref 0) (.imm 304), .pair .bit_or (.ref 12) (.imm 96), .sel (.ref 20) (.ref 12) (.ref 21), .sel (.ref 19) (.ref 12) (.ref 22), .sel (.ref 17) (.ref 18) (.ref 23), .sel (.ref 15) (.ref 16) (.ref 24), .sel (.ref 13) (.ref 14) (.ref 25)]
def machineProc56144 : Proc Load := ⟨4, native56144, (.ldr 26), 224⟩
def vmProc56144 : Proc Arg := ⟨4, source56144, (.ref 26), 224⟩
theorem checked56144 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native56144 (.ldr 26) =
      (vm calls (.ref 26) source56144 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native56144 (.ldr 26)
    source56144 (.ref 26) rfl rfl
#print axioms checked56144

def native56648 : List (Row Load) := [.pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 4) (.wide 2 []) (.wide 0 []), .pair .le (.ldr 0) (.wide 31 []), .pair .eq (.ldr 0) (.wide 39 []), .pair .eq (.ldr 0) (.wide 57 []), .sel (.ldr 8) (.wide 57 []) (.wide 0 []), .sel (.ldr 7) (.wide 39 []) (.ldr 9), .sel (.ldr 6) (.ldr 0) (.ldr 10), .call 57072 [(.ldr 11)], .call 17568 [(.ldr 2), (.wide 9 []), (.ldr 1), (.wide 0 [])], .pair .bit_or (.ldr 5) (.wide 4 []), .call 27528 [(.ldr 12), (.ldr 13), (.ldr 14)], .pair .bit_and (.ldr 15) (.wide 65535 [])]
def source56648 : List (Row Arg) := [.pair .eq (.ref 3) (.imm 1), .sel (.ref 4) (.imm 2) (.imm 0), .pair .le (.ref 0) (.imm 31), .pair .eq (.ref 0) (.imm 39), .pair .eq (.ref 0) (.imm 57), .sel (.ref 8) (.imm 57) (.imm 0), .sel (.ref 7) (.imm 39) (.ref 9), .sel (.ref 6) (.ref 0) (.ref 10), .call 57072 [(.ref 11)], .call 17568 [(.ref 2), (.imm 9), (.ref 1), (.imm 0)], .pair .bit_or (.ref 5) (.imm 4), .call 27528 [(.ref 12), (.ref 13), (.ref 14)], .pair .bit_and (.ref 15) (.imm 65535)]
def machineProc56648 : Proc Load := ⟨4, native56648, (.ldr 16), 144⟩
def vmProc56648 : Proc Arg := ⟨4, source56648, (.ref 16), 144⟩
theorem checked56648 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native56648 (.ldr 16) =
      (vm calls (.ref 16) source56648 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native56648 (.ldr 16)
    source56648 (.ref 16) rfl rfl
#print axioms checked56648

def native56964 : List (Row Load) := [.pair .wadd (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 2) (.wide 0 []), .sel (.ldr 3) (.wide 1 []) (.ldr 2)]
def source56964 : List (Row Arg) := [.pair .wadd (.ref 0) (.imm 1), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .eq (.ref 2) (.imm 0), .sel (.ref 3) (.imm 1) (.ref 2)]
def machineProc56964 : Proc Load := ⟨1, native56964, (.ldr 4), 48⟩
def vmProc56964 : Proc Arg := ⟨1, source56964, (.ref 4), 48⟩
theorem checked56964 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native56964 (.ldr 4) =
      (vm calls (.ref 4) source56964 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native56964 (.ldr 4)
    source56964 (.ref 4) rfl rfl
#print axioms checked56964

def native57072 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .call 8272 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 2 []), .call 8272 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 3 []), .call 8272 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 4 []), .call 8272 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 5 []), .call 8272 [(.wide 0 []), (.wide 0 []), (.wide 6 [])], .pair .eq (.ldr 0) (.wide 6 []), .call 8272 [(.wide 1 []), (.wide 1 []), (.wide 128 [])], .pair .eq (.ldr 0) (.wide 7 []), .call 8272 [(.wide 1 []), (.wide 1 []), (.wide 128 [])], .pair .eq (.ldr 0) (.wide 8 []), .call 8272 [(.wide 1 []), (.wide 2 []), (.wide 144 [])], .pair .eq (.ldr 0) (.wide 9 []), .call 8272 [(.wide 1 []), (.wide 2 []), (.wide 144 [])], .pair .eq (.ldr 0) (.wide 10 []), .call 8272 [(.wide 128 []), (.wide 64 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 11 []), .call 8272 [(.wide 187 []), (.wide 8 []), (.wide 240 [])], .pair .eq (.ldr 0) (.wide 12 []), .call 8272 [(.wide 1 []), (.wide 2 []), (.wide 144 [])], .pair .eq (.ldr 0) (.wide 13 []), .call 8272 [(.wide 4 []), (.wide 8 []), (.wide 48 [])], .pair .eq (.ldr 0) (.wide 14 []), .call 8272 [(.wide 39 []), (.wide 72 []), (.wide 48 [])], .pair .eq (.ldr 0) (.wide 15 []), .call 8272 [(.wide 2 []), (.wide 1 []), (.wide 128 [])], .pair .eq (.ldr 0) (.wide 16 []), .call 8272 [(.wide 2 []), (.wide 2 []), (.wide 144 [])], .pair .eq (.ldr 0) (.wide 17 []), .call 8272 [(.wide 32 []), (.wide 4 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 18 []), .call 8272 [(.wide 16 []), (.wide 64 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 19 []), .call 8272 [(.wide 128 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 20 []), .call 8272 [(.wide 128 []), (.wide 128 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 21 []), .call 8272 [(.wide 255 []), (.wide 1 []), (.wide 192 [])], .pair .eq (.ldr 0) (.wide 22 []), .call 8272 [(.wide 8 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 23 []), .call 8272 [(.wide 32 []), (.wide 4 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 24 []), .call 8272 [(.wide 64 []), (.wide 2 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 25 []), .call 8272 [(.wide 2 []), (.wide 1 []), (.wide 128 [])], .pair .eq (.ldr 0) (.wide 26 []), .call 8272 [(.wide 8 []), (.wide 66 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 27 []), .call 8272 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 28 []), .call 8272 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 29 []), .call 8272 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 30 []), .call 8272 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 31 []), .call 8272 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 32 []), .call 8272 [(.wide 0 []), (.wide 8 []), (.wide 176 [])], .pair .eq (.ldr 0) (.wide 33 []), .call 8272 [(.wide 8 []), (.wide 256 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 34 []), .call 8272 [(.wide 8 []), (.wide 256 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 35 []), .call 8272 [(.wide 8 []), (.wide 64 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 36 []), .call 8272 [(.wide 0 []), (.wide 0 []), (.wide 17 [])], .pair .eq (.ldr 0) (.wide 37 []), .call 8272 [(.wide 0 []), (.wide 0 []), (.wide 25 [])], .pair .eq (.ldr 0) (.wide 38 []), .call 8272 [(.wide 16 []), (.wide 64 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 39 []), .call 8272 [(.wide 1 []), (.wide 3 []), (.wide 144 [])], .pair .eq (.ldr 0) (.wide 40 []), .call 8272 [(.wide 1 []), (.wide 1 []), (.wide 128 [])], .pair .eq (.ldr 0) (.wide 41 []), .call 8272 [(.wide 2 []), (.wide 1 []), (.wide 128 [])], .pair .eq (.ldr 0) (.wide 42 []), .call 8272 [(.wide 4 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 43 []), .call 8272 [(.wide 8 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 44 []), .call 8272 [(.wide 16 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 45 []), .call 8272 [(.wide 32 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 46 []), .call 8272 [(.wide 64 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 47 []), .call 8272 [(.wide 128 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 48 []), .call 8272 [(.wide 5 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 49 []), .call 8272 [(.wide 6 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 50 []), .call 8272 [(.wide 0 []), (.wide 2 []), (.wide 144 [])], .pair .eq (.ldr 0) (.wide 51 []), .call 8272 [(.wide 32 []), (.wide 4 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 52 []), .call 8272 [(.wide 0 []), (.wide 0 []), (.wide 6 [])], .pair .eq (.ldr 0) (.wide 53 []), .call 8272 [(.wide 32 []), (.wide 64 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 54 []), .call 8272 [(.wide 64 []), (.wide 4 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 55 []), .call 8272 [(.wide 1 []), (.wide 72 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 56 []), .call 8272 [(.wide 255 []), (.wide 0 []), (.wide 80 [])], .pair .eq (.ldr 0) (.wide 57 []), .call 8272 [(.wide 1 []), (.wide 1 []), (.wide 128 [])], .sel (.ldr 113) (.ldr 114) (.wide 0 []), .sel (.ldr 111) (.ldr 112) (.ldr 115), .sel (.ldr 109) (.ldr 110) (.ldr 116), .sel (.ldr 107) (.ldr 108) (.ldr 117), .sel (.ldr 105) (.ldr 106) (.ldr 118), .sel (.ldr 103) (.ldr 104) (.ldr 119), .sel (.ldr 101) (.ldr 102) (.ldr 120), .sel (.ldr 99) (.ldr 100) (.ldr 121), .sel (.ldr 97) (.ldr 98) (.ldr 122), .sel (.ldr 95) (.ldr 96) (.ldr 123), .sel (.ldr 93) (.ldr 94) (.ldr 124), .sel (.ldr 91) (.ldr 92) (.ldr 125), .sel (.ldr 89) (.ldr 90) (.ldr 126), .sel (.ldr 87) (.ldr 88) (.ldr 127), .sel (.ldr 85) (.ldr 86) (.ldr 128), .sel (.ldr 83) (.ldr 84) (.ldr 129), .sel (.ldr 81) (.ldr 82) (.ldr 130), .sel (.ldr 79) (.ldr 80) (.ldr 131), .sel (.ldr 77) (.ldr 78) (.ldr 132), .sel (.ldr 75) (.ldr 76) (.ldr 133), .sel (.ldr 73) (.ldr 74) (.ldr 134), .sel (.ldr 71) (.ldr 72) (.ldr 135), .sel (.ldr 69) (.ldr 70) (.ldr 136), .sel (.ldr 67) (.ldr 68) (.ldr 137), .sel (.ldr 65) (.ldr 66) (.ldr 138), .sel (.ldr 63) (.ldr 64) (.ldr 139), .sel (.ldr 61) (.ldr 62) (.ldr 140), .sel (.ldr 59) (.ldr 60) (.ldr 141), .sel (.ldr 57) (.ldr 58) (.ldr 142), .sel (.ldr 55) (.ldr 56) (.ldr 143), .sel (.ldr 53) (.ldr 54) (.ldr 144), .sel (.ldr 51) (.ldr 52) (.ldr 145), .sel (.ldr 49) (.ldr 50) (.ldr 146), .sel (.ldr 47) (.ldr 48) (.ldr 147), .sel (.ldr 45) (.ldr 46) (.ldr 148), .sel (.ldr 43) (.ldr 44) (.ldr 149), .sel (.ldr 41) (.ldr 42) (.ldr 150), .sel (.ldr 39) (.ldr 40) (.ldr 151), .sel (.ldr 37) (.ldr 38) (.ldr 152), .sel (.ldr 35) (.ldr 36) (.ldr 153), .sel (.ldr 33) (.ldr 34) (.ldr 154), .sel (.ldr 31) (.ldr 32) (.ldr 155), .sel (.ldr 29) (.ldr 30) (.ldr 156), .sel (.ldr 27) (.ldr 28) (.ldr 157), .sel (.ldr 25) (.ldr 26) (.ldr 158), .sel (.ldr 23) (.ldr 24) (.ldr 159), .sel (.ldr 21) (.ldr 22) (.ldr 160), .sel (.ldr 19) (.ldr 20) (.ldr 161), .sel (.ldr 17) (.ldr 18) (.ldr 162), .sel (.ldr 15) (.ldr 16) (.ldr 163), .sel (.ldr 13) (.ldr 14) (.ldr 164), .sel (.ldr 11) (.ldr 12) (.ldr 165), .sel (.ldr 9) (.ldr 10) (.ldr 166), .sel (.ldr 7) (.ldr 8) (.ldr 167), .sel (.ldr 5) (.ldr 6) (.ldr 168), .sel (.ldr 3) (.ldr 4) (.ldr 169), .sel (.ldr 1) (.ldr 2) (.ldr 170)]
def source57072 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .call 8272 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 2), .call 8272 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 3), .call 8272 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 4), .call 8272 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 5), .call 8272 [(.imm 0), (.imm 0), (.imm 6)], .pair .eq (.ref 0) (.imm 6), .call 8272 [(.imm 1), (.imm 1), (.imm 128)], .pair .eq (.ref 0) (.imm 7), .call 8272 [(.imm 1), (.imm 1), (.imm 128)], .pair .eq (.ref 0) (.imm 8), .call 8272 [(.imm 1), (.imm 2), (.imm 144)], .pair .eq (.ref 0) (.imm 9), .call 8272 [(.imm 1), (.imm 2), (.imm 144)], .pair .eq (.ref 0) (.imm 10), .call 8272 [(.imm 128), (.imm 64), (.imm 16)], .pair .eq (.ref 0) (.imm 11), .call 8272 [(.imm 187), (.imm 8), (.imm 240)], .pair .eq (.ref 0) (.imm 12), .call 8272 [(.imm 1), (.imm 2), (.imm 144)], .pair .eq (.ref 0) (.imm 13), .call 8272 [(.imm 4), (.imm 8), (.imm 48)], .pair .eq (.ref 0) (.imm 14), .call 8272 [(.imm 39), (.imm 72), (.imm 48)], .pair .eq (.ref 0) (.imm 15), .call 8272 [(.imm 2), (.imm 1), (.imm 128)], .pair .eq (.ref 0) (.imm 16), .call 8272 [(.imm 2), (.imm 2), (.imm 144)], .pair .eq (.ref 0) (.imm 17), .call 8272 [(.imm 32), (.imm 4), (.imm 16)], .pair .eq (.ref 0) (.imm 18), .call 8272 [(.imm 16), (.imm 64), (.imm 16)], .pair .eq (.ref 0) (.imm 19), .call 8272 [(.imm 128), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 20), .call 8272 [(.imm 128), (.imm 128), (.imm 16)], .pair .eq (.ref 0) (.imm 21), .call 8272 [(.imm 255), (.imm 1), (.imm 192)], .pair .eq (.ref 0) (.imm 22), .call 8272 [(.imm 8), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 23), .call 8272 [(.imm 32), (.imm 4), (.imm 16)], .pair .eq (.ref 0) (.imm 24), .call 8272 [(.imm 64), (.imm 2), (.imm 16)], .pair .eq (.ref 0) (.imm 25), .call 8272 [(.imm 2), (.imm 1), (.imm 128)], .pair .eq (.ref 0) (.imm 26), .call 8272 [(.imm 8), (.imm 66), (.imm 16)], .pair .eq (.ref 0) (.imm 27), .call 8272 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 28), .call 8272 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 29), .call 8272 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 30), .call 8272 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 31), .call 8272 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 32), .call 8272 [(.imm 0), (.imm 8), (.imm 176)], .pair .eq (.ref 0) (.imm 33), .call 8272 [(.imm 8), (.imm 256), (.imm 16)], .pair .eq (.ref 0) (.imm 34), .call 8272 [(.imm 8), (.imm 256), (.imm 16)], .pair .eq (.ref 0) (.imm 35), .call 8272 [(.imm 8), (.imm 64), (.imm 16)], .pair .eq (.ref 0) (.imm 36), .call 8272 [(.imm 0), (.imm 0), (.imm 17)], .pair .eq (.ref 0) (.imm 37), .call 8272 [(.imm 0), (.imm 0), (.imm 25)], .pair .eq (.ref 0) (.imm 38), .call 8272 [(.imm 16), (.imm 64), (.imm 16)], .pair .eq (.ref 0) (.imm 39), .call 8272 [(.imm 1), (.imm 3), (.imm 144)], .pair .eq (.ref 0) (.imm 40), .call 8272 [(.imm 1), (.imm 1), (.imm 128)], .pair .eq (.ref 0) (.imm 41), .call 8272 [(.imm 2), (.imm 1), (.imm 128)], .pair .eq (.ref 0) (.imm 42), .call 8272 [(.imm 4), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 43), .call 8272 [(.imm 8), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 44), .call 8272 [(.imm 16), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 45), .call 8272 [(.imm 32), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 46), .call 8272 [(.imm 64), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 47), .call 8272 [(.imm 128), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 48), .call 8272 [(.imm 5), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 49), .call 8272 [(.imm 6), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 50), .call 8272 [(.imm 0), (.imm 2), (.imm 144)], .pair .eq (.ref 0) (.imm 51), .call 8272 [(.imm 32), (.imm 4), (.imm 16)], .pair .eq (.ref 0) (.imm 52), .call 8272 [(.imm 0), (.imm 0), (.imm 6)], .pair .eq (.ref 0) (.imm 53), .call 8272 [(.imm 32), (.imm 64), (.imm 16)], .pair .eq (.ref 0) (.imm 54), .call 8272 [(.imm 64), (.imm 4), (.imm 16)], .pair .eq (.ref 0) (.imm 55), .call 8272 [(.imm 1), (.imm 72), (.imm 16)], .pair .eq (.ref 0) (.imm 56), .call 8272 [(.imm 255), (.imm 0), (.imm 80)], .pair .eq (.ref 0) (.imm 57), .call 8272 [(.imm 1), (.imm 1), (.imm 128)], .sel (.ref 113) (.ref 114) (.imm 0), .sel (.ref 111) (.ref 112) (.ref 115), .sel (.ref 109) (.ref 110) (.ref 116), .sel (.ref 107) (.ref 108) (.ref 117), .sel (.ref 105) (.ref 106) (.ref 118), .sel (.ref 103) (.ref 104) (.ref 119), .sel (.ref 101) (.ref 102) (.ref 120), .sel (.ref 99) (.ref 100) (.ref 121), .sel (.ref 97) (.ref 98) (.ref 122), .sel (.ref 95) (.ref 96) (.ref 123), .sel (.ref 93) (.ref 94) (.ref 124), .sel (.ref 91) (.ref 92) (.ref 125), .sel (.ref 89) (.ref 90) (.ref 126), .sel (.ref 87) (.ref 88) (.ref 127), .sel (.ref 85) (.ref 86) (.ref 128), .sel (.ref 83) (.ref 84) (.ref 129), .sel (.ref 81) (.ref 82) (.ref 130), .sel (.ref 79) (.ref 80) (.ref 131), .sel (.ref 77) (.ref 78) (.ref 132), .sel (.ref 75) (.ref 76) (.ref 133), .sel (.ref 73) (.ref 74) (.ref 134), .sel (.ref 71) (.ref 72) (.ref 135), .sel (.ref 69) (.ref 70) (.ref 136), .sel (.ref 67) (.ref 68) (.ref 137), .sel (.ref 65) (.ref 66) (.ref 138), .sel (.ref 63) (.ref 64) (.ref 139), .sel (.ref 61) (.ref 62) (.ref 140), .sel (.ref 59) (.ref 60) (.ref 141), .sel (.ref 57) (.ref 58) (.ref 142), .sel (.ref 55) (.ref 56) (.ref 143), .sel (.ref 53) (.ref 54) (.ref 144), .sel (.ref 51) (.ref 52) (.ref 145), .sel (.ref 49) (.ref 50) (.ref 146), .sel (.ref 47) (.ref 48) (.ref 147), .sel (.ref 45) (.ref 46) (.ref 148), .sel (.ref 43) (.ref 44) (.ref 149), .sel (.ref 41) (.ref 42) (.ref 150), .sel (.ref 39) (.ref 40) (.ref 151), .sel (.ref 37) (.ref 38) (.ref 152), .sel (.ref 35) (.ref 36) (.ref 153), .sel (.ref 33) (.ref 34) (.ref 154), .sel (.ref 31) (.ref 32) (.ref 155), .sel (.ref 29) (.ref 30) (.ref 156), .sel (.ref 27) (.ref 28) (.ref 157), .sel (.ref 25) (.ref 26) (.ref 158), .sel (.ref 23) (.ref 24) (.ref 159), .sel (.ref 21) (.ref 22) (.ref 160), .sel (.ref 19) (.ref 20) (.ref 161), .sel (.ref 17) (.ref 18) (.ref 162), .sel (.ref 15) (.ref 16) (.ref 163), .sel (.ref 13) (.ref 14) (.ref 164), .sel (.ref 11) (.ref 12) (.ref 165), .sel (.ref 9) (.ref 10) (.ref 166), .sel (.ref 7) (.ref 8) (.ref 167), .sel (.ref 5) (.ref 6) (.ref 168), .sel (.ref 3) (.ref 4) (.ref 169), .sel (.ref 1) (.ref 2) (.ref 170)]
def machineProc57072 : Proc Load := ⟨1, native57072, (.ldr 171), 1392⟩
def vmProc57072 : Proc Arg := ⟨1, source57072, (.ref 171), 1392⟩
theorem checked57072 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 1392 native57072 (.ldr 171) =
      (vm calls (.ref 171) source57072 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 1392 native57072 (.ldr 171)
    source57072 (.ref 171) rfl rfl
#print axioms checked57072

def native60976 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 31 []), .pair .ushr (.ldr 2) (.ldr 3), .pair .wsub (.wide 32 []) (.ldr 3), .pair .bit_and (.ldr 5) (.wide 31 []), .pair .shl (.ldr 2) (.ldr 6), .pair .bit_or (.ldr 4) (.ldr 7), .pair .bit_and (.ldr 8) (.wide 65535 [⟨1, 65535⟩])]
def source60976 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 31), .pair .ushr (.ref 2) (.ref 3), .pair .wsub (.imm 32) (.ref 3), .pair .bit_and (.ref 5) (.imm 31), .pair .shl (.ref 2) (.ref 6), .pair .bit_or (.ref 4) (.ref 7), .pair .bit_and (.ref 8) (.imm 4294967295)]
def machineProc60976 : Proc Load := ⟨2, native60976, (.ldr 9), 96⟩
def vmProc60976 : Proc Arg := ⟨2, source60976, (.ref 9), 96⟩
theorem checked60976 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native60976 (.ldr 9) =
      (vm calls (.ref 9) source60976 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native60976 (.ldr 9)
    source60976 (.ref 9) rfl rfl
#print axioms checked60976

def native61144 : List (Row Load) := [.pair .wadd (.ldr 0) (.wide 4096 []), .pair .gt (.ldr 2) (.ldr 1), .sel (.ldr 3) (.ldr 2) (.ldr 1)]
def source61144 : List (Row Arg) := [.pair .wadd (.ref 0) (.imm 4096), .pair .gt (.ref 2) (.ref 1), .sel (.ref 3) (.ref 2) (.ref 1)]
def machineProc61144 : Proc Load := ⟨2, native61144, (.ldr 4), 48⟩
def vmProc61144 : Proc Arg := ⟨2, source61144, (.ref 4), 48⟩
theorem checked61144 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native61144 (.ldr 4) =
      (vm calls (.ref 4) source61144 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native61144 (.ldr 4)
    source61144 (.ref 4) rfl rfl
#print axioms checked61144

def native61236 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65280⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 5) (.wide 255 []), .pair .shl (.ldr 7) (.wide 16 []), .pair .bit_or (.ldr 6) (.ldr 8), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .bit_and (.ldr 9) (.wide 65535 [⟨1, 65279⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 10) (.wide 1 []), .pair .shl (.ldr 12) (.wide 24 []), .pair .bit_or (.ldr 11) (.ldr 13), .pair .bit_and (.ldr 3) (.wide 255 []), .pair .bit_and (.ldr 14) (.wide 65535 [⟨1, 511⟩, ⟨2, 65534⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 15) (.wide 255 []), .pair .shl (.ldr 17) (.wide 25 []), .pair .bit_or (.ldr 16) (.ldr 18)]
def source61236 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .bit_and (.ref 1) (.imm 255), .pair .bit_and (.ref 4) (.imm 18446744073692839935), .pair .bit_and (.ref 5) (.imm 255), .pair .shl (.ref 7) (.imm 16), .pair .bit_or (.ref 6) (.ref 8), .pair .bit_and (.ref 2) (.imm 1), .pair .bit_and (.ref 9) (.imm 18446744073692774399), .pair .bit_and (.ref 10) (.imm 1), .pair .shl (.ref 12) (.imm 24), .pair .bit_or (.ref 11) (.ref 13), .pair .bit_and (.ref 3) (.imm 255), .pair .bit_and (.ref 14) (.imm 18446744065153171455), .pair .bit_and (.ref 15) (.imm 255), .pair .shl (.ref 17) (.imm 25), .pair .bit_or (.ref 16) (.ref 18)]
def machineProc61236 : Proc Load := ⟨4, native61236, (.ldr 19), 176⟩
def vmProc61236 : Proc Arg := ⟨4, source61236, (.ref 19), 176⟩
theorem checked61236 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native61236 (.ldr 19) =
      (vm calls (.ref 19) source61236 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native61236 (.ldr 19)
    source61236 (.ref 19) rfl rfl
#print axioms checked61236

def native61568 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 15 []), .pair .ge (.ldr 2) (.wide 2 []), .pair .le (.ldr 2) (.wide 124 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.ldr 10) (.wide 0 []), .sel (.ldr 7) (.ldr 11) (.wide 0 []), .sel (.ldr 6) (.ldr 12) (.wide 0 []), .sel (.ldr 5) (.ldr 13) (.wide 0 []), .sel (.ldr 4) (.ldr 14) (.wide 0 [])]
def source61568 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 15), .pair .ge (.ref 2) (.imm 2), .pair .le (.ref 2) (.imm 124), .pair .eq (.ref 3) (.imm 1), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.ref 10) (.imm 0), .sel (.ref 7) (.ref 11) (.imm 0), .sel (.ref 6) (.ref 12) (.imm 0), .sel (.ref 5) (.ref 13) (.imm 0), .sel (.ref 4) (.ref 14) (.imm 0)]
def machineProc61568 : Proc Load := ⟨4, native61568, (.ldr 15), 144⟩
def vmProc61568 : Proc Arg := ⟨4, source61568, (.ref 15), 144⟩
theorem checked61568 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native61568 (.ldr 15) =
      (vm calls (.ref 15) source61568 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native61568 (.ldr 15)
    source61568 (.ref 15) rfl rfl
#print axioms checked61568

def native61872 : List (Row Load) := [.pair .eq (.ldr 2) (.wide 1 []), .pair .le (.ldr 0) (.wide 64 []), .pair .le (.ldr 1) (.wide 0 [⟨1, 48⟩]), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 4) (.ldr 6) (.wide 0 []), .sel (.ldr 3) (.wide 1 []) (.ldr 7)]
def source61872 : List (Row Arg) := [.pair .eq (.ref 2) (.imm 1), .pair .le (.ref 0) (.imm 64), .pair .le (.ref 1) (.imm 3145728), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 4) (.ref 6) (.imm 0), .sel (.ref 3) (.imm 1) (.ref 7)]
def machineProc61872 : Proc Load := ⟨3, native61872, (.ldr 8), 80⟩
def vmProc61872 : Proc Arg := ⟨3, source61872, (.ref 8), 80⟩
theorem checked61872 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native61872 (.ldr 8) =
      (vm calls (.ref 8) source61872 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native61872 (.ldr 8)
    source61872 (.ref 8) rfl rfl
#print axioms checked61872

def native62044 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 3) (.wide 1 []), .pair .bit_and (.ldr 3) (.ldr 4), .pair .eq (.ldr 5) (.wide 0 []), .pair .ushr (.ldr 2) (.wide 24 []), .pair .bit_and (.ldr 7) (.wide 255 []), .pair .eq (.ldr 8) (.wide 255 []), .pair .eq (.ldr 2) (.wide 0 []), .sel (.ldr 6) (.ldr 9) (.wide 0 []), .sel (.ldr 10) (.wide 1 []) (.ldr 11), .pair .lt (.ldr 1) (.wide 16 []), .pair .gt (.ldr 1) (.wide 65535 []), .sel (.ldr 14) (.wide 0 []) (.wide 1 []), .sel (.ldr 13) (.wide 0 []) (.ldr 15), .sel (.ldr 16) (.wide 1 []) (.wide 0 []), .sel (.ldr 12) (.ldr 17) (.wide 0 [])]
def source62044 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_xor (.ref 2) (.imm 4294967295), .pair .wadd (.ref 3) (.imm 1), .pair .bit_and (.ref 3) (.ref 4), .pair .eq (.ref 5) (.imm 0), .pair .ushr (.ref 2) (.imm 24), .pair .bit_and (.ref 7) (.imm 255), .pair .eq (.ref 8) (.imm 255), .pair .eq (.ref 2) (.imm 0), .sel (.ref 6) (.ref 9) (.imm 0), .sel (.ref 10) (.imm 1) (.ref 11), .pair .lt (.ref 1) (.imm 16), .pair .gt (.ref 1) (.imm 65535), .sel (.ref 14) (.imm 0) (.imm 1), .sel (.ref 13) (.imm 0) (.ref 15), .sel (.ref 16) (.imm 1) (.imm 0), .sel (.ref 12) (.ref 17) (.imm 0)]
def machineProc62044 : Proc Load := ⟨2, native62044, (.ldr 18), 160⟩
def vmProc62044 : Proc Arg := ⟨2, source62044, (.ref 18), 160⟩
theorem checked62044 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native62044 (.ldr 18) =
      (vm calls (.ref 18) source62044 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native62044 (.ldr 18)
    source62044 (.ref 18) rfl rfl
#print axioms checked62044

def native62424 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .ushr (.ldr 2) (.wide 1 []), .pair .ge (.ldr 1) (.ldr 4), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.wide 1 []) (.ldr 6)]
def source62424 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .ushr (.ref 2) (.imm 1), .pair .ge (.ref 1) (.ref 4), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 3) (.imm 1) (.ref 6)]
def machineProc62424 : Proc Load := ⟨3, native62424, (.ldr 7), 80⟩
def vmProc62424 : Proc Arg := ⟨3, source62424, (.ref 7), 80⟩
theorem checked62424 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native62424 (.ldr 7) =
      (vm calls (.ref 7) source62424 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native62424 (.ldr 7)
    source62424 (.ref 7) rfl rfl
#print axioms checked62424

def native62564 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 4) (.wide 7 []), .pair .eq (.ldr 5) (.wide 6 []), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 32 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 2) (.wide 32 []), .pair .gt (.ldr 9) (.wide 0 []), .pair .eq (.ldr 7) (.ldr 9), .pair .ne (.ldr 8) (.ldr 9), .sel (.ldr 12) (.ldr 13) (.wide 0 []), .sel (.ldr 11) (.ldr 14) (.wide 0 []), .pair .gt (.ldr 10) (.wide 0 []), .pair .eq (.ldr 8) (.ldr 10), .sel (.ldr 16) (.ldr 17) (.wide 0 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 3) (.wide 2 []), .sel (.ldr 6) (.wide 2 []) (.wide 0 []), .sel (.ldr 18) (.ldr 21) (.wide 0 []), .sel (.ldr 20) (.ldr 22) (.wide 0 []), .sel (.ldr 19) (.wide 1 []) (.ldr 23), .sel (.ldr 15) (.ldr 24) (.wide 0 [])]
def source62564 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 4) (.imm 7), .pair .eq (.ref 5) (.imm 6), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 32), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .ushr (.ref 2) (.imm 32), .pair .gt (.ref 9) (.imm 0), .pair .eq (.ref 7) (.ref 9), .pair .ne (.ref 8) (.ref 9), .sel (.ref 12) (.ref 13) (.imm 0), .sel (.ref 11) (.ref 14) (.imm 0), .pair .gt (.ref 10) (.imm 0), .pair .eq (.ref 8) (.ref 10), .sel (.ref 16) (.ref 17) (.imm 0), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 3) (.imm 2), .sel (.ref 6) (.imm 2) (.imm 0), .sel (.ref 18) (.ref 21) (.imm 0), .sel (.ref 20) (.ref 22) (.imm 0), .sel (.ref 19) (.imm 1) (.ref 23), .sel (.ref 15) (.ref 24) (.imm 0)]
def machineProc62564 : Proc Load := ⟨3, native62564, (.ldr 25), 224⟩
def vmProc62564 : Proc Arg := ⟨3, source62564, (.ref 25), 224⟩
theorem checked62564 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native62564 (.ldr 25) =
      (vm calls (.ref 25) source62564 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native62564 (.ldr 25)
    source62564 (.ref 25) rfl rfl
#print axioms checked62564

def native63072 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .le (.ldr 1) (.wide 12284 []), .sel (.ldr 4) (.wide 1 []) (.wide 303 []), .sel (.ldr 3) (.ldr 5) (.wide 266 []), .pair .eq (.ldr 0) (.wide 20 []), .pair .eq (.ldr 1) (.wide 32 []), .sel (.ldr 8) (.wide 2 []) (.wide 306 []), .sel (.ldr 7) (.ldr 9) (.wide 266 []), .pair .eq (.ldr 0) (.wide 24 []), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 12) (.wide 3 []) (.wide 306 []), .sel (.ldr 11) (.ldr 13) (.wide 266 []), .pair .eq (.ldr 2) (.wide 0 []), .pair .eq (.ldr 2) (.wide 4 []), .pair .eq (.ldr 2) (.wide 1 []), .pair .eq (.ldr 2) (.wide 2 []), .sel (.ldr 18) (.ldr 14) (.wide 266 []), .sel (.ldr 17) (.ldr 10) (.ldr 19), .sel (.ldr 16) (.ldr 6) (.ldr 20), .sel (.ldr 15) (.ldr 6) (.ldr 21)]
def source63072 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .le (.ref 1) (.imm 12284), .sel (.ref 4) (.imm 1) (.imm 303), .sel (.ref 3) (.ref 5) (.imm 266), .pair .eq (.ref 0) (.imm 20), .pair .eq (.ref 1) (.imm 32), .sel (.ref 8) (.imm 2) (.imm 306), .sel (.ref 7) (.ref 9) (.imm 266), .pair .eq (.ref 0) (.imm 24), .pair .eq (.ref 1) (.imm 1), .sel (.ref 12) (.imm 3) (.imm 306), .sel (.ref 11) (.ref 13) (.imm 266), .pair .eq (.ref 2) (.imm 0), .pair .eq (.ref 2) (.imm 4), .pair .eq (.ref 2) (.imm 1), .pair .eq (.ref 2) (.imm 2), .sel (.ref 18) (.ref 14) (.imm 266), .sel (.ref 17) (.ref 10) (.ref 19), .sel (.ref 16) (.ref 6) (.ref 20), .sel (.ref 15) (.ref 6) (.ref 21)]
def machineProc63072 : Proc Load := ⟨3, native63072, (.ldr 22), 192⟩
def vmProc63072 : Proc Arg := ⟨3, source63072, (.ref 22), 192⟩
theorem checked63072 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native63072 (.ldr 22) =
      (vm calls (.ref 22) source63072 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native63072 (.ldr 22)
    source63072 (.ref 22) rfl rfl
#print axioms checked63072

def native63548 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 1) (.wide 65535 []), .pair .wadd (.ldr 2) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 48 []), .pair .bit_and (.ldr 4) (.wide 15 []), .pair .eq (.ldr 5) (.wide 0 []), .pair .lt (.ldr 3) (.wide 2 []), .pair .lt (.ldr 3) (.wide 16 []), .sel (.ldr 8) (.ldr 3) (.wide 16 []), .sel (.ldr 7) (.wide 0 []) (.ldr 9), .sel (.ldr 6) (.ldr 10) (.wide 0 [])]
def source63548 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 1) (.imm 65535), .pair .wadd (.ref 2) (.imm 1), .pair .ushr (.ref 0) (.imm 48), .pair .bit_and (.ref 4) (.imm 15), .pair .eq (.ref 5) (.imm 0), .pair .lt (.ref 3) (.imm 2), .pair .lt (.ref 3) (.imm 16), .sel (.ref 8) (.ref 3) (.imm 16), .sel (.ref 7) (.imm 0) (.ref 9), .sel (.ref 6) (.ref 10) (.imm 0)]
def machineProc63548 : Proc Load := ⟨1, native63548, (.ldr 11), 112⟩
def vmProc63548 : Proc Arg := ⟨1, source63548, (.ref 11), 112⟩
theorem checked63548 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native63548 (.ldr 11) =
      (vm calls (.ref 11) source63548 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native63548 (.ldr 11)
    source63548 (.ref 11) rfl rfl
#print axioms checked63548

def native63788 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 1) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .wadd (.ldr 2) (.wide 40503 []), .pair .shl (.ldr 4) (.wide 1 []), .pair .shl (.ldr 6) (.wide 3 []), .pair .bit_xor (.ldr 8) (.ldr 9), .pair .bit_xor (.ldr 7) (.ldr 10), .pair .wmul (.ldr 11) (.wide 62557 [⟨1, 1126⟩]), .pair .ushr (.ldr 12) (.wide 16 []), .pair .bit_xor (.ldr 12) (.ldr 13), .pair .ushr (.ldr 14) (.wide 0 []), .pair .bit_and (.ldr 15) (.wide 65535 [])]
def source63788 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 1) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 3) (.imm 65535), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 5) (.imm 65535), .pair .wadd (.ref 2) (.imm 40503), .pair .shl (.ref 4) (.imm 1), .pair .shl (.ref 6) (.imm 3), .pair .bit_xor (.ref 8) (.ref 9), .pair .bit_xor (.ref 7) (.ref 10), .pair .wmul (.ref 11) (.imm 73856093), .pair .ushr (.ref 12) (.imm 16), .pair .bit_xor (.ref 12) (.ref 13), .pair .ushr (.ref 14) (.imm 0), .pair .bit_and (.ref 15) (.imm 65535)]
def machineProc63788 : Proc Load := ⟨1, native63788, (.ldr 16), 144⟩
def vmProc63788 : Proc Arg := ⟨1, source63788, (.ref 16), 144⟩
theorem checked63788 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native63788 (.ldr 16) =
      (vm calls (.ref 16) source63788 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native63788 (.ldr 16)
    source63788 (.ref 16) rfl rfl
#print axioms checked63788

def native64076 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 4 []), .pair .bit_and (.ldr 2) (.wide 255 []), .call 39388 [(.ldr 1)], .call 56036 [(.ldr 1)], .pair .eq (.ldr 1) (.wide 45 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .pair .bit_or (.ldr 5) (.ldr 7), .call 36972 [(.ldr 3)], .pair .eq (.ldr 4) (.ldr 9), .pair .lt (.ldr 3) (.wide 14 []), .pair .ushr (.ldr 0) (.wide 12 []), .pair .bit_and (.ldr 12) (.wide 1 []), .sel (.ldr 11) (.ldr 13) (.wide 0 []), .sel (.ldr 10) (.ldr 14) (.wide 0 []), .call 14720 [(.ldr 3)], .pair .eq (.ldr 4) (.ldr 16), .pair .lt (.ldr 3) (.wide 17 []), .pair .ushr (.ldr 0) (.wide 13 []), .pair .bit_and (.ldr 19) (.wide 1 []), .sel (.ldr 18) (.ldr 20) (.wide 0 []), .sel (.ldr 17) (.ldr 21) (.wide 0 []), .pair .bit_and (.ldr 0) (.wide 49152 [⟨1, 65535⟩, ⟨2, 65535⟩]), .pair .eq (.ldr 3) (.wide 14 []), .pair .ushr (.ldr 0) (.wide 12 []), .pair .bit_and (.ldr 25) (.wide 1 []), .sel (.ldr 24) (.ldr 26) (.wide 0 []), .pair .eq (.ldr 3) (.wide 17 []), .pair .ushr (.ldr 0) (.wide 13 []), .pair .bit_and (.ldr 29) (.wide 1 []), .sel (.ldr 28) (.ldr 30) (.wide 0 []), .pair .eq (.ldr 31) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 14 []), .pair .bit_and (.ldr 33) (.wide 1 []), .pair .bit_and (.ldr 27) (.ldr 34), .pair .eq (.ldr 35) (.wide 1 []), .pair .bit_or (.wide 3 []) (.ldr 23), .pair .shl (.ldr 27) (.wide 12 []), .pair .bit_or (.ldr 37) (.ldr 38), .sel (.ldr 36) (.wide 15 []) (.ldr 39), .sel (.ldr 32) (.wide 15 []) (.ldr 40), .pair .eq (.ldr 1) (.wide 58 []), .pair .gt (.ldr 3) (.wide 0 []), .sel (.ldr 43) (.ldr 41) (.wide 15 []), .pair .eq (.ldr 8) (.wide 1 []), .pair .lt (.ldr 3) (.wide 60 []), .pair .bit_or (.wide 2 []) (.ldr 23), .pair .wadd (.ldr 3) (.wide 1 []), .pair .shl (.ldr 48) (.wide 4 []), .pair .bit_or (.ldr 47) (.ldr 49), .pair .shl (.ldr 15) (.wide 12 []), .pair .shl (.ldr 22) (.wide 13 []), .pair .bit_or (.ldr 51) (.ldr 52), .pair .bit_or (.ldr 50) (.ldr 53), .sel (.ldr 46) (.ldr 54) (.wide 15 []), .sel (.ldr 45) (.ldr 55) (.wide 15 []), .sel (.ldr 42) (.ldr 44) (.ldr 56)]
def source64076 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 4), .pair .bit_and (.ref 2) (.imm 255), .call 39388 [(.ref 1)], .call 56036 [(.ref 1)], .pair .eq (.ref 1) (.imm 45), .sel (.ref 6) (.imm 1) (.imm 0), .pair .bit_or (.ref 5) (.ref 7), .call 36972 [(.ref 3)], .pair .eq (.ref 4) (.ref 9), .pair .lt (.ref 3) (.imm 14), .pair .ushr (.ref 0) (.imm 12), .pair .bit_and (.ref 12) (.imm 1), .sel (.ref 11) (.ref 13) (.imm 0), .sel (.ref 10) (.ref 14) (.imm 0), .call 14720 [(.ref 3)], .pair .eq (.ref 4) (.ref 16), .pair .lt (.ref 3) (.imm 17), .pair .ushr (.ref 0) (.imm 13), .pair .bit_and (.ref 19) (.imm 1), .sel (.ref 18) (.ref 20) (.imm 0), .sel (.ref 17) (.ref 21) (.imm 0), .pair .bit_and (.ref 0) (.imm 281474976694272), .pair .eq (.ref 3) (.imm 14), .pair .ushr (.ref 0) (.imm 12), .pair .bit_and (.ref 25) (.imm 1), .sel (.ref 24) (.ref 26) (.imm 0), .pair .eq (.ref 3) (.imm 17), .pair .ushr (.ref 0) (.imm 13), .pair .bit_and (.ref 29) (.imm 1), .sel (.ref 28) (.ref 30) (.imm 0), .pair .eq (.ref 31) (.imm 1), .pair .ushr (.ref 0) (.imm 14), .pair .bit_and (.ref 33) (.imm 1), .pair .bit_and (.ref 27) (.ref 34), .pair .eq (.ref 35) (.imm 1), .pair .bit_or (.imm 3) (.ref 23), .pair .shl (.ref 27) (.imm 12), .pair .bit_or (.ref 37) (.ref 38), .sel (.ref 36) (.imm 15) (.ref 39), .sel (.ref 32) (.imm 15) (.ref 40), .pair .eq (.ref 1) (.imm 58), .pair .gt (.ref 3) (.imm 0), .sel (.ref 43) (.ref 41) (.imm 15), .pair .eq (.ref 8) (.imm 1), .pair .lt (.ref 3) (.imm 60), .pair .bit_or (.imm 2) (.ref 23), .pair .wadd (.ref 3) (.imm 1), .pair .shl (.ref 48) (.imm 4), .pair .bit_or (.ref 47) (.ref 49), .pair .shl (.ref 15) (.imm 12), .pair .shl (.ref 22) (.imm 13), .pair .bit_or (.ref 51) (.ref 52), .pair .bit_or (.ref 50) (.ref 53), .sel (.ref 46) (.ref 54) (.imm 15), .sel (.ref 45) (.ref 55) (.imm 15), .sel (.ref 42) (.ref 44) (.ref 56)]
def machineProc64076 : Proc Load := ⟨2, native64076, (.ldr 57), 480⟩
def vmProc64076 : Proc Arg := ⟨2, source64076, (.ref 57), 480⟩
theorem checked64076 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 480 native64076 (.ldr 57) =
      (vm calls (.ref 57) source64076 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 480 native64076 (.ldr 57)
    source64076 (.ref 57) rfl rfl
#print axioms checked64076

def native65168 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 2) (.wide 15 []), .pair .ushr (.ldr 0) (.wide 20 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .gt (.ldr 3) (.wide 0 []), .pair .wsub (.ldr 3) (.wide 1 []), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65520⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 8) (.wide 15 []), .pair .shl (.ldr 11) (.wide 16 []), .pair .bit_or (.ldr 10) (.ldr 12), .sel (.ldr 9) (.ldr 0) (.ldr 13), .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65519⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 16) (.wide 20 []), .pair .bit_or (.ldr 15) (.ldr 17), .pair .bit_and (.ldr 18) (.wide 65535 [⟨1, 65520⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 0 []) (.wide 15 []), .pair .shl (.ldr 20) (.wide 16 []), .pair .bit_or (.ldr 19) (.ldr 21), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 23) (.ldr 22) (.ldr 14)]
def source65168 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 2) (.imm 15), .pair .ushr (.ref 0) (.imm 20), .pair .bit_and (.ref 4) (.imm 1), .pair .gt (.ref 3) (.imm 0), .pair .wsub (.ref 3) (.imm 1), .sel (.ref 6) (.ref 7) (.imm 0), .pair .eq (.ref 5) (.imm 1), .pair .bit_and (.ref 0) (.imm 18446744073708568575), .pair .bit_and (.ref 8) (.imm 15), .pair .shl (.ref 11) (.imm 16), .pair .bit_or (.ref 10) (.ref 12), .sel (.ref 9) (.ref 0) (.ref 13), .pair .bit_and (.ref 0) (.imm 18446744073708503039), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 16) (.imm 20), .pair .bit_or (.ref 15) (.ref 17), .pair .bit_and (.ref 18) (.imm 18446744073708568575), .pair .bit_and (.imm 0) (.imm 15), .pair .shl (.ref 20) (.imm 16), .pair .bit_or (.ref 19) (.ref 21), .pair .eq (.ref 1) (.imm 1), .sel (.ref 23) (.ref 22) (.ref 14)]
def machineProc65168 : Proc Load := ⟨2, native65168, (.ldr 24), 208⟩
def vmProc65168 : Proc Arg := ⟨2, source65168, (.ref 24), 208⟩
theorem checked65168 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native65168 (.ldr 24) =
      (vm calls (.ref 24) source65168 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native65168 (.ldr 24)
    source65168 (.ref 24) rfl rfl
#print axioms checked65168

def native65640 : List (Row Load) := [.pair .bit_and (.ldr 3) (.wide 255 []), .pair .ushr (.ldr 3) (.wide 8 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .eq (.ldr 0) (.wide 23 []), .sel (.ldr 7) (.wide 16640 []) (.wide 16384 []), .pair .eq (.ldr 4) (.wide 0 []), .pair .eq (.ldr 4) (.wide 4 []), .sel (.ldr 9) (.wide 1 []) (.ldr 10), .sel (.ldr 11) (.wide 1 []) (.wide 266 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 4) (.wide 4 []), .sel (.ldr 14) (.wide 2 []) (.wide 266 []), .sel (.ldr 13) (.wide 2 []) (.ldr 15), .sel (.ldr 11) (.wide 5 []) (.wide 6 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 4) (.wide 2 []), .pair .eq (.ldr 4) (.wide 4 []), .pair .eq (.ldr 6) (.wide 1 []), .sel (.ldr 21) (.wide 7 []) (.wide 266 []), .sel (.ldr 20) (.ldr 22) (.wide 266 []), .sel (.ldr 19) (.wide 4 []) (.ldr 23), .sel (.ldr 18) (.wide 3 []) (.ldr 24), .pair .eq (.ldr 0) (.wide 22 []), .pair .eq (.ldr 0) (.wide 23 []), .pair .eq (.ldr 0) (.wide 20 []), .pair .eq (.ldr 0) (.wide 21 []), .sel (.ldr 29) (.ldr 17) (.wide 266 []), .sel (.ldr 28) (.ldr 16) (.ldr 30), .sel (.ldr 27) (.ldr 25) (.ldr 31), .sel (.ldr 26) (.ldr 12) (.ldr 32), .pair .eq (.ldr 2) (.wide 0 []), .pair .gt (.ldr 2) (.ldr 8), .pair .eq (.ldr 4) (.wide 3 []), .pair .gt (.ldr 4) (.wide 4 []), .sel (.ldr 37) (.wide 336 []) (.ldr 33), .sel (.ldr 36) (.wide 336 []) (.ldr 38), .sel (.ldr 35) (.wide 278 []) (.ldr 39), .sel (.ldr 34) (.wide 266 []) (.ldr 40)]
def source65640 : List (Row Arg) := [.pair .bit_and (.ref 3) (.imm 255), .pair .ushr (.ref 3) (.imm 8), .pair .bit_and (.ref 5) (.imm 1), .pair .eq (.ref 0) (.imm 23), .sel (.ref 7) (.imm 16640) (.imm 16384), .pair .eq (.ref 4) (.imm 0), .pair .eq (.ref 4) (.imm 4), .sel (.ref 9) (.imm 1) (.ref 10), .sel (.ref 11) (.imm 1) (.imm 266), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 4) (.imm 4), .sel (.ref 14) (.imm 2) (.imm 266), .sel (.ref 13) (.imm 2) (.ref 15), .sel (.ref 11) (.imm 5) (.imm 6), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 4) (.imm 2), .pair .eq (.ref 4) (.imm 4), .pair .eq (.ref 6) (.imm 1), .sel (.ref 21) (.imm 7) (.imm 266), .sel (.ref 20) (.ref 22) (.imm 266), .sel (.ref 19) (.imm 4) (.ref 23), .sel (.ref 18) (.imm 3) (.ref 24), .pair .eq (.ref 0) (.imm 22), .pair .eq (.ref 0) (.imm 23), .pair .eq (.ref 0) (.imm 20), .pair .eq (.ref 0) (.imm 21), .sel (.ref 29) (.ref 17) (.imm 266), .sel (.ref 28) (.ref 16) (.ref 30), .sel (.ref 27) (.ref 25) (.ref 31), .sel (.ref 26) (.ref 12) (.ref 32), .pair .eq (.ref 2) (.imm 0), .pair .gt (.ref 2) (.ref 8), .pair .eq (.ref 4) (.imm 3), .pair .gt (.ref 4) (.imm 4), .sel (.ref 37) (.imm 336) (.ref 33), .sel (.ref 36) (.imm 336) (.ref 38), .sel (.ref 35) (.imm 278) (.ref 39), .sel (.ref 34) (.imm 266) (.ref 40)]
def machineProc65640 : Proc Load := ⟨4, native65640, (.ldr 41), 352⟩
def vmProc65640 : Proc Arg := ⟨4, source65640, (.ref 41), 352⟩
theorem checked65640 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 352 native65640 (.ldr 41) =
      (vm calls (.ref 41) source65640 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 352 native65640 (.ldr 41)
    source65640 (.ref 41) rfl rfl
#print axioms checked65640

def native66500 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 2) (.wide 15 []), .pair .ushr (.ldr 0) (.wide 4 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .bit_and (.ldr 0) (.wide 49152 [⟨1, 65535⟩, ⟨2, 65535⟩]), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 7) (.wide 65535 []), .pair .wadd (.ldr 8) (.wide 1 []), .call 17208 [(.ldr 5)], .pair .eq (.ldr 1) (.ldr 10), .pair .eq (.ldr 5) (.wide 16 []), .pair .wadd (.ldr 5) (.wide 1 []), .pair .shl (.ldr 13) (.wide 4 []), .sel (.ldr 12) (.wide 1 []) (.ldr 14), .sel (.ldr 11) (.ldr 15) (.wide 15 []), .pair .eq (.ldr 1) (.wide 13 []), .pair .bit_or (.wide 6 []) (.ldr 6), .pair .bit_or (.wide 2 []) (.ldr 6), .pair .bit_or (.ldr 19) (.wide 12288 []), .call 64076 [(.ldr 20), (.ldr 1)], .sel (.ldr 17) (.ldr 18) (.ldr 21), .pair .eq (.ldr 1) (.wide 10 []), .pair .ushr (.ldr 0) (.wide 14 []), .pair .bit_and (.ldr 24) (.wide 1 []), .pair .eq (.ldr 25) (.wide 1 []), .pair .bit_or (.wide 7 []) (.ldr 6), .sel (.ldr 26) (.ldr 27) (.wide 15 []), .sel (.ldr 23) (.ldr 28) (.wide 15 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 30) (.wide 65535 []), .pair .le (.ldr 9) (.ldr 31), .pair .bit_and (.ldr 0) (.wide 16384 [⟨1, 65535⟩]), .pair .bit_or (.wide 7 []) (.ldr 33), .pair .shl (.ldr 9) (.wide 32 []), .pair .bit_or (.ldr 34) (.ldr 35), .sel (.ldr 32) (.ldr 36) (.wide 15 []), .pair .lt (.ldr 3) (.wide 2 []), .pair .eq (.ldr 3) (.wide 0 []), .sel (.ldr 39) (.ldr 16) (.ldr 22), .pair .lt (.ldr 3) (.wide 5 []), .pair .eq (.ldr 3) (.wide 2 []), .call 64076 [(.ldr 0), (.ldr 1)], .call 42776 [(.ldr 0), (.ldr 1)], .sel (.ldr 42) (.ldr 43) (.ldr 44), .pair .eq (.ldr 3) (.wide 5 []), .pair .eq (.ldr 1) (.wide 10 []), .pair .bit_or (.wide 1 []) (.ldr 6), .sel (.ldr 47) (.ldr 48) (.wide 15 []), .pair .eq (.ldr 3) (.wide 6 []), .pair .eq (.ldr 3) (.wide 7 []), .sel (.ldr 51) (.ldr 37) (.wide 15 []), .sel (.ldr 50) (.ldr 29) (.ldr 52), .sel (.ldr 46) (.ldr 49) (.ldr 53), .sel (.ldr 41) (.ldr 45) (.ldr 54), .sel (.ldr 38) (.ldr 40) (.ldr 55)]
def source66500 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 2) (.imm 15), .pair .ushr (.ref 0) (.imm 4), .pair .bit_and (.ref 4) (.imm 255), .pair .bit_and (.ref 0) (.imm 281474976694272), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 7) (.imm 65535), .pair .wadd (.ref 8) (.imm 1), .call 17208 [(.ref 5)], .pair .eq (.ref 1) (.ref 10), .pair .eq (.ref 5) (.imm 16), .pair .wadd (.ref 5) (.imm 1), .pair .shl (.ref 13) (.imm 4), .sel (.ref 12) (.imm 1) (.ref 14), .sel (.ref 11) (.ref 15) (.imm 15), .pair .eq (.ref 1) (.imm 13), .pair .bit_or (.imm 6) (.ref 6), .pair .bit_or (.imm 2) (.ref 6), .pair .bit_or (.ref 19) (.imm 12288), .call 64076 [(.ref 20), (.ref 1)], .sel (.ref 17) (.ref 18) (.ref 21), .pair .eq (.ref 1) (.imm 10), .pair .ushr (.ref 0) (.imm 14), .pair .bit_and (.ref 24) (.imm 1), .pair .eq (.ref 25) (.imm 1), .pair .bit_or (.imm 7) (.ref 6), .sel (.ref 26) (.ref 27) (.imm 15), .sel (.ref 23) (.ref 28) (.imm 15), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 30) (.imm 65535), .pair .le (.ref 9) (.ref 31), .pair .bit_and (.ref 0) (.imm 4294918144), .pair .bit_or (.imm 7) (.ref 33), .pair .shl (.ref 9) (.imm 32), .pair .bit_or (.ref 34) (.ref 35), .sel (.ref 32) (.ref 36) (.imm 15), .pair .lt (.ref 3) (.imm 2), .pair .eq (.ref 3) (.imm 0), .sel (.ref 39) (.ref 16) (.ref 22), .pair .lt (.ref 3) (.imm 5), .pair .eq (.ref 3) (.imm 2), .call 64076 [(.ref 0), (.ref 1)], .call 42776 [(.ref 0), (.ref 1)], .sel (.ref 42) (.ref 43) (.ref 44), .pair .eq (.ref 3) (.imm 5), .pair .eq (.ref 1) (.imm 10), .pair .bit_or (.imm 1) (.ref 6), .sel (.ref 47) (.ref 48) (.imm 15), .pair .eq (.ref 3) (.imm 6), .pair .eq (.ref 3) (.imm 7), .sel (.ref 51) (.ref 37) (.imm 15), .sel (.ref 50) (.ref 29) (.ref 52), .sel (.ref 46) (.ref 49) (.ref 53), .sel (.ref 41) (.ref 45) (.ref 54), .sel (.ref 38) (.ref 40) (.ref 55)]
def machineProc66500 : Proc Load := ⟨2, native66500, (.ldr 56), 464⟩
def vmProc66500 : Proc Arg := ⟨2, source66500, (.ref 56), 464⟩
theorem checked66500 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 464 native66500 (.ldr 56) =
      (vm calls (.ref 56) source66500 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 464 native66500 (.ldr 56)
    source66500 (.ref 56) rfl rfl
#print axioms checked66500

def native67604 : List (Row Load) := [.call 56144 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 3)], .call 56144 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 3)], .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 1) (.wide 2 []), .sel (.ldr 7) (.wide 1 []) (.wide 0 []), .sel (.ldr 6) (.wide 1 []) (.ldr 8), .pair .eq (.ldr 0) (.wide 4 []), .pair .eq (.ldr 0) (.wide 5 []), .sel (.ldr 11) (.wide 17 []) (.wide 18 []), .sel (.ldr 10) (.wide 16 []) (.ldr 12), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 9) (.wide 1 []), .call 61236 [(.wide 200 []), (.wide 12 []), (.ldr 2), (.ldr 4)], .call 61236 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 15) (.ldr 16) (.ldr 17), .pair .eq (.ldr 0) (.wide 3 []), .call 71924 [(.ldr 1), (.ldr 2), (.ldr 3)], .pair .ge (.ldr 0) (.wide 4 []), .pair .le (.ldr 0) (.wide 6 []), .sel (.ldr 21) (.ldr 22) (.wide 0 []), .pair .eq (.ldr 1) (.wide 3 []), .call 61236 [(.wide 200 []), (.ldr 13), (.wide 1 []), (.ldr 4)], .call 61236 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 24) (.ldr 25) (.ldr 26), .call 1748 [(.ldr 0), (.ldr 1), (.ldr 3)], .sel (.ldr 23) (.ldr 27) (.ldr 28), .sel (.ldr 19) (.ldr 20) (.ldr 29), .sel (.ldr 14) (.ldr 18) (.ldr 30)]
def source67604 : List (Row Arg) := [.call 56144 [(.imm 200), (.imm 1), (.imm 1), (.ref 3)], .call 56144 [(.imm 405), (.imm 1), (.imm 1), (.ref 3)], .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 1) (.imm 2), .sel (.ref 7) (.imm 1) (.imm 0), .sel (.ref 6) (.imm 1) (.ref 8), .pair .eq (.ref 0) (.imm 4), .pair .eq (.ref 0) (.imm 5), .sel (.ref 11) (.imm 17) (.imm 18), .sel (.ref 10) (.imm 16) (.ref 12), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 9) (.imm 1), .call 61236 [(.imm 200), (.imm 12), (.ref 2), (.ref 4)], .call 61236 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 15) (.ref 16) (.ref 17), .pair .eq (.ref 0) (.imm 3), .call 71924 [(.ref 1), (.ref 2), (.ref 3)], .pair .ge (.ref 0) (.imm 4), .pair .le (.ref 0) (.imm 6), .sel (.ref 21) (.ref 22) (.imm 0), .pair .eq (.ref 1) (.imm 3), .call 61236 [(.imm 200), (.ref 13), (.imm 1), (.ref 4)], .call 61236 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 24) (.ref 25) (.ref 26), .call 1748 [(.ref 0), (.ref 1), (.ref 3)], .sel (.ref 23) (.ref 27) (.ref 28), .sel (.ref 19) (.ref 20) (.ref 29), .sel (.ref 14) (.ref 18) (.ref 30)]
def machineProc67604 : Proc Load := ⟨4, native67604, (.ldr 31), 272⟩
def vmProc67604 : Proc Arg := ⟨4, source67604, (.ref 31), 272⟩
theorem checked67604 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native67604 (.ldr 31) =
      (vm calls (.ref 31) source67604 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native67604 (.ldr 31)
    source67604 (.ref 31) rfl rfl
#print axioms checked67604

def native68300 : List (Row Load) := [.pair .ge (.ldr 1) (.wide 1 []), .pair .le (.ldr 1) (.wide 6 []), .sel (.ldr 4) (.ldr 5) (.wide 0 []), .pair .ge (.ldr 3) (.wide 0 []), .pair .le (.ldr 3) (.wide 16384 []), .sel (.ldr 7) (.ldr 8) (.wide 0 []), .pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 12) (.wide 200 []) (.wide 401 []), .sel (.ldr 11) (.wide 200 []) (.ldr 13), .sel (.ldr 9) (.ldr 14) (.wide 413 []), .sel (.ldr 6) (.ldr 15) (.wide 400 []), .sel (.ldr 10) (.wide 400 []) (.ldr 16)]
def source68300 : List (Row Arg) := [.pair .ge (.ref 1) (.imm 1), .pair .le (.ref 1) (.imm 6), .sel (.ref 4) (.ref 5) (.imm 0), .pair .ge (.ref 3) (.imm 0), .pair .le (.ref 3) (.imm 16384), .sel (.ref 7) (.ref 8) (.imm 0), .pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 1), .sel (.ref 12) (.imm 200) (.imm 401), .sel (.ref 11) (.imm 200) (.ref 13), .sel (.ref 9) (.ref 14) (.imm 413), .sel (.ref 6) (.ref 15) (.imm 400), .sel (.ref 10) (.imm 400) (.ref 16)]
def machineProc68300 : Proc Load := ⟨4, native68300, (.ldr 17), 160⟩
def vmProc68300 : Proc Arg := ⟨4, source68300, (.ref 17), 160⟩
theorem checked68300 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native68300 (.ldr 17) =
      (vm calls (.ref 17) source68300 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native68300 (.ldr 17)
    source68300 (.ref 17) rfl rfl
#print axioms checked68300

def native68648 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 32 []), .pair .bit_and (.ldr 6) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 8) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 3) (.ldr 5), .pair .bit_and (.ldr 10) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 9) (.ldr 11), .call 53440 [(.ldr 12), (.wide 16 [])], .pair .wadd (.ldr 7) (.ldr 13), .pair .bit_and (.ldr 14) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 5) (.ldr 15), .call 53440 [(.ldr 16), (.wide 12 [])], .pair .wadd (.ldr 11) (.ldr 17), .pair .bit_and (.ldr 18) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 13) (.ldr 19), .call 53440 [(.ldr 20), (.wide 8 [])], .pair .wadd (.ldr 15) (.ldr 21), .pair .bit_and (.ldr 22) (.wide 65535 [⟨1, 65535⟩]), .pair .shl (.ldr 23) (.wide 32 []), .pair .bit_or (.ldr 24) (.ldr 21)]
def source68648 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 32), .pair .bit_and (.ref 6) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 8) (.imm 4294967295), .pair .wadd (.ref 3) (.ref 5), .pair .bit_and (.ref 10) (.imm 4294967295), .pair .bit_xor (.ref 9) (.ref 11), .call 53440 [(.ref 12), (.imm 16)], .pair .wadd (.ref 7) (.ref 13), .pair .bit_and (.ref 14) (.imm 4294967295), .pair .bit_xor (.ref 5) (.ref 15), .call 53440 [(.ref 16), (.imm 12)], .pair .wadd (.ref 11) (.ref 17), .pair .bit_and (.ref 18) (.imm 4294967295), .pair .bit_xor (.ref 13) (.ref 19), .call 53440 [(.ref 20), (.imm 8)], .pair .wadd (.ref 15) (.ref 21), .pair .bit_and (.ref 22) (.imm 4294967295), .pair .shl (.ref 23) (.imm 32), .pair .bit_or (.ref 24) (.ref 21)]
def machineProc68648 : Proc Load := ⟨2, native68648, (.ldr 25), 224⟩
def vmProc68648 : Proc Arg := ⟨2, source68648, (.ref 25), 224⟩
theorem checked68648 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native68648 (.ldr 25) =
      (vm calls (.ref 25) source68648 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native68648 (.ldr 25)
    source68648 (.ref 25) rfl rfl
#print axioms checked68648

def native69108 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 34 []), .pair .le (.ldr 0) (.wide 0 [⟨1, 2⟩]), .pair .ge (.ldr 1) (.wide 65535 [⟨1, 5⟩]), .pair .lt (.ldr 1) (.ldr 2), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 5) (.ldr 7) (.wide 0 []), .sel (.ldr 4) (.ldr 8) (.wide 0 []), .sel (.ldr 3) (.ldr 9) (.wide 0 [])]
def source69108 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 34), .pair .le (.ref 0) (.imm 131072), .pair .ge (.ref 1) (.imm 393215), .pair .lt (.ref 1) (.ref 2), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 5) (.ref 7) (.imm 0), .sel (.ref 4) (.ref 8) (.imm 0), .sel (.ref 3) (.ref 9) (.imm 0)]
def machineProc69108 : Proc Load := ⟨3, native69108, (.ldr 10), 96⟩
def vmProc69108 : Proc Arg := ⟨3, source69108, (.ref 10), 96⟩
theorem checked69108 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native69108 (.ldr 10) =
      (vm calls (.ref 10) source69108 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native69108 (.ldr 10)
    source69108 (.ref 10) rfl rfl
#print axioms checked69108

def native69328 : List (Row Load) := [.pair .eq (.ldr 2) (.wide 6 []), .pair .eq (.ldr 2) (.wide 17 []), .pair .eq (.ldr 2) (.wide 58 []), .sel (.ldr 6) (.wide 58 []) (.wide 0 []), .sel (.ldr 5) (.wide 17 []) (.ldr 7), .sel (.ldr 4) (.wide 6 []) (.ldr 8), .pair .eq (.ldr 0) (.wide 6 []), .pair .le (.ldr 1) (.wide 65535 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 12) (.ldr 9) (.wide 0 []), .sel (.ldr 11) (.ldr 13) (.wide 0 []), .sel (.ldr 10) (.ldr 14) (.wide 0 [])]
def source69328 : List (Row Arg) := [.pair .eq (.ref 2) (.imm 6), .pair .eq (.ref 2) (.imm 17), .pair .eq (.ref 2) (.imm 58), .sel (.ref 6) (.imm 58) (.imm 0), .sel (.ref 5) (.imm 17) (.ref 7), .sel (.ref 4) (.imm 6) (.ref 8), .pair .eq (.ref 0) (.imm 6), .pair .le (.ref 1) (.imm 65535), .pair .eq (.ref 3) (.imm 1), .sel (.ref 12) (.ref 9) (.imm 0), .sel (.ref 11) (.ref 13) (.imm 0), .sel (.ref 10) (.ref 14) (.imm 0)]
def machineProc69328 : Proc Load := ⟨4, native69328, (.ldr 15), 144⟩
def vmProc69328 : Proc Arg := ⟨4, source69328, (.ref 15), 144⟩
theorem checked69328 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native69328 (.ldr 15) =
      (vm calls (.ref 15) source69328 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native69328 (.ldr 15)
    source69328 (.ref 15) rfl rfl
#print axioms checked69328

def native69632 : List (Row Load) := [.pair .bit_and (.ldr 1) (.wide 65535 []), .pair .ushr (.ldr 1) (.wide 16 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .wadd (.ldr 0) (.ldr 4), .pair .wadd (.ldr 5) (.ldr 2)]
def source69632 : List (Row Arg) := [.pair .bit_and (.ref 1) (.imm 65535), .pair .ushr (.ref 1) (.imm 16), .pair .bit_and (.ref 3) (.imm 65535), .pair .wadd (.ref 0) (.ref 4), .pair .wadd (.ref 5) (.ref 2)]
def machineProc69632 : Proc Load := ⟨2, native69632, (.ldr 6), 64⟩
def vmProc69632 : Proc Arg := ⟨2, source69632, (.ref 6), 64⟩
theorem checked69632 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native69632 (.ldr 6) =
      (vm calls (.ref 6) source69632 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native69632 (.ldr 6)
    source69632 (.ref 6) rfl rfl
#print axioms checked69632

def native69744 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .bit_and (.ldr 1) (.wide 15 []), .pair .shl (.ldr 2) (.wide 16 []), .pair .bit_or (.ldr 2) (.ldr 4), .pair .ushr (.ldr 5) (.ldr 3), .pair .wsub (.wide 0 []) (.ldr 6), .pair .bit_and (.ldr 6) (.ldr 7), .pair .shl (.ldr 8) (.ldr 3), .pair .ushr (.ldr 9) (.wide 16 []), .pair .bit_or (.ldr 9) (.ldr 10), .pair .bit_and (.ldr 11) (.wide 65535 [])]
def source69744 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .bit_and (.ref 1) (.imm 15), .pair .shl (.ref 2) (.imm 16), .pair .bit_or (.ref 2) (.ref 4), .pair .ushr (.ref 5) (.ref 3), .pair .wsub (.imm 0) (.ref 6), .pair .bit_and (.ref 6) (.ref 7), .pair .shl (.ref 8) (.ref 3), .pair .ushr (.ref 9) (.imm 16), .pair .bit_or (.ref 9) (.ref 10), .pair .bit_and (.ref 11) (.imm 65535)]
def machineProc69744 : Proc Load := ⟨2, native69744, (.ldr 12), 112⟩
def vmProc69744 : Proc Arg := ⟨2, source69744, (.ref 12), 112⟩
theorem checked69744 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native69744 (.ldr 12) =
      (vm calls (.ref 12) source69744 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native69744 (.ldr 12)
    source69744 (.ref 12) rfl rfl
#print axioms checked69744

def native69952 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 0 []), .pair .lt (.ldr 0) (.ldr 1), .sel (.ldr 3) (.wide 1 []) (.wide 0 []), .sel (.ldr 2) (.ldr 4) (.wide 0 [])]
def source69952 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 0), .pair .lt (.ref 0) (.ref 1), .sel (.ref 3) (.imm 1) (.imm 0), .sel (.ref 2) (.ref 4) (.imm 0)]
def machineProc69952 : Proc Load := ⟨2, native69952, (.ldr 5), 64⟩
def vmProc69952 : Proc Arg := ⟨2, source69952, (.ref 5), 64⟩
theorem checked69952 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native69952 (.ldr 5) =
      (vm calls (.ref 5) source69952 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native69952 (.ldr 5)
    source69952 (.ref 5) rfl rfl
#print axioms checked69952

def native70072 : List (Row Load) := [.pair .lt (.ldr 1) (.ldr 0), .pair .eq (.ldr 1) (.ldr 0), .sel (.ldr 3) (.wide 1 []) (.wide 2 []), .sel (.ldr 2) (.wide 0 []) (.ldr 4)]
def source70072 : List (Row Arg) := [.pair .lt (.ref 1) (.ref 0), .pair .eq (.ref 1) (.ref 0), .sel (.ref 3) (.imm 1) (.imm 2), .sel (.ref 2) (.imm 0) (.ref 4)]
def machineProc70072 : Proc Load := ⟨2, native70072, (.ldr 5), 64⟩
def vmProc70072 : Proc Arg := ⟨2, source70072, (.ref 5), 64⟩
theorem checked70072 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native70072 (.ldr 5) =
      (vm calls (.ref 5) source70072 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native70072 (.ldr 5)
    source70072 (.ref 5) rfl rfl
#print axioms checked70072

def native70192 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 255 []), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .bit_and (.ldr 3) (.ldr 4), .pair .bit_and (.ldr 5) (.wide 111 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 7) (.ldr 6) (.ldr 5)]
def source70192 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 255), .pair .bit_and (.ref 1) (.imm 255), .pair .bit_and (.ref 3) (.ref 4), .pair .bit_and (.ref 5) (.imm 111), .pair .eq (.ref 2) (.imm 1), .sel (.ref 7) (.ref 6) (.ref 5)]
def machineProc70192 : Proc Load := ⟨3, native70192, (.ldr 8), 80⟩
def vmProc70192 : Proc Arg := ⟨3, source70192, (.ref 8), 80⟩
theorem checked70192 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native70192 (.ldr 8) =
      (vm calls (.ref 8) source70192 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native70192 (.ldr 8)
    source70192 (.ref 8) rfl rfl
#print axioms checked70192

def native70336 : List (Row Load) := [.pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 3) (.wide 1 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65023⟩]), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .shl (.ldr 9) (.wide 57 []), .pair .bit_or (.ldr 8) (.ldr 10), .sel (.ldr 5) (.ldr 11) (.ldr 0), .pair .ushr (.ldr 1) (.wide 1 []), .pair .bit_and (.ldr 13) (.wide 1 []), .pair .eq (.ldr 14) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 1 []), .pair .bit_and (.ldr 16) (.wide 3 []), .pair .bit_and (.ldr 12) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 62463⟩]), .pair .bit_and (.ldr 17) (.wide 3 []), .pair .shl (.ldr 19) (.wide 58 []), .pair .bit_or (.ldr 18) (.ldr 20), .sel (.ldr 15) (.ldr 21) (.ldr 12), .pair .ushr (.ldr 1) (.wide 2 []), .pair .bit_and (.ldr 23) (.wide 1 []), .pair .eq (.ldr 24) (.wide 1 []), .pair .bit_and (.ldr 22) (.wide 65535 [⟨1, 65295⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 3 []) (.wide 15 []), .pair .shl (.ldr 27) (.wide 20 []), .pair .bit_or (.ldr 26) (.ldr 28), .sel (.ldr 25) (.ldr 29) (.ldr 22), .pair .ushr (.ldr 1) (.wide 3 []), .pair .bit_and (.ldr 31) (.wide 1 []), .pair .eq (.ldr 32) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 3 []), .pair .bit_and (.ldr 34) (.wide 1 []), .pair .bit_and (.ldr 30) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 61439⟩]), .pair .bit_and (.ldr 35) (.wide 1 []), .pair .shl (.ldr 37) (.wide 60 []), .pair .bit_or (.ldr 36) (.ldr 38), .sel (.ldr 33) (.ldr 39) (.ldr 30), .pair .bit_and (.ldr 1) (.wide 15 []), .pair .gt (.ldr 41) (.wide 0 []), .pair .bit_and (.ldr 40) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65279⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 44) (.wide 56 []), .pair .bit_or (.ldr 43) (.ldr 45), .sel (.ldr 42) (.ldr 46) (.ldr 40)]
def source70336 : List (Row Arg) := [.pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 3) (.imm 1), .pair .eq (.ref 4) (.imm 1), .pair .ushr (.ref 2) (.imm 0), .pair .bit_and (.ref 6) (.imm 1), .pair .bit_and (.ref 0) (.imm 18302628885633695743), .pair .bit_and (.ref 7) (.imm 1), .pair .shl (.ref 9) (.imm 57), .pair .bit_or (.ref 8) (.ref 10), .sel (.ref 5) (.ref 11) (.ref 0), .pair .ushr (.ref 1) (.imm 1), .pair .bit_and (.ref 13) (.imm 1), .pair .eq (.ref 14) (.imm 1), .pair .ushr (.ref 2) (.imm 1), .pair .bit_and (.ref 16) (.imm 3), .pair .bit_and (.ref 12) (.imm 17582052945254416383), .pair .bit_and (.ref 17) (.imm 3), .pair .shl (.ref 19) (.imm 58), .pair .bit_or (.ref 18) (.ref 20), .sel (.ref 15) (.ref 21) (.ref 12), .pair .ushr (.ref 1) (.imm 2), .pair .bit_and (.ref 23) (.imm 1), .pair .eq (.ref 24) (.imm 1), .pair .bit_and (.ref 22) (.imm 18446744073693822975), .pair .bit_and (.imm 3) (.imm 15), .pair .shl (.ref 27) (.imm 20), .pair .bit_or (.ref 26) (.ref 28), .sel (.ref 25) (.ref 29) (.ref 22), .pair .ushr (.ref 1) (.imm 3), .pair .bit_and (.ref 31) (.imm 1), .pair .eq (.ref 32) (.imm 1), .pair .ushr (.ref 2) (.imm 3), .pair .bit_and (.ref 34) (.imm 1), .pair .bit_and (.ref 30) (.imm 17293822569102704639), .pair .bit_and (.ref 35) (.imm 1), .pair .shl (.ref 37) (.imm 60), .pair .bit_or (.ref 36) (.ref 38), .sel (.ref 33) (.ref 39) (.ref 30), .pair .bit_and (.ref 1) (.imm 15), .pair .gt (.ref 41) (.imm 0), .pair .bit_and (.ref 40) (.imm 18374686479671623679), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 44) (.imm 56), .pair .bit_or (.ref 43) (.ref 45), .sel (.ref 42) (.ref 46) (.ref 40)]
def machineProc70336 : Proc Load := ⟨3, native70336, (.ldr 47), 400⟩
def vmProc70336 : Proc Arg := ⟨3, source70336, (.ref 47), 400⟩
theorem checked70336 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 400 native70336 (.ldr 47) =
      (vm calls (.ref 47) source70336 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 400 native70336 (.ldr 47)
    source70336 (.ref 47) rfl rfl
#print axioms checked70336

def native71212 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 6144 []), .pair .eq (.ldr 1) (.wide 2048 []), .sel (.ldr 2) (.wide 0 []) (.wide 1 []), .pair .bit_and (.ldr 0) (.wide 768 []), .pair .eq (.ldr 4) (.wide 256 []), .sel (.ldr 5) (.wide 376 []) (.wide 1 []), .pair .bit_and (.ldr 0) (.wide 1024 []), .pair .eq (.ldr 7) (.wide 1024 []), .pair .bit_and (.ldr 0) (.wide 128 []), .pair .eq (.ldr 9) (.wide 128 []), .sel (.ldr 8) (.wide 303 []) (.wide 2 []), .sel (.ldr 10) (.ldr 6) (.ldr 11), .pair .bit_and (.ldr 0) (.wide 32 []), .pair .eq (.ldr 13) (.wide 32 []), .pair .bit_and (.ldr 0) (.wide 128 []), .pair .eq (.ldr 15) (.wide 128 []), .sel (.ldr 16) (.wide 303 []) (.wide 296 []), .sel (.ldr 14) (.ldr 12) (.ldr 17), .pair .bit_and (.ldr 0) (.wide 64 []), .pair .eq (.ldr 19) (.wide 64 []), .sel (.ldr 20) (.ldr 18) (.wide 296 []), .pair .bit_and (.ldr 0) (.wide 28 []), .pair .eq (.ldr 22) (.wide 28 []), .sel (.ldr 3) (.ldr 21) (.wide 365 []), .sel (.ldr 23) (.ldr 24) (.wide 365 []), .pair .bit_and (.ldr 0) (.wide 9216 []), .pair .eq (.ldr 26) (.wide 9216 []), .sel (.ldr 27) (.wide 303 []) (.ldr 25), .pair .bit_and (.ldr 0) (.wide 2 []), .pair .eq (.ldr 29) (.wide 2 []), .sel (.ldr 30) (.ldr 28) (.wide 296 []), .pair .bit_and (.ldr 0) (.wide 1 []), .pair .eq (.ldr 32) (.wide 1 []), .sel (.ldr 33) (.ldr 31) (.wide 326 [])]
def source71212 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 6144), .pair .eq (.ref 1) (.imm 2048), .sel (.ref 2) (.imm 0) (.imm 1), .pair .bit_and (.ref 0) (.imm 768), .pair .eq (.ref 4) (.imm 256), .sel (.ref 5) (.imm 376) (.imm 1), .pair .bit_and (.ref 0) (.imm 1024), .pair .eq (.ref 7) (.imm 1024), .pair .bit_and (.ref 0) (.imm 128), .pair .eq (.ref 9) (.imm 128), .sel (.ref 8) (.imm 303) (.imm 2), .sel (.ref 10) (.ref 6) (.ref 11), .pair .bit_and (.ref 0) (.imm 32), .pair .eq (.ref 13) (.imm 32), .pair .bit_and (.ref 0) (.imm 128), .pair .eq (.ref 15) (.imm 128), .sel (.ref 16) (.imm 303) (.imm 296), .sel (.ref 14) (.ref 12) (.ref 17), .pair .bit_and (.ref 0) (.imm 64), .pair .eq (.ref 19) (.imm 64), .sel (.ref 20) (.ref 18) (.imm 296), .pair .bit_and (.ref 0) (.imm 28), .pair .eq (.ref 22) (.imm 28), .sel (.ref 3) (.ref 21) (.imm 365), .sel (.ref 23) (.ref 24) (.imm 365), .pair .bit_and (.ref 0) (.imm 9216), .pair .eq (.ref 26) (.imm 9216), .sel (.ref 27) (.imm 303) (.ref 25), .pair .bit_and (.ref 0) (.imm 2), .pair .eq (.ref 29) (.imm 2), .sel (.ref 30) (.ref 28) (.imm 296), .pair .bit_and (.ref 0) (.imm 1), .pair .eq (.ref 32) (.imm 1), .sel (.ref 33) (.ref 31) (.imm 326)]
def machineProc71212 : Proc Load := ⟨1, native71212, (.ldr 34), 288⟩
def vmProc71212 : Proc Arg := ⟨1, source71212, (.ref 34), 288⟩
theorem checked71212 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 288 native71212 (.ldr 34) =
      (vm calls (.ref 34) source71212 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 288 native71212 (.ldr 34)
    source71212 (.ref 34) rfl rfl
#print axioms checked71212

def native71924 : List (Row Load) := [.call 56144 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .call 56144 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 5) (.wide 1 []) (.ldr 7), .pair .eq (.ldr 0) (.wide 4 []), .call 61236 [(.wide 200 []), (.wide 13 []), (.wide 1 []), (.ldr 3)], .pair .eq (.ldr 0) (.wide 5 []), .call 61236 [(.wide 200 []), (.wide 14 []), (.wide 1 []), (.ldr 3)], .pair .eq (.ldr 8) (.wide 1 []), .call 61236 [(.wide 200 []), (.wide 15 []), (.ldr 1), (.ldr 3)], .call 61236 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 4)], .sel (.ldr 13) (.ldr 14) (.ldr 15), .sel (.ldr 11) (.ldr 12) (.ldr 16), .sel (.ldr 9) (.ldr 10) (.ldr 17)]
def source71924 : List (Row Arg) := [.call 56144 [(.imm 200), (.imm 1), (.imm 1), (.ref 2)], .call 56144 [(.imm 405), (.imm 1), (.imm 1), (.ref 2)], .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 2), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 5) (.imm 1) (.ref 7), .pair .eq (.ref 0) (.imm 4), .call 61236 [(.imm 200), (.imm 13), (.imm 1), (.ref 3)], .pair .eq (.ref 0) (.imm 5), .call 61236 [(.imm 200), (.imm 14), (.imm 1), (.ref 3)], .pair .eq (.ref 8) (.imm 1), .call 61236 [(.imm 200), (.imm 15), (.ref 1), (.ref 3)], .call 61236 [(.imm 405), (.imm 30), (.imm 1), (.ref 4)], .sel (.ref 13) (.ref 14) (.ref 15), .sel (.ref 11) (.ref 12) (.ref 16), .sel (.ref 9) (.ref 10) (.ref 17)]
def machineProc71924 : Proc Load := ⟨3, native71924, (.ldr 18), 160⟩
def vmProc71924 : Proc Arg := ⟨3, source71924, (.ref 18), 160⟩
theorem checked71924 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native71924 (.ldr 18) =
      (vm calls (.ref 18) source71924 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native71924 (.ldr 18)
    source71924 (.ref 18) rfl rfl
#print axioms checked71924

def native72348 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .ushr (.ldr 1) (.wide 32 []), .pair .ushr (.ldr 2) (.wide 32 []), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 8) (.ldr 10), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 9) (.ldr 12), .pair .ushr (.ldr 3) (.wide 32 []), .pair .bit_and (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 14) (.ldr 15), .sel (.ldr 13) (.ldr 16) (.wide 0 []), .sel (.ldr 11) (.ldr 17) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 19) (.wide 15 []), .pair .eq (.ldr 20) (.wide 15 []), .call 45640 [(.ldr 8)], .pair .eq (.ldr 22) (.wide 1 []), .call 45640 [(.ldr 9)], .pair .eq (.ldr 24) (.wide 1 []), .sel (.ldr 23) (.ldr 25) (.wide 0 []), .sel (.ldr 21) (.ldr 26) (.wide 0 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .eq (.ldr 7) (.wide 2 []), .sel (.ldr 29) (.wide 2 []) (.wide 0 []), .pair .eq (.ldr 5) (.wide 2 []), .pair .eq (.ldr 7) (.wide 5 []), .sel (.ldr 18) (.wide 3 []) (.wide 0 []), .sel (.ldr 32) (.ldr 33) (.wide 0 []), .sel (.ldr 31) (.ldr 34) (.wide 0 []), .sel (.ldr 28) (.ldr 30) (.ldr 35), .sel (.ldr 27) (.ldr 36) (.wide 0 [])]
def source72348 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 6) (.imm 255), .pair .ushr (.ref 1) (.imm 32), .pair .ushr (.ref 2) (.imm 32), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .eq (.ref 8) (.ref 10), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .eq (.ref 9) (.ref 12), .pair .ushr (.ref 3) (.imm 32), .pair .bit_and (.ref 3) (.imm 4294967295), .pair .eq (.ref 14) (.ref 15), .sel (.ref 13) (.ref 16) (.imm 0), .sel (.ref 11) (.ref 17) (.imm 0), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 19) (.imm 15), .pair .eq (.ref 20) (.imm 15), .call 45640 [(.ref 8)], .pair .eq (.ref 22) (.imm 1), .call 45640 [(.ref 9)], .pair .eq (.ref 24) (.imm 1), .sel (.ref 23) (.ref 25) (.imm 0), .sel (.ref 21) (.ref 26) (.imm 0), .pair .eq (.ref 5) (.imm 1), .pair .eq (.ref 7) (.imm 2), .sel (.ref 29) (.imm 2) (.imm 0), .pair .eq (.ref 5) (.imm 2), .pair .eq (.ref 7) (.imm 5), .sel (.ref 18) (.imm 3) (.imm 0), .sel (.ref 32) (.ref 33) (.imm 0), .sel (.ref 31) (.ref 34) (.imm 0), .sel (.ref 28) (.ref 30) (.ref 35), .sel (.ref 27) (.ref 36) (.imm 0)]
def machineProc72348 : Proc Load := ⟨4, native72348, (.ldr 37), 320⟩
def vmProc72348 : Proc Arg := ⟨4, source72348, (.ref 37), 320⟩
theorem checked72348 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 320 native72348 (.ldr 37) =
      (vm calls (.ref 37) source72348 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 320 native72348 (.ldr 37)
    source72348 (.ref 37) rfl rfl
#print axioms checked72348

def native73064 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 32 []), .pair .bit_and (.ldr 6) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 8) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 3) (.ldr 5), .pair .bit_and (.ldr 10) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 9) (.ldr 11), .call 53440 [(.ldr 12), (.wide 16 [])], .pair .wadd (.ldr 7) (.ldr 13), .pair .bit_and (.ldr 14) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 5) (.ldr 15), .call 53440 [(.ldr 16), (.wide 12 [])], .pair .wadd (.ldr 11) (.ldr 17), .pair .bit_and (.ldr 18) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 13) (.ldr 19), .call 53440 [(.ldr 20), (.wide 8 [])], .pair .wadd (.ldr 15) (.ldr 21), .pair .bit_and (.ldr 22) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 17) (.ldr 23), .call 53440 [(.ldr 24), (.wide 7 [])], .pair .shl (.ldr 19) (.wide 32 []), .pair .bit_or (.ldr 26) (.ldr 25)]
def source73064 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 32), .pair .bit_and (.ref 6) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 8) (.imm 4294967295), .pair .wadd (.ref 3) (.ref 5), .pair .bit_and (.ref 10) (.imm 4294967295), .pair .bit_xor (.ref 9) (.ref 11), .call 53440 [(.ref 12), (.imm 16)], .pair .wadd (.ref 7) (.ref 13), .pair .bit_and (.ref 14) (.imm 4294967295), .pair .bit_xor (.ref 5) (.ref 15), .call 53440 [(.ref 16), (.imm 12)], .pair .wadd (.ref 11) (.ref 17), .pair .bit_and (.ref 18) (.imm 4294967295), .pair .bit_xor (.ref 13) (.ref 19), .call 53440 [(.ref 20), (.imm 8)], .pair .wadd (.ref 15) (.ref 21), .pair .bit_and (.ref 22) (.imm 4294967295), .pair .bit_xor (.ref 17) (.ref 23), .call 53440 [(.ref 24), (.imm 7)], .pair .shl (.ref 19) (.imm 32), .pair .bit_or (.ref 26) (.ref 25)]
def machineProc73064 : Proc Load := ⟨2, native73064, (.ldr 27), 240⟩
def vmProc73064 : Proc Arg := ⟨2, source73064, (.ref 27), 240⟩
theorem checked73064 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native73064 (.ldr 27) =
      (vm calls (.ref 27) source73064 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native73064 (.ldr 27)
    source73064 (.ref 27) rfl rfl
#print axioms checked73064

def native73560 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 6) (.wide 63 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 8) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 10) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 32 []), .pair .ushr (.ldr 2) (.wide 32 []), .pair .eq (.ldr 12) (.ldr 13), .call 17412 [(.ldr 1), (.ldr 2)], .pair .ushr (.ldr 7) (.wide 2 []), .pair .bit_and (.ldr 16) (.wide 1 []), .pair .eq (.ldr 17) (.wide 1 []), .pair .ushr (.ldr 7) (.wide 4 []), .pair .bit_and (.ldr 19) (.wide 1 []), .pair .eq (.ldr 20) (.wide 1 []), .sel (.ldr 21) (.wide 3 []) (.wide 0 []), .pair .eq (.ldr 7) (.wide 18 []), .pair .eq (.ldr 9) (.wide 0 []), .sel (.ldr 24) (.wide 1 []) (.wide 0 []), .sel (.ldr 23) (.ldr 25) (.wide 0 []), .sel (.ldr 18) (.ldr 22) (.ldr 26), .sel (.ldr 14) (.ldr 27) (.wide 0 []), .pair .eq (.ldr 15) (.wide 0 []), .pair .shl (.ldr 11) (.wide 8 []), .pair .bit_or (.wide 2 []) (.ldr 30), .pair .eq (.ldr 15) (.wide 1 []), .sel (.ldr 32) (.wide 4 []) (.wide 0 []), .sel (.ldr 29) (.ldr 31) (.ldr 33), .pair .gt (.ldr 9) (.wide 0 []), .pair .eq (.ldr 11) (.wide 1 []), .sel (.ldr 35) (.wide 1 []) (.ldr 36), .sel (.ldr 14) (.ldr 34) (.wide 0 []), .sel (.ldr 37) (.ldr 38) (.wide 0 []), .pair .eq (.ldr 15) (.wide 0 []), .sel (.ldr 40) (.wide 3 []) (.wide 0 []), .pair .bit_and (.ldr 7) (.wide 18 []), .pair .eq (.ldr 42) (.wide 16 []), .sel (.ldr 43) (.ldr 39) (.wide 0 []), .sel (.ldr 18) (.ldr 41) (.ldr 44), .pair .eq (.ldr 5) (.wide 1 []), .pair .eq (.ldr 5) (.wide 2 []), .sel (.ldr 47) (.ldr 45) (.wide 0 []), .sel (.ldr 46) (.ldr 28) (.ldr 48)]
def source73560 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 6) (.imm 63), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 8) (.imm 65535), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 10) (.imm 1), .pair .ushr (.ref 1) (.imm 32), .pair .ushr (.ref 2) (.imm 32), .pair .eq (.ref 12) (.ref 13), .call 17412 [(.ref 1), (.ref 2)], .pair .ushr (.ref 7) (.imm 2), .pair .bit_and (.ref 16) (.imm 1), .pair .eq (.ref 17) (.imm 1), .pair .ushr (.ref 7) (.imm 4), .pair .bit_and (.ref 19) (.imm 1), .pair .eq (.ref 20) (.imm 1), .sel (.ref 21) (.imm 3) (.imm 0), .pair .eq (.ref 7) (.imm 18), .pair .eq (.ref 9) (.imm 0), .sel (.ref 24) (.imm 1) (.imm 0), .sel (.ref 23) (.ref 25) (.imm 0), .sel (.ref 18) (.ref 22) (.ref 26), .sel (.ref 14) (.ref 27) (.imm 0), .pair .eq (.ref 15) (.imm 0), .pair .shl (.ref 11) (.imm 8), .pair .bit_or (.imm 2) (.ref 30), .pair .eq (.ref 15) (.imm 1), .sel (.ref 32) (.imm 4) (.imm 0), .sel (.ref 29) (.ref 31) (.ref 33), .pair .gt (.ref 9) (.imm 0), .pair .eq (.ref 11) (.imm 1), .sel (.ref 35) (.imm 1) (.ref 36), .sel (.ref 14) (.ref 34) (.imm 0), .sel (.ref 37) (.ref 38) (.imm 0), .pair .eq (.ref 15) (.imm 0), .sel (.ref 40) (.imm 3) (.imm 0), .pair .bit_and (.ref 7) (.imm 18), .pair .eq (.ref 42) (.imm 16), .sel (.ref 43) (.ref 39) (.imm 0), .sel (.ref 18) (.ref 41) (.ref 44), .pair .eq (.ref 5) (.imm 1), .pair .eq (.ref 5) (.imm 2), .sel (.ref 47) (.ref 45) (.imm 0), .sel (.ref 46) (.ref 28) (.ref 48)]
def machineProc73560 : Proc Load := ⟨4, native73560, (.ldr 49), 416⟩
def vmProc73560 : Proc Arg := ⟨4, source73560, (.ref 49), 416⟩
theorem checked73560 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 416 native73560 (.ldr 49) =
      (vm calls (.ref 49) source73560 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 416 native73560 (.ldr 49)
    source73560 (.ref 49) rfl rfl
#print axioms checked73560

def compiled : Program Load := [(0,machineProc0), (140,machineProc140), (272,machineProc272), (916,machineProc916), (1172,machineProc1172), (1692,machineProc1692), (1748,machineProc1748), (2400,machineProc2400), (2632,machineProc2632), (3000,machineProc3000), (3248,machineProc3248), (3516,machineProc3516), (3688,machineProc3688), (4200,machineProc4200), (4360,machineProc4360), (4616,machineProc4616), (4692,machineProc4692), (6176,machineProc6176), (6652,machineProc6652), (6832,machineProc6832), (6904,machineProc6904), (6968,machineProc6968), (7088,machineProc7088), (7168,machineProc7168), (7376,machineProc7376), (7492,machineProc7492), (8156,machineProc8156), (8272,machineProc8272), (8420,machineProc8420), (8468,machineProc8468), (8608,machineProc8608), (8944,machineProc8944), (9576,machineProc9576), (10108,machineProc10108), (10492,machineProc10492), (10772,machineProc10772), (10956,machineProc10956), (11256,machineProc11256), (11444,machineProc11444), (11836,machineProc11836), (12032,machineProc12032), (12232,machineProc12232), (12836,machineProc12836), (12912,machineProc12912), (13080,machineProc13080), (13252,machineProc13252), (13672,machineProc13672), (13792,machineProc13792), (14112,machineProc14112), (14216,machineProc14216), (14532,machineProc14532), (14720,machineProc14720), (14924,machineProc14924), (14984,machineProc14984), (15624,machineProc15624), (16016,machineProc16016), (16320,machineProc16320), (16536,machineProc16536), (16900,machineProc16900), (17208,machineProc17208), (17412,machineProc17412), (17568,machineProc17568), (17976,machineProc17976), (18024,machineProc18024), (18160,machineProc18160), (18704,machineProc18704), (19080,machineProc19080), (19744,machineProc19744), (19896,machineProc19896), (20616,machineProc20616), (21644,machineProc21644), (21988,machineProc21988), (22324,machineProc22324), (22616,machineProc22616), (22772,machineProc22772), (22916,machineProc22916), (23036,machineProc23036), (23176,machineProc23176), (23232,machineProc23232), (23500,machineProc23500), (24264,machineProc24264), (24976,machineProc24976), (26464,machineProc26464), (26584,machineProc26584), (27064,machineProc27064), (27268,machineProc27268), (27404,machineProc27404), (27528,machineProc27528), (28972,machineProc28972), (29156,machineProc29156), (29276,machineProc29276), (29556,machineProc29556), (29696,machineProc29696), (29972,machineProc29972), (30248,machineProc30248), (30444,machineProc30444), (30696,machineProc30696), (30764,machineProc30764), (31288,machineProc31288), (31580,machineProc31580), (32108,machineProc32108), (32324,machineProc32324), (32528,machineProc32528), (32592,machineProc32592), (32648,machineProc32648), (33064,machineProc33064), (33208,machineProc33208), (33456,machineProc33456), (33712,machineProc33712), (33928,machineProc33928), (34156,machineProc34156), (34660,machineProc34660), (34776,machineProc34776), (34960,machineProc34960), (35436,machineProc35436), (35620,machineProc35620), (35836,machineProc35836), (36044,machineProc36044), (36300,machineProc36300), (36972,machineProc36972), (37128,machineProc37128), (37188,machineProc37188), (37632,machineProc37632), (38052,machineProc38052), (38660,machineProc38660), (38916,machineProc38916), (39096,machineProc39096), (39284,machineProc39284), (39388,machineProc39388), (39500,machineProc39500), (40404,machineProc40404), (40932,machineProc40932), (41208,machineProc41208), (41452,machineProc41452), (41652,machineProc41652), (41768,machineProc41768), (42148,machineProc42148), (42264,machineProc42264), (42400,machineProc42400), (42540,machineProc42540), (42612,machineProc42612), (42776,machineProc42776), (43856,machineProc43856), (44088,machineProc44088), (44576,machineProc44576), (44724,machineProc44724), (45032,machineProc45032), (45640,machineProc45640), (45896,machineProc45896), (46140,machineProc46140), (46968,machineProc46968), (47528,machineProc47528), (48084,machineProc48084), (48372,machineProc48372), (48444,machineProc48444), (48836,machineProc48836), (49220,machineProc49220), (49424,machineProc49424), (50296,machineProc50296), (50516,machineProc50516), (50648,machineProc50648), (51216,machineProc51216), (51676,machineProc51676), (52248,machineProc52248), (52492,machineProc52492), (52556,machineProc52556), (52768,machineProc52768), (53044,machineProc53044), (53440,machineProc53440), (53608,machineProc53608), (53852,machineProc53852), (53928,machineProc53928), (54276,machineProc54276), (54788,machineProc54788), (55068,machineProc55068), (55272,machineProc55272), (55392,machineProc55392), (55532,machineProc55532), (55800,machineProc55800), (55920,machineProc55920), (56036,machineProc56036), (56144,machineProc56144), (56648,machineProc56648), (56964,machineProc56964), (57072,machineProc57072), (60976,machineProc60976), (61144,machineProc61144), (61236,machineProc61236), (61568,machineProc61568), (61872,machineProc61872), (62044,machineProc62044), (62424,machineProc62424), (62564,machineProc62564), (63072,machineProc63072), (63548,machineProc63548), (63788,machineProc63788), (64076,machineProc64076), (65168,machineProc65168), (65640,machineProc65640), (66500,machineProc66500), (67604,machineProc67604), (68300,machineProc68300), (68648,machineProc68648), (69108,machineProc69108), (69328,machineProc69328), (69632,machineProc69632), (69744,machineProc69744), (69952,machineProc69952), (70072,machineProc70072), (70192,machineProc70192), (70336,machineProc70336), (71212,machineProc71212), (71924,machineProc71924), (72348,machineProc72348), (73064,machineProc73064), (73560,machineProc73560)]
def expected : Program Arg := [(0,vmProc0), (140,vmProc140), (272,vmProc272), (916,vmProc916), (1172,vmProc1172), (1692,vmProc1692), (1748,vmProc1748), (2400,vmProc2400), (2632,vmProc2632), (3000,vmProc3000), (3248,vmProc3248), (3516,vmProc3516), (3688,vmProc3688), (4200,vmProc4200), (4360,vmProc4360), (4616,vmProc4616), (4692,vmProc4692), (6176,vmProc6176), (6652,vmProc6652), (6832,vmProc6832), (6904,vmProc6904), (6968,vmProc6968), (7088,vmProc7088), (7168,vmProc7168), (7376,vmProc7376), (7492,vmProc7492), (8156,vmProc8156), (8272,vmProc8272), (8420,vmProc8420), (8468,vmProc8468), (8608,vmProc8608), (8944,vmProc8944), (9576,vmProc9576), (10108,vmProc10108), (10492,vmProc10492), (10772,vmProc10772), (10956,vmProc10956), (11256,vmProc11256), (11444,vmProc11444), (11836,vmProc11836), (12032,vmProc12032), (12232,vmProc12232), (12836,vmProc12836), (12912,vmProc12912), (13080,vmProc13080), (13252,vmProc13252), (13672,vmProc13672), (13792,vmProc13792), (14112,vmProc14112), (14216,vmProc14216), (14532,vmProc14532), (14720,vmProc14720), (14924,vmProc14924), (14984,vmProc14984), (15624,vmProc15624), (16016,vmProc16016), (16320,vmProc16320), (16536,vmProc16536), (16900,vmProc16900), (17208,vmProc17208), (17412,vmProc17412), (17568,vmProc17568), (17976,vmProc17976), (18024,vmProc18024), (18160,vmProc18160), (18704,vmProc18704), (19080,vmProc19080), (19744,vmProc19744), (19896,vmProc19896), (20616,vmProc20616), (21644,vmProc21644), (21988,vmProc21988), (22324,vmProc22324), (22616,vmProc22616), (22772,vmProc22772), (22916,vmProc22916), (23036,vmProc23036), (23176,vmProc23176), (23232,vmProc23232), (23500,vmProc23500), (24264,vmProc24264), (24976,vmProc24976), (26464,vmProc26464), (26584,vmProc26584), (27064,vmProc27064), (27268,vmProc27268), (27404,vmProc27404), (27528,vmProc27528), (28972,vmProc28972), (29156,vmProc29156), (29276,vmProc29276), (29556,vmProc29556), (29696,vmProc29696), (29972,vmProc29972), (30248,vmProc30248), (30444,vmProc30444), (30696,vmProc30696), (30764,vmProc30764), (31288,vmProc31288), (31580,vmProc31580), (32108,vmProc32108), (32324,vmProc32324), (32528,vmProc32528), (32592,vmProc32592), (32648,vmProc32648), (33064,vmProc33064), (33208,vmProc33208), (33456,vmProc33456), (33712,vmProc33712), (33928,vmProc33928), (34156,vmProc34156), (34660,vmProc34660), (34776,vmProc34776), (34960,vmProc34960), (35436,vmProc35436), (35620,vmProc35620), (35836,vmProc35836), (36044,vmProc36044), (36300,vmProc36300), (36972,vmProc36972), (37128,vmProc37128), (37188,vmProc37188), (37632,vmProc37632), (38052,vmProc38052), (38660,vmProc38660), (38916,vmProc38916), (39096,vmProc39096), (39284,vmProc39284), (39388,vmProc39388), (39500,vmProc39500), (40404,vmProc40404), (40932,vmProc40932), (41208,vmProc41208), (41452,vmProc41452), (41652,vmProc41652), (41768,vmProc41768), (42148,vmProc42148), (42264,vmProc42264), (42400,vmProc42400), (42540,vmProc42540), (42612,vmProc42612), (42776,vmProc42776), (43856,vmProc43856), (44088,vmProc44088), (44576,vmProc44576), (44724,vmProc44724), (45032,vmProc45032), (45640,vmProc45640), (45896,vmProc45896), (46140,vmProc46140), (46968,vmProc46968), (47528,vmProc47528), (48084,vmProc48084), (48372,vmProc48372), (48444,vmProc48444), (48836,vmProc48836), (49220,vmProc49220), (49424,vmProc49424), (50296,vmProc50296), (50516,vmProc50516), (50648,vmProc50648), (51216,vmProc51216), (51676,vmProc51676), (52248,vmProc52248), (52492,vmProc52492), (52556,vmProc52556), (52768,vmProc52768), (53044,vmProc53044), (53440,vmProc53440), (53608,vmProc53608), (53852,vmProc53852), (53928,vmProc53928), (54276,vmProc54276), (54788,vmProc54788), (55068,vmProc55068), (55272,vmProc55272), (55392,vmProc55392), (55532,vmProc55532), (55800,vmProc55800), (55920,vmProc55920), (56036,vmProc56036), (56144,vmProc56144), (56648,vmProc56648), (56964,vmProc56964), (57072,vmProc57072), (60976,vmProc60976), (61144,vmProc61144), (61236,vmProc61236), (61568,vmProc61568), (61872,vmProc61872), (62044,vmProc62044), (62424,vmProc62424), (62564,vmProc62564), (63072,vmProc63072), (63548,vmProc63548), (63788,vmProc63788), (64076,vmProc64076), (65168,vmProc65168), (65640,vmProc65640), (66500,vmProc66500), (67604,vmProc67604), (68300,vmProc68300), (68648,vmProc68648), (69108,vmProc69108), (69328,vmProc69328), (69632,vmProc69632), (69744,vmProc69744), (69952,vmProc69952), (70072,vmProc70072), (70192,vmProc70192), (70336,vmProc70336), (71212,vmProc71212), (71924,vmProc71924), (72348,vmProc72348), (73064,vmProc73064), (73560,vmProc73560)]
theorem checked_program (resume : Nat → Nat → Word) (depth : Nat) (sp lr : Word)
    (target : Nat) (args : List Word) :
    enter compiled resume depth sp lr target args =
      (invoke expected depth target args).map (fun v => (v,lr,sp)) :=
  linked_correct compiled resume depth sp lr target args
#print axioms checked_program
end BAIFAIProver.Arm64
