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

def native140 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 97 []), .pair .eq (.ldr 1) (.wide 119 []), .pair .eq (.ldr 0) (.wide 113 []), .pair .eq (.ldr 0) (.wide 108 []), .sel (.ldr 5) (.wide 1 []) (.ldr 6), .sel (.ldr 3) (.ldr 4) (.ldr 7), .pair .eq (.ldr 0) (.wide 97 []), .pair .eq (.ldr 1) (.wide 114 []), .pair .eq (.ldr 0) (.wide 112 []), .pair .eq (.ldr 1) (.wide 108 []), .sel (.ldr 11) (.ldr 12) (.wide 0 []), .sel (.ldr 9) (.ldr 10) (.ldr 13), .pair .eq (.ldr 0) (.wide 115 []), .pair .eq (.ldr 0) (.wide 112 []), .pair .eq (.ldr 2) (.wide 111 []), .sel (.ldr 16) (.ldr 17) (.wide 0 []), .sel (.ldr 15) (.wide 1 []) (.ldr 18), .pair .eq (.ldr 0) (.wide 109 []), .pair .eq (.ldr 0) (.wide 97 []), .pair .eq (.ldr 1) (.wide 99 []), .pair .eq (.ldr 0) (.wide 112 []), .pair .eq (.ldr 2) (.wide 116 []), .sel (.ldr 23) (.ldr 24) (.wide 0 []), .sel (.ldr 21) (.ldr 22) (.ldr 25), .sel (.ldr 20) (.wide 1 []) (.ldr 26), .sel (.ldr 27) (.wide 5 []) (.wide 1 []), .sel (.ldr 19) (.wide 4 []) (.ldr 28), .sel (.ldr 14) (.wide 3 []) (.ldr 29), .sel (.ldr 8) (.wide 2 []) (.ldr 30)]
def source140 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 97), .pair .eq (.ref 1) (.imm 119), .pair .eq (.ref 0) (.imm 113), .pair .eq (.ref 0) (.imm 108), .sel (.ref 5) (.imm 1) (.ref 6), .sel (.ref 3) (.ref 4) (.ref 7), .pair .eq (.ref 0) (.imm 97), .pair .eq (.ref 1) (.imm 114), .pair .eq (.ref 0) (.imm 112), .pair .eq (.ref 1) (.imm 108), .sel (.ref 11) (.ref 12) (.imm 0), .sel (.ref 9) (.ref 10) (.ref 13), .pair .eq (.ref 0) (.imm 115), .pair .eq (.ref 0) (.imm 112), .pair .eq (.ref 2) (.imm 111), .sel (.ref 16) (.ref 17) (.imm 0), .sel (.ref 15) (.imm 1) (.ref 18), .pair .eq (.ref 0) (.imm 109), .pair .eq (.ref 0) (.imm 97), .pair .eq (.ref 1) (.imm 99), .pair .eq (.ref 0) (.imm 112), .pair .eq (.ref 2) (.imm 116), .sel (.ref 23) (.ref 24) (.imm 0), .sel (.ref 21) (.ref 22) (.ref 25), .sel (.ref 20) (.imm 1) (.ref 26), .sel (.ref 27) (.imm 5) (.imm 1), .sel (.ref 19) (.imm 4) (.ref 28), .sel (.ref 14) (.imm 3) (.ref 29), .sel (.ref 8) (.imm 2) (.ref 30)]
def machineProc140 : Proc Load := ⟨3, native140, (.ldr 31), 272⟩
def vmProc140 : Proc Arg := ⟨3, source140, (.ref 31), 272⟩
theorem checked140 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native140 (.ldr 31) =
      (vm calls (.ref 31) source140 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native140 (.ldr 31)
    source140 (.ref 31) rfl rfl
#print axioms checked140

def native808 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .call 12392 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 2 []), .call 12392 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 3 []), .call 12392 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 4 []), .call 12392 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 5 []), .call 12392 [(.wide 0 []), (.wide 0 []), (.wide 6 [])], .pair .eq (.ldr 0) (.wide 6 []), .call 12392 [(.wide 1 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 7 []), .call 12392 [(.wide 1 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 8 []), .call 12392 [(.wide 1 []), (.wide 2 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 9 []), .call 12392 [(.wide 1 []), (.wide 2 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 10 []), .call 12392 [(.wide 128 []), (.wide 64 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 11 []), .call 12392 [(.wide 163 []), (.wide 8 []), (.wide 112 [])], .pair .eq (.ldr 0) (.wide 12 []), .call 12392 [(.wide 163 []), (.wide 8 []), (.wide 112 [])], .pair .eq (.ldr 0) (.wide 13 []), .call 12392 [(.wide 4 []), (.wide 8 []), (.wide 48 [])], .pair .eq (.ldr 0) (.wide 14 []), .call 12392 [(.wide 39 []), (.wide 72 []), (.wide 48 [])], .pair .eq (.ldr 0) (.wide 15 []), .call 12392 [(.wide 2 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 16 []), .call 12392 [(.wide 2 []), (.wide 2 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 17 []), .call 12392 [(.wide 32 []), (.wide 4 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 18 []), .call 12392 [(.wide 16 []), (.wide 64 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 19 []), .call 12392 [(.wide 128 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 20 []), .call 12392 [(.wide 128 []), (.wide 128 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 21 []), .call 12392 [(.wide 255 []), (.wide 1 []), (.wide 64 [])], .pair .eq (.ldr 0) (.wide 22 []), .call 12392 [(.wide 8 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 23 []), .call 12392 [(.wide 32 []), (.wide 4 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 24 []), .call 12392 [(.wide 64 []), (.wide 2 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 25 []), .call 12392 [(.wide 2 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 26 []), .call 12392 [(.wide 8 []), (.wide 66 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 27 []), .call 12392 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 28 []), .call 12392 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 29 []), .call 12392 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 30 []), .call 12392 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 31 []), .call 12392 [(.wide 0 []), (.wide 0 []), (.wide 2 [])], .pair .eq (.ldr 0) (.wide 32 []), .call 12392 [(.wide 0 []), (.wide 8 []), (.wide 48 [])], .pair .eq (.ldr 0) (.wide 33 []), .call 12392 [(.wide 8 []), (.wide 256 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 34 []), .call 12392 [(.wide 8 []), (.wide 256 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 35 []), .call 12392 [(.wide 8 []), (.wide 64 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 36 []), .call 12392 [(.wide 0 []), (.wide 0 []), (.wide 17 [])], .pair .eq (.ldr 0) (.wide 37 []), .call 12392 [(.wide 0 []), (.wide 0 []), (.wide 25 [])], .pair .eq (.ldr 0) (.wide 38 []), .call 12392 [(.wide 16 []), (.wide 64 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 40 []), .call 12392 [(.wide 1 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 41 []), .call 12392 [(.wide 2 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 42 []), .call 12392 [(.wide 4 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 43 []), .call 12392 [(.wide 8 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 44 []), .call 12392 [(.wide 16 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 45 []), .call 12392 [(.wide 32 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 46 []), .call 12392 [(.wide 64 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 47 []), .call 12392 [(.wide 128 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 48 []), .call 12392 [(.wide 5 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 49 []), .call 12392 [(.wide 6 []), (.wide 1 []), (.wide 0 [])], .pair .eq (.ldr 0) (.wide 50 []), .call 12392 [(.wide 0 []), (.wide 2 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 51 []), .call 12392 [(.wide 32 []), (.wide 4 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 52 []), .call 12392 [(.wide 0 []), (.wide 0 []), (.wide 6 [])], .pair .eq (.ldr 0) (.wide 53 []), .call 12392 [(.wide 32 []), (.wide 64 []), (.wide 16 [])], .pair .eq (.ldr 0) (.wide 54 []), .call 12392 [(.wide 64 []), (.wide 4 []), (.wide 16 [])], .sel (.ldr 105) (.ldr 106) (.wide 0 []), .sel (.ldr 103) (.ldr 104) (.ldr 107), .sel (.ldr 101) (.ldr 102) (.ldr 108), .sel (.ldr 99) (.ldr 100) (.ldr 109), .sel (.ldr 97) (.ldr 98) (.ldr 110), .sel (.ldr 95) (.ldr 96) (.ldr 111), .sel (.ldr 93) (.ldr 94) (.ldr 112), .sel (.ldr 91) (.ldr 92) (.ldr 113), .sel (.ldr 89) (.ldr 90) (.ldr 114), .sel (.ldr 87) (.ldr 88) (.ldr 115), .sel (.ldr 85) (.ldr 86) (.ldr 116), .sel (.ldr 83) (.ldr 84) (.ldr 117), .sel (.ldr 81) (.ldr 82) (.ldr 118), .sel (.ldr 79) (.ldr 80) (.ldr 119), .sel (.ldr 77) (.ldr 78) (.ldr 120), .sel (.ldr 75) (.ldr 76) (.ldr 121), .sel (.ldr 73) (.ldr 74) (.ldr 122), .sel (.ldr 71) (.ldr 72) (.ldr 123), .sel (.ldr 69) (.ldr 70) (.ldr 124), .sel (.ldr 67) (.ldr 68) (.ldr 125), .sel (.ldr 65) (.ldr 66) (.ldr 126), .sel (.ldr 63) (.ldr 64) (.ldr 127), .sel (.ldr 61) (.ldr 62) (.ldr 128), .sel (.ldr 59) (.ldr 60) (.ldr 129), .sel (.ldr 57) (.ldr 58) (.ldr 130), .sel (.ldr 55) (.ldr 56) (.ldr 131), .sel (.ldr 53) (.ldr 54) (.ldr 132), .sel (.ldr 51) (.ldr 52) (.ldr 133), .sel (.ldr 49) (.ldr 50) (.ldr 134), .sel (.ldr 47) (.ldr 48) (.ldr 135), .sel (.ldr 45) (.ldr 46) (.ldr 136), .sel (.ldr 43) (.ldr 44) (.ldr 137), .sel (.ldr 41) (.ldr 42) (.ldr 138), .sel (.ldr 39) (.ldr 40) (.ldr 139), .sel (.ldr 37) (.ldr 38) (.ldr 140), .sel (.ldr 35) (.ldr 36) (.ldr 141), .sel (.ldr 33) (.ldr 34) (.ldr 142), .sel (.ldr 31) (.ldr 32) (.ldr 143), .sel (.ldr 29) (.ldr 30) (.ldr 144), .sel (.ldr 27) (.ldr 28) (.ldr 145), .sel (.ldr 25) (.ldr 26) (.ldr 146), .sel (.ldr 23) (.ldr 24) (.ldr 147), .sel (.ldr 21) (.ldr 22) (.ldr 148), .sel (.ldr 19) (.ldr 20) (.ldr 149), .sel (.ldr 17) (.ldr 18) (.ldr 150), .sel (.ldr 15) (.ldr 16) (.ldr 151), .sel (.ldr 13) (.ldr 14) (.ldr 152), .sel (.ldr 11) (.ldr 12) (.ldr 153), .sel (.ldr 9) (.ldr 10) (.ldr 154), .sel (.ldr 7) (.ldr 8) (.ldr 155), .sel (.ldr 5) (.ldr 6) (.ldr 156), .sel (.ldr 3) (.ldr 4) (.ldr 157), .sel (.ldr 1) (.ldr 2) (.ldr 158)]
def source808 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .call 12392 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 2), .call 12392 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 3), .call 12392 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 4), .call 12392 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 5), .call 12392 [(.imm 0), (.imm 0), (.imm 6)], .pair .eq (.ref 0) (.imm 6), .call 12392 [(.imm 1), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 7), .call 12392 [(.imm 1), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 8), .call 12392 [(.imm 1), (.imm 2), (.imm 16)], .pair .eq (.ref 0) (.imm 9), .call 12392 [(.imm 1), (.imm 2), (.imm 16)], .pair .eq (.ref 0) (.imm 10), .call 12392 [(.imm 128), (.imm 64), (.imm 16)], .pair .eq (.ref 0) (.imm 11), .call 12392 [(.imm 163), (.imm 8), (.imm 112)], .pair .eq (.ref 0) (.imm 12), .call 12392 [(.imm 163), (.imm 8), (.imm 112)], .pair .eq (.ref 0) (.imm 13), .call 12392 [(.imm 4), (.imm 8), (.imm 48)], .pair .eq (.ref 0) (.imm 14), .call 12392 [(.imm 39), (.imm 72), (.imm 48)], .pair .eq (.ref 0) (.imm 15), .call 12392 [(.imm 2), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 16), .call 12392 [(.imm 2), (.imm 2), (.imm 16)], .pair .eq (.ref 0) (.imm 17), .call 12392 [(.imm 32), (.imm 4), (.imm 16)], .pair .eq (.ref 0) (.imm 18), .call 12392 [(.imm 16), (.imm 64), (.imm 16)], .pair .eq (.ref 0) (.imm 19), .call 12392 [(.imm 128), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 20), .call 12392 [(.imm 128), (.imm 128), (.imm 16)], .pair .eq (.ref 0) (.imm 21), .call 12392 [(.imm 255), (.imm 1), (.imm 64)], .pair .eq (.ref 0) (.imm 22), .call 12392 [(.imm 8), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 23), .call 12392 [(.imm 32), (.imm 4), (.imm 16)], .pair .eq (.ref 0) (.imm 24), .call 12392 [(.imm 64), (.imm 2), (.imm 16)], .pair .eq (.ref 0) (.imm 25), .call 12392 [(.imm 2), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 26), .call 12392 [(.imm 8), (.imm 66), (.imm 16)], .pair .eq (.ref 0) (.imm 27), .call 12392 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 28), .call 12392 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 29), .call 12392 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 30), .call 12392 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 31), .call 12392 [(.imm 0), (.imm 0), (.imm 2)], .pair .eq (.ref 0) (.imm 32), .call 12392 [(.imm 0), (.imm 8), (.imm 48)], .pair .eq (.ref 0) (.imm 33), .call 12392 [(.imm 8), (.imm 256), (.imm 16)], .pair .eq (.ref 0) (.imm 34), .call 12392 [(.imm 8), (.imm 256), (.imm 16)], .pair .eq (.ref 0) (.imm 35), .call 12392 [(.imm 8), (.imm 64), (.imm 16)], .pair .eq (.ref 0) (.imm 36), .call 12392 [(.imm 0), (.imm 0), (.imm 17)], .pair .eq (.ref 0) (.imm 37), .call 12392 [(.imm 0), (.imm 0), (.imm 25)], .pair .eq (.ref 0) (.imm 38), .call 12392 [(.imm 16), (.imm 64), (.imm 16)], .pair .eq (.ref 0) (.imm 40), .call 12392 [(.imm 1), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 41), .call 12392 [(.imm 2), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 42), .call 12392 [(.imm 4), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 43), .call 12392 [(.imm 8), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 44), .call 12392 [(.imm 16), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 45), .call 12392 [(.imm 32), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 46), .call 12392 [(.imm 64), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 47), .call 12392 [(.imm 128), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 48), .call 12392 [(.imm 5), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 49), .call 12392 [(.imm 6), (.imm 1), (.imm 0)], .pair .eq (.ref 0) (.imm 50), .call 12392 [(.imm 0), (.imm 2), (.imm 16)], .pair .eq (.ref 0) (.imm 51), .call 12392 [(.imm 32), (.imm 4), (.imm 16)], .pair .eq (.ref 0) (.imm 52), .call 12392 [(.imm 0), (.imm 0), (.imm 6)], .pair .eq (.ref 0) (.imm 53), .call 12392 [(.imm 32), (.imm 64), (.imm 16)], .pair .eq (.ref 0) (.imm 54), .call 12392 [(.imm 64), (.imm 4), (.imm 16)], .sel (.ref 105) (.ref 106) (.imm 0), .sel (.ref 103) (.ref 104) (.ref 107), .sel (.ref 101) (.ref 102) (.ref 108), .sel (.ref 99) (.ref 100) (.ref 109), .sel (.ref 97) (.ref 98) (.ref 110), .sel (.ref 95) (.ref 96) (.ref 111), .sel (.ref 93) (.ref 94) (.ref 112), .sel (.ref 91) (.ref 92) (.ref 113), .sel (.ref 89) (.ref 90) (.ref 114), .sel (.ref 87) (.ref 88) (.ref 115), .sel (.ref 85) (.ref 86) (.ref 116), .sel (.ref 83) (.ref 84) (.ref 117), .sel (.ref 81) (.ref 82) (.ref 118), .sel (.ref 79) (.ref 80) (.ref 119), .sel (.ref 77) (.ref 78) (.ref 120), .sel (.ref 75) (.ref 76) (.ref 121), .sel (.ref 73) (.ref 74) (.ref 122), .sel (.ref 71) (.ref 72) (.ref 123), .sel (.ref 69) (.ref 70) (.ref 124), .sel (.ref 67) (.ref 68) (.ref 125), .sel (.ref 65) (.ref 66) (.ref 126), .sel (.ref 63) (.ref 64) (.ref 127), .sel (.ref 61) (.ref 62) (.ref 128), .sel (.ref 59) (.ref 60) (.ref 129), .sel (.ref 57) (.ref 58) (.ref 130), .sel (.ref 55) (.ref 56) (.ref 131), .sel (.ref 53) (.ref 54) (.ref 132), .sel (.ref 51) (.ref 52) (.ref 133), .sel (.ref 49) (.ref 50) (.ref 134), .sel (.ref 47) (.ref 48) (.ref 135), .sel (.ref 45) (.ref 46) (.ref 136), .sel (.ref 43) (.ref 44) (.ref 137), .sel (.ref 41) (.ref 42) (.ref 138), .sel (.ref 39) (.ref 40) (.ref 139), .sel (.ref 37) (.ref 38) (.ref 140), .sel (.ref 35) (.ref 36) (.ref 141), .sel (.ref 33) (.ref 34) (.ref 142), .sel (.ref 31) (.ref 32) (.ref 143), .sel (.ref 29) (.ref 30) (.ref 144), .sel (.ref 27) (.ref 28) (.ref 145), .sel (.ref 25) (.ref 26) (.ref 146), .sel (.ref 23) (.ref 24) (.ref 147), .sel (.ref 21) (.ref 22) (.ref 148), .sel (.ref 19) (.ref 20) (.ref 149), .sel (.ref 17) (.ref 18) (.ref 150), .sel (.ref 15) (.ref 16) (.ref 151), .sel (.ref 13) (.ref 14) (.ref 152), .sel (.ref 11) (.ref 12) (.ref 153), .sel (.ref 9) (.ref 10) (.ref 154), .sel (.ref 7) (.ref 8) (.ref 155), .sel (.ref 5) (.ref 6) (.ref 156), .sel (.ref 3) (.ref 4) (.ref 157), .sel (.ref 1) (.ref 2) (.ref 158)]
def machineProc808 : Proc Load := ⟨1, native808, (.ldr 159), 1296⟩
def vmProc808 : Proc Arg := ⟨1, source808, (.ref 159), 1296⟩
theorem checked808 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 1296 native808 (.ldr 159) =
      (vm calls (.ref 159) source808 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 1296 native808 (.ldr 159)
    source808 (.ref 159) rfl rfl
#print axioms checked808

def native4440 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 0 []), .pair .gt (.ldr 0) (.wide 5 []), .sel (.ldr 2) (.wide 5 []) (.ldr 0), .sel (.ldr 1) (.wide 0 []) (.ldr 3), .pair .shl (.wide 100 []) (.ldr 4)]
def source4440 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 0), .pair .gt (.ref 0) (.imm 5), .sel (.ref 2) (.imm 5) (.ref 0), .sel (.ref 1) (.imm 0) (.ref 3), .pair .shl (.imm 100) (.ref 4)]
def machineProc4440 : Proc Load := ⟨1, native4440, (.ldr 5), 64⟩
def vmProc4440 : Proc Arg := ⟨1, source4440, (.ref 5), 64⟩
theorem checked4440 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native4440 (.ldr 5) =
      (vm calls (.ref 5) source4440 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native4440 (.ldr 5)
    source4440 (.ref 5) rfl rfl
#print axioms checked4440

def native4572 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 16 []), .pair .lt (.ldr 2) (.wide 2 []), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .eq (.ldr 7) (.wide 1 []), .pair .eq (.ldr 3) (.wide 3 []), .pair .gt (.ldr 3) (.wide 0 []), .sel (.ldr 8) (.ldr 9) (.ldr 10), .sel (.ldr 5) (.ldr 11) (.wide 0 []), .sel (.ldr 4) (.ldr 12) (.wide 0 []), .pair .eq (.ldr 2) (.wide 0 []), .sel (.ldr 13) (.ldr 14) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 16) (.wide 65535 [⟨1, 255⟩]), .pair .eq (.ldr 17) (.wide 0 []), .pair .ge (.ldr 3) (.wide 2 []), .sel (.ldr 15) (.ldr 19) (.wide 0 []), .pair .eq (.ldr 3) (.wide 2 []), .sel (.ldr 18) (.ldr 21) (.wide 0 []), .sel (.ldr 15) (.ldr 22) (.wide 0 []), .sel (.ldr 15) (.wide 1 []) (.wide 0 []), .sel (.ldr 20) (.wide 2 []) (.wide 0 []), .pair .bit_or (.ldr 24) (.ldr 25), .pair .eq (.ldr 3) (.wide 3 []), .sel (.ldr 27) (.wide 4 []) (.wide 0 []), .sel (.ldr 13) (.ldr 28) (.wide 0 []), .sel (.ldr 23) (.wide 8 []) (.wide 0 []), .pair .bit_or (.ldr 29) (.ldr 30), .pair .bit_or (.ldr 26) (.ldr 31)]
def source4572 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 16), .pair .lt (.ref 2) (.imm 2), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 6) (.imm 255), .pair .eq (.ref 7) (.imm 1), .pair .eq (.ref 3) (.imm 3), .pair .gt (.ref 3) (.imm 0), .sel (.ref 8) (.ref 9) (.ref 10), .sel (.ref 5) (.ref 11) (.imm 0), .sel (.ref 4) (.ref 12) (.imm 0), .pair .eq (.ref 2) (.imm 0), .sel (.ref 13) (.ref 14) (.imm 0), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 16) (.imm 16777215), .pair .eq (.ref 17) (.imm 0), .pair .ge (.ref 3) (.imm 2), .sel (.ref 15) (.ref 19) (.imm 0), .pair .eq (.ref 3) (.imm 2), .sel (.ref 18) (.ref 21) (.imm 0), .sel (.ref 15) (.ref 22) (.imm 0), .sel (.ref 15) (.imm 1) (.imm 0), .sel (.ref 20) (.imm 2) (.imm 0), .pair .bit_or (.ref 24) (.ref 25), .pair .eq (.ref 3) (.imm 3), .sel (.ref 27) (.imm 4) (.imm 0), .sel (.ref 13) (.ref 28) (.imm 0), .sel (.ref 23) (.imm 8) (.imm 0), .pair .bit_or (.ref 29) (.ref 30), .pair .bit_or (.ref 26) (.ref 31)]
def machineProc4572 : Proc Load := ⟨4, native4572, (.ldr 32), 272⟩
def vmProc4572 : Proc Arg := ⟨4, source4572, (.ref 32), 272⟩
theorem checked4572 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native4572 (.ldr 32) =
      (vm calls (.ref 32) source4572 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native4572 (.ldr 32)
    source4572 (.ref 32) rfl rfl
#print axioms checked4572

def native5216 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 2) (.wide 0 []), .sel (.ldr 5) (.wide 0 []) (.wide 1538 []), .pair .eq (.ldr 1) (.wide 2 []), .pair .eq (.ldr 0) (.wide 1 []), .sel (.ldr 8) (.wide 1 []) (.wide 2 []), .sel (.ldr 7) (.ldr 9) (.wide 1538 []), .sel (.ldr 4) (.ldr 6) (.ldr 10), .sel (.ldr 3) (.wide 0 []) (.ldr 11)]
def source5216 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 2) (.imm 0), .sel (.ref 5) (.imm 0) (.imm 1538), .pair .eq (.ref 1) (.imm 2), .pair .eq (.ref 0) (.imm 1), .sel (.ref 8) (.imm 1) (.imm 2), .sel (.ref 7) (.ref 9) (.imm 1538), .sel (.ref 4) (.ref 6) (.ref 10), .sel (.ref 3) (.imm 0) (.ref 11)]
def machineProc5216 : Proc Load := ⟨3, native5216, (.ldr 12), 112⟩
def vmProc5216 : Proc Arg := ⟨3, source5216, (.ref 12), 112⟩
theorem checked5216 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native5216 (.ldr 12) =
      (vm calls (.ref 12) source5216 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native5216 (.ldr 12)
    source5216 (.ref 12) rfl rfl
#print axioms checked5216

def native5472 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 1 []), .pair .le (.ldr 0) (.wide 7 []), .sel (.ldr 4) (.ldr 5) (.wide 0 []), .pair .ge (.ldr 1) (.wide 6 []), .pair .le (.ldr 1) (.wide 63 []), .sel (.ldr 7) (.ldr 8) (.wide 0 []), .pair .ge (.ldr 2) (.wide 0 []), .pair .le (.ldr 2) (.wide 63 []), .sel (.ldr 10) (.ldr 11) (.wide 0 []), .pair .ge (.ldr 3) (.wide 0 []), .pair .le (.ldr 3) (.wide 15 []), .sel (.ldr 13) (.ldr 14) (.wide 0 []), .pair .ne (.ldr 2) (.wide 0 []), .pair .bit_and (.ldr 3) (.wide 12 []), .pair .ne (.ldr 17) (.wide 0 []), .sel (.ldr 18) (.wide 0 []) (.wide 1 []), .sel (.ldr 16) (.ldr 18) (.ldr 19), .sel (.ldr 20) (.wide 1 []) (.wide 0 []), .sel (.ldr 15) (.ldr 21) (.wide 0 []), .sel (.ldr 12) (.ldr 22) (.wide 0 []), .sel (.ldr 9) (.ldr 23) (.wide 0 []), .sel (.ldr 6) (.ldr 24) (.wide 0 [])]
def source5472 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 1), .pair .le (.ref 0) (.imm 7), .sel (.ref 4) (.ref 5) (.imm 0), .pair .ge (.ref 1) (.imm 6), .pair .le (.ref 1) (.imm 63), .sel (.ref 7) (.ref 8) (.imm 0), .pair .ge (.ref 2) (.imm 0), .pair .le (.ref 2) (.imm 63), .sel (.ref 10) (.ref 11) (.imm 0), .pair .ge (.ref 3) (.imm 0), .pair .le (.ref 3) (.imm 15), .sel (.ref 13) (.ref 14) (.imm 0), .pair .ne (.ref 2) (.imm 0), .pair .bit_and (.ref 3) (.imm 12), .pair .ne (.ref 17) (.imm 0), .sel (.ref 18) (.imm 0) (.imm 1), .sel (.ref 16) (.ref 18) (.ref 19), .sel (.ref 20) (.imm 1) (.imm 0), .sel (.ref 15) (.ref 21) (.imm 0), .sel (.ref 12) (.ref 22) (.imm 0), .sel (.ref 9) (.ref 23) (.imm 0), .sel (.ref 6) (.ref 24) (.imm 0)]
def machineProc5472 : Proc Load := ⟨4, native5472, (.ldr 25), 224⟩
def vmProc5472 : Proc Arg := ⟨4, source5472, (.ref 25), 224⟩
theorem checked5472 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native5472 (.ldr 25) =
      (vm calls (.ref 25) source5472 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native5472 (.ldr 25)
    source5472 (.ref 25) rfl rfl
#print axioms checked5472

def native5992 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 4095⟩, ⟨2, 65532⟩, ⟨3, 4095⟩])]
def source5992 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 1152921487695413247)]
def machineProc5992 : Proc Load := ⟨1, native5992, (.ldr 1), 32⟩
def vmProc5992 : Proc Arg := ⟨1, source5992, (.ref 1), 32⟩
theorem checked5992 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native5992 (.ldr 1) =
      (vm calls (.ref 1) source5992 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native5992 (.ldr 1)
    source5992 (.ref 1) rfl rfl
#print axioms checked5992

def native6048 : List (Row Load) := [.call 57796 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .call 57796 [(.wide 404 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .call 57796 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .pair .eq (.ldr 0) (.wide 7 []), .pair .eq (.ldr 1) (.wide 4 []), .call 59216 [(.wide 200 []), (.wide 25 []), (.wide 1 []), (.ldr 3)], .pair .eq (.ldr 1) (.wide 1 []), .call 59216 [(.wide 200 []), (.wide 26 []), (.wide 1 []), (.ldr 3)], .call 59216 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 9) (.ldr 10) (.ldr 11), .sel (.ldr 7) (.ldr 8) (.ldr 12), .pair .eq (.ldr 0) (.wide 8 []), .pair .eq (.ldr 1) (.wide 4 []), .call 59216 [(.wide 200 []), (.wide 27 []), (.wide 1 []), (.ldr 3)], .call 59216 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 15) (.ldr 16) (.ldr 17), .pair .eq (.ldr 0) (.wide 9 []), .pair .eq (.ldr 1) (.wide 3 []), .call 59216 [(.wide 200 []), (.wide 28 []), (.wide 1 []), (.ldr 3)], .call 59216 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 20) (.ldr 21) (.ldr 22), .call 59216 [(.wide 404 []), (.wide 3 []), (.wide 1 []), (.ldr 4)], .sel (.ldr 19) (.ldr 23) (.ldr 24), .sel (.ldr 14) (.ldr 18) (.ldr 25), .sel (.ldr 6) (.ldr 13) (.ldr 26)]
def source6048 : List (Row Arg) := [.call 57796 [(.imm 200), (.imm 1), (.imm 1), (.ref 2)], .call 57796 [(.imm 404), (.imm 1), (.imm 1), (.ref 2)], .call 57796 [(.imm 405), (.imm 1), (.imm 1), (.ref 2)], .pair .eq (.ref 0) (.imm 7), .pair .eq (.ref 1) (.imm 4), .call 59216 [(.imm 200), (.imm 25), (.imm 1), (.ref 3)], .pair .eq (.ref 1) (.imm 1), .call 59216 [(.imm 200), (.imm 26), (.imm 1), (.ref 3)], .call 59216 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 9) (.ref 10) (.ref 11), .sel (.ref 7) (.ref 8) (.ref 12), .pair .eq (.ref 0) (.imm 8), .pair .eq (.ref 1) (.imm 4), .call 59216 [(.imm 200), (.imm 27), (.imm 1), (.ref 3)], .call 59216 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 15) (.ref 16) (.ref 17), .pair .eq (.ref 0) (.imm 9), .pair .eq (.ref 1) (.imm 3), .call 59216 [(.imm 200), (.imm 28), (.imm 1), (.ref 3)], .call 59216 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 20) (.ref 21) (.ref 22), .call 59216 [(.imm 404), (.imm 3), (.imm 1), (.ref 4)], .sel (.ref 19) (.ref 23) (.ref 24), .sel (.ref 14) (.ref 18) (.ref 25), .sel (.ref 6) (.ref 13) (.ref 26)]
def machineProc6048 : Proc Load := ⟨3, native6048, (.ldr 27), 240⟩
def vmProc6048 : Proc Arg := ⟨3, source6048, (.ref 27), 240⟩
theorem checked6048 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native6048 (.ldr 27) =
      (vm calls (.ref 27) source6048 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native6048 (.ldr 27)
    source6048 (.ref 27) rfl rfl
#print axioms checked6048

def native6700 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 3 []), .pair .ge (.ldr 1) (.wide 14 []), .pair .ge (.ldr 2) (.wide 0 []), .pair .wadd (.ldr 1) (.ldr 2), .pair .le (.ldr 7) (.ldr 3), .sel (.ldr 8) (.wide 1 []) (.wide 0 []), .sel (.ldr 6) (.ldr 9) (.wide 0 []), .sel (.ldr 5) (.ldr 10) (.wide 0 []), .sel (.ldr 4) (.ldr 11) (.wide 0 [])]
def source6700 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 3), .pair .ge (.ref 1) (.imm 14), .pair .ge (.ref 2) (.imm 0), .pair .wadd (.ref 1) (.ref 2), .pair .le (.ref 7) (.ref 3), .sel (.ref 8) (.imm 1) (.imm 0), .sel (.ref 6) (.ref 9) (.imm 0), .sel (.ref 5) (.ref 10) (.imm 0), .sel (.ref 4) (.ref 11) (.imm 0)]
def machineProc6700 : Proc Load := ⟨4, native6700, (.ldr 12), 112⟩
def vmProc6700 : Proc Arg := ⟨4, source6700, (.ref 12), 112⟩
theorem checked6700 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native6700 (.ldr 12) =
      (vm calls (.ref 12) source6700 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native6700 (.ldr 12)
    source6700 (.ref 12) rfl rfl
#print axioms checked6700

def native6932 : List (Row Load) := [.pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 16 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .eq (.ldr 8) (.wide 1 []), .pair .ge (.ldr 5) (.wide 1 []), .pair .le (.ldr 5) (.wide 64 []), .pair .ge (.ldr 2) (.wide 1 []), .pair .le (.ldr 2) (.ldr 3), .sel (.ldr 13) (.wide 1 []) (.wide 0 []), .sel (.ldr 12) (.ldr 14) (.wide 0 []), .sel (.ldr 11) (.ldr 15) (.wide 0 []), .sel (.ldr 10) (.ldr 16) (.wide 0 []), .sel (.ldr 9) (.ldr 17) (.wide 0 []), .sel (.ldr 6) (.ldr 18) (.wide 0 [])]
def source6932 : List (Row Arg) := [.pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .eq (.ref 0) (.imm 1), .pair .ushr (.ref 1) (.imm 16), .pair .bit_and (.ref 7) (.imm 1), .pair .eq (.ref 8) (.imm 1), .pair .ge (.ref 5) (.imm 1), .pair .le (.ref 5) (.imm 64), .pair .ge (.ref 2) (.imm 1), .pair .le (.ref 2) (.ref 3), .sel (.ref 13) (.imm 1) (.imm 0), .sel (.ref 12) (.ref 14) (.imm 0), .sel (.ref 11) (.ref 15) (.imm 0), .sel (.ref 10) (.ref 16) (.imm 0), .sel (.ref 9) (.ref 17) (.imm 0), .sel (.ref 6) (.ref 18) (.imm 0)]
def machineProc6932 : Proc Load := ⟨4, native6932, (.ldr 19), 176⟩
def vmProc6932 : Proc Arg := ⟨4, source6932, (.ref 19), 176⟩
theorem checked6932 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native6932 (.ldr 19) =
      (vm calls (.ref 19) source6932 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native6932 (.ldr 19)
    source6932 (.ref 19) rfl rfl
#print axioms checked6932

def native7300 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 3) (.wide 0 []), .pair .wadd (.ldr 0) (.ldr 1), .pair .le (.ldr 6) (.ldr 2), .pair .wadd (.ldr 2) (.ldr 3), .pair .le (.ldr 8) (.ldr 0), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 7) (.wide 1 []) (.ldr 10), .sel (.ldr 5) (.wide 1 []) (.ldr 11), .sel (.ldr 4) (.wide 1 []) (.ldr 12)]
def source7300 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 3) (.imm 0), .pair .wadd (.ref 0) (.ref 1), .pair .le (.ref 6) (.ref 2), .pair .wadd (.ref 2) (.ref 3), .pair .le (.ref 8) (.ref 0), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 7) (.imm 1) (.ref 10), .sel (.ref 5) (.imm 1) (.ref 11), .sel (.ref 4) (.imm 1) (.ref 12)]
def machineProc7300 : Proc Load := ⟨4, native7300, (.ldr 13), 128⟩
def vmProc7300 : Proc Arg := ⟨4, source7300, (.ref 13), 128⟩
theorem checked7300 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native7300 (.ldr 13) =
      (vm calls (.ref 13) source7300 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native7300 (.ldr 13)
    source7300 (.ref 13) rfl rfl
#print axioms checked7300

def native7548 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 1 []), .pair .le (.ldr 0) (.wide 8 []), .sel (.ldr 2) (.ldr 3) (.wide 0 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 1) (.wide 2 []), .sel (.ldr 7) (.wide 49 []) (.wide 42 []), .sel (.ldr 6) (.wide 48 []) (.ldr 8), .pair .wadd (.ldr 0) (.wide 39 []), .sel (.ldr 5) (.ldr 9) (.ldr 10), .sel (.ldr 4) (.ldr 11) (.wide 21 [])]
def source7548 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 1), .pair .le (.ref 0) (.imm 8), .sel (.ref 2) (.ref 3) (.imm 0), .pair .eq (.ref 0) (.imm 3), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 1) (.imm 2), .sel (.ref 7) (.imm 49) (.imm 42), .sel (.ref 6) (.imm 48) (.ref 8), .pair .wadd (.ref 0) (.imm 39), .sel (.ref 5) (.ref 9) (.ref 10), .sel (.ref 4) (.ref 11) (.imm 21)]
def machineProc7548 : Proc Load := ⟨2, native7548, (.ldr 12), 112⟩
def vmProc7548 : Proc Arg := ⟨2, source7548, (.ref 12), 112⟩
theorem checked7548 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native7548 (.ldr 12) =
      (vm calls (.ref 12) source7548 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native7548 (.ldr 12)
    source7548 (.ref 12) rfl rfl
#print axioms checked7548

def native7816 : List (Row Load) := [.pair .bit_and (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 4) (.wide 511 []), .pair .ushr (.ldr 0) (.wide 24 []), .pair .bit_and (.ldr 6) (.wide 255 []), .call 68000 [(.ldr 7), (.ldr 2), (.wide 0 [])], .pair .bit_and (.ldr 3) (.wide 65535 []), .call 20584 [(.ldr 5), (.wide 9 []), (.ldr 8), (.ldr 9)]]
def source7816 : List (Row Arg) := [.pair .bit_and (.ref 0) (.ref 1), .pair .bit_and (.ref 4) (.imm 511), .pair .ushr (.ref 0) (.imm 24), .pair .bit_and (.ref 6) (.imm 255), .call 68000 [(.ref 7), (.ref 2), (.imm 0)], .pair .bit_and (.ref 3) (.imm 65535), .call 20584 [(.ref 5), (.imm 9), (.ref 8), (.ref 9)]]
def machineProc7816 : Proc Load := ⟨4, native7816, (.ldr 10), 96⟩
def vmProc7816 : Proc Arg := ⟨4, source7816, (.ref 10), 96⟩
theorem checked7816 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native7816 (.ldr 10) =
      (vm calls (.ref 10) source7816 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native7816 (.ldr 10)
    source7816 (.ref 10) rfl rfl
#print axioms checked7816

def native7988 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 10 []), .pair .eq (.ldr 0) (.wide 12 []), .pair .eq (.ldr 0) (.wide 13 []), .pair .eq (.ldr 0) (.wide 14 []), .pair .eq (.ldr 0) (.wide 15 []), .pair .eq (.ldr 0) (.wide 16 []), .pair .eq (.ldr 0) (.wide 17 []), .pair .eq (.ldr 0) (.wide 18 []), .pair .eq (.ldr 0) (.wide 25 []), .pair .eq (.ldr 0) (.wide 26 []), .pair .eq (.ldr 0) (.wide 28 []), .sel (.ldr 11) (.wide 20 []) (.wide 0 []), .sel (.ldr 10) (.wide 15 []) (.ldr 12), .sel (.ldr 9) (.wide 16 []) (.ldr 13), .sel (.ldr 8) (.wide 12 []) (.ldr 14), .sel (.ldr 7) (.wide 11 []) (.ldr 15), .sel (.ldr 6) (.wide 10 []) (.ldr 16), .sel (.ldr 5) (.wide 7 []) (.ldr 17), .sel (.ldr 4) (.wide 9 []) (.ldr 18), .sel (.ldr 3) (.wide 8 []) (.ldr 19), .sel (.ldr 2) (.wide 6 []) (.ldr 20), .sel (.ldr 1) (.wide 5 []) (.ldr 21)]
def source7988 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 10), .pair .eq (.ref 0) (.imm 12), .pair .eq (.ref 0) (.imm 13), .pair .eq (.ref 0) (.imm 14), .pair .eq (.ref 0) (.imm 15), .pair .eq (.ref 0) (.imm 16), .pair .eq (.ref 0) (.imm 17), .pair .eq (.ref 0) (.imm 18), .pair .eq (.ref 0) (.imm 25), .pair .eq (.ref 0) (.imm 26), .pair .eq (.ref 0) (.imm 28), .sel (.ref 11) (.imm 20) (.imm 0), .sel (.ref 10) (.imm 15) (.ref 12), .sel (.ref 9) (.imm 16) (.ref 13), .sel (.ref 8) (.imm 12) (.ref 14), .sel (.ref 7) (.imm 11) (.ref 15), .sel (.ref 6) (.imm 10) (.ref 16), .sel (.ref 5) (.imm 7) (.ref 17), .sel (.ref 4) (.imm 9) (.ref 18), .sel (.ref 3) (.imm 8) (.ref 19), .sel (.ref 2) (.imm 6) (.ref 20), .sel (.ref 1) (.imm 5) (.ref 21)]
def machineProc7988 : Proc Load := ⟨1, native7988, (.ldr 22), 192⟩
def vmProc7988 : Proc Arg := ⟨1, source7988, (.ref 22), 192⟩
theorem checked7988 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native7988 (.ldr 22) =
      (vm calls (.ref 22) source7988 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native7988 (.ldr 22)
    source7988 (.ref 22) rfl rfl
#print axioms checked7988

def native8500 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 33 []), .pair .gt (.ldr 0) (.wide 126 []), .pair .eq (.ldr 0) (.wide 35 []), .sel (.ldr 3) (.wide 0 []) (.wide 1 []), .sel (.ldr 2) (.wide 0 []) (.ldr 4), .sel (.ldr 1) (.wide 0 []) (.ldr 5)]
def source8500 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 33), .pair .gt (.ref 0) (.imm 126), .pair .eq (.ref 0) (.imm 35), .sel (.ref 3) (.imm 0) (.imm 1), .sel (.ref 2) (.imm 0) (.ref 4), .sel (.ref 1) (.imm 0) (.ref 5)]
def machineProc8500 : Proc Load := ⟨1, native8500, (.ldr 6), 64⟩
def vmProc8500 : Proc Arg := ⟨1, source8500, (.ref 6), 64⟩
theorem checked8500 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native8500 (.ldr 6) =
      (vm calls (.ref 6) source8500 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native8500 (.ldr 6)
    source8500 (.ref 6) rfl rfl
#print axioms checked8500

def native8660 : List (Row Load) := [.pair .ge (.ldr 2) (.wide 1 []), .pair .le (.ldr 2) (.wide 4 []), .sel (.ldr 3) (.ldr 4) (.wide 0 []), .pair .ge (.ldr 1) (.wide 128 []), .pair .le (.ldr 1) (.wide 6144 []), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .eq (.ldr 0) (.wide 0 []), .sel (.ldr 8) (.wide 200 []) (.wide 400 []), .sel (.ldr 5) (.ldr 10) (.wide 400 []), .sel (.ldr 9) (.wide 401 []) (.ldr 11)]
def source8660 : List (Row Arg) := [.pair .ge (.ref 2) (.imm 1), .pair .le (.ref 2) (.imm 4), .sel (.ref 3) (.ref 4) (.imm 0), .pair .ge (.ref 1) (.imm 128), .pair .le (.ref 1) (.imm 6144), .sel (.ref 6) (.ref 7) (.imm 0), .pair .eq (.ref 0) (.imm 0), .sel (.ref 8) (.imm 200) (.imm 400), .sel (.ref 5) (.ref 10) (.imm 400), .sel (.ref 9) (.imm 401) (.ref 11)]
def machineProc8660 : Proc Load := ⟨3, native8660, (.ldr 12), 112⟩
def vmProc8660 : Proc Arg := ⟨3, source8660, (.ref 12), 112⟩
theorem checked8660 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native8660 (.ldr 12) =
      (vm calls (.ref 12) source8660 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native8660 (.ldr 12)
    source8660 (.ref 12) rfl rfl
#print axioms checked8660

def native8916 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 16383⟩]), .pair .bit_or (.ldr 1) (.wide 0 [⟨3, 16384⟩])]
def source8916 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4611686018427387903), .pair .bit_or (.ref 1) (.imm 4611686018427387904)]
def machineProc8916 : Proc Load := ⟨1, native8916, (.ldr 2), 32⟩
def vmProc8916 : Proc Arg := ⟨1, source8916, (.ref 2), 32⟩
theorem checked8916 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native8916 (.ldr 2) =
      (vm calls (.ref 2) source8916 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native8916 (.ldr 2)
    source8916 (.ref 2) rfl rfl
#print axioms checked8916

def native8992 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 26 []), .pair .bit_and (.ldr 2) (.wide 63 []), .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 1023⟩]), .pair .bit_and (.ldr 4) (.wide 4095 []), .pair .shl (.ldr 5) (.wide 10 []), .pair .ushr (.ldr 4) (.wide 5 []), .pair .bit_and (.ldr 7) (.wide 4095 []), .pair .shl (.ldr 8) (.wide 10 []), .pair .bit_and (.ldr 4) (.wide 31 []), .pair .bit_or (.ldr 9) (.ldr 10), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 127⟩]), .pair .wsub (.ldr 4) (.ldr 1), .pair .bit_and (.ldr 13) (.wide 65535 [⟨1, 1023⟩]), .pair .bit_and (.ldr 4) (.wide 15 []), .pair .bit_xor (.ldr 15) (.wide 1 []), .pair .shl (.ldr 16) (.wide 12 []), .pair .eq (.ldr 3) (.wide 14 []), .pair .eq (.ldr 3) (.wide 15 []), .pair .eq (.ldr 3) (.wide 16 []), .pair .eq (.ldr 3) (.wide 17 []), .pair .eq (.ldr 3) (.wide 18 []), .pair .eq (.ldr 3) (.wide 19 []), .pair .eq (.ldr 3) (.wide 20 []), .pair .eq (.ldr 3) (.wide 21 []), .pair .eq (.ldr 3) (.wide 22 []), .sel (.ldr 26) (.wide 9513 [⟨1, 39626⟩]) (.wide 0 []), .sel (.ldr 25) (.wide 10537 [⟨1, 39626⟩]) (.ldr 27), .sel (.ldr 24) (.wide 8489 [⟨1, 39626⟩]) (.ldr 28), .sel (.ldr 23) (.wide 32041 [⟨1, 39690⟩]) (.ldr 29), .sel (.ldr 22) (.wide 297 [⟨1, 51978⟩]) (.ldr 30), .sel (.ldr 21) (.wide 297 [⟨1, 35594⟩]) (.ldr 31), .sel (.ldr 20) (.wide 297 [⟨1, 51722⟩]) (.ldr 32), .sel (.ldr 19) (.wide 297 [⟨1, 43530⟩]) (.ldr 33), .sel (.ldr 18) (.wide 297 [⟨1, 35338⟩]) (.ldr 34), .pair .eq (.ldr 3) (.wide 7 []), .pair .bit_or (.wide 0 [⟨1, 37888⟩]) (.ldr 14), .pair .eq (.ldr 3) (.wide 8 []), .pair .eq (.ldr 3) (.wide 9 []), .pair .eq (.ldr 3) (.wide 10 []), .pair .eq (.ldr 3) (.wide 11 []), .pair .eq (.ldr 3) (.wide 12 []), .pair .bit_or (.wide 2025 [⟨1, 39583⟩]) (.ldr 17), .pair .eq (.ldr 3) (.wide 13 []), .sel (.ldr 44) (.wide 960 [⟨1, 54879⟩]) (.ldr 35), .sel (.ldr 42) (.ldr 43) (.ldr 45), .sel (.ldr 41) (.wide 319 [⟨1, 60170⟩]) (.ldr 46), .sel (.ldr 40) (.wide 4425 [⟨1, 39563⟩]) (.ldr 47), .sel (.ldr 39) (.wide 319 [⟨1, 61696⟩]) (.ldr 48), .sel (.ldr 38) (.wide 1001 [⟨1, 43520⟩]) (.ldr 49), .sel (.ldr 36) (.ldr 37) (.ldr 50), .pair .eq (.ldr 3) (.wide 1 []), .pair .bit_or (.wide 1023 [⟨1, 53504⟩]) (.ldr 6), .pair .eq (.ldr 3) (.wide 2 []), .pair .bit_or (.wide 1023 [⟨1, 37120⟩]) (.ldr 6), .pair .eq (.ldr 3) (.wide 3 []), .pair .bit_or (.wide 992 [⟨1, 63744⟩]) (.ldr 11), .pair .eq (.ldr 3) (.wide 4 []), .pair .bit_or (.wide 992 [⟨1, 63808⟩]) (.ldr 11), .pair .eq (.ldr 3) (.wide 5 []), .pair .bit_or (.wide 0 [⟨1, 53888⟩]) (.ldr 12), .pair .eq (.ldr 3) (.wide 6 []), .pair .bit_or (.wide 0 [⟨1, 62080⟩]) (.ldr 12), .sel (.ldr 62) (.ldr 63) (.ldr 51), .sel (.ldr 60) (.ldr 61) (.ldr 64), .sel (.ldr 58) (.ldr 59) (.ldr 65), .sel (.ldr 56) (.ldr 57) (.ldr 66), .sel (.ldr 54) (.ldr 55) (.ldr 67), .sel (.ldr 52) (.ldr 53) (.ldr 68)]
def source8992 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 26), .pair .bit_and (.ref 2) (.imm 63), .pair .bit_and (.ref 0) (.imm 67108863), .pair .bit_and (.ref 4) (.imm 4095), .pair .shl (.ref 5) (.imm 10), .pair .ushr (.ref 4) (.imm 5), .pair .bit_and (.ref 7) (.imm 4095), .pair .shl (.ref 8) (.imm 10), .pair .bit_and (.ref 4) (.imm 31), .pair .bit_or (.ref 9) (.ref 10), .pair .bit_and (.ref 4) (.imm 8388607), .pair .wsub (.ref 4) (.ref 1), .pair .bit_and (.ref 13) (.imm 67108863), .pair .bit_and (.ref 4) (.imm 15), .pair .bit_xor (.ref 15) (.imm 1), .pair .shl (.ref 16) (.imm 12), .pair .eq (.ref 3) (.imm 14), .pair .eq (.ref 3) (.imm 15), .pair .eq (.ref 3) (.imm 16), .pair .eq (.ref 3) (.imm 17), .pair .eq (.ref 3) (.imm 18), .pair .eq (.ref 3) (.imm 19), .pair .eq (.ref 3) (.imm 20), .pair .eq (.ref 3) (.imm 21), .pair .eq (.ref 3) (.imm 22), .sel (.ref 26) (.imm 2596939049) (.imm 0), .sel (.ref 25) (.imm 2596940073) (.ref 27), .sel (.ref 24) (.imm 2596938025) (.ref 28), .sel (.ref 23) (.imm 2601155881) (.ref 29), .sel (.ref 22) (.imm 3406430505) (.ref 30), .sel (.ref 21) (.imm 2332688681) (.ref 31), .sel (.ref 20) (.imm 3389653289) (.ref 32), .sel (.ref 19) (.imm 2852782377) (.ref 33), .sel (.ref 18) (.imm 2315911465) (.ref 34), .pair .eq (.ref 3) (.imm 7), .pair .bit_or (.imm 2483027968) (.ref 14), .pair .eq (.ref 3) (.imm 8), .pair .eq (.ref 3) (.imm 9), .pair .eq (.ref 3) (.imm 10), .pair .eq (.ref 3) (.imm 11), .pair .eq (.ref 3) (.imm 12), .pair .bit_or (.imm 2594113513) (.ref 17), .pair .eq (.ref 3) (.imm 13), .sel (.ref 44) (.imm 3596551104) (.ref 35), .sel (.ref 42) (.ref 43) (.ref 45), .sel (.ref 41) (.imm 3943301439) (.ref 46), .sel (.ref 40) (.imm 2592805193) (.ref 47), .sel (.ref 39) (.imm 4043309375) (.ref 48), .sel (.ref 38) (.imm 2852127721) (.ref 49), .sel (.ref 36) (.ref 37) (.ref 50), .pair .eq (.ref 3) (.imm 1), .pair .bit_or (.imm 3506439167) (.ref 6), .pair .eq (.ref 3) (.imm 2), .pair .bit_or (.imm 2432697343) (.ref 6), .pair .eq (.ref 3) (.imm 3), .pair .bit_or (.imm 4177527776) (.ref 11), .pair .eq (.ref 3) (.imm 4), .pair .bit_or (.imm 4181722080) (.ref 11), .pair .eq (.ref 3) (.imm 5), .pair .bit_or (.imm 3531603968) (.ref 12), .pair .eq (.ref 3) (.imm 6), .pair .bit_or (.imm 4068474880) (.ref 12), .sel (.ref 62) (.ref 63) (.ref 51), .sel (.ref 60) (.ref 61) (.ref 64), .sel (.ref 58) (.ref 59) (.ref 65), .sel (.ref 56) (.ref 57) (.ref 66), .sel (.ref 54) (.ref 55) (.ref 67), .sel (.ref 52) (.ref 53) (.ref 68)]
def machineProc8992 : Proc Load := ⟨2, native8992, (.ldr 69), 576⟩
def vmProc8992 : Proc Arg := ⟨2, source8992, (.ref 69), 576⟩
theorem checked8992 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 576 native8992 (.ldr 69) =
      (vm calls (.ref 69) source8992 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 576 native8992 (.ldr 69)
    source8992 (.ref 69) rfl rfl
#print axioms checked8992

def native10476 : List (Row Load) := [.pair .bit_or (.ldr 0) (.wide 1792 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 4 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .eq (.ldr 8) (.wide 0 []), .sel (.ldr 6) (.ldr 9) (.wide 0 []), .sel (.ldr 5) (.ldr 10) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 2 []), .pair .bit_and (.ldr 12) (.wide 1 []), .pair .eq (.ldr 13) (.wide 1 []), .pair .eq (.ldr 2) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 16) (.ldr 4) (.ldr 0), .sel (.ldr 15) (.wide 0 []) (.ldr 17), .pair .ushr (.ldr 1) (.wide 1 []), .pair .bit_and (.ldr 19) (.wide 1 []), .pair .eq (.ldr 20) (.wide 1 []), .pair .bit_or (.ldr 0) (.wide 1536 []), .sel (.ldr 11) (.ldr 22) (.ldr 4), .sel (.ldr 21) (.ldr 23) (.ldr 0), .sel (.ldr 14) (.ldr 18) (.ldr 24)]
def source10476 : List (Row Arg) := [.pair .bit_or (.ref 0) (.imm 1792), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 3) (.imm 1), .pair .ushr (.ref 1) (.imm 4), .pair .bit_and (.ref 7) (.imm 1), .pair .eq (.ref 8) (.imm 0), .sel (.ref 6) (.ref 9) (.imm 0), .sel (.ref 5) (.ref 10) (.imm 0), .pair .ushr (.ref 1) (.imm 2), .pair .bit_and (.ref 12) (.imm 1), .pair .eq (.ref 13) (.imm 1), .pair .eq (.ref 2) (.imm 0), .pair .eq (.ref 2) (.imm 1), .sel (.ref 16) (.ref 4) (.ref 0), .sel (.ref 15) (.imm 0) (.ref 17), .pair .ushr (.ref 1) (.imm 1), .pair .bit_and (.ref 19) (.imm 1), .pair .eq (.ref 20) (.imm 1), .pair .bit_or (.ref 0) (.imm 1536), .sel (.ref 11) (.ref 22) (.ref 4), .sel (.ref 21) (.ref 23) (.ref 0), .sel (.ref 14) (.ref 18) (.ref 24)]
def machineProc10476 : Proc Load := ⟨4, native10476, (.ldr 25), 224⟩
def vmProc10476 : Proc Arg := ⟨4, source10476, (.ref 25), 224⟩
theorem checked10476 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native10476 (.ldr 25) =
      (vm calls (.ref 25) source10476 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native10476 (.ldr 25)
    source10476 (.ref 25) rfl rfl
#print axioms checked10476

def native10952 : List (Row Load) := [.pair .gt (.ldr 0) (.wide 32 []), .sel (.ldr 1) (.wide 266 []) (.wide 0 [])]
def source10952 : List (Row Arg) := [.pair .gt (.ref 0) (.imm 32), .sel (.ref 1) (.imm 266) (.imm 0)]
def machineProc10952 : Proc Load := ⟨1, native10952, (.ldr 2), 32⟩
def vmProc10952 : Proc Arg := ⟨1, source10952, (.ref 2), 32⟩
theorem checked10952 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native10952 (.ldr 2) =
      (vm calls (.ref 2) source10952 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native10952 (.ldr 2)
    source10952 (.ref 2) rfl rfl
#print axioms checked10952

def native11024 : List (Row Load) := [.pair .wmul (.ldr 1) (.wide 38 []), .pair .wadd (.ldr 0) (.ldr 2)]
def source11024 : List (Row Arg) := [.pair .wmul (.ref 1) (.imm 38), .pair .wadd (.ref 0) (.ref 2)]
def machineProc11024 : Proc Load := ⟨2, native11024, (.ldr 3), 48⟩
def vmProc11024 : Proc Arg := ⟨2, source11024, (.ref 3), 48⟩
theorem checked11024 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native11024 (.ldr 3) =
      (vm calls (.ref 3) source11024 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native11024 (.ldr 3)
    source11024 (.ref 3) rfl rfl
#print axioms checked11024

def native11088 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 32767 []), .pair .wadd (.ldr 1) (.wide 1 []), .pair .bit_and (.ldr 2) (.wide 32767 []), .pair .eq (.ldr 3) (.wide 0 []), .sel (.ldr 4) (.wide 1 []) (.ldr 3)]
def source11088 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 32767), .pair .wadd (.ref 1) (.imm 1), .pair .bit_and (.ref 2) (.imm 32767), .pair .eq (.ref 3) (.imm 0), .sel (.ref 4) (.imm 1) (.ref 3)]
def machineProc11088 : Proc Load := ⟨1, native11088, (.ldr 5), 64⟩
def vmProc11088 : Proc Arg := ⟨1, source11088, (.ref 5), 64⟩
theorem checked11088 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native11088 (.ldr 5) =
      (vm calls (.ref 5) source11088 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native11088 (.ldr 5)
    source11088 (.ref 5) rfl rfl
#print axioms checked11088

def native11208 : List (Row Load) := [.pair .ushr (.ldr 1) (.wide 26 []), .pair .wmul (.ldr 2) (.wide 5 []), .pair .wadd (.ldr 0) (.ldr 3)]
def source11208 : List (Row Arg) := [.pair .ushr (.ref 1) (.imm 26), .pair .wmul (.ref 2) (.imm 5), .pair .wadd (.ref 0) (.ref 3)]
def machineProc11208 : Proc Load := ⟨2, native11208, (.ldr 4), 48⟩
def vmProc11208 : Proc Arg := ⟨2, source11208, (.ref 4), 48⟩
theorem checked11208 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native11208 (.ldr 4) =
      (vm calls (.ref 4) source11208 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native11208 (.ldr 4)
    source11208 (.ref 4) rfl rfl
#print axioms checked11208

def native11288 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 3) (.wide 0 []), .pair .eq (.ldr 2) (.ldr 3), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 5) (.wide 1 []) (.ldr 7), .sel (.ldr 4) (.wide 1 []) (.ldr 8)]
def source11288 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .eq (.ref 2) (.imm 4294967295), .pair .eq (.ref 3) (.imm 0), .pair .eq (.ref 2) (.ref 3), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 5) (.imm 1) (.ref 7), .sel (.ref 4) (.imm 1) (.ref 8)]
def machineProc11288 : Proc Load := ⟨2, native11288, (.ldr 9), 96⟩
def vmProc11288 : Proc Arg := ⟨2, source11288, (.ref 9), 96⟩
theorem checked11288 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native11288 (.ldr 9) =
      (vm calls (.ref 9) source11288 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native11288 (.ldr 9)
    source11288 (.ref 9) rfl rfl
#print axioms checked11288

def native11496 : List (Row Load) := [.pair .bit_and (.ldr 2) (.wide 1 []), .pair .wsub (.wide 0 []) (.ldr 3), .pair .bit_xor (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 4) (.ldr 5), .pair .bit_xor (.ldr 0) (.ldr 6)]
def source11496 : List (Row Arg) := [.pair .bit_and (.ref 2) (.imm 1), .pair .wsub (.imm 0) (.ref 3), .pair .bit_xor (.ref 0) (.ref 1), .pair .bit_and (.ref 4) (.ref 5), .pair .bit_xor (.ref 0) (.ref 6)]
def machineProc11496 : Proc Load := ⟨3, native11496, (.ldr 7), 80⟩
def vmProc11496 : Proc Arg := ⟨3, source11496, (.ref 7), 80⟩
theorem checked11496 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native11496 (.ldr 7) =
      (vm calls (.ref 7) source11496 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native11496 (.ldr 7)
    source11496 (.ref 7) rfl rfl
#print axioms checked11496

def native11612 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 255 []), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .eq (.ldr 3) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 1 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .eq (.ldr 6) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 2 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .eq (.ldr 9) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 3 []), .pair .bit_and (.ldr 11) (.wide 1 []), .pair .eq (.ldr 12) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 4 []), .pair .bit_and (.ldr 14) (.wide 1 []), .pair .eq (.ldr 15) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 5 []), .pair .bit_and (.ldr 17) (.wide 1 []), .pair .eq (.ldr 18) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 6 []), .pair .bit_and (.ldr 20) (.wide 1 []), .pair .eq (.ldr 21) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 7 []), .pair .bit_and (.ldr 23) (.wide 1 []), .pair .eq (.ldr 24) (.wide 0 []), .sel (.ldr 25) (.wide 7 []) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .sel (.ldr 22) (.wide 6 []) (.ldr 26), .sel (.ldr 19) (.wide 5 []) (.ldr 27), .sel (.ldr 16) (.wide 4 []) (.ldr 28), .sel (.ldr 13) (.wide 3 []) (.ldr 29), .sel (.ldr 10) (.wide 2 []) (.ldr 30), .sel (.ldr 7) (.wide 1 []) (.ldr 31), .sel (.ldr 4) (.wide 0 []) (.ldr 32)]
def source11612 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 255), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 2) (.imm 1), .pair .eq (.ref 3) (.imm 0), .pair .ushr (.ref 1) (.imm 1), .pair .bit_and (.ref 5) (.imm 1), .pair .eq (.ref 6) (.imm 0), .pair .ushr (.ref 1) (.imm 2), .pair .bit_and (.ref 8) (.imm 1), .pair .eq (.ref 9) (.imm 0), .pair .ushr (.ref 1) (.imm 3), .pair .bit_and (.ref 11) (.imm 1), .pair .eq (.ref 12) (.imm 0), .pair .ushr (.ref 1) (.imm 4), .pair .bit_and (.ref 14) (.imm 1), .pair .eq (.ref 15) (.imm 0), .pair .ushr (.ref 1) (.imm 5), .pair .bit_and (.ref 17) (.imm 1), .pair .eq (.ref 18) (.imm 0), .pair .ushr (.ref 1) (.imm 6), .pair .bit_and (.ref 20) (.imm 1), .pair .eq (.ref 21) (.imm 0), .pair .ushr (.ref 1) (.imm 7), .pair .bit_and (.ref 23) (.imm 1), .pair .eq (.ref 24) (.imm 0), .sel (.ref 25) (.imm 7) (.imm 18446744073709551615), .sel (.ref 22) (.imm 6) (.ref 26), .sel (.ref 19) (.imm 5) (.ref 27), .sel (.ref 16) (.imm 4) (.ref 28), .sel (.ref 13) (.imm 3) (.ref 29), .sel (.ref 10) (.imm 2) (.ref 30), .sel (.ref 7) (.imm 1) (.ref 31), .sel (.ref 4) (.imm 0) (.ref 32)]
def machineProc11612 : Proc Load := ⟨1, native11612, (.ldr 33), 288⟩
def vmProc11612 : Proc Arg := ⟨1, source11612, (.ref 33), 288⟩
theorem checked11612 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 288 native11612 (.ldr 33) =
      (vm calls (.ref 33) source11612 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 288 native11612 (.ldr 33)
    source11612 (.ref 33) rfl rfl
#print axioms checked11612

def native12276 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 1 []), .pair .gt (.ldr 0) (.wide 15 []), .sel (.ldr 2) (.wide 0 []) (.ldr 0), .sel (.ldr 1) (.wide 0 []) (.ldr 3)]
def source12276 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 1), .pair .gt (.ref 0) (.imm 15), .sel (.ref 2) (.imm 0) (.ref 0), .sel (.ref 1) (.imm 0) (.ref 3)]
def machineProc12276 : Proc Load := ⟨1, native12276, (.ldr 4), 48⟩
def vmProc12276 : Proc Arg := ⟨1, source12276, (.ref 4), 48⟩
theorem checked12276 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native12276 (.ldr 4) =
      (vm calls (.ref 4) source12276 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native12276 (.ldr 4)
    source12276 (.ref 4) rfl rfl
#print axioms checked12276

def native12392 : List (Row Load) := [.pair .bit_and (.ldr 1) (.wide 65535 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .shl (.ldr 4) (.wide 16 []), .pair .bit_and (.ldr 2) (.wide 255 []), .pair .shl (.ldr 6) (.wide 24 []), .pair .bit_or (.ldr 5) (.ldr 7), .pair .bit_or (.ldr 3) (.ldr 8)]
def source12392 : List (Row Arg) := [.pair .bit_and (.ref 1) (.imm 65535), .pair .bit_and (.ref 0) (.imm 255), .pair .shl (.ref 4) (.imm 16), .pair .bit_and (.ref 2) (.imm 255), .pair .shl (.ref 6) (.imm 24), .pair .bit_or (.ref 5) (.ref 7), .pair .bit_or (.ref 3) (.ref 8)]
def machineProc12392 : Proc Load := ⟨3, native12392, (.ldr 9), 96⟩
def vmProc12392 : Proc Arg := ⟨3, source12392, (.ref 9), 96⟩
theorem checked12392 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native12392 (.ldr 9) =
      (vm calls (.ref 9) source12392 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native12392 (.ldr 9)
    source12392 (.ref 9) rfl rfl
#print axioms checked12392

def native12540 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 1023⟩])]
def source12540 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 67108863)]
def machineProc12540 : Proc Load := ⟨1, native12540, (.ldr 1), 32⟩
def vmProc12540 : Proc Arg := ⟨1, source12540, (.ref 1), 32⟩
theorem checked12540 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native12540 (.ldr 1) =
      (vm calls (.ref 1) source12540 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native12540 (.ldr 1)
    source12540 (.ref 1) rfl rfl
#print axioms checked12540

def native12588 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .wadd (.ldr 1) (.ldr 2), .pair .le (.ldr 4) (.wide 17408 []), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.ldr 6) (.wide 0 [])]
def source12588 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .wadd (.ref 1) (.ref 2), .pair .le (.ref 4) (.imm 17408), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 3) (.ref 6) (.imm 0)]
def machineProc12588 : Proc Load := ⟨3, native12588, (.ldr 7), 80⟩
def vmProc12588 : Proc Arg := ⟨3, source12588, (.ref 7), 80⟩
theorem checked12588 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native12588 (.ldr 7) =
      (vm calls (.ref 7) source12588 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native12588 (.ldr 7)
    source12588 (.ref 7) rfl rfl
#print axioms checked12588

def native12728 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 46 []), .pair .ge (.ldr 0) (.wide 48 []), .pair .le (.ldr 0) (.wide 58 []), .sel (.ldr 2) (.ldr 3) (.wide 0 []), .pair .ge (.ldr 0) (.wide 65 []), .pair .le (.ldr 0) (.wide 70 []), .sel (.ldr 5) (.ldr 6) (.wide 0 []), .pair .ge (.ldr 0) (.wide 97 []), .pair .le (.ldr 0) (.wide 102 []), .sel (.ldr 8) (.ldr 9) (.wide 0 []), .sel (.ldr 10) (.wide 1 []) (.wide 0 []), .sel (.ldr 7) (.wide 1 []) (.ldr 11), .sel (.ldr 4) (.wide 1 []) (.ldr 12), .sel (.ldr 1) (.wide 1 []) (.ldr 13)]
def source12728 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 46), .pair .ge (.ref 0) (.imm 48), .pair .le (.ref 0) (.imm 58), .sel (.ref 2) (.ref 3) (.imm 0), .pair .ge (.ref 0) (.imm 65), .pair .le (.ref 0) (.imm 70), .sel (.ref 5) (.ref 6) (.imm 0), .pair .ge (.ref 0) (.imm 97), .pair .le (.ref 0) (.imm 102), .sel (.ref 8) (.ref 9) (.imm 0), .sel (.ref 10) (.imm 1) (.imm 0), .sel (.ref 7) (.imm 1) (.ref 11), .sel (.ref 4) (.imm 1) (.ref 12), .sel (.ref 1) (.imm 1) (.ref 13)]
def machineProc12728 : Proc Load := ⟨1, native12728, (.ldr 14), 128⟩
def vmProc12728 : Proc Arg := ⟨1, source12728, (.ref 14), 128⟩
theorem checked12728 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native12728 (.ldr 14) =
      (vm calls (.ref 14) source12728 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native12728 (.ldr 14)
    source12728 (.ref 14) rfl rfl
#print axioms checked12728

def native13064 : List (Row Load) := [.call 56744 [(.ldr 1)], .pair .eq (.ldr 4) (.wide 2 []), .sel (.ldr 5) (.wide 0 []) (.wide 1 []), .pair .bit_and (.ldr 3) (.wide 1 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 4) (.wide 2 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.ldr 10), .call 57796 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 57796 [(.wide 204 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 57796 [(.wide 401 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 57796 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .pair .eq (.ldr 4) (.wide 6 []), .call 59216 [(.wide 204 []), (.wide 19 []), (.wide 0 []), (.ldr 13)], .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 11) (.wide 1 []), .call 59216 [(.wide 200 []), (.wide 10 []), (.ldr 6), (.ldr 12)], .call 59216 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 15)], .sel (.ldr 19) (.ldr 20) (.ldr 21), .pair .eq (.ldr 2) (.wide 0 []), .call 59216 [(.wide 401 []), (.wide 11 []), (.wide 1 []), (.ldr 14)], .call 65412 [(.ldr 0), (.ldr 4), (.ldr 6), (.ldr 7)], .sel (.ldr 23) (.ldr 24) (.ldr 25), .sel (.ldr 18) (.ldr 22) (.ldr 26), .sel (.ldr 16) (.ldr 17) (.ldr 27)]
def source13064 : List (Row Arg) := [.call 56744 [(.ref 1)], .pair .eq (.ref 4) (.imm 2), .sel (.ref 5) (.imm 0) (.imm 1), .pair .bit_and (.ref 3) (.imm 1), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 4) (.imm 2), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.imm 1) (.ref 10), .call 57796 [(.imm 200), (.imm 1), (.imm 1), (.ref 7)], .call 57796 [(.imm 204), (.imm 1), (.imm 1), (.ref 7)], .call 57796 [(.imm 401), (.imm 1), (.imm 1), (.ref 7)], .call 57796 [(.imm 405), (.imm 1), (.imm 1), (.ref 7)], .pair .eq (.ref 4) (.imm 6), .call 59216 [(.imm 204), (.imm 19), (.imm 0), (.ref 13)], .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 11) (.imm 1), .call 59216 [(.imm 200), (.imm 10), (.ref 6), (.ref 12)], .call 59216 [(.imm 405), (.imm 30), (.imm 1), (.ref 15)], .sel (.ref 19) (.ref 20) (.ref 21), .pair .eq (.ref 2) (.imm 0), .call 59216 [(.imm 401), (.imm 11), (.imm 1), (.ref 14)], .call 65412 [(.ref 0), (.ref 4), (.ref 6), (.ref 7)], .sel (.ref 23) (.ref 24) (.ref 25), .sel (.ref 18) (.ref 22) (.ref 26), .sel (.ref 16) (.ref 17) (.ref 27)]
def machineProc13064 : Proc Load := ⟨4, native13064, (.ldr 28), 240⟩
def vmProc13064 : Proc Arg := ⟨4, source13064, (.ref 28), 240⟩
theorem checked13064 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native13064 (.ldr 28) =
      (vm calls (.ref 28) source13064 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native13064 (.ldr 28)
    source13064 (.ref 28) rfl rfl
#print axioms checked13064

def native13696 : List (Row Load) := [.pair .gt (.ldr 3) (.wide 16320 []), .sel (.ldr 4) (.wide 16320 []) (.ldr 3), .pair .gt (.ldr 5) (.ldr 2), .pair .wsub (.ldr 5) (.ldr 2), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .gt (.ldr 0) (.ldr 1), .pair .wsub (.ldr 0) (.ldr 1), .sel (.ldr 9) (.ldr 10) (.wide 0 []), .pair .lt (.ldr 11) (.wide 1360 []), .sel (.ldr 12) (.ldr 11) (.wide 1360 []), .pair .eq (.ldr 2) (.wide 0 []), .sel (.ldr 14) (.ldr 8) (.wide 0 []), .pair .le (.ldr 13) (.ldr 8), .sel (.ldr 16) (.ldr 13) (.ldr 15), .pair .gt (.ldr 17) (.wide 0 []), .pair .wadd (.ldr 1) (.ldr 17), .pair .eq (.ldr 19) (.ldr 0), .pair .lt (.ldr 17) (.ldr 8), .sel (.ldr 21) (.wide 1 []) (.wide 0 []), .sel (.ldr 20) (.ldr 22) (.wide 0 []), .sel (.ldr 18) (.ldr 23) (.wide 0 []), .pair .bit_and (.ldr 17) (.wide 65535 []), .pair .shl (.ldr 24) (.wide 16 []), .pair .bit_or (.ldr 25) (.ldr 26)]
def source13696 : List (Row Arg) := [.pair .gt (.ref 3) (.imm 16320), .sel (.ref 4) (.imm 16320) (.ref 3), .pair .gt (.ref 5) (.ref 2), .pair .wsub (.ref 5) (.ref 2), .sel (.ref 6) (.ref 7) (.imm 0), .pair .gt (.ref 0) (.ref 1), .pair .wsub (.ref 0) (.ref 1), .sel (.ref 9) (.ref 10) (.imm 0), .pair .lt (.ref 11) (.imm 1360), .sel (.ref 12) (.ref 11) (.imm 1360), .pair .eq (.ref 2) (.imm 0), .sel (.ref 14) (.ref 8) (.imm 0), .pair .le (.ref 13) (.ref 8), .sel (.ref 16) (.ref 13) (.ref 15), .pair .gt (.ref 17) (.imm 0), .pair .wadd (.ref 1) (.ref 17), .pair .eq (.ref 19) (.ref 0), .pair .lt (.ref 17) (.ref 8), .sel (.ref 21) (.imm 1) (.imm 0), .sel (.ref 20) (.ref 22) (.imm 0), .sel (.ref 18) (.ref 23) (.imm 0), .pair .bit_and (.ref 17) (.imm 65535), .pair .shl (.ref 24) (.imm 16), .pair .bit_or (.ref 25) (.ref 26)]
def machineProc13696 : Proc Load := ⟨4, native13696, (.ldr 27), 240⟩
def vmProc13696 : Proc Arg := ⟨4, source13696, (.ref 27), 240⟩
theorem checked13696 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native13696 (.ldr 27) =
      (vm calls (.ref 27) source13696 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native13696 (.ldr 27)
    source13696 (.ref 27) rfl rfl
#print axioms checked13696

def native14228 : List (Row Load) := [.pair .bit_and (.ldr 1) (.wide 3 []), .pair .eq (.ldr 3) (.wide 3 []), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 5) (.wide 32767 []), .call 11088 [(.ldr 6)], .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 7) (.wide 65535 []), .pair .shl (.ldr 9) (.wide 32 []), .pair .bit_or (.ldr 8) (.ldr 10), .pair .bit_and (.ldr 2) (.wide 255 []), .pair .bit_and (.ldr 11) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65280⟩]), .pair .bit_and (.ldr 12) (.wide 255 []), .pair .shl (.ldr 14) (.wide 48 []), .pair .bit_or (.ldr 13) (.ldr 15), .pair .bit_and (.ldr 16) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65279⟩]), .pair .bit_and (.wide 0 []) (.wide 1 []), .pair .shl (.ldr 18) (.wide 56 []), .pair .bit_or (.ldr 17) (.ldr 19), .sel (.ldr 4) (.ldr 20) (.ldr 0)]
def source14228 : List (Row Arg) := [.pair .bit_and (.ref 1) (.imm 3), .pair .eq (.ref 3) (.imm 3), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 5) (.imm 32767), .call 11088 [(.ref 6)], .pair .bit_and (.ref 0) (.imm 18446462603027808255), .pair .bit_and (.ref 7) (.imm 65535), .pair .shl (.ref 9) (.imm 32), .pair .bit_or (.ref 8) (.ref 10), .pair .bit_and (.ref 2) (.imm 255), .pair .bit_and (.ref 11) (.imm 18374967954648334335), .pair .bit_and (.ref 12) (.imm 255), .pair .shl (.ref 14) (.imm 48), .pair .bit_or (.ref 13) (.ref 15), .pair .bit_and (.ref 16) (.imm 18374686479671623679), .pair .bit_and (.imm 0) (.imm 1), .pair .shl (.ref 18) (.imm 56), .pair .bit_or (.ref 17) (.ref 19), .sel (.ref 4) (.ref 20) (.ref 0)]
def machineProc14228 : Proc Load := ⟨3, native14228, (.ldr 21), 192⟩
def vmProc14228 : Proc Arg := ⟨3, source14228, (.ref 21), 192⟩
theorem checked14228 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native14228 (.ldr 21) =
      (vm calls (.ref 21) source14228 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native14228 (.ldr 21)
    source14228 (.ref 21) rfl rfl
#print axioms checked14228

def native14612 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 1) (.ldr 2), .pair .ge (.ldr 3) (.wide 0 []), .pair .le (.ldr 3) (.wide 0 [⟨1, 94⟩]), .pair .bit_and (.ldr 3) (.wide 7 []), .pair .eq (.ldr 8) (.wide 0 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 7) (.ldr 10) (.wide 0 []), .sel (.ldr 6) (.ldr 11) (.wide 0 []), .sel (.ldr 5) (.ldr 12) (.wide 0 []), .sel (.ldr 4) (.ldr 13) (.wide 0 [])]
def source14612 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 1) (.ref 2), .pair .ge (.ref 3) (.imm 0), .pair .le (.ref 3) (.imm 6160384), .pair .bit_and (.ref 3) (.imm 7), .pair .eq (.ref 8) (.imm 0), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 7) (.ref 10) (.imm 0), .sel (.ref 6) (.ref 11) (.imm 0), .sel (.ref 5) (.ref 12) (.imm 0), .sel (.ref 4) (.ref 13) (.imm 0)]
def machineProc14612 : Proc Load := ⟨4, native14612, (.ldr 14), 128⟩
def vmProc14612 : Proc Arg := ⟨4, source14612, (.ref 14), 128⟩
theorem checked14612 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native14612 (.ldr 14) =
      (vm calls (.ref 14) source14612 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native14612 (.ldr 14)
    source14612 (.ref 14) rfl rfl
#print axioms checked14612

def native14892 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 3) (.ldr 4), .pair .bit_xor (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 7) (.ldr 5), .pair .bit_xor (.ldr 6) (.ldr 8), .pair .bit_and (.ldr 9) (.wide 65535 [⟨1, 65535⟩])]
def source14892 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .bit_and (.ref 3) (.ref 4), .pair .bit_xor (.ref 3) (.imm 4294967295), .pair .bit_and (.ref 7) (.ref 5), .pair .bit_xor (.ref 6) (.ref 8), .pair .bit_and (.ref 9) (.imm 4294967295)]
def machineProc14892 : Proc Load := ⟨3, native14892, (.ldr 10), 96⟩
def vmProc14892 : Proc Arg := ⟨3, source14892, (.ref 10), 96⟩
theorem checked14892 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native14892 (.ldr 10) =
      (vm calls (.ref 10) source14892 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native14892 (.ldr 10)
    source14892 (.ref 10) rfl rfl
#print axioms checked14892

def native15076 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 5) (.ldr 7) (.wide 0 []), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 1) (.wide 0 []), .sel (.ldr 10) (.wide 1 []) (.wide 0 []), .sel (.ldr 9) (.ldr 11) (.wide 0 []), .sel (.ldr 4) (.ldr 8) (.ldr 12), .sel (.ldr 3) (.wide 1 []) (.ldr 13)]
def source15076 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 1), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 5) (.ref 7) (.imm 0), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 1) (.imm 0), .sel (.ref 10) (.imm 1) (.imm 0), .sel (.ref 9) (.ref 11) (.imm 0), .sel (.ref 4) (.ref 8) (.ref 12), .sel (.ref 3) (.imm 1) (.ref 13)]
def machineProc15076 : Proc Load := ⟨3, native15076, (.ldr 14), 128⟩
def vmProc15076 : Proc Arg := ⟨3, source15076, (.ref 14), 128⟩
theorem checked15076 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native15076 (.ldr 14) =
      (vm calls (.ref 14) source15076 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native15076 (.ldr 14)
    source15076 (.ref 14) rfl rfl
#print axioms checked15076

def native15376 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .call 29496 [(.ldr 1), (.wide 16 []), (.wide 120 [])], .pair .eq (.ldr 1) (.wide 10 []), .pair .eq (.ldr 1) (.wide 19 []), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 4) (.wide 1 []) (.ldr 6), .sel (.ldr 2) (.ldr 3) (.ldr 7)]
def source15376 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .call 29496 [(.ref 1), (.imm 16), (.imm 120)], .pair .eq (.ref 1) (.imm 10), .pair .eq (.ref 1) (.imm 19), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 4) (.imm 1) (.ref 6), .sel (.ref 2) (.ref 3) (.ref 7)]
def machineProc15376 : Proc Load := ⟨2, native15376, (.ldr 8), 80⟩
def vmProc15376 : Proc Arg := ⟨2, source15376, (.ref 8), 80⟩
theorem checked15376 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native15376 (.ldr 8) =
      (vm calls (.ref 8) source15376 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native15376 (.ldr 8)
    source15376 (.ref 8) rfl rfl
#print axioms checked15376

def native15564 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 20 []), .pair .le (.ldr 0) (.wide 95 []), .sel (.ldr 2) (.ldr 3) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 1 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .eq (.ldr 6) (.wide 1 []), .pair .eq (.ldr 0) (.wide 43 []), .pair .ushr (.ldr 1) (.wide 2 []), .pair .bit_and (.ldr 9) (.wide 1 []), .pair .eq (.ldr 10) (.wide 1 []), .sel (.ldr 8) (.ldr 11) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 13) (.wide 1 []), .pair .eq (.ldr 14) (.wide 1 []), .sel (.ldr 12) (.wide 0 []) (.wide 1 []), .sel (.ldr 7) (.wide 0 []) (.ldr 16), .sel (.ldr 4) (.ldr 17) (.wide 0 []), .sel (.ldr 15) (.ldr 18) (.wide 0 [])]
def source15564 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 20), .pair .le (.ref 0) (.imm 95), .sel (.ref 2) (.ref 3) (.imm 0), .pair .ushr (.ref 1) (.imm 1), .pair .bit_and (.ref 5) (.imm 1), .pair .eq (.ref 6) (.imm 1), .pair .eq (.ref 0) (.imm 43), .pair .ushr (.ref 1) (.imm 2), .pair .bit_and (.ref 9) (.imm 1), .pair .eq (.ref 10) (.imm 1), .sel (.ref 8) (.ref 11) (.imm 0), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 13) (.imm 1), .pair .eq (.ref 14) (.imm 1), .sel (.ref 12) (.imm 0) (.imm 1), .sel (.ref 7) (.imm 0) (.ref 16), .sel (.ref 4) (.ref 17) (.imm 0), .sel (.ref 15) (.ref 18) (.imm 0)]
def machineProc15564 : Proc Load := ⟨2, native15564, (.ldr 19), 176⟩
def vmProc15564 : Proc Arg := ⟨2, source15564, (.ref 19), 176⟩
theorem checked15564 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native15564 (.ldr 19) =
      (vm calls (.ref 19) source15564 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native15564 (.ldr 19)
    source15564 (.ref 19) rfl rfl
#print axioms checked15564

def native15956 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 0) (.ldr 1), .pair .ushr (.ldr 0) (.wide 40 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .eq (.ldr 5) (.wide 0 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.wide 0 []) (.ldr 7), .sel (.ldr 2) (.wide 0 []) (.ldr 8)]
def source15956 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 0) (.ref 1), .pair .ushr (.ref 0) (.imm 40), .pair .bit_and (.ref 4) (.imm 1), .pair .eq (.ref 5) (.imm 0), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 3) (.imm 0) (.ref 7), .sel (.ref 2) (.imm 0) (.ref 8)]
def machineProc15956 : Proc Load := ⟨2, native15956, (.ldr 9), 96⟩
def vmProc15956 : Proc Arg := ⟨2, source15956, (.ref 9), 96⟩
theorem checked15956 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native15956 (.ldr 9) =
      (vm calls (.ref 9) source15956 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native15956 (.ldr 9)
    source15956 (.ref 9) rfl rfl
#print axioms checked15956

def native16152 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .call 28556 [(.ldr 3)], .call 30896 [(.ldr 3), (.ldr 5), (.ldr 6)], .pair .wadd (.ldr 7) (.ldr 8), .pair .bit_and (.ldr 9) (.wide 65535 [⟨1, 65535⟩])]
def source16152 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 4294967295), .call 28556 [(.ref 3)], .call 30896 [(.ref 3), (.ref 5), (.ref 6)], .pair .wadd (.ref 7) (.ref 8), .pair .bit_and (.ref 9) (.imm 4294967295)]
def machineProc16152 : Proc Load := ⟨2, native16152, (.ldr 10), 96⟩
def vmProc16152 : Proc Arg := ⟨2, source16152, (.ref 10), 96⟩
theorem checked16152 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native16152 (.ldr 10) =
      (vm calls (.ref 10) source16152 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native16152 (.ldr 10)
    source16152 (.ref 10) rfl rfl
#print axioms checked16152

def native16352 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 6) (.wide 65535 [⟨1, 255⟩]), .pair .ushr (.ldr 0) (.wide 32 []), .pair .wmul (.ldr 3) (.wide 5 []), .pair .ge (.ldr 1) (.ldr 9), .pair .wmul (.ldr 3) (.wide 10 []), .pair .ge (.ldr 2) (.ldr 11), .pair .ushr (.ldr 8) (.wide 13 []), .pair .wadd (.wide 20 []) (.ldr 13), .pair .wmul (.ldr 3) (.ldr 14), .pair .ge (.ldr 1) (.ldr 15), .pair .ushr (.ldr 7) (.wide 13 []), .pair .wadd (.wide 30 []) (.ldr 17), .pair .wmul (.ldr 3) (.ldr 18), .pair .ge (.ldr 1) (.ldr 19), .pair .le (.ldr 3) (.wide 0 []), .pair .eq (.ldr 5) (.wide 0 []), .pair .eq (.ldr 5) (.wide 1 []), .sel (.ldr 10) (.wide 1 []) (.wide 0 []), .pair .gt (.ldr 7) (.wide 0 []), .sel (.ldr 20) (.wide 2 []) (.wide 0 []), .sel (.ldr 16) (.wide 2 []) (.wide 0 []), .sel (.ldr 12) (.wide 2 []) (.ldr 27), .sel (.ldr 25) (.ldr 26) (.ldr 28), .sel (.ldr 23) (.ldr 24) (.ldr 29), .sel (.ldr 22) (.wide 0 []) (.ldr 30), .sel (.ldr 21) (.wide 0 []) (.ldr 31)]
def source16352 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 6) (.imm 16777215), .pair .ushr (.ref 0) (.imm 32), .pair .wmul (.ref 3) (.imm 5), .pair .ge (.ref 1) (.ref 9), .pair .wmul (.ref 3) (.imm 10), .pair .ge (.ref 2) (.ref 11), .pair .ushr (.ref 8) (.imm 13), .pair .wadd (.imm 20) (.ref 13), .pair .wmul (.ref 3) (.ref 14), .pair .ge (.ref 1) (.ref 15), .pair .ushr (.ref 7) (.imm 13), .pair .wadd (.imm 30) (.ref 17), .pair .wmul (.ref 3) (.ref 18), .pair .ge (.ref 1) (.ref 19), .pair .le (.ref 3) (.imm 0), .pair .eq (.ref 5) (.imm 0), .pair .eq (.ref 5) (.imm 1), .sel (.ref 10) (.imm 1) (.imm 0), .pair .gt (.ref 7) (.imm 0), .sel (.ref 20) (.imm 2) (.imm 0), .sel (.ref 16) (.imm 2) (.imm 0), .sel (.ref 12) (.imm 2) (.ref 27), .sel (.ref 25) (.ref 26) (.ref 28), .sel (.ref 23) (.ref 24) (.ref 29), .sel (.ref 22) (.imm 0) (.ref 30), .sel (.ref 21) (.imm 0) (.ref 31)]
def machineProc16352 : Proc Load := ⟨4, native16352, (.ldr 32), 272⟩
def vmProc16352 : Proc Arg := ⟨4, source16352, (.ref 32), 272⟩
theorem checked16352 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native16352 (.ldr 32) =
      (vm calls (.ref 32) source16352 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native16352 (.ldr 32)
    source16352 (.ref 32) rfl rfl
#print axioms checked16352

def native16956 : List (Row Load) := [.pair .le (.ldr 0) (.ldr 1), .sel (.ldr 2) (.wide 1 []) (.wide 0 [])]
def source16956 : List (Row Arg) := [.pair .le (.ref 0) (.ref 1), .sel (.ref 2) (.imm 1) (.imm 0)]
def machineProc16956 : Proc Load := ⟨2, native16956, (.ldr 3), 48⟩
def vmProc16956 : Proc Arg := ⟨2, source16956, (.ref 3), 48⟩
theorem checked16956 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native16956 (.ldr 3) =
      (vm calls (.ref 3) source16956 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native16956 (.ldr 3)
    source16956 (.ref 3) rfl rfl
#print axioms checked16956

def native17032 : List (Row Load) := [.pair .eq (.ldr 2) (.wide 1 []), .pair .ne (.ldr 0) (.wide 0 []), .pair .ne (.ldr 1) (.wide 0 []), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 4) (.wide 1 []) (.ldr 6), .sel (.ldr 3) (.wide 0 []) (.ldr 7)]
def source17032 : List (Row Arg) := [.pair .eq (.ref 2) (.imm 1), .pair .ne (.ref 0) (.imm 0), .pair .ne (.ref 1) (.imm 0), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 4) (.imm 1) (.ref 6), .sel (.ref 3) (.imm 0) (.ref 7)]
def machineProc17032 : Proc Load := ⟨3, native17032, (.ldr 8), 80⟩
def vmProc17032 : Proc Arg := ⟨3, source17032, (.ref 8), 80⟩
theorem checked17032 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native17032 (.ldr 8) =
      (vm calls (.ref 8) source17032 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native17032 (.ldr 8)
    source17032 (.ref 8) rfl rfl
#print axioms checked17032

def native17200 : List (Row Load) := [.pair .le (.ldr 0) (.ldr 1), .pair .lt (.ldr 1) (.wide 0 [⟨1, 2⟩]), .pair .ge (.ldr 0) (.wide 0 [⟨1, 6⟩]), .sel (.ldr 4) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.wide 1 []) (.ldr 5), .sel (.ldr 2) (.ldr 6) (.wide 0 [])]
def source17200 : List (Row Arg) := [.pair .le (.ref 0) (.ref 1), .pair .lt (.ref 1) (.imm 131072), .pair .ge (.ref 0) (.imm 393216), .sel (.ref 4) (.imm 1) (.imm 0), .sel (.ref 3) (.imm 1) (.ref 5), .sel (.ref 2) (.ref 6) (.imm 0)]
def machineProc17200 : Proc Load := ⟨2, native17200, (.ldr 7), 80⟩
def vmProc17200 : Proc Arg := ⟨2, source17200, (.ref 7), 80⟩
theorem checked17200 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native17200 (.ldr 7) =
      (vm calls (.ref 7) source17200 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native17200 (.ldr 7)
    source17200 (.ref 7) rfl rfl
#print axioms checked17200

def native17372 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .lt (.ldr 1) (.ldr 0), .sel (.ldr 3) (.wide 1 []) (.wide 0 []), .sel (.ldr 2) (.wide 1 []) (.ldr 4)]
def source17372 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .lt (.ref 1) (.ref 0), .sel (.ref 3) (.imm 1) (.imm 0), .sel (.ref 2) (.imm 1) (.ref 4)]
def machineProc17372 : Proc Load := ⟨2, native17372, (.ldr 5), 64⟩
def vmProc17372 : Proc Arg := ⟨2, source17372, (.ref 5), 64⟩
theorem checked17372 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native17372 (.ldr 5) =
      (vm calls (.ref 5) source17372 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native17372 (.ldr 5)
    source17372 (.ref 5) rfl rfl
#print axioms checked17372

def native17492 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 3) (.wide 52 []) (.wide 51 [])]
def source17492 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 1), .sel (.ref 3) (.imm 52) (.imm 51)]
def machineProc17492 : Proc Load := ⟨1, native17492, (.ldr 4), 48⟩
def vmProc17492 : Proc Arg := ⟨1, source17492, (.ref 4), 48⟩
theorem checked17492 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native17492 (.ldr 4) =
      (vm calls (.ref 4) source17492 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native17492 (.ldr 4)
    source17492 (.ref 4) rfl rfl
#print axioms checked17492

def native17596 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .bit_and (.ldr 2) (.wide 255 []), .pair .bit_or (.ldr 5) (.ldr 7), .sel (.ldr 6) (.ldr 8) (.ldr 5), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .bit_and (.ldr 0) (.wide 65280 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 10) (.wide 255 []), .pair .shl (.ldr 12) (.wide 0 []), .pair .bit_or (.ldr 11) (.ldr 13), .pair .bit_and (.ldr 14) (.wide 255 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 9) (.wide 255 []), .pair .shl (.ldr 16) (.wide 8 []), .pair .bit_or (.ldr 15) (.ldr 17)]
def source17596 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 4) (.imm 255), .pair .eq (.ref 3) (.imm 1), .pair .bit_and (.ref 2) (.imm 255), .pair .bit_or (.ref 5) (.ref 7), .sel (.ref 6) (.ref 8) (.ref 5), .pair .bit_and (.ref 1) (.imm 255), .pair .bit_and (.ref 0) (.imm 18446744073709551360), .pair .bit_and (.ref 10) (.imm 255), .pair .shl (.ref 12) (.imm 0), .pair .bit_or (.ref 11) (.ref 13), .pair .bit_and (.ref 14) (.imm 18446744073709486335), .pair .bit_and (.ref 9) (.imm 255), .pair .shl (.ref 16) (.imm 8), .pair .bit_or (.ref 15) (.ref 17)]
def machineProc17596 : Proc Load := ⟨4, native17596, (.ldr 18), 160⟩
def vmProc17596 : Proc Arg := ⟨4, source17596, (.ref 18), 160⟩
theorem checked17596 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native17596 (.ldr 18) =
      (vm calls (.ref 18) source17596 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native17596 (.ldr 18)
    source17596 (.ref 18) rfl rfl
#print axioms checked17596

def native17912 : List (Row Load) := [.pair .gt (.ldr 0) (.wide 0 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 5) (.wide 14464 [⟨1, 1⟩]) (.wide 40000 []), .pair .wadd (.ldr 0) (.ldr 6), .sel (.ldr 4) (.ldr 7) (.ldr 0), .sel (.ldr 3) (.ldr 8) (.wide 0 [])]
def source17912 : List (Row Arg) := [.pair .gt (.ref 0) (.imm 0), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 1), .sel (.ref 5) (.imm 80000) (.imm 40000), .pair .wadd (.ref 0) (.ref 6), .sel (.ref 4) (.ref 7) (.ref 0), .sel (.ref 3) (.ref 8) (.imm 0)]
def machineProc17912 : Proc Load := ⟨3, native17912, (.ldr 9), 96⟩
def vmProc17912 : Proc Arg := ⟨3, source17912, (.ref 9), 96⟩
theorem checked17912 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native17912 (.ldr 9) =
      (vm calls (.ref 9) source17912 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native17912 (.ldr 9)
    source17912 (.ref 9) rfl rfl
#print axioms checked17912

def native18100 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 8 []), .pair .lt (.ldr 0) (.wide 16 []), .sel (.ldr 2) (.wide 25901 [⟨1, 25454⟩, ⟨2, 25711⟩, ⟨3, 28265⟩]) (.wide 103 []), .sel (.ldr 1) (.wide 29300 [⟨1, 28257⟩, ⟨2, 26227⟩, ⟨3, 29285⟩]) (.ldr 3), .pair .bit_and (.ldr 0) (.wide 7 []), .pair .shl (.ldr 5) (.wide 3 []), .pair .ushr (.ldr 4) (.ldr 6), .pair .bit_and (.ldr 7) (.wide 255 [])]
def source18100 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 8), .pair .lt (.ref 0) (.imm 16), .sel (.ref 2) (.imm 7956000646299018541) (.imm 103), .sel (.ref 1) (.imm 8243107338930713204) (.ref 3), .pair .bit_and (.ref 0) (.imm 7), .pair .shl (.ref 5) (.imm 3), .pair .ushr (.ref 4) (.ref 6), .pair .bit_and (.ref 7) (.imm 255)]
def machineProc18100 : Proc Load := ⟨1, native18100, (.ldr 8), 80⟩
def vmProc18100 : Proc Arg := ⟨1, source18100, (.ref 8), 80⟩
theorem checked18100 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native18100 (.ldr 8) =
      (vm calls (.ref 8) source18100 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native18100 (.ldr 8)
    source18100 (.ref 8) rfl rfl
#print axioms checked18100

def native18304 : List (Row Load) := [.pair .wadd (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 1) (.wide 15 [])]
def source18304 : List (Row Arg) := [.pair .wadd (.ref 0) (.imm 1), .pair .bit_and (.ref 1) (.imm 15)]
def machineProc18304 : Proc Load := ⟨1, native18304, (.ldr 2), 32⟩
def vmProc18304 : Proc Arg := ⟨1, source18304, (.ref 2), 32⟩
theorem checked18304 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native18304 (.ldr 2) =
      (vm calls (.ref 2) source18304 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native18304 (.ldr 2)
    source18304 (.ref 2) rfl rfl
#print axioms checked18304

def native18364 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 2 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 4 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 5 []), .pair .bit_and (.ldr 10) (.wide 1 []), .call 56624 [(.ldr 3), (.ldr 9)], .call 57796 [(.wide 200 []), (.wide 1 []), (.wide 0 []), (.ldr 11)], .call 57796 [(.wide 301 []), (.wide 1 []), (.wide 0 []), (.ldr 11)], .call 57796 [(.wide 304 []), (.wide 1 []), (.wide 0 []), (.ldr 11)], .call 57796 [(.wide 404 []), (.wide 1 []), (.wide 0 []), (.ldr 11)], .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 7) (.wide 1 []), .call 59216 [(.wide 404 []), (.wide 3 []), (.ldr 1), (.ldr 16)], .pair .eq (.ldr 12) (.wide 1 []), .call 59216 [(.wide 304 []), (.wide 1 []), (.wide 0 []), (.ldr 15)], .call 59216 [(.wide 200 []), (.wide 1 []), (.ldr 1), (.ldr 13)], .sel (.ldr 20) (.ldr 21) (.ldr 22), .sel (.ldr 18) (.ldr 19) (.ldr 23), .pair .eq (.ldr 5) (.wide 1 []), .call 59216 [(.wide 301 []), (.wide 2 []), (.wide 0 []), (.ldr 14)], .call 59216 [(.wide 404 []), (.wide 3 []), (.ldr 1), (.ldr 16)], .sel (.ldr 25) (.ldr 26) (.ldr 27), .sel (.ldr 17) (.ldr 24) (.ldr 28)]
def source18364 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 2) (.imm 1), .pair .ushr (.ref 0) (.imm 1), .pair .bit_and (.ref 4) (.imm 1), .pair .ushr (.ref 0) (.imm 2), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 0) (.imm 4), .pair .bit_and (.ref 8) (.imm 1), .pair .ushr (.ref 0) (.imm 5), .pair .bit_and (.ref 10) (.imm 1), .call 56624 [(.ref 3), (.ref 9)], .call 57796 [(.imm 200), (.imm 1), (.imm 0), (.ref 11)], .call 57796 [(.imm 301), (.imm 1), (.imm 0), (.ref 11)], .call 57796 [(.imm 304), (.imm 1), (.imm 0), (.ref 11)], .call 57796 [(.imm 404), (.imm 1), (.imm 0), (.ref 11)], .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 7) (.imm 1), .call 59216 [(.imm 404), (.imm 3), (.ref 1), (.ref 16)], .pair .eq (.ref 12) (.imm 1), .call 59216 [(.imm 304), (.imm 1), (.imm 0), (.ref 15)], .call 59216 [(.imm 200), (.imm 1), (.ref 1), (.ref 13)], .sel (.ref 20) (.ref 21) (.ref 22), .sel (.ref 18) (.ref 19) (.ref 23), .pair .eq (.ref 5) (.imm 1), .call 59216 [(.imm 301), (.imm 2), (.imm 0), (.ref 14)], .call 59216 [(.imm 404), (.imm 3), (.ref 1), (.ref 16)], .sel (.ref 25) (.ref 26) (.ref 27), .sel (.ref 17) (.ref 24) (.ref 28)]
def machineProc18364 : Proc Load := ⟨2, native18364, (.ldr 29), 256⟩
def vmProc18364 : Proc Arg := ⟨2, source18364, (.ref 29), 256⟩
theorem checked18364 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 256 native18364 (.ldr 29) =
      (vm calls (.ref 29) source18364 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 256 native18364 (.ldr 29)
    source18364 (.ref 29) rfl rfl
#print axioms checked18364

def native19004 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 1) (.wide 2 []), .sel (.ldr 5) (.wide 2 []) (.wide 306 []), .sel (.ldr 4) (.wide 266 []) (.ldr 6), .pair .eq (.ldr 2) (.wide 2 []), .sel (.ldr 8) (.wide 3 []) (.wide 266 []), .pair .eq (.ldr 0) (.wide 21 []), .pair .eq (.ldr 0) (.wide 23 []), .sel (.ldr 11) (.ldr 9) (.wide 266 []), .sel (.ldr 10) (.ldr 7) (.ldr 12), .pair .eq (.ldr 0) (.wide 22 []), .pair .eq (.ldr 1) (.wide 0 []), .sel (.ldr 15) (.wide 266 []) (.wide 1 []), .pair .eq (.ldr 3) (.wide 0 []), .sel (.ldr 17) (.ldr 13) (.wide 266 []), .sel (.ldr 14) (.ldr 16) (.ldr 18)]
def source19004 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 1) (.imm 2), .sel (.ref 5) (.imm 2) (.imm 306), .sel (.ref 4) (.imm 266) (.ref 6), .pair .eq (.ref 2) (.imm 2), .sel (.ref 8) (.imm 3) (.imm 266), .pair .eq (.ref 0) (.imm 21), .pair .eq (.ref 0) (.imm 23), .sel (.ref 11) (.ref 9) (.imm 266), .sel (.ref 10) (.ref 7) (.ref 12), .pair .eq (.ref 0) (.imm 22), .pair .eq (.ref 1) (.imm 0), .sel (.ref 15) (.imm 266) (.imm 1), .pair .eq (.ref 3) (.imm 0), .sel (.ref 17) (.ref 13) (.imm 266), .sel (.ref 14) (.ref 16) (.ref 18)]
def machineProc19004 : Proc Load := ⟨4, native19004, (.ldr 19), 176⟩
def vmProc19004 : Proc Arg := ⟨4, source19004, (.ref 19), 176⟩
theorem checked19004 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native19004 (.ldr 19) =
      (vm calls (.ref 19) source19004 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native19004 (.ldr 19)
    source19004 (.ref 19) rfl rfl
#print axioms checked19004

def native19396 : List (Row Load) := [.call 34332 [(.ldr 0)], .call 34332 [(.ldr 1)], .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 65535 []), .pair .gt (.ldr 7) (.ldr 5), .pair .eq (.ldr 2) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 8) (.wide 2 []) (.wide 1 []), .sel (.ldr 10) (.ldr 11) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 13) (.wide 2 []) (.wide 0 []), .sel (.ldr 9) (.ldr 12) (.ldr 14)]
def source19396 : List (Row Arg) := [.call 34332 [(.ref 0)], .call 34332 [(.ref 1)], .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 6) (.imm 65535), .pair .gt (.ref 7) (.ref 5), .pair .eq (.ref 2) (.imm 1), .pair .eq (.ref 3) (.imm 1), .sel (.ref 8) (.imm 2) (.imm 1), .sel (.ref 10) (.ref 11) (.imm 1), .pair .eq (.ref 3) (.imm 1), .sel (.ref 13) (.imm 2) (.imm 0), .sel (.ref 9) (.ref 12) (.ref 14)]
def machineProc19396 : Proc Load := ⟨2, native19396, (.ldr 15), 144⟩
def vmProc19396 : Proc Arg := ⟨2, source19396, (.ref 15), 144⟩
theorem checked19396 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native19396 (.ldr 15) =
      (vm calls (.ref 15) source19396 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native19396 (.ldr 15)
    source19396 (.ref 15) rfl rfl
#print axioms checked19396

def native19700 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 0 []), .pair .ge (.ldr 0) (.ldr 2), .pair .ge (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 0) (.wide 31 []), .pair .ushr (.ldr 1) (.ldr 6), .pair .bit_and (.ldr 7) (.wide 1 []), .sel (.ldr 5) (.wide 0 []) (.ldr 8), .sel (.ldr 4) (.wide 0 []) (.ldr 9), .sel (.ldr 3) (.wide 0 []) (.ldr 10)]
def source19700 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 0), .pair .ge (.ref 0) (.ref 2), .pair .ge (.ref 0) (.imm 32), .pair .bit_and (.ref 0) (.imm 31), .pair .ushr (.ref 1) (.ref 6), .pair .bit_and (.ref 7) (.imm 1), .sel (.ref 5) (.imm 0) (.ref 8), .sel (.ref 4) (.imm 0) (.ref 9), .sel (.ref 3) (.imm 0) (.ref 10)]
def machineProc19700 : Proc Load := ⟨3, native19700, (.ldr 11), 112⟩
def vmProc19700 : Proc Arg := ⟨3, source19700, (.ref 11), 112⟩
theorem checked19700 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native19700 (.ldr 11) =
      (vm calls (.ref 11) source19700 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native19700 (.ldr 11)
    source19700 (.ref 11) rfl rfl
#print axioms checked19700

def native19916 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 5) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 32 []), .pair .bit_and (.ldr 7) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 9) (.wide 65535 [⟨1, 65535⟩]), .call 29804 [(.ldr 4)], .pair .wadd (.ldr 10) (.ldr 11), .call 14892 [(.ldr 4), (.ldr 6), (.ldr 8)], .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 13) (.ldr 14), .pair .wadd (.ldr 12) (.ldr 15), .pair .bit_and (.ldr 16) (.wide 65535 [⟨1, 65535⟩])]
def source19916 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 3) (.imm 4294967295), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 5) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 32), .pair .bit_and (.ref 7) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 9) (.imm 4294967295), .call 29804 [(.ref 4)], .pair .wadd (.ref 10) (.ref 11), .call 14892 [(.ref 4), (.ref 6), (.ref 8)], .pair .bit_and (.ref 2) (.imm 4294967295), .pair .wadd (.ref 13) (.ref 14), .pair .wadd (.ref 12) (.ref 15), .pair .bit_and (.ref 16) (.imm 4294967295)]
def machineProc19916 : Proc Load := ⟨3, native19916, (.ldr 17), 160⟩
def vmProc19916 : Proc Arg := ⟨3, source19916, (.ref 17), 160⟩
theorem checked19916 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native19916 (.ldr 17) =
      (vm calls (.ref 17) source19916 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native19916 (.ldr 17)
    source19916 (.ref 17) rfl rfl
#print axioms checked19916

def native20224 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 8 []), .pair .lt (.ldr 0) (.wide 16 []), .sel (.ldr 2) (.wide 12832 [⟨1, 12336⟩, ⟨2, 20256⟩, ⟨3, 3403⟩]) (.wide 10 []), .sel (.ldr 1) (.wide 21576 [⟨1, 20564⟩, ⟨2, 12591⟩, ⟨3, 12590⟩]) (.ldr 3), .pair .bit_and (.ldr 0) (.wide 7 []), .pair .shl (.ldr 5) (.wide 3 []), .pair .ushr (.ldr 4) (.ldr 6), .pair .bit_and (.ldr 7) (.wide 255 [])]
def source20224 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 8), .pair .lt (.ref 0) (.imm 16), .sel (.ref 2) (.imm 957946345412375072) (.imm 10), .sel (.ref 1) (.imm 3543824036068086856) (.ref 3), .pair .bit_and (.ref 0) (.imm 7), .pair .shl (.ref 5) (.imm 3), .pair .ushr (.ref 4) (.ref 6), .pair .bit_and (.ref 7) (.imm 255)]
def machineProc20224 : Proc Load := ⟨1, native20224, (.ldr 8), 80⟩
def vmProc20224 : Proc Arg := ⟨1, source20224, (.ref 8), 80⟩
theorem checked20224 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native20224 (.ldr 8) =
      (vm calls (.ref 8) source20224 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native20224 (.ldr 8)
    source20224 (.ref 8) rfl rfl
#print axioms checked20224

def native20428 : List (Row Load) := [.pair .wsub (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 3) (.wide 0 []), .pair .lt (.ldr 3) (.wide 65535 []), .sel (.ldr 5) (.wide 1 []) (.wide 2 []), .sel (.ldr 4) (.wide 0 []) (.ldr 6)]
def source20428 : List (Row Arg) := [.pair .wsub (.ref 0) (.ref 1), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .eq (.ref 3) (.imm 0), .pair .lt (.ref 3) (.imm 65535), .sel (.ref 5) (.imm 1) (.imm 2), .sel (.ref 4) (.imm 0) (.ref 6)]
def machineProc20428 : Proc Load := ⟨2, native20428, (.ldr 7), 80⟩
def vmProc20428 : Proc Arg := ⟨2, source20428, (.ref 7), 80⟩
theorem checked20428 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native20428 (.ldr 7) =
      (vm calls (.ref 7) source20428 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native20428 (.ldr 7)
    source20428 (.ref 7) rfl rfl
#print axioms checked20428

def native20584 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65280⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 5) (.wide 255 []), .pair .shl (.ldr 7) (.wide 16 []), .pair .bit_or (.ldr 6) (.ldr 8), .pair .bit_and (.ldr 2) (.wide 65535 []), .pair .bit_and (.ldr 9) (.wide 65535 [⟨1, 255⟩, ⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 10) (.wide 65535 []), .pair .shl (.ldr 12) (.wide 24 []), .pair .bit_or (.ldr 11) (.ldr 13), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .bit_and (.ldr 14) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩, ⟨3, 65280⟩]), .pair .bit_and (.ldr 15) (.wide 65535 []), .pair .shl (.ldr 17) (.wide 40 []), .pair .bit_or (.ldr 16) (.ldr 18), .pair .bit_and (.ldr 19) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65279⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 21) (.wide 56 []), .pair .bit_or (.ldr 20) (.ldr 22)]
def source20584 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .bit_and (.ref 1) (.imm 255), .pair .bit_and (.ref 4) (.imm 18446744073692839935), .pair .bit_and (.ref 5) (.imm 255), .pair .shl (.ref 7) (.imm 16), .pair .bit_or (.ref 6) (.ref 8), .pair .bit_and (.ref 2) (.imm 65535), .pair .bit_and (.ref 9) (.imm 18446742974214701055), .pair .bit_and (.ref 10) (.imm 65535), .pair .shl (.ref 12) (.imm 24), .pair .bit_or (.ref 11) (.ref 13), .pair .bit_and (.ref 3) (.imm 65535), .pair .bit_and (.ref 14) (.imm 18374687579183251455), .pair .bit_and (.ref 15) (.imm 65535), .pair .shl (.ref 17) (.imm 40), .pair .bit_or (.ref 16) (.ref 18), .pair .bit_and (.ref 19) (.imm 18374686479671623679), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 21) (.imm 56), .pair .bit_or (.ref 20) (.ref 22)]
def machineProc20584 : Proc Load := ⟨4, native20584, (.ldr 23), 208⟩
def vmProc20584 : Proc Arg := ⟨4, source20584, (.ref 23), 208⟩
theorem checked20584 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native20584 (.ldr 23) =
      (vm calls (.ref 23) source20584 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native20584 (.ldr 23)
    source20584 (.ref 23) rfl rfl
#print axioms checked20584

def native20992 : List (Row Load) := [.pair .bit_xor (.ldr 0) (.ldr 1)]
def source20992 : List (Row Arg) := [.pair .bit_xor (.ref 0) (.ref 1)]
def machineProc20992 : Proc Load := ⟨2, native20992, (.ldr 2), 32⟩
def vmProc20992 : Proc Arg := ⟨2, source20992, (.ref 2), 32⟩
theorem checked20992 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native20992 (.ldr 2) =
      (vm calls (.ref 2) source20992 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native20992 (.ldr 2)
    source20992 (.ref 2) rfl rfl
#print axioms checked20992

def native21040 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .shl (.ldr 1) (.wide 1 []), .pair .gt (.ldr 0) (.ldr 3), .sel (.ldr 4) (.wide 1 []) (.wide 0 []), .sel (.ldr 2) (.wide 0 []) (.ldr 5)]
def source21040 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .shl (.ref 1) (.imm 1), .pair .gt (.ref 0) (.ref 3), .sel (.ref 4) (.imm 1) (.imm 0), .sel (.ref 2) (.imm 0) (.ref 5)]
def machineProc21040 : Proc Load := ⟨2, native21040, (.ldr 6), 64⟩
def vmProc21040 : Proc Arg := ⟨2, source21040, (.ref 6), 64⟩
theorem checked21040 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native21040 (.ldr 6) =
      (vm calls (.ref 6) source21040 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native21040 (.ldr 6)
    source21040 (.ref 6) rfl rfl
#print axioms checked21040

def native21176 : List (Row Load) := [.pair .ushr (.ldr 1) (.wide 48 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .eq (.ldr 7) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 16 []), .pair .bit_and (.ldr 9) (.wide 1 []), .pair .eq (.ldr 10) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 33 []), .pair .bit_and (.ldr 12) (.wide 1 []), .pair .eq (.ldr 13) (.wide 1 []), .sel (.ldr 11) (.ldr 14) (.wide 0 []), .sel (.ldr 8) (.ldr 15) (.wide 0 []), .pair .eq (.ldr 3) (.wide 0 []), .pair .ge (.ldr 3) (.wide 128 []), .sel (.ldr 17) (.wide 1 []) (.ldr 18), .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .gt (.ldr 20) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 32 []), .pair .ge (.ldr 22) (.ldr 2), .sel (.ldr 19) (.ldr 23) (.wide 0 []), .sel (.ldr 21) (.ldr 24) (.wide 0 []), .pair .wsub (.wide 0 []) (.ldr 5), .pair .bit_and (.ldr 5) (.ldr 26), .sel (.ldr 25) (.ldr 27) (.wide 0 []), .sel (.ldr 16) (.ldr 28) (.wide 0 [])]
def source21176 : List (Row Arg) := [.pair .ushr (.ref 1) (.imm 48), .pair .bit_and (.ref 4) (.imm 65535), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 6) (.imm 1), .pair .eq (.ref 7) (.imm 1), .pair .ushr (.ref 1) (.imm 16), .pair .bit_and (.ref 9) (.imm 1), .pair .eq (.ref 10) (.imm 1), .pair .ushr (.ref 1) (.imm 33), .pair .bit_and (.ref 12) (.imm 1), .pair .eq (.ref 13) (.imm 1), .sel (.ref 11) (.ref 14) (.imm 0), .sel (.ref 8) (.ref 15) (.imm 0), .pair .eq (.ref 3) (.imm 0), .pair .ge (.ref 3) (.imm 128), .sel (.ref 17) (.imm 1) (.ref 18), .pair .bit_and (.ref 0) (.imm 4294967295), .pair .gt (.ref 20) (.imm 0), .pair .ushr (.ref 0) (.imm 32), .pair .ge (.ref 22) (.ref 2), .sel (.ref 19) (.ref 23) (.imm 0), .sel (.ref 21) (.ref 24) (.imm 0), .pair .wsub (.imm 0) (.ref 5), .pair .bit_and (.ref 5) (.ref 26), .sel (.ref 25) (.ref 27) (.imm 0), .sel (.ref 16) (.ref 28) (.imm 0)]
def machineProc21176 : Proc Load := ⟨4, native21176, (.ldr 29), 256⟩
def vmProc21176 : Proc Arg := ⟨4, source21176, (.ref 29), 256⟩
theorem checked21176 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 256 native21176 (.ldr 29) =
      (vm calls (.ref 29) source21176 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 256 native21176 (.ldr 29)
    source21176 (.ref 29) rfl rfl
#print axioms checked21176

def native21720 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 24 []), .pair .bit_and (.ldr 8) (.wide 65535 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .eq (.ldr 9) (.wide 65535 []), .pair .bit_and (.ldr 2) (.wide 65535 []), .pair .eq (.ldr 9) (.ldr 12), .sel (.ldr 11) (.wide 1 []) (.ldr 13), .pair .bit_and (.ldr 5) (.ldr 10), .pair .eq (.ldr 15) (.ldr 10), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .eq (.ldr 7) (.ldr 17), .sel (.ldr 16) (.wide 1 []) (.wide 0 []), .sel (.ldr 14) (.ldr 19) (.wide 0 []), .sel (.ldr 18) (.ldr 20) (.wide 0 [])]
def source21720 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 6) (.imm 255), .pair .ushr (.ref 0) (.imm 24), .pair .bit_and (.ref 8) (.imm 65535), .pair .bit_and (.ref 3) (.imm 65535), .pair .eq (.ref 9) (.imm 65535), .pair .bit_and (.ref 2) (.imm 65535), .pair .eq (.ref 9) (.ref 12), .sel (.ref 11) (.imm 1) (.ref 13), .pair .bit_and (.ref 5) (.ref 10), .pair .eq (.ref 15) (.ref 10), .pair .bit_and (.ref 1) (.imm 255), .pair .eq (.ref 7) (.ref 17), .sel (.ref 16) (.imm 1) (.imm 0), .sel (.ref 14) (.ref 19) (.imm 0), .sel (.ref 18) (.ref 20) (.imm 0)]
def machineProc21720 : Proc Load := ⟨4, native21720, (.ldr 21), 192⟩
def vmProc21720 : Proc Arg := ⟨4, source21720, (.ref 21), 192⟩
theorem checked21720 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native21720 (.ldr 21) =
      (vm calls (.ref 21) source21720 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native21720 (.ldr 21)
    source21720 (.ref 21) rfl rfl
#print axioms checked21720

def native22096 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 17 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 18 []), .pair .bit_and (.ldr 10) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 26 []), .pair .bit_and (.ldr 12) (.wide 1 []), .pair .ge (.ldr 5) (.wide 1 []), .pair .le (.ldr 5) (.wide 64 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 15) (.ldr 16) (.wide 0 []), .sel (.ldr 14) (.ldr 17) (.wide 0 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 16384 []), .sel (.ldr 19) (.ldr 20) (.wide 0 []), .call 15076 [(.ldr 2), (.ldr 9), (.ldr 3)], .pair .eq (.ldr 22) (.wide 1 []), .pair .eq (.ldr 13) (.wide 1 []), .pair .eq (.ldr 9) (.wide 1 []), .pair .lt (.ldr 11) (.wide 64 []), .sel (.ldr 25) (.wide 1 []) (.ldr 26), .sel (.ldr 24) (.ldr 27) (.wide 0 []), .pair .eq (.ldr 9) (.wide 1 []), .sel (.ldr 29) (.wide 200 []) (.wide 201 []), .sel (.ldr 28) (.ldr 30) (.wide 507 []), .sel (.ldr 23) (.ldr 31) (.wide 409 []), .sel (.ldr 21) (.ldr 32) (.wide 413 []), .sel (.ldr 18) (.ldr 33) (.wide 400 [])]
def source22096 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 0) (.imm 17), .pair .bit_and (.ref 8) (.imm 1), .pair .ushr (.ref 0) (.imm 18), .pair .bit_and (.ref 10) (.imm 255), .pair .ushr (.ref 0) (.imm 26), .pair .bit_and (.ref 12) (.imm 1), .pair .ge (.ref 5) (.imm 1), .pair .le (.ref 5) (.imm 64), .pair .eq (.ref 7) (.imm 1), .sel (.ref 15) (.ref 16) (.imm 0), .sel (.ref 14) (.ref 17) (.imm 0), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 16384), .sel (.ref 19) (.ref 20) (.imm 0), .call 15076 [(.ref 2), (.ref 9), (.ref 3)], .pair .eq (.ref 22) (.imm 1), .pair .eq (.ref 13) (.imm 1), .pair .eq (.ref 9) (.imm 1), .pair .lt (.ref 11) (.imm 64), .sel (.ref 25) (.imm 1) (.ref 26), .sel (.ref 24) (.ref 27) (.imm 0), .pair .eq (.ref 9) (.imm 1), .sel (.ref 29) (.imm 200) (.imm 201), .sel (.ref 28) (.ref 30) (.imm 507), .sel (.ref 23) (.ref 31) (.imm 409), .sel (.ref 21) (.ref 32) (.imm 413), .sel (.ref 18) (.ref 33) (.imm 400)]
def machineProc22096 : Proc Load := ⟨4, native22096, (.ldr 34), 288⟩
def vmProc22096 : Proc Arg := ⟨4, source22096, (.ref 34), 288⟩
theorem checked22096 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 288 native22096 (.ldr 34) =
      (vm calls (.ref 34) source22096 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 288 native22096 (.ldr 34)
    source22096 (.ref 34) rfl rfl
#print axioms checked22096

def native22760 : List (Row Load) := [.call 34084 [(.ldr 0)], .call 34084 [(.ldr 1)], .pair .ge (.ldr 2) (.ldr 3), .sel (.ldr 4) (.ldr 0) (.ldr 1), .pair .eq (.ldr 5) (.wide 7 []), .sel (.ldr 6) (.wide 2 []) (.ldr 5)]
def source22760 : List (Row Arg) := [.call 34084 [(.ref 0)], .call 34084 [(.ref 1)], .pair .ge (.ref 2) (.ref 3), .sel (.ref 4) (.ref 0) (.ref 1), .pair .eq (.ref 5) (.imm 7), .sel (.ref 6) (.imm 2) (.ref 5)]
def machineProc22760 : Proc Load := ⟨2, native22760, (.ldr 7), 80⟩
def vmProc22760 : Proc Arg := ⟨2, source22760, (.ref 7), 80⟩
theorem checked22760 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native22760 (.ldr 7) =
      (vm calls (.ref 7) source22760 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native22760 (.ldr 7)
    source22760 (.ref 7) rfl rfl
#print axioms checked22760

def native22912 : List (Row Load) := [.call 56744 [(.ldr 0)], .pair .bit_and (.ldr 3) (.wide 1 []), .call 57796 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .call 57796 [(.wide 204 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .call 57796 [(.wide 400 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .call 57796 [(.wide 401 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .call 57796 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .pair .eq (.ldr 4) (.wide 6 []), .call 59216 [(.wide 204 []), (.wide 19 []), (.wide 0 []), (.ldr 7)], .pair .ne (.ldr 4) (.wide 3 []), .call 59216 [(.wide 405 []), (.wide 20 []), (.wide 1 []), (.ldr 10)], .pair .lt (.ldr 1) (.wide 1 []), .call 59216 [(.wide 400 []), (.wide 24 []), (.wide 1 []), (.ldr 8)], .pair .gt (.ldr 1) (.wide 31 []), .call 59216 [(.wide 400 []), (.wide 24 []), (.wide 1 []), (.ldr 8)], .pair .eq (.ldr 1) (.wide 2 []), .call 59216 [(.wide 202 []), (.wide 21 []), (.wide 0 []), (.ldr 7)], .pair .le (.ldr 1) (.wide 5 []), .call 59216 [(.wide 200 []), (.wide 21 []), (.wide 1 []), (.ldr 6)], .pair .ge (.ldr 1) (.wide 27 []), .call 59216 [(.wide 200 []), (.wide 21 []), (.wide 1 []), (.ldr 6)], .pair .eq (.ldr 2) (.wide 1 []), .call 59216 [(.wide 200 []), (.wide 22 []), (.wide 1 []), (.ldr 6)], .call 59216 [(.wide 401 []), (.wide 23 []), (.wide 1 []), (.ldr 9)], .sel (.ldr 25) (.ldr 26) (.ldr 27), .sel (.ldr 23) (.ldr 24) (.ldr 28), .sel (.ldr 21) (.ldr 22) (.ldr 29), .sel (.ldr 19) (.ldr 20) (.ldr 30), .sel (.ldr 17) (.ldr 18) (.ldr 31), .sel (.ldr 15) (.ldr 16) (.ldr 32), .sel (.ldr 13) (.ldr 14) (.ldr 33), .sel (.ldr 11) (.ldr 12) (.ldr 34)]
def source22912 : List (Row Arg) := [.call 56744 [(.ref 0)], .pair .bit_and (.ref 3) (.imm 1), .call 57796 [(.imm 200), (.imm 1), (.imm 1), (.ref 5)], .call 57796 [(.imm 204), (.imm 1), (.imm 1), (.ref 5)], .call 57796 [(.imm 400), (.imm 1), (.imm 1), (.ref 5)], .call 57796 [(.imm 401), (.imm 1), (.imm 1), (.ref 5)], .call 57796 [(.imm 405), (.imm 1), (.imm 1), (.ref 5)], .pair .eq (.ref 4) (.imm 6), .call 59216 [(.imm 204), (.imm 19), (.imm 0), (.ref 7)], .pair .ne (.ref 4) (.imm 3), .call 59216 [(.imm 405), (.imm 20), (.imm 1), (.ref 10)], .pair .lt (.ref 1) (.imm 1), .call 59216 [(.imm 400), (.imm 24), (.imm 1), (.ref 8)], .pair .gt (.ref 1) (.imm 31), .call 59216 [(.imm 400), (.imm 24), (.imm 1), (.ref 8)], .pair .eq (.ref 1) (.imm 2), .call 59216 [(.imm 202), (.imm 21), (.imm 0), (.ref 7)], .pair .le (.ref 1) (.imm 5), .call 59216 [(.imm 200), (.imm 21), (.imm 1), (.ref 6)], .pair .ge (.ref 1) (.imm 27), .call 59216 [(.imm 200), (.imm 21), (.imm 1), (.ref 6)], .pair .eq (.ref 2) (.imm 1), .call 59216 [(.imm 200), (.imm 22), (.imm 1), (.ref 6)], .call 59216 [(.imm 401), (.imm 23), (.imm 1), (.ref 9)], .sel (.ref 25) (.ref 26) (.ref 27), .sel (.ref 23) (.ref 24) (.ref 28), .sel (.ref 21) (.ref 22) (.ref 29), .sel (.ref 19) (.ref 20) (.ref 30), .sel (.ref 17) (.ref 18) (.ref 31), .sel (.ref 15) (.ref 16) (.ref 32), .sel (.ref 13) (.ref 14) (.ref 33), .sel (.ref 11) (.ref 12) (.ref 34)]
def machineProc22912 : Proc Load := ⟨4, native22912, (.ldr 35), 304⟩
def vmProc22912 : Proc Arg := ⟨4, source22912, (.ref 35), 304⟩
theorem checked22912 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 304 native22912 (.ldr 35) =
      (vm calls (.ref 35) source22912 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 304 native22912 (.ldr 35)
    source22912 (.ref 35) rfl rfl
#print axioms checked22912

def native23728 : List (Row Load) := [.pair .bit_xor (.ldr 1) (.ldr 2), .pair .wmul (.ldr 3) (.wide 435 [⟨2, 256⟩]), .pair .bit_xor (.ldr 4) (.wide 8997 [⟨1, 33826⟩, ⟨2, 40164⟩, ⟨3, 52210⟩]), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.ldr 2), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .wadd (.ldr 1) (.ldr 2), .pair .eq (.ldr 0) (.wide 2 []), .pair .wadd (.ldr 2) (.wide 1 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .bit_and (.ldr 5) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 32767⟩]), .pair .eq (.ldr 0) (.wide 4 []), .pair .wmul (.ldr 1) (.ldr 2), .pair .eq (.ldr 0) (.wide 5 []), .pair .lt (.ldr 1) (.wide 0 []), .pair .gt (.ldr 1) (.ldr 2), .sel (.ldr 19) (.ldr 2) (.ldr 1), .sel (.ldr 18) (.wide 0 []) (.ldr 20), .pair .eq (.ldr 0) (.wide 6 []), .pair .gt (.ldr 1) (.ldr 2), .sel (.ldr 23) (.ldr 1) (.ldr 2), .pair .eq (.ldr 0) (.wide 7 []), .pair .wsub (.ldr 2) (.ldr 1), .sel (.ldr 8) (.ldr 26) (.ldr 2), .sel (.ldr 25) (.ldr 27) (.ldr 2), .sel (.ldr 22) (.ldr 24) (.ldr 28), .sel (.ldr 17) (.ldr 21) (.ldr 29), .sel (.ldr 15) (.ldr 16) (.ldr 30), .sel (.ldr 13) (.ldr 14) (.ldr 31), .sel (.ldr 11) (.ldr 12) (.ldr 32), .sel (.ldr 9) (.ldr 10) (.ldr 33)]
def source23728 : List (Row Arg) := [.pair .bit_xor (.ref 1) (.ref 2), .pair .wmul (.ref 3) (.imm 1099511628211), .pair .bit_xor (.ref 4) (.imm 14695981039346656037), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.ref 2), .sel (.ref 6) (.ref 7) (.imm 0), .pair .eq (.ref 0) (.imm 1), .pair .wadd (.ref 1) (.ref 2), .pair .eq (.ref 0) (.imm 2), .pair .wadd (.ref 2) (.imm 1), .pair .eq (.ref 0) (.imm 3), .pair .bit_and (.ref 5) (.imm 9223372036854775807), .pair .eq (.ref 0) (.imm 4), .pair .wmul (.ref 1) (.ref 2), .pair .eq (.ref 0) (.imm 5), .pair .lt (.ref 1) (.imm 0), .pair .gt (.ref 1) (.ref 2), .sel (.ref 19) (.ref 2) (.ref 1), .sel (.ref 18) (.imm 0) (.ref 20), .pair .eq (.ref 0) (.imm 6), .pair .gt (.ref 1) (.ref 2), .sel (.ref 23) (.ref 1) (.ref 2), .pair .eq (.ref 0) (.imm 7), .pair .wsub (.ref 2) (.ref 1), .sel (.ref 8) (.ref 26) (.ref 2), .sel (.ref 25) (.ref 27) (.ref 2), .sel (.ref 22) (.ref 24) (.ref 28), .sel (.ref 17) (.ref 21) (.ref 29), .sel (.ref 15) (.ref 16) (.ref 30), .sel (.ref 13) (.ref 14) (.ref 31), .sel (.ref 11) (.ref 12) (.ref 32), .sel (.ref 9) (.ref 10) (.ref 33)]
def machineProc23728 : Proc Load := ⟨3, native23728, (.ldr 34), 288⟩
def vmProc23728 : Proc Arg := ⟨3, source23728, (.ref 34), 288⟩
theorem checked23728 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 288 native23728 (.ldr 34) =
      (vm calls (.ref 34) source23728 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 288 native23728 (.ldr 34)
    source23728 (.ref 34) rfl rfl
#print axioms checked23728

def native24448 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 24 []), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .bit_and (.ldr 1) (.wide 65535 []), .pair .bit_and (.ldr 4) (.ldr 7), .pair .eq (.ldr 6) (.wide 65535 []), .pair .bit_and (.ldr 2) (.wide 65535 []), .sel (.ldr 9) (.ldr 10) (.ldr 6), .pair .bit_and (.ldr 0) (.wide 0 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 8) (.wide 65535 []), .pair .shl (.ldr 13) (.wide 0 []), .pair .bit_or (.ldr 12) (.ldr 14), .pair .bit_and (.ldr 15) (.wide 65535 [⟨1, 255⟩, ⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 11) (.wide 65535 []), .pair .shl (.ldr 17) (.wide 24 []), .pair .bit_or (.ldr 16) (.ldr 18)]
def source24448 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 3) (.imm 65535), .pair .ushr (.ref 0) (.imm 24), .pair .bit_and (.ref 5) (.imm 65535), .pair .bit_and (.ref 1) (.imm 65535), .pair .bit_and (.ref 4) (.ref 7), .pair .eq (.ref 6) (.imm 65535), .pair .bit_and (.ref 2) (.imm 65535), .sel (.ref 9) (.ref 10) (.ref 6), .pair .bit_and (.ref 0) (.imm 18446744073709486080), .pair .bit_and (.ref 8) (.imm 65535), .pair .shl (.ref 13) (.imm 0), .pair .bit_or (.ref 12) (.ref 14), .pair .bit_and (.ref 15) (.imm 18446742974214701055), .pair .bit_and (.ref 11) (.imm 65535), .pair .shl (.ref 17) (.imm 24), .pair .bit_or (.ref 16) (.ref 18)]
def machineProc24448 : Proc Load := ⟨3, native24448, (.ldr 19), 176⟩
def vmProc24448 : Proc Arg := ⟨3, source24448, (.ref 19), 176⟩
theorem checked24448 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native24448 (.ldr 19) =
      (vm calls (.ref 19) source24448 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native24448 (.ldr 19)
    source24448 (.ref 19) rfl rfl
#print axioms checked24448

def native24792 : List (Row Load) := [.call 57796 [(.wide 200 []), (.wide 1 []), (.wide 0 []), (.ldr 2)], .call 57796 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .pair .eq (.ldr 0) (.wide 1 []), .call 59216 [(.wide 200 []), (.wide 4 []), (.ldr 1), (.ldr 3)], .pair .eq (.ldr 0) (.wide 2 []), .call 59216 [(.wide 200 []), (.wide 5 []), (.ldr 1), (.ldr 3)], .pair .eq (.ldr 0) (.wide 3 []), .call 59216 [(.wide 200 []), (.wide 6 []), (.ldr 1), (.ldr 4)], .call 59216 [(.wide 200 []), (.wide 7 []), (.ldr 1), (.ldr 3)], .sel (.ldr 9) (.ldr 10) (.ldr 11), .sel (.ldr 7) (.ldr 8) (.ldr 12), .sel (.ldr 5) (.ldr 6) (.ldr 13)]
def source24792 : List (Row Arg) := [.call 57796 [(.imm 200), (.imm 1), (.imm 0), (.ref 2)], .call 57796 [(.imm 200), (.imm 1), (.imm 1), (.ref 2)], .pair .eq (.ref 0) (.imm 1), .call 59216 [(.imm 200), (.imm 4), (.ref 1), (.ref 3)], .pair .eq (.ref 0) (.imm 2), .call 59216 [(.imm 200), (.imm 5), (.ref 1), (.ref 3)], .pair .eq (.ref 0) (.imm 3), .call 59216 [(.imm 200), (.imm 6), (.ref 1), (.ref 4)], .call 59216 [(.imm 200), (.imm 7), (.ref 1), (.ref 3)], .sel (.ref 9) (.ref 10) (.ref 11), .sel (.ref 7) (.ref 8) (.ref 12), .sel (.ref 5) (.ref 6) (.ref 13)]
def machineProc24792 : Proc Load := ⟨3, native24792, (.ldr 14), 128⟩
def vmProc24792 : Proc Arg := ⟨3, source24792, (.ref 14), 128⟩
theorem checked24792 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native24792 (.ldr 14) =
      (vm calls (.ref 14) source24792 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native24792 (.ldr 14)
    source24792 (.ref 14) rfl rfl
#print axioms checked24792

def native25128 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .eq (.ldr 0) (.wide 4 []), .pair .eq (.ldr 0) (.wide 5 []), .pair .eq (.ldr 0) (.wide 6 []), .sel (.ldr 6) (.wide 11 []) (.wide 0 []), .sel (.ldr 5) (.wide 33 []) (.ldr 7), .sel (.ldr 4) (.wide 23 []) (.ldr 8), .sel (.ldr 3) (.wide 16 []) (.ldr 9), .sel (.ldr 2) (.wide 15 []) (.ldr 10), .sel (.ldr 1) (.wide 5 []) (.ldr 11)]
def source25128 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 0) (.imm 3), .pair .eq (.ref 0) (.imm 4), .pair .eq (.ref 0) (.imm 5), .pair .eq (.ref 0) (.imm 6), .sel (.ref 6) (.imm 11) (.imm 0), .sel (.ref 5) (.imm 33) (.ref 7), .sel (.ref 4) (.imm 23) (.ref 8), .sel (.ref 3) (.imm 16) (.ref 9), .sel (.ref 2) (.imm 15) (.ref 10), .sel (.ref 1) (.imm 5) (.ref 11)]
def machineProc25128 : Proc Load := ⟨1, native25128, (.ldr 12), 112⟩
def vmProc25128 : Proc Arg := ⟨1, source25128, (.ref 12), 112⟩
theorem checked25128 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native25128 (.ldr 12) =
      (vm calls (.ref 12) source25128 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native25128 (.ldr 12)
    source25128 (.ref 12) rfl rfl
#print axioms checked25128

def native25420 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .wadd (.ldr 1) (.ldr 2), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .ushr (.ldr 3) (.wide 16 []), .pair .wadd (.ldr 4) (.ldr 5), .pair .bit_xor (.ldr 6) (.wide 65535 []), .pair .bit_and (.ldr 7) (.wide 65535 [])]
def source25420 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .wadd (.ref 1) (.ref 2), .pair .bit_and (.ref 3) (.imm 65535), .pair .ushr (.ref 3) (.imm 16), .pair .wadd (.ref 4) (.ref 5), .pair .bit_xor (.ref 6) (.imm 65535), .pair .bit_and (.ref 7) (.imm 65535)]
def machineProc25420 : Proc Load := ⟨1, native25420, (.ldr 8), 80⟩
def vmProc25420 : Proc Arg := ⟨1, source25420, (.ref 8), 80⟩
theorem checked25420 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native25420 (.ldr 8) =
      (vm calls (.ref 8) source25420 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native25420 (.ldr 8)
    source25420 (.ref 8) rfl rfl
#print axioms checked25420

def native25576 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 0 []), .pair .lt (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 32767⟩]), .pair .wadd (.ldr 0) (.wide 1 []), .sel (.ldr 2) (.ldr 3) (.wide 0 []), .sel (.ldr 1) (.ldr 4) (.wide 0 [])]
def source25576 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 0), .pair .lt (.ref 0) (.imm 9223372036854775807), .pair .wadd (.ref 0) (.imm 1), .sel (.ref 2) (.ref 3) (.imm 0), .sel (.ref 1) (.ref 4) (.imm 0)]
def machineProc25576 : Proc Load := ⟨1, native25576, (.ldr 5), 64⟩
def vmProc25576 : Proc Arg := ⟨1, source25576, (.ref 5), 64⟩
theorem checked25576 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native25576 (.ldr 5) =
      (vm calls (.ref 5) source25576 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native25576 (.ldr 5)
    source25576 (.ref 5) rfl rfl
#print axioms checked25576

def native25720 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 2048 []), .pair .le (.ldr 1) (.wide 1472 []), .sel (.ldr 3) (.wide 1 []) (.wide 0 []), .sel (.ldr 2) (.ldr 4) (.wide 0 [])]
def source25720 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 2048), .pair .le (.ref 1) (.imm 1472), .sel (.ref 3) (.imm 1) (.imm 0), .sel (.ref 2) (.ref 4) (.imm 0)]
def machineProc25720 : Proc Load := ⟨2, native25720, (.ldr 5), 64⟩
def vmProc25720 : Proc Arg := ⟨2, source25720, (.ref 5), 64⟩
theorem checked25720 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native25720 (.ldr 5) =
      (vm calls (.ref 5) source25720 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native25720 (.ldr 5)
    source25720 (.ref 5) rfl rfl
#print axioms checked25720

def native25840 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 0 []), .pair .wsub (.ldr 2) (.ldr 1), .pair .le (.ldr 0) (.ldr 4), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.wide 0 []) (.ldr 6)]
def source25840 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 0), .pair .wsub (.ref 2) (.ref 1), .pair .le (.ref 0) (.ref 4), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 3) (.imm 0) (.ref 6)]
def machineProc25840 : Proc Load := ⟨3, native25840, (.ldr 7), 80⟩
def vmProc25840 : Proc Arg := ⟨3, source25840, (.ref 7), 80⟩
theorem checked25840 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native25840 (.ldr 7) =
      (vm calls (.ref 7) source25840 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native25840 (.ldr 7)
    source25840 (.ref 7) rfl rfl
#print axioms checked25840

def native25980 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65532 [⟨1, 4095⟩, ⟨2, 65532⟩, ⟨3, 4095⟩])]
def source25980 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 1152921487695413244)]
def machineProc25980 : Proc Load := ⟨1, native25980, (.ldr 1), 32⟩
def vmProc25980 : Proc Arg := ⟨1, source25980, (.ref 1), 32⟩
theorem checked25980 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native25980 (.ldr 1) =
      (vm calls (.ref 1) source25980 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native25980 (.ldr 1)
    source25980 (.ref 1) rfl rfl
#print axioms checked25980

def native26036 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .eq (.ldr 5) (.ldr 1), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 7) (.wide 65535 []), .pair .eq (.ldr 8) (.ldr 2), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 10) (.wide 65535 []), .pair .lt (.ldr 11) (.ldr 3), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 9) (.ldr 13) (.wide 0 []), .sel (.ldr 6) (.ldr 14) (.wide 0 [])]
def source26036 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 4) (.imm 65535), .pair .eq (.ref 5) (.ref 1), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 7) (.imm 65535), .pair .eq (.ref 8) (.ref 2), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 10) (.imm 65535), .pair .lt (.ref 11) (.ref 3), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 9) (.ref 13) (.imm 0), .sel (.ref 6) (.ref 14) (.imm 0)]
def machineProc26036 : Proc Load := ⟨4, native26036, (.ldr 15), 144⟩
def vmProc26036 : Proc Arg := ⟨4, source26036, (.ref 15), 144⟩
theorem checked26036 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native26036 (.ldr 15) =
      (vm calls (.ref 15) source26036 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native26036 (.ldr 15)
    source26036 (.ref 15) rfl rfl
#print axioms checked26036

def native26304 : List (Row Load) := [.call 56744 [(.ldr 0)], .pair .eq (.ldr 3) (.wide 2 []), .sel (.ldr 4) (.wide 0 []) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 5 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 3) (.wide 2 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.ldr 10), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 3) (.wide 3 []), .sel (.ldr 13) (.wide 1 []) (.wide 0 []), .sel (.ldr 12) (.wide 1 []) (.ldr 14), .call 57796 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 57796 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .pair .gt (.ldr 2) (.wide 0 []), .call 24792 [(.ldr 2), (.ldr 5), (.ldr 7)], .call 18364 [(.ldr 1), (.ldr 5)], .sel (.ldr 18) (.ldr 19) (.ldr 20), .pair .eq (.ldr 3) (.wide 6 []), .call 57796 [(.wide 204 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 59216 [(.wide 204 []), (.wide 19 []), (.wide 0 []), (.ldr 23)], .pair .eq (.ldr 2) (.wide 5 []), .pair .eq (.ldr 15) (.wide 1 []), .call 59216 [(.wide 200 []), (.wide 8 []), (.ldr 5), (.ldr 16)], .call 59216 [(.wide 405 []), (.wide 30 []), (.wide 0 []), (.ldr 17)], .sel (.ldr 26) (.ldr 27) (.ldr 28), .pair .eq (.ldr 11) (.wide 1 []), .call 59216 [(.wide 405 []), (.wide 30 []), (.wide 0 []), (.ldr 17)], .sel (.ldr 30) (.ldr 21) (.ldr 31), .sel (.ldr 25) (.ldr 29) (.ldr 32), .sel (.ldr 22) (.ldr 24) (.ldr 33)]
def source26304 : List (Row Arg) := [.call 56744 [(.ref 0)], .pair .eq (.ref 3) (.imm 2), .sel (.ref 4) (.imm 0) (.imm 1), .pair .ushr (.ref 1) (.imm 5), .pair .bit_and (.ref 6) (.imm 1), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 3) (.imm 2), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.imm 1) (.ref 10), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 3) (.imm 3), .sel (.ref 13) (.imm 1) (.imm 0), .sel (.ref 12) (.imm 1) (.ref 14), .call 57796 [(.imm 200), (.imm 1), (.imm 1), (.ref 7)], .call 57796 [(.imm 405), (.imm 1), (.imm 1), (.ref 7)], .pair .gt (.ref 2) (.imm 0), .call 24792 [(.ref 2), (.ref 5), (.ref 7)], .call 18364 [(.ref 1), (.ref 5)], .sel (.ref 18) (.ref 19) (.ref 20), .pair .eq (.ref 3) (.imm 6), .call 57796 [(.imm 204), (.imm 1), (.imm 1), (.ref 7)], .call 59216 [(.imm 204), (.imm 19), (.imm 0), (.ref 23)], .pair .eq (.ref 2) (.imm 5), .pair .eq (.ref 15) (.imm 1), .call 59216 [(.imm 200), (.imm 8), (.ref 5), (.ref 16)], .call 59216 [(.imm 405), (.imm 30), (.imm 0), (.ref 17)], .sel (.ref 26) (.ref 27) (.ref 28), .pair .eq (.ref 11) (.imm 1), .call 59216 [(.imm 405), (.imm 30), (.imm 0), (.ref 17)], .sel (.ref 30) (.ref 21) (.ref 31), .sel (.ref 25) (.ref 29) (.ref 32), .sel (.ref 22) (.ref 24) (.ref 33)]
def machineProc26304 : Proc Load := ⟨3, native26304, (.ldr 34), 288⟩
def vmProc26304 : Proc Arg := ⟨3, source26304, (.ref 34), 288⟩
theorem checked26304 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 288 native26304 (.ldr 34) =
      (vm calls (.ref 34) source26304 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 288 native26304 (.ldr 34)
    source26304 (.ref 34) rfl rfl
#print axioms checked26304

def native27068 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 255⟩]), .pair .gt (.ldr 4) (.wide 0 []), .pair .wsub (.ldr 4) (.wide 1 []), .pair .ge (.ldr 2) (.wide 0 []), .pair .ge (.ldr 3) (.ldr 2), .pair .lt (.ldr 2) (.ldr 4), .sel (.ldr 8) (.ldr 9) (.wide 0 []), .sel (.ldr 7) (.ldr 10) (.wide 0 []), .sel (.ldr 5) (.ldr 11) (.wide 0 []), .pair .lt (.ldr 3) (.ldr 6), .sel (.ldr 13) (.ldr 3) (.ldr 6), .pair .wsub (.ldr 14) (.ldr 2), .pair .wadd (.ldr 15) (.wide 1 []), .pair .ge (.ldr 2) (.wide 0 []), .pair .lt (.ldr 2) (.ldr 4), .sel (.ldr 17) (.ldr 18) (.wide 0 []), .sel (.ldr 5) (.ldr 19) (.wide 0 []), .pair .wsub (.ldr 4) (.ldr 2), .pair .gt (.ldr 2) (.wide 0 []), .sel (.ldr 5) (.ldr 22) (.wide 0 []), .pair .lt (.ldr 2) (.ldr 4), .sel (.ldr 24) (.ldr 2) (.ldr 4), .pair .wsub (.ldr 4) (.ldr 25), .pair .eq (.ldr 1) (.wide 0 []), .pair .bit_and (.wide 200 []) (.wide 65535 [⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 0 []) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 29) (.wide 16 []), .pair .bit_or (.ldr 28) (.ldr 30), .pair .bit_and (.ldr 31) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩]), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 33) (.wide 40 []), .pair .bit_or (.ldr 32) (.ldr 34), .pair .eq (.ldr 1) (.wide 1 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.wide 206 []) (.wide 65535 [⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 37) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 39) (.wide 16 []), .pair .bit_or (.ldr 38) (.ldr 40), .pair .bit_and (.ldr 16) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.ldr 41) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩]), .pair .bit_and (.ldr 42) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 44) (.wide 40 []), .pair .bit_or (.ldr 43) (.ldr 45), .sel (.ldr 12) (.ldr 46) (.wide 416 []), .pair .eq (.ldr 1) (.wide 2 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.wide 206 []) (.wide 65535 [⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 49) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 51) (.wide 16 []), .pair .bit_or (.ldr 50) (.ldr 52), .pair .bit_and (.ldr 21) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.ldr 53) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩]), .pair .bit_and (.ldr 54) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 56) (.wide 40 []), .pair .bit_or (.ldr 55) (.ldr 57), .sel (.ldr 20) (.ldr 58) (.wide 416 []), .pair .eq (.ldr 1) (.wide 3 []), .pair .bit_and (.ldr 26) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.wide 206 []) (.wide 65535 [⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 61) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 63) (.wide 16 []), .pair .bit_or (.ldr 62) (.ldr 64), .pair .bit_and (.ldr 25) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.ldr 65) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩]), .pair .bit_and (.ldr 66) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 68) (.wide 40 []), .pair .bit_or (.ldr 67) (.ldr 69), .sel (.ldr 23) (.ldr 70) (.wide 416 []), .sel (.ldr 60) (.ldr 71) (.wide 416 []), .sel (.ldr 48) (.ldr 59) (.ldr 72), .sel (.ldr 36) (.ldr 47) (.ldr 73), .sel (.ldr 27) (.ldr 35) (.ldr 74)]
def source27068 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 16777215), .pair .gt (.ref 4) (.imm 0), .pair .wsub (.ref 4) (.imm 1), .pair .ge (.ref 2) (.imm 0), .pair .ge (.ref 3) (.ref 2), .pair .lt (.ref 2) (.ref 4), .sel (.ref 8) (.ref 9) (.imm 0), .sel (.ref 7) (.ref 10) (.imm 0), .sel (.ref 5) (.ref 11) (.imm 0), .pair .lt (.ref 3) (.ref 6), .sel (.ref 13) (.ref 3) (.ref 6), .pair .wsub (.ref 14) (.ref 2), .pair .wadd (.ref 15) (.imm 1), .pair .ge (.ref 2) (.imm 0), .pair .lt (.ref 2) (.ref 4), .sel (.ref 17) (.ref 18) (.imm 0), .sel (.ref 5) (.ref 19) (.imm 0), .pair .wsub (.ref 4) (.ref 2), .pair .gt (.ref 2) (.imm 0), .sel (.ref 5) (.ref 22) (.imm 0), .pair .lt (.ref 2) (.ref 4), .sel (.ref 24) (.ref 2) (.ref 4), .pair .wsub (.ref 4) (.ref 25), .pair .eq (.ref 1) (.imm 0), .pair .bit_and (.imm 200) (.imm 18446742974197989375), .pair .bit_and (.imm 0) (.imm 16777215), .pair .shl (.ref 29) (.imm 16), .pair .bit_or (.ref 28) (.ref 30), .pair .bit_and (.ref 31) (.imm 1099511627775), .pair .bit_and (.ref 4) (.imm 16777215), .pair .shl (.ref 33) (.imm 40), .pair .bit_or (.ref 32) (.ref 34), .pair .eq (.ref 1) (.imm 1), .pair .bit_and (.ref 2) (.imm 16777215), .pair .bit_and (.imm 206) (.imm 18446742974197989375), .pair .bit_and (.ref 37) (.imm 16777215), .pair .shl (.ref 39) (.imm 16), .pair .bit_or (.ref 38) (.ref 40), .pair .bit_and (.ref 16) (.imm 16777215), .pair .bit_and (.ref 41) (.imm 1099511627775), .pair .bit_and (.ref 42) (.imm 16777215), .pair .shl (.ref 44) (.imm 40), .pair .bit_or (.ref 43) (.ref 45), .sel (.ref 12) (.ref 46) (.imm 416), .pair .eq (.ref 1) (.imm 2), .pair .bit_and (.ref 2) (.imm 16777215), .pair .bit_and (.imm 206) (.imm 18446742974197989375), .pair .bit_and (.ref 49) (.imm 16777215), .pair .shl (.ref 51) (.imm 16), .pair .bit_or (.ref 50) (.ref 52), .pair .bit_and (.ref 21) (.imm 16777215), .pair .bit_and (.ref 53) (.imm 1099511627775), .pair .bit_and (.ref 54) (.imm 16777215), .pair .shl (.ref 56) (.imm 40), .pair .bit_or (.ref 55) (.ref 57), .sel (.ref 20) (.ref 58) (.imm 416), .pair .eq (.ref 1) (.imm 3), .pair .bit_and (.ref 26) (.imm 16777215), .pair .bit_and (.imm 206) (.imm 18446742974197989375), .pair .bit_and (.ref 61) (.imm 16777215), .pair .shl (.ref 63) (.imm 16), .pair .bit_or (.ref 62) (.ref 64), .pair .bit_and (.ref 25) (.imm 16777215), .pair .bit_and (.ref 65) (.imm 1099511627775), .pair .bit_and (.ref 66) (.imm 16777215), .pair .shl (.ref 68) (.imm 40), .pair .bit_or (.ref 67) (.ref 69), .sel (.ref 23) (.ref 70) (.imm 416), .sel (.ref 60) (.ref 71) (.imm 416), .sel (.ref 48) (.ref 59) (.ref 72), .sel (.ref 36) (.ref 47) (.ref 73), .sel (.ref 27) (.ref 35) (.ref 74)]
def machineProc27068 : Proc Load := ⟨4, native27068, (.ldr 75), 624⟩
def vmProc27068 : Proc Arg := ⟨4, source27068, (.ref 75), 624⟩
theorem checked27068 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 624 native27068 (.ldr 75) =
      (vm calls (.ref 75) source27068 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 624 native27068 (.ldr 75)
    source27068 (.ref 75) rfl rfl
#print axioms checked27068

def native28556 : List (Row Load) := [.call 58956 [(.ldr 0), (.wide 2 [])], .call 58956 [(.ldr 0), (.wide 13 [])], .pair .bit_xor (.ldr 1) (.ldr 2), .call 58956 [(.ldr 0), (.wide 22 [])], .pair .bit_xor (.ldr 3) (.ldr 4)]
def source28556 : List (Row Arg) := [.call 58956 [(.ref 0), (.imm 2)], .call 58956 [(.ref 0), (.imm 13)], .pair .bit_xor (.ref 1) (.ref 2), .call 58956 [(.ref 0), (.imm 22)], .pair .bit_xor (.ref 3) (.ref 4)]
def machineProc28556 : Proc Load := ⟨1, native28556, (.ldr 5), 64⟩
def vmProc28556 : Proc Arg := ⟨1, source28556, (.ref 5), 64⟩
theorem checked28556 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native28556 (.ldr 5) =
      (vm calls (.ref 5) source28556 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native28556 (.ldr 5)
    source28556 (.ref 5) rfl rfl
#print axioms checked28556

def native28676 : List (Row Load) := [.pair .ushr (.ldr 1) (.wide 17 []), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 14 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .eq (.ldr 0) (.wide 5 []), .pair .eq (.ldr 0) (.wide 6 []), .sel (.ldr 6) (.wide 1 []) (.ldr 7), .pair .eq (.ldr 0) (.wide 11 []), .pair .eq (.ldr 0) (.wide 12 []), .sel (.ldr 9) (.wide 1 []) (.ldr 10), .pair .ushr (.ldr 1) (.wide 63 []), .pair .bit_and (.ldr 12) (.wide 1 []), .pair .eq (.ldr 13) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 5) (.wide 1 []), .sel (.ldr 16) (.wide 2 []) (.wide 1 []), .pair .eq (.ldr 5) (.wide 1 []), .sel (.ldr 18) (.wide 3 []) (.wide 0 []), .sel (.ldr 15) (.ldr 17) (.ldr 19), .sel (.ldr 11) (.wide 4 []) (.wide 0 []), .sel (.ldr 8) (.ldr 20) (.ldr 21), .sel (.ldr 14) (.ldr 22) (.wide 0 [])]
def source28676 : List (Row Arg) := [.pair .ushr (.ref 1) (.imm 17), .pair .bit_and (.ref 2) (.imm 1), .pair .ushr (.ref 1) (.imm 14), .pair .bit_and (.ref 4) (.imm 1), .pair .eq (.ref 0) (.imm 5), .pair .eq (.ref 0) (.imm 6), .sel (.ref 6) (.imm 1) (.ref 7), .pair .eq (.ref 0) (.imm 11), .pair .eq (.ref 0) (.imm 12), .sel (.ref 9) (.imm 1) (.ref 10), .pair .ushr (.ref 1) (.imm 63), .pair .bit_and (.ref 12) (.imm 1), .pair .eq (.ref 13) (.imm 1), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 5) (.imm 1), .sel (.ref 16) (.imm 2) (.imm 1), .pair .eq (.ref 5) (.imm 1), .sel (.ref 18) (.imm 3) (.imm 0), .sel (.ref 15) (.ref 17) (.ref 19), .sel (.ref 11) (.imm 4) (.imm 0), .sel (.ref 8) (.ref 20) (.ref 21), .sel (.ref 14) (.ref 22) (.imm 0)]
def machineProc28676 : Proc Load := ⟨2, native28676, (.ldr 23), 208⟩
def vmProc28676 : Proc Arg := ⟨2, source28676, (.ref 23), 208⟩
theorem checked28676 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native28676 (.ldr 23) =
      (vm calls (.ref 23) source28676 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native28676 (.ldr 23)
    source28676 (.ref 23) rfl rfl
#print axioms checked28676

def native29156 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .sel (.ldr 1) (.wide 1 []) (.ldr 2), .pair .eq (.ldr 0) (.wide 6 []), .pair .eq (.ldr 0) (.wide 7 []), .sel (.ldr 4) (.wide 1 []) (.ldr 5), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.wide 1 []) (.ldr 7)]
def source29156 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 2), .sel (.ref 1) (.imm 1) (.ref 2), .pair .eq (.ref 0) (.imm 6), .pair .eq (.ref 0) (.imm 7), .sel (.ref 4) (.imm 1) (.ref 5), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 3) (.imm 1) (.ref 7)]
def machineProc29156 : Proc Load := ⟨1, native29156, (.ldr 8), 80⟩
def vmProc29156 : Proc Arg := ⟨1, source29156, (.ref 8), 80⟩
theorem checked29156 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native29156 (.ldr 8) =
      (vm calls (.ref 8) source29156 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native29156 (.ldr 8)
    source29156 (.ref 8) rfl rfl
#print axioms checked29156

def native29360 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .call 58956 [(.ldr 1), (.wide 17 [])], .call 58956 [(.ldr 1), (.wide 19 [])], .pair .bit_xor (.ldr 2) (.ldr 3), .pair .ushr (.ldr 1) (.wide 10 []), .pair .bit_xor (.ldr 4) (.ldr 5)]
def source29360 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .call 58956 [(.ref 1), (.imm 17)], .call 58956 [(.ref 1), (.imm 19)], .pair .bit_xor (.ref 2) (.ref 3), .pair .ushr (.ref 1) (.imm 10), .pair .bit_xor (.ref 4) (.ref 5)]
def machineProc29360 : Proc Load := ⟨1, native29360, (.ldr 6), 64⟩
def vmProc29360 : Proc Arg := ⟨1, source29360, (.ref 6), 64⟩
theorem checked29360 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native29360 (.ldr 6) =
      (vm calls (.ref 6) source29360 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native29360 (.ldr 6)
    source29360 (.ref 6) rfl rfl
#print axioms checked29360

def native29496 : List (Row Load) := [.pair .ge (.ldr 0) (.ldr 1), .pair .le (.ldr 0) (.ldr 2), .sel (.ldr 4) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.ldr 5) (.wide 0 [])]
def source29496 : List (Row Arg) := [.pair .ge (.ref 0) (.ref 1), .pair .le (.ref 0) (.ref 2), .sel (.ref 4) (.imm 1) (.imm 0), .sel (.ref 3) (.ref 5) (.imm 0)]
def machineProc29496 : Proc Load := ⟨3, native29496, (.ldr 6), 64⟩
def vmProc29496 : Proc Arg := ⟨3, source29496, (.ref 6), 64⟩
theorem checked29496 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native29496 (.ldr 6) =
      (vm calls (.ref 6) source29496 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native29496 (.ldr 6)
    source29496 (.ref 6) rfl rfl
#print axioms checked29496

def native29620 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 4095 []), .pair .bit_and (.ldr 1) (.wide 4095 []), .pair .eq (.ldr 2) (.ldr 3), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 5) (.wide 255 []), .pair .eq (.ldr 6) (.wide 0 []), .sel (.ldr 7) (.wide 1 []) (.wide 2 []), .sel (.ldr 4) (.ldr 8) (.wide 0 [])]
def source29620 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4095), .pair .bit_and (.ref 1) (.imm 4095), .pair .eq (.ref 2) (.ref 3), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 5) (.imm 255), .pair .eq (.ref 6) (.imm 0), .sel (.ref 7) (.imm 1) (.imm 2), .sel (.ref 4) (.ref 8) (.imm 0)]
def machineProc29620 : Proc Load := ⟨2, native29620, (.ldr 9), 96⟩
def vmProc29620 : Proc Arg := ⟨2, source29620, (.ref 9), 96⟩
theorem checked29620 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native29620 (.ldr 9) =
      (vm calls (.ref 9) source29620 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native29620 (.ldr 9)
    source29620 (.ref 9) rfl rfl
#print axioms checked29620

def native29804 : List (Row Load) := [.call 58956 [(.ldr 0), (.wide 6 [])], .call 58956 [(.ldr 0), (.wide 11 [])], .pair .bit_xor (.ldr 1) (.ldr 2), .call 58956 [(.ldr 0), (.wide 25 [])], .pair .bit_xor (.ldr 3) (.ldr 4)]
def source29804 : List (Row Arg) := [.call 58956 [(.ref 0), (.imm 6)], .call 58956 [(.ref 0), (.imm 11)], .pair .bit_xor (.ref 1) (.ref 2), .call 58956 [(.ref 0), (.imm 25)], .pair .bit_xor (.ref 3) (.ref 4)]
def machineProc29804 : Proc Load := ⟨1, native29804, (.ldr 5), 64⟩
def vmProc29804 : Proc Arg := ⟨1, source29804, (.ref 5), 64⟩
theorem checked29804 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native29804 (.ldr 5) =
      (vm calls (.ref 5) source29804 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native29804 (.ldr 5)
    source29804 (.ref 5) rfl rfl
#print axioms checked29804

def native29924 : List (Row Load) := [.pair .wsub (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65535⟩]), .pair .wsub (.ldr 2) (.ldr 1), .pair .bit_and (.ldr 6) (.wide 65535 [⟨1, 65535⟩]), .pair .wsub (.ldr 1) (.ldr 0), .pair .bit_and (.ldr 8) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 5) (.wide 0 []), .pair .le (.ldr 5) (.ldr 7), .pair .le (.ldr 9) (.ldr 3), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 11) (.wide 3 []) (.ldr 13), .sel (.ldr 10) (.wide 2 []) (.ldr 14)]
def source29924 : List (Row Arg) := [.pair .wsub (.ref 0) (.ref 1), .pair .bit_and (.ref 4) (.imm 4294967295), .pair .wsub (.ref 2) (.ref 1), .pair .bit_and (.ref 6) (.imm 4294967295), .pair .wsub (.ref 1) (.ref 0), .pair .bit_and (.ref 8) (.imm 4294967295), .pair .eq (.ref 5) (.imm 0), .pair .le (.ref 5) (.ref 7), .pair .le (.ref 9) (.ref 3), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 11) (.imm 3) (.ref 13), .sel (.ref 10) (.imm 2) (.ref 14)]
def machineProc29924 : Proc Load := ⟨4, native29924, (.ldr 15), 144⟩
def vmProc29924 : Proc Arg := ⟨4, source29924, (.ref 15), 144⟩
theorem checked29924 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native29924 (.ldr 15) =
      (vm calls (.ref 15) source29924 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native29924 (.ldr 15)
    source29924 (.ref 15) rfl rfl
#print axioms checked29924

def native30204 : List (Row Load) := [.pair .wadd (.ldr 0) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .pair .ge (.ldr 3) (.ldr 1), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 4) (.ldr 6) (.wide 0 [])]
def source30204 : List (Row Arg) := [.pair .wadd (.ref 0) (.imm 1), .pair .eq (.ref 2) (.imm 1), .pair .ge (.ref 3) (.ref 1), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 4) (.ref 6) (.imm 0)]
def machineProc30204 : Proc Load := ⟨3, native30204, (.ldr 7), 80⟩
def vmProc30204 : Proc Arg := ⟨3, source30204, (.ref 7), 80⟩
theorem checked30204 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native30204 (.ldr 7) =
      (vm calls (.ref 7) source30204 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native30204 (.ldr 7)
    source30204 (.ref 7) rfl rfl
#print axioms checked30204

def native30344 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 63 []), .pair .ushr (.wide 0 [⟨2, 24576⟩, ⟨3, 1023⟩]) (.ldr 1), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .bit_and (.ldr 0) (.wide 63 []), .pair .ushr (.wide 65534 [⟨1, 2047⟩, ⟨2, 65534⟩, ⟨3, 2047⟩]) (.ldr 4), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .lt (.ldr 0) (.wide 0 []), .pair .lt (.ldr 0) (.wide 64 []), .pair .lt (.ldr 0) (.wide 128 []), .sel (.ldr 9) (.ldr 6) (.wide 0 []), .sel (.ldr 8) (.ldr 3) (.ldr 10), .sel (.ldr 7) (.wide 0 []) (.ldr 11)]
def source30344 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 63), .pair .ushr (.imm 288054454291267584) (.ref 1), .pair .bit_and (.ref 2) (.imm 1), .pair .bit_and (.ref 0) (.imm 63), .pair .ushr (.imm 576460743847706622) (.ref 4), .pair .bit_and (.ref 5) (.imm 1), .pair .lt (.ref 0) (.imm 0), .pair .lt (.ref 0) (.imm 64), .pair .lt (.ref 0) (.imm 128), .sel (.ref 9) (.ref 6) (.imm 0), .sel (.ref 8) (.ref 3) (.ref 10), .sel (.ref 7) (.imm 0) (.ref 11)]
def machineProc30344 : Proc Load := ⟨1, native30344, (.ldr 12), 112⟩
def vmProc30344 : Proc Arg := ⟨1, source30344, (.ref 12), 112⟩
theorem checked30344 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native30344 (.ldr 12) =
      (vm calls (.ref 12) source30344 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native30344 (.ldr 12)
    source30344 (.ref 12) rfl rfl
#print axioms checked30344

def native30620 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 2 []), .pair .bit_and (.ldr 3) (.wide 1 []), .pair .eq (.ldr 4) (.wide 0 []), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 5) (.wide 1 []) (.ldr 6), .pair .ushr (.ldr 0) (.wide 3 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .eq (.ldr 9) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 10) (.wide 1 []) (.ldr 11), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 7) (.ldr 13) (.wide 0 [])]
def source30620 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 2), .pair .bit_and (.ref 3) (.imm 1), .pair .eq (.ref 4) (.imm 0), .pair .eq (.ref 1) (.imm 1), .sel (.ref 5) (.imm 1) (.ref 6), .pair .ushr (.ref 0) (.imm 3), .pair .bit_and (.ref 8) (.imm 1), .pair .eq (.ref 9) (.imm 0), .pair .eq (.ref 2) (.imm 1), .sel (.ref 10) (.imm 1) (.ref 11), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 7) (.ref 13) (.imm 0)]
def machineProc30620 : Proc Load := ⟨3, native30620, (.ldr 14), 128⟩
def vmProc30620 : Proc Arg := ⟨3, source30620, (.ref 14), 128⟩
theorem checked30620 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native30620 (.ldr 14) =
      (vm calls (.ref 14) source30620 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native30620 (.ldr 14)
    source30620 (.ref 14) rfl rfl
#print axioms checked30620

def native30896 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 3) (.ldr 4), .pair .bit_and (.ldr 3) (.ldr 5), .pair .bit_xor (.ldr 6) (.ldr 7), .pair .bit_and (.ldr 4) (.ldr 5), .pair .bit_xor (.ldr 8) (.ldr 9), .pair .bit_and (.ldr 10) (.wide 65535 [⟨1, 65535⟩])]
def source30896 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .bit_and (.ref 3) (.ref 4), .pair .bit_and (.ref 3) (.ref 5), .pair .bit_xor (.ref 6) (.ref 7), .pair .bit_and (.ref 4) (.ref 5), .pair .bit_xor (.ref 8) (.ref 9), .pair .bit_and (.ref 10) (.imm 4294967295)]
def machineProc30896 : Proc Load := ⟨3, native30896, (.ldr 11), 112⟩
def vmProc30896 : Proc Arg := ⟨3, source30896, (.ref 11), 112⟩
theorem checked30896 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native30896 (.ldr 11) =
      (vm calls (.ref 11) source30896 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native30896 (.ldr 11)
    source30896 (.ref 11) rfl rfl
#print axioms checked30896

def native31092 : List (Row Load) := [.pair .wadd (.ldr 0) (.ldr 1), .pair .ushr (.ldr 3) (.wide 16 []), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .ushr (.ldr 3) (.wide 0 []), .pair .bit_and (.ldr 7) (.wide 65535 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 4) (.ldr 2), .sel (.ldr 9) (.ldr 10) (.wide 0 []), .pair .le (.ldr 6) (.ldr 8), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 11) (.ldr 13) (.wide 0 [])]
def source31092 : List (Row Arg) := [.pair .wadd (.ref 0) (.ref 1), .pair .ushr (.ref 3) (.imm 16), .pair .bit_and (.ref 5) (.imm 65535), .pair .ushr (.ref 3) (.imm 0), .pair .bit_and (.ref 7) (.imm 65535), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 4) (.ref 2), .sel (.ref 9) (.ref 10) (.imm 0), .pair .le (.ref 6) (.ref 8), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 11) (.ref 13) (.imm 0)]
def machineProc31092 : Proc Load := ⟨4, native31092, (.ldr 14), 128⟩
def vmProc31092 : Proc Arg := ⟨4, source31092, (.ref 14), 128⟩
theorem checked31092 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native31092 (.ldr 14) =
      (vm calls (.ref 14) source31092 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native31092 (.ldr 14)
    source31092 (.ref 14) rfl rfl
#print axioms checked31092

def native31344 : List (Row Load) := [.pair .bit_xor (.ldr 0) (.ldr 1), .pair .wmul (.ldr 2) (.wide 435 [⟨2, 256⟩])]
def source31344 : List (Row Arg) := [.pair .bit_xor (.ref 0) (.ref 1), .pair .wmul (.ref 2) (.imm 1099511628211)]
def machineProc31344 : Proc Load := ⟨2, native31344, (.ldr 3), 48⟩
def vmProc31344 : Proc Arg := ⟨2, source31344, (.ref 3), 48⟩
theorem checked31344 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native31344 (.ldr 3) =
      (vm calls (.ref 3) source31344 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native31344 (.ldr 3)
    source31344 (.ref 3) rfl rfl
#print axioms checked31344

def native31412 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 32767 []), .pair .bit_and (.ldr 1) (.wide 65535 []), .pair .bit_and (.ldr 2) (.wide 255 []), .pair .bit_and (.ldr 3) (.wide 511 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .ushr (.ldr 7) (.wide 1 []), .pair .bit_and (.ldr 4) (.wide 32767 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .shl (.ldr 11) (.wide 15 []), .pair .bit_or (.ldr 10) (.ldr 12), .pair .bit_and (.ldr 13) (.wide 65535 [⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .shl (.ldr 15) (.wide 16 []), .pair .bit_or (.ldr 14) (.ldr 16), .pair .bit_and (.ldr 17) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .shl (.ldr 19) (.wide 32 []), .pair .bit_or (.ldr 18) (.ldr 20), .pair .bit_and (.ldr 21) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 9) (.wide 255 []), .pair .shl (.ldr 23) (.wide 40 []), .pair .bit_or (.ldr 22) (.ldr 24), .call 61596 [(.ldr 25)], .pair .bit_and (.ldr 25) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩]), .pair .bit_and (.ldr 26) (.wide 65535 []), .pair .shl (.ldr 28) (.wide 48 []), .pair .bit_or (.ldr 27) (.ldr 29)]
def source31412 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 32767), .pair .bit_and (.ref 1) (.imm 65535), .pair .bit_and (.ref 2) (.imm 255), .pair .bit_and (.ref 3) (.imm 511), .pair .bit_and (.ref 7) (.imm 1), .pair .ushr (.ref 7) (.imm 1), .pair .bit_and (.ref 4) (.imm 18446744073709518847), .pair .bit_and (.ref 8) (.imm 1), .pair .shl (.ref 11) (.imm 15), .pair .bit_or (.ref 10) (.ref 12), .pair .bit_and (.ref 13) (.imm 18446744069414649855), .pair .bit_and (.ref 5) (.imm 65535), .pair .shl (.ref 15) (.imm 16), .pair .bit_or (.ref 14) (.ref 16), .pair .bit_and (.ref 17) (.imm 18446742978492891135), .pair .bit_and (.ref 6) (.imm 255), .pair .shl (.ref 19) (.imm 32), .pair .bit_or (.ref 18) (.ref 20), .pair .bit_and (.ref 21) (.imm 18446463698244468735), .pair .bit_and (.ref 9) (.imm 255), .pair .shl (.ref 23) (.imm 40), .pair .bit_or (.ref 22) (.ref 24), .call 61596 [(.ref 25)], .pair .bit_and (.ref 25) (.imm 281474976710655), .pair .bit_and (.ref 26) (.imm 65535), .pair .shl (.ref 28) (.imm 48), .pair .bit_or (.ref 27) (.ref 29)]
def machineProc31412 : Proc Load := ⟨4, native31412, (.ldr 30), 256⟩
def vmProc31412 : Proc Arg := ⟨4, source31412, (.ref 30), 256⟩
theorem checked31412 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 256 native31412 (.ldr 30) =
      (vm calls (.ref 30) source31412 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 256 native31412 (.ldr 30)
    source31412 (.ref 30) rfl rfl
#print axioms checked31412

def native31936 : List (Row Load) := [.pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 15 []), .sel (.ldr 4) (.ldr 5) (.wide 0 []), .pair .ushr (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .eq (.ldr 8) (.wide 1 []), .sel (.ldr 6) (.ldr 9) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .pair .lt (.ldr 3) (.wide 64 []), .sel (.ldr 12) (.wide 200 []) (.wide 429 []), .sel (.ldr 11) (.ldr 13) (.wide 403 []), .sel (.ldr 10) (.ldr 14) (.wide 404 [])]
def source31936 : List (Row Arg) := [.pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 15), .sel (.ref 4) (.ref 5) (.imm 0), .pair .ushr (.ref 0) (.ref 1), .pair .bit_and (.ref 7) (.imm 1), .pair .eq (.ref 8) (.imm 1), .sel (.ref 6) (.ref 9) (.imm 0), .pair .eq (.ref 2) (.imm 1), .pair .lt (.ref 3) (.imm 64), .sel (.ref 12) (.imm 200) (.imm 429), .sel (.ref 11) (.ref 13) (.imm 403), .sel (.ref 10) (.ref 14) (.imm 404)]
def machineProc31936 : Proc Load := ⟨4, native31936, (.ldr 15), 144⟩
def vmProc31936 : Proc Arg := ⟨4, source31936, (.ref 15), 144⟩
theorem checked31936 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native31936 (.ldr 15) =
      (vm calls (.ref 15) source31936 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native31936 (.ldr 15)
    source31936 (.ref 15) rfl rfl
#print axioms checked31936

def native32228 : List (Row Load) := [.pair .ushr (.ldr 2) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .ge (.ldr 1) (.wide 1 []), .pair .le (.ldr 1) (.wide 7 []), .pair .ushr (.ldr 2) (.wide 16 []), .pair .bit_and (.ldr 9) (.wide 3 []), .pair .eq (.ldr 10) (.wide 3 []), .pair .ge (.ldr 5) (.wide 6 []), .pair .le (.ldr 5) (.wide 63 []), .pair .ushr (.ldr 3) (.wide 0 []), .pair .bit_and (.ldr 14) (.wide 65535 [⟨1, 65535⟩]), .pair .le (.ldr 15) (.wide 63 []), .pair .ushr (.ldr 3) (.wide 32 []), .pair .bit_and (.ldr 17) (.wide 65535 [⟨1, 65535⟩]), .pair .le (.ldr 18) (.wide 255 []), .sel (.ldr 19) (.wide 1 []) (.wide 0 []), .sel (.ldr 16) (.ldr 20) (.wide 0 []), .sel (.ldr 13) (.ldr 21) (.wide 0 []), .sel (.ldr 12) (.ldr 22) (.wide 0 []), .sel (.ldr 11) (.ldr 23) (.wide 0 []), .sel (.ldr 8) (.ldr 24) (.wide 0 []), .sel (.ldr 7) (.ldr 25) (.wide 0 []), .sel (.ldr 6) (.ldr 26) (.wide 0 [])]
def source32228 : List (Row Arg) := [.pair .ushr (.ref 2) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .eq (.ref 0) (.imm 1), .pair .ge (.ref 1) (.imm 1), .pair .le (.ref 1) (.imm 7), .pair .ushr (.ref 2) (.imm 16), .pair .bit_and (.ref 9) (.imm 3), .pair .eq (.ref 10) (.imm 3), .pair .ge (.ref 5) (.imm 6), .pair .le (.ref 5) (.imm 63), .pair .ushr (.ref 3) (.imm 0), .pair .bit_and (.ref 14) (.imm 4294967295), .pair .le (.ref 15) (.imm 63), .pair .ushr (.ref 3) (.imm 32), .pair .bit_and (.ref 17) (.imm 4294967295), .pair .le (.ref 18) (.imm 255), .sel (.ref 19) (.imm 1) (.imm 0), .sel (.ref 16) (.ref 20) (.imm 0), .sel (.ref 13) (.ref 21) (.imm 0), .sel (.ref 12) (.ref 22) (.imm 0), .sel (.ref 11) (.ref 23) (.imm 0), .sel (.ref 8) (.ref 24) (.imm 0), .sel (.ref 7) (.ref 25) (.imm 0), .sel (.ref 6) (.ref 26) (.imm 0)]
def machineProc32228 : Proc Load := ⟨4, native32228, (.ldr 27), 240⟩
def vmProc32228 : Proc Arg := ⟨4, source32228, (.ref 27), 240⟩
theorem checked32228 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native32228 (.ldr 27) =
      (vm calls (.ref 27) source32228 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native32228 (.ldr 27)
    source32228 (.ref 27) rfl rfl
#print axioms checked32228

def native32756 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .gt (.ldr 2) (.ldr 0), .sel (.ldr 6) (.wide 2 []) (.wide 1 []), .sel (.ldr 5) (.ldr 7) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 9) (.wide 2 []) (.wide 0 []), .sel (.ldr 4) (.ldr 8) (.ldr 10)]
def source32756 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 3) (.imm 1), .pair .gt (.ref 2) (.ref 0), .sel (.ref 6) (.imm 2) (.imm 1), .sel (.ref 5) (.ref 7) (.imm 1), .pair .eq (.ref 3) (.imm 1), .sel (.ref 9) (.imm 2) (.imm 0), .sel (.ref 4) (.ref 8) (.ref 10)]
def machineProc32756 : Proc Load := ⟨4, native32756, (.ldr 11), 112⟩
def vmProc32756 : Proc Arg := ⟨4, source32756, (.ref 11), 112⟩
theorem checked32756 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native32756 (.ldr 11) =
      (vm calls (.ref 11) source32756 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native32756 (.ldr 11)
    source32756 (.ref 11) rfl rfl
#print axioms checked32756

def native32972 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 15 []), .pair .shl (.wide 4 []) (.ldr 3), .pair .wmul (.wide 3 []) (.ldr 4), .pair .wadd (.ldr 5) (.wide 4 []), .pair .wadd (.wide 4096 []) (.ldr 6), .pair .le (.ldr 7) (.ldr 1), .pair .le (.ldr 7) (.ldr 2), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.ldr 10) (.wide 0 [])]
def source32972 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 15), .pair .shl (.imm 4) (.ref 3), .pair .wmul (.imm 3) (.ref 4), .pair .wadd (.ref 5) (.imm 4), .pair .wadd (.imm 4096) (.ref 6), .pair .le (.ref 7) (.ref 1), .pair .le (.ref 7) (.ref 2), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.ref 10) (.imm 0)]
def machineProc32972 : Proc Load := ⟨3, native32972, (.ldr 11), 112⟩
def vmProc32972 : Proc Arg := ⟨3, source32972, (.ref 11), 112⟩
theorem checked32972 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native32972 (.ldr 11) =
      (vm calls (.ref 11) source32972 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native32972 (.ldr 11)
    source32972 (.ref 11) rfl rfl
#print axioms checked32972

def native33176 : List (Row Load) := [.pair .wadd (.ldr 0) (.ldr 1), .pair .shr (.ldr 2) (.wide 16 [])]
def source33176 : List (Row Arg) := [.pair .wadd (.ref 0) (.ref 1), .pair .shr (.ref 2) (.imm 16)]
def machineProc33176 : Proc Load := ⟨2, native33176, (.ldr 3), 48⟩
def vmProc33176 : Proc Arg := ⟨2, source33176, (.ref 3), 48⟩
theorem checked33176 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native33176 (.ldr 3) =
      (vm calls (.ref 3) source33176 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native33176 (.ldr 3)
    source33176 (.ref 3) rfl rfl
#print axioms checked33176

def native33240 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65528 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩])]
def source33240 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 18446744073709551608)]
def machineProc33240 : Proc Load := ⟨1, native33240, (.ldr 1), 32⟩
def vmProc33240 : Proc Arg := ⟨1, source33240, (.ref 1), 32⟩
theorem checked33240 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native33240 (.ldr 1) =
      (vm calls (.ref 1) source33240 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native33240 (.ldr 1)
    source33240 (.ref 1) rfl rfl
#print axioms checked33240

def native33296 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .bit_and (.ldr 1) (.wide 65535 []), .pair .eq (.ldr 4) (.ldr 5), .pair .ushr (.ldr 2) (.wide 15 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 9 []), .pair .bit_and (.ldr 9) (.wide 1 []), .pair .bit_and (.ldr 2) (.wide 15 []), .pair .eq (.ldr 8) (.wide 1 []), .pair .eq (.ldr 10) (.wide 0 []), .pair .eq (.ldr 11) (.wide 0 []), .pair .gt (.ldr 3) (.wide 0 []), .sel (.ldr 15) (.wide 1 []) (.wide 0 []), .pair .eq (.ldr 11) (.wide 3 []), .sel (.ldr 17) (.wide 3 []) (.wide 0 []), .sel (.ldr 14) (.ldr 16) (.ldr 18), .sel (.ldr 13) (.ldr 19) (.wide 0 []), .sel (.ldr 12) (.ldr 20) (.wide 0 []), .sel (.ldr 6) (.ldr 21) (.wide 0 [])]
def source33296 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .bit_and (.ref 1) (.imm 65535), .pair .eq (.ref 4) (.ref 5), .pair .ushr (.ref 2) (.imm 15), .pair .bit_and (.ref 7) (.imm 1), .pair .ushr (.ref 2) (.imm 9), .pair .bit_and (.ref 9) (.imm 1), .pair .bit_and (.ref 2) (.imm 15), .pair .eq (.ref 8) (.imm 1), .pair .eq (.ref 10) (.imm 0), .pair .eq (.ref 11) (.imm 0), .pair .gt (.ref 3) (.imm 0), .sel (.ref 15) (.imm 1) (.imm 0), .pair .eq (.ref 11) (.imm 3), .sel (.ref 17) (.imm 3) (.imm 0), .sel (.ref 14) (.ref 16) (.ref 18), .sel (.ref 13) (.ref 19) (.imm 0), .sel (.ref 12) (.ref 20) (.imm 0), .sel (.ref 6) (.ref 21) (.imm 0)]
def machineProc33296 : Proc Load := ⟨4, native33296, (.ldr 22), 192⟩
def vmProc33296 : Proc Arg := ⟨4, source33296, (.ref 22), 192⟩
theorem checked33296 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native33296 (.ldr 22) =
      (vm calls (.ref 22) source33296 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native33296 (.ldr 22)
    source33296 (.ref 22) rfl rfl
#print axioms checked33296

def native33712 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 1 []), .pair .lt (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 32767⟩]), .pair .wadd (.ldr 0) (.wide 1 []), .sel (.ldr 2) (.ldr 3) (.wide 0 []), .sel (.ldr 1) (.ldr 4) (.wide 0 [])]
def source33712 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 1), .pair .lt (.ref 0) (.imm 9223372036854775807), .pair .wadd (.ref 0) (.imm 1), .sel (.ref 2) (.ref 3) (.imm 0), .sel (.ref 1) (.ref 4) (.imm 0)]
def machineProc33712 : Proc Load := ⟨1, native33712, (.ldr 5), 64⟩
def vmProc33712 : Proc Arg := ⟨1, source33712, (.ref 5), 64⟩
theorem checked33712 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native33712 (.ldr 5) =
      (vm calls (.ref 5) source33712 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native33712 (.ldr 5)
    source33712 (.ref 5) rfl rfl
#print axioms checked33712

def native33856 : List (Row Load) := [.pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 4) (.wide 2 []) (.wide 0 []), .pair .le (.ldr 0) (.wide 31 []), .sel (.ldr 6) (.ldr 0) (.wide 0 []), .call 808 [(.ldr 7)], .call 20584 [(.ldr 2), (.wide 9 []), (.ldr 1), (.wide 0 [])], .pair .bit_or (.ldr 5) (.wide 4 []), .call 41320 [(.ldr 8), (.ldr 9), (.ldr 10)], .pair .bit_and (.ldr 11) (.wide 65535 [])]
def source33856 : List (Row Arg) := [.pair .eq (.ref 3) (.imm 1), .sel (.ref 4) (.imm 2) (.imm 0), .pair .le (.ref 0) (.imm 31), .sel (.ref 6) (.ref 0) (.imm 0), .call 808 [(.ref 7)], .call 20584 [(.ref 2), (.imm 9), (.ref 1), (.imm 0)], .pair .bit_or (.ref 5) (.imm 4), .call 41320 [(.ref 8), (.ref 9), (.ref 10)], .pair .bit_and (.ref 11) (.imm 65535)]
def machineProc33856 : Proc Load := ⟨4, native33856, (.ldr 12), 112⟩
def vmProc33856 : Proc Arg := ⟨4, source33856, (.ref 12), 112⟩
theorem checked33856 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native33856 (.ldr 12) =
      (vm calls (.ref 12) source33856 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native33856 (.ldr 12)
    source33856 (.ref 12) rfl rfl
#print axioms checked33856

def native34084 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 4 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 6 []), .pair .eq (.ldr 0) (.wide 2 []), .sel (.ldr 5) (.wide 2 []) (.wide 1 []), .sel (.ldr 4) (.wide 3 []) (.ldr 6), .sel (.ldr 3) (.wide 4 []) (.ldr 7), .sel (.ldr 2) (.wide 5 []) (.ldr 8), .sel (.ldr 1) (.wide 6 []) (.ldr 9)]
def source34084 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 4), .pair .eq (.ref 0) (.imm 3), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 6), .pair .eq (.ref 0) (.imm 2), .sel (.ref 5) (.imm 2) (.imm 1), .sel (.ref 4) (.imm 3) (.ref 6), .sel (.ref 3) (.imm 4) (.ref 7), .sel (.ref 2) (.imm 5) (.ref 8), .sel (.ref 1) (.imm 6) (.ref 9)]
def machineProc34084 : Proc Load := ⟨1, native34084, (.ldr 10), 96⟩
def vmProc34084 : Proc Arg := ⟨1, source34084, (.ref 10), 96⟩
theorem checked34084 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native34084 (.ldr 10) =
      (vm calls (.ref 10) source34084 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native34084 (.ldr 10)
    source34084 (.ref 10) rfl rfl
#print axioms checked34084

def native34332 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 1) (.wide 15 []), .pair .ushr (.ldr 0) (.wide 20 []), .pair .bit_and (.ldr 3) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 21 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .eq (.ldr 6) (.wide 1 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .gt (.ldr 2) (.wide 0 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.ldr 10), .sel (.ldr 7) (.ldr 11) (.wide 0 [])]
def source34332 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 1) (.imm 15), .pair .ushr (.ref 0) (.imm 20), .pair .bit_and (.ref 3) (.imm 1), .pair .ushr (.ref 0) (.imm 21), .pair .bit_and (.ref 5) (.imm 1), .pair .eq (.ref 6) (.imm 1), .pair .eq (.ref 4) (.imm 1), .pair .gt (.ref 2) (.imm 0), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.imm 1) (.ref 10), .sel (.ref 7) (.ref 11) (.imm 0)]
def machineProc34332 : Proc Load := ⟨1, native34332, (.ldr 12), 112⟩
def vmProc34332 : Proc Arg := ⟨1, source34332, (.ref 12), 112⟩
theorem checked34332 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native34332 (.ldr 12) =
      (vm calls (.ref 12) source34332 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native34332 (.ldr 12)
    source34332 (.ref 12) rfl rfl
#print axioms checked34332

def native34588 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 2) (.wide 0 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 7) (.wide 422 []) (.wide 200 []), .sel (.ldr 6) (.wide 422 []) (.ldr 8), .sel (.ldr 5) (.wide 401 []) (.ldr 9), .sel (.ldr 4) (.wide 400 []) (.ldr 10)]
def source34588 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 2) (.imm 0), .pair .eq (.ref 3) (.imm 1), .sel (.ref 7) (.imm 422) (.imm 200), .sel (.ref 6) (.imm 422) (.ref 8), .sel (.ref 5) (.imm 401) (.ref 9), .sel (.ref 4) (.imm 400) (.ref 10)]
def machineProc34588 : Proc Load := ⟨4, native34588, (.ldr 11), 112⟩
def vmProc34588 : Proc Arg := ⟨4, source34588, (.ref 11), 112⟩
theorem checked34588 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native34588 (.ldr 11) =
      (vm calls (.ref 11) source34588 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native34588 (.ldr 11)
    source34588 (.ref 11) rfl rfl
#print axioms checked34588

def native34804 : List (Row Load) := [.pair .lt (.ldr 1) (.wide 0 []), .pair .gt (.ldr 1) (.wide 16960 [⟨1, 15⟩]), .sel (.ldr 5) (.wide 16960 [⟨1, 15⟩]) (.ldr 1), .sel (.ldr 4) (.wide 0 []) (.ldr 6), .pair .bit_and (.ldr 2) (.wide 31 []), .pair .ushr (.ldr 7) (.ldr 8), .pair .wadd (.ldr 0) (.ldr 9), .pair .lt (.ldr 3) (.ldr 10), .sel (.ldr 11) (.ldr 3) (.ldr 10)]
def source34804 : List (Row Arg) := [.pair .lt (.ref 1) (.imm 0), .pair .gt (.ref 1) (.imm 1000000), .sel (.ref 5) (.imm 1000000) (.ref 1), .sel (.ref 4) (.imm 0) (.ref 6), .pair .bit_and (.ref 2) (.imm 31), .pair .ushr (.ref 7) (.ref 8), .pair .wadd (.ref 0) (.ref 9), .pair .lt (.ref 3) (.ref 10), .sel (.ref 11) (.ref 3) (.ref 10)]
def machineProc34804 : Proc Load := ⟨4, native34804, (.ldr 12), 112⟩
def vmProc34804 : Proc Arg := ⟨4, source34804, (.ref 12), 112⟩
theorem checked34804 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native34804 (.ldr 12) =
      (vm calls (.ref 12) source34804 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native34804 (.ldr 12)
    source34804 (.ref 12) rfl rfl
#print axioms checked34804

def native35032 : List (Row Load) := [.pair .eq (.ldr 2) (.wide 1 []), .pair .eq (.ldr 2) (.wide 2 []), .sel (.ldr 4) (.wide 1 []) (.ldr 5), .pair .eq (.ldr 2) (.wide 1 []), .pair .eq (.ldr 2) (.wide 3 []), .sel (.ldr 7) (.wide 1 []) (.ldr 8), .pair .eq (.ldr 0) (.wide 2054 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .pair .eq (.ldr 0) (.wide 2048 []), .sel (.ldr 6) (.wide 2 []) (.wide 0 []), .pair .eq (.ldr 0) (.wide 34525 []), .sel (.ldr 9) (.wide 3 []) (.wide 0 []), .sel (.ldr 14) (.ldr 15) (.wide 0 []), .sel (.ldr 12) (.ldr 13) (.ldr 16), .sel (.ldr 10) (.ldr 11) (.ldr 17), .pair .lt (.ldr 1) (.wide 14 []), .pair .gt (.ldr 1) (.wide 9014 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 21) (.ldr 18) (.wide 0 []), .sel (.ldr 20) (.wide 0 []) (.ldr 22), .sel (.ldr 19) (.wide 0 []) (.ldr 23)]
def source35032 : List (Row Arg) := [.pair .eq (.ref 2) (.imm 1), .pair .eq (.ref 2) (.imm 2), .sel (.ref 4) (.imm 1) (.ref 5), .pair .eq (.ref 2) (.imm 1), .pair .eq (.ref 2) (.imm 3), .sel (.ref 7) (.imm 1) (.ref 8), .pair .eq (.ref 0) (.imm 2054), .sel (.ref 6) (.imm 1) (.imm 0), .pair .eq (.ref 0) (.imm 2048), .sel (.ref 6) (.imm 2) (.imm 0), .pair .eq (.ref 0) (.imm 34525), .sel (.ref 9) (.imm 3) (.imm 0), .sel (.ref 14) (.ref 15) (.imm 0), .sel (.ref 12) (.ref 13) (.ref 16), .sel (.ref 10) (.ref 11) (.ref 17), .pair .lt (.ref 1) (.imm 14), .pair .gt (.ref 1) (.imm 9014), .pair .eq (.ref 3) (.imm 1), .sel (.ref 21) (.ref 18) (.imm 0), .sel (.ref 20) (.imm 0) (.ref 22), .sel (.ref 19) (.imm 0) (.ref 23)]
def machineProc35032 : Proc Load := ⟨4, native35032, (.ldr 24), 208⟩
def vmProc35032 : Proc Arg := ⟨4, source35032, (.ref 24), 208⟩
theorem checked35032 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native35032 (.ldr 24) =
      (vm calls (.ref 24) source35032 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native35032 (.ldr 24)
    source35032 (.ref 24) rfl rfl
#print axioms checked35032

def native35536 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 0) (.wide 1 []), .sel (.ldr 2) (.wide 1 []) (.wide 303 []), .sel (.ldr 1) (.wide 0 []) (.ldr 3)]
def source35536 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 0) (.imm 1), .sel (.ref 2) (.imm 1) (.imm 303), .sel (.ref 1) (.imm 0) (.ref 3)]
def machineProc35536 : Proc Load := ⟨1, native35536, (.ldr 4), 48⟩
def vmProc35536 : Proc Arg := ⟨1, source35536, (.ref 4), 48⟩
theorem checked35536 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native35536 (.ldr 4) =
      (vm calls (.ref 4) source35536 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native35536 (.ldr 4)
    source35536 (.ref 4) rfl rfl
#print axioms checked35536

def native35652 : List (Row Load) := [.pair .bit_or (.ldr 2) (.ldr 3), .pair .bit_or (.ldr 1) (.ldr 4), .pair .bit_and (.ldr 0) (.wide 4109 [⟨1, 8⟩]), .pair .eq (.ldr 6) (.wide 4109 [⟨1, 8⟩]), .pair .eq (.ldr 5) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.wide 0 []), .sel (.ldr 7) (.ldr 9) (.wide 0 [])]
def source35652 : List (Row Arg) := [.pair .bit_or (.ref 2) (.ref 3), .pair .bit_or (.ref 1) (.ref 4), .pair .bit_and (.ref 0) (.imm 528397), .pair .eq (.ref 6) (.imm 528397), .pair .eq (.ref 5) (.imm 0), .sel (.ref 8) (.imm 1) (.imm 0), .sel (.ref 7) (.ref 9) (.imm 0)]
def machineProc35652 : Proc Load := ⟨4, native35652, (.ldr 10), 96⟩
def vmProc35652 : Proc Arg := ⟨4, source35652, (.ref 10), 96⟩
theorem checked35652 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native35652 (.ldr 10) =
      (vm calls (.ref 10) source35652 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native35652 (.ldr 10)
    source35652 (.ref 10) rfl rfl
#print axioms checked35652

def native35836 : List (Row Load) := [.pair .ge (.ldr 2) (.wide 1 []), .pair .le (.ldr 2) (.wide 512 []), .sel (.ldr 3) (.ldr 4) (.wide 0 []), .pair .ge (.ldr 2) (.wide 1 []), .pair .le (.ldr 2) (.wide 1024 []), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .eq (.ldr 0) (.wide 4 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 0) (.wide 2 []), .sel (.ldr 5) (.wide 200 []) (.wide 400 []), .pair .eq (.ldr 0) (.wide 5 []), .sel (.ldr 8) (.wide 200 []) (.wide 400 []), .pair .eq (.ldr 0) (.wide 3 []), .sel (.ldr 16) (.wide 200 []) (.wide 400 []), .sel (.ldr 14) (.ldr 15) (.ldr 17), .sel (.ldr 12) (.ldr 13) (.ldr 18), .sel (.ldr 11) (.wide 401 []) (.ldr 19), .sel (.ldr 10) (.wide 200 []) (.ldr 20), .sel (.ldr 9) (.wide 403 []) (.ldr 21)]
def source35836 : List (Row Arg) := [.pair .ge (.ref 2) (.imm 1), .pair .le (.ref 2) (.imm 512), .sel (.ref 3) (.ref 4) (.imm 0), .pair .ge (.ref 2) (.imm 1), .pair .le (.ref 2) (.imm 1024), .sel (.ref 6) (.ref 7) (.imm 0), .pair .eq (.ref 0) (.imm 4), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 0) (.imm 2), .sel (.ref 5) (.imm 200) (.imm 400), .pair .eq (.ref 0) (.imm 5), .sel (.ref 8) (.imm 200) (.imm 400), .pair .eq (.ref 0) (.imm 3), .sel (.ref 16) (.imm 200) (.imm 400), .sel (.ref 14) (.ref 15) (.ref 17), .sel (.ref 12) (.ref 13) (.ref 18), .sel (.ref 11) (.imm 401) (.ref 19), .sel (.ref 10) (.imm 200) (.ref 20), .sel (.ref 9) (.imm 403) (.ref 21)]
def machineProc35836 : Proc Load := ⟨3, native35836, (.ldr 22), 192⟩
def vmProc35836 : Proc Arg := ⟨3, source35836, (.ref 22), 192⟩
theorem checked35836 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native35836 (.ldr 22) =
      (vm calls (.ref 22) source35836 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native35836 (.ldr 22)
    source35836 (.ref 22) rfl rfl
#print axioms checked35836

def native36312 : List (Row Load) := [.pair .gt (.ldr 0) (.ldr 1), .sel (.ldr 2) (.ldr 0) (.ldr 1), .pair .ge (.ldr 3) (.wide 0 []), .pair .lt (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 3) (.wide 1 []), .sel (.ldr 5) (.ldr 6) (.wide 0 []), .sel (.ldr 4) (.ldr 7) (.wide 0 [])]
def source36312 : List (Row Arg) := [.pair .gt (.ref 0) (.ref 1), .sel (.ref 2) (.ref 0) (.ref 1), .pair .ge (.ref 3) (.imm 0), .pair .lt (.ref 3) (.imm 4294967295), .pair .wadd (.ref 3) (.imm 1), .sel (.ref 5) (.ref 6) (.imm 0), .sel (.ref 4) (.ref 7) (.imm 0)]
def machineProc36312 : Proc Load := ⟨2, native36312, (.ldr 8), 80⟩
def vmProc36312 : Proc Arg := ⟨2, source36312, (.ref 8), 80⟩
theorem checked36312 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native36312 (.ldr 8) =
      (vm calls (.ref 8) source36312 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native36312 (.ldr 8)
    source36312 (.ref 8) rfl rfl
#print axioms checked36312

def native36496 : List (Row Load) := [.pair .lt (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .gt (.ldr 1) (.wide 7 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .shl (.wide 1 []) (.ldr 1), .pair .bit_xor (.wide 255 []) (.ldr 7), .pair .bit_and (.ldr 6) (.ldr 8), .sel (.ldr 4) (.ldr 5) (.ldr 9), .sel (.ldr 2) (.ldr 3) (.ldr 10)]
def source36496 : List (Row Arg) := [.pair .lt (.ref 1) (.imm 0), .pair .bit_and (.ref 0) (.imm 255), .pair .gt (.ref 1) (.imm 7), .pair .bit_and (.ref 0) (.imm 255), .pair .bit_and (.ref 0) (.imm 255), .pair .shl (.imm 1) (.ref 1), .pair .bit_xor (.imm 255) (.ref 7), .pair .bit_and (.ref 6) (.ref 8), .sel (.ref 4) (.ref 5) (.ref 9), .sel (.ref 2) (.ref 3) (.ref 10)]
def machineProc36496 : Proc Load := ⟨2, native36496, (.ldr 11), 112⟩
def vmProc36496 : Proc Arg := ⟨2, source36496, (.ref 11), 112⟩
theorem checked36496 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native36496 (.ldr 11) =
      (vm calls (.ref 11) source36496 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native36496 (.ldr 11)
    source36496 (.ref 11) rfl rfl
#print axioms checked36496

def native36712 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 32768 []), .pair .le (.ldr 1) (.wide 1232 []), .sel (.ldr 3) (.wide 1 []) (.wide 0 []), .pair .eq (.ldr 0) (.wide 34560 []), .pair .ge (.ldr 1) (.wide 16 []), .sel (.ldr 6) (.wide 2 []) (.wide 0 []), .sel (.ldr 5) (.ldr 7) (.wide 0 []), .sel (.ldr 2) (.ldr 4) (.ldr 8)]
def source36712 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 32768), .pair .le (.ref 1) (.imm 1232), .sel (.ref 3) (.imm 1) (.imm 0), .pair .eq (.ref 0) (.imm 34560), .pair .ge (.ref 1) (.imm 16), .sel (.ref 6) (.imm 2) (.imm 0), .sel (.ref 5) (.ref 7) (.imm 0), .sel (.ref 2) (.ref 4) (.ref 8)]
def machineProc36712 : Proc Load := ⟨2, native36712, (.ldr 9), 96⟩
def vmProc36712 : Proc Arg := ⟨2, source36712, (.ref 9), 96⟩
theorem checked36712 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native36712 (.ldr 9) =
      (vm calls (.ref 9) source36712 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native36712 (.ldr 9)
    source36712 (.ref 9) rfl rfl
#print axioms checked36712

def native36920 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 1) (.wide 15 []), .pair .eq (.ldr 2) (.wide 15 []), .pair .eq (.ldr 2) (.wide 7 []), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 7) (.wide 65535 []), .pair .eq (.ldr 6) (.ldr 8), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 4) (.ldr 10) (.wide 0 []), .sel (.ldr 3) (.wide 2 []) (.ldr 11)]
def source36920 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 1) (.imm 15), .pair .eq (.ref 2) (.imm 15), .pair .eq (.ref 2) (.imm 7), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 5) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 7) (.imm 65535), .pair .eq (.ref 6) (.ref 8), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 4) (.ref 10) (.imm 0), .sel (.ref 3) (.imm 2) (.ref 11)]
def machineProc36920 : Proc Load := ⟨1, native36920, (.ldr 12), 112⟩
def vmProc36920 : Proc Arg := ⟨1, source36920, (.ref 12), 112⟩
theorem checked36920 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native36920 (.ldr 12) =
      (vm calls (.ref 12) source36920 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native36920 (.ldr 12)
    source36920 (.ref 12) rfl rfl
#print axioms checked36920

def native37176 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 3 []), .pair .eq (.ldr 1) (.wide 3 []), .pair .ushr (.ldr 0) (.wide 2 []), .pair .bit_and (.ldr 3) (.wide 7 []), .pair .ushr (.ldr 0) (.wide 7 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .eq (.ldr 6) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 53 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 54 []), .pair .bit_and (.ldr 10) (.wide 1 []), .pair .bit_and (.ldr 9) (.ldr 11), .pair .eq (.ldr 12) (.wide 1 []), .sel (.ldr 13) (.wide 1 []) (.wide 0 []), .sel (.ldr 7) (.ldr 14) (.wide 1 []), .pair .eq (.ldr 11) (.wide 0 []), .pair .eq (.ldr 9) (.wide 1 []), .sel (.ldr 17) (.wide 1 []) (.wide 0 []), .sel (.ldr 16) (.ldr 18) (.wide 1 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 4) (.wide 0 []), .pair .eq (.ldr 4) (.wide 2 []), .sel (.ldr 22) (.ldr 12) (.wide 0 []), .sel (.ldr 21) (.ldr 12) (.ldr 23), .sel (.ldr 20) (.wide 1 []) (.ldr 24), .pair .eq (.ldr 15) (.wide 1 []), .pair .eq (.ldr 19) (.wide 1 []), .sel (.ldr 27) (.ldr 25) (.wide 0 []), .sel (.ldr 26) (.ldr 28) (.wide 0 []), .pair .eq (.ldr 0) (.wide 0 []), .sel (.ldr 30) (.wide 1 []) (.wide 0 []), .sel (.ldr 2) (.ldr 29) (.ldr 31)]
def source37176 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 3), .pair .eq (.ref 1) (.imm 3), .pair .ushr (.ref 0) (.imm 2), .pair .bit_and (.ref 3) (.imm 7), .pair .ushr (.ref 0) (.imm 7), .pair .bit_and (.ref 5) (.imm 1), .pair .eq (.ref 6) (.imm 0), .pair .ushr (.ref 0) (.imm 53), .pair .bit_and (.ref 8) (.imm 1), .pair .ushr (.ref 0) (.imm 54), .pair .bit_and (.ref 10) (.imm 1), .pair .bit_and (.ref 9) (.ref 11), .pair .eq (.ref 12) (.imm 1), .sel (.ref 13) (.imm 1) (.imm 0), .sel (.ref 7) (.ref 14) (.imm 1), .pair .eq (.ref 11) (.imm 0), .pair .eq (.ref 9) (.imm 1), .sel (.ref 17) (.imm 1) (.imm 0), .sel (.ref 16) (.ref 18) (.imm 1), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 4) (.imm 0), .pair .eq (.ref 4) (.imm 2), .sel (.ref 22) (.ref 12) (.imm 0), .sel (.ref 21) (.ref 12) (.ref 23), .sel (.ref 20) (.imm 1) (.ref 24), .pair .eq (.ref 15) (.imm 1), .pair .eq (.ref 19) (.imm 1), .sel (.ref 27) (.ref 25) (.imm 0), .sel (.ref 26) (.ref 28) (.imm 0), .pair .eq (.ref 0) (.imm 0), .sel (.ref 30) (.imm 1) (.imm 0), .sel (.ref 2) (.ref 29) (.ref 31)]
def machineProc37176 : Proc Load := ⟨1, native37176, (.ldr 32), 272⟩
def vmProc37176 : Proc Arg := ⟨1, source37176, (.ref 32), 272⟩
theorem checked37176 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native37176 (.ldr 32) =
      (vm calls (.ref 32) source37176 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native37176 (.ldr 32)
    source37176 (.ref 32) rfl rfl
#print axioms checked37176

def native37848 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 8 []), .sel (.ldr 1) (.wide 28515 [⟨1, 29806⟩, ⟨2, 28261⟩, ⟨3, 11636⟩]) (.wide 25964 [⟨1, 26478⟩, ⟨2, 26740⟩]), .pair .bit_and (.ldr 0) (.wide 7 []), .pair .shl (.ldr 3) (.wide 3 []), .pair .ushr (.ldr 2) (.ldr 4), .pair .bit_and (.ldr 5) (.wide 255 [])]
def source37848 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 8), .sel (.ref 1) (.imm 3275364211029340003) (.imm 114849160783212), .pair .bit_and (.ref 0) (.imm 7), .pair .shl (.ref 3) (.imm 3), .pair .ushr (.ref 2) (.ref 4), .pair .bit_and (.ref 5) (.imm 255)]
def machineProc37848 : Proc Load := ⟨1, native37848, (.ldr 6), 64⟩
def vmProc37848 : Proc Arg := ⟨1, source37848, (.ref 6), 64⟩
theorem checked37848 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native37848 (.ldr 6) =
      (vm calls (.ref 6) source37848 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native37848 (.ldr 6)
    source37848 (.ref 6) rfl rfl
#print axioms checked37848

def native38004 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 28 []), .pair .bit_and (.ldr 1) (.wide 1 [])]
def source38004 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 28), .pair .bit_and (.ref 1) (.imm 1)]
def machineProc38004 : Proc Load := ⟨1, native38004, (.ldr 2), 32⟩
def vmProc38004 : Proc Arg := ⟨1, source38004, (.ref 2), 32⟩
theorem checked38004 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native38004 (.ldr 2) =
      (vm calls (.ref 2) source38004 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native38004 (.ldr 2)
    source38004 (.ref 2) rfl rfl
#print axioms checked38004

def native38064 : List (Row Load) := [.pair .ushr (.ldr 2) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 1 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 2 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .eq (.ldr 1) (.wide 80 []), .pair .eq (.ldr 1) (.wide 443 []), .sel (.ldr 10) (.wide 1 []) (.ldr 11), .pair .eq (.ldr 9) (.wide 1 []), .pair .gt (.ldr 3) (.wide 0 []), .sel (.ldr 13) (.ldr 14) (.wide 1 []), .sel (.ldr 15) (.wide 1 []) (.wide 2 []), .pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 19) (.wide 1 []) (.ldr 16), .sel (.ldr 12) (.ldr 20) (.wide 0 []), .sel (.ldr 18) (.wide 0 []) (.ldr 21), .sel (.ldr 17) (.wide 1 []) (.ldr 22)]
def source38064 : List (Row Arg) := [.pair .ushr (.ref 2) (.imm 0), .pair .bit_and (.ref 4) (.imm 1), .pair .ushr (.ref 2) (.imm 1), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 2) (.imm 2), .pair .bit_and (.ref 8) (.imm 1), .pair .eq (.ref 1) (.imm 80), .pair .eq (.ref 1) (.imm 443), .sel (.ref 10) (.imm 1) (.ref 11), .pair .eq (.ref 9) (.imm 1), .pair .gt (.ref 3) (.imm 0), .sel (.ref 13) (.ref 14) (.imm 1), .sel (.ref 15) (.imm 1) (.imm 2), .pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 5) (.imm 1), .pair .eq (.ref 7) (.imm 1), .sel (.ref 19) (.imm 1) (.ref 16), .sel (.ref 12) (.ref 20) (.imm 0), .sel (.ref 18) (.imm 0) (.ref 21), .sel (.ref 17) (.imm 1) (.ref 22)]
def machineProc38064 : Proc Load := ⟨4, native38064, (.ldr 23), 208⟩
def vmProc38064 : Proc Arg := ⟨4, source38064, (.ref 23), 208⟩
theorem checked38064 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native38064 (.ldr 23) =
      (vm calls (.ref 23) source38064 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native38064 (.ldr 23)
    source38064 (.ref 23) rfl rfl
#print axioms checked38064

def native38508 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 3) (.wide 24 []), .pair .ushr (.ldr 3) (.wide 16 []), .pair .eq (.ldr 5) (.wide 43518 []), .pair .eq (.ldr 3) (.wide 43518 [⟨1, 43518⟩]), .pair .eq (.ldr 2) (.wide 6 []), .sel (.ldr 7) (.ldr 8) (.wide 0 []), .pair .eq (.ldr 4) (.wide 0 []), .pair .eq (.ldr 4) (.wide 127 []), .pair .ge (.ldr 4) (.wide 224 []), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 3) (.ldr 13), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 6) (.ldr 15) (.wide 1 []), .sel (.ldr 14) (.wide 0 []) (.ldr 16), .sel (.ldr 12) (.wide 0 []) (.ldr 17), .sel (.ldr 11) (.wide 0 []) (.ldr 18), .sel (.ldr 10) (.wide 0 []) (.ldr 19)]
def source38508 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .ushr (.ref 3) (.imm 24), .pair .ushr (.ref 3) (.imm 16), .pair .eq (.ref 5) (.imm 43518), .pair .eq (.ref 3) (.imm 2852039166), .pair .eq (.ref 2) (.imm 6), .sel (.ref 7) (.ref 8) (.imm 0), .pair .eq (.ref 4) (.imm 0), .pair .eq (.ref 4) (.imm 127), .pair .ge (.ref 4) (.imm 224), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .eq (.ref 3) (.ref 13), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 6) (.ref 15) (.imm 1), .sel (.ref 14) (.imm 0) (.ref 16), .sel (.ref 12) (.imm 0) (.ref 17), .sel (.ref 11) (.imm 0) (.ref 18), .sel (.ref 10) (.imm 0) (.ref 19)]
def machineProc38508 : Proc Load := ⟨3, native38508, (.ldr 20), 176⟩
def vmProc38508 : Proc Arg := ⟨3, source38508, (.ref 20), 176⟩
theorem checked38508 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native38508 (.ldr 20) =
      (vm calls (.ref 20) source38508 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native38508 (.ldr 20)
    source38508 (.ref 20) rfl rfl
#print axioms checked38508

def native38928 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 8) (.wide 65535 []), .pair .gt (.ldr 9) (.wide 0 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 10) (.wide 1 []) (.ldr 11), .pair .eq (.ldr 5) (.wide 1 []), .sel (.ldr 13) (.wide 2 []) (.ldr 5), .pair .bit_or (.ldr 5) (.wide 768 []), .pair .bit_or (.ldr 5) (.wide 1792 []), .sel (.ldr 12) (.ldr 15) (.ldr 16), .sel (.ldr 13) (.wide 1793 []) (.ldr 17), .pair .bit_or (.ldr 14) (.wide 768 []), .sel (.ldr 12) (.ldr 19) (.ldr 14), .pair .eq (.ldr 1) (.wide 0 []), .call 55100 [(.ldr 14), (.ldr 7), (.ldr 9), (.ldr 3)], .sel (.ldr 21) (.ldr 22) (.ldr 20), .pair .eq (.ldr 1) (.wide 2 []), .pair .eq (.ldr 2) (.wide 3 []), .sel (.ldr 25) (.ldr 23) (.wide 1 []), .pair .eq (.ldr 2) (.wide 0 []), .pair .bit_or (.ldr 5) (.wide 1792 []), .sel (.ldr 27) (.ldr 28) (.ldr 23), .sel (.ldr 13) (.ldr 26) (.ldr 29), .sel (.ldr 24) (.ldr 18) (.ldr 30)]
def source38928 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 8) (.imm 65535), .pair .gt (.ref 9) (.imm 0), .pair .eq (.ref 7) (.imm 1), .sel (.ref 10) (.imm 1) (.ref 11), .pair .eq (.ref 5) (.imm 1), .sel (.ref 13) (.imm 2) (.ref 5), .pair .bit_or (.ref 5) (.imm 768), .pair .bit_or (.ref 5) (.imm 1792), .sel (.ref 12) (.ref 15) (.ref 16), .sel (.ref 13) (.imm 1793) (.ref 17), .pair .bit_or (.ref 14) (.imm 768), .sel (.ref 12) (.ref 19) (.ref 14), .pair .eq (.ref 1) (.imm 0), .call 55100 [(.ref 14), (.ref 7), (.ref 9), (.ref 3)], .sel (.ref 21) (.ref 22) (.ref 20), .pair .eq (.ref 1) (.imm 2), .pair .eq (.ref 2) (.imm 3), .sel (.ref 25) (.ref 23) (.imm 1), .pair .eq (.ref 2) (.imm 0), .pair .bit_or (.ref 5) (.imm 1792), .sel (.ref 27) (.ref 28) (.ref 23), .sel (.ref 13) (.ref 26) (.ref 29), .sel (.ref 24) (.ref 18) (.ref 30)]
def machineProc38928 : Proc Load := ⟨4, native38928, (.ldr 31), 272⟩
def vmProc38928 : Proc Arg := ⟨4, source38928, (.ref 31), 272⟩
theorem checked38928 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native38928 (.ldr 31) =
      (vm calls (.ref 31) source38928 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native38928 (.ldr 31)
    source38928 (.ref 31) rfl rfl
#print axioms checked38928

def native39536 : List (Row Load) := [.pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 0) (.ldr 4), .pair .bit_and (.ldr 0) (.ldr 2), .pair .bit_and (.ldr 1) (.ldr 2), .pair .eq (.ldr 6) (.ldr 7), .pair .eq (.ldr 5) (.wide 0 []), .pair .eq (.ldr 5) (.ldr 4), .sel (.ldr 10) (.wide 0 []) (.wide 1 []), .sel (.ldr 9) (.wide 0 []) (.ldr 11), .sel (.ldr 8) (.ldr 12) (.wide 0 [])]
def source39536 : List (Row Arg) := [.pair .bit_and (.ref 2) (.imm 4294967295), .pair .bit_xor (.ref 3) (.imm 4294967295), .pair .bit_and (.ref 0) (.ref 4), .pair .bit_and (.ref 0) (.ref 2), .pair .bit_and (.ref 1) (.ref 2), .pair .eq (.ref 6) (.ref 7), .pair .eq (.ref 5) (.imm 0), .pair .eq (.ref 5) (.ref 4), .sel (.ref 10) (.imm 0) (.imm 1), .sel (.ref 9) (.imm 0) (.ref 11), .sel (.ref 8) (.ref 12) (.imm 0)]
def machineProc39536 : Proc Load := ⟨3, native39536, (.ldr 13), 128⟩
def vmProc39536 : Proc Arg := ⟨3, source39536, (.ref 13), 128⟩
theorem checked39536 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native39536 (.ldr 13) =
      (vm calls (.ref 13) source39536 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native39536 (.ldr 13)
    source39536 (.ref 13) rfl rfl
#print axioms checked39536

def native39792 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .call 43436 [(.ldr 1)], .pair .wadd (.ldr 4) (.ldr 5), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .call 29360 [(.ldr 3)], .pair .wadd (.ldr 7) (.ldr 8), .pair .wadd (.ldr 6) (.ldr 9), .pair .bit_and (.ldr 10) (.wide 65535 [⟨1, 65535⟩])]
def source39792 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .call 43436 [(.ref 1)], .pair .wadd (.ref 4) (.ref 5), .pair .bit_and (.ref 2) (.imm 4294967295), .call 29360 [(.ref 3)], .pair .wadd (.ref 7) (.ref 8), .pair .wadd (.ref 6) (.ref 9), .pair .bit_and (.ref 10) (.imm 4294967295)]
def machineProc39792 : Proc Load := ⟨4, native39792, (.ldr 11), 112⟩
def vmProc39792 : Proc Arg := ⟨4, source39792, (.ref 11), 112⟩
theorem checked39792 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native39792 (.ldr 11) =
      (vm calls (.ref 11) source39792 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native39792 (.ldr 11)
    source39792 (.ref 11) rfl rfl
#print axioms checked39792

def native39972 : List (Row Load) := [.pair .wsub (.ldr 0) (.ldr 1), .pair .eq (.ldr 3) (.wide 1 []), .pair .gt (.ldr 2) (.wide 0 []), .pair .ge (.ldr 4) (.ldr 2), .sel (.ldr 7) (.wide 1 []) (.wide 0 []), .sel (.ldr 6) (.ldr 8) (.wide 0 []), .sel (.ldr 5) (.ldr 9) (.wide 0 [])]
def source39972 : List (Row Arg) := [.pair .wsub (.ref 0) (.ref 1), .pair .eq (.ref 3) (.imm 1), .pair .gt (.ref 2) (.imm 0), .pair .ge (.ref 4) (.ref 2), .sel (.ref 7) (.imm 1) (.imm 0), .sel (.ref 6) (.ref 8) (.imm 0), .sel (.ref 5) (.ref 9) (.imm 0)]
def machineProc39972 : Proc Load := ⟨4, native39972, (.ldr 10), 96⟩
def vmProc39972 : Proc Arg := ⟨4, source39972, (.ref 10), 96⟩
theorem checked39972 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native39972 (.ldr 10) =
      (vm calls (.ref 10) source39972 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native39972 (.ldr 10)
    source39972 (.ref 10) rfl rfl
#print axioms checked39972

def native40160 : List (Row Load) := [.call 29496 [(.ldr 0), (.wide 65 []), (.wide 90 [])], .pair .eq (.ldr 1) (.wide 1 []), .pair .bit_or (.ldr 0) (.wide 32 []), .sel (.ldr 2) (.ldr 3) (.ldr 0)]
def source40160 : List (Row Arg) := [.call 29496 [(.ref 0), (.imm 65), (.imm 90)], .pair .eq (.ref 1) (.imm 1), .pair .bit_or (.ref 0) (.imm 32), .sel (.ref 2) (.ref 3) (.ref 0)]
def machineProc40160 : Proc Load := ⟨1, native40160, (.ldr 4), 48⟩
def vmProc40160 : Proc Arg := ⟨1, source40160, (.ref 4), 48⟩
theorem checked40160 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native40160 (.ldr 4) =
      (vm calls (.ref 4) source40160 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native40160 (.ldr 4)
    source40160 (.ref 4) rfl rfl
#print axioms checked40160

def native40272 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 1 []), .pair .le (.ldr 0) (.wide 8 []), .sel (.ldr 4) (.ldr 5) (.wide 0 []), .pair .wsub (.ldr 0) (.wide 1 []), .pair .ushr (.ldr 2) (.ldr 7), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .eq (.ldr 9) (.wide 1 []), .sel (.ldr 6) (.ldr 10) (.wide 0 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 12) (.ldr 13) (.wide 0 []), .pair .eq (.ldr 1) (.wide 3 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 18) (.wide 200 []) (.wide 401 []), .sel (.ldr 17) (.ldr 19) (.wide 405 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 21) (.wide 200 []) (.wide 401 []), .sel (.ldr 14) (.wide 200 []) (.ldr 22), .sel (.ldr 16) (.ldr 20) (.ldr 23), .sel (.ldr 11) (.ldr 24) (.wide 404 []), .sel (.ldr 15) (.wide 403 []) (.ldr 25)]
def source40272 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 1), .pair .le (.ref 0) (.imm 8), .sel (.ref 4) (.ref 5) (.imm 0), .pair .wsub (.ref 0) (.imm 1), .pair .ushr (.ref 2) (.ref 7), .pair .bit_and (.ref 8) (.imm 1), .pair .eq (.ref 9) (.imm 1), .sel (.ref 6) (.ref 10) (.imm 0), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 1), .sel (.ref 12) (.ref 13) (.imm 0), .pair .eq (.ref 1) (.imm 3), .pair .eq (.ref 0) (.imm 3), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 3) (.imm 1), .sel (.ref 18) (.imm 200) (.imm 401), .sel (.ref 17) (.ref 19) (.imm 405), .pair .eq (.ref 3) (.imm 1), .sel (.ref 21) (.imm 200) (.imm 401), .sel (.ref 14) (.imm 200) (.ref 22), .sel (.ref 16) (.ref 20) (.ref 23), .sel (.ref 11) (.ref 24) (.imm 404), .sel (.ref 15) (.imm 403) (.ref 25)]
def machineProc40272 : Proc Load := ⟨4, native40272, (.ldr 26), 224⟩
def vmProc40272 : Proc Arg := ⟨4, source40272, (.ref 26), 224⟩
theorem checked40272 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native40272 (.ldr 26) =
      (vm calls (.ref 26) source40272 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native40272 (.ldr 26)
    source40272 (.ref 26) rfl rfl
#print axioms checked40272

def native40800 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 24 []), .pair .bit_and (.ldr 5) (.wide 255 []), .pair .eq (.ldr 4) (.wide 43518 []), .pair .eq (.ldr 6) (.wide 127 []), .pair .eq (.ldr 6) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.ldr 9), .sel (.ldr 10) (.wide 0 []) (.ldr 2), .sel (.ldr 7) (.wide 0 []) (.ldr 11), .pair .eq (.ldr 1) (.wide 0 []), .sel (.ldr 13) (.wide 1 []) (.ldr 12)]
def source40800 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 3) (.imm 65535), .pair .ushr (.ref 0) (.imm 24), .pair .bit_and (.ref 5) (.imm 255), .pair .eq (.ref 4) (.imm 43518), .pair .eq (.ref 6) (.imm 127), .pair .eq (.ref 6) (.imm 0), .sel (.ref 8) (.imm 1) (.ref 9), .sel (.ref 10) (.imm 0) (.ref 2), .sel (.ref 7) (.imm 0) (.ref 11), .pair .eq (.ref 1) (.imm 0), .sel (.ref 13) (.imm 1) (.ref 12)]
def machineProc40800 : Proc Load := ⟨3, native40800, (.ldr 14), 128⟩
def vmProc40800 : Proc Arg := ⟨3, source40800, (.ref 14), 128⟩
theorem checked40800 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native40800 (.ldr 14) =
      (vm calls (.ref 14) source40800 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native40800 (.ldr 14)
    source40800 (.ref 14) rfl rfl
#print axioms checked40800

def native41076 : List (Row Load) := [.pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 7 []), .sel (.ldr 3) (.ldr 4) (.wide 0 []), .pair .ushr (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 5) (.ldr 8) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 10) (.wide 1 []) (.wide 0 []), .sel (.ldr 9) (.ldr 11) (.wide 0 [])]
def source41076 : List (Row Arg) := [.pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 7), .sel (.ref 3) (.ref 4) (.imm 0), .pair .ushr (.ref 0) (.ref 1), .pair .bit_and (.ref 6) (.imm 1), .pair .eq (.ref 7) (.imm 1), .sel (.ref 5) (.ref 8) (.imm 0), .pair .eq (.ref 2) (.imm 1), .sel (.ref 10) (.imm 1) (.imm 0), .sel (.ref 9) (.ref 11) (.imm 0)]
def machineProc41076 : Proc Load := ⟨3, native41076, (.ldr 12), 112⟩
def vmProc41076 : Proc Arg := ⟨3, source41076, (.ref 12), 112⟩
theorem checked41076 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native41076 (.ldr 12) =
      (vm calls (.ref 12) source41076 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native41076 (.ldr 12)
    source41076 (.ref 12) rfl rfl
#print axioms checked41076

def native41320 : List (Row Load) := [.pair .bit_and (.ldr 2) (.wide 3 []), .pair .ushr (.ldr 0) (.wide 24 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .bit_and (.ldr 5) (.wide 2 []), .pair .eq (.ldr 6) (.wide 2 []), .pair .ushr (.ldr 2) (.wide 2 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .eq (.ldr 9) (.wide 1 []), .pair .bit_and (.ldr 5) (.wide 6 []), .pair .eq (.ldr 11) (.wide 2 []), .sel (.ldr 10) (.wide 1 []) (.ldr 12), .pair .ushr (.ldr 1) (.wide 24 []), .pair .bit_and (.ldr 14) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 16) (.wide 255 []), .pair .bit_and (.ldr 15) (.ldr 17), .pair .bit_and (.ldr 5) (.wide 64 []), .pair .eq (.ldr 19) (.wide 64 []), .pair .ne (.ldr 18) (.wide 0 []), .pair .eq (.ldr 18) (.ldr 17), .sel (.ldr 20) (.ldr 21) (.ldr 22), .pair .bit_and (.ldr 0) (.wide 65535 []), .pair .bit_and (.ldr 1) (.ldr 24), .pair .bit_and (.ldr 0) (.wide 65535 []), .pair .eq (.ldr 25) (.ldr 26), .pair .bit_and (.ldr 5) (.wide 32 []), .pair .eq (.ldr 28) (.wide 32 []), .pair .ushr (.ldr 2) (.wide 8 []), .pair .bit_and (.ldr 30) (.wide 255 []), .pair .bit_xor (.ldr 15) (.wide 255 []), .pair .bit_and (.ldr 31) (.ldr 32), .pair .eq (.ldr 33) (.wide 0 []), .sel (.ldr 29) (.ldr 34) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 16 []), .pair .bit_and (.ldr 36) (.wide 255 []), .pair .eq (.ldr 37) (.wide 9 []), .pair .ushr (.ldr 1) (.wide 32 []), .pair .bit_and (.ldr 39) (.wide 255 []), .pair .eq (.ldr 40) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 56 []), .pair .bit_and (.ldr 42) (.wide 1 []), .pair .eq (.ldr 43) (.wide 1 []), .sel (.ldr 41) (.ldr 44) (.wide 0 []), .sel (.ldr 38) (.ldr 45) (.wide 0 []), .pair .eq (.ldr 3) (.wide 0 []), .pair .eq (.ldr 3) (.wide 3 []), .pair .bit_and (.ldr 5) (.wide 8 []), .pair .eq (.ldr 49) (.wide 8 []), .sel (.ldr 50) (.wide 200 []) (.wide 401 [⟨1, 3⟩]), .pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .eq (.ldr 54) (.wide 1 []), .sel (.ldr 35) (.wide 200 []) (.wide 403 [⟨1, 8⟩]), .sel (.ldr 27) (.ldr 56) (.wide 403 [⟨1, 7⟩]), .sel (.ldr 23) (.ldr 57) (.wide 404 [⟨1, 6⟩]), .sel (.ldr 55) (.wide 403 [⟨1, 5⟩]) (.ldr 58), .sel (.ldr 46) (.ldr 59) (.wide 403 [⟨1, 4⟩]), .sel (.ldr 53) (.wide 200 []) (.ldr 60), .sel (.ldr 52) (.wide 404 [⟨1, 9⟩]) (.ldr 61), .sel (.ldr 48) (.ldr 51) (.ldr 62), .sel (.ldr 47) (.wide 401 [⟨1, 2⟩]) (.ldr 63), .sel (.ldr 7) (.wide 200 []) (.ldr 64), .sel (.ldr 13) (.ldr 65) (.wide 403 [⟨1, 1⟩])]
def source41320 : List (Row Arg) := [.pair .bit_and (.ref 2) (.imm 3), .pair .ushr (.ref 0) (.imm 24), .pair .bit_and (.ref 4) (.imm 255), .pair .bit_and (.ref 5) (.imm 2), .pair .eq (.ref 6) (.imm 2), .pair .ushr (.ref 2) (.imm 2), .pair .bit_and (.ref 8) (.imm 1), .pair .eq (.ref 9) (.imm 1), .pair .bit_and (.ref 5) (.imm 6), .pair .eq (.ref 11) (.imm 2), .sel (.ref 10) (.imm 1) (.ref 12), .pair .ushr (.ref 1) (.imm 24), .pair .bit_and (.ref 14) (.imm 255), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 16) (.imm 255), .pair .bit_and (.ref 15) (.ref 17), .pair .bit_and (.ref 5) (.imm 64), .pair .eq (.ref 19) (.imm 64), .pair .ne (.ref 18) (.imm 0), .pair .eq (.ref 18) (.ref 17), .sel (.ref 20) (.ref 21) (.ref 22), .pair .bit_and (.ref 0) (.imm 65535), .pair .bit_and (.ref 1) (.ref 24), .pair .bit_and (.ref 0) (.imm 65535), .pair .eq (.ref 25) (.ref 26), .pair .bit_and (.ref 5) (.imm 32), .pair .eq (.ref 28) (.imm 32), .pair .ushr (.ref 2) (.imm 8), .pair .bit_and (.ref 30) (.imm 255), .pair .bit_xor (.ref 15) (.imm 255), .pair .bit_and (.ref 31) (.ref 32), .pair .eq (.ref 33) (.imm 0), .sel (.ref 29) (.ref 34) (.imm 1), .pair .ushr (.ref 1) (.imm 16), .pair .bit_and (.ref 36) (.imm 255), .pair .eq (.ref 37) (.imm 9), .pair .ushr (.ref 1) (.imm 32), .pair .bit_and (.ref 39) (.imm 255), .pair .eq (.ref 40) (.imm 0), .pair .ushr (.ref 1) (.imm 56), .pair .bit_and (.ref 42) (.imm 1), .pair .eq (.ref 43) (.imm 1), .sel (.ref 41) (.ref 44) (.imm 0), .sel (.ref 38) (.ref 45) (.imm 0), .pair .eq (.ref 3) (.imm 0), .pair .eq (.ref 3) (.imm 3), .pair .bit_and (.ref 5) (.imm 8), .pair .eq (.ref 49) (.imm 8), .sel (.ref 50) (.imm 200) (.imm 197009), .pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 3) (.imm 1), .pair .bit_and (.ref 5) (.imm 1), .pair .eq (.ref 54) (.imm 1), .sel (.ref 35) (.imm 200) (.imm 524691), .sel (.ref 27) (.ref 56) (.imm 459155), .sel (.ref 23) (.ref 57) (.imm 393620), .sel (.ref 55) (.imm 328083) (.ref 58), .sel (.ref 46) (.ref 59) (.imm 262547), .sel (.ref 53) (.imm 200) (.ref 60), .sel (.ref 52) (.imm 590228) (.ref 61), .sel (.ref 48) (.ref 51) (.ref 62), .sel (.ref 47) (.imm 131473) (.ref 63), .sel (.ref 7) (.imm 200) (.ref 64), .sel (.ref 13) (.ref 65) (.imm 65939)]
def machineProc41320 : Proc Load := ⟨3, native41320, (.ldr 66), 544⟩
def vmProc41320 : Proc Arg := ⟨3, source41320, (.ref 66), 544⟩
theorem checked41320 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 544 native41320 (.ldr 66) =
      (vm calls (.ref 66) source41320 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 544 native41320 (.ldr 66)
    source41320 (.ref 66) rfl rfl
#print axioms checked41320

def native42624 : List (Row Load) := [.pair .lt (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .gt (.ldr 1) (.wide 7 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .shl (.wide 1 []) (.ldr 1), .pair .bit_or (.ldr 6) (.ldr 7), .sel (.ldr 4) (.ldr 5) (.ldr 8), .sel (.ldr 2) (.ldr 3) (.ldr 9)]
def source42624 : List (Row Arg) := [.pair .lt (.ref 1) (.imm 0), .pair .bit_and (.ref 0) (.imm 255), .pair .gt (.ref 1) (.imm 7), .pair .bit_and (.ref 0) (.imm 255), .pair .bit_and (.ref 0) (.imm 255), .pair .shl (.imm 1) (.ref 1), .pair .bit_or (.ref 6) (.ref 7), .sel (.ref 4) (.ref 5) (.ref 8), .sel (.ref 2) (.ref 3) (.ref 9)]
def machineProc42624 : Proc Load := ⟨2, native42624, (.ldr 10), 96⟩
def vmProc42624 : Proc Arg := ⟨2, source42624, (.ref 10), 96⟩
theorem checked42624 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native42624 (.ldr 10) =
      (vm calls (.ref 10) source42624 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native42624 (.ldr 10)
    source42624 (.ref 10) rfl rfl
#print axioms checked42624

def native42824 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 0) (.wide 90 []), .sel (.ldr 2) (.wide 2 []) (.wide 3 []), .sel (.ldr 1) (.wide 1 []) (.ldr 3)]
def source42824 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 0) (.imm 90), .sel (.ref 2) (.imm 2) (.imm 3), .sel (.ref 1) (.imm 1) (.ref 3)]
def machineProc42824 : Proc Load := ⟨1, native42824, (.ldr 4), 48⟩
def vmProc42824 : Proc Arg := ⟨1, source42824, (.ref 4), 48⟩
theorem checked42824 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native42824 (.ldr 4) =
      (vm calls (.ref 4) source42824 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native42824 (.ldr 4)
    source42824 (.ref 4) rfl rfl
#print axioms checked42824

def native42940 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 4 []), .sel (.ldr 4) (.wide 3 []) (.wide 7 []), .pair .le (.ldr 2) (.wide 0 []), .pair .le (.ldr 1) (.wide 0 []), .pair .gt (.ldr 1) (.ldr 2), .pair .lt (.ldr 0) (.ldr 3), .pair .wsub (.ldr 2) (.ldr 1), .pair .gt (.ldr 0) (.ldr 10), .pair .bit_and (.ldr 0) (.ldr 5), .pair .eq (.ldr 12) (.wide 0 []), .sel (.ldr 13) (.wide 1 []) (.wide 0 []), .sel (.ldr 11) (.wide 0 []) (.ldr 14), .sel (.ldr 9) (.wide 0 []) (.ldr 15), .sel (.ldr 8) (.wide 0 []) (.ldr 16), .sel (.ldr 7) (.wide 0 []) (.ldr 17), .sel (.ldr 6) (.wide 0 []) (.ldr 18)]
def source42940 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 4), .sel (.ref 4) (.imm 3) (.imm 7), .pair .le (.ref 2) (.imm 0), .pair .le (.ref 1) (.imm 0), .pair .gt (.ref 1) (.ref 2), .pair .lt (.ref 0) (.ref 3), .pair .wsub (.ref 2) (.ref 1), .pair .gt (.ref 0) (.ref 10), .pair .bit_and (.ref 0) (.ref 5), .pair .eq (.ref 12) (.imm 0), .sel (.ref 13) (.imm 1) (.imm 0), .sel (.ref 11) (.imm 0) (.ref 14), .sel (.ref 9) (.imm 0) (.ref 15), .sel (.ref 8) (.imm 0) (.ref 16), .sel (.ref 7) (.imm 0) (.ref 17), .sel (.ref 6) (.imm 0) (.ref 18)]
def machineProc42940 : Proc Load := ⟨4, native42940, (.ldr 19), 176⟩
def vmProc42940 : Proc Arg := ⟨4, source42940, (.ref 19), 176⟩
theorem checked42940 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native42940 (.ldr 19) =
      (vm calls (.ref 19) source42940 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native42940 (.ldr 19)
    source42940 (.ref 19) rfl rfl
#print axioms checked42940

def native43320 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 2) (.ldr 3), .sel (.ldr 4) (.wide 1 []) (.wide 0 [])]
def source43320 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .eq (.ref 2) (.ref 3), .sel (.ref 4) (.imm 1) (.imm 0)]
def machineProc43320 : Proc Load := ⟨2, native43320, (.ldr 5), 64⟩
def vmProc43320 : Proc Arg := ⟨2, source43320, (.ref 5), 64⟩
theorem checked43320 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native43320 (.ldr 5) =
      (vm calls (.ref 5) source43320 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native43320 (.ldr 5)
    source43320 (.ref 5) rfl rfl
#print axioms checked43320

def native43436 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .call 58956 [(.ldr 1), (.wide 7 [])], .call 58956 [(.ldr 1), (.wide 18 [])], .pair .bit_xor (.ldr 2) (.ldr 3), .pair .ushr (.ldr 1) (.wide 3 []), .pair .bit_xor (.ldr 4) (.ldr 5)]
def source43436 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .call 58956 [(.ref 1), (.imm 7)], .call 58956 [(.ref 1), (.imm 18)], .pair .bit_xor (.ref 2) (.ref 3), .pair .ushr (.ref 1) (.imm 3), .pair .bit_xor (.ref 4) (.ref 5)]
def machineProc43436 : Proc Load := ⟨1, native43436, (.ldr 6), 64⟩
def vmProc43436 : Proc Arg := ⟨1, source43436, (.ref 6), 64⟩
theorem checked43436 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native43436 (.ldr 6) =
      (vm calls (.ref 6) source43436 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native43436 (.ldr 6)
    source43436 (.ref 6) rfl rfl
#print axioms checked43436

def native43572 : List (Row Load) := [.pair .wadd (.ldr 0) (.ldr 1), .pair .gt (.ldr 3) (.ldr 2), .pair .lt (.ldr 3) (.wide 0 []), .sel (.ldr 5) (.wide 0 []) (.ldr 3), .sel (.ldr 4) (.ldr 2) (.ldr 6)]
def source43572 : List (Row Arg) := [.pair .wadd (.ref 0) (.ref 1), .pair .gt (.ref 3) (.ref 2), .pair .lt (.ref 3) (.imm 0), .sel (.ref 5) (.imm 0) (.ref 3), .sel (.ref 4) (.ref 2) (.ref 6)]
def machineProc43572 : Proc Load := ⟨3, native43572, (.ldr 7), 80⟩
def vmProc43572 : Proc Arg := ⟨3, source43572, (.ref 7), 80⟩
theorem checked43572 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native43572 (.ldr 7) =
      (vm calls (.ref 7) source43572 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native43572 (.ldr 7)
    source43572 (.ref 7) rfl rfl
#print axioms checked43572

def native43712 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .sel (.ldr 1) (.wide 2 []) (.wide 1 [])]
def source43712 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .sel (.ref 1) (.imm 2) (.imm 1)]
def machineProc43712 : Proc Load := ⟨1, native43712, (.ldr 2), 32⟩
def vmProc43712 : Proc Arg := ⟨1, source43712, (.ref 2), 32⟩
theorem checked43712 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native43712 (.ldr 2) =
      (vm calls (.ref 2) source43712 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native43712 (.ldr 2)
    source43712 (.ref 2) rfl rfl
#print axioms checked43712

def native43784 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 1) (.wide 0 []), .pair .lt (.ldr 1) (.ldr 0), .sel (.ldr 4) (.ldr 1) (.ldr 0), .sel (.ldr 3) (.ldr 0) (.ldr 5), .sel (.ldr 2) (.ldr 1) (.ldr 6)]
def source43784 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 1) (.imm 0), .pair .lt (.ref 1) (.ref 0), .sel (.ref 4) (.ref 1) (.ref 0), .sel (.ref 3) (.ref 0) (.ref 5), .sel (.ref 2) (.ref 1) (.ref 6)]
def machineProc43784 : Proc Load := ⟨2, native43784, (.ldr 7), 80⟩
def vmProc43784 : Proc Arg := ⟨2, source43784, (.ref 7), 80⟩
theorem checked43784 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native43784 (.ldr 7) =
      (vm calls (.ref 7) source43784 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native43784 (.ldr 7)
    source43784 (.ref 7) rfl rfl
#print axioms checked43784

def native43948 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 12 []), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 15 []), .pair .ushr (.ldr 0) (.wide 48 []), .pair .bit_and (.ldr 6) (.wide 15 []), .pair .eq (.ldr 1) (.wide 32 []), .pair .eq (.ldr 1) (.wide 9 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.ldr 10), .call 29496 [(.ldr 1), (.wide 48 []), (.wide 57 [])], .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 13) (.wide 65535 []), .pair .wmul (.ldr 14) (.wide 10 []), .pair .wsub (.ldr 1) (.wide 48 []), .pair .wadd (.ldr 15) (.ldr 16), .pair .eq (.ldr 12) (.wide 1 []), .pair .lt (.ldr 7) (.wide 4 []), .pair .bit_or (.wide 4 []) (.wide 4096 []), .pair .shl (.ldr 17) (.wide 16 []), .pair .bit_or (.ldr 20) (.ldr 21), .pair .wadd (.ldr 7) (.wide 1 []), .pair .shl (.ldr 23) (.wide 48 []), .pair .bit_or (.ldr 22) (.ldr 24), .sel (.ldr 19) (.ldr 25) (.wide 15 []), .sel (.ldr 18) (.ldr 26) (.wide 15 []), .pair .eq (.ldr 11) (.wide 1 []), .pair .eq (.ldr 1) (.wide 127 []), .pair .ge (.ldr 1) (.wide 32 []), .sel (.ldr 30) (.wide 1 []) (.wide 0 []), .sel (.ldr 29) (.wide 0 []) (.ldr 31), .sel (.ldr 28) (.wide 1 []) (.ldr 32), .pair .bit_and (.ldr 0) (.wide 49152 [⟨1, 65535⟩, ⟨2, 65535⟩]), .pair .eq (.ldr 3) (.wide 1 []), .pair .gt (.ldr 7) (.wide 0 []), .pair .bit_or (.wide 5 []) (.wide 16384 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 38) (.wide 65535 []), .pair .shl (.ldr 39) (.wide 16 []), .pair .bit_or (.ldr 37) (.ldr 40), .sel (.ldr 36) (.ldr 41) (.wide 15 []), .pair .bit_or (.wide 5 []) (.ldr 34), .sel (.ldr 35) (.ldr 42) (.ldr 43), .pair .eq (.ldr 1) (.wide 13 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 11) (.wide 1 []), .pair .eq (.ldr 5) (.wide 3 []), .sel (.ldr 48) (.ldr 0) (.wide 15 []), .sel (.ldr 47) (.ldr 49) (.ldr 27), .pair .eq (.ldr 33) (.wide 1 []), .pair .bit_or (.wide 4 []) (.ldr 34), .sel (.ldr 51) (.ldr 52) (.wide 15 []), .sel (.ldr 46) (.ldr 50) (.ldr 53), .sel (.ldr 45) (.ldr 44) (.ldr 54)]
def source43948 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 12), .pair .bit_and (.ref 2) (.imm 1), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 15), .pair .ushr (.ref 0) (.imm 48), .pair .bit_and (.ref 6) (.imm 15), .pair .eq (.ref 1) (.imm 32), .pair .eq (.ref 1) (.imm 9), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.imm 1) (.ref 10), .call 29496 [(.ref 1), (.imm 48), (.imm 57)], .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 13) (.imm 65535), .pair .wmul (.ref 14) (.imm 10), .pair .wsub (.ref 1) (.imm 48), .pair .wadd (.ref 15) (.ref 16), .pair .eq (.ref 12) (.imm 1), .pair .lt (.ref 7) (.imm 4), .pair .bit_or (.imm 4) (.imm 4096), .pair .shl (.ref 17) (.imm 16), .pair .bit_or (.ref 20) (.ref 21), .pair .wadd (.ref 7) (.imm 1), .pair .shl (.ref 23) (.imm 48), .pair .bit_or (.ref 22) (.ref 24), .sel (.ref 19) (.ref 25) (.imm 15), .sel (.ref 18) (.ref 26) (.imm 15), .pair .eq (.ref 11) (.imm 1), .pair .eq (.ref 1) (.imm 127), .pair .ge (.ref 1) (.imm 32), .sel (.ref 30) (.imm 1) (.imm 0), .sel (.ref 29) (.imm 0) (.ref 31), .sel (.ref 28) (.imm 1) (.ref 32), .pair .bit_and (.ref 0) (.imm 281474976694272), .pair .eq (.ref 3) (.imm 1), .pair .gt (.ref 7) (.imm 0), .pair .bit_or (.imm 5) (.imm 16384), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 38) (.imm 65535), .pair .shl (.ref 39) (.imm 16), .pair .bit_or (.ref 37) (.ref 40), .sel (.ref 36) (.ref 41) (.imm 15), .pair .bit_or (.imm 5) (.ref 34), .sel (.ref 35) (.ref 42) (.ref 43), .pair .eq (.ref 1) (.imm 13), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 11) (.imm 1), .pair .eq (.ref 5) (.imm 3), .sel (.ref 48) (.ref 0) (.imm 15), .sel (.ref 47) (.ref 49) (.ref 27), .pair .eq (.ref 33) (.imm 1), .pair .bit_or (.imm 4) (.ref 34), .sel (.ref 51) (.ref 52) (.imm 15), .sel (.ref 46) (.ref 50) (.ref 53), .sel (.ref 45) (.ref 44) (.ref 54)]
def machineProc43948 : Proc Load := ⟨2, native43948, (.ldr 55), 464⟩
def vmProc43948 : Proc Arg := ⟨2, source43948, (.ref 55), 464⟩
theorem checked43948 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 464 native43948 (.ldr 55) =
      (vm calls (.ref 55) source43948 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 464 native43948 (.ldr 55)
    source43948 (.ref 55) rfl rfl
#print axioms checked43948

def native45028 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 1 []), .pair .ge (.ldr 0) (.wide 0 [⟨1, 2⟩]), .pair .le (.ldr 0) (.wide 65528 [⟨1, 5⟩]), .pair .bit_and (.ldr 0) (.wide 7 []), .pair .eq (.ldr 5) (.wide 0 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 4) (.ldr 7) (.wide 0 []), .sel (.ldr 3) (.ldr 8) (.wide 0 []), .sel (.ldr 2) (.ldr 9) (.wide 0 [])]
def source45028 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 1), .pair .ge (.ref 0) (.imm 131072), .pair .le (.ref 0) (.imm 393208), .pair .bit_and (.ref 0) (.imm 7), .pair .eq (.ref 5) (.imm 0), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 4) (.ref 7) (.imm 0), .sel (.ref 3) (.ref 8) (.imm 0), .sel (.ref 2) (.ref 9) (.imm 0)]
def machineProc45028 : Proc Load := ⟨2, native45028, (.ldr 10), 96⟩
def vmProc45028 : Proc Arg := ⟨2, source45028, (.ref 10), 96⟩
theorem checked45028 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native45028 (.ldr 10) =
      (vm calls (.ref 10) source45028 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native45028 (.ldr 10)
    source45028 (.ref 10) rfl rfl
#print axioms checked45028

def native45260 : List (Row Load) := [.pair .ge (.ldr 3) (.wide 0 []), .pair .le (.ldr 3) (.wide 0 [⟨1, 94⟩]), .pair .bit_and (.ldr 3) (.wide 7 []), .pair .eq (.ldr 6) (.wide 0 []), .sel (.ldr 5) (.ldr 7) (.wide 0 []), .sel (.ldr 4) (.ldr 8) (.wide 0 []), .pair .ge (.ldr 0) (.wide 0 []), .pair .le (.ldr 0) (.ldr 3), .pair .bit_and (.ldr 0) (.wide 7 []), .pair .eq (.ldr 12) (.wide 0 []), .sel (.ldr 11) (.ldr 13) (.wide 0 []), .sel (.ldr 10) (.ldr 14) (.wide 0 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.ldr 2), .sel (.ldr 16) (.ldr 17) (.wide 0 []), .pair .wsub (.ldr 3) (.ldr 0), .pair .le (.ldr 1) (.ldr 19), .sel (.ldr 20) (.wide 1 []) (.wide 0 []), .sel (.ldr 18) (.ldr 21) (.wide 0 []), .sel (.ldr 15) (.ldr 22) (.wide 0 []), .sel (.ldr 9) (.ldr 23) (.wide 0 [])]
def source45260 : List (Row Arg) := [.pair .ge (.ref 3) (.imm 0), .pair .le (.ref 3) (.imm 6160384), .pair .bit_and (.ref 3) (.imm 7), .pair .eq (.ref 6) (.imm 0), .sel (.ref 5) (.ref 7) (.imm 0), .sel (.ref 4) (.ref 8) (.imm 0), .pair .ge (.ref 0) (.imm 0), .pair .le (.ref 0) (.ref 3), .pair .bit_and (.ref 0) (.imm 7), .pair .eq (.ref 12) (.imm 0), .sel (.ref 11) (.ref 13) (.imm 0), .sel (.ref 10) (.ref 14) (.imm 0), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.ref 2), .sel (.ref 16) (.ref 17) (.imm 0), .pair .wsub (.ref 3) (.ref 0), .pair .le (.ref 1) (.ref 19), .sel (.ref 20) (.imm 1) (.imm 0), .sel (.ref 18) (.ref 21) (.imm 0), .sel (.ref 15) (.ref 22) (.imm 0), .sel (.ref 9) (.ref 23) (.imm 0)]
def machineProc45260 : Proc Load := ⟨4, native45260, (.ldr 24), 208⟩
def vmProc45260 : Proc Arg := ⟨4, source45260, (.ref 24), 208⟩
theorem checked45260 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native45260 (.ldr 24) =
      (vm calls (.ref 24) source45260 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native45260 (.ldr 24)
    source45260 (.ref 24) rfl rfl
#print axioms checked45260

def native45748 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 68 []), .pair .eq (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 0) (.wide 136 []), .pair .eq (.ldr 3) (.wide 0 []), .sel (.ldr 4) (.wide 0 []) (.wide 1 []), .sel (.ldr 2) (.ldr 5) (.wide 0 [])]
def source45748 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 68), .pair .eq (.ref 1) (.imm 0), .pair .bit_and (.ref 0) (.imm 136), .pair .eq (.ref 3) (.imm 0), .sel (.ref 4) (.imm 0) (.imm 1), .sel (.ref 2) (.ref 5) (.imm 0)]
def machineProc45748 : Proc Load := ⟨1, native45748, (.ldr 6), 64⟩
def vmProc45748 : Proc Arg := ⟨1, source45748, (.ref 6), 64⟩
theorem checked45748 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native45748 (.ldr 6) =
      (vm calls (.ref 6) source45748 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native45748 (.ldr 6)
    source45748 (.ref 6) rfl rfl
#print axioms checked45748

def native45896 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 3) (.wide 255 []), .pair .lt (.ldr 4) (.wide 5 []), .sel (.ldr 5) (.ldr 4) (.wide 5 []), .pair .le (.ldr 2) (.wide 0 []), .pair .ushr (.ldr 2) (.wide 2 []), .pair .shl (.ldr 8) (.ldr 6), .pair .lt (.ldr 1) (.ldr 9), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 11) (.wide 255 []), .pair .ge (.ldr 4) (.ldr 12), .sel (.ldr 13) (.wide 2 []) (.wide 1 []), .sel (.ldr 10) (.wide 0 []) (.ldr 14), .sel (.ldr 7) (.wide 0 []) (.ldr 15)]
def source45896 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 3) (.imm 255), .pair .lt (.ref 4) (.imm 5), .sel (.ref 5) (.ref 4) (.imm 5), .pair .le (.ref 2) (.imm 0), .pair .ushr (.ref 2) (.imm 2), .pair .shl (.ref 8) (.ref 6), .pair .lt (.ref 1) (.ref 9), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 11) (.imm 255), .pair .ge (.ref 4) (.ref 12), .sel (.ref 13) (.imm 2) (.imm 1), .sel (.ref 10) (.imm 0) (.ref 14), .sel (.ref 7) (.imm 0) (.ref 15)]
def machineProc45896 : Proc Load := ⟨3, native45896, (.ldr 16), 144⟩
def vmProc45896 : Proc Arg := ⟨3, source45896, (.ref 16), 144⟩
theorem checked45896 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native45896 (.ldr 16) =
      (vm calls (.ref 16) source45896 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native45896 (.ldr 16)
    source45896 (.ref 16) rfl rfl
#print axioms checked45896

def native46204 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 2) (.wide 255 []), .pair .eq (.ldr 3) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .ge (.ldr 6) (.wide 24 []), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 8) (.wide 3 []), .pair .eq (.ldr 9) (.wide 3 []), .sel (.ldr 7) (.ldr 10) (.wide 0 []), .sel (.ldr 4) (.ldr 11) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 3 []), .pair .bit_and (.ldr 13) (.wide 3 []), .pair .eq (.ldr 14) (.wide 2 []), .pair .ushr (.ldr 1) (.wide 5 []), .pair .bit_and (.ldr 16) (.wide 1 []), .pair .eq (.ldr 17) (.wide 0 []), .sel (.ldr 15) (.ldr 18) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 6 []), .pair .bit_and (.ldr 20) (.wide 1 []), .pair .eq (.ldr 21) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 2 []), .pair .bit_and (.ldr 23) (.wide 1 []), .pair .eq (.ldr 24) (.wide 1 []), .sel (.ldr 19) (.wide 2 []) (.wide 0 []), .pair .eq (.ldr 14) (.wide 0 []), .sel (.ldr 27) (.wide 0 []) (.wide 1 []), .sel (.ldr 25) (.ldr 26) (.ldr 28), .sel (.ldr 22) (.wide 0 []) (.ldr 29), .sel (.ldr 12) (.ldr 30) (.wide 0 [])]
def source46204 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 2) (.imm 255), .pair .eq (.ref 3) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 5) (.imm 65535), .pair .ge (.ref 6) (.imm 24), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 8) (.imm 3), .pair .eq (.ref 9) (.imm 3), .sel (.ref 7) (.ref 10) (.imm 0), .sel (.ref 4) (.ref 11) (.imm 0), .pair .ushr (.ref 1) (.imm 3), .pair .bit_and (.ref 13) (.imm 3), .pair .eq (.ref 14) (.imm 2), .pair .ushr (.ref 1) (.imm 5), .pair .bit_and (.ref 16) (.imm 1), .pair .eq (.ref 17) (.imm 0), .sel (.ref 15) (.ref 18) (.imm 0), .pair .ushr (.ref 1) (.imm 6), .pair .bit_and (.ref 20) (.imm 1), .pair .eq (.ref 21) (.imm 1), .pair .ushr (.ref 1) (.imm 2), .pair .bit_and (.ref 23) (.imm 1), .pair .eq (.ref 24) (.imm 1), .sel (.ref 19) (.imm 2) (.imm 0), .pair .eq (.ref 14) (.imm 0), .sel (.ref 27) (.imm 0) (.imm 1), .sel (.ref 25) (.ref 26) (.ref 28), .sel (.ref 22) (.imm 0) (.ref 29), .sel (.ref 12) (.ref 30) (.imm 0)]
def machineProc46204 : Proc Load := ⟨2, native46204, (.ldr 31), 272⟩
def vmProc46204 : Proc Arg := ⟨2, source46204, (.ref 31), 272⟩
theorem checked46204 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native46204 (.ldr 31) =
      (vm calls (.ref 31) source46204 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native46204 (.ldr 31)
    source46204 (.ref 31) rfl rfl
#print axioms checked46204

def native46812 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 24 []), .pair .eq (.ldr 2) (.wide 0 []), .pair .eq (.ldr 2) (.wide 127 []), .pair .ge (.ldr 2) (.wide 224 []), .pair .ushr (.ldr 1) (.wide 16 []), .pair .eq (.ldr 6) (.wide 43518 []), .sel (.ldr 7) (.wide 0 []) (.wide 1 []), .sel (.ldr 5) (.wide 0 []) (.ldr 8), .sel (.ldr 4) (.wide 0 []) (.ldr 9), .sel (.ldr 3) (.wide 0 []) (.ldr 10)]
def source46812 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 24), .pair .eq (.ref 2) (.imm 0), .pair .eq (.ref 2) (.imm 127), .pair .ge (.ref 2) (.imm 224), .pair .ushr (.ref 1) (.imm 16), .pair .eq (.ref 6) (.imm 43518), .sel (.ref 7) (.imm 0) (.imm 1), .sel (.ref 5) (.imm 0) (.ref 8), .sel (.ref 4) (.imm 0) (.ref 9), .sel (.ref 3) (.imm 0) (.ref 10)]
def machineProc46812 : Proc Load := ⟨1, native46812, (.ldr 11), 112⟩
def vmProc46812 : Proc Arg := ⟨1, source46812, (.ref 11), 112⟩
theorem checked46812 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native46812 (.ldr 11) =
      (vm calls (.ref 11) source46812 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native46812 (.ldr 11)
    source46812 (.ref 11) rfl rfl
#print axioms checked46812

def native47068 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 15 []), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 48 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .call 61596 [(.ldr 0)], .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 5) (.ldr 6), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.ldr 10) (.wide 0 []), .sel (.ldr 7) (.ldr 11) (.wide 0 [])]
def source47068 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 15), .pair .bit_and (.ref 2) (.imm 1), .pair .ushr (.ref 0) (.imm 48), .pair .bit_and (.ref 4) (.imm 65535), .call 61596 [(.ref 0)], .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 5) (.ref 6), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.ref 10) (.imm 0), .sel (.ref 7) (.ref 11) (.imm 0)]
def machineProc47068 : Proc Load := ⟨2, native47068, (.ldr 12), 112⟩
def vmProc47068 : Proc Arg := ⟨2, source47068, (.ref 12), 112⟩
theorem checked47068 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native47068 (.ldr 12) =
      (vm calls (.ref 12) source47068 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native47068 (.ldr 12)
    source47068 (.ref 12) rfl rfl
#print axioms checked47068

def native47312 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 65535 []), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 8) (.wide 255 []), .pair .ushr (.ldr 1) (.wide 8 []), .pair .bit_and (.ldr 10) (.wide 7 []), .pair .eq (.ldr 11) (.wide 5 []), .call 11288 [(.ldr 2), (.ldr 3)], .pair .ushr (.ldr 2) (.wide 32 []), .call 38508 [(.ldr 14), (.ldr 3), (.ldr 9)], .pair .bit_and (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 16) (.wide 0 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 18) (.ldr 16), .pair .ushr (.ldr 1) (.wide 11 []), .pair .bit_and (.ldr 20) (.wide 1 []), .pair .eq (.ldr 21) (.wide 0 []), .sel (.ldr 22) (.wide 1 []) (.wide 0 []), .sel (.ldr 19) (.ldr 23) (.wide 0 []), .sel (.ldr 17) (.wide 0 []) (.ldr 24), .pair .eq (.ldr 9) (.wide 17 []), .pair .eq (.ldr 13) (.wide 1 []), .sel (.ldr 27) (.wide 17 []) (.wide 0 []), .pair .eq (.ldr 25) (.wide 1 []), .pair .eq (.ldr 9) (.wide 1 []), .pair .eq (.ldr 9) (.wide 6 []), .sel (.ldr 31) (.wide 6 []) (.wide 0 []), .sel (.ldr 30) (.wide 1 []) (.ldr 32), .sel (.ldr 29) (.ldr 33) (.wide 0 []), .sel (.ldr 26) (.ldr 28) (.ldr 34), .pair .eq (.ldr 5) (.wide 69 []), .pair .ge (.ldr 7) (.wide 20 []), .pair .eq (.ldr 15) (.wide 1 []), .sel (.ldr 38) (.ldr 35) (.wide 0 []), .sel (.ldr 12) (.ldr 39) (.wide 0 []), .sel (.ldr 37) (.ldr 40) (.wide 0 []), .sel (.ldr 36) (.ldr 41) (.wide 0 [])]
def source47312 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 6) (.imm 65535), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 8) (.imm 255), .pair .ushr (.ref 1) (.imm 8), .pair .bit_and (.ref 10) (.imm 7), .pair .eq (.ref 11) (.imm 5), .call 11288 [(.ref 2), (.ref 3)], .pair .ushr (.ref 2) (.imm 32), .call 38508 [(.ref 14), (.ref 3), (.ref 9)], .pair .bit_and (.ref 3) (.imm 4294967295), .pair .eq (.ref 16) (.imm 0), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .eq (.ref 18) (.ref 16), .pair .ushr (.ref 1) (.imm 11), .pair .bit_and (.ref 20) (.imm 1), .pair .eq (.ref 21) (.imm 0), .sel (.ref 22) (.imm 1) (.imm 0), .sel (.ref 19) (.ref 23) (.imm 0), .sel (.ref 17) (.imm 0) (.ref 24), .pair .eq (.ref 9) (.imm 17), .pair .eq (.ref 13) (.imm 1), .sel (.ref 27) (.imm 17) (.imm 0), .pair .eq (.ref 25) (.imm 1), .pair .eq (.ref 9) (.imm 1), .pair .eq (.ref 9) (.imm 6), .sel (.ref 31) (.imm 6) (.imm 0), .sel (.ref 30) (.imm 1) (.ref 32), .sel (.ref 29) (.ref 33) (.imm 0), .sel (.ref 26) (.ref 28) (.ref 34), .pair .eq (.ref 5) (.imm 69), .pair .ge (.ref 7) (.imm 20), .pair .eq (.ref 15) (.imm 1), .sel (.ref 38) (.ref 35) (.imm 0), .sel (.ref 12) (.ref 39) (.imm 0), .sel (.ref 37) (.ref 40) (.imm 0), .sel (.ref 36) (.ref 41) (.imm 0)]
def machineProc47312 : Proc Load := ⟨4, native47312, (.ldr 42), 352⟩
def vmProc47312 : Proc Arg := ⟨4, source47312, (.ref 42), 352⟩
theorem checked47312 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 352 native47312 (.ldr 42) =
      (vm calls (.ref 42) source47312 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 352 native47312 (.ldr 42)
    source47312 (.ref 42) rfl rfl
#print axioms checked47312

def native48140 : List (Row Load) := [.pair .shl (.wide 1 []) (.wide 53 []), .pair .shl (.wide 1 []) (.wide 54 []), .pair .bit_or (.ldr 1) (.ldr 2), .pair .bit_or (.wide 1799 []) (.wide 128 []), .pair .bit_or (.ldr 4) (.ldr 2), .pair .bit_or (.wide 1799 []) (.wide 128 []), .pair .bit_or (.ldr 6) (.ldr 3), .pair .bit_or (.wide 1799 []) (.ldr 3), .pair .bit_or (.wide 1027 []) (.ldr 3), .pair .bit_or (.wide 1799 []) (.wide 192 []), .pair .bit_or (.ldr 10) (.ldr 1), .pair .bit_or (.wide 1799 []) (.wide 64 []), .pair .bit_or (.ldr 12) (.ldr 3), .pair .bit_or (.wide 1803 []) (.ldr 3), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .eq (.ldr 0) (.wide 4 []), .pair .eq (.ldr 0) (.wide 5 []), .pair .eq (.ldr 0) (.wide 6 []), .pair .eq (.ldr 0) (.wide 7 []), .sel (.ldr 21) (.ldr 14) (.wide 0 []), .sel (.ldr 20) (.ldr 13) (.ldr 22), .sel (.ldr 19) (.ldr 11) (.ldr 23), .sel (.ldr 18) (.ldr 9) (.ldr 24), .sel (.ldr 17) (.ldr 8) (.ldr 25), .sel (.ldr 16) (.ldr 7) (.ldr 26), .sel (.ldr 15) (.ldr 5) (.ldr 27)]
def source48140 : List (Row Arg) := [.pair .shl (.imm 1) (.imm 53), .pair .shl (.imm 1) (.imm 54), .pair .bit_or (.ref 1) (.ref 2), .pair .bit_or (.imm 1799) (.imm 128), .pair .bit_or (.ref 4) (.ref 2), .pair .bit_or (.imm 1799) (.imm 128), .pair .bit_or (.ref 6) (.ref 3), .pair .bit_or (.imm 1799) (.ref 3), .pair .bit_or (.imm 1027) (.ref 3), .pair .bit_or (.imm 1799) (.imm 192), .pair .bit_or (.ref 10) (.ref 1), .pair .bit_or (.imm 1799) (.imm 64), .pair .bit_or (.ref 12) (.ref 3), .pair .bit_or (.imm 1803) (.ref 3), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 0) (.imm 3), .pair .eq (.ref 0) (.imm 4), .pair .eq (.ref 0) (.imm 5), .pair .eq (.ref 0) (.imm 6), .pair .eq (.ref 0) (.imm 7), .sel (.ref 21) (.ref 14) (.imm 0), .sel (.ref 20) (.ref 13) (.ref 22), .sel (.ref 19) (.ref 11) (.ref 23), .sel (.ref 18) (.ref 9) (.ref 24), .sel (.ref 17) (.ref 8) (.ref 25), .sel (.ref 16) (.ref 7) (.ref 26), .sel (.ref 15) (.ref 5) (.ref 27)]
def machineProc48140 : Proc Load := ⟨1, native48140, (.ldr 28), 240⟩
def vmProc48140 : Proc Arg := ⟨1, source48140, (.ref 28), 240⟩
theorem checked48140 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native48140 (.ldr 28) =
      (vm calls (.ref 28) source48140 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native48140 (.ldr 28)
    source48140 (.ref 28) rfl rfl
#print axioms checked48140

def native48700 : List (Row Load) := [.pair .bit_and (.wide 0 []) (.wide 255 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 1 []) (.wide 255 []), .pair .shl (.ldr 1) (.wide 8 []), .pair .bit_or (.ldr 0) (.ldr 2), .pair .bit_and (.ldr 3) (.wide 65535 [⟨1, 61695⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 1 []) (.wide 15 []), .pair .shl (.ldr 5) (.wide 24 []), .pair .bit_or (.ldr 4) (.ldr 6), .pair .bit_and (.ldr 7) (.wide 65535 [⟨1, 4095⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 1 []) (.wide 15 []), .pair .shl (.ldr 9) (.wide 28 []), .pair .bit_or (.ldr 8) (.ldr 10), .pair .bit_and (.ldr 11) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65280⟩]), .pair .bit_and (.wide 4 []) (.wide 255 []), .pair .shl (.ldr 13) (.wide 48 []), .pair .bit_or (.ldr 12) (.ldr 14), .pair .bit_and (.ldr 15) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65023⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 17) (.wide 57 []), .pair .bit_or (.ldr 16) (.ldr 18), .pair .bit_and (.ldr 19) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 61439⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 21) (.wide 60 []), .pair .bit_or (.ldr 20) (.ldr 22), .pair .bit_and (.ldr 23) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 57343⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 25) (.wide 61 []), .pair .bit_or (.ldr 24) (.ldr 26)]
def source48700 : List (Row Arg) := [.pair .bit_and (.imm 0) (.imm 18446744073709486335), .pair .bit_and (.imm 1) (.imm 255), .pair .shl (.ref 1) (.imm 8), .pair .bit_or (.ref 0) (.ref 2), .pair .bit_and (.ref 3) (.imm 18446744073457893375), .pair .bit_and (.imm 1) (.imm 15), .pair .shl (.ref 5) (.imm 24), .pair .bit_or (.ref 4) (.ref 6), .pair .bit_and (.ref 7) (.imm 18446744069683019775), .pair .bit_and (.imm 1) (.imm 15), .pair .shl (.ref 9) (.imm 28), .pair .bit_or (.ref 8) (.ref 10), .pair .bit_and (.ref 11) (.imm 18374967954648334335), .pair .bit_and (.imm 4) (.imm 255), .pair .shl (.ref 13) (.imm 48), .pair .bit_or (.ref 12) (.ref 14), .pair .bit_and (.ref 15) (.imm 18302628885633695743), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 17) (.imm 57), .pair .bit_or (.ref 16) (.ref 18), .pair .bit_and (.ref 19) (.imm 17293822569102704639), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 21) (.imm 60), .pair .bit_or (.ref 20) (.ref 22), .pair .bit_and (.ref 23) (.imm 16140901064495857663), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 25) (.imm 61), .pair .bit_or (.ref 24) (.ref 26)]
def machineProc48700 : Proc Load := ⟨0, native48700, (.ldr 27), 240⟩
def vmProc48700 : Proc Arg := ⟨0, source48700, (.ref 27), 240⟩
theorem checked48700 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native48700 (.ldr 27) =
      (vm calls (.ref 27) source48700 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native48700 (.ldr 27)
    source48700 (.ref 27) rfl rfl
#print axioms checked48700

def native49256 : List (Row Load) := [.pair .wsub (.ldr 1) (.wide 48 []), .pair .ge (.ldr 2) (.wide 0 []), .pair .le (.ldr 2) (.wide 9 []), .sel (.ldr 3) (.ldr 4) (.wide 0 []), .pair .ge (.ldr 0) (.wide 0 []), .pair .lt (.ldr 0) (.wide 59392 [⟨1, 18550⟩, ⟨2, 23⟩]), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .wmul (.ldr 0) (.wide 10 []), .pair .wadd (.ldr 9) (.ldr 2), .sel (.ldr 8) (.ldr 10) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .sel (.ldr 5) (.ldr 11) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩])]
def source49256 : List (Row Arg) := [.pair .wsub (.ref 1) (.imm 48), .pair .ge (.ref 2) (.imm 0), .pair .le (.ref 2) (.imm 9), .sel (.ref 3) (.ref 4) (.imm 0), .pair .ge (.ref 0) (.imm 0), .pair .lt (.ref 0) (.imm 100000000000), .sel (.ref 6) (.ref 7) (.imm 0), .pair .wmul (.ref 0) (.imm 10), .pair .wadd (.ref 9) (.ref 2), .sel (.ref 8) (.ref 10) (.imm 18446744073709551615), .sel (.ref 5) (.ref 11) (.imm 18446744073709551615)]
def machineProc49256 : Proc Load := ⟨2, native49256, (.ldr 12), 112⟩
def vmProc49256 : Proc Arg := ⟨2, source49256, (.ref 12), 112⟩
theorem checked49256 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native49256 (.ldr 12) =
      (vm calls (.ref 12) source49256 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native49256 (.ldr 12)
    source49256 (.ref 12) rfl rfl
#print axioms checked49256

def native49544 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .sel (.ldr 1) (.wide 1 []) (.wide 0 [])]
def source49544 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .sel (.ref 1) (.imm 1) (.imm 0)]
def machineProc49544 : Proc Load := ⟨1, native49544, (.ldr 2), 32⟩
def vmProc49544 : Proc Arg := ⟨1, source49544, (.ref 2), 32⟩
theorem checked49544 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native49544 (.ldr 2) =
      (vm calls (.ref 2) source49544 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native49544 (.ldr 2)
    source49544 (.ref 2) rfl rfl
#print axioms checked49544

def native49616 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 4) (.ldr 5) (.wide 0 []), .pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 3) (.wide 2 []), .sel (.ldr 7) (.ldr 8) (.wide 0 []), .pair .eq (.ldr 0) (.wide 64 []), .pair .eq (.ldr 0) (.wide 21 []), .pair .eq (.ldr 2) (.wide 0 []), .sel (.ldr 12) (.wide 1 []) (.wide 2 []), .pair .eq (.ldr 0) (.wide 50 []), .sel (.ldr 14) (.wide 3 []) (.wide 2 []), .sel (.ldr 11) (.ldr 13) (.ldr 15), .sel (.ldr 9) (.wide 4 []) (.wide 7 []), .sel (.ldr 6) (.ldr 16) (.ldr 17), .sel (.ldr 10) (.wide 7 []) (.ldr 18)]
def source49616 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 3) (.imm 1), .sel (.ref 4) (.ref 5) (.imm 0), .pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 3) (.imm 2), .sel (.ref 7) (.ref 8) (.imm 0), .pair .eq (.ref 0) (.imm 64), .pair .eq (.ref 0) (.imm 21), .pair .eq (.ref 2) (.imm 0), .sel (.ref 12) (.imm 1) (.imm 2), .pair .eq (.ref 0) (.imm 50), .sel (.ref 14) (.imm 3) (.imm 2), .sel (.ref 11) (.ref 13) (.ref 15), .sel (.ref 9) (.imm 4) (.imm 7), .sel (.ref 6) (.ref 16) (.ref 17), .sel (.ref 10) (.imm 7) (.ref 18)]
def machineProc49616 : Proc Load := ⟨4, native49616, (.ldr 19), 176⟩
def vmProc49616 : Proc Arg := ⟨4, source49616, (.ref 19), 176⟩
theorem checked49616 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native49616 (.ldr 19) =
      (vm calls (.ref 19) source49616 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native49616 (.ldr 19)
    source49616 (.ref 19) rfl rfl
#print axioms checked49616

def native50008 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 7) (.wide 0 [⟨1, 1⟩]), .pair .ge (.ldr 5) (.wide 92 []), .pair .le (.ldr 5) (.wide 512 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 2 []), .pair .eq (.ldr 3) (.wide 128 [⟨2, 128⟩]), .sel (.ldr 13) (.wide 1 []) (.wide 0 []), .sel (.ldr 12) (.ldr 14) (.wide 0 []), .sel (.ldr 11) (.ldr 15) (.wide 0 []), .sel (.ldr 10) (.ldr 16) (.wide 0 []), .sel (.ldr 9) (.ldr 17) (.wide 0 []), .sel (.ldr 8) (.ldr 18) (.wide 0 [])]
def source50008 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 4) (.imm 4294967295), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 6) (.imm 4294967295), .pair .eq (.ref 7) (.imm 65536), .pair .ge (.ref 5) (.imm 92), .pair .le (.ref 5) (.imm 512), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 2), .pair .eq (.ref 3) (.imm 549755814016), .sel (.ref 13) (.imm 1) (.imm 0), .sel (.ref 12) (.ref 14) (.imm 0), .sel (.ref 11) (.ref 15) (.imm 0), .sel (.ref 10) (.ref 16) (.imm 0), .sel (.ref 9) (.ref 17) (.imm 0), .sel (.ref 8) (.ref 18) (.imm 0)]
def machineProc50008 : Proc Load := ⟨4, native50008, (.ldr 19), 176⟩
def vmProc50008 : Proc Arg := ⟨4, source50008, (.ref 19), 176⟩
theorem checked50008 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native50008 (.ldr 19) =
      (vm calls (.ref 19) source50008 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native50008 (.ldr 19)
    source50008 (.ref 19) rfl rfl
#print axioms checked50008

def native50392 : List (Row Load) := [.pair .eq (.ldr 0) (.ldr 1), .pair .eq (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩]), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .eq (.ldr 5) (.wide 13107 []), .sel (.ldr 6) (.wide 3 []) (.wide 0 []), .sel (.ldr 3) (.wide 2 []) (.ldr 7), .sel (.ldr 2) (.wide 1 []) (.ldr 8)]
def source50392 : List (Row Arg) := [.pair .eq (.ref 0) (.ref 1), .pair .eq (.ref 0) (.imm 281474976710655), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 4) (.imm 65535), .pair .eq (.ref 5) (.imm 13107), .sel (.ref 6) (.imm 3) (.imm 0), .sel (.ref 3) (.imm 2) (.ref 7), .sel (.ref 2) (.imm 1) (.ref 8)]
def machineProc50392 : Proc Load := ⟨2, native50392, (.ldr 9), 96⟩
def vmProc50392 : Proc Arg := ⟨2, source50392, (.ref 9), 96⟩
theorem checked50392 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native50392 (.ldr 9) =
      (vm calls (.ref 9) source50392 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native50392 (.ldr 9)
    source50392 (.ref 9) rfl rfl
#print axioms checked50392

def native50596 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 2 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .eq (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 3 []), .pair .bit_and (.ldr 10) (.wide 1 []), .pair .eq (.ldr 11) (.wide 1 []), .sel (.ldr 9) (.ldr 12) (.wide 0 []), .sel (.ldr 6) (.ldr 13) (.wide 0 []), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .eq (.ldr 15) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 4 []), .pair .bit_and (.ldr 17) (.wide 1 []), .pair .eq (.ldr 18) (.wide 1 []), .sel (.ldr 16) (.ldr 19) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 8 []), .pair .bit_and (.ldr 21) (.wide 255 []), .pair .le (.ldr 22) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 16 []), .pair .bit_and (.ldr 24) (.wide 255 []), .pair .le (.ldr 25) (.wide 1 []), .sel (.ldr 23) (.ldr 26) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 28) (.wide 1 []), .pair .eq (.ldr 29) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 31) (.wide 1 []), .pair .eq (.ldr 32) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 5 []), .pair .bit_and (.ldr 34) (.wide 1 []), .pair .eq (.ldr 35) (.wide 1 []), .pair .lt (.ldr 2) (.wide 0 []), .pair .gt (.ldr 2) (.ldr 3), .sel (.ldr 38) (.wide 413 []) (.wide 200 []), .sel (.ldr 37) (.wide 400 []) (.ldr 39), .sel (.ldr 36) (.wide 400 []) (.ldr 40), .sel (.ldr 27) (.ldr 41) (.wide 400 []), .sel (.ldr 20) (.ldr 42) (.wide 400 []), .sel (.ldr 14) (.ldr 43) (.wide 400 []), .sel (.ldr 33) (.wide 505 []) (.ldr 44), .sel (.ldr 30) (.wide 400 []) (.ldr 45)]
def source50596 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 1), .pair .eq (.ref 5) (.imm 1), .pair .ushr (.ref 0) (.imm 2), .pair .bit_and (.ref 7) (.imm 1), .pair .eq (.ref 8) (.imm 1), .pair .ushr (.ref 0) (.imm 3), .pair .bit_and (.ref 10) (.imm 1), .pair .eq (.ref 11) (.imm 1), .sel (.ref 9) (.ref 12) (.imm 0), .sel (.ref 6) (.ref 13) (.imm 0), .pair .bit_and (.ref 1) (.imm 255), .pair .eq (.ref 15) (.imm 1), .pair .ushr (.ref 0) (.imm 4), .pair .bit_and (.ref 17) (.imm 1), .pair .eq (.ref 18) (.imm 1), .sel (.ref 16) (.ref 19) (.imm 0), .pair .ushr (.ref 1) (.imm 8), .pair .bit_and (.ref 21) (.imm 255), .pair .le (.ref 22) (.imm 1), .pair .ushr (.ref 1) (.imm 16), .pair .bit_and (.ref 24) (.imm 255), .pair .le (.ref 25) (.imm 1), .sel (.ref 23) (.ref 26) (.imm 0), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 28) (.imm 1), .pair .eq (.ref 29) (.imm 0), .pair .ushr (.ref 0) (.imm 1), .pair .bit_and (.ref 31) (.imm 1), .pair .eq (.ref 32) (.imm 0), .pair .ushr (.ref 0) (.imm 5), .pair .bit_and (.ref 34) (.imm 1), .pair .eq (.ref 35) (.imm 1), .pair .lt (.ref 2) (.imm 0), .pair .gt (.ref 2) (.ref 3), .sel (.ref 38) (.imm 413) (.imm 200), .sel (.ref 37) (.imm 400) (.ref 39), .sel (.ref 36) (.imm 400) (.ref 40), .sel (.ref 27) (.ref 41) (.imm 400), .sel (.ref 20) (.ref 42) (.imm 400), .sel (.ref 14) (.ref 43) (.imm 400), .sel (.ref 33) (.imm 505) (.ref 44), .sel (.ref 30) (.imm 400) (.ref 45)]
def machineProc50596 : Proc Load := ⟨4, native50596, (.ldr 46), 384⟩
def vmProc50596 : Proc Arg := ⟨4, source50596, (.ref 46), 384⟩
theorem checked50596 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 384 native50596 (.ldr 46) =
      (vm calls (.ref 46) source50596 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 384 native50596 (.ldr 46)
    source50596 (.ref 46) rfl rfl
#print axioms checked50596

def native51468 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .eq (.ldr 0) (.wide 4 []), .sel (.ldr 4) (.wide 3 [⟨1, 50176⟩]) (.wide 0 []), .sel (.ldr 3) (.wide 9 [⟨1, 33792⟩]) (.ldr 5), .sel (.ldr 2) (.wide 8 [⟨1, 33792⟩]) (.ldr 6), .sel (.ldr 1) (.wide 0 [⟨1, 33792⟩]) (.ldr 7)]
def source51468 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 0) (.imm 3), .pair .eq (.ref 0) (.imm 4), .sel (.ref 4) (.imm 3288334339) (.imm 0), .sel (.ref 3) (.imm 2214592521) (.ref 5), .sel (.ref 2) (.imm 2214592520) (.ref 6), .sel (.ref 1) (.imm 2214592512) (.ref 7)]
def machineProc51468 : Proc Load := ⟨1, native51468, (.ldr 8), 80⟩
def vmProc51468 : Proc Arg := ⟨1, source51468, (.ref 8), 80⟩
theorem checked51468 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native51468 (.ldr 8) =
      (vm calls (.ref 8) source51468 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native51468 (.ldr 8)
    source51468 (.ref 8) rfl rfl
#print axioms checked51468

def native51688 : List (Row Load) := [.pair .bit_or (.ldr 0) (.ldr 1), .pair .bit_or (.ldr 2) (.ldr 3), .pair .bit_or (.ldr 4) (.ldr 5), .pair .eq (.ldr 6) (.wide 0 []), .sel (.ldr 7) (.wide 1 []) (.wide 0 [])]
def source51688 : List (Row Arg) := [.pair .bit_or (.ref 0) (.ref 1), .pair .bit_or (.ref 2) (.ref 3), .pair .bit_or (.ref 4) (.ref 5), .pair .eq (.ref 6) (.imm 0), .sel (.ref 7) (.imm 1) (.imm 0)]
def machineProc51688 : Proc Load := ⟨4, native51688, (.ldr 8), 80⟩
def vmProc51688 : Proc Arg := ⟨4, source51688, (.ref 8), 80⟩
theorem checked51688 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native51688 (.ldr 8) =
      (vm calls (.ref 8) source51688 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native51688 (.ldr 8)
    source51688 (.ref 8) rfl rfl
#print axioms checked51688

def native51820 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 17 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 18 []), .pair .bit_and (.ldr 10) (.wide 255 []), .pair .ge (.ldr 5) (.wide 2 []), .pair .le (.ldr 5) (.wide 124 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 13) (.ldr 14) (.wide 0 []), .sel (.ldr 12) (.ldr 15) (.wide 0 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 0 [⟨1, 64⟩]), .sel (.ldr 17) (.ldr 18) (.wide 0 []), .pair .le (.ldr 2) (.ldr 3), .pair .eq (.ldr 9) (.wide 1 []), .pair .lt (.ldr 11) (.wide 255 []), .sel (.ldr 21) (.wide 1 []) (.ldr 22), .sel (.ldr 20) (.ldr 23) (.wide 0 []), .pair .eq (.ldr 9) (.wide 1 []), .sel (.ldr 25) (.wide 200 []) (.wide 201 []), .sel (.ldr 24) (.ldr 26) (.wide 507 []), .sel (.ldr 19) (.ldr 27) (.wide 413 []), .sel (.ldr 16) (.ldr 28) (.wide 400 [])]
def source51820 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 0) (.imm 17), .pair .bit_and (.ref 8) (.imm 1), .pair .ushr (.ref 0) (.imm 18), .pair .bit_and (.ref 10) (.imm 255), .pair .ge (.ref 5) (.imm 2), .pair .le (.ref 5) (.imm 124), .pair .eq (.ref 7) (.imm 1), .sel (.ref 13) (.ref 14) (.imm 0), .sel (.ref 12) (.ref 15) (.imm 0), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 4194304), .sel (.ref 17) (.ref 18) (.imm 0), .pair .le (.ref 2) (.ref 3), .pair .eq (.ref 9) (.imm 1), .pair .lt (.ref 11) (.imm 255), .sel (.ref 21) (.imm 1) (.ref 22), .sel (.ref 20) (.ref 23) (.imm 0), .pair .eq (.ref 9) (.imm 1), .sel (.ref 25) (.imm 200) (.imm 201), .sel (.ref 24) (.ref 26) (.imm 507), .sel (.ref 19) (.ref 27) (.imm 413), .sel (.ref 16) (.ref 28) (.imm 400)]
def machineProc51820 : Proc Load := ⟨4, native51820, (.ldr 29), 256⟩
def vmProc51820 : Proc Arg := ⟨4, source51820, (.ref 29), 256⟩
theorem checked51820 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 256 native51820 (.ldr 29) =
      (vm calls (.ref 29) source51820 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 256 native51820 (.ldr 29)
    source51820 (.ref 29) rfl rfl
#print axioms checked51820

def native52388 : List (Row Load) := [.pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 4) (.wide 1 []), .pair .bit_and (.ldr 4) (.ldr 5), .pair .eq (.ldr 6) (.wide 0 []), .pair .ge (.ldr 4) (.wide 3 []), .pair .le (.ldr 4) (.wide 65535 [⟨1, 255⟩]), .sel (.ldr 8) (.ldr 9) (.wide 0 []), .call 46812 [(.ldr 0)], .call 46812 [(.ldr 2)], .pair .bit_and (.ldr 11) (.ldr 12), .call 39536 [(.ldr 0), (.ldr 0), (.ldr 3)], .call 39536 [(.ldr 2), (.ldr 0), (.ldr 3)], .pair .bit_and (.ldr 14) (.ldr 15), .pair .bit_and (.ldr 13) (.ldr 16), .pair .eq (.ldr 17) (.wide 1 []), .pair .eq (.ldr 0) (.ldr 2), .sel (.ldr 19) (.wide 0 []) (.wide 1 []), .sel (.ldr 18) (.ldr 20) (.wide 0 []), .sel (.ldr 10) (.ldr 21) (.wide 0 []), .sel (.ldr 7) (.ldr 22) (.wide 0 [])]
def source52388 : List (Row Arg) := [.pair .bit_and (.ref 1) (.imm 4294967295), .pair .bit_xor (.ref 3) (.imm 4294967295), .pair .wadd (.ref 4) (.imm 1), .pair .bit_and (.ref 4) (.ref 5), .pair .eq (.ref 6) (.imm 0), .pair .ge (.ref 4) (.imm 3), .pair .le (.ref 4) (.imm 16777215), .sel (.ref 8) (.ref 9) (.imm 0), .call 46812 [(.ref 0)], .call 46812 [(.ref 2)], .pair .bit_and (.ref 11) (.ref 12), .call 39536 [(.ref 0), (.ref 0), (.ref 3)], .call 39536 [(.ref 2), (.ref 0), (.ref 3)], .pair .bit_and (.ref 14) (.ref 15), .pair .bit_and (.ref 13) (.ref 16), .pair .eq (.ref 17) (.imm 1), .pair .eq (.ref 0) (.ref 2), .sel (.ref 19) (.imm 0) (.imm 1), .sel (.ref 18) (.ref 20) (.imm 0), .sel (.ref 10) (.ref 21) (.imm 0), .sel (.ref 7) (.ref 22) (.imm 0)]
def machineProc52388 : Proc Load := ⟨3, native52388, (.ldr 23), 208⟩
def vmProc52388 : Proc Arg := ⟨3, source52388, (.ref 23), 208⟩
theorem checked52388 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native52388 (.ldr 23) =
      (vm calls (.ref 23) source52388 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native52388 (.ldr 23)
    source52388 (.ref 23) rfl rfl
#print axioms checked52388

def native52848 : List (Row Load) := [.pair .eq (.ldr 2) (.wide 43 []), .pair .eq (.ldr 2) (.wide 45 []), .pair .eq (.ldr 2) (.wide 47 []), .pair .eq (.ldr 2) (.wide 61 []), .pair .eq (.ldr 2) (.wide 95 []), .sel (.ldr 7) (.wide 1 []) (.wide 0 []), .sel (.ldr 6) (.wide 1 []) (.ldr 8), .sel (.ldr 5) (.wide 1 []) (.ldr 9), .sel (.ldr 4) (.wide 1 []) (.ldr 10), .sel (.ldr 3) (.wide 1 []) (.ldr 11), .call 57688 [(.ldr 2)], .pair .bit_or (.ldr 13) (.ldr 12), .call 29496 [(.ldr 2), (.wide 48 []), (.wide 57 [])], .call 29496 [(.ldr 2), (.wide 97 []), (.wide 102 [])], .pair .bit_or (.ldr 15) (.ldr 16), .pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 2) (.wide 105 []), .sel (.ldr 19) (.wide 1 []) (.wide 0 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 45 []), .sel (.ldr 22) (.wide 1 []) (.wide 0 []), .sel (.ldr 21) (.ldr 23) (.ldr 17), .sel (.ldr 18) (.ldr 20) (.ldr 24), .pair .eq (.ldr 0) (.wide 1 []), .sel (.ldr 26) (.ldr 14) (.ldr 25)]
def source52848 : List (Row Arg) := [.pair .eq (.ref 2) (.imm 43), .pair .eq (.ref 2) (.imm 45), .pair .eq (.ref 2) (.imm 47), .pair .eq (.ref 2) (.imm 61), .pair .eq (.ref 2) (.imm 95), .sel (.ref 7) (.imm 1) (.imm 0), .sel (.ref 6) (.imm 1) (.ref 8), .sel (.ref 5) (.imm 1) (.ref 9), .sel (.ref 4) (.imm 1) (.ref 10), .sel (.ref 3) (.imm 1) (.ref 11), .call 57688 [(.ref 2)], .pair .bit_or (.ref 13) (.ref 12), .call 29496 [(.ref 2), (.imm 48), (.imm 57)], .call 29496 [(.ref 2), (.imm 97), (.imm 102)], .pair .bit_or (.ref 15) (.ref 16), .pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 2) (.imm 105), .sel (.ref 19) (.imm 1) (.imm 0), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 45), .sel (.ref 22) (.imm 1) (.imm 0), .sel (.ref 21) (.ref 23) (.ref 17), .sel (.ref 18) (.ref 20) (.ref 24), .pair .eq (.ref 0) (.imm 1), .sel (.ref 26) (.ref 14) (.ref 25)]
def machineProc52848 : Proc Load := ⟨3, native52848, (.ldr 27), 240⟩
def vmProc52848 : Proc Arg := ⟨3, source52848, (.ref 27), 240⟩
theorem checked52848 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native52848 (.ldr 27) =
      (vm calls (.ref 27) source52848 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native52848 (.ldr 27)
    source52848 (.ref 27) rfl rfl
#print axioms checked52848

def native53420 : List (Row Load) := [.pair .bit_and (.ldr 1) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .eq (.ldr 5) (.wide 0 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .sel (.ldr 6) (.wide 2 []) (.wide 0 []), .sel (.ldr 8) (.ldr 9) (.wide 0 []), .sel (.ldr 7) (.wide 1 []) (.ldr 10), .sel (.ldr 4) (.ldr 11) (.wide 0 [])]
def source53420 : List (Row Arg) := [.pair .bit_and (.ref 1) (.imm 1), .pair .eq (.ref 3) (.imm 1), .pair .bit_and (.ref 2) (.imm 1), .pair .eq (.ref 5) (.imm 0), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 2), .sel (.ref 6) (.imm 2) (.imm 0), .sel (.ref 8) (.ref 9) (.imm 0), .sel (.ref 7) (.imm 1) (.ref 10), .sel (.ref 4) (.ref 11) (.imm 0)]
def machineProc53420 : Proc Load := ⟨3, native53420, (.ldr 12), 112⟩
def vmProc53420 : Proc Arg := ⟨3, source53420, (.ref 12), 112⟩
theorem checked53420 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native53420 (.ldr 12) =
      (vm calls (.ref 12) source53420 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native53420 (.ldr 12)
    source53420 (.ref 12) rfl rfl
#print axioms checked53420

def native53664 : List (Row Load) := [.pair .wadd (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 2) (.wide 65535 [])]
def source53664 : List (Row Arg) := [.pair .wadd (.ref 0) (.ref 1), .pair .bit_and (.ref 2) (.imm 65535)]
def machineProc53664 : Proc Load := ⟨2, native53664, (.ldr 3), 48⟩
def vmProc53664 : Proc Arg := ⟨2, source53664, (.ref 3), 48⟩
theorem checked53664 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native53664 (.ldr 3) =
      (vm calls (.ref 3) source53664 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native53664 (.ldr 3)
    source53664 (.ref 3) rfl rfl
#print axioms checked53664

def native53728 : List (Row Load) := [.pair .eq (.ldr 2) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 0 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 5) (.ldr 7) (.wide 0 []), .sel (.ldr 4) (.wide 1 []) (.ldr 8), .sel (.ldr 3) (.wide 0 []) (.ldr 9)]
def source53728 : List (Row Arg) := [.pair .eq (.ref 2) (.imm 1), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 0), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 5) (.ref 7) (.imm 0), .sel (.ref 4) (.imm 1) (.ref 8), .sel (.ref 3) (.imm 0) (.ref 9)]
def machineProc53728 : Proc Load := ⟨3, native53728, (.ldr 10), 96⟩
def vmProc53728 : Proc Arg := ⟨3, source53728, (.ref 10), 96⟩
theorem checked53728 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native53728 (.ldr 10) =
      (vm calls (.ref 10) source53728 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native53728 (.ldr 10)
    source53728 (.ref 10) rfl rfl
#print axioms checked53728

def native53940 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 63 []), .pair .ushr (.wide 0 [⟨2, 27898⟩, ⟨3, 1023⟩]) (.ldr 1), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .bit_and (.ldr 0) (.wide 63 []), .pair .ushr (.wide 65534 [⟨1, 51199⟩, ⟨2, 65535⟩, ⟨3, 22527⟩]) (.ldr 4), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .lt (.ldr 0) (.wide 0 []), .pair .lt (.ldr 0) (.wide 64 []), .pair .lt (.ldr 0) (.wide 128 []), .sel (.ldr 9) (.ldr 6) (.wide 0 []), .sel (.ldr 8) (.ldr 3) (.ldr 10), .sel (.ldr 7) (.wide 0 []) (.ldr 11)]
def source53940 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 63), .pair .ushr (.imm 288068722172624896) (.ref 1), .pair .bit_and (.ref 2) (.imm 1), .pair .bit_and (.ref 0) (.imm 63), .pair .ushr (.imm 6341068274398134270) (.ref 4), .pair .bit_and (.ref 5) (.imm 1), .pair .lt (.ref 0) (.imm 0), .pair .lt (.ref 0) (.imm 64), .pair .lt (.ref 0) (.imm 128), .sel (.ref 9) (.ref 6) (.imm 0), .sel (.ref 8) (.ref 3) (.ref 10), .sel (.ref 7) (.imm 0) (.ref 11)]
def machineProc53940 : Proc Load := ⟨1, native53940, (.ldr 12), 112⟩
def vmProc53940 : Proc Arg := ⟨1, source53940, (.ref 12), 112⟩
theorem checked53940 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native53940 (.ldr 12) =
      (vm calls (.ref 12) source53940 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native53940 (.ldr 12)
    source53940 (.ref 12) rfl rfl
#print axioms checked53940

def native54216 : List (Row Load) := [.call 47068 [(.ldr 0), (.ldr 1)], .call 47068 [(.ldr 2), (.ldr 3)], .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 32767 []), .pair .ushr (.ldr 2) (.wide 0 []), .pair .bit_and (.ldr 8) (.wide 32767 []), .pair .wsub (.ldr 9) (.ldr 7), .pair .bit_and (.ldr 10) (.wide 32767 []), .pair .gt (.ldr 11) (.wide 0 []), .pair .lt (.ldr 11) (.wide 16384 []), .sel (.ldr 12) (.ldr 13) (.wide 0 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 5) (.wide 1 []), .sel (.ldr 14) (.wide 2 []) (.wide 1 []), .sel (.ldr 16) (.ldr 17) (.wide 1 []), .pair .eq (.ldr 5) (.wide 1 []), .sel (.ldr 19) (.wide 2 []) (.wide 0 []), .sel (.ldr 15) (.ldr 18) (.ldr 20)]
def source54216 : List (Row Arg) := [.call 47068 [(.ref 0), (.ref 1)], .call 47068 [(.ref 2), (.ref 3)], .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 6) (.imm 32767), .pair .ushr (.ref 2) (.imm 0), .pair .bit_and (.ref 8) (.imm 32767), .pair .wsub (.ref 9) (.ref 7), .pair .bit_and (.ref 10) (.imm 32767), .pair .gt (.ref 11) (.imm 0), .pair .lt (.ref 11) (.imm 16384), .sel (.ref 12) (.ref 13) (.imm 0), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 5) (.imm 1), .sel (.ref 14) (.imm 2) (.imm 1), .sel (.ref 16) (.ref 17) (.imm 1), .pair .eq (.ref 5) (.imm 1), .sel (.ref 19) (.imm 2) (.imm 0), .sel (.ref 15) (.ref 18) (.ref 20)]
def machineProc54216 : Proc Load := ⟨4, native54216, (.ldr 21), 192⟩
def vmProc54216 : Proc Arg := ⟨4, source54216, (.ref 21), 192⟩
theorem checked54216 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native54216 (.ldr 21) =
      (vm calls (.ref 21) source54216 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native54216 (.ldr 21)
    source54216 (.ref 21) rfl rfl
#print axioms checked54216

def native54612 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 31 []), .pair .shl (.ldr 2) (.ldr 3), .pair .wsub (.wide 32 []) (.ldr 3), .pair .bit_and (.ldr 5) (.wide 31 []), .pair .ushr (.ldr 2) (.ldr 6), .pair .bit_or (.ldr 4) (.ldr 7), .pair .bit_and (.ldr 8) (.wide 65535 [⟨1, 65535⟩])]
def source54612 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 31), .pair .shl (.ref 2) (.ref 3), .pair .wsub (.imm 32) (.ref 3), .pair .bit_and (.ref 5) (.imm 31), .pair .ushr (.ref 2) (.ref 6), .pair .bit_or (.ref 4) (.ref 7), .pair .bit_and (.ref 8) (.imm 4294967295)]
def machineProc54612 : Proc Load := ⟨2, native54612, (.ldr 9), 96⟩
def vmProc54612 : Proc Arg := ⟨2, source54612, (.ref 9), 96⟩
theorem checked54612 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native54612 (.ldr 9) =
      (vm calls (.ref 9) source54612 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native54612 (.ldr 9)
    source54612 (.ref 9) rfl rfl
#print axioms checked54612

def native54780 : List (Row Load) := [.pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 7 []), .sel (.ldr 3) (.ldr 4) (.wide 0 []), .pair .ushr (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 5) (.ldr 8) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 10) (.wide 200 []) (.wide 500 []), .sel (.ldr 9) (.ldr 11) (.wide 404 [])]
def source54780 : List (Row Arg) := [.pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 7), .sel (.ref 3) (.ref 4) (.imm 0), .pair .ushr (.ref 0) (.ref 1), .pair .bit_and (.ref 6) (.imm 1), .pair .eq (.ref 7) (.imm 1), .sel (.ref 5) (.ref 8) (.imm 0), .pair .eq (.ref 2) (.imm 1), .sel (.ref 10) (.imm 200) (.imm 500), .sel (.ref 9) (.ref 11) (.imm 404)]
def machineProc54780 : Proc Load := ⟨3, native54780, (.ldr 12), 112⟩
def vmProc54780 : Proc Arg := ⟨3, source54780, (.ref 12), 112⟩
theorem checked54780 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native54780 (.ldr 12) =
      (vm calls (.ref 12) source54780 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native54780 (.ldr 12)
    source54780 (.ref 12) rfl rfl
#print axioms checked54780

def native55024 : List (Row Load) := [.call 31344 [(.ldr 0), (.ldr 1)], .call 31344 [(.ldr 3), (.ldr 2)]]
def source55024 : List (Row Arg) := [.call 31344 [(.ref 0), (.ref 1)], .call 31344 [(.ref 3), (.ref 2)]]
def machineProc55024 : Proc Load := ⟨3, native55024, (.ldr 4), 48⟩
def vmProc55024 : Proc Arg := ⟨3, source55024, (.ref 4), 48⟩
theorem checked55024 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native55024 (.ldr 4) =
      (vm calls (.ref 4) source55024 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native55024 (.ldr 4)
    source55024 (.ref 4) rfl rfl
#print axioms checked55024

def native55100 : List (Row Load) := [.pair .ushr (.ldr 3) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .ushr (.ldr 3) (.wide 1 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .eq (.ldr 8) (.wide 1 []), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 9) (.wide 0 []) (.wide 3 []), .pair .bit_or (.ldr 11) (.wide 2048 []), .sel (.ldr 9) (.wide 0 []) (.wide 3 []), .sel (.ldr 10) (.ldr 12) (.ldr 13), .pair .bit_or (.ldr 0) (.wide 2048 []), .sel (.ldr 10) (.ldr 15) (.ldr 0), .sel (.ldr 10) (.wide 1283 []) (.wide 2 []), .pair .gt (.ldr 2) (.wide 0 []), .pair .bit_or (.ldr 0) (.wide 768 []), .pair .eq (.ldr 0) (.wide 3 []), .sel (.ldr 20) (.wide 256 []) (.wide 1026 []), .sel (.ldr 6) (.ldr 19) (.ldr 21), .pair .eq (.ldr 0) (.wide 3 []), .sel (.ldr 23) (.ldr 14) (.ldr 17), .sel (.ldr 6) (.ldr 16) (.ldr 24), .sel (.ldr 18) (.ldr 22) (.ldr 25)]
def source55100 : List (Row Arg) := [.pair .ushr (.ref 3) (.imm 0), .pair .bit_and (.ref 4) (.imm 1), .pair .eq (.ref 5) (.imm 1), .pair .ushr (.ref 3) (.imm 1), .pair .bit_and (.ref 7) (.imm 1), .pair .eq (.ref 8) (.imm 1), .pair .eq (.ref 1) (.imm 1), .sel (.ref 9) (.imm 0) (.imm 3), .pair .bit_or (.ref 11) (.imm 2048), .sel (.ref 9) (.imm 0) (.imm 3), .sel (.ref 10) (.ref 12) (.ref 13), .pair .bit_or (.ref 0) (.imm 2048), .sel (.ref 10) (.ref 15) (.ref 0), .sel (.ref 10) (.imm 1283) (.imm 2), .pair .gt (.ref 2) (.imm 0), .pair .bit_or (.ref 0) (.imm 768), .pair .eq (.ref 0) (.imm 3), .sel (.ref 20) (.imm 256) (.imm 1026), .sel (.ref 6) (.ref 19) (.ref 21), .pair .eq (.ref 0) (.imm 3), .sel (.ref 23) (.ref 14) (.ref 17), .sel (.ref 6) (.ref 16) (.ref 24), .sel (.ref 18) (.ref 22) (.ref 25)]
def machineProc55100 : Proc Load := ⟨4, native55100, (.ldr 26), 224⟩
def vmProc55100 : Proc Arg := ⟨4, source55100, (.ref 26), 224⟩
theorem checked55100 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native55100 (.ldr 26) =
      (vm calls (.ref 26) source55100 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native55100 (.ldr 26)
    source55100 (.ref 26) rfl rfl
#print axioms checked55100

def native55612 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .bit_or (.ldr 1) (.ldr 2), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 6) (.wide 1 []), .pair .eq (.ldr 7) (.wide 0 []), .pair .gt (.ldr 3) (.wide 0 []), .sel (.ldr 11) (.wide 1 []) (.wide 0 []), .sel (.ldr 10) (.ldr 12) (.wide 0 []), .sel (.ldr 9) (.ldr 13) (.wide 0 []), .sel (.ldr 8) (.ldr 14) (.wide 0 [])]
def source55612 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 1), .pair .ushr (.ref 0) (.imm 1), .pair .bit_and (.ref 5) (.imm 1), .pair .bit_or (.ref 1) (.ref 2), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 6) (.imm 1), .pair .eq (.ref 7) (.imm 0), .pair .gt (.ref 3) (.imm 0), .sel (.ref 11) (.imm 1) (.imm 0), .sel (.ref 10) (.ref 12) (.imm 0), .sel (.ref 9) (.ref 13) (.imm 0), .sel (.ref 8) (.ref 14) (.imm 0)]
def machineProc55612 : Proc Load := ⟨4, native55612, (.ldr 15), 144⟩
def vmProc55612 : Proc Arg := ⟨4, source55612, (.ref 15), 144⟩
theorem checked55612 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native55612 (.ldr 15) =
      (vm calls (.ref 15) source55612 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native55612 (.ldr 15)
    source55612 (.ref 15) rfl rfl
#print axioms checked55612

def native55892 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 9 []), .pair .lt (.ldr 0) (.wide 32 []), .pair .eq (.ldr 0) (.wide 127 []), .pair .lt (.ldr 0) (.wide 256 []), .sel (.ldr 4) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.wide 0 []) (.ldr 5), .sel (.ldr 2) (.wide 0 []) (.ldr 6), .sel (.ldr 1) (.wide 1 []) (.ldr 7)]
def source55892 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 9), .pair .lt (.ref 0) (.imm 32), .pair .eq (.ref 0) (.imm 127), .pair .lt (.ref 0) (.imm 256), .sel (.ref 4) (.imm 1) (.imm 0), .sel (.ref 3) (.imm 0) (.ref 5), .sel (.ref 2) (.imm 0) (.ref 6), .sel (.ref 1) (.imm 1) (.ref 7)]
def machineProc55892 : Proc Load := ⟨1, native55892, (.ldr 8), 80⟩
def vmProc55892 : Proc Arg := ⟨1, source55892, (.ref 8), 80⟩
theorem checked55892 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native55892 (.ldr 8) =
      (vm calls (.ref 8) source55892 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native55892 (.ldr 8)
    source55892 (.ref 8) rfl rfl
#print axioms checked55892

def native56096 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 0 []), .pair .ge (.ldr 0) (.wide 0 [⟨2, 1⟩]), .sel (.ldr 2) (.wide 1 []) (.wide 0 []), .sel (.ldr 1) (.wide 2 []) (.ldr 3)]
def source56096 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 0), .pair .ge (.ref 0) (.imm 4294967296), .sel (.ref 2) (.imm 1) (.imm 0), .sel (.ref 1) (.imm 2) (.ref 3)]
def machineProc56096 : Proc Load := ⟨1, native56096, (.ldr 4), 48⟩
def vmProc56096 : Proc Arg := ⟨1, source56096, (.ref 4), 48⟩
theorem checked56096 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native56096 (.ldr 4) =
      (vm calls (.ref 4) source56096 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native56096 (.ldr 4)
    source56096 (.ref 4) rfl rfl
#print axioms checked56096

def native56216 : List (Row Load) := [.pair .wadd (.ldr 0) (.wide 1 []), .pair .le (.ldr 3) (.ldr 1), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 5) (.wide 2 []) (.wide 3 []), .sel (.ldr 4) (.wide 1 []) (.ldr 6)]
def source56216 : List (Row Arg) := [.pair .wadd (.ref 0) (.imm 1), .pair .le (.ref 3) (.ref 1), .pair .eq (.ref 2) (.imm 1), .sel (.ref 5) (.imm 2) (.imm 3), .sel (.ref 4) (.imm 1) (.ref 6)]
def machineProc56216 : Proc Load := ⟨3, native56216, (.ldr 7), 80⟩
def vmProc56216 : Proc Arg := ⟨3, source56216, (.ref 7), 80⟩
theorem checked56216 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native56216 (.ldr 7) =
      (vm calls (.ref 7) source56216 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native56216 (.ldr 7)
    source56216 (.ref 7) rfl rfl
#print axioms checked56216

def native56356 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 56 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 40 []), .pair .bit_and (.ldr 6) (.wide 65535 []), .pair .bit_xor (.ldr 1) (.ldr 2), .pair .eq (.ldr 5) (.wide 1 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .eq (.ldr 7) (.ldr 10), .pair .eq (.ldr 8) (.wide 0 []), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 11) (.ldr 13) (.wide 0 []), .sel (.ldr 9) (.ldr 14) (.wide 0 [])]
def source56356 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 56), .pair .bit_and (.ref 4) (.imm 1), .pair .ushr (.ref 0) (.imm 40), .pair .bit_and (.ref 6) (.imm 65535), .pair .bit_xor (.ref 1) (.ref 2), .pair .eq (.ref 5) (.imm 1), .pair .bit_and (.ref 3) (.imm 65535), .pair .eq (.ref 7) (.ref 10), .pair .eq (.ref 8) (.imm 0), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 11) (.ref 13) (.imm 0), .sel (.ref 9) (.ref 14) (.imm 0)]
def machineProc56356 : Proc Load := ⟨4, native56356, (.ldr 15), 144⟩
def vmProc56356 : Proc Arg := ⟨4, source56356, (.ref 15), 144⟩
theorem checked56356 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native56356 (.ldr 15) =
      (vm calls (.ref 15) source56356 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native56356 (.ldr 15)
    source56356 (.ref 15) rfl rfl
#print axioms checked56356

def native56624 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 3) (.wide 1 []) (.wide 0 []), .sel (.ldr 2) (.ldr 4) (.wide 0 [])]
def source56624 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 1), .sel (.ref 3) (.imm 1) (.imm 0), .sel (.ref 2) (.ref 4) (.imm 0)]
def machineProc56624 : Proc Load := ⟨2, native56624, (.ldr 5), 64⟩
def vmProc56624 : Proc Arg := ⟨2, source56624, (.ref 5), 64⟩
theorem checked56624 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native56624 (.ldr 5) =
      (vm calls (.ref 5) source56624 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native56624 (.ldr 5)
    source56624 (.ref 5) rfl rfl
#print axioms checked56624

def native56744 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 1 []), .pair .gt (.ldr 0) (.wide 6 []), .sel (.ldr 2) (.wide 0 []) (.ldr 0), .sel (.ldr 1) (.wide 0 []) (.ldr 3)]
def source56744 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 1), .pair .gt (.ref 0) (.imm 6), .sel (.ref 2) (.imm 0) (.ref 0), .sel (.ref 1) (.imm 0) (.ref 3)]
def machineProc56744 : Proc Load := ⟨1, native56744, (.ldr 4), 48⟩
def vmProc56744 : Proc Arg := ⟨1, source56744, (.ref 4), 48⟩
theorem checked56744 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native56744 (.ldr 4) =
      (vm calls (.ref 4) source56744 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native56744 (.ldr 4)
    source56744 (.ref 4) rfl rfl
#print axioms checked56744

def native56860 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 8) (.wide 65535 []), .pair .ushr (.ldr 1) (.wide 32 []), .pair .ushr (.ldr 2) (.wide 32 []), .pair .bit_and (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 7) (.wide 22 []), .call 20428 [(.ldr 1), (.ldr 2)], .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 15) (.wide 65535 []), .call 29924 [(.ldr 10), (.ldr 12), (.ldr 11), (.ldr 16)], .pair .bit_and (.ldr 7) (.wide 1 []), .pair .shl (.ldr 18) (.wide 8 []), .pair .bit_or (.ldr 5) (.ldr 19), .pair .shl (.ldr 9) (.wide 16 []), .pair .bit_or (.ldr 20) (.ldr 21), .pair .ushr (.ldr 3) (.wide 32 []), .pair .bit_and (.ldr 23) (.wide 1 []), .call 43320 [(.ldr 10), (.ldr 11)], .pair .shl (.ldr 25) (.wide 1 []), .pair .bit_or (.ldr 24) (.ldr 26), .pair .ushr (.ldr 7) (.wide 2 []), .pair .bit_and (.ldr 28) (.wide 1 []), .pair .eq (.ldr 29) (.wide 1 []), .pair .bit_and (.ldr 7) (.wide 23 []), .pair .eq (.ldr 31) (.wide 2 []), .sel (.ldr 32) (.wide 513 [⟨1, 1⟩]) (.wide 256 []), .sel (.ldr 30) (.wide 0 []) (.ldr 33), .pair .eq (.ldr 13) (.wide 16 []), .call 38928 [(.ldr 22), (.ldr 14), (.ldr 17), (.ldr 27)], .pair .wadd (.ldr 1) (.wide 1 []), .call 43320 [(.ldr 37), (.ldr 2)], .call 10476 [(.ldr 5), (.ldr 7), (.ldr 14), (.ldr 38)], .sel (.ldr 35) (.ldr 36) (.ldr 39), .pair .eq (.ldr 5) (.wide 0 []), .call 4572 [(.ldr 22), (.ldr 13), (.ldr 14), (.ldr 17)], .pair .shl (.ldr 42) (.wide 16 []), .pair .bit_or (.ldr 40) (.ldr 43), .sel (.ldr 41) (.ldr 34) (.ldr 44)]
def source56860 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 6) (.imm 255), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 8) (.imm 65535), .pair .ushr (.ref 1) (.imm 32), .pair .ushr (.ref 2) (.imm 32), .pair .bit_and (.ref 3) (.imm 4294967295), .pair .bit_and (.ref 7) (.imm 22), .call 20428 [(.ref 1), (.ref 2)], .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 15) (.imm 65535), .call 29924 [(.ref 10), (.ref 12), (.ref 11), (.ref 16)], .pair .bit_and (.ref 7) (.imm 1), .pair .shl (.ref 18) (.imm 8), .pair .bit_or (.ref 5) (.ref 19), .pair .shl (.ref 9) (.imm 16), .pair .bit_or (.ref 20) (.ref 21), .pair .ushr (.ref 3) (.imm 32), .pair .bit_and (.ref 23) (.imm 1), .call 43320 [(.ref 10), (.ref 11)], .pair .shl (.ref 25) (.imm 1), .pair .bit_or (.ref 24) (.ref 26), .pair .ushr (.ref 7) (.imm 2), .pair .bit_and (.ref 28) (.imm 1), .pair .eq (.ref 29) (.imm 1), .pair .bit_and (.ref 7) (.imm 23), .pair .eq (.ref 31) (.imm 2), .sel (.ref 32) (.imm 66049) (.imm 256), .sel (.ref 30) (.imm 0) (.ref 33), .pair .eq (.ref 13) (.imm 16), .call 38928 [(.ref 22), (.ref 14), (.ref 17), (.ref 27)], .pair .wadd (.ref 1) (.imm 1), .call 43320 [(.ref 37), (.ref 2)], .call 10476 [(.ref 5), (.ref 7), (.ref 14), (.ref 38)], .sel (.ref 35) (.ref 36) (.ref 39), .pair .eq (.ref 5) (.imm 0), .call 4572 [(.ref 22), (.ref 13), (.ref 14), (.ref 17)], .pair .shl (.ref 42) (.imm 16), .pair .bit_or (.ref 40) (.ref 43), .sel (.ref 41) (.ref 34) (.ref 44)]
def machineProc56860 : Proc Load := ⟨4, native56860, (.ldr 45), 384⟩
def vmProc56860 : Proc Arg := ⟨4, source56860, (.ref 45), 384⟩
theorem checked56860 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 384 native56860 (.ldr 45) =
      (vm calls (.ref 45) source56860 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 384 native56860 (.ldr 45)
    source56860 (.ref 45) rfl rfl
#print axioms checked56860

def native57688 : List (Row Load) := [.call 40160 [(.ldr 0)], .call 29496 [(.ldr 1), (.wide 97 []), (.wide 122 [])], .call 29496 [(.ldr 1), (.wide 48 []), (.wide 57 [])], .pair .bit_or (.ldr 2) (.ldr 3)]
def source57688 : List (Row Arg) := [.call 40160 [(.ref 0)], .call 29496 [(.ref 1), (.imm 97), (.imm 122)], .call 29496 [(.ref 1), (.imm 48), (.imm 57)], .pair .bit_or (.ref 2) (.ref 3)]
def machineProc57688 : Proc Load := ⟨1, native57688, (.ldr 4), 48⟩
def vmProc57688 : Proc Arg := ⟨1, source57688, (.ref 4), 48⟩
theorem checked57688 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native57688 (.ldr 4) =
      (vm calls (.ref 4) source57688 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native57688 (.ldr 4)
    source57688 (.ref 4) rfl rfl
#print axioms checked57688

def native57796 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 4) (.wide 16 []) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 6) (.wide 32 []) (.wide 0 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 8) (.wide 128 []) (.wide 0 []), .pair .bit_or (.wide 15 []) (.ldr 5), .pair .bit_or (.ldr 7) (.ldr 9), .pair .bit_or (.ldr 10) (.ldr 11), .pair .eq (.ldr 0) (.wide 200 []), .pair .bit_or (.ldr 12) (.wide 64 []), .pair .eq (.ldr 0) (.wide 201 []), .pair .bit_or (.ldr 12) (.wide 96 []), .pair .eq (.ldr 0) (.wide 204 []), .pair .bit_or (.ldr 12) (.wide 96 []), .pair .eq (.ldr 0) (.wide 301 []), .pair .eq (.ldr 0) (.wide 304 []), .pair .bit_or (.ldr 12) (.wide 96 []), .sel (.ldr 20) (.ldr 12) (.ldr 21), .sel (.ldr 19) (.ldr 12) (.ldr 22), .sel (.ldr 17) (.ldr 18) (.ldr 23), .sel (.ldr 15) (.ldr 16) (.ldr 24), .sel (.ldr 13) (.ldr 14) (.ldr 25)]
def source57796 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 1), .sel (.ref 4) (.imm 16) (.imm 0), .pair .eq (.ref 2) (.imm 1), .sel (.ref 6) (.imm 32) (.imm 0), .pair .eq (.ref 3) (.imm 1), .sel (.ref 8) (.imm 128) (.imm 0), .pair .bit_or (.imm 15) (.ref 5), .pair .bit_or (.ref 7) (.ref 9), .pair .bit_or (.ref 10) (.ref 11), .pair .eq (.ref 0) (.imm 200), .pair .bit_or (.ref 12) (.imm 64), .pair .eq (.ref 0) (.imm 201), .pair .bit_or (.ref 12) (.imm 96), .pair .eq (.ref 0) (.imm 204), .pair .bit_or (.ref 12) (.imm 96), .pair .eq (.ref 0) (.imm 301), .pair .eq (.ref 0) (.imm 304), .pair .bit_or (.ref 12) (.imm 96), .sel (.ref 20) (.ref 12) (.ref 21), .sel (.ref 19) (.ref 12) (.ref 22), .sel (.ref 17) (.ref 18) (.ref 23), .sel (.ref 15) (.ref 16) (.ref 24), .sel (.ref 13) (.ref 14) (.ref 25)]
def machineProc57796 : Proc Load := ⟨4, native57796, (.ldr 26), 224⟩
def vmProc57796 : Proc Arg := ⟨4, source57796, (.ref 26), 224⟩
theorem checked57796 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native57796 (.ldr 26) =
      (vm calls (.ref 26) source57796 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native57796 (.ldr 26)
    source57796 (.ref 26) rfl rfl
#print axioms checked57796

def native58300 : List (Row Load) := [.pair .wadd (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 2) (.wide 0 []), .sel (.ldr 3) (.wide 1 []) (.ldr 2)]
def source58300 : List (Row Arg) := [.pair .wadd (.ref 0) (.imm 1), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .eq (.ref 2) (.imm 0), .sel (.ref 3) (.imm 1) (.ref 2)]
def machineProc58300 : Proc Load := ⟨1, native58300, (.ldr 4), 48⟩
def vmProc58300 : Proc Arg := ⟨1, source58300, (.ref 4), 48⟩
theorem checked58300 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native58300 (.ldr 4) =
      (vm calls (.ref 4) source58300 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native58300 (.ldr 4)
    source58300 (.ref 4) rfl rfl
#print axioms checked58300

def native58408 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .gt (.ldr 3) (.wide 0 []), .pair .shl (.ldr 3) (.wide 3 []), .pair .ge (.ldr 2) (.ldr 7), .sel (.ldr 6) (.ldr 8) (.wide 0 []), .sel (.ldr 9) (.wide 3 []) (.wide 4 []), .pair .eq (.ldr 5) (.wide 0 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .eq (.ldr 5) (.wide 3 []), .pair .eq (.ldr 1) (.wide 0 []), .sel (.ldr 14) (.wide 2 []) (.ldr 10), .sel (.ldr 13) (.ldr 15) (.ldr 10), .sel (.ldr 12) (.wide 1 []) (.ldr 16), .sel (.ldr 11) (.wide 0 []) (.ldr 17), .pair .ushr (.ldr 0) (.wide 9 []), .pair .bit_and (.ldr 19) (.wide 1 []), .pair .eq (.ldr 20) (.wide 0 []), .pair .eq (.ldr 5) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 23) (.wide 1 []), .pair .eq (.ldr 24) (.wide 1 []), .sel (.ldr 25) (.ldr 18) (.wide 4 []), .sel (.ldr 22) (.wide 4 []) (.ldr 26), .sel (.ldr 21) (.ldr 18) (.ldr 27)]
def source58408 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .gt (.ref 3) (.imm 0), .pair .shl (.ref 3) (.imm 3), .pair .ge (.ref 2) (.ref 7), .sel (.ref 6) (.ref 8) (.imm 0), .sel (.ref 9) (.imm 3) (.imm 4), .pair .eq (.ref 5) (.imm 0), .pair .eq (.ref 5) (.imm 1), .pair .eq (.ref 5) (.imm 3), .pair .eq (.ref 1) (.imm 0), .sel (.ref 14) (.imm 2) (.ref 10), .sel (.ref 13) (.ref 15) (.ref 10), .sel (.ref 12) (.imm 1) (.ref 16), .sel (.ref 11) (.imm 0) (.ref 17), .pair .ushr (.ref 0) (.imm 9), .pair .bit_and (.ref 19) (.imm 1), .pair .eq (.ref 20) (.imm 0), .pair .eq (.ref 5) (.imm 0), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 23) (.imm 1), .pair .eq (.ref 24) (.imm 1), .sel (.ref 25) (.ref 18) (.imm 4), .sel (.ref 22) (.imm 4) (.ref 26), .sel (.ref 21) (.ref 18) (.ref 27)]
def machineProc58408 : Proc Load := ⟨4, native58408, (.ldr 28), 240⟩
def vmProc58408 : Proc Arg := ⟨4, source58408, (.ref 28), 240⟩
theorem checked58408 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native58408 (.ldr 28) =
      (vm calls (.ref 28) source58408 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native58408 (.ldr 28)
    source58408 (.ref 28) rfl rfl
#print axioms checked58408

def native58956 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 31 []), .pair .ushr (.ldr 2) (.ldr 3), .pair .wsub (.wide 32 []) (.ldr 3), .pair .bit_and (.ldr 5) (.wide 31 []), .pair .shl (.ldr 2) (.ldr 6), .pair .bit_or (.ldr 4) (.ldr 7), .pair .bit_and (.ldr 8) (.wide 65535 [⟨1, 65535⟩])]
def source58956 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 31), .pair .ushr (.ref 2) (.ref 3), .pair .wsub (.imm 32) (.ref 3), .pair .bit_and (.ref 5) (.imm 31), .pair .shl (.ref 2) (.ref 6), .pair .bit_or (.ref 4) (.ref 7), .pair .bit_and (.ref 8) (.imm 4294967295)]
def machineProc58956 : Proc Load := ⟨2, native58956, (.ldr 9), 96⟩
def vmProc58956 : Proc Arg := ⟨2, source58956, (.ref 9), 96⟩
theorem checked58956 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native58956 (.ldr 9) =
      (vm calls (.ref 9) source58956 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native58956 (.ldr 9)
    source58956 (.ref 9) rfl rfl
#print axioms checked58956

def native59124 : List (Row Load) := [.pair .wadd (.ldr 0) (.wide 4096 []), .pair .gt (.ldr 2) (.ldr 1), .sel (.ldr 3) (.ldr 2) (.ldr 1)]
def source59124 : List (Row Arg) := [.pair .wadd (.ref 0) (.imm 4096), .pair .gt (.ref 2) (.ref 1), .sel (.ref 3) (.ref 2) (.ref 1)]
def machineProc59124 : Proc Load := ⟨2, native59124, (.ldr 4), 48⟩
def vmProc59124 : Proc Arg := ⟨2, source59124, (.ref 4), 48⟩
theorem checked59124 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native59124 (.ldr 4) =
      (vm calls (.ref 4) source59124 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native59124 (.ldr 4)
    source59124 (.ref 4) rfl rfl
#print axioms checked59124

def native59216 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65280⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 5) (.wide 255 []), .pair .shl (.ldr 7) (.wide 16 []), .pair .bit_or (.ldr 6) (.ldr 8), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .bit_and (.ldr 9) (.wide 65535 [⟨1, 65279⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 10) (.wide 1 []), .pair .shl (.ldr 12) (.wide 24 []), .pair .bit_or (.ldr 11) (.ldr 13), .pair .bit_and (.ldr 3) (.wide 255 []), .pair .bit_and (.ldr 14) (.wide 65535 [⟨1, 511⟩, ⟨2, 65534⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 15) (.wide 255 []), .pair .shl (.ldr 17) (.wide 25 []), .pair .bit_or (.ldr 16) (.ldr 18)]
def source59216 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .bit_and (.ref 1) (.imm 255), .pair .bit_and (.ref 4) (.imm 18446744073692839935), .pair .bit_and (.ref 5) (.imm 255), .pair .shl (.ref 7) (.imm 16), .pair .bit_or (.ref 6) (.ref 8), .pair .bit_and (.ref 2) (.imm 1), .pair .bit_and (.ref 9) (.imm 18446744073692774399), .pair .bit_and (.ref 10) (.imm 1), .pair .shl (.ref 12) (.imm 24), .pair .bit_or (.ref 11) (.ref 13), .pair .bit_and (.ref 3) (.imm 255), .pair .bit_and (.ref 14) (.imm 18446744065153171455), .pair .bit_and (.ref 15) (.imm 255), .pair .shl (.ref 17) (.imm 25), .pair .bit_or (.ref 16) (.ref 18)]
def machineProc59216 : Proc Load := ⟨4, native59216, (.ldr 19), 176⟩
def vmProc59216 : Proc Arg := ⟨4, source59216, (.ref 19), 176⟩
theorem checked59216 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native59216 (.ldr 19) =
      (vm calls (.ref 19) source59216 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native59216 (.ldr 19)
    source59216 (.ref 19) rfl rfl
#print axioms checked59216

def native59548 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 15 []), .pair .ge (.ldr 2) (.wide 2 []), .pair .le (.ldr 2) (.wide 124 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.ldr 10) (.wide 0 []), .sel (.ldr 7) (.ldr 11) (.wide 0 []), .sel (.ldr 6) (.ldr 12) (.wide 0 []), .sel (.ldr 5) (.ldr 13) (.wide 0 []), .sel (.ldr 4) (.ldr 14) (.wide 0 [])]
def source59548 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 15), .pair .ge (.ref 2) (.imm 2), .pair .le (.ref 2) (.imm 124), .pair .eq (.ref 3) (.imm 1), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.ref 10) (.imm 0), .sel (.ref 7) (.ref 11) (.imm 0), .sel (.ref 6) (.ref 12) (.imm 0), .sel (.ref 5) (.ref 13) (.imm 0), .sel (.ref 4) (.ref 14) (.imm 0)]
def machineProc59548 : Proc Load := ⟨4, native59548, (.ldr 15), 144⟩
def vmProc59548 : Proc Arg := ⟨4, source59548, (.ref 15), 144⟩
theorem checked59548 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native59548 (.ldr 15) =
      (vm calls (.ref 15) source59548 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native59548 (.ldr 15)
    source59548 (.ref 15) rfl rfl
#print axioms checked59548

def native59852 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 3) (.wide 1 []), .pair .bit_and (.ldr 3) (.ldr 4), .pair .eq (.ldr 5) (.wide 0 []), .pair .ushr (.ldr 2) (.wide 24 []), .pair .bit_and (.ldr 7) (.wide 255 []), .pair .eq (.ldr 8) (.wide 255 []), .pair .eq (.ldr 2) (.wide 0 []), .sel (.ldr 6) (.ldr 9) (.wide 0 []), .sel (.ldr 10) (.wide 1 []) (.ldr 11), .pair .lt (.ldr 1) (.wide 16 []), .pair .gt (.ldr 1) (.wide 65535 []), .sel (.ldr 14) (.wide 0 []) (.wide 1 []), .sel (.ldr 13) (.wide 0 []) (.ldr 15), .sel (.ldr 16) (.wide 1 []) (.wide 0 []), .sel (.ldr 12) (.ldr 17) (.wide 0 [])]
def source59852 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_xor (.ref 2) (.imm 4294967295), .pair .wadd (.ref 3) (.imm 1), .pair .bit_and (.ref 3) (.ref 4), .pair .eq (.ref 5) (.imm 0), .pair .ushr (.ref 2) (.imm 24), .pair .bit_and (.ref 7) (.imm 255), .pair .eq (.ref 8) (.imm 255), .pair .eq (.ref 2) (.imm 0), .sel (.ref 6) (.ref 9) (.imm 0), .sel (.ref 10) (.imm 1) (.ref 11), .pair .lt (.ref 1) (.imm 16), .pair .gt (.ref 1) (.imm 65535), .sel (.ref 14) (.imm 0) (.imm 1), .sel (.ref 13) (.imm 0) (.ref 15), .sel (.ref 16) (.imm 1) (.imm 0), .sel (.ref 12) (.ref 17) (.imm 0)]
def machineProc59852 : Proc Load := ⟨2, native59852, (.ldr 18), 160⟩
def vmProc59852 : Proc Arg := ⟨2, source59852, (.ref 18), 160⟩
theorem checked59852 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native59852 (.ldr 18) =
      (vm calls (.ref 18) source59852 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native59852 (.ldr 18)
    source59852 (.ref 18) rfl rfl
#print axioms checked59852

def native60232 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .ushr (.ldr 2) (.wide 1 []), .pair .ge (.ldr 1) (.ldr 4), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 3) (.wide 1 []) (.ldr 6)]
def source60232 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .ushr (.ref 2) (.imm 1), .pair .ge (.ref 1) (.ref 4), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 3) (.imm 1) (.ref 6)]
def machineProc60232 : Proc Load := ⟨3, native60232, (.ldr 7), 80⟩
def vmProc60232 : Proc Arg := ⟨3, source60232, (.ref 7), 80⟩
theorem checked60232 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native60232 (.ldr 7) =
      (vm calls (.ref 7) source60232 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native60232 (.ldr 7)
    source60232 (.ref 7) rfl rfl
#print axioms checked60232

def native60372 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 4) (.wide 7 []), .pair .eq (.ldr 5) (.wide 6 []), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 32 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 2) (.wide 32 []), .pair .gt (.ldr 9) (.wide 0 []), .pair .eq (.ldr 7) (.ldr 9), .pair .ne (.ldr 8) (.ldr 9), .sel (.ldr 12) (.ldr 13) (.wide 0 []), .sel (.ldr 11) (.ldr 14) (.wide 0 []), .pair .gt (.ldr 10) (.wide 0 []), .pair .eq (.ldr 8) (.ldr 10), .sel (.ldr 16) (.ldr 17) (.wide 0 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 3) (.wide 2 []), .sel (.ldr 6) (.wide 2 []) (.wide 0 []), .sel (.ldr 18) (.ldr 21) (.wide 0 []), .sel (.ldr 20) (.ldr 22) (.wide 0 []), .sel (.ldr 19) (.wide 1 []) (.ldr 23), .sel (.ldr 15) (.ldr 24) (.wide 0 [])]
def source60372 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 4) (.imm 7), .pair .eq (.ref 5) (.imm 6), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 32), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .ushr (.ref 2) (.imm 32), .pair .gt (.ref 9) (.imm 0), .pair .eq (.ref 7) (.ref 9), .pair .ne (.ref 8) (.ref 9), .sel (.ref 12) (.ref 13) (.imm 0), .sel (.ref 11) (.ref 14) (.imm 0), .pair .gt (.ref 10) (.imm 0), .pair .eq (.ref 8) (.ref 10), .sel (.ref 16) (.ref 17) (.imm 0), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 3) (.imm 2), .sel (.ref 6) (.imm 2) (.imm 0), .sel (.ref 18) (.ref 21) (.imm 0), .sel (.ref 20) (.ref 22) (.imm 0), .sel (.ref 19) (.imm 1) (.ref 23), .sel (.ref 15) (.ref 24) (.imm 0)]
def machineProc60372 : Proc Load := ⟨3, native60372, (.ldr 25), 224⟩
def vmProc60372 : Proc Arg := ⟨3, source60372, (.ref 25), 224⟩
theorem checked60372 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native60372 (.ldr 25) =
      (vm calls (.ref 25) source60372 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native60372 (.ldr 25)
    source60372 (.ref 25) rfl rfl
#print axioms checked60372

def native60880 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .le (.ldr 1) (.wide 12284 []), .sel (.ldr 4) (.wide 1 []) (.wide 303 []), .sel (.ldr 3) (.ldr 5) (.wide 266 []), .pair .eq (.ldr 0) (.wide 20 []), .pair .eq (.ldr 1) (.wide 32 []), .sel (.ldr 8) (.wide 2 []) (.wide 306 []), .sel (.ldr 7) (.ldr 9) (.wide 266 []), .pair .eq (.ldr 0) (.wide 24 []), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 12) (.wide 3 []) (.wide 306 []), .sel (.ldr 11) (.ldr 13) (.wide 266 []), .pair .eq (.ldr 2) (.wide 0 []), .pair .eq (.ldr 2) (.wide 4 []), .pair .eq (.ldr 2) (.wide 1 []), .pair .eq (.ldr 2) (.wide 2 []), .sel (.ldr 18) (.ldr 14) (.wide 266 []), .sel (.ldr 17) (.ldr 10) (.ldr 19), .sel (.ldr 16) (.ldr 6) (.ldr 20), .sel (.ldr 15) (.ldr 6) (.ldr 21)]
def source60880 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .le (.ref 1) (.imm 12284), .sel (.ref 4) (.imm 1) (.imm 303), .sel (.ref 3) (.ref 5) (.imm 266), .pair .eq (.ref 0) (.imm 20), .pair .eq (.ref 1) (.imm 32), .sel (.ref 8) (.imm 2) (.imm 306), .sel (.ref 7) (.ref 9) (.imm 266), .pair .eq (.ref 0) (.imm 24), .pair .eq (.ref 1) (.imm 1), .sel (.ref 12) (.imm 3) (.imm 306), .sel (.ref 11) (.ref 13) (.imm 266), .pair .eq (.ref 2) (.imm 0), .pair .eq (.ref 2) (.imm 4), .pair .eq (.ref 2) (.imm 1), .pair .eq (.ref 2) (.imm 2), .sel (.ref 18) (.ref 14) (.imm 266), .sel (.ref 17) (.ref 10) (.ref 19), .sel (.ref 16) (.ref 6) (.ref 20), .sel (.ref 15) (.ref 6) (.ref 21)]
def machineProc60880 : Proc Load := ⟨3, native60880, (.ldr 22), 192⟩
def vmProc60880 : Proc Arg := ⟨3, source60880, (.ref 22), 192⟩
theorem checked60880 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native60880 (.ldr 22) =
      (vm calls (.ref 22) source60880 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native60880 (.ldr 22)
    source60880 (.ref 22) rfl rfl
#print axioms checked60880

def native61356 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 1) (.wide 65535 []), .pair .wadd (.ldr 2) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 48 []), .pair .bit_and (.ldr 4) (.wide 15 []), .pair .eq (.ldr 5) (.wide 0 []), .pair .lt (.ldr 3) (.wide 2 []), .pair .lt (.ldr 3) (.wide 16 []), .sel (.ldr 8) (.ldr 3) (.wide 16 []), .sel (.ldr 7) (.wide 0 []) (.ldr 9), .sel (.ldr 6) (.ldr 10) (.wide 0 [])]
def source61356 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 1) (.imm 65535), .pair .wadd (.ref 2) (.imm 1), .pair .ushr (.ref 0) (.imm 48), .pair .bit_and (.ref 4) (.imm 15), .pair .eq (.ref 5) (.imm 0), .pair .lt (.ref 3) (.imm 2), .pair .lt (.ref 3) (.imm 16), .sel (.ref 8) (.ref 3) (.imm 16), .sel (.ref 7) (.imm 0) (.ref 9), .sel (.ref 6) (.ref 10) (.imm 0)]
def machineProc61356 : Proc Load := ⟨1, native61356, (.ldr 11), 112⟩
def vmProc61356 : Proc Arg := ⟨1, source61356, (.ref 11), 112⟩
theorem checked61356 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native61356 (.ldr 11) =
      (vm calls (.ref 11) source61356 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native61356 (.ldr 11)
    source61356 (.ref 11) rfl rfl
#print axioms checked61356

def native61596 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 1) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .wadd (.ldr 2) (.wide 40503 []), .pair .shl (.ldr 4) (.wide 1 []), .pair .shl (.ldr 6) (.wide 3 []), .pair .bit_xor (.ldr 8) (.ldr 9), .pair .bit_xor (.ldr 7) (.ldr 10), .pair .wmul (.ldr 11) (.wide 62557 [⟨1, 1126⟩]), .pair .ushr (.ldr 12) (.wide 16 []), .pair .bit_xor (.ldr 12) (.ldr 13), .pair .ushr (.ldr 14) (.wide 0 []), .pair .bit_and (.ldr 15) (.wide 65535 [])]
def source61596 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 1) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 3) (.imm 65535), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 5) (.imm 65535), .pair .wadd (.ref 2) (.imm 40503), .pair .shl (.ref 4) (.imm 1), .pair .shl (.ref 6) (.imm 3), .pair .bit_xor (.ref 8) (.ref 9), .pair .bit_xor (.ref 7) (.ref 10), .pair .wmul (.ref 11) (.imm 73856093), .pair .ushr (.ref 12) (.imm 16), .pair .bit_xor (.ref 12) (.ref 13), .pair .ushr (.ref 14) (.imm 0), .pair .bit_and (.ref 15) (.imm 65535)]
def machineProc61596 : Proc Load := ⟨1, native61596, (.ldr 16), 144⟩
def vmProc61596 : Proc Arg := ⟨1, source61596, (.ref 16), 144⟩
theorem checked61596 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native61596 (.ldr 16) =
      (vm calls (.ref 16) source61596 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native61596 (.ldr 16)
    source61596 (.ref 16) rfl rfl
#print axioms checked61596

def native61884 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 4 []), .pair .bit_and (.ldr 2) (.wide 255 []), .call 40160 [(.ldr 1)], .call 57688 [(.ldr 1)], .pair .eq (.ldr 1) (.wide 45 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .pair .bit_or (.ldr 5) (.ldr 7), .call 37848 [(.ldr 3)], .pair .eq (.ldr 4) (.ldr 9), .pair .lt (.ldr 3) (.wide 14 []), .pair .ushr (.ldr 0) (.wide 12 []), .pair .bit_and (.ldr 12) (.wide 1 []), .sel (.ldr 11) (.ldr 13) (.wide 0 []), .sel (.ldr 10) (.ldr 14) (.wide 0 []), .call 18100 [(.ldr 3)], .pair .eq (.ldr 4) (.ldr 16), .pair .lt (.ldr 3) (.wide 17 []), .pair .ushr (.ldr 0) (.wide 13 []), .pair .bit_and (.ldr 19) (.wide 1 []), .sel (.ldr 18) (.ldr 20) (.wide 0 []), .sel (.ldr 17) (.ldr 21) (.wide 0 []), .pair .bit_and (.ldr 0) (.wide 49152 [⟨1, 65535⟩, ⟨2, 65535⟩]), .pair .eq (.ldr 3) (.wide 14 []), .pair .ushr (.ldr 0) (.wide 12 []), .pair .bit_and (.ldr 25) (.wide 1 []), .sel (.ldr 24) (.ldr 26) (.wide 0 []), .pair .eq (.ldr 3) (.wide 17 []), .pair .ushr (.ldr 0) (.wide 13 []), .pair .bit_and (.ldr 29) (.wide 1 []), .sel (.ldr 28) (.ldr 30) (.wide 0 []), .pair .eq (.ldr 31) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 14 []), .pair .bit_and (.ldr 33) (.wide 1 []), .pair .bit_and (.ldr 27) (.ldr 34), .pair .eq (.ldr 35) (.wide 1 []), .pair .bit_or (.wide 3 []) (.ldr 23), .pair .shl (.ldr 27) (.wide 12 []), .pair .bit_or (.ldr 37) (.ldr 38), .sel (.ldr 36) (.wide 15 []) (.ldr 39), .sel (.ldr 32) (.wide 15 []) (.ldr 40), .pair .eq (.ldr 1) (.wide 58 []), .pair .gt (.ldr 3) (.wide 0 []), .sel (.ldr 43) (.ldr 41) (.wide 15 []), .pair .eq (.ldr 8) (.wide 1 []), .pair .lt (.ldr 3) (.wide 60 []), .pair .bit_or (.wide 2 []) (.ldr 23), .pair .wadd (.ldr 3) (.wide 1 []), .pair .shl (.ldr 48) (.wide 4 []), .pair .bit_or (.ldr 47) (.ldr 49), .pair .shl (.ldr 15) (.wide 12 []), .pair .shl (.ldr 22) (.wide 13 []), .pair .bit_or (.ldr 51) (.ldr 52), .pair .bit_or (.ldr 50) (.ldr 53), .sel (.ldr 46) (.ldr 54) (.wide 15 []), .sel (.ldr 45) (.ldr 55) (.wide 15 []), .sel (.ldr 42) (.ldr 44) (.ldr 56)]
def source61884 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 4), .pair .bit_and (.ref 2) (.imm 255), .call 40160 [(.ref 1)], .call 57688 [(.ref 1)], .pair .eq (.ref 1) (.imm 45), .sel (.ref 6) (.imm 1) (.imm 0), .pair .bit_or (.ref 5) (.ref 7), .call 37848 [(.ref 3)], .pair .eq (.ref 4) (.ref 9), .pair .lt (.ref 3) (.imm 14), .pair .ushr (.ref 0) (.imm 12), .pair .bit_and (.ref 12) (.imm 1), .sel (.ref 11) (.ref 13) (.imm 0), .sel (.ref 10) (.ref 14) (.imm 0), .call 18100 [(.ref 3)], .pair .eq (.ref 4) (.ref 16), .pair .lt (.ref 3) (.imm 17), .pair .ushr (.ref 0) (.imm 13), .pair .bit_and (.ref 19) (.imm 1), .sel (.ref 18) (.ref 20) (.imm 0), .sel (.ref 17) (.ref 21) (.imm 0), .pair .bit_and (.ref 0) (.imm 281474976694272), .pair .eq (.ref 3) (.imm 14), .pair .ushr (.ref 0) (.imm 12), .pair .bit_and (.ref 25) (.imm 1), .sel (.ref 24) (.ref 26) (.imm 0), .pair .eq (.ref 3) (.imm 17), .pair .ushr (.ref 0) (.imm 13), .pair .bit_and (.ref 29) (.imm 1), .sel (.ref 28) (.ref 30) (.imm 0), .pair .eq (.ref 31) (.imm 1), .pair .ushr (.ref 0) (.imm 14), .pair .bit_and (.ref 33) (.imm 1), .pair .bit_and (.ref 27) (.ref 34), .pair .eq (.ref 35) (.imm 1), .pair .bit_or (.imm 3) (.ref 23), .pair .shl (.ref 27) (.imm 12), .pair .bit_or (.ref 37) (.ref 38), .sel (.ref 36) (.imm 15) (.ref 39), .sel (.ref 32) (.imm 15) (.ref 40), .pair .eq (.ref 1) (.imm 58), .pair .gt (.ref 3) (.imm 0), .sel (.ref 43) (.ref 41) (.imm 15), .pair .eq (.ref 8) (.imm 1), .pair .lt (.ref 3) (.imm 60), .pair .bit_or (.imm 2) (.ref 23), .pair .wadd (.ref 3) (.imm 1), .pair .shl (.ref 48) (.imm 4), .pair .bit_or (.ref 47) (.ref 49), .pair .shl (.ref 15) (.imm 12), .pair .shl (.ref 22) (.imm 13), .pair .bit_or (.ref 51) (.ref 52), .pair .bit_or (.ref 50) (.ref 53), .sel (.ref 46) (.ref 54) (.imm 15), .sel (.ref 45) (.ref 55) (.imm 15), .sel (.ref 42) (.ref 44) (.ref 56)]
def machineProc61884 : Proc Load := ⟨2, native61884, (.ldr 57), 480⟩
def vmProc61884 : Proc Arg := ⟨2, source61884, (.ref 57), 480⟩
theorem checked61884 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 480 native61884 (.ldr 57) =
      (vm calls (.ref 57) source61884 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 480 native61884 (.ldr 57)
    source61884 (.ref 57) rfl rfl
#print axioms checked61884

def native62976 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 2) (.wide 15 []), .pair .ushr (.ldr 0) (.wide 20 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .gt (.ldr 3) (.wide 0 []), .pair .wsub (.ldr 3) (.wide 1 []), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65520⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 8) (.wide 15 []), .pair .shl (.ldr 11) (.wide 16 []), .pair .bit_or (.ldr 10) (.ldr 12), .sel (.ldr 9) (.ldr 0) (.ldr 13), .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65519⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 16) (.wide 20 []), .pair .bit_or (.ldr 15) (.ldr 17), .pair .bit_and (.ldr 18) (.wide 65535 [⟨1, 65520⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 0 []) (.wide 15 []), .pair .shl (.ldr 20) (.wide 16 []), .pair .bit_or (.ldr 19) (.ldr 21), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 23) (.ldr 22) (.ldr 14)]
def source62976 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 2) (.imm 15), .pair .ushr (.ref 0) (.imm 20), .pair .bit_and (.ref 4) (.imm 1), .pair .gt (.ref 3) (.imm 0), .pair .wsub (.ref 3) (.imm 1), .sel (.ref 6) (.ref 7) (.imm 0), .pair .eq (.ref 5) (.imm 1), .pair .bit_and (.ref 0) (.imm 18446744073708568575), .pair .bit_and (.ref 8) (.imm 15), .pair .shl (.ref 11) (.imm 16), .pair .bit_or (.ref 10) (.ref 12), .sel (.ref 9) (.ref 0) (.ref 13), .pair .bit_and (.ref 0) (.imm 18446744073708503039), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 16) (.imm 20), .pair .bit_or (.ref 15) (.ref 17), .pair .bit_and (.ref 18) (.imm 18446744073708568575), .pair .bit_and (.imm 0) (.imm 15), .pair .shl (.ref 20) (.imm 16), .pair .bit_or (.ref 19) (.ref 21), .pair .eq (.ref 1) (.imm 1), .sel (.ref 23) (.ref 22) (.ref 14)]
def machineProc62976 : Proc Load := ⟨2, native62976, (.ldr 24), 208⟩
def vmProc62976 : Proc Arg := ⟨2, source62976, (.ref 24), 208⟩
theorem checked62976 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native62976 (.ldr 24) =
      (vm calls (.ref 24) source62976 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native62976 (.ldr 24)
    source62976 (.ref 24) rfl rfl
#print axioms checked62976

def native63448 : List (Row Load) := [.pair .bit_and (.ldr 3) (.wide 255 []), .pair .ushr (.ldr 3) (.wide 8 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .eq (.ldr 0) (.wide 23 []), .sel (.ldr 7) (.wide 16640 []) (.wide 16384 []), .pair .eq (.ldr 4) (.wide 0 []), .pair .eq (.ldr 4) (.wide 4 []), .sel (.ldr 9) (.wide 1 []) (.ldr 10), .sel (.ldr 11) (.wide 1 []) (.wide 266 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 4) (.wide 4 []), .sel (.ldr 14) (.wide 2 []) (.wide 266 []), .sel (.ldr 13) (.wide 2 []) (.ldr 15), .sel (.ldr 11) (.wide 5 []) (.wide 6 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 4) (.wide 2 []), .pair .eq (.ldr 4) (.wide 4 []), .pair .eq (.ldr 6) (.wide 1 []), .sel (.ldr 21) (.wide 7 []) (.wide 266 []), .sel (.ldr 20) (.ldr 22) (.wide 266 []), .sel (.ldr 19) (.wide 4 []) (.ldr 23), .sel (.ldr 18) (.wide 3 []) (.ldr 24), .pair .eq (.ldr 0) (.wide 22 []), .pair .eq (.ldr 0) (.wide 23 []), .pair .eq (.ldr 0) (.wide 20 []), .pair .eq (.ldr 0) (.wide 21 []), .sel (.ldr 29) (.ldr 17) (.wide 266 []), .sel (.ldr 28) (.ldr 16) (.ldr 30), .sel (.ldr 27) (.ldr 25) (.ldr 31), .sel (.ldr 26) (.ldr 12) (.ldr 32), .pair .eq (.ldr 2) (.wide 0 []), .pair .gt (.ldr 2) (.ldr 8), .pair .eq (.ldr 4) (.wide 3 []), .pair .gt (.ldr 4) (.wide 4 []), .sel (.ldr 37) (.wide 336 []) (.ldr 33), .sel (.ldr 36) (.wide 336 []) (.ldr 38), .sel (.ldr 35) (.wide 278 []) (.ldr 39), .sel (.ldr 34) (.wide 266 []) (.ldr 40)]
def source63448 : List (Row Arg) := [.pair .bit_and (.ref 3) (.imm 255), .pair .ushr (.ref 3) (.imm 8), .pair .bit_and (.ref 5) (.imm 1), .pair .eq (.ref 0) (.imm 23), .sel (.ref 7) (.imm 16640) (.imm 16384), .pair .eq (.ref 4) (.imm 0), .pair .eq (.ref 4) (.imm 4), .sel (.ref 9) (.imm 1) (.ref 10), .sel (.ref 11) (.imm 1) (.imm 266), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 4) (.imm 4), .sel (.ref 14) (.imm 2) (.imm 266), .sel (.ref 13) (.imm 2) (.ref 15), .sel (.ref 11) (.imm 5) (.imm 6), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 4) (.imm 2), .pair .eq (.ref 4) (.imm 4), .pair .eq (.ref 6) (.imm 1), .sel (.ref 21) (.imm 7) (.imm 266), .sel (.ref 20) (.ref 22) (.imm 266), .sel (.ref 19) (.imm 4) (.ref 23), .sel (.ref 18) (.imm 3) (.ref 24), .pair .eq (.ref 0) (.imm 22), .pair .eq (.ref 0) (.imm 23), .pair .eq (.ref 0) (.imm 20), .pair .eq (.ref 0) (.imm 21), .sel (.ref 29) (.ref 17) (.imm 266), .sel (.ref 28) (.ref 16) (.ref 30), .sel (.ref 27) (.ref 25) (.ref 31), .sel (.ref 26) (.ref 12) (.ref 32), .pair .eq (.ref 2) (.imm 0), .pair .gt (.ref 2) (.ref 8), .pair .eq (.ref 4) (.imm 3), .pair .gt (.ref 4) (.imm 4), .sel (.ref 37) (.imm 336) (.ref 33), .sel (.ref 36) (.imm 336) (.ref 38), .sel (.ref 35) (.imm 278) (.ref 39), .sel (.ref 34) (.imm 266) (.ref 40)]
def machineProc63448 : Proc Load := ⟨4, native63448, (.ldr 41), 352⟩
def vmProc63448 : Proc Arg := ⟨4, source63448, (.ref 41), 352⟩
theorem checked63448 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 352 native63448 (.ldr 41) =
      (vm calls (.ref 41) source63448 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 352 native63448 (.ldr 41)
    source63448 (.ref 41) rfl rfl
#print axioms checked63448

def native64308 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 2) (.wide 15 []), .pair .ushr (.ldr 0) (.wide 4 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .bit_and (.ldr 0) (.wide 49152 [⟨1, 65535⟩, ⟨2, 65535⟩]), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 7) (.wide 65535 []), .pair .wadd (.ldr 8) (.wide 1 []), .call 20224 [(.ldr 5)], .pair .eq (.ldr 1) (.ldr 10), .pair .eq (.ldr 5) (.wide 16 []), .pair .wadd (.ldr 5) (.wide 1 []), .pair .shl (.ldr 13) (.wide 4 []), .sel (.ldr 12) (.wide 1 []) (.ldr 14), .sel (.ldr 11) (.ldr 15) (.wide 15 []), .pair .eq (.ldr 1) (.wide 13 []), .pair .bit_or (.wide 6 []) (.ldr 6), .pair .bit_or (.wide 2 []) (.ldr 6), .pair .bit_or (.ldr 19) (.wide 12288 []), .call 61884 [(.ldr 20), (.ldr 1)], .sel (.ldr 17) (.ldr 18) (.ldr 21), .pair .eq (.ldr 1) (.wide 10 []), .pair .ushr (.ldr 0) (.wide 14 []), .pair .bit_and (.ldr 24) (.wide 1 []), .pair .eq (.ldr 25) (.wide 1 []), .pair .bit_or (.wide 7 []) (.ldr 6), .sel (.ldr 26) (.ldr 27) (.wide 15 []), .sel (.ldr 23) (.ldr 28) (.wide 15 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 30) (.wide 65535 []), .pair .le (.ldr 9) (.ldr 31), .pair .bit_and (.ldr 0) (.wide 16384 [⟨1, 65535⟩]), .pair .bit_or (.wide 7 []) (.ldr 33), .pair .shl (.ldr 9) (.wide 32 []), .pair .bit_or (.ldr 34) (.ldr 35), .sel (.ldr 32) (.ldr 36) (.wide 15 []), .pair .lt (.ldr 3) (.wide 2 []), .pair .eq (.ldr 3) (.wide 0 []), .sel (.ldr 39) (.ldr 16) (.ldr 22), .pair .lt (.ldr 3) (.wide 5 []), .pair .eq (.ldr 3) (.wide 2 []), .call 61884 [(.ldr 0), (.ldr 1)], .call 43948 [(.ldr 0), (.ldr 1)], .sel (.ldr 42) (.ldr 43) (.ldr 44), .pair .eq (.ldr 3) (.wide 5 []), .pair .eq (.ldr 1) (.wide 10 []), .pair .bit_or (.wide 1 []) (.ldr 6), .sel (.ldr 47) (.ldr 48) (.wide 15 []), .pair .eq (.ldr 3) (.wide 6 []), .pair .eq (.ldr 3) (.wide 7 []), .sel (.ldr 51) (.ldr 37) (.wide 15 []), .sel (.ldr 50) (.ldr 29) (.ldr 52), .sel (.ldr 46) (.ldr 49) (.ldr 53), .sel (.ldr 41) (.ldr 45) (.ldr 54), .sel (.ldr 38) (.ldr 40) (.ldr 55)]
def source64308 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 2) (.imm 15), .pair .ushr (.ref 0) (.imm 4), .pair .bit_and (.ref 4) (.imm 255), .pair .bit_and (.ref 0) (.imm 281474976694272), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 7) (.imm 65535), .pair .wadd (.ref 8) (.imm 1), .call 20224 [(.ref 5)], .pair .eq (.ref 1) (.ref 10), .pair .eq (.ref 5) (.imm 16), .pair .wadd (.ref 5) (.imm 1), .pair .shl (.ref 13) (.imm 4), .sel (.ref 12) (.imm 1) (.ref 14), .sel (.ref 11) (.ref 15) (.imm 15), .pair .eq (.ref 1) (.imm 13), .pair .bit_or (.imm 6) (.ref 6), .pair .bit_or (.imm 2) (.ref 6), .pair .bit_or (.ref 19) (.imm 12288), .call 61884 [(.ref 20), (.ref 1)], .sel (.ref 17) (.ref 18) (.ref 21), .pair .eq (.ref 1) (.imm 10), .pair .ushr (.ref 0) (.imm 14), .pair .bit_and (.ref 24) (.imm 1), .pair .eq (.ref 25) (.imm 1), .pair .bit_or (.imm 7) (.ref 6), .sel (.ref 26) (.ref 27) (.imm 15), .sel (.ref 23) (.ref 28) (.imm 15), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 30) (.imm 65535), .pair .le (.ref 9) (.ref 31), .pair .bit_and (.ref 0) (.imm 4294918144), .pair .bit_or (.imm 7) (.ref 33), .pair .shl (.ref 9) (.imm 32), .pair .bit_or (.ref 34) (.ref 35), .sel (.ref 32) (.ref 36) (.imm 15), .pair .lt (.ref 3) (.imm 2), .pair .eq (.ref 3) (.imm 0), .sel (.ref 39) (.ref 16) (.ref 22), .pair .lt (.ref 3) (.imm 5), .pair .eq (.ref 3) (.imm 2), .call 61884 [(.ref 0), (.ref 1)], .call 43948 [(.ref 0), (.ref 1)], .sel (.ref 42) (.ref 43) (.ref 44), .pair .eq (.ref 3) (.imm 5), .pair .eq (.ref 1) (.imm 10), .pair .bit_or (.imm 1) (.ref 6), .sel (.ref 47) (.ref 48) (.imm 15), .pair .eq (.ref 3) (.imm 6), .pair .eq (.ref 3) (.imm 7), .sel (.ref 51) (.ref 37) (.imm 15), .sel (.ref 50) (.ref 29) (.ref 52), .sel (.ref 46) (.ref 49) (.ref 53), .sel (.ref 41) (.ref 45) (.ref 54), .sel (.ref 38) (.ref 40) (.ref 55)]
def machineProc64308 : Proc Load := ⟨2, native64308, (.ldr 56), 464⟩
def vmProc64308 : Proc Arg := ⟨2, source64308, (.ref 56), 464⟩
theorem checked64308 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 464 native64308 (.ldr 56) =
      (vm calls (.ref 56) source64308 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 464 native64308 (.ldr 56)
    source64308 (.ref 56) rfl rfl
#print axioms checked64308

def native65412 : List (Row Load) := [.call 57796 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 3)], .call 57796 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 3)], .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 1) (.wide 2 []), .sel (.ldr 7) (.wide 1 []) (.wide 0 []), .sel (.ldr 6) (.wide 1 []) (.ldr 8), .pair .eq (.ldr 0) (.wide 4 []), .pair .eq (.ldr 0) (.wide 5 []), .sel (.ldr 11) (.wide 17 []) (.wide 18 []), .sel (.ldr 10) (.wide 16 []) (.ldr 12), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 9) (.wide 1 []), .call 59216 [(.wide 200 []), (.wide 12 []), (.ldr 2), (.ldr 4)], .call 59216 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 15) (.ldr 16) (.ldr 17), .pair .eq (.ldr 0) (.wide 3 []), .call 69732 [(.ldr 1), (.ldr 2), (.ldr 3)], .pair .ge (.ldr 0) (.wide 4 []), .pair .le (.ldr 0) (.wide 6 []), .sel (.ldr 21) (.ldr 22) (.wide 0 []), .pair .eq (.ldr 1) (.wide 3 []), .call 59216 [(.wide 200 []), (.ldr 13), (.wide 1 []), (.ldr 4)], .call 59216 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 24) (.ldr 25) (.ldr 26), .call 6048 [(.ldr 0), (.ldr 1), (.ldr 3)], .sel (.ldr 23) (.ldr 27) (.ldr 28), .sel (.ldr 19) (.ldr 20) (.ldr 29), .sel (.ldr 14) (.ldr 18) (.ldr 30)]
def source65412 : List (Row Arg) := [.call 57796 [(.imm 200), (.imm 1), (.imm 1), (.ref 3)], .call 57796 [(.imm 405), (.imm 1), (.imm 1), (.ref 3)], .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 1) (.imm 2), .sel (.ref 7) (.imm 1) (.imm 0), .sel (.ref 6) (.imm 1) (.ref 8), .pair .eq (.ref 0) (.imm 4), .pair .eq (.ref 0) (.imm 5), .sel (.ref 11) (.imm 17) (.imm 18), .sel (.ref 10) (.imm 16) (.ref 12), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 9) (.imm 1), .call 59216 [(.imm 200), (.imm 12), (.ref 2), (.ref 4)], .call 59216 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 15) (.ref 16) (.ref 17), .pair .eq (.ref 0) (.imm 3), .call 69732 [(.ref 1), (.ref 2), (.ref 3)], .pair .ge (.ref 0) (.imm 4), .pair .le (.ref 0) (.imm 6), .sel (.ref 21) (.ref 22) (.imm 0), .pair .eq (.ref 1) (.imm 3), .call 59216 [(.imm 200), (.ref 13), (.imm 1), (.ref 4)], .call 59216 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 24) (.ref 25) (.ref 26), .call 6048 [(.ref 0), (.ref 1), (.ref 3)], .sel (.ref 23) (.ref 27) (.ref 28), .sel (.ref 19) (.ref 20) (.ref 29), .sel (.ref 14) (.ref 18) (.ref 30)]
def machineProc65412 : Proc Load := ⟨4, native65412, (.ldr 31), 272⟩
def vmProc65412 : Proc Arg := ⟨4, source65412, (.ref 31), 272⟩
theorem checked65412 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native65412 (.ldr 31) =
      (vm calls (.ref 31) source65412 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native65412 (.ldr 31)
    source65412 (.ref 31) rfl rfl
#print axioms checked65412

def native66108 : List (Row Load) := [.pair .ge (.ldr 1) (.wide 1 []), .pair .le (.ldr 1) (.wide 6 []), .sel (.ldr 4) (.ldr 5) (.wide 0 []), .pair .ge (.ldr 3) (.wide 0 []), .pair .le (.ldr 3) (.wide 16384 []), .sel (.ldr 7) (.ldr 8) (.wide 0 []), .pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 12) (.wide 200 []) (.wide 401 []), .sel (.ldr 11) (.wide 200 []) (.ldr 13), .sel (.ldr 9) (.ldr 14) (.wide 413 []), .sel (.ldr 6) (.ldr 15) (.wide 400 []), .sel (.ldr 10) (.wide 400 []) (.ldr 16)]
def source66108 : List (Row Arg) := [.pair .ge (.ref 1) (.imm 1), .pair .le (.ref 1) (.imm 6), .sel (.ref 4) (.ref 5) (.imm 0), .pair .ge (.ref 3) (.imm 0), .pair .le (.ref 3) (.imm 16384), .sel (.ref 7) (.ref 8) (.imm 0), .pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 1), .sel (.ref 12) (.imm 200) (.imm 401), .sel (.ref 11) (.imm 200) (.ref 13), .sel (.ref 9) (.ref 14) (.imm 413), .sel (.ref 6) (.ref 15) (.imm 400), .sel (.ref 10) (.imm 400) (.ref 16)]
def machineProc66108 : Proc Load := ⟨4, native66108, (.ldr 17), 160⟩
def vmProc66108 : Proc Arg := ⟨4, source66108, (.ref 17), 160⟩
theorem checked66108 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native66108 (.ldr 17) =
      (vm calls (.ref 17) source66108 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native66108 (.ldr 17)
    source66108 (.ref 17) rfl rfl
#print axioms checked66108

def native66456 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 32 []), .pair .bit_and (.ldr 6) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 8) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 3) (.ldr 5), .pair .bit_and (.ldr 10) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 9) (.ldr 11), .call 54612 [(.ldr 12), (.wide 16 [])], .pair .wadd (.ldr 7) (.ldr 13), .pair .bit_and (.ldr 14) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 5) (.ldr 15), .call 54612 [(.ldr 16), (.wide 12 [])], .pair .wadd (.ldr 11) (.ldr 17), .pair .bit_and (.ldr 18) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 13) (.ldr 19), .call 54612 [(.ldr 20), (.wide 8 [])], .pair .wadd (.ldr 15) (.ldr 21), .pair .bit_and (.ldr 22) (.wide 65535 [⟨1, 65535⟩]), .pair .shl (.ldr 23) (.wide 32 []), .pair .bit_or (.ldr 24) (.ldr 21)]
def source66456 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 32), .pair .bit_and (.ref 6) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 8) (.imm 4294967295), .pair .wadd (.ref 3) (.ref 5), .pair .bit_and (.ref 10) (.imm 4294967295), .pair .bit_xor (.ref 9) (.ref 11), .call 54612 [(.ref 12), (.imm 16)], .pair .wadd (.ref 7) (.ref 13), .pair .bit_and (.ref 14) (.imm 4294967295), .pair .bit_xor (.ref 5) (.ref 15), .call 54612 [(.ref 16), (.imm 12)], .pair .wadd (.ref 11) (.ref 17), .pair .bit_and (.ref 18) (.imm 4294967295), .pair .bit_xor (.ref 13) (.ref 19), .call 54612 [(.ref 20), (.imm 8)], .pair .wadd (.ref 15) (.ref 21), .pair .bit_and (.ref 22) (.imm 4294967295), .pair .shl (.ref 23) (.imm 32), .pair .bit_or (.ref 24) (.ref 21)]
def machineProc66456 : Proc Load := ⟨2, native66456, (.ldr 25), 224⟩
def vmProc66456 : Proc Arg := ⟨2, source66456, (.ref 25), 224⟩
theorem checked66456 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native66456 (.ldr 25) =
      (vm calls (.ref 25) source66456 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native66456 (.ldr 25)
    source66456 (.ref 25) rfl rfl
#print axioms checked66456

def native66916 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 34 []), .pair .le (.ldr 0) (.wide 0 [⟨1, 2⟩]), .pair .ge (.ldr 1) (.wide 65535 [⟨1, 5⟩]), .pair .lt (.ldr 1) (.ldr 2), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 5) (.ldr 7) (.wide 0 []), .sel (.ldr 4) (.ldr 8) (.wide 0 []), .sel (.ldr 3) (.ldr 9) (.wide 0 [])]
def source66916 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 34), .pair .le (.ref 0) (.imm 131072), .pair .ge (.ref 1) (.imm 393215), .pair .lt (.ref 1) (.ref 2), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 5) (.ref 7) (.imm 0), .sel (.ref 4) (.ref 8) (.imm 0), .sel (.ref 3) (.ref 9) (.imm 0)]
def machineProc66916 : Proc Load := ⟨3, native66916, (.ldr 10), 96⟩
def vmProc66916 : Proc Arg := ⟨3, source66916, (.ref 10), 96⟩
theorem checked66916 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native66916 (.ldr 10) =
      (vm calls (.ref 10) source66916 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native66916 (.ldr 10)
    source66916 (.ref 10) rfl rfl
#print axioms checked66916

def native67136 : List (Row Load) := [.pair .eq (.ldr 2) (.wide 6 []), .pair .eq (.ldr 2) (.wide 17 []), .pair .eq (.ldr 2) (.wide 58 []), .sel (.ldr 6) (.wide 58 []) (.wide 0 []), .sel (.ldr 5) (.wide 17 []) (.ldr 7), .sel (.ldr 4) (.wide 6 []) (.ldr 8), .pair .eq (.ldr 0) (.wide 6 []), .pair .le (.ldr 1) (.wide 65535 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 12) (.ldr 9) (.wide 0 []), .sel (.ldr 11) (.ldr 13) (.wide 0 []), .sel (.ldr 10) (.ldr 14) (.wide 0 [])]
def source67136 : List (Row Arg) := [.pair .eq (.ref 2) (.imm 6), .pair .eq (.ref 2) (.imm 17), .pair .eq (.ref 2) (.imm 58), .sel (.ref 6) (.imm 58) (.imm 0), .sel (.ref 5) (.imm 17) (.ref 7), .sel (.ref 4) (.imm 6) (.ref 8), .pair .eq (.ref 0) (.imm 6), .pair .le (.ref 1) (.imm 65535), .pair .eq (.ref 3) (.imm 1), .sel (.ref 12) (.ref 9) (.imm 0), .sel (.ref 11) (.ref 13) (.imm 0), .sel (.ref 10) (.ref 14) (.imm 0)]
def machineProc67136 : Proc Load := ⟨4, native67136, (.ldr 15), 144⟩
def vmProc67136 : Proc Arg := ⟨4, source67136, (.ref 15), 144⟩
theorem checked67136 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native67136 (.ldr 15) =
      (vm calls (.ref 15) source67136 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native67136 (.ldr 15)
    source67136 (.ref 15) rfl rfl
#print axioms checked67136

def native67440 : List (Row Load) := [.pair .bit_and (.ldr 1) (.wide 65535 []), .pair .ushr (.ldr 1) (.wide 16 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .wadd (.ldr 0) (.ldr 4), .pair .wadd (.ldr 5) (.ldr 2)]
def source67440 : List (Row Arg) := [.pair .bit_and (.ref 1) (.imm 65535), .pair .ushr (.ref 1) (.imm 16), .pair .bit_and (.ref 3) (.imm 65535), .pair .wadd (.ref 0) (.ref 4), .pair .wadd (.ref 5) (.ref 2)]
def machineProc67440 : Proc Load := ⟨2, native67440, (.ldr 6), 64⟩
def vmProc67440 : Proc Arg := ⟨2, source67440, (.ref 6), 64⟩
theorem checked67440 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native67440 (.ldr 6) =
      (vm calls (.ref 6) source67440 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native67440 (.ldr 6)
    source67440 (.ref 6) rfl rfl
#print axioms checked67440

def native67552 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .bit_and (.ldr 1) (.wide 15 []), .pair .shl (.ldr 2) (.wide 16 []), .pair .bit_or (.ldr 2) (.ldr 4), .pair .ushr (.ldr 5) (.ldr 3), .pair .wsub (.wide 0 []) (.ldr 6), .pair .bit_and (.ldr 6) (.ldr 7), .pair .shl (.ldr 8) (.ldr 3), .pair .ushr (.ldr 9) (.wide 16 []), .pair .bit_or (.ldr 9) (.ldr 10), .pair .bit_and (.ldr 11) (.wide 65535 [])]
def source67552 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .bit_and (.ref 1) (.imm 15), .pair .shl (.ref 2) (.imm 16), .pair .bit_or (.ref 2) (.ref 4), .pair .ushr (.ref 5) (.ref 3), .pair .wsub (.imm 0) (.ref 6), .pair .bit_and (.ref 6) (.ref 7), .pair .shl (.ref 8) (.ref 3), .pair .ushr (.ref 9) (.imm 16), .pair .bit_or (.ref 9) (.ref 10), .pair .bit_and (.ref 11) (.imm 65535)]
def machineProc67552 : Proc Load := ⟨2, native67552, (.ldr 12), 112⟩
def vmProc67552 : Proc Arg := ⟨2, source67552, (.ref 12), 112⟩
theorem checked67552 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native67552 (.ldr 12) =
      (vm calls (.ref 12) source67552 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native67552 (.ldr 12)
    source67552 (.ref 12) rfl rfl
#print axioms checked67552

def native67760 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 0 []), .pair .lt (.ldr 0) (.ldr 1), .sel (.ldr 3) (.wide 1 []) (.wide 0 []), .sel (.ldr 2) (.ldr 4) (.wide 0 [])]
def source67760 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 0), .pair .lt (.ref 0) (.ref 1), .sel (.ref 3) (.imm 1) (.imm 0), .sel (.ref 2) (.ref 4) (.imm 0)]
def machineProc67760 : Proc Load := ⟨2, native67760, (.ldr 5), 64⟩
def vmProc67760 : Proc Arg := ⟨2, source67760, (.ref 5), 64⟩
theorem checked67760 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native67760 (.ldr 5) =
      (vm calls (.ref 5) source67760 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native67760 (.ldr 5)
    source67760 (.ref 5) rfl rfl
#print axioms checked67760

def native67880 : List (Row Load) := [.pair .lt (.ldr 1) (.ldr 0), .pair .eq (.ldr 1) (.ldr 0), .sel (.ldr 3) (.wide 1 []) (.wide 2 []), .sel (.ldr 2) (.wide 0 []) (.ldr 4)]
def source67880 : List (Row Arg) := [.pair .lt (.ref 1) (.ref 0), .pair .eq (.ref 1) (.ref 0), .sel (.ref 3) (.imm 1) (.imm 2), .sel (.ref 2) (.imm 0) (.ref 4)]
def machineProc67880 : Proc Load := ⟨2, native67880, (.ldr 5), 64⟩
def vmProc67880 : Proc Arg := ⟨2, source67880, (.ref 5), 64⟩
theorem checked67880 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native67880 (.ldr 5) =
      (vm calls (.ref 5) source67880 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native67880 (.ldr 5)
    source67880 (.ref 5) rfl rfl
#print axioms checked67880

def native68000 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 255 []), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .bit_and (.ldr 3) (.ldr 4), .pair .bit_and (.ldr 5) (.wide 111 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 7) (.ldr 6) (.ldr 5)]
def source68000 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 255), .pair .bit_and (.ref 1) (.imm 255), .pair .bit_and (.ref 3) (.ref 4), .pair .bit_and (.ref 5) (.imm 111), .pair .eq (.ref 2) (.imm 1), .sel (.ref 7) (.ref 6) (.ref 5)]
def machineProc68000 : Proc Load := ⟨3, native68000, (.ldr 8), 80⟩
def vmProc68000 : Proc Arg := ⟨3, source68000, (.ref 8), 80⟩
theorem checked68000 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native68000 (.ldr 8) =
      (vm calls (.ref 8) source68000 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native68000 (.ldr 8)
    source68000 (.ref 8) rfl rfl
#print axioms checked68000

def native68144 : List (Row Load) := [.pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 3) (.wide 1 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65023⟩]), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .shl (.ldr 9) (.wide 57 []), .pair .bit_or (.ldr 8) (.ldr 10), .sel (.ldr 5) (.ldr 11) (.ldr 0), .pair .ushr (.ldr 1) (.wide 1 []), .pair .bit_and (.ldr 13) (.wide 1 []), .pair .eq (.ldr 14) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 1 []), .pair .bit_and (.ldr 16) (.wide 3 []), .pair .bit_and (.ldr 12) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 62463⟩]), .pair .bit_and (.ldr 17) (.wide 3 []), .pair .shl (.ldr 19) (.wide 58 []), .pair .bit_or (.ldr 18) (.ldr 20), .sel (.ldr 15) (.ldr 21) (.ldr 12), .pair .ushr (.ldr 1) (.wide 2 []), .pair .bit_and (.ldr 23) (.wide 1 []), .pair .eq (.ldr 24) (.wide 1 []), .pair .bit_and (.ldr 22) (.wide 65535 [⟨1, 65295⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 3 []) (.wide 15 []), .pair .shl (.ldr 27) (.wide 20 []), .pair .bit_or (.ldr 26) (.ldr 28), .sel (.ldr 25) (.ldr 29) (.ldr 22), .pair .ushr (.ldr 1) (.wide 3 []), .pair .bit_and (.ldr 31) (.wide 1 []), .pair .eq (.ldr 32) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 3 []), .pair .bit_and (.ldr 34) (.wide 1 []), .pair .bit_and (.ldr 30) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 61439⟩]), .pair .bit_and (.ldr 35) (.wide 1 []), .pair .shl (.ldr 37) (.wide 60 []), .pair .bit_or (.ldr 36) (.ldr 38), .sel (.ldr 33) (.ldr 39) (.ldr 30), .pair .bit_and (.ldr 1) (.wide 15 []), .pair .gt (.ldr 41) (.wide 0 []), .pair .bit_and (.ldr 40) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65279⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 44) (.wide 56 []), .pair .bit_or (.ldr 43) (.ldr 45), .sel (.ldr 42) (.ldr 46) (.ldr 40)]
def source68144 : List (Row Arg) := [.pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 3) (.imm 1), .pair .eq (.ref 4) (.imm 1), .pair .ushr (.ref 2) (.imm 0), .pair .bit_and (.ref 6) (.imm 1), .pair .bit_and (.ref 0) (.imm 18302628885633695743), .pair .bit_and (.ref 7) (.imm 1), .pair .shl (.ref 9) (.imm 57), .pair .bit_or (.ref 8) (.ref 10), .sel (.ref 5) (.ref 11) (.ref 0), .pair .ushr (.ref 1) (.imm 1), .pair .bit_and (.ref 13) (.imm 1), .pair .eq (.ref 14) (.imm 1), .pair .ushr (.ref 2) (.imm 1), .pair .bit_and (.ref 16) (.imm 3), .pair .bit_and (.ref 12) (.imm 17582052945254416383), .pair .bit_and (.ref 17) (.imm 3), .pair .shl (.ref 19) (.imm 58), .pair .bit_or (.ref 18) (.ref 20), .sel (.ref 15) (.ref 21) (.ref 12), .pair .ushr (.ref 1) (.imm 2), .pair .bit_and (.ref 23) (.imm 1), .pair .eq (.ref 24) (.imm 1), .pair .bit_and (.ref 22) (.imm 18446744073693822975), .pair .bit_and (.imm 3) (.imm 15), .pair .shl (.ref 27) (.imm 20), .pair .bit_or (.ref 26) (.ref 28), .sel (.ref 25) (.ref 29) (.ref 22), .pair .ushr (.ref 1) (.imm 3), .pair .bit_and (.ref 31) (.imm 1), .pair .eq (.ref 32) (.imm 1), .pair .ushr (.ref 2) (.imm 3), .pair .bit_and (.ref 34) (.imm 1), .pair .bit_and (.ref 30) (.imm 17293822569102704639), .pair .bit_and (.ref 35) (.imm 1), .pair .shl (.ref 37) (.imm 60), .pair .bit_or (.ref 36) (.ref 38), .sel (.ref 33) (.ref 39) (.ref 30), .pair .bit_and (.ref 1) (.imm 15), .pair .gt (.ref 41) (.imm 0), .pair .bit_and (.ref 40) (.imm 18374686479671623679), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 44) (.imm 56), .pair .bit_or (.ref 43) (.ref 45), .sel (.ref 42) (.ref 46) (.ref 40)]
def machineProc68144 : Proc Load := ⟨3, native68144, (.ldr 47), 400⟩
def vmProc68144 : Proc Arg := ⟨3, source68144, (.ref 47), 400⟩
theorem checked68144 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 400 native68144 (.ldr 47) =
      (vm calls (.ref 47) source68144 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 400 native68144 (.ldr 47)
    source68144 (.ref 47) rfl rfl
#print axioms checked68144

def native69020 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 6144 []), .pair .eq (.ldr 1) (.wide 2048 []), .sel (.ldr 2) (.wide 0 []) (.wide 1 []), .pair .bit_and (.ldr 0) (.wide 768 []), .pair .eq (.ldr 4) (.wide 256 []), .sel (.ldr 5) (.wide 376 []) (.wide 1 []), .pair .bit_and (.ldr 0) (.wide 1024 []), .pair .eq (.ldr 7) (.wide 1024 []), .pair .bit_and (.ldr 0) (.wide 128 []), .pair .eq (.ldr 9) (.wide 128 []), .sel (.ldr 8) (.wide 303 []) (.wide 2 []), .sel (.ldr 10) (.ldr 6) (.ldr 11), .pair .bit_and (.ldr 0) (.wide 32 []), .pair .eq (.ldr 13) (.wide 32 []), .pair .bit_and (.ldr 0) (.wide 128 []), .pair .eq (.ldr 15) (.wide 128 []), .sel (.ldr 16) (.wide 303 []) (.wide 296 []), .sel (.ldr 14) (.ldr 12) (.ldr 17), .pair .bit_and (.ldr 0) (.wide 64 []), .pair .eq (.ldr 19) (.wide 64 []), .sel (.ldr 20) (.ldr 18) (.wide 296 []), .pair .bit_and (.ldr 0) (.wide 28 []), .pair .eq (.ldr 22) (.wide 28 []), .sel (.ldr 3) (.ldr 21) (.wide 365 []), .sel (.ldr 23) (.ldr 24) (.wide 365 []), .pair .bit_and (.ldr 0) (.wide 9216 []), .pair .eq (.ldr 26) (.wide 9216 []), .sel (.ldr 27) (.wide 303 []) (.ldr 25), .pair .bit_and (.ldr 0) (.wide 2 []), .pair .eq (.ldr 29) (.wide 2 []), .sel (.ldr 30) (.ldr 28) (.wide 296 []), .pair .bit_and (.ldr 0) (.wide 1 []), .pair .eq (.ldr 32) (.wide 1 []), .sel (.ldr 33) (.ldr 31) (.wide 326 [])]
def source69020 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 6144), .pair .eq (.ref 1) (.imm 2048), .sel (.ref 2) (.imm 0) (.imm 1), .pair .bit_and (.ref 0) (.imm 768), .pair .eq (.ref 4) (.imm 256), .sel (.ref 5) (.imm 376) (.imm 1), .pair .bit_and (.ref 0) (.imm 1024), .pair .eq (.ref 7) (.imm 1024), .pair .bit_and (.ref 0) (.imm 128), .pair .eq (.ref 9) (.imm 128), .sel (.ref 8) (.imm 303) (.imm 2), .sel (.ref 10) (.ref 6) (.ref 11), .pair .bit_and (.ref 0) (.imm 32), .pair .eq (.ref 13) (.imm 32), .pair .bit_and (.ref 0) (.imm 128), .pair .eq (.ref 15) (.imm 128), .sel (.ref 16) (.imm 303) (.imm 296), .sel (.ref 14) (.ref 12) (.ref 17), .pair .bit_and (.ref 0) (.imm 64), .pair .eq (.ref 19) (.imm 64), .sel (.ref 20) (.ref 18) (.imm 296), .pair .bit_and (.ref 0) (.imm 28), .pair .eq (.ref 22) (.imm 28), .sel (.ref 3) (.ref 21) (.imm 365), .sel (.ref 23) (.ref 24) (.imm 365), .pair .bit_and (.ref 0) (.imm 9216), .pair .eq (.ref 26) (.imm 9216), .sel (.ref 27) (.imm 303) (.ref 25), .pair .bit_and (.ref 0) (.imm 2), .pair .eq (.ref 29) (.imm 2), .sel (.ref 30) (.ref 28) (.imm 296), .pair .bit_and (.ref 0) (.imm 1), .pair .eq (.ref 32) (.imm 1), .sel (.ref 33) (.ref 31) (.imm 326)]
def machineProc69020 : Proc Load := ⟨1, native69020, (.ldr 34), 288⟩
def vmProc69020 : Proc Arg := ⟨1, source69020, (.ref 34), 288⟩
theorem checked69020 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 288 native69020 (.ldr 34) =
      (vm calls (.ref 34) source69020 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 288 native69020 (.ldr 34)
    source69020 (.ref 34) rfl rfl
#print axioms checked69020

def native69732 : List (Row Load) := [.call 57796 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .call 57796 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 5) (.wide 1 []) (.ldr 7), .pair .eq (.ldr 0) (.wide 4 []), .call 59216 [(.wide 200 []), (.wide 13 []), (.wide 1 []), (.ldr 3)], .pair .eq (.ldr 0) (.wide 5 []), .call 59216 [(.wide 200 []), (.wide 14 []), (.wide 1 []), (.ldr 3)], .pair .eq (.ldr 8) (.wide 1 []), .call 59216 [(.wide 200 []), (.wide 15 []), (.ldr 1), (.ldr 3)], .call 59216 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 4)], .sel (.ldr 13) (.ldr 14) (.ldr 15), .sel (.ldr 11) (.ldr 12) (.ldr 16), .sel (.ldr 9) (.ldr 10) (.ldr 17)]
def source69732 : List (Row Arg) := [.call 57796 [(.imm 200), (.imm 1), (.imm 1), (.ref 2)], .call 57796 [(.imm 405), (.imm 1), (.imm 1), (.ref 2)], .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 2), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 5) (.imm 1) (.ref 7), .pair .eq (.ref 0) (.imm 4), .call 59216 [(.imm 200), (.imm 13), (.imm 1), (.ref 3)], .pair .eq (.ref 0) (.imm 5), .call 59216 [(.imm 200), (.imm 14), (.imm 1), (.ref 3)], .pair .eq (.ref 8) (.imm 1), .call 59216 [(.imm 200), (.imm 15), (.ref 1), (.ref 3)], .call 59216 [(.imm 405), (.imm 30), (.imm 1), (.ref 4)], .sel (.ref 13) (.ref 14) (.ref 15), .sel (.ref 11) (.ref 12) (.ref 16), .sel (.ref 9) (.ref 10) (.ref 17)]
def machineProc69732 : Proc Load := ⟨3, native69732, (.ldr 18), 160⟩
def vmProc69732 : Proc Arg := ⟨3, source69732, (.ref 18), 160⟩
theorem checked69732 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native69732 (.ldr 18) =
      (vm calls (.ref 18) source69732 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native69732 (.ldr 18)
    source69732 (.ref 18) rfl rfl
#print axioms checked69732

def native70156 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .ushr (.ldr 1) (.wide 32 []), .pair .ushr (.ldr 2) (.wide 32 []), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 8) (.ldr 10), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 9) (.ldr 12), .pair .ushr (.ldr 3) (.wide 32 []), .pair .bit_and (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 14) (.ldr 15), .sel (.ldr 13) (.ldr 16) (.wide 0 []), .sel (.ldr 11) (.ldr 17) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 19) (.wide 15 []), .pair .eq (.ldr 20) (.wide 15 []), .call 46812 [(.ldr 8)], .pair .eq (.ldr 22) (.wide 1 []), .call 46812 [(.ldr 9)], .pair .eq (.ldr 24) (.wide 1 []), .sel (.ldr 23) (.ldr 25) (.wide 0 []), .sel (.ldr 21) (.ldr 26) (.wide 0 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .eq (.ldr 7) (.wide 2 []), .sel (.ldr 29) (.wide 2 []) (.wide 0 []), .pair .eq (.ldr 5) (.wide 2 []), .pair .eq (.ldr 7) (.wide 5 []), .sel (.ldr 18) (.wide 3 []) (.wide 0 []), .sel (.ldr 32) (.ldr 33) (.wide 0 []), .sel (.ldr 31) (.ldr 34) (.wide 0 []), .sel (.ldr 28) (.ldr 30) (.ldr 35), .sel (.ldr 27) (.ldr 36) (.wide 0 [])]
def source70156 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 6) (.imm 255), .pair .ushr (.ref 1) (.imm 32), .pair .ushr (.ref 2) (.imm 32), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .eq (.ref 8) (.ref 10), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .eq (.ref 9) (.ref 12), .pair .ushr (.ref 3) (.imm 32), .pair .bit_and (.ref 3) (.imm 4294967295), .pair .eq (.ref 14) (.ref 15), .sel (.ref 13) (.ref 16) (.imm 0), .sel (.ref 11) (.ref 17) (.imm 0), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 19) (.imm 15), .pair .eq (.ref 20) (.imm 15), .call 46812 [(.ref 8)], .pair .eq (.ref 22) (.imm 1), .call 46812 [(.ref 9)], .pair .eq (.ref 24) (.imm 1), .sel (.ref 23) (.ref 25) (.imm 0), .sel (.ref 21) (.ref 26) (.imm 0), .pair .eq (.ref 5) (.imm 1), .pair .eq (.ref 7) (.imm 2), .sel (.ref 29) (.imm 2) (.imm 0), .pair .eq (.ref 5) (.imm 2), .pair .eq (.ref 7) (.imm 5), .sel (.ref 18) (.imm 3) (.imm 0), .sel (.ref 32) (.ref 33) (.imm 0), .sel (.ref 31) (.ref 34) (.imm 0), .sel (.ref 28) (.ref 30) (.ref 35), .sel (.ref 27) (.ref 36) (.imm 0)]
def machineProc70156 : Proc Load := ⟨4, native70156, (.ldr 37), 320⟩
def vmProc70156 : Proc Arg := ⟨4, source70156, (.ref 37), 320⟩
theorem checked70156 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 320 native70156 (.ldr 37) =
      (vm calls (.ref 37) source70156 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 320 native70156 (.ldr 37)
    source70156 (.ref 37) rfl rfl
#print axioms checked70156

def native70872 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 32 []), .pair .bit_and (.ldr 6) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 8) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 3) (.ldr 5), .pair .bit_and (.ldr 10) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 9) (.ldr 11), .call 54612 [(.ldr 12), (.wide 16 [])], .pair .wadd (.ldr 7) (.ldr 13), .pair .bit_and (.ldr 14) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 5) (.ldr 15), .call 54612 [(.ldr 16), (.wide 12 [])], .pair .wadd (.ldr 11) (.ldr 17), .pair .bit_and (.ldr 18) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 13) (.ldr 19), .call 54612 [(.ldr 20), (.wide 8 [])], .pair .wadd (.ldr 15) (.ldr 21), .pair .bit_and (.ldr 22) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 17) (.ldr 23), .call 54612 [(.ldr 24), (.wide 7 [])], .pair .shl (.ldr 19) (.wide 32 []), .pair .bit_or (.ldr 26) (.ldr 25)]
def source70872 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 32), .pair .bit_and (.ref 6) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 8) (.imm 4294967295), .pair .wadd (.ref 3) (.ref 5), .pair .bit_and (.ref 10) (.imm 4294967295), .pair .bit_xor (.ref 9) (.ref 11), .call 54612 [(.ref 12), (.imm 16)], .pair .wadd (.ref 7) (.ref 13), .pair .bit_and (.ref 14) (.imm 4294967295), .pair .bit_xor (.ref 5) (.ref 15), .call 54612 [(.ref 16), (.imm 12)], .pair .wadd (.ref 11) (.ref 17), .pair .bit_and (.ref 18) (.imm 4294967295), .pair .bit_xor (.ref 13) (.ref 19), .call 54612 [(.ref 20), (.imm 8)], .pair .wadd (.ref 15) (.ref 21), .pair .bit_and (.ref 22) (.imm 4294967295), .pair .bit_xor (.ref 17) (.ref 23), .call 54612 [(.ref 24), (.imm 7)], .pair .shl (.ref 19) (.imm 32), .pair .bit_or (.ref 26) (.ref 25)]
def machineProc70872 : Proc Load := ⟨2, native70872, (.ldr 27), 240⟩
def vmProc70872 : Proc Arg := ⟨2, source70872, (.ref 27), 240⟩
theorem checked70872 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native70872 (.ldr 27) =
      (vm calls (.ref 27) source70872 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native70872 (.ldr 27)
    source70872 (.ref 27) rfl rfl
#print axioms checked70872

def native71368 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 6) (.wide 63 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 8) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 10) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 32 []), .pair .ushr (.ldr 2) (.wide 32 []), .pair .eq (.ldr 12) (.ldr 13), .call 20428 [(.ldr 1), (.ldr 2)], .pair .ushr (.ldr 7) (.wide 2 []), .pair .bit_and (.ldr 16) (.wide 1 []), .pair .eq (.ldr 17) (.wide 1 []), .pair .ushr (.ldr 7) (.wide 4 []), .pair .bit_and (.ldr 19) (.wide 1 []), .pair .eq (.ldr 20) (.wide 1 []), .sel (.ldr 21) (.wide 3 []) (.wide 0 []), .pair .eq (.ldr 7) (.wide 18 []), .pair .eq (.ldr 9) (.wide 0 []), .sel (.ldr 24) (.wide 1 []) (.wide 0 []), .sel (.ldr 23) (.ldr 25) (.wide 0 []), .sel (.ldr 18) (.ldr 22) (.ldr 26), .sel (.ldr 14) (.ldr 27) (.wide 0 []), .pair .eq (.ldr 15) (.wide 0 []), .pair .shl (.ldr 11) (.wide 8 []), .pair .bit_or (.wide 2 []) (.ldr 30), .pair .eq (.ldr 15) (.wide 1 []), .sel (.ldr 32) (.wide 4 []) (.wide 0 []), .sel (.ldr 29) (.ldr 31) (.ldr 33), .pair .gt (.ldr 9) (.wide 0 []), .pair .eq (.ldr 11) (.wide 1 []), .sel (.ldr 35) (.wide 1 []) (.ldr 36), .sel (.ldr 14) (.ldr 34) (.wide 0 []), .sel (.ldr 37) (.ldr 38) (.wide 0 []), .pair .eq (.ldr 15) (.wide 0 []), .sel (.ldr 40) (.wide 3 []) (.wide 0 []), .pair .bit_and (.ldr 7) (.wide 18 []), .pair .eq (.ldr 42) (.wide 16 []), .sel (.ldr 43) (.ldr 39) (.wide 0 []), .sel (.ldr 18) (.ldr 41) (.ldr 44), .pair .eq (.ldr 5) (.wide 1 []), .pair .eq (.ldr 5) (.wide 2 []), .sel (.ldr 47) (.ldr 45) (.wide 0 []), .sel (.ldr 46) (.ldr 28) (.ldr 48)]
def source71368 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 6) (.imm 63), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 8) (.imm 65535), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 10) (.imm 1), .pair .ushr (.ref 1) (.imm 32), .pair .ushr (.ref 2) (.imm 32), .pair .eq (.ref 12) (.ref 13), .call 20428 [(.ref 1), (.ref 2)], .pair .ushr (.ref 7) (.imm 2), .pair .bit_and (.ref 16) (.imm 1), .pair .eq (.ref 17) (.imm 1), .pair .ushr (.ref 7) (.imm 4), .pair .bit_and (.ref 19) (.imm 1), .pair .eq (.ref 20) (.imm 1), .sel (.ref 21) (.imm 3) (.imm 0), .pair .eq (.ref 7) (.imm 18), .pair .eq (.ref 9) (.imm 0), .sel (.ref 24) (.imm 1) (.imm 0), .sel (.ref 23) (.ref 25) (.imm 0), .sel (.ref 18) (.ref 22) (.ref 26), .sel (.ref 14) (.ref 27) (.imm 0), .pair .eq (.ref 15) (.imm 0), .pair .shl (.ref 11) (.imm 8), .pair .bit_or (.imm 2) (.ref 30), .pair .eq (.ref 15) (.imm 1), .sel (.ref 32) (.imm 4) (.imm 0), .sel (.ref 29) (.ref 31) (.ref 33), .pair .gt (.ref 9) (.imm 0), .pair .eq (.ref 11) (.imm 1), .sel (.ref 35) (.imm 1) (.ref 36), .sel (.ref 14) (.ref 34) (.imm 0), .sel (.ref 37) (.ref 38) (.imm 0), .pair .eq (.ref 15) (.imm 0), .sel (.ref 40) (.imm 3) (.imm 0), .pair .bit_and (.ref 7) (.imm 18), .pair .eq (.ref 42) (.imm 16), .sel (.ref 43) (.ref 39) (.imm 0), .sel (.ref 18) (.ref 41) (.ref 44), .pair .eq (.ref 5) (.imm 1), .pair .eq (.ref 5) (.imm 2), .sel (.ref 47) (.ref 45) (.imm 0), .sel (.ref 46) (.ref 28) (.ref 48)]
def machineProc71368 : Proc Load := ⟨4, native71368, (.ldr 49), 416⟩
def vmProc71368 : Proc Arg := ⟨4, source71368, (.ref 49), 416⟩
theorem checked71368 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 416 native71368 (.ldr 49) =
      (vm calls (.ref 49) source71368 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 416 native71368 (.ldr 49)
    source71368 (.ref 49) rfl rfl
#print axioms checked71368

def compiled : Program Load := [(0,machineProc0), (140,machineProc140), (808,machineProc808), (4440,machineProc4440), (4572,machineProc4572), (5216,machineProc5216), (5472,machineProc5472), (5992,machineProc5992), (6048,machineProc6048), (6700,machineProc6700), (6932,machineProc6932), (7300,machineProc7300), (7548,machineProc7548), (7816,machineProc7816), (7988,machineProc7988), (8500,machineProc8500), (8660,machineProc8660), (8916,machineProc8916), (8992,machineProc8992), (10476,machineProc10476), (10952,machineProc10952), (11024,machineProc11024), (11088,machineProc11088), (11208,machineProc11208), (11288,machineProc11288), (11496,machineProc11496), (11612,machineProc11612), (12276,machineProc12276), (12392,machineProc12392), (12540,machineProc12540), (12588,machineProc12588), (12728,machineProc12728), (13064,machineProc13064), (13696,machineProc13696), (14228,machineProc14228), (14612,machineProc14612), (14892,machineProc14892), (15076,machineProc15076), (15376,machineProc15376), (15564,machineProc15564), (15956,machineProc15956), (16152,machineProc16152), (16352,machineProc16352), (16956,machineProc16956), (17032,machineProc17032), (17200,machineProc17200), (17372,machineProc17372), (17492,machineProc17492), (17596,machineProc17596), (17912,machineProc17912), (18100,machineProc18100), (18304,machineProc18304), (18364,machineProc18364), (19004,machineProc19004), (19396,machineProc19396), (19700,machineProc19700), (19916,machineProc19916), (20224,machineProc20224), (20428,machineProc20428), (20584,machineProc20584), (20992,machineProc20992), (21040,machineProc21040), (21176,machineProc21176), (21720,machineProc21720), (22096,machineProc22096), (22760,machineProc22760), (22912,machineProc22912), (23728,machineProc23728), (24448,machineProc24448), (24792,machineProc24792), (25128,machineProc25128), (25420,machineProc25420), (25576,machineProc25576), (25720,machineProc25720), (25840,machineProc25840), (25980,machineProc25980), (26036,machineProc26036), (26304,machineProc26304), (27068,machineProc27068), (28556,machineProc28556), (28676,machineProc28676), (29156,machineProc29156), (29360,machineProc29360), (29496,machineProc29496), (29620,machineProc29620), (29804,machineProc29804), (29924,machineProc29924), (30204,machineProc30204), (30344,machineProc30344), (30620,machineProc30620), (30896,machineProc30896), (31092,machineProc31092), (31344,machineProc31344), (31412,machineProc31412), (31936,machineProc31936), (32228,machineProc32228), (32756,machineProc32756), (32972,machineProc32972), (33176,machineProc33176), (33240,machineProc33240), (33296,machineProc33296), (33712,machineProc33712), (33856,machineProc33856), (34084,machineProc34084), (34332,machineProc34332), (34588,machineProc34588), (34804,machineProc34804), (35032,machineProc35032), (35536,machineProc35536), (35652,machineProc35652), (35836,machineProc35836), (36312,machineProc36312), (36496,machineProc36496), (36712,machineProc36712), (36920,machineProc36920), (37176,machineProc37176), (37848,machineProc37848), (38004,machineProc38004), (38064,machineProc38064), (38508,machineProc38508), (38928,machineProc38928), (39536,machineProc39536), (39792,machineProc39792), (39972,machineProc39972), (40160,machineProc40160), (40272,machineProc40272), (40800,machineProc40800), (41076,machineProc41076), (41320,machineProc41320), (42624,machineProc42624), (42824,machineProc42824), (42940,machineProc42940), (43320,machineProc43320), (43436,machineProc43436), (43572,machineProc43572), (43712,machineProc43712), (43784,machineProc43784), (43948,machineProc43948), (45028,machineProc45028), (45260,machineProc45260), (45748,machineProc45748), (45896,machineProc45896), (46204,machineProc46204), (46812,machineProc46812), (47068,machineProc47068), (47312,machineProc47312), (48140,machineProc48140), (48700,machineProc48700), (49256,machineProc49256), (49544,machineProc49544), (49616,machineProc49616), (50008,machineProc50008), (50392,machineProc50392), (50596,machineProc50596), (51468,machineProc51468), (51688,machineProc51688), (51820,machineProc51820), (52388,machineProc52388), (52848,machineProc52848), (53420,machineProc53420), (53664,machineProc53664), (53728,machineProc53728), (53940,machineProc53940), (54216,machineProc54216), (54612,machineProc54612), (54780,machineProc54780), (55024,machineProc55024), (55100,machineProc55100), (55612,machineProc55612), (55892,machineProc55892), (56096,machineProc56096), (56216,machineProc56216), (56356,machineProc56356), (56624,machineProc56624), (56744,machineProc56744), (56860,machineProc56860), (57688,machineProc57688), (57796,machineProc57796), (58300,machineProc58300), (58408,machineProc58408), (58956,machineProc58956), (59124,machineProc59124), (59216,machineProc59216), (59548,machineProc59548), (59852,machineProc59852), (60232,machineProc60232), (60372,machineProc60372), (60880,machineProc60880), (61356,machineProc61356), (61596,machineProc61596), (61884,machineProc61884), (62976,machineProc62976), (63448,machineProc63448), (64308,machineProc64308), (65412,machineProc65412), (66108,machineProc66108), (66456,machineProc66456), (66916,machineProc66916), (67136,machineProc67136), (67440,machineProc67440), (67552,machineProc67552), (67760,machineProc67760), (67880,machineProc67880), (68000,machineProc68000), (68144,machineProc68144), (69020,machineProc69020), (69732,machineProc69732), (70156,machineProc70156), (70872,machineProc70872), (71368,machineProc71368)]
def expected : Program Arg := [(0,vmProc0), (140,vmProc140), (808,vmProc808), (4440,vmProc4440), (4572,vmProc4572), (5216,vmProc5216), (5472,vmProc5472), (5992,vmProc5992), (6048,vmProc6048), (6700,vmProc6700), (6932,vmProc6932), (7300,vmProc7300), (7548,vmProc7548), (7816,vmProc7816), (7988,vmProc7988), (8500,vmProc8500), (8660,vmProc8660), (8916,vmProc8916), (8992,vmProc8992), (10476,vmProc10476), (10952,vmProc10952), (11024,vmProc11024), (11088,vmProc11088), (11208,vmProc11208), (11288,vmProc11288), (11496,vmProc11496), (11612,vmProc11612), (12276,vmProc12276), (12392,vmProc12392), (12540,vmProc12540), (12588,vmProc12588), (12728,vmProc12728), (13064,vmProc13064), (13696,vmProc13696), (14228,vmProc14228), (14612,vmProc14612), (14892,vmProc14892), (15076,vmProc15076), (15376,vmProc15376), (15564,vmProc15564), (15956,vmProc15956), (16152,vmProc16152), (16352,vmProc16352), (16956,vmProc16956), (17032,vmProc17032), (17200,vmProc17200), (17372,vmProc17372), (17492,vmProc17492), (17596,vmProc17596), (17912,vmProc17912), (18100,vmProc18100), (18304,vmProc18304), (18364,vmProc18364), (19004,vmProc19004), (19396,vmProc19396), (19700,vmProc19700), (19916,vmProc19916), (20224,vmProc20224), (20428,vmProc20428), (20584,vmProc20584), (20992,vmProc20992), (21040,vmProc21040), (21176,vmProc21176), (21720,vmProc21720), (22096,vmProc22096), (22760,vmProc22760), (22912,vmProc22912), (23728,vmProc23728), (24448,vmProc24448), (24792,vmProc24792), (25128,vmProc25128), (25420,vmProc25420), (25576,vmProc25576), (25720,vmProc25720), (25840,vmProc25840), (25980,vmProc25980), (26036,vmProc26036), (26304,vmProc26304), (27068,vmProc27068), (28556,vmProc28556), (28676,vmProc28676), (29156,vmProc29156), (29360,vmProc29360), (29496,vmProc29496), (29620,vmProc29620), (29804,vmProc29804), (29924,vmProc29924), (30204,vmProc30204), (30344,vmProc30344), (30620,vmProc30620), (30896,vmProc30896), (31092,vmProc31092), (31344,vmProc31344), (31412,vmProc31412), (31936,vmProc31936), (32228,vmProc32228), (32756,vmProc32756), (32972,vmProc32972), (33176,vmProc33176), (33240,vmProc33240), (33296,vmProc33296), (33712,vmProc33712), (33856,vmProc33856), (34084,vmProc34084), (34332,vmProc34332), (34588,vmProc34588), (34804,vmProc34804), (35032,vmProc35032), (35536,vmProc35536), (35652,vmProc35652), (35836,vmProc35836), (36312,vmProc36312), (36496,vmProc36496), (36712,vmProc36712), (36920,vmProc36920), (37176,vmProc37176), (37848,vmProc37848), (38004,vmProc38004), (38064,vmProc38064), (38508,vmProc38508), (38928,vmProc38928), (39536,vmProc39536), (39792,vmProc39792), (39972,vmProc39972), (40160,vmProc40160), (40272,vmProc40272), (40800,vmProc40800), (41076,vmProc41076), (41320,vmProc41320), (42624,vmProc42624), (42824,vmProc42824), (42940,vmProc42940), (43320,vmProc43320), (43436,vmProc43436), (43572,vmProc43572), (43712,vmProc43712), (43784,vmProc43784), (43948,vmProc43948), (45028,vmProc45028), (45260,vmProc45260), (45748,vmProc45748), (45896,vmProc45896), (46204,vmProc46204), (46812,vmProc46812), (47068,vmProc47068), (47312,vmProc47312), (48140,vmProc48140), (48700,vmProc48700), (49256,vmProc49256), (49544,vmProc49544), (49616,vmProc49616), (50008,vmProc50008), (50392,vmProc50392), (50596,vmProc50596), (51468,vmProc51468), (51688,vmProc51688), (51820,vmProc51820), (52388,vmProc52388), (52848,vmProc52848), (53420,vmProc53420), (53664,vmProc53664), (53728,vmProc53728), (53940,vmProc53940), (54216,vmProc54216), (54612,vmProc54612), (54780,vmProc54780), (55024,vmProc55024), (55100,vmProc55100), (55612,vmProc55612), (55892,vmProc55892), (56096,vmProc56096), (56216,vmProc56216), (56356,vmProc56356), (56624,vmProc56624), (56744,vmProc56744), (56860,vmProc56860), (57688,vmProc57688), (57796,vmProc57796), (58300,vmProc58300), (58408,vmProc58408), (58956,vmProc58956), (59124,vmProc59124), (59216,vmProc59216), (59548,vmProc59548), (59852,vmProc59852), (60232,vmProc60232), (60372,vmProc60372), (60880,vmProc60880), (61356,vmProc61356), (61596,vmProc61596), (61884,vmProc61884), (62976,vmProc62976), (63448,vmProc63448), (64308,vmProc64308), (65412,vmProc65412), (66108,vmProc66108), (66456,vmProc66456), (66916,vmProc66916), (67136,vmProc67136), (67440,vmProc67440), (67552,vmProc67552), (67760,vmProc67760), (67880,vmProc67880), (68000,vmProc68000), (68144,vmProc68144), (69020,vmProc69020), (69732,vmProc69732), (70156,vmProc70156), (70872,vmProc70872), (71368,vmProc71368)]
theorem checked_program (resume : Nat → Nat → Word) (depth : Nat) (sp lr : Word)
    (target : Nat) (args : List Word) :
    enter compiled resume depth sp lr target args =
      (invoke expected depth target args).map (fun v => (v,lr,sp)) :=
  linked_correct compiled resume depth sp lr target args
#print axioms checked_program
end BAIFAIProver.Arm64
