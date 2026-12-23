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

def native0 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 97 []), .pair .eq (.ldr 1) (.wide 119 []), .pair .eq (.ldr 0) (.wide 113 []), .pair .eq (.ldr 0) (.wide 108 []), .sel (.ldr 5) (.wide 1 []) (.ldr 6), .sel (.ldr 3) (.ldr 4) (.ldr 7), .pair .eq (.ldr 0) (.wide 97 []), .pair .eq (.ldr 1) (.wide 114 []), .pair .eq (.ldr 0) (.wide 112 []), .pair .eq (.ldr 1) (.wide 108 []), .sel (.ldr 11) (.ldr 12) (.wide 0 []), .sel (.ldr 9) (.ldr 10) (.ldr 13), .pair .eq (.ldr 0) (.wide 115 []), .pair .eq (.ldr 0) (.wide 112 []), .pair .eq (.ldr 2) (.wide 111 []), .sel (.ldr 16) (.ldr 17) (.wide 0 []), .sel (.ldr 15) (.wide 1 []) (.ldr 18), .pair .eq (.ldr 0) (.wide 109 []), .pair .eq (.ldr 0) (.wide 97 []), .pair .eq (.ldr 1) (.wide 99 []), .pair .eq (.ldr 0) (.wide 112 []), .pair .eq (.ldr 2) (.wide 116 []), .sel (.ldr 23) (.ldr 24) (.wide 0 []), .sel (.ldr 21) (.ldr 22) (.ldr 25), .sel (.ldr 20) (.wide 1 []) (.ldr 26), .sel (.ldr 27) (.wide 5 []) (.wide 1 []), .sel (.ldr 19) (.wide 4 []) (.ldr 28), .sel (.ldr 14) (.wide 3 []) (.ldr 29), .sel (.ldr 8) (.wide 2 []) (.ldr 30)]
def source0 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 97), .pair .eq (.ref 1) (.imm 119), .pair .eq (.ref 0) (.imm 113), .pair .eq (.ref 0) (.imm 108), .sel (.ref 5) (.imm 1) (.ref 6), .sel (.ref 3) (.ref 4) (.ref 7), .pair .eq (.ref 0) (.imm 97), .pair .eq (.ref 1) (.imm 114), .pair .eq (.ref 0) (.imm 112), .pair .eq (.ref 1) (.imm 108), .sel (.ref 11) (.ref 12) (.imm 0), .sel (.ref 9) (.ref 10) (.ref 13), .pair .eq (.ref 0) (.imm 115), .pair .eq (.ref 0) (.imm 112), .pair .eq (.ref 2) (.imm 111), .sel (.ref 16) (.ref 17) (.imm 0), .sel (.ref 15) (.imm 1) (.ref 18), .pair .eq (.ref 0) (.imm 109), .pair .eq (.ref 0) (.imm 97), .pair .eq (.ref 1) (.imm 99), .pair .eq (.ref 0) (.imm 112), .pair .eq (.ref 2) (.imm 116), .sel (.ref 23) (.ref 24) (.imm 0), .sel (.ref 21) (.ref 22) (.ref 25), .sel (.ref 20) (.imm 1) (.ref 26), .sel (.ref 27) (.imm 5) (.imm 1), .sel (.ref 19) (.imm 4) (.ref 28), .sel (.ref 14) (.imm 3) (.ref 29), .sel (.ref 8) (.imm 2) (.ref 30)]
def machineProc0 : Proc Load := ⟨3, native0, (.ldr 31), 272⟩
def vmProc0 : Proc Arg := ⟨3, source0, (.ref 31), 272⟩
theorem checked0 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native0 (.ldr 31) =
      (vm calls (.ref 31) source0 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native0 (.ldr 31)
    source0 (.ref 31) rfl rfl
#print axioms checked0

def native668 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 0 []), .pair .gt (.ldr 0) (.wide 5 []), .sel (.ldr 2) (.wide 5 []) (.ldr 0), .sel (.ldr 1) (.wide 0 []) (.ldr 3), .pair .shl (.wide 100 []) (.ldr 4)]
def source668 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 0), .pair .gt (.ref 0) (.imm 5), .sel (.ref 2) (.imm 5) (.ref 0), .sel (.ref 1) (.imm 0) (.ref 3), .pair .shl (.imm 100) (.ref 4)]
def machineProc668 : Proc Load := ⟨1, native668, (.ldr 5), 64⟩
def vmProc668 : Proc Arg := ⟨1, source668, (.ref 5), 64⟩
theorem checked668 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native668 (.ldr 5) =
      (vm calls (.ref 5) source668 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native668 (.ldr 5)
    source668 (.ref 5) rfl rfl
#print axioms checked668

def native800 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 4095⟩, ⟨2, 65532⟩, ⟨3, 4095⟩])]
def source800 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 1152921487695413247)]
def machineProc800 : Proc Load := ⟨1, native800, (.ldr 1), 32⟩
def vmProc800 : Proc Arg := ⟨1, source800, (.ref 1), 32⟩
theorem checked800 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native800 (.ldr 1) =
      (vm calls (.ref 1) source800 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native800 (.ldr 1)
    source800 (.ref 1) rfl rfl
#print axioms checked800

def native856 : List (Row Load) := [.call 32436 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .call 32436 [(.wide 404 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .call 32436 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .pair .eq (.ldr 0) (.wide 7 []), .pair .eq (.ldr 1) (.wide 4 []), .call 33216 [(.wide 200 []), (.wide 25 []), (.wide 1 []), (.ldr 3)], .pair .eq (.ldr 1) (.wide 1 []), .call 33216 [(.wide 200 []), (.wide 26 []), (.wide 1 []), (.ldr 3)], .call 33216 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 9) (.ldr 10) (.ldr 11), .sel (.ldr 7) (.ldr 8) (.ldr 12), .pair .eq (.ldr 0) (.wide 8 []), .pair .eq (.ldr 1) (.wide 4 []), .call 33216 [(.wide 200 []), (.wide 27 []), (.wide 1 []), (.ldr 3)], .call 33216 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 15) (.ldr 16) (.ldr 17), .pair .eq (.ldr 0) (.wide 9 []), .pair .eq (.ldr 1) (.wide 3 []), .call 33216 [(.wide 200 []), (.wide 28 []), (.wide 1 []), (.ldr 3)], .call 33216 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 20) (.ldr 21) (.ldr 22), .call 33216 [(.wide 404 []), (.wide 3 []), (.wide 1 []), (.ldr 4)], .sel (.ldr 19) (.ldr 23) (.ldr 24), .sel (.ldr 14) (.ldr 18) (.ldr 25), .sel (.ldr 6) (.ldr 13) (.ldr 26)]
def source856 : List (Row Arg) := [.call 32436 [(.imm 200), (.imm 1), (.imm 1), (.ref 2)], .call 32436 [(.imm 404), (.imm 1), (.imm 1), (.ref 2)], .call 32436 [(.imm 405), (.imm 1), (.imm 1), (.ref 2)], .pair .eq (.ref 0) (.imm 7), .pair .eq (.ref 1) (.imm 4), .call 33216 [(.imm 200), (.imm 25), (.imm 1), (.ref 3)], .pair .eq (.ref 1) (.imm 1), .call 33216 [(.imm 200), (.imm 26), (.imm 1), (.ref 3)], .call 33216 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 9) (.ref 10) (.ref 11), .sel (.ref 7) (.ref 8) (.ref 12), .pair .eq (.ref 0) (.imm 8), .pair .eq (.ref 1) (.imm 4), .call 33216 [(.imm 200), (.imm 27), (.imm 1), (.ref 3)], .call 33216 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 15) (.ref 16) (.ref 17), .pair .eq (.ref 0) (.imm 9), .pair .eq (.ref 1) (.imm 3), .call 33216 [(.imm 200), (.imm 28), (.imm 1), (.ref 3)], .call 33216 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 20) (.ref 21) (.ref 22), .call 33216 [(.imm 404), (.imm 3), (.imm 1), (.ref 4)], .sel (.ref 19) (.ref 23) (.ref 24), .sel (.ref 14) (.ref 18) (.ref 25), .sel (.ref 6) (.ref 13) (.ref 26)]
def machineProc856 : Proc Load := ⟨3, native856, (.ldr 27), 240⟩
def vmProc856 : Proc Arg := ⟨3, source856, (.ref 27), 240⟩
theorem checked856 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native856 (.ldr 27) =
      (vm calls (.ref 27) source856 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native856 (.ldr 27)
    source856 (.ref 27) rfl rfl
#print axioms checked856

def native1508 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .ushr (.ldr 7) (.wide 2 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 7) (.wide 1 []), .pair .bit_and (.ldr 10) (.wide 1 []), .pair .ushr (.ldr 7) (.wide 0 []), .pair .bit_and (.ldr 12) (.wide 1 []), .pair .ushr (.ldr 7) (.wide 4 []), .pair .bit_and (.ldr 14) (.wide 1 []), .pair .eq (.ldr 15) (.wide 1 []), .call 38120 [(.ldr 7), (.ldr 1), (.ldr 3)], .sel (.ldr 16) (.ldr 17) (.wide 1 []), .call 38120 [(.ldr 7), (.ldr 1), (.ldr 3)], .pair .eq (.ldr 13) (.wide 1 []), .pair .shl (.wide 3 []) (.wide 8 []), .pair .eq (.ldr 15) (.wide 1 []), .sel (.ldr 22) (.wide 0 []) (.wide 3 []), .sel (.ldr 20) (.ldr 21) (.ldr 23), .pair .eq (.ldr 9) (.wide 1 []), .pair .eq (.ldr 11) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .pair .shl (.wide 3 []) (.wide 8 []), .pair .bit_or (.ldr 5) (.ldr 28), .pair .shl (.wide 1 []) (.wide 8 []), .sel (.ldr 27) (.ldr 29) (.ldr 30), .pair .eq (.ldr 5) (.wide 1 []), .pair .eq (.ldr 5) (.wide 2 []), .sel (.ldr 33) (.ldr 19) (.ldr 24), .sel (.ldr 32) (.ldr 18) (.ldr 34), .sel (.ldr 26) (.ldr 31) (.ldr 35), .sel (.ldr 25) (.wide 0 []) (.ldr 36)]
def source1508 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 6) (.imm 255), .pair .ushr (.ref 7) (.imm 2), .pair .bit_and (.ref 8) (.imm 1), .pair .ushr (.ref 7) (.imm 1), .pair .bit_and (.ref 10) (.imm 1), .pair .ushr (.ref 7) (.imm 0), .pair .bit_and (.ref 12) (.imm 1), .pair .ushr (.ref 7) (.imm 4), .pair .bit_and (.ref 14) (.imm 1), .pair .eq (.ref 15) (.imm 1), .call 38120 [(.ref 7), (.ref 1), (.ref 3)], .sel (.ref 16) (.ref 17) (.imm 1), .call 38120 [(.ref 7), (.ref 1), (.ref 3)], .pair .eq (.ref 13) (.imm 1), .pair .shl (.imm 3) (.imm 8), .pair .eq (.ref 15) (.imm 1), .sel (.ref 22) (.imm 0) (.imm 3), .sel (.ref 20) (.ref 21) (.ref 23), .pair .eq (.ref 9) (.imm 1), .pair .eq (.ref 11) (.imm 1), .pair .eq (.ref 2) (.imm 1), .pair .shl (.imm 3) (.imm 8), .pair .bit_or (.ref 5) (.ref 28), .pair .shl (.imm 1) (.imm 8), .sel (.ref 27) (.ref 29) (.ref 30), .pair .eq (.ref 5) (.imm 1), .pair .eq (.ref 5) (.imm 2), .sel (.ref 33) (.ref 19) (.ref 24), .sel (.ref 32) (.ref 18) (.ref 34), .sel (.ref 26) (.ref 31) (.ref 35), .sel (.ref 25) (.imm 0) (.ref 36)]
def machineProc1508 : Proc Load := ⟨4, native1508, (.ldr 37), 320⟩
def vmProc1508 : Proc Arg := ⟨4, source1508, (.ref 37), 320⟩
theorem checked1508 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 320 native1508 (.ldr 37) =
      (vm calls (.ref 37) source1508 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 320 native1508 (.ldr 37)
    source1508 (.ref 37) rfl rfl
#print axioms checked1508

def native2204 : List (Row Load) := [.pair .ge (.ldr 2) (.wide 1 []), .pair .le (.ldr 2) (.wide 4 []), .sel (.ldr 3) (.ldr 4) (.wide 0 []), .pair .ge (.ldr 1) (.wide 128 []), .pair .le (.ldr 1) (.wide 6144 []), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .eq (.ldr 0) (.wide 0 []), .sel (.ldr 8) (.wide 200 []) (.wide 400 []), .sel (.ldr 5) (.ldr 10) (.wide 400 []), .sel (.ldr 9) (.wide 401 []) (.ldr 11)]
def source2204 : List (Row Arg) := [.pair .ge (.ref 2) (.imm 1), .pair .le (.ref 2) (.imm 4), .sel (.ref 3) (.ref 4) (.imm 0), .pair .ge (.ref 1) (.imm 128), .pair .le (.ref 1) (.imm 6144), .sel (.ref 6) (.ref 7) (.imm 0), .pair .eq (.ref 0) (.imm 0), .sel (.ref 8) (.imm 200) (.imm 400), .sel (.ref 5) (.ref 10) (.imm 400), .sel (.ref 9) (.imm 401) (.ref 11)]
def machineProc2204 : Proc Load := ⟨3, native2204, (.ldr 12), 112⟩
def vmProc2204 : Proc Arg := ⟨3, source2204, (.ref 12), 112⟩
theorem checked2204 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native2204 (.ldr 12) =
      (vm calls (.ref 12) source2204 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native2204 (.ldr 12)
    source2204 (.ref 12) rfl rfl
#print axioms checked2204

def native2460 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 16383⟩]), .pair .bit_or (.ldr 1) (.wide 0 [⟨3, 16384⟩])]
def source2460 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4611686018427387903), .pair .bit_or (.ref 1) (.imm 4611686018427387904)]
def machineProc2460 : Proc Load := ⟨1, native2460, (.ldr 2), 32⟩
def vmProc2460 : Proc Arg := ⟨1, source2460, (.ref 2), 32⟩
theorem checked2460 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native2460 (.ldr 2) =
      (vm calls (.ref 2) source2460 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native2460 (.ldr 2)
    source2460 (.ref 2) rfl rfl
#print axioms checked2460

def native2536 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 26 []), .pair .bit_and (.ldr 2) (.wide 63 []), .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 1023⟩]), .pair .bit_and (.ldr 4) (.wide 4095 []), .pair .shl (.ldr 5) (.wide 10 []), .pair .ushr (.ldr 4) (.wide 5 []), .pair .bit_and (.ldr 7) (.wide 4095 []), .pair .shl (.ldr 8) (.wide 10 []), .pair .bit_and (.ldr 4) (.wide 31 []), .pair .bit_or (.ldr 9) (.ldr 10), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 127⟩]), .pair .wsub (.ldr 4) (.ldr 1), .pair .bit_and (.ldr 13) (.wide 65535 [⟨1, 1023⟩]), .pair .bit_and (.ldr 4) (.wide 15 []), .pair .bit_xor (.ldr 15) (.wide 1 []), .pair .shl (.ldr 16) (.wide 12 []), .pair .eq (.ldr 3) (.wide 14 []), .pair .eq (.ldr 3) (.wide 15 []), .pair .eq (.ldr 3) (.wide 16 []), .pair .eq (.ldr 3) (.wide 17 []), .pair .eq (.ldr 3) (.wide 18 []), .pair .eq (.ldr 3) (.wide 19 []), .pair .eq (.ldr 3) (.wide 20 []), .pair .eq (.ldr 3) (.wide 21 []), .pair .eq (.ldr 3) (.wide 22 []), .sel (.ldr 26) (.wide 9513 [⟨1, 39626⟩]) (.wide 0 []), .sel (.ldr 25) (.wide 10537 [⟨1, 39626⟩]) (.ldr 27), .sel (.ldr 24) (.wide 8489 [⟨1, 39626⟩]) (.ldr 28), .sel (.ldr 23) (.wide 32041 [⟨1, 39690⟩]) (.ldr 29), .sel (.ldr 22) (.wide 297 [⟨1, 51978⟩]) (.ldr 30), .sel (.ldr 21) (.wide 297 [⟨1, 35594⟩]) (.ldr 31), .sel (.ldr 20) (.wide 297 [⟨1, 51722⟩]) (.ldr 32), .sel (.ldr 19) (.wide 297 [⟨1, 43530⟩]) (.ldr 33), .sel (.ldr 18) (.wide 297 [⟨1, 35338⟩]) (.ldr 34), .pair .eq (.ldr 3) (.wide 7 []), .pair .bit_or (.wide 0 [⟨1, 37888⟩]) (.ldr 14), .pair .eq (.ldr 3) (.wide 8 []), .pair .eq (.ldr 3) (.wide 9 []), .pair .eq (.ldr 3) (.wide 10 []), .pair .eq (.ldr 3) (.wide 11 []), .pair .eq (.ldr 3) (.wide 12 []), .pair .bit_or (.wide 2025 [⟨1, 39583⟩]) (.ldr 17), .pair .eq (.ldr 3) (.wide 13 []), .sel (.ldr 44) (.wide 960 [⟨1, 54879⟩]) (.ldr 35), .sel (.ldr 42) (.ldr 43) (.ldr 45), .sel (.ldr 41) (.wide 319 [⟨1, 60170⟩]) (.ldr 46), .sel (.ldr 40) (.wide 4425 [⟨1, 39563⟩]) (.ldr 47), .sel (.ldr 39) (.wide 319 [⟨1, 61696⟩]) (.ldr 48), .sel (.ldr 38) (.wide 1001 [⟨1, 43520⟩]) (.ldr 49), .sel (.ldr 36) (.ldr 37) (.ldr 50), .pair .eq (.ldr 3) (.wide 1 []), .pair .bit_or (.wide 1023 [⟨1, 53504⟩]) (.ldr 6), .pair .eq (.ldr 3) (.wide 2 []), .pair .bit_or (.wide 1023 [⟨1, 37120⟩]) (.ldr 6), .pair .eq (.ldr 3) (.wide 3 []), .pair .bit_or (.wide 992 [⟨1, 63744⟩]) (.ldr 11), .pair .eq (.ldr 3) (.wide 4 []), .pair .bit_or (.wide 992 [⟨1, 63808⟩]) (.ldr 11), .pair .eq (.ldr 3) (.wide 5 []), .pair .bit_or (.wide 0 [⟨1, 53888⟩]) (.ldr 12), .pair .eq (.ldr 3) (.wide 6 []), .pair .bit_or (.wide 0 [⟨1, 62080⟩]) (.ldr 12), .sel (.ldr 62) (.ldr 63) (.ldr 51), .sel (.ldr 60) (.ldr 61) (.ldr 64), .sel (.ldr 58) (.ldr 59) (.ldr 65), .sel (.ldr 56) (.ldr 57) (.ldr 66), .sel (.ldr 54) (.ldr 55) (.ldr 67), .sel (.ldr 52) (.ldr 53) (.ldr 68)]
def source2536 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 26), .pair .bit_and (.ref 2) (.imm 63), .pair .bit_and (.ref 0) (.imm 67108863), .pair .bit_and (.ref 4) (.imm 4095), .pair .shl (.ref 5) (.imm 10), .pair .ushr (.ref 4) (.imm 5), .pair .bit_and (.ref 7) (.imm 4095), .pair .shl (.ref 8) (.imm 10), .pair .bit_and (.ref 4) (.imm 31), .pair .bit_or (.ref 9) (.ref 10), .pair .bit_and (.ref 4) (.imm 8388607), .pair .wsub (.ref 4) (.ref 1), .pair .bit_and (.ref 13) (.imm 67108863), .pair .bit_and (.ref 4) (.imm 15), .pair .bit_xor (.ref 15) (.imm 1), .pair .shl (.ref 16) (.imm 12), .pair .eq (.ref 3) (.imm 14), .pair .eq (.ref 3) (.imm 15), .pair .eq (.ref 3) (.imm 16), .pair .eq (.ref 3) (.imm 17), .pair .eq (.ref 3) (.imm 18), .pair .eq (.ref 3) (.imm 19), .pair .eq (.ref 3) (.imm 20), .pair .eq (.ref 3) (.imm 21), .pair .eq (.ref 3) (.imm 22), .sel (.ref 26) (.imm 2596939049) (.imm 0), .sel (.ref 25) (.imm 2596940073) (.ref 27), .sel (.ref 24) (.imm 2596938025) (.ref 28), .sel (.ref 23) (.imm 2601155881) (.ref 29), .sel (.ref 22) (.imm 3406430505) (.ref 30), .sel (.ref 21) (.imm 2332688681) (.ref 31), .sel (.ref 20) (.imm 3389653289) (.ref 32), .sel (.ref 19) (.imm 2852782377) (.ref 33), .sel (.ref 18) (.imm 2315911465) (.ref 34), .pair .eq (.ref 3) (.imm 7), .pair .bit_or (.imm 2483027968) (.ref 14), .pair .eq (.ref 3) (.imm 8), .pair .eq (.ref 3) (.imm 9), .pair .eq (.ref 3) (.imm 10), .pair .eq (.ref 3) (.imm 11), .pair .eq (.ref 3) (.imm 12), .pair .bit_or (.imm 2594113513) (.ref 17), .pair .eq (.ref 3) (.imm 13), .sel (.ref 44) (.imm 3596551104) (.ref 35), .sel (.ref 42) (.ref 43) (.ref 45), .sel (.ref 41) (.imm 3943301439) (.ref 46), .sel (.ref 40) (.imm 2592805193) (.ref 47), .sel (.ref 39) (.imm 4043309375) (.ref 48), .sel (.ref 38) (.imm 2852127721) (.ref 49), .sel (.ref 36) (.ref 37) (.ref 50), .pair .eq (.ref 3) (.imm 1), .pair .bit_or (.imm 3506439167) (.ref 6), .pair .eq (.ref 3) (.imm 2), .pair .bit_or (.imm 2432697343) (.ref 6), .pair .eq (.ref 3) (.imm 3), .pair .bit_or (.imm 4177527776) (.ref 11), .pair .eq (.ref 3) (.imm 4), .pair .bit_or (.imm 4181722080) (.ref 11), .pair .eq (.ref 3) (.imm 5), .pair .bit_or (.imm 3531603968) (.ref 12), .pair .eq (.ref 3) (.imm 6), .pair .bit_or (.imm 4068474880) (.ref 12), .sel (.ref 62) (.ref 63) (.ref 51), .sel (.ref 60) (.ref 61) (.ref 64), .sel (.ref 58) (.ref 59) (.ref 65), .sel (.ref 56) (.ref 57) (.ref 66), .sel (.ref 54) (.ref 55) (.ref 67), .sel (.ref 52) (.ref 53) (.ref 68)]
def machineProc2536 : Proc Load := ⟨2, native2536, (.ldr 69), 576⟩
def vmProc2536 : Proc Arg := ⟨2, source2536, (.ref 69), 576⟩
theorem checked2536 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 576 native2536 (.ldr 69) =
      (vm calls (.ref 69) source2536 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 576 native2536 (.ldr 69)
    source2536 (.ref 69) rfl rfl
#print axioms checked2536

def native4020 : List (Row Load) := [.pair .ge (.ldr 1) (.wide 769 []), .pair .le (.ldr 1) (.wide 772 []), .sel (.ldr 4) (.ldr 5) (.wide 0 []), .pair .gt (.ldr 2) (.wide 0 []), .pair .le (.ldr 2) (.wide 16640 []), .sel (.ldr 7) (.ldr 8) (.wide 0 []), .pair .eq (.ldr 0) (.wide 22 []), .sel (.ldr 10) (.wide 1 []) (.wide 0 []), .pair .eq (.ldr 0) (.wide 20 []), .pair .eq (.ldr 0) (.wide 23 []), .pair .eq (.ldr 0) (.wide 21 []), .sel (.ldr 14) (.wide 5 []) (.wide 0 []), .sel (.ldr 13) (.wide 3 []) (.ldr 15), .sel (.ldr 12) (.wide 2 []) (.ldr 16), .pair .eq (.ldr 0) (.wide 20 []), .pair .eq (.ldr 0) (.wide 23 []), .pair .eq (.ldr 0) (.wide 21 []), .sel (.ldr 20) (.wide 5 []) (.wide 0 []), .sel (.ldr 19) (.wide 4 []) (.ldr 21), .sel (.ldr 18) (.wide 2 []) (.ldr 22), .pair .eq (.ldr 3) (.wide 0 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 3) (.wide 2 []), .sel (.ldr 26) (.ldr 23) (.wide 0 []), .sel (.ldr 25) (.ldr 17) (.ldr 27), .sel (.ldr 24) (.ldr 11) (.ldr 28), .sel (.ldr 9) (.ldr 29) (.wide 0 []), .sel (.ldr 6) (.ldr 30) (.wide 0 [])]
def source4020 : List (Row Arg) := [.pair .ge (.ref 1) (.imm 769), .pair .le (.ref 1) (.imm 772), .sel (.ref 4) (.ref 5) (.imm 0), .pair .gt (.ref 2) (.imm 0), .pair .le (.ref 2) (.imm 16640), .sel (.ref 7) (.ref 8) (.imm 0), .pair .eq (.ref 0) (.imm 22), .sel (.ref 10) (.imm 1) (.imm 0), .pair .eq (.ref 0) (.imm 20), .pair .eq (.ref 0) (.imm 23), .pair .eq (.ref 0) (.imm 21), .sel (.ref 14) (.imm 5) (.imm 0), .sel (.ref 13) (.imm 3) (.ref 15), .sel (.ref 12) (.imm 2) (.ref 16), .pair .eq (.ref 0) (.imm 20), .pair .eq (.ref 0) (.imm 23), .pair .eq (.ref 0) (.imm 21), .sel (.ref 20) (.imm 5) (.imm 0), .sel (.ref 19) (.imm 4) (.ref 21), .sel (.ref 18) (.imm 2) (.ref 22), .pair .eq (.ref 3) (.imm 0), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 3) (.imm 2), .sel (.ref 26) (.ref 23) (.imm 0), .sel (.ref 25) (.ref 17) (.ref 27), .sel (.ref 24) (.ref 11) (.ref 28), .sel (.ref 9) (.ref 29) (.imm 0), .sel (.ref 6) (.ref 30) (.imm 0)]
def machineProc4020 : Proc Load := ⟨4, native4020, (.ldr 31), 272⟩
def vmProc4020 : Proc Arg := ⟨4, source4020, (.ref 31), 272⟩
theorem checked4020 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native4020 (.ldr 31) =
      (vm calls (.ref 31) source4020 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native4020 (.ldr 31)
    source4020 (.ref 31) rfl rfl
#print axioms checked4020

def native4676 : List (Row Load) := [.pair .wmul (.ldr 1) (.wide 38 []), .pair .wadd (.ldr 0) (.ldr 2)]
def source4676 : List (Row Arg) := [.pair .wmul (.ref 1) (.imm 38), .pair .wadd (.ref 0) (.ref 2)]
def machineProc4676 : Proc Load := ⟨2, native4676, (.ldr 3), 48⟩
def vmProc4676 : Proc Arg := ⟨2, source4676, (.ref 3), 48⟩
theorem checked4676 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native4676 (.ldr 3) =
      (vm calls (.ref 3) source4676 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native4676 (.ldr 3)
    source4676 (.ref 3) rfl rfl
#print axioms checked4676

def native4740 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 32767 []), .pair .wadd (.ldr 1) (.wide 1 []), .pair .bit_and (.ldr 2) (.wide 32767 []), .pair .eq (.ldr 3) (.wide 0 []), .sel (.ldr 4) (.wide 1 []) (.ldr 3)]
def source4740 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 32767), .pair .wadd (.ref 1) (.imm 1), .pair .bit_and (.ref 2) (.imm 32767), .pair .eq (.ref 3) (.imm 0), .sel (.ref 4) (.imm 1) (.ref 3)]
def machineProc4740 : Proc Load := ⟨1, native4740, (.ldr 5), 64⟩
def vmProc4740 : Proc Arg := ⟨1, source4740, (.ref 5), 64⟩
theorem checked4740 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native4740 (.ldr 5) =
      (vm calls (.ref 5) source4740 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native4740 (.ldr 5)
    source4740 (.ref 5) rfl rfl
#print axioms checked4740

def native4860 : List (Row Load) := [.pair .ushr (.ldr 1) (.wide 26 []), .pair .wmul (.ldr 2) (.wide 5 []), .pair .wadd (.ldr 0) (.ldr 3)]
def source4860 : List (Row Arg) := [.pair .ushr (.ref 1) (.imm 26), .pair .wmul (.ref 2) (.imm 5), .pair .wadd (.ref 0) (.ref 3)]
def machineProc4860 : Proc Load := ⟨2, native4860, (.ldr 4), 48⟩
def vmProc4860 : Proc Arg := ⟨2, source4860, (.ref 4), 48⟩
theorem checked4860 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native4860 (.ldr 4) =
      (vm calls (.ref 4) source4860 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native4860 (.ldr 4)
    source4860 (.ref 4) rfl rfl
#print axioms checked4860

def native4940 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 3) (.wide 0 []), .pair .eq (.ldr 2) (.ldr 3), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 5) (.wide 1 []) (.ldr 7), .sel (.ldr 4) (.wide 1 []) (.ldr 8)]
def source4940 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .eq (.ref 2) (.imm 4294967295), .pair .eq (.ref 3) (.imm 0), .pair .eq (.ref 2) (.ref 3), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 5) (.imm 1) (.ref 7), .sel (.ref 4) (.imm 1) (.ref 8)]
def machineProc4940 : Proc Load := ⟨2, native4940, (.ldr 9), 96⟩
def vmProc4940 : Proc Arg := ⟨2, source4940, (.ref 9), 96⟩
theorem checked4940 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native4940 (.ldr 9) =
      (vm calls (.ref 9) source4940 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native4940 (.ldr 9)
    source4940 (.ref 9) rfl rfl
#print axioms checked4940

def native5148 : List (Row Load) := [.pair .bit_and (.ldr 2) (.wide 1 []), .pair .wsub (.wide 0 []) (.ldr 3), .pair .bit_xor (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 4) (.ldr 5), .pair .bit_xor (.ldr 0) (.ldr 6)]
def source5148 : List (Row Arg) := [.pair .bit_and (.ref 2) (.imm 1), .pair .wsub (.imm 0) (.ref 3), .pair .bit_xor (.ref 0) (.ref 1), .pair .bit_and (.ref 4) (.ref 5), .pair .bit_xor (.ref 0) (.ref 6)]
def machineProc5148 : Proc Load := ⟨3, native5148, (.ldr 7), 80⟩
def vmProc5148 : Proc Arg := ⟨3, source5148, (.ref 7), 80⟩
theorem checked5148 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native5148 (.ldr 7) =
      (vm calls (.ref 7) source5148 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native5148 (.ldr 7)
    source5148 (.ref 7) rfl rfl
#print axioms checked5148

def native5264 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 255 []), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .eq (.ldr 3) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 1 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .eq (.ldr 6) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 2 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .eq (.ldr 9) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 3 []), .pair .bit_and (.ldr 11) (.wide 1 []), .pair .eq (.ldr 12) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 4 []), .pair .bit_and (.ldr 14) (.wide 1 []), .pair .eq (.ldr 15) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 5 []), .pair .bit_and (.ldr 17) (.wide 1 []), .pair .eq (.ldr 18) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 6 []), .pair .bit_and (.ldr 20) (.wide 1 []), .pair .eq (.ldr 21) (.wide 0 []), .pair .ushr (.ldr 1) (.wide 7 []), .pair .bit_and (.ldr 23) (.wide 1 []), .pair .eq (.ldr 24) (.wide 0 []), .sel (.ldr 25) (.wide 7 []) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .sel (.ldr 22) (.wide 6 []) (.ldr 26), .sel (.ldr 19) (.wide 5 []) (.ldr 27), .sel (.ldr 16) (.wide 4 []) (.ldr 28), .sel (.ldr 13) (.wide 3 []) (.ldr 29), .sel (.ldr 10) (.wide 2 []) (.ldr 30), .sel (.ldr 7) (.wide 1 []) (.ldr 31), .sel (.ldr 4) (.wide 0 []) (.ldr 32)]
def source5264 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 255), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 2) (.imm 1), .pair .eq (.ref 3) (.imm 0), .pair .ushr (.ref 1) (.imm 1), .pair .bit_and (.ref 5) (.imm 1), .pair .eq (.ref 6) (.imm 0), .pair .ushr (.ref 1) (.imm 2), .pair .bit_and (.ref 8) (.imm 1), .pair .eq (.ref 9) (.imm 0), .pair .ushr (.ref 1) (.imm 3), .pair .bit_and (.ref 11) (.imm 1), .pair .eq (.ref 12) (.imm 0), .pair .ushr (.ref 1) (.imm 4), .pair .bit_and (.ref 14) (.imm 1), .pair .eq (.ref 15) (.imm 0), .pair .ushr (.ref 1) (.imm 5), .pair .bit_and (.ref 17) (.imm 1), .pair .eq (.ref 18) (.imm 0), .pair .ushr (.ref 1) (.imm 6), .pair .bit_and (.ref 20) (.imm 1), .pair .eq (.ref 21) (.imm 0), .pair .ushr (.ref 1) (.imm 7), .pair .bit_and (.ref 23) (.imm 1), .pair .eq (.ref 24) (.imm 0), .sel (.ref 25) (.imm 7) (.imm 18446744073709551615), .sel (.ref 22) (.imm 6) (.ref 26), .sel (.ref 19) (.imm 5) (.ref 27), .sel (.ref 16) (.imm 4) (.ref 28), .sel (.ref 13) (.imm 3) (.ref 29), .sel (.ref 10) (.imm 2) (.ref 30), .sel (.ref 7) (.imm 1) (.ref 31), .sel (.ref 4) (.imm 0) (.ref 32)]
def machineProc5264 : Proc Load := ⟨1, native5264, (.ldr 33), 288⟩
def vmProc5264 : Proc Arg := ⟨1, source5264, (.ref 33), 288⟩
theorem checked5264 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 288 native5264 (.ldr 33) =
      (vm calls (.ref 33) source5264 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 288 native5264 (.ldr 33)
    source5264 (.ref 33) rfl rfl
#print axioms checked5264

def native5928 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .sel (.ldr 2) (.wide 1027 []) (.wide 2055 [])]
def source5928 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .sel (.ref 2) (.imm 1027) (.imm 2055)]
def machineProc5928 : Proc Load := ⟨2, native5928, (.ldr 3), 48⟩
def vmProc5928 : Proc Arg := ⟨2, source5928, (.ref 3), 48⟩
theorem checked5928 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native5928 (.ldr 3) =
      (vm calls (.ref 3) source5928 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native5928 (.ldr 3)
    source5928 (.ref 3) rfl rfl
#print axioms checked5928

def native6004 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 1 []), .pair .gt (.ldr 0) (.wide 15 []), .sel (.ldr 2) (.wide 0 []) (.ldr 0), .sel (.ldr 1) (.wide 0 []) (.ldr 3)]
def source6004 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 1), .pair .gt (.ref 0) (.imm 15), .sel (.ref 2) (.imm 0) (.ref 0), .sel (.ref 1) (.imm 0) (.ref 3)]
def machineProc6004 : Proc Load := ⟨1, native6004, (.ldr 4), 48⟩
def vmProc6004 : Proc Arg := ⟨1, source6004, (.ref 4), 48⟩
theorem checked6004 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native6004 (.ldr 4) =
      (vm calls (.ref 4) source6004 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native6004 (.ldr 4)
    source6004 (.ref 4) rfl rfl
#print axioms checked6004

def native6120 : List (Row Load) := [.pair .le (.ldr 0) (.wide 9 []), .pair .eq (.ldr 0) (.wide 10 []), .pair .le (.ldr 0) (.wide 12 []), .pair .le (.ldr 0) (.wide 14 []), .pair .le (.ldr 0) (.wide 16 []), .pair .eq (.ldr 0) (.wide 17 []), .pair .eq (.ldr 0) (.wide 18 []), .pair .le (.ldr 0) (.wide 20 []), .pair .eq (.ldr 0) (.wide 22 []), .pair .eq (.ldr 0) (.wide 23 []), .pair .eq (.ldr 0) (.wide 24 []), .pair .eq (.ldr 0) (.wide 25 []), .pair .eq (.ldr 0) (.wide 26 []), .sel (.ldr 13) (.wide 8 []) (.wide 255 []), .sel (.ldr 12) (.wide 2 []) (.ldr 14), .sel (.ldr 11) (.wide 64 []) (.ldr 15), .sel (.ldr 10) (.wide 32 []) (.ldr 16), .sel (.ldr 9) (.wide 8 []) (.ldr 17), .sel (.ldr 8) (.wide 128 []) (.ldr 18), .sel (.ldr 7) (.wide 16 []) (.ldr 19), .sel (.ldr 6) (.wide 32 []) (.ldr 20), .sel (.ldr 5) (.wide 2 []) (.ldr 21), .sel (.ldr 4) (.wide 4 []) (.ldr 22), .sel (.ldr 3) (.wide 163 []) (.ldr 23), .sel (.ldr 2) (.wide 128 []) (.ldr 24), .sel (.ldr 1) (.wide 1 []) (.ldr 25)]
def source6120 : List (Row Arg) := [.pair .le (.ref 0) (.imm 9), .pair .eq (.ref 0) (.imm 10), .pair .le (.ref 0) (.imm 12), .pair .le (.ref 0) (.imm 14), .pair .le (.ref 0) (.imm 16), .pair .eq (.ref 0) (.imm 17), .pair .eq (.ref 0) (.imm 18), .pair .le (.ref 0) (.imm 20), .pair .eq (.ref 0) (.imm 22), .pair .eq (.ref 0) (.imm 23), .pair .eq (.ref 0) (.imm 24), .pair .eq (.ref 0) (.imm 25), .pair .eq (.ref 0) (.imm 26), .sel (.ref 13) (.imm 8) (.imm 255), .sel (.ref 12) (.imm 2) (.ref 14), .sel (.ref 11) (.imm 64) (.ref 15), .sel (.ref 10) (.imm 32) (.ref 16), .sel (.ref 9) (.imm 8) (.ref 17), .sel (.ref 8) (.imm 128) (.ref 18), .sel (.ref 7) (.imm 16) (.ref 19), .sel (.ref 6) (.imm 32) (.ref 20), .sel (.ref 5) (.imm 2) (.ref 21), .sel (.ref 4) (.imm 4) (.ref 22), .sel (.ref 3) (.imm 163) (.ref 23), .sel (.ref 2) (.imm 128) (.ref 24), .sel (.ref 1) (.imm 1) (.ref 25)]
def machineProc6120 : Proc Load := ⟨1, native6120, (.ldr 26), 224⟩
def vmProc6120 : Proc Arg := ⟨1, source6120, (.ref 26), 224⟩
theorem checked6120 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native6120 (.ldr 26) =
      (vm calls (.ref 26) source6120 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native6120 (.ldr 26)
    source6120 (.ref 26) rfl rfl
#print axioms checked6120

def native6720 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 1023⟩])]
def source6720 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 67108863)]
def machineProc6720 : Proc Load := ⟨1, native6720, (.ldr 1), 32⟩
def vmProc6720 : Proc Arg := ⟨1, source6720, (.ref 1), 32⟩
theorem checked6720 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native6720 (.ldr 1) =
      (vm calls (.ref 1) source6720 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native6720 (.ldr 1)
    source6720 (.ref 1) rfl rfl
#print axioms checked6720

def native6768 : List (Row Load) := [.call 32320 [(.ldr 1)], .pair .eq (.ldr 4) (.wide 2 []), .sel (.ldr 5) (.wide 0 []) (.wide 1 []), .pair .bit_and (.ldr 3) (.wide 1 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 4) (.wide 2 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.ldr 10), .call 32436 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 32436 [(.wide 204 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 32436 [(.wide 401 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 32436 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .pair .eq (.ldr 4) (.wide 6 []), .call 33216 [(.wide 204 []), (.wide 19 []), (.wide 0 []), (.ldr 13)], .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 11) (.wide 1 []), .call 33216 [(.wide 200 []), (.wide 10 []), (.ldr 6), (.ldr 12)], .call 33216 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 15)], .sel (.ldr 19) (.ldr 20) (.ldr 21), .pair .eq (.ldr 2) (.wide 0 []), .call 33216 [(.wide 401 []), (.wide 11 []), (.wide 1 []), (.ldr 14)], .call 35184 [(.ldr 0), (.ldr 4), (.ldr 6), (.ldr 7)], .sel (.ldr 23) (.ldr 24) (.ldr 25), .sel (.ldr 18) (.ldr 22) (.ldr 26), .sel (.ldr 16) (.ldr 17) (.ldr 27)]
def source6768 : List (Row Arg) := [.call 32320 [(.ref 1)], .pair .eq (.ref 4) (.imm 2), .sel (.ref 5) (.imm 0) (.imm 1), .pair .bit_and (.ref 3) (.imm 1), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 4) (.imm 2), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.imm 1) (.ref 10), .call 32436 [(.imm 200), (.imm 1), (.imm 1), (.ref 7)], .call 32436 [(.imm 204), (.imm 1), (.imm 1), (.ref 7)], .call 32436 [(.imm 401), (.imm 1), (.imm 1), (.ref 7)], .call 32436 [(.imm 405), (.imm 1), (.imm 1), (.ref 7)], .pair .eq (.ref 4) (.imm 6), .call 33216 [(.imm 204), (.imm 19), (.imm 0), (.ref 13)], .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 11) (.imm 1), .call 33216 [(.imm 200), (.imm 10), (.ref 6), (.ref 12)], .call 33216 [(.imm 405), (.imm 30), (.imm 1), (.ref 15)], .sel (.ref 19) (.ref 20) (.ref 21), .pair .eq (.ref 2) (.imm 0), .call 33216 [(.imm 401), (.imm 11), (.imm 1), (.ref 14)], .call 35184 [(.ref 0), (.ref 4), (.ref 6), (.ref 7)], .sel (.ref 23) (.ref 24) (.ref 25), .sel (.ref 18) (.ref 22) (.ref 26), .sel (.ref 16) (.ref 17) (.ref 27)]
def machineProc6768 : Proc Load := ⟨4, native6768, (.ldr 28), 240⟩
def vmProc6768 : Proc Arg := ⟨4, source6768, (.ref 28), 240⟩
theorem checked6768 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native6768 (.ldr 28) =
      (vm calls (.ref 28) source6768 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native6768 (.ldr 28)
    source6768 (.ref 28) rfl rfl
#print axioms checked6768

def native7400 : List (Row Load) := [.pair .bit_and (.ldr 1) (.wide 3 []), .pair .eq (.ldr 3) (.wide 3 []), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 5) (.wide 32767 []), .call 4740 [(.ldr 6)], .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 7) (.wide 65535 []), .pair .shl (.ldr 9) (.wide 32 []), .pair .bit_or (.ldr 8) (.ldr 10), .pair .bit_and (.ldr 2) (.wide 255 []), .pair .bit_and (.ldr 11) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65280⟩]), .pair .bit_and (.ldr 12) (.wide 255 []), .pair .shl (.ldr 14) (.wide 48 []), .pair .bit_or (.ldr 13) (.ldr 15), .pair .bit_and (.ldr 16) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65279⟩]), .pair .bit_and (.wide 0 []) (.wide 1 []), .pair .shl (.ldr 18) (.wide 56 []), .pair .bit_or (.ldr 17) (.ldr 19), .sel (.ldr 4) (.ldr 20) (.ldr 0)]
def source7400 : List (Row Arg) := [.pair .bit_and (.ref 1) (.imm 3), .pair .eq (.ref 3) (.imm 3), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 5) (.imm 32767), .call 4740 [(.ref 6)], .pair .bit_and (.ref 0) (.imm 18446462603027808255), .pair .bit_and (.ref 7) (.imm 65535), .pair .shl (.ref 9) (.imm 32), .pair .bit_or (.ref 8) (.ref 10), .pair .bit_and (.ref 2) (.imm 255), .pair .bit_and (.ref 11) (.imm 18374967954648334335), .pair .bit_and (.ref 12) (.imm 255), .pair .shl (.ref 14) (.imm 48), .pair .bit_or (.ref 13) (.ref 15), .pair .bit_and (.ref 16) (.imm 18374686479671623679), .pair .bit_and (.imm 0) (.imm 1), .pair .shl (.ref 18) (.imm 56), .pair .bit_or (.ref 17) (.ref 19), .sel (.ref 4) (.ref 20) (.ref 0)]
def machineProc7400 : Proc Load := ⟨3, native7400, (.ldr 21), 192⟩
def vmProc7400 : Proc Arg := ⟨3, source7400, (.ref 21), 192⟩
theorem checked7400 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native7400 (.ldr 21) =
      (vm calls (.ref 21) source7400 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native7400 (.ldr 21)
    source7400 (.ref 21) rfl rfl
#print axioms checked7400

def native7784 : List (Row Load) := [.pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 4) (.ldr 5), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 2 []), .pair .eq (.ldr 1) (.wide 5 []), .sel (.ldr 9) (.wide 3 []) (.wide 0 []), .sel (.ldr 8) (.wide 2 []) (.ldr 10), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 1) (.wide 5 []), .sel (.ldr 13) (.wide 3 []) (.wide 0 []), .sel (.ldr 12) (.ldr 14) (.wide 0 []), .sel (.ldr 7) (.ldr 11) (.ldr 15), .sel (.ldr 6) (.ldr 16) (.wide 0 [])]
def source7784 : List (Row Arg) := [.pair .bit_and (.ref 2) (.imm 4294967295), .pair .bit_and (.ref 3) (.imm 4294967295), .pair .eq (.ref 4) (.ref 5), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 2), .pair .eq (.ref 1) (.imm 5), .sel (.ref 9) (.imm 3) (.imm 0), .sel (.ref 8) (.imm 2) (.ref 10), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 1) (.imm 5), .sel (.ref 13) (.imm 3) (.imm 0), .sel (.ref 12) (.ref 14) (.imm 0), .sel (.ref 7) (.ref 11) (.ref 15), .sel (.ref 6) (.ref 16) (.imm 0)]
def machineProc7784 : Proc Load := ⟨4, native7784, (.ldr 17), 160⟩
def vmProc7784 : Proc Arg := ⟨4, source7784, (.ref 17), 160⟩
theorem checked7784 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native7784 (.ldr 17) =
      (vm calls (.ref 17) source7784 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native7784 (.ldr 17)
    source7784 (.ref 17) rfl rfl
#print axioms checked7784

def native8128 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 3) (.ldr 4), .pair .bit_xor (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 7) (.ldr 5), .pair .bit_xor (.ldr 6) (.ldr 8), .pair .bit_and (.ldr 9) (.wide 65535 [⟨1, 65535⟩])]
def source8128 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .bit_and (.ref 3) (.ref 4), .pair .bit_xor (.ref 3) (.imm 4294967295), .pair .bit_and (.ref 7) (.ref 5), .pair .bit_xor (.ref 6) (.ref 8), .pair .bit_and (.ref 9) (.imm 4294967295)]
def machineProc8128 : Proc Load := ⟨3, native8128, (.ldr 10), 96⟩
def vmProc8128 : Proc Arg := ⟨3, source8128, (.ref 10), 96⟩
theorem checked8128 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native8128 (.ldr 10) =
      (vm calls (.ref 10) source8128 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native8128 (.ldr 10)
    source8128 (.ref 10) rfl rfl
#print axioms checked8128

def native8312 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 5) (.ldr 7) (.wide 0 []), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 1) (.wide 0 []), .sel (.ldr 10) (.wide 1 []) (.wide 0 []), .sel (.ldr 9) (.ldr 11) (.wide 0 []), .sel (.ldr 4) (.ldr 8) (.ldr 12), .sel (.ldr 3) (.wide 1 []) (.ldr 13)]
def source8312 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 1), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 5) (.ref 7) (.imm 0), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 1) (.imm 0), .sel (.ref 10) (.imm 1) (.imm 0), .sel (.ref 9) (.ref 11) (.imm 0), .sel (.ref 4) (.ref 8) (.ref 12), .sel (.ref 3) (.imm 1) (.ref 13)]
def machineProc8312 : Proc Load := ⟨3, native8312, (.ldr 14), 128⟩
def vmProc8312 : Proc Arg := ⟨3, source8312, (.ref 14), 128⟩
theorem checked8312 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native8312 (.ldr 14) =
      (vm calls (.ref 14) source8312 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native8312 (.ldr 14)
    source8312 (.ref 14) rfl rfl
#print axioms checked8312

def native8612 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .call 18152 [(.ldr 3)], .call 19676 [(.ldr 3), (.ldr 5), (.ldr 6)], .pair .wadd (.ldr 7) (.ldr 8), .pair .bit_and (.ldr 9) (.wide 65535 [⟨1, 65535⟩])]
def source8612 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 4294967295), .call 18152 [(.ref 3)], .call 19676 [(.ref 3), (.ref 5), (.ref 6)], .pair .wadd (.ref 7) (.ref 8), .pair .bit_and (.ref 9) (.imm 4294967295)]
def machineProc8612 : Proc Load := ⟨2, native8612, (.ldr 10), 96⟩
def vmProc8612 : Proc Arg := ⟨2, source8612, (.ref 10), 96⟩
theorem checked8612 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native8612 (.ldr 10) =
      (vm calls (.ref 10) source8612 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native8612 (.ldr 10)
    source8612 (.ref 10) rfl rfl
#print axioms checked8612

def native8812 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 20 []), .pair .bit_and (.ldr 4) (.wide 15 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 6) (.wide 15 []), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 8) (.wide 65535 []), .pair .shl (.ldr 7) (.wide 2 []), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 11) (.wide 255 []), .pair .ushr (.ldr 1) (.wide 8 []), .pair .bit_and (.ldr 13) (.wide 1 []), .call 4940 [(.ldr 2), (.ldr 3)], .pair .eq (.ldr 12) (.wide 1 []), .pair .eq (.ldr 12) (.wide 6 []), .pair .eq (.ldr 12) (.wide 17 []), .sel (.ldr 18) (.wide 17 []) (.wide 0 []), .sel (.ldr 17) (.wide 6 []) (.ldr 19), .sel (.ldr 16) (.wide 1 []) (.ldr 20), .pair .eq (.ldr 5) (.wide 4 []), .pair .ge (.ldr 7) (.wide 5 []), .pair .ge (.ldr 9) (.ldr 10), .pair .eq (.ldr 14) (.wide 1 []), .pair .eq (.ldr 15) (.wide 1 []), .sel (.ldr 26) (.ldr 21) (.wide 0 []), .sel (.ldr 25) (.ldr 27) (.wide 0 []), .sel (.ldr 24) (.ldr 28) (.wide 0 []), .sel (.ldr 23) (.ldr 29) (.wide 0 []), .sel (.ldr 22) (.ldr 30) (.wide 0 [])]
def source8812 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 20), .pair .bit_and (.ref 4) (.imm 15), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 6) (.imm 15), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 8) (.imm 65535), .pair .shl (.ref 7) (.imm 2), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 11) (.imm 255), .pair .ushr (.ref 1) (.imm 8), .pair .bit_and (.ref 13) (.imm 1), .call 4940 [(.ref 2), (.ref 3)], .pair .eq (.ref 12) (.imm 1), .pair .eq (.ref 12) (.imm 6), .pair .eq (.ref 12) (.imm 17), .sel (.ref 18) (.imm 17) (.imm 0), .sel (.ref 17) (.imm 6) (.ref 19), .sel (.ref 16) (.imm 1) (.ref 20), .pair .eq (.ref 5) (.imm 4), .pair .ge (.ref 7) (.imm 5), .pair .ge (.ref 9) (.ref 10), .pair .eq (.ref 14) (.imm 1), .pair .eq (.ref 15) (.imm 1), .sel (.ref 26) (.ref 21) (.imm 0), .sel (.ref 25) (.ref 27) (.imm 0), .sel (.ref 24) (.ref 28) (.imm 0), .sel (.ref 23) (.ref 29) (.imm 0), .sel (.ref 22) (.ref 30) (.imm 0)]
def machineProc8812 : Proc Load := ⟨4, native8812, (.ldr 31), 272⟩
def vmProc8812 : Proc Arg := ⟨4, source8812, (.ref 31), 272⟩
theorem checked8812 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native8812 (.ldr 31) =
      (vm calls (.ref 31) source8812 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native8812 (.ldr 31)
    source8812 (.ref 31) rfl rfl
#print axioms checked8812

def native9400 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .bit_and (.ldr 2) (.wide 255 []), .pair .bit_or (.ldr 5) (.ldr 7), .sel (.ldr 6) (.ldr 8) (.ldr 5), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .bit_and (.ldr 0) (.wide 65280 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 10) (.wide 255 []), .pair .shl (.ldr 12) (.wide 0 []), .pair .bit_or (.ldr 11) (.ldr 13), .pair .bit_and (.ldr 14) (.wide 255 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 9) (.wide 255 []), .pair .shl (.ldr 16) (.wide 8 []), .pair .bit_or (.ldr 15) (.ldr 17)]
def source9400 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 4) (.imm 255), .pair .eq (.ref 3) (.imm 1), .pair .bit_and (.ref 2) (.imm 255), .pair .bit_or (.ref 5) (.ref 7), .sel (.ref 6) (.ref 8) (.ref 5), .pair .bit_and (.ref 1) (.imm 255), .pair .bit_and (.ref 0) (.imm 18446744073709551360), .pair .bit_and (.ref 10) (.imm 255), .pair .shl (.ref 12) (.imm 0), .pair .bit_or (.ref 11) (.ref 13), .pair .bit_and (.ref 14) (.imm 18446744073709486335), .pair .bit_and (.ref 9) (.imm 255), .pair .shl (.ref 16) (.imm 8), .pair .bit_or (.ref 15) (.ref 17)]
def machineProc9400 : Proc Load := ⟨4, native9400, (.ldr 18), 160⟩
def vmProc9400 : Proc Arg := ⟨4, source9400, (.ref 18), 160⟩
theorem checked9400 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native9400 (.ldr 18) =
      (vm calls (.ref 18) source9400 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native9400 (.ldr 18)
    source9400 (.ref 18) rfl rfl
#print axioms checked9400

def native9716 : List (Row Load) := [.pair .gt (.ldr 0) (.wide 0 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 5) (.wide 14464 [⟨1, 1⟩]) (.wide 40000 []), .pair .wadd (.ldr 0) (.ldr 6), .sel (.ldr 4) (.ldr 7) (.ldr 0), .sel (.ldr 3) (.ldr 8) (.wide 0 [])]
def source9716 : List (Row Arg) := [.pair .gt (.ref 0) (.imm 0), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 1), .sel (.ref 5) (.imm 80000) (.imm 40000), .pair .wadd (.ref 0) (.ref 6), .sel (.ref 4) (.ref 7) (.ref 0), .sel (.ref 3) (.ref 8) (.imm 0)]
def machineProc9716 : Proc Load := ⟨3, native9716, (.ldr 9), 96⟩
def vmProc9716 : Proc Arg := ⟨3, source9716, (.ref 9), 96⟩
theorem checked9716 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native9716 (.ldr 9) =
      (vm calls (.ref 9) source9716 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native9716 (.ldr 9)
    source9716 (.ref 9) rfl rfl
#print axioms checked9716

def native9904 : List (Row Load) := [.pair .wadd (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 1) (.wide 15 [])]
def source9904 : List (Row Arg) := [.pair .wadd (.ref 0) (.imm 1), .pair .bit_and (.ref 1) (.imm 15)]
def machineProc9904 : Proc Load := ⟨1, native9904, (.ldr 2), 32⟩
def vmProc9904 : Proc Arg := ⟨1, source9904, (.ref 2), 32⟩
theorem checked9904 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native9904 (.ldr 2) =
      (vm calls (.ref 2) source9904 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native9904 (.ldr 2)
    source9904 (.ref 2) rfl rfl
#print axioms checked9904

def native9964 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 2 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 4 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 5 []), .pair .bit_and (.ldr 10) (.wide 1 []), .call 32200 [(.ldr 3), (.ldr 9)], .call 32436 [(.wide 200 []), (.wide 1 []), (.wide 0 []), (.ldr 11)], .call 32436 [(.wide 301 []), (.wide 1 []), (.wide 0 []), (.ldr 11)], .call 32436 [(.wide 304 []), (.wide 1 []), (.wide 0 []), (.ldr 11)], .call 32436 [(.wide 404 []), (.wide 1 []), (.wide 0 []), (.ldr 11)], .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 7) (.wide 1 []), .call 33216 [(.wide 404 []), (.wide 3 []), (.ldr 1), (.ldr 16)], .pair .eq (.ldr 12) (.wide 1 []), .call 33216 [(.wide 304 []), (.wide 1 []), (.wide 0 []), (.ldr 15)], .call 33216 [(.wide 200 []), (.wide 1 []), (.ldr 1), (.ldr 13)], .sel (.ldr 20) (.ldr 21) (.ldr 22), .sel (.ldr 18) (.ldr 19) (.ldr 23), .pair .eq (.ldr 5) (.wide 1 []), .call 33216 [(.wide 301 []), (.wide 2 []), (.wide 0 []), (.ldr 14)], .call 33216 [(.wide 404 []), (.wide 3 []), (.ldr 1), (.ldr 16)], .sel (.ldr 25) (.ldr 26) (.ldr 27), .sel (.ldr 17) (.ldr 24) (.ldr 28)]
def source9964 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 2) (.imm 1), .pair .ushr (.ref 0) (.imm 1), .pair .bit_and (.ref 4) (.imm 1), .pair .ushr (.ref 0) (.imm 2), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 0) (.imm 4), .pair .bit_and (.ref 8) (.imm 1), .pair .ushr (.ref 0) (.imm 5), .pair .bit_and (.ref 10) (.imm 1), .call 32200 [(.ref 3), (.ref 9)], .call 32436 [(.imm 200), (.imm 1), (.imm 0), (.ref 11)], .call 32436 [(.imm 301), (.imm 1), (.imm 0), (.ref 11)], .call 32436 [(.imm 304), (.imm 1), (.imm 0), (.ref 11)], .call 32436 [(.imm 404), (.imm 1), (.imm 0), (.ref 11)], .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 7) (.imm 1), .call 33216 [(.imm 404), (.imm 3), (.ref 1), (.ref 16)], .pair .eq (.ref 12) (.imm 1), .call 33216 [(.imm 304), (.imm 1), (.imm 0), (.ref 15)], .call 33216 [(.imm 200), (.imm 1), (.ref 1), (.ref 13)], .sel (.ref 20) (.ref 21) (.ref 22), .sel (.ref 18) (.ref 19) (.ref 23), .pair .eq (.ref 5) (.imm 1), .call 33216 [(.imm 301), (.imm 2), (.imm 0), (.ref 14)], .call 33216 [(.imm 404), (.imm 3), (.ref 1), (.ref 16)], .sel (.ref 25) (.ref 26) (.ref 27), .sel (.ref 17) (.ref 24) (.ref 28)]
def machineProc9964 : Proc Load := ⟨2, native9964, (.ldr 29), 256⟩
def vmProc9964 : Proc Arg := ⟨2, source9964, (.ref 29), 256⟩
theorem checked9964 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 256 native9964 (.ldr 29) =
      (vm calls (.ref 29) source9964 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 256 native9964 (.ldr 29)
    source9964 (.ref 29) rfl rfl
#print axioms checked9964

def native10604 : List (Row Load) := [.call 21816 [(.ldr 0)], .call 21816 [(.ldr 1)], .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 65535 []), .pair .gt (.ldr 7) (.ldr 5), .pair .eq (.ldr 2) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 8) (.wide 2 []) (.wide 1 []), .sel (.ldr 10) (.ldr 11) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 13) (.wide 2 []) (.wide 0 []), .sel (.ldr 9) (.ldr 12) (.ldr 14)]
def source10604 : List (Row Arg) := [.call 21816 [(.ref 0)], .call 21816 [(.ref 1)], .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 6) (.imm 65535), .pair .gt (.ref 7) (.ref 5), .pair .eq (.ref 2) (.imm 1), .pair .eq (.ref 3) (.imm 1), .sel (.ref 8) (.imm 2) (.imm 1), .sel (.ref 10) (.ref 11) (.imm 1), .pair .eq (.ref 3) (.imm 1), .sel (.ref 13) (.imm 2) (.imm 0), .sel (.ref 9) (.ref 12) (.ref 14)]
def machineProc10604 : Proc Load := ⟨2, native10604, (.ldr 15), 144⟩
def vmProc10604 : Proc Arg := ⟨2, source10604, (.ref 15), 144⟩
theorem checked10604 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native10604 (.ldr 15) =
      (vm calls (.ref 15) source10604 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native10604 (.ldr 15)
    source10604 (.ref 15) rfl rfl
#print axioms checked10604

def native10908 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 7) (.wide 2 []), .pair .bit_and (.ldr 10) (.wide 1 []), .pair .ushr (.ldr 7) (.wide 1 []), .pair .bit_and (.ldr 12) (.wide 1 []), .call 27684 [(.ldr 1), (.ldr 2)], .call 22876 [(.ldr 1), (.ldr 2)], .pair .eq (.ldr 11) (.wide 1 []), .pair .eq (.ldr 13) (.wide 1 []), .pair .shl (.wide 2 []) (.wide 8 []), .pair .bit_or (.wide 1 []) (.ldr 18), .pair .shl (.wide 1 []) (.wide 8 []), .sel (.ldr 17) (.ldr 19) (.ldr 20), .sel (.ldr 16) (.wide 0 []) (.ldr 21), .call 1508 [(.ldr 0), (.ldr 14), (.ldr 15), (.ldr 3)], .pair .eq (.ldr 9) (.wide 0 []), .pair .eq (.ldr 11) (.wide 1 []), .pair .shl (.wide 1 []) (.wide 8 []), .sel (.ldr 25) (.wide 0 []) (.ldr 26), .pair .eq (.ldr 5) (.wide 0 []), .sel (.ldr 28) (.ldr 22) (.ldr 23), .sel (.ldr 24) (.ldr 27) (.ldr 29)]
def source10908 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 6) (.imm 255), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 8) (.imm 1), .pair .ushr (.ref 7) (.imm 2), .pair .bit_and (.ref 10) (.imm 1), .pair .ushr (.ref 7) (.imm 1), .pair .bit_and (.ref 12) (.imm 1), .call 27684 [(.ref 1), (.ref 2)], .call 22876 [(.ref 1), (.ref 2)], .pair .eq (.ref 11) (.imm 1), .pair .eq (.ref 13) (.imm 1), .pair .shl (.imm 2) (.imm 8), .pair .bit_or (.imm 1) (.ref 18), .pair .shl (.imm 1) (.imm 8), .sel (.ref 17) (.ref 19) (.ref 20), .sel (.ref 16) (.imm 0) (.ref 21), .call 1508 [(.ref 0), (.ref 14), (.ref 15), (.ref 3)], .pair .eq (.ref 9) (.imm 0), .pair .eq (.ref 11) (.imm 1), .pair .shl (.imm 1) (.imm 8), .sel (.ref 25) (.imm 0) (.ref 26), .pair .eq (.ref 5) (.imm 0), .sel (.ref 28) (.ref 22) (.ref 23), .sel (.ref 24) (.ref 27) (.ref 29)]
def machineProc10908 : Proc Load := ⟨4, native10908, (.ldr 30), 256⟩
def vmProc10908 : Proc Arg := ⟨4, source10908, (.ref 30), 256⟩
theorem checked10908 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 256 native10908 (.ldr 30) =
      (vm calls (.ref 30) source10908 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 256 native10908 (.ldr 30)
    source10908 (.ref 30) rfl rfl
#print axioms checked10908

def native11460 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 5) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 32 []), .pair .bit_and (.ldr 7) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 9) (.wide 65535 [⟨1, 65535⟩]), .call 18628 [(.ldr 4)], .pair .wadd (.ldr 10) (.ldr 11), .call 8128 [(.ldr 4), (.ldr 6), (.ldr 8)], .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 13) (.ldr 14), .pair .wadd (.ldr 12) (.ldr 15), .pair .bit_and (.ldr 16) (.wide 65535 [⟨1, 65535⟩])]
def source11460 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 3) (.imm 4294967295), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 5) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 32), .pair .bit_and (.ref 7) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 9) (.imm 4294967295), .call 18628 [(.ref 4)], .pair .wadd (.ref 10) (.ref 11), .call 8128 [(.ref 4), (.ref 6), (.ref 8)], .pair .bit_and (.ref 2) (.imm 4294967295), .pair .wadd (.ref 13) (.ref 14), .pair .wadd (.ref 12) (.ref 15), .pair .bit_and (.ref 16) (.imm 4294967295)]
def machineProc11460 : Proc Load := ⟨3, native11460, (.ldr 17), 160⟩
def vmProc11460 : Proc Arg := ⟨3, source11460, (.ref 17), 160⟩
theorem checked11460 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native11460 (.ldr 17) =
      (vm calls (.ref 17) source11460 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native11460 (.ldr 17)
    source11460 (.ref 17) rfl rfl
#print axioms checked11460

def native11768 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65280⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 5) (.wide 255 []), .pair .shl (.ldr 7) (.wide 16 []), .pair .bit_or (.ldr 6) (.ldr 8), .pair .bit_and (.ldr 2) (.wide 65535 []), .pair .bit_and (.ldr 9) (.wide 65535 [⟨1, 255⟩, ⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 10) (.wide 65535 []), .pair .shl (.ldr 12) (.wide 24 []), .pair .bit_or (.ldr 11) (.ldr 13), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .bit_and (.ldr 14) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩, ⟨3, 65280⟩]), .pair .bit_and (.ldr 15) (.wide 65535 []), .pair .shl (.ldr 17) (.wide 40 []), .pair .bit_or (.ldr 16) (.ldr 18), .pair .bit_and (.ldr 19) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65279⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 21) (.wide 56 []), .pair .bit_or (.ldr 20) (.ldr 22)]
def source11768 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .bit_and (.ref 1) (.imm 255), .pair .bit_and (.ref 4) (.imm 18446744073692839935), .pair .bit_and (.ref 5) (.imm 255), .pair .shl (.ref 7) (.imm 16), .pair .bit_or (.ref 6) (.ref 8), .pair .bit_and (.ref 2) (.imm 65535), .pair .bit_and (.ref 9) (.imm 18446742974214701055), .pair .bit_and (.ref 10) (.imm 65535), .pair .shl (.ref 12) (.imm 24), .pair .bit_or (.ref 11) (.ref 13), .pair .bit_and (.ref 3) (.imm 65535), .pair .bit_and (.ref 14) (.imm 18374687579183251455), .pair .bit_and (.ref 15) (.imm 65535), .pair .shl (.ref 17) (.imm 40), .pair .bit_or (.ref 16) (.ref 18), .pair .bit_and (.ref 19) (.imm 18374686479671623679), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 21) (.imm 56), .pair .bit_or (.ref 20) (.ref 22)]
def machineProc11768 : Proc Load := ⟨4, native11768, (.ldr 23), 208⟩
def vmProc11768 : Proc Arg := ⟨4, source11768, (.ref 23), 208⟩
theorem checked11768 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native11768 (.ldr 23) =
      (vm calls (.ref 23) source11768 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native11768 (.ldr 23)
    source11768 (.ref 23) rfl rfl
#print axioms checked11768

def native12176 : List (Row Load) := [.pair .bit_xor (.ldr 0) (.ldr 1)]
def source12176 : List (Row Arg) := [.pair .bit_xor (.ref 0) (.ref 1)]
def machineProc12176 : Proc Load := ⟨2, native12176, (.ldr 2), 32⟩
def vmProc12176 : Proc Arg := ⟨2, source12176, (.ref 2), 32⟩
theorem checked12176 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native12176 (.ldr 2) =
      (vm calls (.ref 2) source12176 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native12176 (.ldr 2)
    source12176 (.ref 2) rfl rfl
#print axioms checked12176

def native12224 : List (Row Load) := [.pair .lt (.ldr 1) (.wide 14 []), .pair .gt (.ldr 1) (.wide 9014 []), .pair .eq (.ldr 0) (.wide 2054 []), .pair .eq (.ldr 0) (.wide 2048 []), .pair .eq (.ldr 0) (.wide 34525 []), .sel (.ldr 6) (.wide 3 []) (.wide 0 []), .sel (.ldr 5) (.wide 2 []) (.ldr 7), .sel (.ldr 4) (.wide 1 []) (.ldr 8), .sel (.ldr 3) (.wide 0 []) (.ldr 9), .sel (.ldr 2) (.wide 0 []) (.ldr 10)]
def source12224 : List (Row Arg) := [.pair .lt (.ref 1) (.imm 14), .pair .gt (.ref 1) (.imm 9014), .pair .eq (.ref 0) (.imm 2054), .pair .eq (.ref 0) (.imm 2048), .pair .eq (.ref 0) (.imm 34525), .sel (.ref 6) (.imm 3) (.imm 0), .sel (.ref 5) (.imm 2) (.ref 7), .sel (.ref 4) (.imm 1) (.ref 8), .sel (.ref 3) (.imm 0) (.ref 9), .sel (.ref 2) (.imm 0) (.ref 10)]
def machineProc12224 : Proc Load := ⟨2, native12224, (.ldr 11), 112⟩
def vmProc12224 : Proc Arg := ⟨2, source12224, (.ref 11), 112⟩
theorem checked12224 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native12224 (.ldr 11) =
      (vm calls (.ref 11) source12224 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native12224 (.ldr 11)
    source12224 (.ref 11) rfl rfl
#print axioms checked12224

def native12476 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 24 []), .pair .bit_and (.ldr 8) (.wide 65535 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .eq (.ldr 9) (.wide 65535 []), .pair .bit_and (.ldr 2) (.wide 65535 []), .pair .eq (.ldr 9) (.ldr 12), .sel (.ldr 11) (.wide 1 []) (.ldr 13), .pair .bit_and (.ldr 5) (.ldr 10), .pair .eq (.ldr 15) (.ldr 10), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .eq (.ldr 7) (.ldr 17), .sel (.ldr 16) (.wide 1 []) (.wide 0 []), .sel (.ldr 14) (.ldr 19) (.wide 0 []), .sel (.ldr 18) (.ldr 20) (.wide 0 [])]
def source12476 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 6) (.imm 255), .pair .ushr (.ref 0) (.imm 24), .pair .bit_and (.ref 8) (.imm 65535), .pair .bit_and (.ref 3) (.imm 65535), .pair .eq (.ref 9) (.imm 65535), .pair .bit_and (.ref 2) (.imm 65535), .pair .eq (.ref 9) (.ref 12), .sel (.ref 11) (.imm 1) (.ref 13), .pair .bit_and (.ref 5) (.ref 10), .pair .eq (.ref 15) (.ref 10), .pair .bit_and (.ref 1) (.imm 255), .pair .eq (.ref 7) (.ref 17), .sel (.ref 16) (.imm 1) (.imm 0), .sel (.ref 14) (.ref 19) (.imm 0), .sel (.ref 18) (.ref 20) (.imm 0)]
def machineProc12476 : Proc Load := ⟨4, native12476, (.ldr 21), 192⟩
def vmProc12476 : Proc Arg := ⟨4, source12476, (.ref 21), 192⟩
theorem checked12476 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native12476 (.ldr 21) =
      (vm calls (.ref 21) source12476 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native12476 (.ldr 21)
    source12476 (.ref 21) rfl rfl
#print axioms checked12476

def native12852 : List (Row Load) := [.call 32320 [(.ldr 0)], .pair .bit_and (.ldr 3) (.wide 1 []), .call 32436 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .call 32436 [(.wide 204 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .call 32436 [(.wide 400 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .call 32436 [(.wide 401 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .call 32436 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .pair .eq (.ldr 4) (.wide 6 []), .call 33216 [(.wide 204 []), (.wide 19 []), (.wide 0 []), (.ldr 7)], .pair .ne (.ldr 4) (.wide 3 []), .call 33216 [(.wide 405 []), (.wide 20 []), (.wide 1 []), (.ldr 10)], .pair .lt (.ldr 1) (.wide 1 []), .call 33216 [(.wide 400 []), (.wide 24 []), (.wide 1 []), (.ldr 8)], .pair .gt (.ldr 1) (.wide 31 []), .call 33216 [(.wide 400 []), (.wide 24 []), (.wide 1 []), (.ldr 8)], .pair .eq (.ldr 1) (.wide 2 []), .call 33216 [(.wide 202 []), (.wide 21 []), (.wide 0 []), (.ldr 7)], .pair .le (.ldr 1) (.wide 5 []), .call 33216 [(.wide 200 []), (.wide 21 []), (.wide 1 []), (.ldr 6)], .pair .ge (.ldr 1) (.wide 27 []), .call 33216 [(.wide 200 []), (.wide 21 []), (.wide 1 []), (.ldr 6)], .pair .eq (.ldr 2) (.wide 1 []), .call 33216 [(.wide 200 []), (.wide 22 []), (.wide 1 []), (.ldr 6)], .call 33216 [(.wide 401 []), (.wide 23 []), (.wide 1 []), (.ldr 9)], .sel (.ldr 25) (.ldr 26) (.ldr 27), .sel (.ldr 23) (.ldr 24) (.ldr 28), .sel (.ldr 21) (.ldr 22) (.ldr 29), .sel (.ldr 19) (.ldr 20) (.ldr 30), .sel (.ldr 17) (.ldr 18) (.ldr 31), .sel (.ldr 15) (.ldr 16) (.ldr 32), .sel (.ldr 13) (.ldr 14) (.ldr 33), .sel (.ldr 11) (.ldr 12) (.ldr 34)]
def source12852 : List (Row Arg) := [.call 32320 [(.ref 0)], .pair .bit_and (.ref 3) (.imm 1), .call 32436 [(.imm 200), (.imm 1), (.imm 1), (.ref 5)], .call 32436 [(.imm 204), (.imm 1), (.imm 1), (.ref 5)], .call 32436 [(.imm 400), (.imm 1), (.imm 1), (.ref 5)], .call 32436 [(.imm 401), (.imm 1), (.imm 1), (.ref 5)], .call 32436 [(.imm 405), (.imm 1), (.imm 1), (.ref 5)], .pair .eq (.ref 4) (.imm 6), .call 33216 [(.imm 204), (.imm 19), (.imm 0), (.ref 7)], .pair .ne (.ref 4) (.imm 3), .call 33216 [(.imm 405), (.imm 20), (.imm 1), (.ref 10)], .pair .lt (.ref 1) (.imm 1), .call 33216 [(.imm 400), (.imm 24), (.imm 1), (.ref 8)], .pair .gt (.ref 1) (.imm 31), .call 33216 [(.imm 400), (.imm 24), (.imm 1), (.ref 8)], .pair .eq (.ref 1) (.imm 2), .call 33216 [(.imm 202), (.imm 21), (.imm 0), (.ref 7)], .pair .le (.ref 1) (.imm 5), .call 33216 [(.imm 200), (.imm 21), (.imm 1), (.ref 6)], .pair .ge (.ref 1) (.imm 27), .call 33216 [(.imm 200), (.imm 21), (.imm 1), (.ref 6)], .pair .eq (.ref 2) (.imm 1), .call 33216 [(.imm 200), (.imm 22), (.imm 1), (.ref 6)], .call 33216 [(.imm 401), (.imm 23), (.imm 1), (.ref 9)], .sel (.ref 25) (.ref 26) (.ref 27), .sel (.ref 23) (.ref 24) (.ref 28), .sel (.ref 21) (.ref 22) (.ref 29), .sel (.ref 19) (.ref 20) (.ref 30), .sel (.ref 17) (.ref 18) (.ref 31), .sel (.ref 15) (.ref 16) (.ref 32), .sel (.ref 13) (.ref 14) (.ref 33), .sel (.ref 11) (.ref 12) (.ref 34)]
def machineProc12852 : Proc Load := ⟨4, native12852, (.ldr 35), 304⟩
def vmProc12852 : Proc Arg := ⟨4, source12852, (.ref 35), 304⟩
theorem checked12852 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 304 native12852 (.ldr 35) =
      (vm calls (.ref 35) source12852 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 304 native12852 (.ldr 35)
    source12852 (.ref 35) rfl rfl
#print axioms checked12852

def native13668 : List (Row Load) := [.pair .bit_xor (.ldr 1) (.ldr 2), .pair .wmul (.ldr 3) (.wide 435 [⟨2, 256⟩]), .pair .bit_xor (.ldr 4) (.wide 8997 [⟨1, 33826⟩, ⟨2, 40164⟩, ⟨3, 52210⟩]), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.ldr 2), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .wadd (.ldr 1) (.ldr 2), .pair .eq (.ldr 0) (.wide 2 []), .pair .wadd (.ldr 2) (.wide 1 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .bit_and (.ldr 5) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 32767⟩]), .pair .eq (.ldr 0) (.wide 4 []), .pair .wmul (.ldr 1) (.ldr 2), .pair .eq (.ldr 0) (.wide 5 []), .pair .lt (.ldr 1) (.wide 0 []), .pair .gt (.ldr 1) (.ldr 2), .sel (.ldr 19) (.ldr 2) (.ldr 1), .sel (.ldr 18) (.wide 0 []) (.ldr 20), .pair .eq (.ldr 0) (.wide 6 []), .pair .gt (.ldr 1) (.ldr 2), .sel (.ldr 23) (.ldr 1) (.ldr 2), .pair .eq (.ldr 0) (.wide 7 []), .pair .wsub (.ldr 2) (.ldr 1), .sel (.ldr 8) (.ldr 26) (.ldr 2), .sel (.ldr 25) (.ldr 27) (.ldr 2), .sel (.ldr 22) (.ldr 24) (.ldr 28), .sel (.ldr 17) (.ldr 21) (.ldr 29), .sel (.ldr 15) (.ldr 16) (.ldr 30), .sel (.ldr 13) (.ldr 14) (.ldr 31), .sel (.ldr 11) (.ldr 12) (.ldr 32), .sel (.ldr 9) (.ldr 10) (.ldr 33)]
def source13668 : List (Row Arg) := [.pair .bit_xor (.ref 1) (.ref 2), .pair .wmul (.ref 3) (.imm 1099511628211), .pair .bit_xor (.ref 4) (.imm 14695981039346656037), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.ref 2), .sel (.ref 6) (.ref 7) (.imm 0), .pair .eq (.ref 0) (.imm 1), .pair .wadd (.ref 1) (.ref 2), .pair .eq (.ref 0) (.imm 2), .pair .wadd (.ref 2) (.imm 1), .pair .eq (.ref 0) (.imm 3), .pair .bit_and (.ref 5) (.imm 9223372036854775807), .pair .eq (.ref 0) (.imm 4), .pair .wmul (.ref 1) (.ref 2), .pair .eq (.ref 0) (.imm 5), .pair .lt (.ref 1) (.imm 0), .pair .gt (.ref 1) (.ref 2), .sel (.ref 19) (.ref 2) (.ref 1), .sel (.ref 18) (.imm 0) (.ref 20), .pair .eq (.ref 0) (.imm 6), .pair .gt (.ref 1) (.ref 2), .sel (.ref 23) (.ref 1) (.ref 2), .pair .eq (.ref 0) (.imm 7), .pair .wsub (.ref 2) (.ref 1), .sel (.ref 8) (.ref 26) (.ref 2), .sel (.ref 25) (.ref 27) (.ref 2), .sel (.ref 22) (.ref 24) (.ref 28), .sel (.ref 17) (.ref 21) (.ref 29), .sel (.ref 15) (.ref 16) (.ref 30), .sel (.ref 13) (.ref 14) (.ref 31), .sel (.ref 11) (.ref 12) (.ref 32), .sel (.ref 9) (.ref 10) (.ref 33)]
def machineProc13668 : Proc Load := ⟨3, native13668, (.ldr 34), 288⟩
def vmProc13668 : Proc Arg := ⟨3, source13668, (.ref 34), 288⟩
theorem checked13668 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 288 native13668 (.ldr 34) =
      (vm calls (.ref 34) source13668 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 288 native13668 (.ldr 34)
    source13668 (.ref 34) rfl rfl
#print axioms checked13668

def native14388 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 24 []), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .bit_and (.ldr 1) (.wide 65535 []), .pair .bit_and (.ldr 4) (.ldr 7), .pair .eq (.ldr 6) (.wide 65535 []), .pair .bit_and (.ldr 2) (.wide 65535 []), .sel (.ldr 9) (.ldr 10) (.ldr 6), .pair .bit_and (.ldr 0) (.wide 0 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 8) (.wide 65535 []), .pair .shl (.ldr 13) (.wide 0 []), .pair .bit_or (.ldr 12) (.ldr 14), .pair .bit_and (.ldr 15) (.wide 65535 [⟨1, 255⟩, ⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 11) (.wide 65535 []), .pair .shl (.ldr 17) (.wide 24 []), .pair .bit_or (.ldr 16) (.ldr 18)]
def source14388 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 3) (.imm 65535), .pair .ushr (.ref 0) (.imm 24), .pair .bit_and (.ref 5) (.imm 65535), .pair .bit_and (.ref 1) (.imm 65535), .pair .bit_and (.ref 4) (.ref 7), .pair .eq (.ref 6) (.imm 65535), .pair .bit_and (.ref 2) (.imm 65535), .sel (.ref 9) (.ref 10) (.ref 6), .pair .bit_and (.ref 0) (.imm 18446744073709486080), .pair .bit_and (.ref 8) (.imm 65535), .pair .shl (.ref 13) (.imm 0), .pair .bit_or (.ref 12) (.ref 14), .pair .bit_and (.ref 15) (.imm 18446742974214701055), .pair .bit_and (.ref 11) (.imm 65535), .pair .shl (.ref 17) (.imm 24), .pair .bit_or (.ref 16) (.ref 18)]
def machineProc14388 : Proc Load := ⟨3, native14388, (.ldr 19), 176⟩
def vmProc14388 : Proc Arg := ⟨3, source14388, (.ref 19), 176⟩
theorem checked14388 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native14388 (.ldr 19) =
      (vm calls (.ref 19) source14388 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native14388 (.ldr 19)
    source14388 (.ref 19) rfl rfl
#print axioms checked14388

def native14732 : List (Row Load) := [.call 32436 [(.wide 200 []), (.wide 1 []), (.wide 0 []), (.ldr 2)], .call 32436 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .pair .eq (.ldr 0) (.wide 1 []), .call 33216 [(.wide 200 []), (.wide 4 []), (.ldr 1), (.ldr 3)], .pair .eq (.ldr 0) (.wide 2 []), .call 33216 [(.wide 200 []), (.wide 5 []), (.ldr 1), (.ldr 3)], .pair .eq (.ldr 0) (.wide 3 []), .call 33216 [(.wide 200 []), (.wide 6 []), (.ldr 1), (.ldr 4)], .call 33216 [(.wide 200 []), (.wide 7 []), (.ldr 1), (.ldr 3)], .sel (.ldr 9) (.ldr 10) (.ldr 11), .sel (.ldr 7) (.ldr 8) (.ldr 12), .sel (.ldr 5) (.ldr 6) (.ldr 13)]
def source14732 : List (Row Arg) := [.call 32436 [(.imm 200), (.imm 1), (.imm 0), (.ref 2)], .call 32436 [(.imm 200), (.imm 1), (.imm 1), (.ref 2)], .pair .eq (.ref 0) (.imm 1), .call 33216 [(.imm 200), (.imm 4), (.ref 1), (.ref 3)], .pair .eq (.ref 0) (.imm 2), .call 33216 [(.imm 200), (.imm 5), (.ref 1), (.ref 3)], .pair .eq (.ref 0) (.imm 3), .call 33216 [(.imm 200), (.imm 6), (.ref 1), (.ref 4)], .call 33216 [(.imm 200), (.imm 7), (.ref 1), (.ref 3)], .sel (.ref 9) (.ref 10) (.ref 11), .sel (.ref 7) (.ref 8) (.ref 12), .sel (.ref 5) (.ref 6) (.ref 13)]
def machineProc14732 : Proc Load := ⟨3, native14732, (.ldr 14), 128⟩
def vmProc14732 : Proc Arg := ⟨3, source14732, (.ref 14), 128⟩
theorem checked14732 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native14732 (.ldr 14) =
      (vm calls (.ref 14) source14732 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native14732 (.ldr 14)
    source14732 (.ref 14) rfl rfl
#print axioms checked14732

def native15068 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .wadd (.ldr 1) (.ldr 2), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .ushr (.ldr 3) (.wide 16 []), .pair .wadd (.ldr 4) (.ldr 5), .pair .bit_xor (.ldr 6) (.wide 65535 []), .pair .bit_and (.ldr 7) (.wide 65535 [])]
def source15068 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .wadd (.ref 1) (.ref 2), .pair .bit_and (.ref 3) (.imm 65535), .pair .ushr (.ref 3) (.imm 16), .pair .wadd (.ref 4) (.ref 5), .pair .bit_xor (.ref 6) (.imm 65535), .pair .bit_and (.ref 7) (.imm 65535)]
def machineProc15068 : Proc Load := ⟨1, native15068, (.ldr 8), 80⟩
def vmProc15068 : Proc Arg := ⟨1, source15068, (.ref 8), 80⟩
theorem checked15068 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native15068 (.ldr 8) =
      (vm calls (.ref 8) source15068 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native15068 (.ldr 8)
    source15068 (.ref 8) rfl rfl
#print axioms checked15068

def native15224 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 2048 []), .pair .le (.ldr 1) (.wide 1472 []), .sel (.ldr 3) (.wide 1 []) (.wide 0 []), .sel (.ldr 2) (.ldr 4) (.wide 0 [])]
def source15224 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 2048), .pair .le (.ref 1) (.imm 1472), .sel (.ref 3) (.imm 1) (.imm 0), .sel (.ref 2) (.ref 4) (.imm 0)]
def machineProc15224 : Proc Load := ⟨2, native15224, (.ldr 5), 64⟩
def vmProc15224 : Proc Arg := ⟨2, source15224, (.ref 5), 64⟩
theorem checked15224 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native15224 (.ldr 5) =
      (vm calls (.ref 5) source15224 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native15224 (.ldr 5)
    source15224 (.ref 5) rfl rfl
#print axioms checked15224

def native15344 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65532 [⟨1, 4095⟩, ⟨2, 65532⟩, ⟨3, 4095⟩])]
def source15344 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 1152921487695413244)]
def machineProc15344 : Proc Load := ⟨1, native15344, (.ldr 1), 32⟩
def vmProc15344 : Proc Arg := ⟨1, source15344, (.ref 1), 32⟩
theorem checked15344 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native15344 (.ldr 1) =
      (vm calls (.ref 1) source15344 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native15344 (.ldr 1)
    source15344 (.ref 1) rfl rfl
#print axioms checked15344

def native15400 : List (Row Load) := [.pair .shl (.wide 1 []) (.wide 53 []), .pair .shl (.wide 1 []) (.wide 54 []), .pair .bit_or (.ldr 1) (.ldr 2), .pair .bit_or (.wide 1799 []) (.wide 128 []), .pair .bit_or (.ldr 4) (.ldr 2), .pair .bit_or (.wide 1799 []) (.wide 128 []), .pair .bit_or (.ldr 6) (.ldr 3), .pair .bit_or (.wide 1799 []) (.ldr 3), .pair .bit_or (.wide 1027 []) (.ldr 3), .pair .bit_or (.wide 1799 []) (.wide 192 []), .pair .bit_or (.ldr 10) (.ldr 1), .pair .bit_or (.wide 1799 []) (.wide 64 []), .pair .bit_or (.ldr 12) (.ldr 3), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .eq (.ldr 0) (.wide 4 []), .pair .eq (.ldr 0) (.wide 5 []), .pair .eq (.ldr 0) (.wide 6 []), .sel (.ldr 19) (.ldr 13) (.wide 0 []), .sel (.ldr 18) (.ldr 11) (.ldr 20), .sel (.ldr 17) (.ldr 9) (.ldr 21), .sel (.ldr 16) (.ldr 8) (.ldr 22), .sel (.ldr 15) (.ldr 7) (.ldr 23), .sel (.ldr 14) (.ldr 5) (.ldr 24)]
def source15400 : List (Row Arg) := [.pair .shl (.imm 1) (.imm 53), .pair .shl (.imm 1) (.imm 54), .pair .bit_or (.ref 1) (.ref 2), .pair .bit_or (.imm 1799) (.imm 128), .pair .bit_or (.ref 4) (.ref 2), .pair .bit_or (.imm 1799) (.imm 128), .pair .bit_or (.ref 6) (.ref 3), .pair .bit_or (.imm 1799) (.ref 3), .pair .bit_or (.imm 1027) (.ref 3), .pair .bit_or (.imm 1799) (.imm 192), .pair .bit_or (.ref 10) (.ref 1), .pair .bit_or (.imm 1799) (.imm 64), .pair .bit_or (.ref 12) (.ref 3), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 0) (.imm 3), .pair .eq (.ref 0) (.imm 4), .pair .eq (.ref 0) (.imm 5), .pair .eq (.ref 0) (.imm 6), .sel (.ref 19) (.ref 13) (.imm 0), .sel (.ref 18) (.ref 11) (.ref 20), .sel (.ref 17) (.ref 9) (.ref 21), .sel (.ref 16) (.ref 8) (.ref 22), .sel (.ref 15) (.ref 7) (.ref 23), .sel (.ref 14) (.ref 5) (.ref 24)]
def machineProc15400 : Proc Load := ⟨1, native15400, (.ldr 25), 224⟩
def vmProc15400 : Proc Arg := ⟨1, source15400, (.ref 25), 224⟩
theorem checked15400 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native15400 (.ldr 25) =
      (vm calls (.ref 25) source15400 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native15400 (.ldr 25)
    source15400 (.ref 25) rfl rfl
#print axioms checked15400

def native15900 : List (Row Load) := [.call 32320 [(.ldr 0)], .pair .eq (.ldr 3) (.wide 2 []), .sel (.ldr 4) (.wide 0 []) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 5 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 3) (.wide 2 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.ldr 10), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 3) (.wide 3 []), .sel (.ldr 13) (.wide 1 []) (.wide 0 []), .sel (.ldr 12) (.wide 1 []) (.ldr 14), .call 32436 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 32436 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .pair .gt (.ldr 2) (.wide 0 []), .call 14732 [(.ldr 2), (.ldr 5), (.ldr 7)], .call 9964 [(.ldr 1), (.ldr 5)], .sel (.ldr 18) (.ldr 19) (.ldr 20), .pair .eq (.ldr 3) (.wide 6 []), .call 32436 [(.wide 204 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 33216 [(.wide 204 []), (.wide 19 []), (.wide 0 []), (.ldr 23)], .pair .eq (.ldr 2) (.wide 5 []), .pair .eq (.ldr 15) (.wide 1 []), .call 33216 [(.wide 200 []), (.wide 8 []), (.ldr 5), (.ldr 16)], .call 33216 [(.wide 405 []), (.wide 30 []), (.wide 0 []), (.ldr 17)], .sel (.ldr 26) (.ldr 27) (.ldr 28), .pair .eq (.ldr 11) (.wide 1 []), .call 33216 [(.wide 405 []), (.wide 30 []), (.wide 0 []), (.ldr 17)], .sel (.ldr 30) (.ldr 21) (.ldr 31), .sel (.ldr 25) (.ldr 29) (.ldr 32), .sel (.ldr 22) (.ldr 24) (.ldr 33)]
def source15900 : List (Row Arg) := [.call 32320 [(.ref 0)], .pair .eq (.ref 3) (.imm 2), .sel (.ref 4) (.imm 0) (.imm 1), .pair .ushr (.ref 1) (.imm 5), .pair .bit_and (.ref 6) (.imm 1), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 3) (.imm 2), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.imm 1) (.ref 10), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 3) (.imm 3), .sel (.ref 13) (.imm 1) (.imm 0), .sel (.ref 12) (.imm 1) (.ref 14), .call 32436 [(.imm 200), (.imm 1), (.imm 1), (.ref 7)], .call 32436 [(.imm 405), (.imm 1), (.imm 1), (.ref 7)], .pair .gt (.ref 2) (.imm 0), .call 14732 [(.ref 2), (.ref 5), (.ref 7)], .call 9964 [(.ref 1), (.ref 5)], .sel (.ref 18) (.ref 19) (.ref 20), .pair .eq (.ref 3) (.imm 6), .call 32436 [(.imm 204), (.imm 1), (.imm 1), (.ref 7)], .call 33216 [(.imm 204), (.imm 19), (.imm 0), (.ref 23)], .pair .eq (.ref 2) (.imm 5), .pair .eq (.ref 15) (.imm 1), .call 33216 [(.imm 200), (.imm 8), (.ref 5), (.ref 16)], .call 33216 [(.imm 405), (.imm 30), (.imm 0), (.ref 17)], .sel (.ref 26) (.ref 27) (.ref 28), .pair .eq (.ref 11) (.imm 1), .call 33216 [(.imm 405), (.imm 30), (.imm 0), (.ref 17)], .sel (.ref 30) (.ref 21) (.ref 31), .sel (.ref 25) (.ref 29) (.ref 32), .sel (.ref 22) (.ref 24) (.ref 33)]
def machineProc15900 : Proc Load := ⟨3, native15900, (.ldr 34), 288⟩
def vmProc15900 : Proc Arg := ⟨3, source15900, (.ref 34), 288⟩
theorem checked15900 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 288 native15900 (.ldr 34) =
      (vm calls (.ref 34) source15900 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 288 native15900 (.ldr 34)
    source15900 (.ref 34) rfl rfl
#print axioms checked15900

def native16664 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 255⟩]), .pair .gt (.ldr 4) (.wide 0 []), .pair .wsub (.ldr 4) (.wide 1 []), .pair .ge (.ldr 2) (.wide 0 []), .pair .ge (.ldr 3) (.ldr 2), .pair .lt (.ldr 2) (.ldr 4), .sel (.ldr 8) (.ldr 9) (.wide 0 []), .sel (.ldr 7) (.ldr 10) (.wide 0 []), .sel (.ldr 5) (.ldr 11) (.wide 0 []), .pair .lt (.ldr 3) (.ldr 6), .sel (.ldr 13) (.ldr 3) (.ldr 6), .pair .wsub (.ldr 14) (.ldr 2), .pair .wadd (.ldr 15) (.wide 1 []), .pair .ge (.ldr 2) (.wide 0 []), .pair .lt (.ldr 2) (.ldr 4), .sel (.ldr 17) (.ldr 18) (.wide 0 []), .sel (.ldr 5) (.ldr 19) (.wide 0 []), .pair .wsub (.ldr 4) (.ldr 2), .pair .gt (.ldr 2) (.wide 0 []), .sel (.ldr 5) (.ldr 22) (.wide 0 []), .pair .lt (.ldr 2) (.ldr 4), .sel (.ldr 24) (.ldr 2) (.ldr 4), .pair .wsub (.ldr 4) (.ldr 25), .pair .eq (.ldr 1) (.wide 0 []), .pair .bit_and (.wide 200 []) (.wide 65535 [⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 0 []) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 29) (.wide 16 []), .pair .bit_or (.ldr 28) (.ldr 30), .pair .bit_and (.ldr 31) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩]), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 33) (.wide 40 []), .pair .bit_or (.ldr 32) (.ldr 34), .pair .eq (.ldr 1) (.wide 1 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.wide 206 []) (.wide 65535 [⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 37) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 39) (.wide 16 []), .pair .bit_or (.ldr 38) (.ldr 40), .pair .bit_and (.ldr 16) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.ldr 41) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩]), .pair .bit_and (.ldr 42) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 44) (.wide 40 []), .pair .bit_or (.ldr 43) (.ldr 45), .sel (.ldr 12) (.ldr 46) (.wide 416 []), .pair .eq (.ldr 1) (.wide 2 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.wide 206 []) (.wide 65535 [⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 49) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 51) (.wide 16 []), .pair .bit_or (.ldr 50) (.ldr 52), .pair .bit_and (.ldr 21) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.ldr 53) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩]), .pair .bit_and (.ldr 54) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 56) (.wide 40 []), .pair .bit_or (.ldr 55) (.ldr 57), .sel (.ldr 20) (.ldr 58) (.wide 416 []), .pair .eq (.ldr 1) (.wide 3 []), .pair .bit_and (.ldr 26) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.wide 206 []) (.wide 65535 [⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 61) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 63) (.wide 16 []), .pair .bit_or (.ldr 62) (.ldr 64), .pair .bit_and (.ldr 25) (.wide 65535 [⟨1, 255⟩]), .pair .bit_and (.ldr 65) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩]), .pair .bit_and (.ldr 66) (.wide 65535 [⟨1, 255⟩]), .pair .shl (.ldr 68) (.wide 40 []), .pair .bit_or (.ldr 67) (.ldr 69), .sel (.ldr 23) (.ldr 70) (.wide 416 []), .sel (.ldr 60) (.ldr 71) (.wide 416 []), .sel (.ldr 48) (.ldr 59) (.ldr 72), .sel (.ldr 36) (.ldr 47) (.ldr 73), .sel (.ldr 27) (.ldr 35) (.ldr 74)]
def source16664 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 16777215), .pair .gt (.ref 4) (.imm 0), .pair .wsub (.ref 4) (.imm 1), .pair .ge (.ref 2) (.imm 0), .pair .ge (.ref 3) (.ref 2), .pair .lt (.ref 2) (.ref 4), .sel (.ref 8) (.ref 9) (.imm 0), .sel (.ref 7) (.ref 10) (.imm 0), .sel (.ref 5) (.ref 11) (.imm 0), .pair .lt (.ref 3) (.ref 6), .sel (.ref 13) (.ref 3) (.ref 6), .pair .wsub (.ref 14) (.ref 2), .pair .wadd (.ref 15) (.imm 1), .pair .ge (.ref 2) (.imm 0), .pair .lt (.ref 2) (.ref 4), .sel (.ref 17) (.ref 18) (.imm 0), .sel (.ref 5) (.ref 19) (.imm 0), .pair .wsub (.ref 4) (.ref 2), .pair .gt (.ref 2) (.imm 0), .sel (.ref 5) (.ref 22) (.imm 0), .pair .lt (.ref 2) (.ref 4), .sel (.ref 24) (.ref 2) (.ref 4), .pair .wsub (.ref 4) (.ref 25), .pair .eq (.ref 1) (.imm 0), .pair .bit_and (.imm 200) (.imm 18446742974197989375), .pair .bit_and (.imm 0) (.imm 16777215), .pair .shl (.ref 29) (.imm 16), .pair .bit_or (.ref 28) (.ref 30), .pair .bit_and (.ref 31) (.imm 1099511627775), .pair .bit_and (.ref 4) (.imm 16777215), .pair .shl (.ref 33) (.imm 40), .pair .bit_or (.ref 32) (.ref 34), .pair .eq (.ref 1) (.imm 1), .pair .bit_and (.ref 2) (.imm 16777215), .pair .bit_and (.imm 206) (.imm 18446742974197989375), .pair .bit_and (.ref 37) (.imm 16777215), .pair .shl (.ref 39) (.imm 16), .pair .bit_or (.ref 38) (.ref 40), .pair .bit_and (.ref 16) (.imm 16777215), .pair .bit_and (.ref 41) (.imm 1099511627775), .pair .bit_and (.ref 42) (.imm 16777215), .pair .shl (.ref 44) (.imm 40), .pair .bit_or (.ref 43) (.ref 45), .sel (.ref 12) (.ref 46) (.imm 416), .pair .eq (.ref 1) (.imm 2), .pair .bit_and (.ref 2) (.imm 16777215), .pair .bit_and (.imm 206) (.imm 18446742974197989375), .pair .bit_and (.ref 49) (.imm 16777215), .pair .shl (.ref 51) (.imm 16), .pair .bit_or (.ref 50) (.ref 52), .pair .bit_and (.ref 21) (.imm 16777215), .pair .bit_and (.ref 53) (.imm 1099511627775), .pair .bit_and (.ref 54) (.imm 16777215), .pair .shl (.ref 56) (.imm 40), .pair .bit_or (.ref 55) (.ref 57), .sel (.ref 20) (.ref 58) (.imm 416), .pair .eq (.ref 1) (.imm 3), .pair .bit_and (.ref 26) (.imm 16777215), .pair .bit_and (.imm 206) (.imm 18446742974197989375), .pair .bit_and (.ref 61) (.imm 16777215), .pair .shl (.ref 63) (.imm 16), .pair .bit_or (.ref 62) (.ref 64), .pair .bit_and (.ref 25) (.imm 16777215), .pair .bit_and (.ref 65) (.imm 1099511627775), .pair .bit_and (.ref 66) (.imm 16777215), .pair .shl (.ref 68) (.imm 40), .pair .bit_or (.ref 67) (.ref 69), .sel (.ref 23) (.ref 70) (.imm 416), .sel (.ref 60) (.ref 71) (.imm 416), .sel (.ref 48) (.ref 59) (.ref 72), .sel (.ref 36) (.ref 47) (.ref 73), .sel (.ref 27) (.ref 35) (.ref 74)]
def machineProc16664 : Proc Load := ⟨4, native16664, (.ldr 75), 624⟩
def vmProc16664 : Proc Arg := ⟨4, source16664, (.ref 75), 624⟩
theorem checked16664 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 624 native16664 (.ldr 75) =
      (vm calls (.ref 75) source16664 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 624 native16664 (.ldr 75)
    source16664 (.ref 75) rfl rfl
#print axioms checked16664

def native18152 : List (Row Load) := [.call 33048 [(.ldr 0), (.wide 2 [])], .call 33048 [(.ldr 0), (.wide 13 [])], .pair .bit_xor (.ldr 1) (.ldr 2), .call 33048 [(.ldr 0), (.wide 22 [])], .pair .bit_xor (.ldr 3) (.ldr 4)]
def source18152 : List (Row Arg) := [.call 33048 [(.ref 0), (.imm 2)], .call 33048 [(.ref 0), (.imm 13)], .pair .bit_xor (.ref 1) (.ref 2), .call 33048 [(.ref 0), (.imm 22)], .pair .bit_xor (.ref 3) (.ref 4)]
def machineProc18152 : Proc Load := ⟨1, native18152, (.ldr 5), 64⟩
def vmProc18152 : Proc Arg := ⟨1, source18152, (.ref 5), 64⟩
theorem checked18152 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native18152 (.ldr 5) =
      (vm calls (.ref 5) source18152 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native18152 (.ldr 5)
    source18152 (.ref 5) rfl rfl
#print axioms checked18152

def native18272 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .call 33048 [(.ldr 1), (.wide 17 [])], .call 33048 [(.ldr 1), (.wide 19 [])], .pair .bit_xor (.ldr 2) (.ldr 3), .pair .ushr (.ldr 1) (.wide 10 []), .pair .bit_xor (.ldr 4) (.ldr 5)]
def source18272 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .call 33048 [(.ref 1), (.imm 17)], .call 33048 [(.ref 1), (.imm 19)], .pair .bit_xor (.ref 2) (.ref 3), .pair .ushr (.ref 1) (.imm 10), .pair .bit_xor (.ref 4) (.ref 5)]
def machineProc18272 : Proc Load := ⟨1, native18272, (.ldr 6), 64⟩
def vmProc18272 : Proc Arg := ⟨1, source18272, (.ref 6), 64⟩
theorem checked18272 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native18272 (.ldr 6) =
      (vm calls (.ref 6) source18272 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native18272 (.ldr 6)
    source18272 (.ref 6) rfl rfl
#print axioms checked18272

def native18408 : List (Row Load) := [.pair .bit_xor (.ldr 0) (.ldr 1), .pair .ushr (.ldr 3) (.wide 30 []), .pair .bit_xor (.ldr 3) (.ldr 4), .pair .wmul (.ldr 5) (.wide 58809 [⟨1, 7396⟩, ⟨2, 18285⟩, ⟨3, 48984⟩]), .pair .wadd (.ldr 6) (.ldr 2), .pair .ushr (.ldr 6) (.wide 27 []), .pair .bit_xor (.ldr 7) (.ldr 8), .pair .wmul (.ldr 9) (.wide 4587 [⟨1, 4913⟩, ⟨2, 18875⟩, ⟨3, 38096⟩]), .pair .ushr (.ldr 10) (.wide 31 []), .pair .bit_xor (.ldr 10) (.ldr 11)]
def source18408 : List (Row Arg) := [.pair .bit_xor (.ref 0) (.ref 1), .pair .ushr (.ref 3) (.imm 30), .pair .bit_xor (.ref 3) (.ref 4), .pair .wmul (.ref 5) (.imm 13787848793156543929), .pair .wadd (.ref 6) (.ref 2), .pair .ushr (.ref 6) (.imm 27), .pair .bit_xor (.ref 7) (.ref 8), .pair .wmul (.ref 9) (.imm 10723151780598845931), .pair .ushr (.ref 10) (.imm 31), .pair .bit_xor (.ref 10) (.ref 11)]
def machineProc18408 : Proc Load := ⟨3, native18408, (.ldr 12), 112⟩
def vmProc18408 : Proc Arg := ⟨3, source18408, (.ref 12), 112⟩
theorem checked18408 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native18408 (.ldr 12) =
      (vm calls (.ref 12) source18408 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native18408 (.ldr 12)
    source18408 (.ref 12) rfl rfl
#print axioms checked18408

def native18628 : List (Row Load) := [.call 33048 [(.ldr 0), (.wide 6 [])], .call 33048 [(.ldr 0), (.wide 11 [])], .pair .bit_xor (.ldr 1) (.ldr 2), .call 33048 [(.ldr 0), (.wide 25 [])], .pair .bit_xor (.ldr 3) (.ldr 4)]
def source18628 : List (Row Arg) := [.call 33048 [(.ref 0), (.imm 6)], .call 33048 [(.ref 0), (.imm 11)], .pair .bit_xor (.ref 1) (.ref 2), .call 33048 [(.ref 0), (.imm 25)], .pair .bit_xor (.ref 3) (.ref 4)]
def machineProc18628 : Proc Load := ⟨1, native18628, (.ldr 5), 64⟩
def vmProc18628 : Proc Arg := ⟨1, source18628, (.ref 5), 64⟩
theorem checked18628 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native18628 (.ldr 5) =
      (vm calls (.ref 5) source18628 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native18628 (.ldr 5)
    source18628 (.ref 5) rfl rfl
#print axioms checked18628

def native18748 : List (Row Load) := [.pair .wadd (.ldr 0) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .pair .ge (.ldr 3) (.ldr 1), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 4) (.ldr 6) (.wide 0 [])]
def source18748 : List (Row Arg) := [.pair .wadd (.ref 0) (.imm 1), .pair .eq (.ref 2) (.imm 1), .pair .ge (.ref 3) (.ref 1), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 4) (.ref 6) (.imm 0)]
def machineProc18748 : Proc Load := ⟨3, native18748, (.ldr 7), 80⟩
def vmProc18748 : Proc Arg := ⟨3, source18748, (.ref 7), 80⟩
theorem checked18748 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native18748 (.ldr 7) =
      (vm calls (.ref 7) source18748 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native18748 (.ldr 7)
    source18748 (.ref 7) rfl rfl
#print axioms checked18748

def native18888 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .ushr (.ldr 7) (.wide 2 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 7) (.wide 1 []), .pair .bit_and (.ldr 10) (.wide 1 []), .pair .ushr (.ldr 7) (.wide 0 []), .pair .bit_and (.ldr 12) (.wide 1 []), .pair .ushr (.ldr 7) (.wide 4 []), .pair .bit_and (.ldr 14) (.wide 1 []), .call 27684 [(.ldr 1), (.ldr 2)], .pair .eq (.ldr 9) (.wide 1 []), .pair .shl (.wide 4 []) (.wide 8 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .eq (.ldr 11) (.wide 1 []), .pair .eq (.ldr 15) (.wide 1 []), .pair .shl (.wide 1 []) (.wide 8 []), .pair .bit_or (.wide 2 []) (.ldr 22), .sel (.ldr 21) (.ldr 23) (.ldr 5), .sel (.ldr 20) (.ldr 24) (.ldr 5), .pair .eq (.ldr 5) (.wide 2 []), .pair .eq (.ldr 16) (.wide 1 []), .pair .gt (.ldr 3) (.wide 0 []), .pair .eq (.ldr 13) (.wide 1 []), .sel (.ldr 29) (.wide 0 []) (.wide 2 []), .pair .eq (.ldr 13) (.wide 1 []), .sel (.ldr 31) (.wide 3 []) (.wide 2 []), .pair .shl (.ldr 32) (.wide 8 []), .pair .bit_or (.ldr 30) (.ldr 33), .pair .eq (.ldr 13) (.wide 1 []), .pair .shl (.wide 3 []) (.wide 8 []), .sel (.ldr 35) (.ldr 36) (.wide 2 []), .sel (.ldr 28) (.ldr 34) (.ldr 37), .sel (.ldr 27) (.ldr 38) (.wide 2 []), .sel (.ldr 26) (.ldr 39) (.wide 0 []), .sel (.ldr 19) (.ldr 25) (.ldr 40), .sel (.ldr 17) (.ldr 18) (.ldr 41)]
def source18888 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 6) (.imm 255), .pair .ushr (.ref 7) (.imm 2), .pair .bit_and (.ref 8) (.imm 1), .pair .ushr (.ref 7) (.imm 1), .pair .bit_and (.ref 10) (.imm 1), .pair .ushr (.ref 7) (.imm 0), .pair .bit_and (.ref 12) (.imm 1), .pair .ushr (.ref 7) (.imm 4), .pair .bit_and (.ref 14) (.imm 1), .call 27684 [(.ref 1), (.ref 2)], .pair .eq (.ref 9) (.imm 1), .pair .shl (.imm 4) (.imm 8), .pair .eq (.ref 5) (.imm 1), .pair .eq (.ref 11) (.imm 1), .pair .eq (.ref 15) (.imm 1), .pair .shl (.imm 1) (.imm 8), .pair .bit_or (.imm 2) (.ref 22), .sel (.ref 21) (.ref 23) (.ref 5), .sel (.ref 20) (.ref 24) (.ref 5), .pair .eq (.ref 5) (.imm 2), .pair .eq (.ref 16) (.imm 1), .pair .gt (.ref 3) (.imm 0), .pair .eq (.ref 13) (.imm 1), .sel (.ref 29) (.imm 0) (.imm 2), .pair .eq (.ref 13) (.imm 1), .sel (.ref 31) (.imm 3) (.imm 2), .pair .shl (.ref 32) (.imm 8), .pair .bit_or (.ref 30) (.ref 33), .pair .eq (.ref 13) (.imm 1), .pair .shl (.imm 3) (.imm 8), .sel (.ref 35) (.ref 36) (.imm 2), .sel (.ref 28) (.ref 34) (.ref 37), .sel (.ref 27) (.ref 38) (.imm 2), .sel (.ref 26) (.ref 39) (.imm 0), .sel (.ref 19) (.ref 25) (.ref 40), .sel (.ref 17) (.ref 18) (.ref 41)]
def machineProc18888 : Proc Load := ⟨4, native18888, (.ldr 42), 352⟩
def vmProc18888 : Proc Arg := ⟨4, source18888, (.ref 42), 352⟩
theorem checked18888 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 352 native18888 (.ldr 42) =
      (vm calls (.ref 42) source18888 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 352 native18888 (.ldr 42)
    source18888 (.ref 42) rfl rfl
#print axioms checked18888

def native19676 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 3) (.ldr 4), .pair .bit_and (.ldr 3) (.ldr 5), .pair .bit_xor (.ldr 6) (.ldr 7), .pair .bit_and (.ldr 4) (.ldr 5), .pair .bit_xor (.ldr 8) (.ldr 9), .pair .bit_and (.ldr 10) (.wide 65535 [⟨1, 65535⟩])]
def source19676 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .bit_and (.ref 3) (.ref 4), .pair .bit_and (.ref 3) (.ref 5), .pair .bit_xor (.ref 6) (.ref 7), .pair .bit_and (.ref 4) (.ref 5), .pair .bit_xor (.ref 8) (.ref 9), .pair .bit_and (.ref 10) (.imm 4294967295)]
def machineProc19676 : Proc Load := ⟨3, native19676, (.ldr 11), 112⟩
def vmProc19676 : Proc Arg := ⟨3, source19676, (.ref 11), 112⟩
theorem checked19676 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native19676 (.ldr 11) =
      (vm calls (.ref 11) source19676 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native19676 (.ldr 11)
    source19676 (.ref 11) rfl rfl
#print axioms checked19676

def native19872 : List (Row Load) := [.pair .wadd (.ldr 0) (.ldr 1), .pair .ushr (.ldr 3) (.wide 16 []), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .ushr (.ldr 3) (.wide 0 []), .pair .bit_and (.ldr 7) (.wide 65535 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 4) (.ldr 2), .sel (.ldr 9) (.ldr 10) (.wide 0 []), .pair .le (.ldr 6) (.ldr 8), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 11) (.ldr 13) (.wide 0 [])]
def source19872 : List (Row Arg) := [.pair .wadd (.ref 0) (.ref 1), .pair .ushr (.ref 3) (.imm 16), .pair .bit_and (.ref 5) (.imm 65535), .pair .ushr (.ref 3) (.imm 0), .pair .bit_and (.ref 7) (.imm 65535), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 4) (.ref 2), .sel (.ref 9) (.ref 10) (.imm 0), .pair .le (.ref 6) (.ref 8), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 11) (.ref 13) (.imm 0)]
def machineProc19872 : Proc Load := ⟨4, native19872, (.ldr 14), 128⟩
def vmProc19872 : Proc Arg := ⟨4, source19872, (.ref 14), 128⟩
theorem checked19872 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native19872 (.ldr 14) =
      (vm calls (.ref 14) source19872 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native19872 (.ldr 14)
    source19872 (.ref 14) rfl rfl
#print axioms checked19872

def native20124 : List (Row Load) := [.pair .bit_xor (.ldr 0) (.ldr 1), .pair .wmul (.ldr 2) (.wide 435 [⟨2, 256⟩])]
def source20124 : List (Row Arg) := [.pair .bit_xor (.ref 0) (.ref 1), .pair .wmul (.ref 2) (.imm 1099511628211)]
def machineProc20124 : Proc Load := ⟨2, native20124, (.ldr 3), 48⟩
def vmProc20124 : Proc Arg := ⟨2, source20124, (.ref 3), 48⟩
theorem checked20124 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native20124 (.ldr 3) =
      (vm calls (.ref 3) source20124 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native20124 (.ldr 3)
    source20124 (.ref 3) rfl rfl
#print axioms checked20124

def native20192 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 32767 []), .pair .bit_and (.ldr 1) (.wide 65535 []), .pair .bit_and (.ldr 2) (.wide 255 []), .pair .bit_and (.ldr 3) (.wide 511 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .ushr (.ldr 7) (.wide 1 []), .pair .bit_and (.ldr 4) (.wide 32767 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .shl (.ldr 11) (.wide 15 []), .pair .bit_or (.ldr 10) (.ldr 12), .pair .bit_and (.ldr 13) (.wide 65535 [⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .shl (.ldr 15) (.wide 16 []), .pair .bit_or (.ldr 14) (.ldr 16), .pair .bit_and (.ldr 17) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .shl (.ldr 19) (.wide 32 []), .pair .bit_or (.ldr 18) (.ldr 20), .pair .bit_and (.ldr 21) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 9) (.wide 255 []), .pair .shl (.ldr 23) (.wide 40 []), .pair .bit_or (.ldr 22) (.ldr 24), .call 34424 [(.ldr 25)], .pair .bit_and (.ldr 25) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩]), .pair .bit_and (.ldr 26) (.wide 65535 []), .pair .shl (.ldr 28) (.wide 48 []), .pair .bit_or (.ldr 27) (.ldr 29)]
def source20192 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 32767), .pair .bit_and (.ref 1) (.imm 65535), .pair .bit_and (.ref 2) (.imm 255), .pair .bit_and (.ref 3) (.imm 511), .pair .bit_and (.ref 7) (.imm 1), .pair .ushr (.ref 7) (.imm 1), .pair .bit_and (.ref 4) (.imm 18446744073709518847), .pair .bit_and (.ref 8) (.imm 1), .pair .shl (.ref 11) (.imm 15), .pair .bit_or (.ref 10) (.ref 12), .pair .bit_and (.ref 13) (.imm 18446744069414649855), .pair .bit_and (.ref 5) (.imm 65535), .pair .shl (.ref 15) (.imm 16), .pair .bit_or (.ref 14) (.ref 16), .pair .bit_and (.ref 17) (.imm 18446742978492891135), .pair .bit_and (.ref 6) (.imm 255), .pair .shl (.ref 19) (.imm 32), .pair .bit_or (.ref 18) (.ref 20), .pair .bit_and (.ref 21) (.imm 18446463698244468735), .pair .bit_and (.ref 9) (.imm 255), .pair .shl (.ref 23) (.imm 40), .pair .bit_or (.ref 22) (.ref 24), .call 34424 [(.ref 25)], .pair .bit_and (.ref 25) (.imm 281474976710655), .pair .bit_and (.ref 26) (.imm 65535), .pair .shl (.ref 28) (.imm 48), .pair .bit_or (.ref 27) (.ref 29)]
def machineProc20192 : Proc Load := ⟨4, native20192, (.ldr 30), 256⟩
def vmProc20192 : Proc Arg := ⟨4, source20192, (.ref 30), 256⟩
theorem checked20192 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 256 native20192 (.ldr 30) =
      (vm calls (.ref 30) source20192 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 256 native20192 (.ldr 30)
    source20192 (.ref 30) rfl rfl
#print axioms checked20192

def native20716 : List (Row Load) := [.pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 15 []), .sel (.ldr 4) (.ldr 5) (.wide 0 []), .pair .ushr (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .eq (.ldr 8) (.wide 1 []), .sel (.ldr 6) (.ldr 9) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .pair .lt (.ldr 3) (.wide 64 []), .sel (.ldr 12) (.wide 200 []) (.wide 429 []), .sel (.ldr 11) (.ldr 13) (.wide 403 []), .sel (.ldr 10) (.ldr 14) (.wide 404 [])]
def source20716 : List (Row Arg) := [.pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 15), .sel (.ref 4) (.ref 5) (.imm 0), .pair .ushr (.ref 0) (.ref 1), .pair .bit_and (.ref 7) (.imm 1), .pair .eq (.ref 8) (.imm 1), .sel (.ref 6) (.ref 9) (.imm 0), .pair .eq (.ref 2) (.imm 1), .pair .lt (.ref 3) (.imm 64), .sel (.ref 12) (.imm 200) (.imm 429), .sel (.ref 11) (.ref 13) (.imm 403), .sel (.ref 10) (.ref 14) (.imm 404)]
def machineProc20716 : Proc Load := ⟨4, native20716, (.ldr 15), 144⟩
def vmProc20716 : Proc Arg := ⟨4, source20716, (.ref 15), 144⟩
theorem checked20716 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native20716 (.ldr 15) =
      (vm calls (.ref 15) source20716 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native20716 (.ldr 15)
    source20716 (.ref 15) rfl rfl
#print axioms checked20716

def native21008 : List (Row Load) := [.pair .wadd (.ldr 0) (.ldr 1), .pair .shr (.ldr 2) (.wide 16 [])]
def source21008 : List (Row Arg) := [.pair .wadd (.ref 0) (.ref 1), .pair .shr (.ref 2) (.imm 16)]
def machineProc21008 : Proc Load := ⟨2, native21008, (.ldr 3), 48⟩
def vmProc21008 : Proc Arg := ⟨2, source21008, (.ref 3), 48⟩
theorem checked21008 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native21008 (.ldr 3) =
      (vm calls (.ref 3) source21008 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native21008 (.ldr 3)
    source21008 (.ref 3) rfl rfl
#print axioms checked21008

def native21072 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65528 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩])]
def source21072 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 18446744073709551608)]
def machineProc21072 : Proc Load := ⟨1, native21072, (.ldr 1), 32⟩
def vmProc21072 : Proc Arg := ⟨1, source21072, (.ref 1), 32⟩
theorem checked21072 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native21072 (.ldr 1) =
      (vm calls (.ref 1) source21072 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native21072 (.ldr 1)
    source21072 (.ref 1) rfl rfl
#print axioms checked21072

def native21128 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .bit_and (.ldr 1) (.wide 65535 []), .pair .eq (.ldr 4) (.ldr 5), .pair .ushr (.ldr 2) (.wide 15 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 9 []), .pair .bit_and (.ldr 9) (.wide 1 []), .pair .bit_and (.ldr 2) (.wide 15 []), .pair .eq (.ldr 8) (.wide 1 []), .pair .eq (.ldr 10) (.wide 0 []), .pair .eq (.ldr 11) (.wide 0 []), .pair .gt (.ldr 3) (.wide 0 []), .sel (.ldr 15) (.wide 1 []) (.wide 0 []), .pair .eq (.ldr 11) (.wide 3 []), .sel (.ldr 17) (.wide 3 []) (.wide 0 []), .sel (.ldr 14) (.ldr 16) (.ldr 18), .sel (.ldr 13) (.ldr 19) (.wide 0 []), .sel (.ldr 12) (.ldr 20) (.wide 0 []), .sel (.ldr 6) (.ldr 21) (.wide 0 [])]
def source21128 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .bit_and (.ref 1) (.imm 65535), .pair .eq (.ref 4) (.ref 5), .pair .ushr (.ref 2) (.imm 15), .pair .bit_and (.ref 7) (.imm 1), .pair .ushr (.ref 2) (.imm 9), .pair .bit_and (.ref 9) (.imm 1), .pair .bit_and (.ref 2) (.imm 15), .pair .eq (.ref 8) (.imm 1), .pair .eq (.ref 10) (.imm 0), .pair .eq (.ref 11) (.imm 0), .pair .gt (.ref 3) (.imm 0), .sel (.ref 15) (.imm 1) (.imm 0), .pair .eq (.ref 11) (.imm 3), .sel (.ref 17) (.imm 3) (.imm 0), .sel (.ref 14) (.ref 16) (.ref 18), .sel (.ref 13) (.ref 19) (.imm 0), .sel (.ref 12) (.ref 20) (.imm 0), .sel (.ref 6) (.ref 21) (.imm 0)]
def machineProc21128 : Proc Load := ⟨4, native21128, (.ldr 22), 192⟩
def vmProc21128 : Proc Arg := ⟨4, source21128, (.ref 22), 192⟩
theorem checked21128 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native21128 (.ldr 22) =
      (vm calls (.ref 22) source21128 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native21128 (.ldr 22)
    source21128 (.ref 22) rfl rfl
#print axioms checked21128

def native21544 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .gt (.ldr 2) (.wide 0 []), .pair .eq (.ldr 1) (.ldr 2), .sel (.ldr 4) (.ldr 5) (.wide 0 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 3) (.wide 2 []), .sel (.ldr 8) (.wide 2 []) (.wide 0 []), .sel (.ldr 7) (.wide 1 []) (.ldr 9), .pair .eq (.ldr 3) (.wide 2 []), .sel (.ldr 11) (.wide 2 []) (.wide 0 []), .sel (.ldr 6) (.ldr 10) (.ldr 12)]
def source21544 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .gt (.ref 2) (.imm 0), .pair .eq (.ref 1) (.ref 2), .sel (.ref 4) (.ref 5) (.imm 0), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 3) (.imm 2), .sel (.ref 8) (.imm 2) (.imm 0), .sel (.ref 7) (.imm 1) (.ref 9), .pair .eq (.ref 3) (.imm 2), .sel (.ref 11) (.imm 2) (.imm 0), .sel (.ref 6) (.ref 10) (.ref 12)]
def machineProc21544 : Proc Load := ⟨3, native21544, (.ldr 13), 128⟩
def vmProc21544 : Proc Arg := ⟨3, source21544, (.ref 13), 128⟩
theorem checked21544 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native21544 (.ldr 13) =
      (vm calls (.ref 13) source21544 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native21544 (.ldr 13)
    source21544 (.ref 13) rfl rfl
#print axioms checked21544

def native21816 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 1) (.wide 15 []), .pair .ushr (.ldr 0) (.wide 20 []), .pair .bit_and (.ldr 3) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 21 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .eq (.ldr 6) (.wide 1 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .gt (.ldr 2) (.wide 0 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.ldr 10), .sel (.ldr 7) (.ldr 11) (.wide 0 [])]
def source21816 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 1) (.imm 15), .pair .ushr (.ref 0) (.imm 20), .pair .bit_and (.ref 3) (.imm 1), .pair .ushr (.ref 0) (.imm 21), .pair .bit_and (.ref 5) (.imm 1), .pair .eq (.ref 6) (.imm 1), .pair .eq (.ref 4) (.imm 1), .pair .gt (.ref 2) (.imm 0), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.imm 1) (.ref 10), .sel (.ref 7) (.ref 11) (.imm 0)]
def machineProc21816 : Proc Load := ⟨1, native21816, (.ldr 12), 112⟩
def vmProc21816 : Proc Arg := ⟨1, source21816, (.ref 12), 112⟩
theorem checked21816 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native21816 (.ldr 12) =
      (vm calls (.ref 12) source21816 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native21816 (.ldr 12)
    source21816 (.ref 12) rfl rfl
#print axioms checked21816

def native22072 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 17 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 18 []), .pair .bit_and (.ldr 10) (.wide 255 []), .pair .ge (.ldr 5) (.wide 1 []), .pair .le (.ldr 5) (.wide 64 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 13) (.ldr 14) (.wide 0 []), .sel (.ldr 12) (.ldr 15) (.wide 0 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 16384 []), .sel (.ldr 17) (.ldr 18) (.wide 0 []), .call 8312 [(.ldr 2), (.ldr 9), (.ldr 3)], .pair .eq (.ldr 20) (.wide 1 []), .pair .eq (.ldr 9) (.wide 1 []), .pair .lt (.ldr 11) (.wide 255 []), .sel (.ldr 22) (.wide 1 []) (.ldr 23), .pair .eq (.ldr 9) (.wide 1 []), .sel (.ldr 25) (.wide 200 []) (.wide 201 []), .sel (.ldr 24) (.ldr 26) (.wide 507 []), .sel (.ldr 21) (.ldr 27) (.wide 409 []), .sel (.ldr 19) (.ldr 28) (.wide 413 []), .sel (.ldr 16) (.ldr 29) (.wide 400 [])]
def source22072 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 0) (.imm 17), .pair .bit_and (.ref 8) (.imm 1), .pair .ushr (.ref 0) (.imm 18), .pair .bit_and (.ref 10) (.imm 255), .pair .ge (.ref 5) (.imm 1), .pair .le (.ref 5) (.imm 64), .pair .eq (.ref 7) (.imm 1), .sel (.ref 13) (.ref 14) (.imm 0), .sel (.ref 12) (.ref 15) (.imm 0), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 16384), .sel (.ref 17) (.ref 18) (.imm 0), .call 8312 [(.ref 2), (.ref 9), (.ref 3)], .pair .eq (.ref 20) (.imm 1), .pair .eq (.ref 9) (.imm 1), .pair .lt (.ref 11) (.imm 255), .sel (.ref 22) (.imm 1) (.ref 23), .pair .eq (.ref 9) (.imm 1), .sel (.ref 25) (.imm 200) (.imm 201), .sel (.ref 24) (.ref 26) (.imm 507), .sel (.ref 21) (.ref 27) (.imm 409), .sel (.ref 19) (.ref 28) (.imm 413), .sel (.ref 16) (.ref 29) (.imm 400)]
def machineProc22072 : Proc Load := ⟨4, native22072, (.ldr 30), 256⟩
def vmProc22072 : Proc Arg := ⟨4, source22072, (.ref 30), 256⟩
theorem checked22072 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 256 native22072 (.ldr 30) =
      (vm calls (.ref 30) source22072 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 256 native22072 (.ldr 30)
    source22072 (.ref 30) rfl rfl
#print axioms checked22072

def native22660 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 2) (.wide 0 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 7) (.wide 422 []) (.wide 200 []), .sel (.ldr 6) (.wide 422 []) (.ldr 8), .sel (.ldr 5) (.wide 401 []) (.ldr 9), .sel (.ldr 4) (.wide 400 []) (.ldr 10)]
def source22660 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 2) (.imm 0), .pair .eq (.ref 3) (.imm 1), .sel (.ref 7) (.imm 422) (.imm 200), .sel (.ref 6) (.imm 422) (.ref 8), .sel (.ref 5) (.imm 401) (.ref 9), .sel (.ref 4) (.imm 400) (.ref 10)]
def machineProc22660 : Proc Load := ⟨4, native22660, (.ldr 11), 112⟩
def vmProc22660 : Proc Arg := ⟨4, source22660, (.ref 11), 112⟩
theorem checked22660 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native22660 (.ldr 11) =
      (vm calls (.ref 11) source22660 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native22660 (.ldr 11)
    source22660 (.ref 11) rfl rfl
#print axioms checked22660

def native22876 : List (Row Load) := [.pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .wsub (.ldr 2) (.ldr 3), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65535⟩]), .pair .gt (.ldr 5) (.wide 0 []), .pair .lt (.ldr 5) (.wide 0 [⟨1, 32768⟩]), .sel (.ldr 7) (.wide 1 []) (.wide 0 []), .sel (.ldr 6) (.ldr 8) (.wide 0 [])]
def source22876 : List (Row Arg) := [.pair .bit_and (.ref 1) (.imm 4294967295), .pair .bit_and (.ref 0) (.imm 4294967295), .pair .wsub (.ref 2) (.ref 3), .pair .bit_and (.ref 4) (.imm 4294967295), .pair .gt (.ref 5) (.imm 0), .pair .lt (.ref 5) (.imm 2147483648), .sel (.ref 7) (.imm 1) (.imm 0), .sel (.ref 6) (.ref 8) (.imm 0)]
def machineProc22876 : Proc Load := ⟨2, native22876, (.ldr 9), 96⟩
def vmProc22876 : Proc Arg := ⟨2, source22876, (.ref 9), 96⟩
theorem checked22876 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native22876 (.ldr 9) =
      (vm calls (.ref 9) source22876 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native22876 (.ldr 9)
    source22876 (.ref 9) rfl rfl
#print axioms checked22876

def native23076 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 3 []), .pair .eq (.ldr 1) (.wide 3 []), .pair .ushr (.ldr 0) (.wide 7 []), .pair .bit_and (.ldr 3) (.wide 1 []), .pair .eq (.ldr 4) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 53 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 54 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .bit_and (.ldr 7) (.ldr 9), .pair .eq (.ldr 10) (.wide 1 []), .sel (.ldr 11) (.wide 1 []) (.wide 0 []), .sel (.ldr 5) (.ldr 12) (.wide 1 []), .pair .eq (.ldr 9) (.wide 0 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 15) (.wide 1 []) (.wide 0 []), .sel (.ldr 14) (.ldr 16) (.wide 1 []), .pair .eq (.ldr 13) (.wide 1 []), .sel (.ldr 18) (.ldr 17) (.wide 0 []), .sel (.ldr 2) (.ldr 19) (.wide 1 [])]
def source23076 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 3), .pair .eq (.ref 1) (.imm 3), .pair .ushr (.ref 0) (.imm 7), .pair .bit_and (.ref 3) (.imm 1), .pair .eq (.ref 4) (.imm 0), .pair .ushr (.ref 0) (.imm 53), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 0) (.imm 54), .pair .bit_and (.ref 8) (.imm 1), .pair .bit_and (.ref 7) (.ref 9), .pair .eq (.ref 10) (.imm 1), .sel (.ref 11) (.imm 1) (.imm 0), .sel (.ref 5) (.ref 12) (.imm 1), .pair .eq (.ref 9) (.imm 0), .pair .eq (.ref 7) (.imm 1), .sel (.ref 15) (.imm 1) (.imm 0), .sel (.ref 14) (.ref 16) (.imm 1), .pair .eq (.ref 13) (.imm 1), .sel (.ref 18) (.ref 17) (.imm 0), .sel (.ref 2) (.ref 19) (.imm 1)]
def machineProc23076 : Proc Load := ⟨1, native23076, (.ldr 20), 176⟩
def vmProc23076 : Proc Arg := ⟨1, source23076, (.ref 20), 176⟩
theorem checked23076 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native23076 (.ldr 20) =
      (vm calls (.ref 20) source23076 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native23076 (.ldr 20)
    source23076 (.ref 20) rfl rfl
#print axioms checked23076

def native23496 : List (Row Load) := [.pair .ge (.ldr 2) (.wide 1 []), .pair .le (.ldr 2) (.wide 512 []), .sel (.ldr 3) (.ldr 4) (.wide 0 []), .pair .ge (.ldr 2) (.wide 1 []), .pair .le (.ldr 2) (.wide 1024 []), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .eq (.ldr 0) (.wide 4 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 0) (.wide 2 []), .sel (.ldr 5) (.wide 200 []) (.wide 400 []), .pair .eq (.ldr 0) (.wide 5 []), .sel (.ldr 8) (.wide 200 []) (.wide 400 []), .pair .eq (.ldr 0) (.wide 3 []), .sel (.ldr 16) (.wide 200 []) (.wide 400 []), .sel (.ldr 14) (.ldr 15) (.ldr 17), .sel (.ldr 12) (.ldr 13) (.ldr 18), .sel (.ldr 11) (.wide 401 []) (.ldr 19), .sel (.ldr 10) (.wide 200 []) (.ldr 20), .sel (.ldr 9) (.wide 403 []) (.ldr 21)]
def source23496 : List (Row Arg) := [.pair .ge (.ref 2) (.imm 1), .pair .le (.ref 2) (.imm 512), .sel (.ref 3) (.ref 4) (.imm 0), .pair .ge (.ref 2) (.imm 1), .pair .le (.ref 2) (.imm 1024), .sel (.ref 6) (.ref 7) (.imm 0), .pair .eq (.ref 0) (.imm 4), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 0) (.imm 2), .sel (.ref 5) (.imm 200) (.imm 400), .pair .eq (.ref 0) (.imm 5), .sel (.ref 8) (.imm 200) (.imm 400), .pair .eq (.ref 0) (.imm 3), .sel (.ref 16) (.imm 200) (.imm 400), .sel (.ref 14) (.ref 15) (.ref 17), .sel (.ref 12) (.ref 13) (.ref 18), .sel (.ref 11) (.imm 401) (.ref 19), .sel (.ref 10) (.imm 200) (.ref 20), .sel (.ref 9) (.imm 403) (.ref 21)]
def machineProc23496 : Proc Load := ⟨3, native23496, (.ldr 22), 192⟩
def vmProc23496 : Proc Arg := ⟨3, source23496, (.ref 22), 192⟩
theorem checked23496 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native23496 (.ldr 22) =
      (vm calls (.ref 22) source23496 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native23496 (.ldr 22)
    source23496 (.ref 22) rfl rfl
#print axioms checked23496

def native23972 : List (Row Load) := [.pair .lt (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .gt (.ldr 1) (.wide 7 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .shl (.wide 1 []) (.ldr 1), .pair .bit_xor (.wide 255 []) (.ldr 7), .pair .bit_and (.ldr 6) (.ldr 8), .sel (.ldr 4) (.ldr 5) (.ldr 9), .sel (.ldr 2) (.ldr 3) (.ldr 10)]
def source23972 : List (Row Arg) := [.pair .lt (.ref 1) (.imm 0), .pair .bit_and (.ref 0) (.imm 255), .pair .gt (.ref 1) (.imm 7), .pair .bit_and (.ref 0) (.imm 255), .pair .bit_and (.ref 0) (.imm 255), .pair .shl (.imm 1) (.ref 1), .pair .bit_xor (.imm 255) (.ref 7), .pair .bit_and (.ref 6) (.ref 8), .sel (.ref 4) (.ref 5) (.ref 9), .sel (.ref 2) (.ref 3) (.ref 10)]
def machineProc23972 : Proc Load := ⟨2, native23972, (.ldr 11), 112⟩
def vmProc23972 : Proc Arg := ⟨2, source23972, (.ref 11), 112⟩
theorem checked23972 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native23972 (.ldr 11) =
      (vm calls (.ref 11) source23972 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native23972 (.ldr 11)
    source23972 (.ref 11) rfl rfl
#print axioms checked23972

def native24188 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 32768 []), .pair .le (.ldr 1) (.wide 1232 []), .sel (.ldr 3) (.wide 1 []) (.wide 0 []), .pair .eq (.ldr 0) (.wide 34560 []), .pair .ge (.ldr 1) (.wide 16 []), .sel (.ldr 6) (.wide 2 []) (.wide 0 []), .sel (.ldr 5) (.ldr 7) (.wide 0 []), .sel (.ldr 2) (.ldr 4) (.ldr 8)]
def source24188 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 32768), .pair .le (.ref 1) (.imm 1232), .sel (.ref 3) (.imm 1) (.imm 0), .pair .eq (.ref 0) (.imm 34560), .pair .ge (.ref 1) (.imm 16), .sel (.ref 6) (.imm 2) (.imm 0), .sel (.ref 5) (.ref 7) (.imm 0), .sel (.ref 2) (.ref 4) (.ref 8)]
def machineProc24188 : Proc Load := ⟨2, native24188, (.ldr 9), 96⟩
def vmProc24188 : Proc Arg := ⟨2, source24188, (.ref 9), 96⟩
theorem checked24188 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native24188 (.ldr 9) =
      (vm calls (.ref 9) source24188 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native24188 (.ldr 9)
    source24188 (.ref 9) rfl rfl
#print axioms checked24188

def native24396 : List (Row Load) := [.pair .ushr (.ldr 2) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 1 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 2 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .eq (.ldr 1) (.wide 80 []), .pair .eq (.ldr 1) (.wide 443 []), .sel (.ldr 10) (.wide 1 []) (.ldr 11), .pair .eq (.ldr 9) (.wide 1 []), .pair .gt (.ldr 3) (.wide 0 []), .sel (.ldr 13) (.ldr 14) (.wide 1 []), .sel (.ldr 15) (.wide 1 []) (.wide 2 []), .pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 19) (.wide 1 []) (.ldr 16), .sel (.ldr 12) (.ldr 20) (.wide 0 []), .sel (.ldr 18) (.wide 0 []) (.ldr 21), .sel (.ldr 17) (.wide 1 []) (.ldr 22)]
def source24396 : List (Row Arg) := [.pair .ushr (.ref 2) (.imm 0), .pair .bit_and (.ref 4) (.imm 1), .pair .ushr (.ref 2) (.imm 1), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 2) (.imm 2), .pair .bit_and (.ref 8) (.imm 1), .pair .eq (.ref 1) (.imm 80), .pair .eq (.ref 1) (.imm 443), .sel (.ref 10) (.imm 1) (.ref 11), .pair .eq (.ref 9) (.imm 1), .pair .gt (.ref 3) (.imm 0), .sel (.ref 13) (.ref 14) (.imm 1), .sel (.ref 15) (.imm 1) (.imm 2), .pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 5) (.imm 1), .pair .eq (.ref 7) (.imm 1), .sel (.ref 19) (.imm 1) (.ref 16), .sel (.ref 12) (.ref 20) (.imm 0), .sel (.ref 18) (.imm 0) (.ref 21), .sel (.ref 17) (.imm 1) (.ref 22)]
def machineProc24396 : Proc Load := ⟨4, native24396, (.ldr 23), 208⟩
def vmProc24396 : Proc Arg := ⟨4, source24396, (.ref 23), 208⟩
theorem checked24396 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native24396 (.ldr 23) =
      (vm calls (.ref 23) source24396 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native24396 (.ldr 23)
    source24396 (.ref 23) rfl rfl
#print axioms checked24396

def native24840 : List (Row Load) := [.pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 3) (.wide 1 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65023⟩]), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .shl (.ldr 9) (.wide 57 []), .pair .bit_or (.ldr 8) (.ldr 10), .sel (.ldr 5) (.ldr 11) (.ldr 0), .pair .ushr (.ldr 1) (.wide 1 []), .pair .bit_and (.ldr 13) (.wide 1 []), .pair .eq (.ldr 14) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 1 []), .pair .bit_and (.ldr 16) (.wide 3 []), .pair .bit_and (.ldr 12) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 62463⟩]), .pair .bit_and (.ldr 17) (.wide 3 []), .pair .shl (.ldr 19) (.wide 58 []), .pair .bit_or (.ldr 18) (.ldr 20), .sel (.ldr 15) (.ldr 21) (.ldr 12), .pair .ushr (.ldr 1) (.wide 2 []), .pair .bit_and (.ldr 23) (.wide 1 []), .pair .eq (.ldr 24) (.wide 1 []), .pair .bit_and (.ldr 22) (.wide 65535 [⟨1, 65295⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 3 []) (.wide 15 []), .pair .shl (.ldr 27) (.wide 20 []), .pair .bit_or (.ldr 26) (.ldr 28), .sel (.ldr 25) (.ldr 29) (.ldr 22), .pair .ushr (.ldr 1) (.wide 3 []), .pair .bit_and (.ldr 31) (.wide 1 []), .pair .eq (.ldr 32) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 3 []), .pair .bit_and (.ldr 34) (.wide 1 []), .pair .bit_and (.ldr 30) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 61439⟩]), .pair .bit_and (.ldr 35) (.wide 1 []), .pair .shl (.ldr 37) (.wide 60 []), .pair .bit_or (.ldr 36) (.ldr 38), .sel (.ldr 33) (.ldr 39) (.ldr 30), .pair .ushr (.ldr 1) (.wide 4 []), .pair .bit_and (.ldr 41) (.wide 1 []), .pair .eq (.ldr 42) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 4 []), .pair .bit_and (.ldr 44) (.wide 1 []), .pair .bit_and (.ldr 40) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 49151⟩]), .pair .bit_and (.ldr 45) (.wide 1 []), .pair .shl (.ldr 47) (.wide 62 []), .pair .bit_or (.ldr 46) (.ldr 48), .sel (.ldr 43) (.ldr 49) (.ldr 40), .pair .bit_and (.ldr 1) (.wide 31 []), .pair .gt (.ldr 51) (.wide 0 []), .pair .bit_and (.ldr 50) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65279⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 54) (.wide 56 []), .pair .bit_or (.ldr 53) (.ldr 55), .sel (.ldr 52) (.ldr 56) (.ldr 50)]
def source24840 : List (Row Arg) := [.pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 3) (.imm 1), .pair .eq (.ref 4) (.imm 1), .pair .ushr (.ref 2) (.imm 0), .pair .bit_and (.ref 6) (.imm 1), .pair .bit_and (.ref 0) (.imm 18302628885633695743), .pair .bit_and (.ref 7) (.imm 1), .pair .shl (.ref 9) (.imm 57), .pair .bit_or (.ref 8) (.ref 10), .sel (.ref 5) (.ref 11) (.ref 0), .pair .ushr (.ref 1) (.imm 1), .pair .bit_and (.ref 13) (.imm 1), .pair .eq (.ref 14) (.imm 1), .pair .ushr (.ref 2) (.imm 1), .pair .bit_and (.ref 16) (.imm 3), .pair .bit_and (.ref 12) (.imm 17582052945254416383), .pair .bit_and (.ref 17) (.imm 3), .pair .shl (.ref 19) (.imm 58), .pair .bit_or (.ref 18) (.ref 20), .sel (.ref 15) (.ref 21) (.ref 12), .pair .ushr (.ref 1) (.imm 2), .pair .bit_and (.ref 23) (.imm 1), .pair .eq (.ref 24) (.imm 1), .pair .bit_and (.ref 22) (.imm 18446744073693822975), .pair .bit_and (.imm 3) (.imm 15), .pair .shl (.ref 27) (.imm 20), .pair .bit_or (.ref 26) (.ref 28), .sel (.ref 25) (.ref 29) (.ref 22), .pair .ushr (.ref 1) (.imm 3), .pair .bit_and (.ref 31) (.imm 1), .pair .eq (.ref 32) (.imm 1), .pair .ushr (.ref 2) (.imm 3), .pair .bit_and (.ref 34) (.imm 1), .pair .bit_and (.ref 30) (.imm 17293822569102704639), .pair .bit_and (.ref 35) (.imm 1), .pair .shl (.ref 37) (.imm 60), .pair .bit_or (.ref 36) (.ref 38), .sel (.ref 33) (.ref 39) (.ref 30), .pair .ushr (.ref 1) (.imm 4), .pair .bit_and (.ref 41) (.imm 1), .pair .eq (.ref 42) (.imm 1), .pair .ushr (.ref 2) (.imm 4), .pair .bit_and (.ref 44) (.imm 1), .pair .bit_and (.ref 40) (.imm 13835058055282163711), .pair .bit_and (.ref 45) (.imm 1), .pair .shl (.ref 47) (.imm 62), .pair .bit_or (.ref 46) (.ref 48), .sel (.ref 43) (.ref 49) (.ref 40), .pair .bit_and (.ref 1) (.imm 31), .pair .gt (.ref 51) (.imm 0), .pair .bit_and (.ref 50) (.imm 18374686479671623679), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 54) (.imm 56), .pair .bit_or (.ref 53) (.ref 55), .sel (.ref 52) (.ref 56) (.ref 50)]
def machineProc24840 : Proc Load := ⟨3, native24840, (.ldr 57), 480⟩
def vmProc24840 : Proc Arg := ⟨3, source24840, (.ref 57), 480⟩
theorem checked24840 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 480 native24840 (.ldr 57) =
      (vm calls (.ref 57) source24840 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 480 native24840 (.ldr 57)
    source24840 (.ref 57) rfl rfl
#print axioms checked24840

def native25900 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 5) (.wide 1 []) (.wide 109 []), .sel (.ldr 4) (.ldr 6) (.wide 40 []), .sel (.ldr 3) (.ldr 7) (.wide 40 [])]
def source25900 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 1), .sel (.ref 5) (.imm 1) (.imm 109), .sel (.ref 4) (.ref 6) (.imm 40), .sel (.ref 3) (.ref 7) (.imm 40)]
def machineProc25900 : Proc Load := ⟨3, native25900, (.ldr 8), 80⟩
def vmProc25900 : Proc Arg := ⟨3, source25900, (.ref 8), 80⟩
theorem checked25900 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native25900 (.ldr 8) =
      (vm calls (.ref 8) source25900 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native25900 (.ldr 8)
    source25900 (.ref 8) rfl rfl
#print axioms checked25900

def native26068 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .call 27800 [(.ldr 1)], .pair .wadd (.ldr 4) (.ldr 5), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .call 18272 [(.ldr 3)], .pair .wadd (.ldr 7) (.ldr 8), .pair .wadd (.ldr 6) (.ldr 9), .pair .bit_and (.ldr 10) (.wide 65535 [⟨1, 65535⟩])]
def source26068 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .call 27800 [(.ref 1)], .pair .wadd (.ref 4) (.ref 5), .pair .bit_and (.ref 2) (.imm 4294967295), .call 18272 [(.ref 3)], .pair .wadd (.ref 7) (.ref 8), .pair .wadd (.ref 6) (.ref 9), .pair .bit_and (.ref 10) (.imm 4294967295)]
def machineProc26068 : Proc Load := ⟨4, native26068, (.ldr 11), 112⟩
def vmProc26068 : Proc Arg := ⟨4, source26068, (.ref 11), 112⟩
theorem checked26068 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native26068 (.ldr 11) =
      (vm calls (.ref 11) source26068 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native26068 (.ldr 11)
    source26068 (.ref 11) rfl rfl
#print axioms checked26068

def native26248 : List (Row Load) := [.pair .wsub (.ldr 0) (.ldr 1), .pair .eq (.ldr 3) (.wide 1 []), .pair .gt (.ldr 2) (.wide 0 []), .pair .ge (.ldr 4) (.ldr 2), .sel (.ldr 7) (.wide 1 []) (.wide 0 []), .sel (.ldr 6) (.ldr 8) (.wide 0 []), .sel (.ldr 5) (.ldr 9) (.wide 0 [])]
def source26248 : List (Row Arg) := [.pair .wsub (.ref 0) (.ref 1), .pair .eq (.ref 3) (.imm 1), .pair .gt (.ref 2) (.imm 0), .pair .ge (.ref 4) (.ref 2), .sel (.ref 7) (.imm 1) (.imm 0), .sel (.ref 6) (.ref 8) (.imm 0), .sel (.ref 5) (.ref 9) (.imm 0)]
def machineProc26248 : Proc Load := ⟨4, native26248, (.ldr 10), 96⟩
def vmProc26248 : Proc Arg := ⟨4, source26248, (.ref 10), 96⟩
theorem checked26248 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native26248 (.ldr 10) =
      (vm calls (.ref 10) source26248 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native26248 (.ldr 10)
    source26248 (.ref 10) rfl rfl
#print axioms checked26248

def native26436 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 1 []), .pair .le (.ldr 0) (.wide 8 []), .sel (.ldr 4) (.ldr 5) (.wide 0 []), .pair .wsub (.ldr 0) (.wide 1 []), .pair .ushr (.ldr 2) (.ldr 7), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .eq (.ldr 9) (.wide 1 []), .sel (.ldr 6) (.ldr 10) (.wide 0 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 12) (.ldr 13) (.wide 0 []), .pair .eq (.ldr 1) (.wide 3 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 18) (.wide 200 []) (.wide 401 []), .sel (.ldr 17) (.ldr 19) (.wide 405 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 21) (.wide 200 []) (.wide 401 []), .sel (.ldr 14) (.wide 200 []) (.ldr 22), .sel (.ldr 16) (.ldr 20) (.ldr 23), .sel (.ldr 11) (.ldr 24) (.wide 404 []), .sel (.ldr 15) (.wide 403 []) (.ldr 25)]
def source26436 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 1), .pair .le (.ref 0) (.imm 8), .sel (.ref 4) (.ref 5) (.imm 0), .pair .wsub (.ref 0) (.imm 1), .pair .ushr (.ref 2) (.ref 7), .pair .bit_and (.ref 8) (.imm 1), .pair .eq (.ref 9) (.imm 1), .sel (.ref 6) (.ref 10) (.imm 0), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 1), .sel (.ref 12) (.ref 13) (.imm 0), .pair .eq (.ref 1) (.imm 3), .pair .eq (.ref 0) (.imm 3), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 3) (.imm 1), .sel (.ref 18) (.imm 200) (.imm 401), .sel (.ref 17) (.ref 19) (.imm 405), .pair .eq (.ref 3) (.imm 1), .sel (.ref 21) (.imm 200) (.imm 401), .sel (.ref 14) (.imm 200) (.ref 22), .sel (.ref 16) (.ref 20) (.ref 23), .sel (.ref 11) (.ref 24) (.imm 404), .sel (.ref 15) (.imm 403) (.ref 25)]
def machineProc26436 : Proc Load := ⟨4, native26436, (.ldr 26), 224⟩
def vmProc26436 : Proc Arg := ⟨4, source26436, (.ref 26), 224⟩
theorem checked26436 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native26436 (.ldr 26) =
      (vm calls (.ref 26) source26436 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native26436 (.ldr 26)
    source26436 (.ref 26) rfl rfl
#print axioms checked26436

def native26964 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 24 []), .pair .bit_and (.ldr 5) (.wide 255 []), .pair .eq (.ldr 4) (.wide 43518 []), .pair .eq (.ldr 6) (.wide 127 []), .pair .eq (.ldr 6) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.ldr 9), .sel (.ldr 10) (.wide 0 []) (.ldr 2), .sel (.ldr 7) (.wide 0 []) (.ldr 11), .pair .eq (.ldr 1) (.wide 0 []), .sel (.ldr 13) (.wide 1 []) (.ldr 12)]
def source26964 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 3) (.imm 65535), .pair .ushr (.ref 0) (.imm 24), .pair .bit_and (.ref 5) (.imm 255), .pair .eq (.ref 4) (.imm 43518), .pair .eq (.ref 6) (.imm 127), .pair .eq (.ref 6) (.imm 0), .sel (.ref 8) (.imm 1) (.ref 9), .sel (.ref 10) (.imm 0) (.ref 2), .sel (.ref 7) (.imm 0) (.ref 11), .pair .eq (.ref 1) (.imm 0), .sel (.ref 13) (.imm 1) (.ref 12)]
def machineProc26964 : Proc Load := ⟨3, native26964, (.ldr 14), 128⟩
def vmProc26964 : Proc Arg := ⟨3, source26964, (.ref 14), 128⟩
theorem checked26964 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native26964 (.ldr 14) =
      (vm calls (.ref 14) source26964 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native26964 (.ldr 14)
    source26964 (.ref 14) rfl rfl
#print axioms checked26964

def native27240 : List (Row Load) := [.pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 7 []), .sel (.ldr 3) (.ldr 4) (.wide 0 []), .pair .ushr (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 5) (.ldr 8) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 10) (.wide 1 []) (.wide 0 []), .sel (.ldr 9) (.ldr 11) (.wide 0 [])]
def source27240 : List (Row Arg) := [.pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 7), .sel (.ref 3) (.ref 4) (.imm 0), .pair .ushr (.ref 0) (.ref 1), .pair .bit_and (.ref 6) (.imm 1), .pair .eq (.ref 7) (.imm 1), .sel (.ref 5) (.ref 8) (.imm 0), .pair .eq (.ref 2) (.imm 1), .sel (.ref 10) (.imm 1) (.imm 0), .sel (.ref 9) (.ref 11) (.imm 0)]
def machineProc27240 : Proc Load := ⟨3, native27240, (.ldr 12), 112⟩
def vmProc27240 : Proc Arg := ⟨3, source27240, (.ref 12), 112⟩
theorem checked27240 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native27240 (.ldr 12) =
      (vm calls (.ref 12) source27240 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native27240 (.ldr 12)
    source27240 (.ref 12) rfl rfl
#print axioms checked27240

def native27484 : List (Row Load) := [.pair .lt (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .gt (.ldr 1) (.wide 7 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .shl (.wide 1 []) (.ldr 1), .pair .bit_or (.ldr 6) (.ldr 7), .sel (.ldr 4) (.ldr 5) (.ldr 8), .sel (.ldr 2) (.ldr 3) (.ldr 9)]
def source27484 : List (Row Arg) := [.pair .lt (.ref 1) (.imm 0), .pair .bit_and (.ref 0) (.imm 255), .pair .gt (.ref 1) (.imm 7), .pair .bit_and (.ref 0) (.imm 255), .pair .bit_and (.ref 0) (.imm 255), .pair .shl (.imm 1) (.ref 1), .pair .bit_or (.ref 6) (.ref 7), .sel (.ref 4) (.ref 5) (.ref 8), .sel (.ref 2) (.ref 3) (.ref 9)]
def machineProc27484 : Proc Load := ⟨2, native27484, (.ldr 10), 96⟩
def vmProc27484 : Proc Arg := ⟨2, source27484, (.ref 10), 96⟩
theorem checked27484 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native27484 (.ldr 10) =
      (vm calls (.ref 10) source27484 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native27484 (.ldr 10)
    source27484 (.ref 10) rfl rfl
#print axioms checked27484

def native27684 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 2) (.ldr 3), .sel (.ldr 4) (.wide 1 []) (.wide 0 [])]
def source27684 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .eq (.ref 2) (.ref 3), .sel (.ref 4) (.imm 1) (.imm 0)]
def machineProc27684 : Proc Load := ⟨2, native27684, (.ldr 5), 64⟩
def vmProc27684 : Proc Arg := ⟨2, source27684, (.ref 5), 64⟩
theorem checked27684 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native27684 (.ldr 5) =
      (vm calls (.ref 5) source27684 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native27684 (.ldr 5)
    source27684 (.ref 5) rfl rfl
#print axioms checked27684

def native27800 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .call 33048 [(.ldr 1), (.wide 7 [])], .call 33048 [(.ldr 1), (.wide 18 [])], .pair .bit_xor (.ldr 2) (.ldr 3), .pair .ushr (.ldr 1) (.wide 3 []), .pair .bit_xor (.ldr 4) (.ldr 5)]
def source27800 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .call 33048 [(.ref 1), (.imm 7)], .call 33048 [(.ref 1), (.imm 18)], .pair .bit_xor (.ref 2) (.ref 3), .pair .ushr (.ref 1) (.imm 3), .pair .bit_xor (.ref 4) (.ref 5)]
def machineProc27800 : Proc Load := ⟨1, native27800, (.ldr 6), 64⟩
def vmProc27800 : Proc Arg := ⟨1, source27800, (.ref 6), 64⟩
theorem checked27800 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native27800 (.ldr 6) =
      (vm calls (.ref 6) source27800 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native27800 (.ldr 6)
    source27800 (.ref 6) rfl rfl
#print axioms checked27800

def native27936 : List (Row Load) := [.pair .wadd (.ldr 0) (.ldr 1), .pair .gt (.ldr 3) (.ldr 2), .pair .lt (.ldr 3) (.wide 0 []), .sel (.ldr 5) (.wide 0 []) (.ldr 3), .sel (.ldr 4) (.ldr 2) (.ldr 6)]
def source27936 : List (Row Arg) := [.pair .wadd (.ref 0) (.ref 1), .pair .gt (.ref 3) (.ref 2), .pair .lt (.ref 3) (.imm 0), .sel (.ref 5) (.imm 0) (.ref 3), .sel (.ref 4) (.ref 2) (.ref 6)]
def machineProc27936 : Proc Load := ⟨3, native27936, (.ldr 7), 80⟩
def vmProc27936 : Proc Arg := ⟨3, source27936, (.ref 7), 80⟩
theorem checked27936 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native27936 (.ldr 7) =
      (vm calls (.ref 7) source27936 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native27936 (.ldr 7)
    source27936 (.ref 7) rfl rfl
#print axioms checked27936

def native28076 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .sel (.ldr 1) (.wide 2 []) (.wide 1 [])]
def source28076 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .sel (.ref 1) (.imm 2) (.imm 1)]
def machineProc28076 : Proc Load := ⟨1, native28076, (.ldr 2), 32⟩
def vmProc28076 : Proc Arg := ⟨1, source28076, (.ref 2), 32⟩
theorem checked28076 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native28076 (.ldr 2) =
      (vm calls (.ref 2) source28076 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native28076 (.ldr 2)
    source28076 (.ref 2) rfl rfl
#print axioms checked28076

def native28148 : List (Row Load) := [.call 6120 [(.ldr 0)], .call 36688 [(.ldr 0)], .pair .bit_and (.ldr 1) (.ldr 4), .pair .ne (.ldr 6) (.wide 0 []), .pair .bit_and (.ldr 2) (.ldr 5), .pair .eq (.ldr 8) (.ldr 5), .pair .le (.ldr 0) (.wide 5 []), .pair .ge (.ldr 0) (.wide 27 []), .pair .le (.ldr 0) (.wide 31 []), .sel (.ldr 11) (.ldr 12) (.wide 0 []), .pair .eq (.ldr 3) (.wide 0 []), .pair .eq (.ldr 0) (.wide 21 []), .sel (.ldr 9) (.wide 200 []) (.wide 403 []), .sel (.ldr 7) (.ldr 16) (.wide 404 []), .sel (.ldr 15) (.wide 200 []) (.ldr 17), .sel (.ldr 14) (.wide 401 []) (.ldr 18), .sel (.ldr 13) (.wide 200 []) (.ldr 19), .sel (.ldr 10) (.wide 200 []) (.ldr 20)]
def source28148 : List (Row Arg) := [.call 6120 [(.ref 0)], .call 36688 [(.ref 0)], .pair .bit_and (.ref 1) (.ref 4), .pair .ne (.ref 6) (.imm 0), .pair .bit_and (.ref 2) (.ref 5), .pair .eq (.ref 8) (.ref 5), .pair .le (.ref 0) (.imm 5), .pair .ge (.ref 0) (.imm 27), .pair .le (.ref 0) (.imm 31), .sel (.ref 11) (.ref 12) (.imm 0), .pair .eq (.ref 3) (.imm 0), .pair .eq (.ref 0) (.imm 21), .sel (.ref 9) (.imm 200) (.imm 403), .sel (.ref 7) (.ref 16) (.imm 404), .sel (.ref 15) (.imm 200) (.ref 17), .sel (.ref 14) (.imm 401) (.ref 18), .sel (.ref 13) (.imm 200) (.ref 19), .sel (.ref 10) (.imm 200) (.ref 20)]
def machineProc28148 : Proc Load := ⟨4, native28148, (.ldr 21), 192⟩
def vmProc28148 : Proc Arg := ⟨4, source28148, (.ref 21), 192⟩
theorem checked28148 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native28148 (.ldr 21) =
      (vm calls (.ref 21) source28148 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native28148 (.ldr 21)
    source28148 (.ref 21) rfl rfl
#print axioms checked28148

def native28560 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 15 []), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 48 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .call 34424 [(.ldr 0)], .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 5) (.ldr 6), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.ldr 10) (.wide 0 []), .sel (.ldr 7) (.ldr 11) (.wide 0 [])]
def source28560 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 15), .pair .bit_and (.ref 2) (.imm 1), .pair .ushr (.ref 0) (.imm 48), .pair .bit_and (.ref 4) (.imm 65535), .call 34424 [(.ref 0)], .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 5) (.ref 6), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.ref 10) (.imm 0), .sel (.ref 7) (.ref 11) (.imm 0)]
def machineProc28560 : Proc Load := ⟨2, native28560, (.ldr 12), 112⟩
def vmProc28560 : Proc Arg := ⟨2, source28560, (.ref 12), 112⟩
theorem checked28560 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native28560 (.ldr 12) =
      (vm calls (.ref 12) source28560 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native28560 (.ldr 12)
    source28560 (.ref 12) rfl rfl
#print axioms checked28560

def native28804 : List (Row Load) := [.pair .bit_and (.wide 0 []) (.wide 255 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 1 []) (.wide 255 []), .pair .shl (.ldr 1) (.wide 8 []), .pair .bit_or (.ldr 0) (.ldr 2), .pair .bit_and (.ldr 3) (.wide 65535 [⟨1, 61695⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 1 []) (.wide 15 []), .pair .shl (.ldr 5) (.wide 24 []), .pair .bit_or (.ldr 4) (.ldr 6), .pair .bit_and (.ldr 7) (.wide 65535 [⟨1, 4095⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 1 []) (.wide 15 []), .pair .shl (.ldr 9) (.wide 28 []), .pair .bit_or (.ldr 8) (.ldr 10), .pair .bit_and (.ldr 11) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65280⟩]), .pair .bit_and (.wide 4 []) (.wide 255 []), .pair .shl (.ldr 13) (.wide 48 []), .pair .bit_or (.ldr 12) (.ldr 14), .pair .bit_and (.ldr 15) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65023⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 17) (.wide 57 []), .pair .bit_or (.ldr 16) (.ldr 18), .pair .bit_and (.ldr 19) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 61439⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 21) (.wide 60 []), .pair .bit_or (.ldr 20) (.ldr 22), .pair .bit_and (.ldr 23) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 57343⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 25) (.wide 61 []), .pair .bit_or (.ldr 24) (.ldr 26)]
def source28804 : List (Row Arg) := [.pair .bit_and (.imm 0) (.imm 18446744073709486335), .pair .bit_and (.imm 1) (.imm 255), .pair .shl (.ref 1) (.imm 8), .pair .bit_or (.ref 0) (.ref 2), .pair .bit_and (.ref 3) (.imm 18446744073457893375), .pair .bit_and (.imm 1) (.imm 15), .pair .shl (.ref 5) (.imm 24), .pair .bit_or (.ref 4) (.ref 6), .pair .bit_and (.ref 7) (.imm 18446744069683019775), .pair .bit_and (.imm 1) (.imm 15), .pair .shl (.ref 9) (.imm 28), .pair .bit_or (.ref 8) (.ref 10), .pair .bit_and (.ref 11) (.imm 18374967954648334335), .pair .bit_and (.imm 4) (.imm 255), .pair .shl (.ref 13) (.imm 48), .pair .bit_or (.ref 12) (.ref 14), .pair .bit_and (.ref 15) (.imm 18302628885633695743), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 17) (.imm 57), .pair .bit_or (.ref 16) (.ref 18), .pair .bit_and (.ref 19) (.imm 17293822569102704639), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 21) (.imm 60), .pair .bit_or (.ref 20) (.ref 22), .pair .bit_and (.ref 23) (.imm 16140901064495857663), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 25) (.imm 61), .pair .bit_or (.ref 24) (.ref 26)]
def machineProc28804 : Proc Load := ⟨0, native28804, (.ldr 27), 240⟩
def vmProc28804 : Proc Arg := ⟨0, source28804, (.ref 27), 240⟩
theorem checked28804 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native28804 (.ldr 27) =
      (vm calls (.ref 27) source28804 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native28804 (.ldr 27)
    source28804 (.ref 27) rfl rfl
#print axioms checked28804

def native29360 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .sel (.ldr 1) (.wide 1 []) (.wide 0 [])]
def source29360 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .sel (.ref 1) (.imm 1) (.imm 0)]
def machineProc29360 : Proc Load := ⟨1, native29360, (.ldr 2), 32⟩
def vmProc29360 : Proc Arg := ⟨1, source29360, (.ref 2), 32⟩
theorem checked29360 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native29360 (.ldr 2) =
      (vm calls (.ref 2) source29360 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native29360 (.ldr 2)
    source29360 (.ref 2) rfl rfl
#print axioms checked29360

def native29432 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .eq (.ldr 0) (.wide 4 []), .sel (.ldr 4) (.wide 3 [⟨1, 50176⟩]) (.wide 0 []), .sel (.ldr 3) (.wide 9 [⟨1, 33792⟩]) (.ldr 5), .sel (.ldr 2) (.wide 8 [⟨1, 33792⟩]) (.ldr 6), .sel (.ldr 1) (.wide 0 [⟨1, 33792⟩]) (.ldr 7)]
def source29432 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 0) (.imm 3), .pair .eq (.ref 0) (.imm 4), .sel (.ref 4) (.imm 3288334339) (.imm 0), .sel (.ref 3) (.imm 2214592521) (.ref 5), .sel (.ref 2) (.imm 2214592520) (.ref 6), .sel (.ref 1) (.imm 2214592512) (.ref 7)]
def machineProc29432 : Proc Load := ⟨1, native29432, (.ldr 8), 80⟩
def vmProc29432 : Proc Arg := ⟨1, source29432, (.ref 8), 80⟩
theorem checked29432 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native29432 (.ldr 8) =
      (vm calls (.ref 8) source29432 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native29432 (.ldr 8)
    source29432 (.ref 8) rfl rfl
#print axioms checked29432

def native29652 : List (Row Load) := [.pair .bit_or (.ldr 0) (.ldr 1), .pair .bit_or (.ldr 2) (.ldr 3), .pair .bit_or (.ldr 4) (.ldr 5), .pair .eq (.ldr 6) (.wide 0 []), .sel (.ldr 7) (.wide 1 []) (.wide 0 [])]
def source29652 : List (Row Arg) := [.pair .bit_or (.ref 0) (.ref 1), .pair .bit_or (.ref 2) (.ref 3), .pair .bit_or (.ref 4) (.ref 5), .pair .eq (.ref 6) (.imm 0), .sel (.ref 7) (.imm 1) (.imm 0)]
def machineProc29652 : Proc Load := ⟨4, native29652, (.ldr 8), 80⟩
def vmProc29652 : Proc Arg := ⟨4, source29652, (.ref 8), 80⟩
theorem checked29652 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native29652 (.ldr 8) =
      (vm calls (.ref 8) source29652 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native29652 (.ldr 8)
    source29652 (.ref 8) rfl rfl
#print axioms checked29652

def native29784 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 17 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 18 []), .pair .bit_and (.ldr 10) (.wide 255 []), .pair .ge (.ldr 5) (.wide 2 []), .pair .le (.ldr 5) (.wide 124 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 13) (.ldr 14) (.wide 0 []), .sel (.ldr 12) (.ldr 15) (.wide 0 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 0 [⟨1, 64⟩]), .sel (.ldr 17) (.ldr 18) (.wide 0 []), .pair .le (.ldr 2) (.ldr 3), .pair .eq (.ldr 9) (.wide 1 []), .pair .lt (.ldr 11) (.wide 255 []), .sel (.ldr 21) (.wide 1 []) (.ldr 22), .sel (.ldr 20) (.ldr 23) (.wide 0 []), .pair .eq (.ldr 9) (.wide 1 []), .sel (.ldr 25) (.wide 200 []) (.wide 201 []), .sel (.ldr 24) (.ldr 26) (.wide 507 []), .sel (.ldr 19) (.ldr 27) (.wide 413 []), .sel (.ldr 16) (.ldr 28) (.wide 400 [])]
def source29784 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 0) (.imm 17), .pair .bit_and (.ref 8) (.imm 1), .pair .ushr (.ref 0) (.imm 18), .pair .bit_and (.ref 10) (.imm 255), .pair .ge (.ref 5) (.imm 2), .pair .le (.ref 5) (.imm 124), .pair .eq (.ref 7) (.imm 1), .sel (.ref 13) (.ref 14) (.imm 0), .sel (.ref 12) (.ref 15) (.imm 0), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 4194304), .sel (.ref 17) (.ref 18) (.imm 0), .pair .le (.ref 2) (.ref 3), .pair .eq (.ref 9) (.imm 1), .pair .lt (.ref 11) (.imm 255), .sel (.ref 21) (.imm 1) (.ref 22), .sel (.ref 20) (.ref 23) (.imm 0), .pair .eq (.ref 9) (.imm 1), .sel (.ref 25) (.imm 200) (.imm 201), .sel (.ref 24) (.ref 26) (.imm 507), .sel (.ref 19) (.ref 27) (.imm 413), .sel (.ref 16) (.ref 28) (.imm 400)]
def machineProc29784 : Proc Load := ⟨4, native29784, (.ldr 29), 256⟩
def vmProc29784 : Proc Arg := ⟨4, source29784, (.ref 29), 256⟩
theorem checked29784 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 256 native29784 (.ldr 29) =
      (vm calls (.ref 29) source29784 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 256 native29784 (.ldr 29)
    source29784 (.ref 29) rfl rfl
#print axioms checked29784

def native30352 : List (Row Load) := [.pair .wadd (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 2) (.wide 65535 [])]
def source30352 : List (Row Arg) := [.pair .wadd (.ref 0) (.ref 1), .pair .bit_and (.ref 2) (.imm 65535)]
def machineProc30352 : Proc Load := ⟨2, native30352, (.ldr 3), 48⟩
def vmProc30352 : Proc Arg := ⟨2, source30352, (.ref 3), 48⟩
theorem checked30352 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native30352 (.ldr 3) =
      (vm calls (.ref 3) source30352 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native30352 (.ldr 3)
    source30352 (.ref 3) rfl rfl
#print axioms checked30352

def native30416 : List (Row Load) := [.pair .eq (.ldr 2) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 0 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 5) (.ldr 7) (.wide 0 []), .sel (.ldr 4) (.wide 1 []) (.ldr 8), .sel (.ldr 3) (.wide 0 []) (.ldr 9)]
def source30416 : List (Row Arg) := [.pair .eq (.ref 2) (.imm 1), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 0), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 5) (.ref 7) (.imm 0), .sel (.ref 4) (.imm 1) (.ref 8), .sel (.ref 3) (.imm 0) (.ref 9)]
def machineProc30416 : Proc Load := ⟨3, native30416, (.ldr 10), 96⟩
def vmProc30416 : Proc Arg := ⟨3, source30416, (.ref 10), 96⟩
theorem checked30416 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native30416 (.ldr 10) =
      (vm calls (.ref 10) source30416 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native30416 (.ldr 10)
    source30416 (.ref 10) rfl rfl
#print axioms checked30416

def native30628 : List (Row Load) := [.call 28560 [(.ldr 0), (.ldr 1)], .call 28560 [(.ldr 2), (.ldr 3)], .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 32767 []), .pair .ushr (.ldr 2) (.wide 0 []), .pair .bit_and (.ldr 8) (.wide 32767 []), .pair .wsub (.ldr 9) (.ldr 7), .pair .bit_and (.ldr 10) (.wide 32767 []), .pair .gt (.ldr 11) (.wide 0 []), .pair .lt (.ldr 11) (.wide 16384 []), .sel (.ldr 12) (.ldr 13) (.wide 0 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 5) (.wide 1 []), .sel (.ldr 14) (.wide 2 []) (.wide 1 []), .sel (.ldr 16) (.ldr 17) (.wide 1 []), .pair .eq (.ldr 5) (.wide 1 []), .sel (.ldr 19) (.wide 2 []) (.wide 0 []), .sel (.ldr 15) (.ldr 18) (.ldr 20)]
def source30628 : List (Row Arg) := [.call 28560 [(.ref 0), (.ref 1)], .call 28560 [(.ref 2), (.ref 3)], .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 6) (.imm 32767), .pair .ushr (.ref 2) (.imm 0), .pair .bit_and (.ref 8) (.imm 32767), .pair .wsub (.ref 9) (.ref 7), .pair .bit_and (.ref 10) (.imm 32767), .pair .gt (.ref 11) (.imm 0), .pair .lt (.ref 11) (.imm 16384), .sel (.ref 12) (.ref 13) (.imm 0), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 5) (.imm 1), .sel (.ref 14) (.imm 2) (.imm 1), .sel (.ref 16) (.ref 17) (.imm 1), .pair .eq (.ref 5) (.imm 1), .sel (.ref 19) (.imm 2) (.imm 0), .sel (.ref 15) (.ref 18) (.ref 20)]
def machineProc30628 : Proc Load := ⟨4, native30628, (.ldr 21), 192⟩
def vmProc30628 : Proc Arg := ⟨4, source30628, (.ref 21), 192⟩
theorem checked30628 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native30628 (.ldr 21) =
      (vm calls (.ref 21) source30628 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native30628 (.ldr 21)
    source30628 (.ref 21) rfl rfl
#print axioms checked30628

def native31024 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 31 []), .pair .shl (.ldr 2) (.ldr 3), .pair .wsub (.wide 32 []) (.ldr 3), .pair .bit_and (.ldr 5) (.wide 31 []), .pair .ushr (.ldr 2) (.ldr 6), .pair .bit_or (.ldr 4) (.ldr 7), .pair .bit_and (.ldr 8) (.wide 65535 [⟨1, 65535⟩])]
def source31024 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 31), .pair .shl (.ref 2) (.ref 3), .pair .wsub (.imm 32) (.ref 3), .pair .bit_and (.ref 5) (.imm 31), .pair .ushr (.ref 2) (.ref 6), .pair .bit_or (.ref 4) (.ref 7), .pair .bit_and (.ref 8) (.imm 4294967295)]
def machineProc31024 : Proc Load := ⟨2, native31024, (.ldr 9), 96⟩
def vmProc31024 : Proc Arg := ⟨2, source31024, (.ref 9), 96⟩
theorem checked31024 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native31024 (.ldr 9) =
      (vm calls (.ref 9) source31024 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native31024 (.ldr 9)
    source31024 (.ref 9) rfl rfl
#print axioms checked31024

def native31192 : List (Row Load) := [.pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 7 []), .sel (.ldr 3) (.ldr 4) (.wide 0 []), .pair .ushr (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 5) (.ldr 8) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 10) (.wide 200 []) (.wide 500 []), .sel (.ldr 9) (.ldr 11) (.wide 404 [])]
def source31192 : List (Row Arg) := [.pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 7), .sel (.ref 3) (.ref 4) (.imm 0), .pair .ushr (.ref 0) (.ref 1), .pair .bit_and (.ref 6) (.imm 1), .pair .eq (.ref 7) (.imm 1), .sel (.ref 5) (.ref 8) (.imm 0), .pair .eq (.ref 2) (.imm 1), .sel (.ref 10) (.imm 200) (.imm 500), .sel (.ref 9) (.ref 11) (.imm 404)]
def machineProc31192 : Proc Load := ⟨3, native31192, (.ldr 12), 112⟩
def vmProc31192 : Proc Arg := ⟨3, source31192, (.ref 12), 112⟩
theorem checked31192 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native31192 (.ldr 12) =
      (vm calls (.ref 12) source31192 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native31192 (.ldr 12)
    source31192 (.ref 12) rfl rfl
#print axioms checked31192

def native31436 : List (Row Load) := [.call 20124 [(.ldr 0), (.ldr 1)], .call 20124 [(.ldr 3), (.ldr 2)]]
def source31436 : List (Row Arg) := [.call 20124 [(.ref 0), (.ref 1)], .call 20124 [(.ref 3), (.ref 2)]]
def machineProc31436 : Proc Load := ⟨3, native31436, (.ldr 4), 48⟩
def vmProc31436 : Proc Arg := ⟨3, source31436, (.ref 4), 48⟩
theorem checked31436 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native31436 (.ldr 4) =
      (vm calls (.ref 4) source31436 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native31436 (.ldr 4)
    source31436 (.ref 4) rfl rfl
#print axioms checked31436

def native31512 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .bit_or (.ldr 1) (.ldr 2), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 6) (.wide 1 []), .pair .eq (.ldr 7) (.wide 0 []), .pair .gt (.ldr 3) (.wide 0 []), .sel (.ldr 11) (.wide 1 []) (.wide 0 []), .sel (.ldr 10) (.ldr 12) (.wide 0 []), .sel (.ldr 9) (.ldr 13) (.wide 0 []), .sel (.ldr 8) (.ldr 14) (.wide 0 [])]
def source31512 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 1), .pair .ushr (.ref 0) (.imm 1), .pair .bit_and (.ref 5) (.imm 1), .pair .bit_or (.ref 1) (.ref 2), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 6) (.imm 1), .pair .eq (.ref 7) (.imm 0), .pair .gt (.ref 3) (.imm 0), .sel (.ref 11) (.imm 1) (.imm 0), .sel (.ref 10) (.ref 12) (.imm 0), .sel (.ref 9) (.ref 13) (.imm 0), .sel (.ref 8) (.ref 14) (.imm 0)]
def machineProc31512 : Proc Load := ⟨4, native31512, (.ldr 15), 144⟩
def vmProc31512 : Proc Arg := ⟨4, source31512, (.ref 15), 144⟩
theorem checked31512 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native31512 (.ldr 15) =
      (vm calls (.ref 15) source31512 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native31512 (.ldr 15)
    source31512 (.ref 15) rfl rfl
#print axioms checked31512

def native31792 : List (Row Load) := [.pair .wadd (.ldr 0) (.wide 1 []), .pair .le (.ldr 3) (.ldr 1), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 5) (.wide 2 []) (.wide 3 []), .sel (.ldr 4) (.wide 1 []) (.ldr 6)]
def source31792 : List (Row Arg) := [.pair .wadd (.ref 0) (.imm 1), .pair .le (.ref 3) (.ref 1), .pair .eq (.ref 2) (.imm 1), .sel (.ref 5) (.imm 2) (.imm 3), .sel (.ref 4) (.imm 1) (.ref 6)]
def machineProc31792 : Proc Load := ⟨3, native31792, (.ldr 7), 80⟩
def vmProc31792 : Proc Arg := ⟨3, source31792, (.ref 7), 80⟩
theorem checked31792 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native31792 (.ldr 7) =
      (vm calls (.ref 7) source31792 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native31792 (.ldr 7)
    source31792 (.ref 7) rfl rfl
#print axioms checked31792

def native31932 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 56 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 40 []), .pair .bit_and (.ldr 6) (.wide 65535 []), .pair .bit_xor (.ldr 1) (.ldr 2), .pair .eq (.ldr 5) (.wide 1 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .eq (.ldr 7) (.ldr 10), .pair .eq (.ldr 8) (.wide 0 []), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 11) (.ldr 13) (.wide 0 []), .sel (.ldr 9) (.ldr 14) (.wide 0 [])]
def source31932 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 56), .pair .bit_and (.ref 4) (.imm 1), .pair .ushr (.ref 0) (.imm 40), .pair .bit_and (.ref 6) (.imm 65535), .pair .bit_xor (.ref 1) (.ref 2), .pair .eq (.ref 5) (.imm 1), .pair .bit_and (.ref 3) (.imm 65535), .pair .eq (.ref 7) (.ref 10), .pair .eq (.ref 8) (.imm 0), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 11) (.ref 13) (.imm 0), .sel (.ref 9) (.ref 14) (.imm 0)]
def machineProc31932 : Proc Load := ⟨4, native31932, (.ldr 15), 144⟩
def vmProc31932 : Proc Arg := ⟨4, source31932, (.ref 15), 144⟩
theorem checked31932 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native31932 (.ldr 15) =
      (vm calls (.ref 15) source31932 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native31932 (.ldr 15)
    source31932 (.ref 15) rfl rfl
#print axioms checked31932

def native32200 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 3) (.wide 1 []) (.wide 0 []), .sel (.ldr 2) (.ldr 4) (.wide 0 [])]
def source32200 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 1), .sel (.ref 3) (.imm 1) (.imm 0), .sel (.ref 2) (.ref 4) (.imm 0)]
def machineProc32200 : Proc Load := ⟨2, native32200, (.ldr 5), 64⟩
def vmProc32200 : Proc Arg := ⟨2, source32200, (.ref 5), 64⟩
theorem checked32200 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native32200 (.ldr 5) =
      (vm calls (.ref 5) source32200 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native32200 (.ldr 5)
    source32200 (.ref 5) rfl rfl
#print axioms checked32200

def native32320 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 1 []), .pair .gt (.ldr 0) (.wide 6 []), .sel (.ldr 2) (.wide 0 []) (.ldr 0), .sel (.ldr 1) (.wide 0 []) (.ldr 3)]
def source32320 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 1), .pair .gt (.ref 0) (.imm 6), .sel (.ref 2) (.imm 0) (.ref 0), .sel (.ref 1) (.imm 0) (.ref 3)]
def machineProc32320 : Proc Load := ⟨1, native32320, (.ldr 4), 48⟩
def vmProc32320 : Proc Arg := ⟨1, source32320, (.ref 4), 48⟩
theorem checked32320 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native32320 (.ldr 4) =
      (vm calls (.ref 4) source32320 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native32320 (.ldr 4)
    source32320 (.ref 4) rfl rfl
#print axioms checked32320

def native32436 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 4) (.wide 16 []) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 6) (.wide 32 []) (.wide 0 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 8) (.wide 128 []) (.wide 0 []), .pair .bit_or (.wide 15 []) (.ldr 5), .pair .bit_or (.ldr 7) (.ldr 9), .pair .bit_or (.ldr 10) (.ldr 11), .pair .eq (.ldr 0) (.wide 200 []), .pair .bit_or (.ldr 12) (.wide 64 []), .pair .eq (.ldr 0) (.wide 201 []), .pair .bit_or (.ldr 12) (.wide 96 []), .pair .eq (.ldr 0) (.wide 204 []), .pair .bit_or (.ldr 12) (.wide 96 []), .pair .eq (.ldr 0) (.wide 301 []), .pair .eq (.ldr 0) (.wide 304 []), .pair .bit_or (.ldr 12) (.wide 96 []), .sel (.ldr 20) (.ldr 12) (.ldr 21), .sel (.ldr 19) (.ldr 12) (.ldr 22), .sel (.ldr 17) (.ldr 18) (.ldr 23), .sel (.ldr 15) (.ldr 16) (.ldr 24), .sel (.ldr 13) (.ldr 14) (.ldr 25)]
def source32436 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 1), .sel (.ref 4) (.imm 16) (.imm 0), .pair .eq (.ref 2) (.imm 1), .sel (.ref 6) (.imm 32) (.imm 0), .pair .eq (.ref 3) (.imm 1), .sel (.ref 8) (.imm 128) (.imm 0), .pair .bit_or (.imm 15) (.ref 5), .pair .bit_or (.ref 7) (.ref 9), .pair .bit_or (.ref 10) (.ref 11), .pair .eq (.ref 0) (.imm 200), .pair .bit_or (.ref 12) (.imm 64), .pair .eq (.ref 0) (.imm 201), .pair .bit_or (.ref 12) (.imm 96), .pair .eq (.ref 0) (.imm 204), .pair .bit_or (.ref 12) (.imm 96), .pair .eq (.ref 0) (.imm 301), .pair .eq (.ref 0) (.imm 304), .pair .bit_or (.ref 12) (.imm 96), .sel (.ref 20) (.ref 12) (.ref 21), .sel (.ref 19) (.ref 12) (.ref 22), .sel (.ref 17) (.ref 18) (.ref 23), .sel (.ref 15) (.ref 16) (.ref 24), .sel (.ref 13) (.ref 14) (.ref 25)]
def machineProc32436 : Proc Load := ⟨4, native32436, (.ldr 26), 224⟩
def vmProc32436 : Proc Arg := ⟨4, source32436, (.ref 26), 224⟩
theorem checked32436 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native32436 (.ldr 26) =
      (vm calls (.ref 26) source32436 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native32436 (.ldr 26)
    source32436 (.ref 26) rfl rfl
#print axioms checked32436

def native32940 : List (Row Load) := [.pair .wadd (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 2) (.wide 0 []), .sel (.ldr 3) (.wide 1 []) (.ldr 2)]
def source32940 : List (Row Arg) := [.pair .wadd (.ref 0) (.imm 1), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .eq (.ref 2) (.imm 0), .sel (.ref 3) (.imm 1) (.ref 2)]
def machineProc32940 : Proc Load := ⟨1, native32940, (.ldr 4), 48⟩
def vmProc32940 : Proc Arg := ⟨1, source32940, (.ref 4), 48⟩
theorem checked32940 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native32940 (.ldr 4) =
      (vm calls (.ref 4) source32940 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native32940 (.ldr 4)
    source32940 (.ref 4) rfl rfl
#print axioms checked32940

def native33048 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 31 []), .pair .ushr (.ldr 2) (.ldr 3), .pair .wsub (.wide 32 []) (.ldr 3), .pair .bit_and (.ldr 5) (.wide 31 []), .pair .shl (.ldr 2) (.ldr 6), .pair .bit_or (.ldr 4) (.ldr 7), .pair .bit_and (.ldr 8) (.wide 65535 [⟨1, 65535⟩])]
def source33048 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 31), .pair .ushr (.ref 2) (.ref 3), .pair .wsub (.imm 32) (.ref 3), .pair .bit_and (.ref 5) (.imm 31), .pair .shl (.ref 2) (.ref 6), .pair .bit_or (.ref 4) (.ref 7), .pair .bit_and (.ref 8) (.imm 4294967295)]
def machineProc33048 : Proc Load := ⟨2, native33048, (.ldr 9), 96⟩
def vmProc33048 : Proc Arg := ⟨2, source33048, (.ref 9), 96⟩
theorem checked33048 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native33048 (.ldr 9) =
      (vm calls (.ref 9) source33048 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native33048 (.ldr 9)
    source33048 (.ref 9) rfl rfl
#print axioms checked33048

def native33216 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65280⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 5) (.wide 255 []), .pair .shl (.ldr 7) (.wide 16 []), .pair .bit_or (.ldr 6) (.ldr 8), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .bit_and (.ldr 9) (.wide 65535 [⟨1, 65279⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 10) (.wide 1 []), .pair .shl (.ldr 12) (.wide 24 []), .pair .bit_or (.ldr 11) (.ldr 13), .pair .bit_and (.ldr 3) (.wide 255 []), .pair .bit_and (.ldr 14) (.wide 65535 [⟨1, 511⟩, ⟨2, 65534⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 15) (.wide 255 []), .pair .shl (.ldr 17) (.wide 25 []), .pair .bit_or (.ldr 16) (.ldr 18)]
def source33216 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .bit_and (.ref 1) (.imm 255), .pair .bit_and (.ref 4) (.imm 18446744073692839935), .pair .bit_and (.ref 5) (.imm 255), .pair .shl (.ref 7) (.imm 16), .pair .bit_or (.ref 6) (.ref 8), .pair .bit_and (.ref 2) (.imm 1), .pair .bit_and (.ref 9) (.imm 18446744073692774399), .pair .bit_and (.ref 10) (.imm 1), .pair .shl (.ref 12) (.imm 24), .pair .bit_or (.ref 11) (.ref 13), .pair .bit_and (.ref 3) (.imm 255), .pair .bit_and (.ref 14) (.imm 18446744065153171455), .pair .bit_and (.ref 15) (.imm 255), .pair .shl (.ref 17) (.imm 25), .pair .bit_or (.ref 16) (.ref 18)]
def machineProc33216 : Proc Load := ⟨4, native33216, (.ldr 19), 176⟩
def vmProc33216 : Proc Arg := ⟨4, source33216, (.ref 19), 176⟩
theorem checked33216 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native33216 (.ldr 19) =
      (vm calls (.ref 19) source33216 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native33216 (.ldr 19)
    source33216 (.ref 19) rfl rfl
#print axioms checked33216

def native33548 : List (Row Load) := [.pair .lt (.ldr 3) (.wide 1360 []), .pair .gt (.ldr 3) (.wide 32640 []), .sel (.ldr 5) (.wide 32640 []) (.ldr 3), .sel (.ldr 4) (.wide 1360 []) (.ldr 6), .pair .gt (.ldr 7) (.ldr 2), .pair .wsub (.ldr 7) (.ldr 2), .sel (.ldr 8) (.ldr 9) (.wide 0 []), .pair .gt (.ldr 0) (.ldr 1), .pair .wsub (.ldr 0) (.ldr 1), .sel (.ldr 11) (.ldr 12) (.wide 0 []), .pair .lt (.ldr 13) (.wide 1360 []), .sel (.ldr 14) (.ldr 13) (.wide 1360 []), .pair .lt (.ldr 15) (.ldr 10), .sel (.ldr 16) (.ldr 15) (.ldr 10), .pair .gt (.ldr 17) (.wide 0 []), .pair .wadd (.ldr 1) (.ldr 17), .pair .eq (.ldr 19) (.ldr 0), .sel (.ldr 20) (.wide 1 []) (.wide 0 []), .sel (.ldr 18) (.ldr 21) (.wide 0 []), .pair .bit_and (.ldr 17) (.wide 65535 []), .pair .shl (.ldr 22) (.wide 16 []), .pair .bit_or (.ldr 23) (.ldr 24)]
def source33548 : List (Row Arg) := [.pair .lt (.ref 3) (.imm 1360), .pair .gt (.ref 3) (.imm 32640), .sel (.ref 5) (.imm 32640) (.ref 3), .sel (.ref 4) (.imm 1360) (.ref 6), .pair .gt (.ref 7) (.ref 2), .pair .wsub (.ref 7) (.ref 2), .sel (.ref 8) (.ref 9) (.imm 0), .pair .gt (.ref 0) (.ref 1), .pair .wsub (.ref 0) (.ref 1), .sel (.ref 11) (.ref 12) (.imm 0), .pair .lt (.ref 13) (.imm 1360), .sel (.ref 14) (.ref 13) (.imm 1360), .pair .lt (.ref 15) (.ref 10), .sel (.ref 16) (.ref 15) (.ref 10), .pair .gt (.ref 17) (.imm 0), .pair .wadd (.ref 1) (.ref 17), .pair .eq (.ref 19) (.ref 0), .sel (.ref 20) (.imm 1) (.imm 0), .sel (.ref 18) (.ref 21) (.imm 0), .pair .bit_and (.ref 17) (.imm 65535), .pair .shl (.ref 22) (.imm 16), .pair .bit_or (.ref 23) (.ref 24)]
def machineProc33548 : Proc Load := ⟨4, native33548, (.ldr 25), 224⟩
def vmProc33548 : Proc Arg := ⟨4, source33548, (.ref 25), 224⟩
theorem checked33548 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native33548 (.ldr 25) =
      (vm calls (.ref 25) source33548 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native33548 (.ldr 25)
    source33548 (.ref 25) rfl rfl
#print axioms checked33548

def native34036 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 64 []), .pair .eq (.ldr 0) (.wide 21 []), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 4) (.ldr 5) (.wide 0 []), .pair .eq (.ldr 2) (.wide 30 []), .pair .eq (.ldr 2) (.wide 27 []), .sel (.ldr 7) (.wide 1 []) (.ldr 8), .pair .eq (.ldr 2) (.wide 36 []), .pair .eq (.ldr 2) (.wide 37 []), .sel (.ldr 11) (.wide 5 []) (.wide 6 []), .sel (.ldr 10) (.wide 4 []) (.ldr 12), .sel (.ldr 9) (.wide 3 []) (.ldr 13), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 15) (.wide 2 []) (.wide 7 []), .sel (.ldr 6) (.wide 1 []) (.ldr 16), .sel (.ldr 3) (.ldr 14) (.ldr 17)]
def source34036 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 64), .pair .eq (.ref 0) (.imm 21), .pair .eq (.ref 1) (.imm 1), .sel (.ref 4) (.ref 5) (.imm 0), .pair .eq (.ref 2) (.imm 30), .pair .eq (.ref 2) (.imm 27), .sel (.ref 7) (.imm 1) (.ref 8), .pair .eq (.ref 2) (.imm 36), .pair .eq (.ref 2) (.imm 37), .sel (.ref 11) (.imm 5) (.imm 6), .sel (.ref 10) (.imm 4) (.ref 12), .sel (.ref 9) (.imm 3) (.ref 13), .pair .eq (.ref 1) (.imm 1), .sel (.ref 15) (.imm 2) (.imm 7), .sel (.ref 6) (.imm 1) (.ref 16), .sel (.ref 3) (.ref 14) (.ref 17)]
def machineProc34036 : Proc Load := ⟨3, native34036, (.ldr 18), 160⟩
def vmProc34036 : Proc Arg := ⟨3, source34036, (.ref 18), 160⟩
theorem checked34036 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native34036 (.ldr 18) =
      (vm calls (.ref 18) source34036 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native34036 (.ldr 18)
    source34036 (.ref 18) rfl rfl
#print axioms checked34036

def native34424 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 1) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .wadd (.ldr 2) (.wide 40503 []), .pair .shl (.ldr 4) (.wide 1 []), .pair .shl (.ldr 6) (.wide 3 []), .pair .bit_xor (.ldr 8) (.ldr 9), .pair .bit_xor (.ldr 7) (.ldr 10), .pair .wmul (.ldr 11) (.wide 62557 [⟨1, 1126⟩]), .pair .ushr (.ldr 12) (.wide 16 []), .pair .bit_xor (.ldr 12) (.ldr 13), .pair .ushr (.ldr 14) (.wide 0 []), .pair .bit_and (.ldr 15) (.wide 65535 [])]
def source34424 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 1) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 3) (.imm 65535), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 5) (.imm 65535), .pair .wadd (.ref 2) (.imm 40503), .pair .shl (.ref 4) (.imm 1), .pair .shl (.ref 6) (.imm 3), .pair .bit_xor (.ref 8) (.ref 9), .pair .bit_xor (.ref 7) (.ref 10), .pair .wmul (.ref 11) (.imm 73856093), .pair .ushr (.ref 12) (.imm 16), .pair .bit_xor (.ref 12) (.ref 13), .pair .ushr (.ref 14) (.imm 0), .pair .bit_and (.ref 15) (.imm 65535)]
def machineProc34424 : Proc Load := ⟨1, native34424, (.ldr 16), 144⟩
def vmProc34424 : Proc Arg := ⟨1, source34424, (.ref 16), 144⟩
theorem checked34424 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native34424 (.ldr 16) =
      (vm calls (.ref 16) source34424 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native34424 (.ldr 16)
    source34424 (.ref 16) rfl rfl
#print axioms checked34424

def native34712 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 2) (.wide 15 []), .pair .ushr (.ldr 0) (.wide 20 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .gt (.ldr 3) (.wide 0 []), .pair .wsub (.ldr 3) (.wide 1 []), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65520⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 8) (.wide 15 []), .pair .shl (.ldr 11) (.wide 16 []), .pair .bit_or (.ldr 10) (.ldr 12), .sel (.ldr 9) (.ldr 0) (.ldr 13), .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65519⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 16) (.wide 20 []), .pair .bit_or (.ldr 15) (.ldr 17), .pair .bit_and (.ldr 18) (.wide 65535 [⟨1, 65520⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 0 []) (.wide 15 []), .pair .shl (.ldr 20) (.wide 16 []), .pair .bit_or (.ldr 19) (.ldr 21), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 23) (.ldr 22) (.ldr 14)]
def source34712 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 2) (.imm 15), .pair .ushr (.ref 0) (.imm 20), .pair .bit_and (.ref 4) (.imm 1), .pair .gt (.ref 3) (.imm 0), .pair .wsub (.ref 3) (.imm 1), .sel (.ref 6) (.ref 7) (.imm 0), .pair .eq (.ref 5) (.imm 1), .pair .bit_and (.ref 0) (.imm 18446744073708568575), .pair .bit_and (.ref 8) (.imm 15), .pair .shl (.ref 11) (.imm 16), .pair .bit_or (.ref 10) (.ref 12), .sel (.ref 9) (.ref 0) (.ref 13), .pair .bit_and (.ref 0) (.imm 18446744073708503039), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 16) (.imm 20), .pair .bit_or (.ref 15) (.ref 17), .pair .bit_and (.ref 18) (.imm 18446744073708568575), .pair .bit_and (.imm 0) (.imm 15), .pair .shl (.ref 20) (.imm 16), .pair .bit_or (.ref 19) (.ref 21), .pair .eq (.ref 1) (.imm 1), .sel (.ref 23) (.ref 22) (.ref 14)]
def machineProc34712 : Proc Load := ⟨2, native34712, (.ldr 24), 208⟩
def vmProc34712 : Proc Arg := ⟨2, source34712, (.ref 24), 208⟩
theorem checked34712 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native34712 (.ldr 24) =
      (vm calls (.ref 24) source34712 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native34712 (.ldr 24)
    source34712 (.ref 24) rfl rfl
#print axioms checked34712

def native35184 : List (Row Load) := [.call 32436 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 3)], .call 32436 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 3)], .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 1) (.wide 2 []), .sel (.ldr 7) (.wide 1 []) (.wide 0 []), .sel (.ldr 6) (.wide 1 []) (.ldr 8), .pair .eq (.ldr 0) (.wide 4 []), .pair .eq (.ldr 0) (.wide 5 []), .sel (.ldr 11) (.wide 17 []) (.wide 18 []), .sel (.ldr 10) (.wide 16 []) (.ldr 12), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 9) (.wide 1 []), .call 33216 [(.wide 200 []), (.wide 12 []), (.ldr 2), (.ldr 4)], .call 33216 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 15) (.ldr 16) (.ldr 17), .pair .eq (.ldr 0) (.wide 3 []), .call 38596 [(.ldr 1), (.ldr 2), (.ldr 3)], .pair .ge (.ldr 0) (.wide 4 []), .pair .le (.ldr 0) (.wide 6 []), .sel (.ldr 21) (.ldr 22) (.wide 0 []), .pair .eq (.ldr 1) (.wide 3 []), .call 33216 [(.wide 200 []), (.ldr 13), (.wide 1 []), (.ldr 4)], .call 33216 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 24) (.ldr 25) (.ldr 26), .call 856 [(.ldr 0), (.ldr 1), (.ldr 3)], .sel (.ldr 23) (.ldr 27) (.ldr 28), .sel (.ldr 19) (.ldr 20) (.ldr 29), .sel (.ldr 14) (.ldr 18) (.ldr 30)]
def source35184 : List (Row Arg) := [.call 32436 [(.imm 200), (.imm 1), (.imm 1), (.ref 3)], .call 32436 [(.imm 405), (.imm 1), (.imm 1), (.ref 3)], .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 1) (.imm 2), .sel (.ref 7) (.imm 1) (.imm 0), .sel (.ref 6) (.imm 1) (.ref 8), .pair .eq (.ref 0) (.imm 4), .pair .eq (.ref 0) (.imm 5), .sel (.ref 11) (.imm 17) (.imm 18), .sel (.ref 10) (.imm 16) (.ref 12), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 9) (.imm 1), .call 33216 [(.imm 200), (.imm 12), (.ref 2), (.ref 4)], .call 33216 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 15) (.ref 16) (.ref 17), .pair .eq (.ref 0) (.imm 3), .call 38596 [(.ref 1), (.ref 2), (.ref 3)], .pair .ge (.ref 0) (.imm 4), .pair .le (.ref 0) (.imm 6), .sel (.ref 21) (.ref 22) (.imm 0), .pair .eq (.ref 1) (.imm 3), .call 33216 [(.imm 200), (.ref 13), (.imm 1), (.ref 4)], .call 33216 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 24) (.ref 25) (.ref 26), .call 856 [(.ref 0), (.ref 1), (.ref 3)], .sel (.ref 23) (.ref 27) (.ref 28), .sel (.ref 19) (.ref 20) (.ref 29), .sel (.ref 14) (.ref 18) (.ref 30)]
def machineProc35184 : Proc Load := ⟨4, native35184, (.ldr 31), 272⟩
def vmProc35184 : Proc Arg := ⟨4, source35184, (.ref 31), 272⟩
theorem checked35184 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native35184 (.ldr 31) =
      (vm calls (.ref 31) source35184 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native35184 (.ldr 31)
    source35184 (.ref 31) rfl rfl
#print axioms checked35184

def native35880 : List (Row Load) := [.pair .ge (.ldr 1) (.wide 1 []), .pair .le (.ldr 1) (.wide 6 []), .sel (.ldr 4) (.ldr 5) (.wide 0 []), .pair .ge (.ldr 3) (.wide 0 []), .pair .le (.ldr 3) (.wide 16384 []), .sel (.ldr 7) (.ldr 8) (.wide 0 []), .pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 12) (.wide 200 []) (.wide 401 []), .sel (.ldr 11) (.wide 200 []) (.ldr 13), .sel (.ldr 9) (.ldr 14) (.wide 413 []), .sel (.ldr 6) (.ldr 15) (.wide 400 []), .sel (.ldr 10) (.wide 400 []) (.ldr 16)]
def source35880 : List (Row Arg) := [.pair .ge (.ref 1) (.imm 1), .pair .le (.ref 1) (.imm 6), .sel (.ref 4) (.ref 5) (.imm 0), .pair .ge (.ref 3) (.imm 0), .pair .le (.ref 3) (.imm 16384), .sel (.ref 7) (.ref 8) (.imm 0), .pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 1), .sel (.ref 12) (.imm 200) (.imm 401), .sel (.ref 11) (.imm 200) (.ref 13), .sel (.ref 9) (.ref 14) (.imm 413), .sel (.ref 6) (.ref 15) (.imm 400), .sel (.ref 10) (.imm 400) (.ref 16)]
def machineProc35880 : Proc Load := ⟨4, native35880, (.ldr 17), 160⟩
def vmProc35880 : Proc Arg := ⟨4, source35880, (.ref 17), 160⟩
theorem checked35880 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native35880 (.ldr 17) =
      (vm calls (.ref 17) source35880 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native35880 (.ldr 17)
    source35880 (.ref 17) rfl rfl
#print axioms checked35880

def native36228 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 32 []), .pair .bit_and (.ldr 6) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 8) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 3) (.ldr 5), .pair .bit_and (.ldr 10) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 9) (.ldr 11), .call 31024 [(.ldr 12), (.wide 16 [])], .pair .wadd (.ldr 7) (.ldr 13), .pair .bit_and (.ldr 14) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 5) (.ldr 15), .call 31024 [(.ldr 16), (.wide 12 [])], .pair .wadd (.ldr 11) (.ldr 17), .pair .bit_and (.ldr 18) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 13) (.ldr 19), .call 31024 [(.ldr 20), (.wide 8 [])], .pair .wadd (.ldr 15) (.ldr 21), .pair .bit_and (.ldr 22) (.wide 65535 [⟨1, 65535⟩]), .pair .shl (.ldr 23) (.wide 32 []), .pair .bit_or (.ldr 24) (.ldr 21)]
def source36228 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 32), .pair .bit_and (.ref 6) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 8) (.imm 4294967295), .pair .wadd (.ref 3) (.ref 5), .pair .bit_and (.ref 10) (.imm 4294967295), .pair .bit_xor (.ref 9) (.ref 11), .call 31024 [(.ref 12), (.imm 16)], .pair .wadd (.ref 7) (.ref 13), .pair .bit_and (.ref 14) (.imm 4294967295), .pair .bit_xor (.ref 5) (.ref 15), .call 31024 [(.ref 16), (.imm 12)], .pair .wadd (.ref 11) (.ref 17), .pair .bit_and (.ref 18) (.imm 4294967295), .pair .bit_xor (.ref 13) (.ref 19), .call 31024 [(.ref 20), (.imm 8)], .pair .wadd (.ref 15) (.ref 21), .pair .bit_and (.ref 22) (.imm 4294967295), .pair .shl (.ref 23) (.imm 32), .pair .bit_or (.ref 24) (.ref 21)]
def machineProc36228 : Proc Load := ⟨2, native36228, (.ldr 25), 224⟩
def vmProc36228 : Proc Arg := ⟨2, source36228, (.ref 25), 224⟩
theorem checked36228 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native36228 (.ldr 25) =
      (vm calls (.ref 25) source36228 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native36228 (.ldr 25)
    source36228 (.ref 25) rfl rfl
#print axioms checked36228

def native36688 : List (Row Load) := [.pair .le (.ldr 0) (.wide 7 []), .pair .le (.ldr 0) (.wide 9 []), .pair .eq (.ldr 0) (.wide 10 []), .pair .le (.ldr 0) (.wide 12 []), .pair .eq (.ldr 0) (.wide 13 []), .pair .eq (.ldr 0) (.wide 14 []), .pair .eq (.ldr 0) (.wide 15 []), .pair .eq (.ldr 0) (.wide 16 []), .pair .eq (.ldr 0) (.wide 17 []), .pair .eq (.ldr 0) (.wide 18 []), .pair .eq (.ldr 0) (.wide 19 []), .pair .eq (.ldr 0) (.wide 20 []), .pair .eq (.ldr 0) (.wide 23 []), .pair .eq (.ldr 0) (.wide 24 []), .pair .eq (.ldr 0) (.wide 26 []), .sel (.ldr 15) (.wide 66 []) (.wide 1 []), .sel (.ldr 14) (.wide 2 []) (.ldr 16), .sel (.ldr 13) (.wide 4 []) (.ldr 17), .sel (.ldr 12) (.wide 128 []) (.ldr 18), .sel (.ldr 11) (.wide 1 []) (.ldr 19), .sel (.ldr 10) (.wide 64 []) (.ldr 20), .sel (.ldr 9) (.wide 4 []) (.ldr 21), .sel (.ldr 8) (.wide 2 []) (.ldr 22), .sel (.ldr 7) (.wide 1 []) (.ldr 23), .sel (.ldr 6) (.wide 72 []) (.ldr 24), .sel (.ldr 5) (.wide 8 []) (.ldr 25), .sel (.ldr 4) (.wide 8 []) (.ldr 26), .sel (.ldr 3) (.wide 64 []) (.ldr 27), .sel (.ldr 2) (.wide 2 []) (.ldr 28), .sel (.ldr 1) (.wide 1 []) (.ldr 29)]
def source36688 : List (Row Arg) := [.pair .le (.ref 0) (.imm 7), .pair .le (.ref 0) (.imm 9), .pair .eq (.ref 0) (.imm 10), .pair .le (.ref 0) (.imm 12), .pair .eq (.ref 0) (.imm 13), .pair .eq (.ref 0) (.imm 14), .pair .eq (.ref 0) (.imm 15), .pair .eq (.ref 0) (.imm 16), .pair .eq (.ref 0) (.imm 17), .pair .eq (.ref 0) (.imm 18), .pair .eq (.ref 0) (.imm 19), .pair .eq (.ref 0) (.imm 20), .pair .eq (.ref 0) (.imm 23), .pair .eq (.ref 0) (.imm 24), .pair .eq (.ref 0) (.imm 26), .sel (.ref 15) (.imm 66) (.imm 1), .sel (.ref 14) (.imm 2) (.ref 16), .sel (.ref 13) (.imm 4) (.ref 17), .sel (.ref 12) (.imm 128) (.ref 18), .sel (.ref 11) (.imm 1) (.ref 19), .sel (.ref 10) (.imm 64) (.ref 20), .sel (.ref 9) (.imm 4) (.ref 21), .sel (.ref 8) (.imm 2) (.ref 22), .sel (.ref 7) (.imm 1) (.ref 23), .sel (.ref 6) (.imm 72) (.ref 24), .sel (.ref 5) (.imm 8) (.ref 25), .sel (.ref 4) (.imm 8) (.ref 26), .sel (.ref 3) (.imm 64) (.ref 27), .sel (.ref 2) (.imm 2) (.ref 28), .sel (.ref 1) (.imm 1) (.ref 29)]
def machineProc36688 : Proc Load := ⟨1, native36688, (.ldr 30), 256⟩
def vmProc36688 : Proc Arg := ⟨1, source36688, (.ref 30), 256⟩
theorem checked36688 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 256 native36688 (.ldr 30) =
      (vm calls (.ref 30) source36688 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 256 native36688 (.ldr 30)
    source36688 (.ref 30) rfl rfl
#print axioms checked36688

def native37376 : List (Row Load) := [.pair .eq (.ldr 2) (.wide 6 []), .pair .eq (.ldr 2) (.wide 17 []), .pair .eq (.ldr 2) (.wide 58 []), .sel (.ldr 6) (.wide 58 []) (.wide 0 []), .sel (.ldr 5) (.wide 17 []) (.ldr 7), .sel (.ldr 4) (.wide 6 []) (.ldr 8), .pair .eq (.ldr 0) (.wide 6 []), .pair .le (.ldr 1) (.wide 65535 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 12) (.ldr 9) (.wide 0 []), .sel (.ldr 11) (.ldr 13) (.wide 0 []), .sel (.ldr 10) (.ldr 14) (.wide 0 [])]
def source37376 : List (Row Arg) := [.pair .eq (.ref 2) (.imm 6), .pair .eq (.ref 2) (.imm 17), .pair .eq (.ref 2) (.imm 58), .sel (.ref 6) (.imm 58) (.imm 0), .sel (.ref 5) (.imm 17) (.ref 7), .sel (.ref 4) (.imm 6) (.ref 8), .pair .eq (.ref 0) (.imm 6), .pair .le (.ref 1) (.imm 65535), .pair .eq (.ref 3) (.imm 1), .sel (.ref 12) (.ref 9) (.imm 0), .sel (.ref 11) (.ref 13) (.imm 0), .sel (.ref 10) (.ref 14) (.imm 0)]
def machineProc37376 : Proc Load := ⟨4, native37376, (.ldr 15), 144⟩
def vmProc37376 : Proc Arg := ⟨4, source37376, (.ref 15), 144⟩
theorem checked37376 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native37376 (.ldr 15) =
      (vm calls (.ref 15) source37376 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native37376 (.ldr 15)
    source37376 (.ref 15) rfl rfl
#print axioms checked37376

def native37680 : List (Row Load) := [.pair .bit_and (.ldr 1) (.wide 65535 []), .pair .ushr (.ldr 1) (.wide 16 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .wadd (.ldr 0) (.ldr 4), .pair .wadd (.ldr 5) (.ldr 2)]
def source37680 : List (Row Arg) := [.pair .bit_and (.ref 1) (.imm 65535), .pair .ushr (.ref 1) (.imm 16), .pair .bit_and (.ref 3) (.imm 65535), .pair .wadd (.ref 0) (.ref 4), .pair .wadd (.ref 5) (.ref 2)]
def machineProc37680 : Proc Load := ⟨2, native37680, (.ldr 6), 64⟩
def vmProc37680 : Proc Arg := ⟨2, source37680, (.ref 6), 64⟩
theorem checked37680 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native37680 (.ldr 6) =
      (vm calls (.ref 6) source37680 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native37680 (.ldr 6)
    source37680 (.ref 6) rfl rfl
#print axioms checked37680

def native37792 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .bit_and (.ldr 1) (.wide 15 []), .pair .shl (.ldr 2) (.wide 16 []), .pair .bit_or (.ldr 2) (.ldr 4), .pair .ushr (.ldr 5) (.ldr 3), .pair .wsub (.wide 0 []) (.ldr 6), .pair .bit_and (.ldr 6) (.ldr 7), .pair .shl (.ldr 8) (.ldr 3), .pair .ushr (.ldr 9) (.wide 16 []), .pair .bit_or (.ldr 9) (.ldr 10), .pair .bit_and (.ldr 11) (.wide 65535 [])]
def source37792 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .bit_and (.ref 1) (.imm 15), .pair .shl (.ref 2) (.imm 16), .pair .bit_or (.ref 2) (.ref 4), .pair .ushr (.ref 5) (.ref 3), .pair .wsub (.imm 0) (.ref 6), .pair .bit_and (.ref 6) (.ref 7), .pair .shl (.ref 8) (.ref 3), .pair .ushr (.ref 9) (.imm 16), .pair .bit_or (.ref 9) (.ref 10), .pair .bit_and (.ref 11) (.imm 65535)]
def machineProc37792 : Proc Load := ⟨2, native37792, (.ldr 12), 112⟩
def vmProc37792 : Proc Arg := ⟨2, source37792, (.ref 12), 112⟩
theorem checked37792 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native37792 (.ldr 12) =
      (vm calls (.ref 12) source37792 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native37792 (.ldr 12)
    source37792 (.ref 12) rfl rfl
#print axioms checked37792

def native38000 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 0 []), .pair .lt (.ldr 0) (.ldr 1), .sel (.ldr 3) (.wide 1 []) (.wide 0 []), .sel (.ldr 2) (.ldr 4) (.wide 0 [])]
def source38000 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 0), .pair .lt (.ref 0) (.ref 1), .sel (.ref 3) (.imm 1) (.imm 0), .sel (.ref 2) (.ref 4) (.imm 0)]
def machineProc38000 : Proc Load := ⟨2, native38000, (.ldr 5), 64⟩
def vmProc38000 : Proc Arg := ⟨2, source38000, (.ref 5), 64⟩
theorem checked38000 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native38000 (.ldr 5) =
      (vm calls (.ref 5) source38000 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native38000 (.ldr 5)
    source38000 (.ref 5) rfl rfl
#print axioms checked38000

def native38120 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 3) (.wide 1 []), .pair .gt (.ldr 2) (.wide 0 []), .pair .eq (.ldr 4) (.wide 1 []), .sel (.ldr 6) (.wide 5 []) (.wide 0 []), .sel (.ldr 5) (.wide 4 []) (.ldr 7), .pair .eq (.ldr 4) (.wide 1 []), .sel (.ldr 9) (.wide 0 []) (.wide 2 []), .sel (.ldr 5) (.wide 3 []) (.ldr 10), .pair .eq (.ldr 1) (.wide 1 []), .pair .shl (.ldr 8) (.wide 8 []), .pair .bit_or (.ldr 11) (.ldr 13), .pair .shl (.wide 3 []) (.wide 8 []), .pair .bit_or (.wide 2 []) (.ldr 15), .sel (.ldr 12) (.ldr 14) (.ldr 16)]
def source38120 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 3) (.imm 1), .pair .gt (.ref 2) (.imm 0), .pair .eq (.ref 4) (.imm 1), .sel (.ref 6) (.imm 5) (.imm 0), .sel (.ref 5) (.imm 4) (.ref 7), .pair .eq (.ref 4) (.imm 1), .sel (.ref 9) (.imm 0) (.imm 2), .sel (.ref 5) (.imm 3) (.ref 10), .pair .eq (.ref 1) (.imm 1), .pair .shl (.ref 8) (.imm 8), .pair .bit_or (.ref 11) (.ref 13), .pair .shl (.imm 3) (.imm 8), .pair .bit_or (.imm 2) (.ref 15), .sel (.ref 12) (.ref 14) (.ref 16)]
def machineProc38120 : Proc Load := ⟨3, native38120, (.ldr 17), 160⟩
def vmProc38120 : Proc Arg := ⟨3, source38120, (.ref 17), 160⟩
theorem checked38120 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native38120 (.ldr 17) =
      (vm calls (.ref 17) source38120 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native38120 (.ldr 17)
    source38120 (.ref 17) rfl rfl
#print axioms checked38120

def native38452 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 255 []), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .bit_and (.ldr 3) (.ldr 4), .pair .bit_and (.ldr 5) (.wide 111 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 7) (.ldr 6) (.ldr 5)]
def source38452 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 255), .pair .bit_and (.ref 1) (.imm 255), .pair .bit_and (.ref 3) (.ref 4), .pair .bit_and (.ref 5) (.imm 111), .pair .eq (.ref 2) (.imm 1), .sel (.ref 7) (.ref 6) (.ref 5)]
def machineProc38452 : Proc Load := ⟨3, native38452, (.ldr 8), 80⟩
def vmProc38452 : Proc Arg := ⟨3, source38452, (.ref 8), 80⟩
theorem checked38452 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native38452 (.ldr 8) =
      (vm calls (.ref 8) source38452 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native38452 (.ldr 8)
    source38452 (.ref 8) rfl rfl
#print axioms checked38452

def native38596 : List (Row Load) := [.call 32436 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .call 32436 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 5) (.wide 1 []) (.ldr 7), .pair .eq (.ldr 0) (.wide 4 []), .call 33216 [(.wide 200 []), (.wide 13 []), (.wide 1 []), (.ldr 3)], .pair .eq (.ldr 0) (.wide 5 []), .call 33216 [(.wide 200 []), (.wide 14 []), (.wide 1 []), (.ldr 3)], .pair .eq (.ldr 8) (.wide 1 []), .call 33216 [(.wide 200 []), (.wide 15 []), (.ldr 1), (.ldr 3)], .call 33216 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 4)], .sel (.ldr 13) (.ldr 14) (.ldr 15), .sel (.ldr 11) (.ldr 12) (.ldr 16), .sel (.ldr 9) (.ldr 10) (.ldr 17)]
def source38596 : List (Row Arg) := [.call 32436 [(.imm 200), (.imm 1), (.imm 1), (.ref 2)], .call 32436 [(.imm 405), (.imm 1), (.imm 1), (.ref 2)], .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 2), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 5) (.imm 1) (.ref 7), .pair .eq (.ref 0) (.imm 4), .call 33216 [(.imm 200), (.imm 13), (.imm 1), (.ref 3)], .pair .eq (.ref 0) (.imm 5), .call 33216 [(.imm 200), (.imm 14), (.imm 1), (.ref 3)], .pair .eq (.ref 8) (.imm 1), .call 33216 [(.imm 200), (.imm 15), (.ref 1), (.ref 3)], .call 33216 [(.imm 405), (.imm 30), (.imm 1), (.ref 4)], .sel (.ref 13) (.ref 14) (.ref 15), .sel (.ref 11) (.ref 12) (.ref 16), .sel (.ref 9) (.ref 10) (.ref 17)]
def machineProc38596 : Proc Load := ⟨3, native38596, (.ldr 18), 160⟩
def vmProc38596 : Proc Arg := ⟨3, source38596, (.ref 18), 160⟩
theorem checked38596 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native38596 (.ldr 18) =
      (vm calls (.ref 18) source38596 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native38596 (.ldr 18)
    source38596 (.ref 18) rfl rfl
#print axioms checked38596

def native39020 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 32 []), .pair .bit_and (.ldr 6) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 8) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 3) (.ldr 5), .pair .bit_and (.ldr 10) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 9) (.ldr 11), .call 31024 [(.ldr 12), (.wide 16 [])], .pair .wadd (.ldr 7) (.ldr 13), .pair .bit_and (.ldr 14) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 5) (.ldr 15), .call 31024 [(.ldr 16), (.wide 12 [])], .pair .wadd (.ldr 11) (.ldr 17), .pair .bit_and (.ldr 18) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 13) (.ldr 19), .call 31024 [(.ldr 20), (.wide 8 [])], .pair .wadd (.ldr 15) (.ldr 21), .pair .bit_and (.ldr 22) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 17) (.ldr 23), .call 31024 [(.ldr 24), (.wide 7 [])], .pair .shl (.ldr 19) (.wide 32 []), .pair .bit_or (.ldr 26) (.ldr 25)]
def source39020 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 32), .pair .bit_and (.ref 6) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 8) (.imm 4294967295), .pair .wadd (.ref 3) (.ref 5), .pair .bit_and (.ref 10) (.imm 4294967295), .pair .bit_xor (.ref 9) (.ref 11), .call 31024 [(.ref 12), (.imm 16)], .pair .wadd (.ref 7) (.ref 13), .pair .bit_and (.ref 14) (.imm 4294967295), .pair .bit_xor (.ref 5) (.ref 15), .call 31024 [(.ref 16), (.imm 12)], .pair .wadd (.ref 11) (.ref 17), .pair .bit_and (.ref 18) (.imm 4294967295), .pair .bit_xor (.ref 13) (.ref 19), .call 31024 [(.ref 20), (.imm 8)], .pair .wadd (.ref 15) (.ref 21), .pair .bit_and (.ref 22) (.imm 4294967295), .pair .bit_xor (.ref 17) (.ref 23), .call 31024 [(.ref 24), (.imm 7)], .pair .shl (.ref 19) (.imm 32), .pair .bit_or (.ref 26) (.ref 25)]
def machineProc39020 : Proc Load := ⟨2, native39020, (.ldr 27), 240⟩
def vmProc39020 : Proc Arg := ⟨2, source39020, (.ref 27), 240⟩
theorem checked39020 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native39020 (.ldr 27) =
      (vm calls (.ref 27) source39020 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native39020 (.ldr 27)
    source39020 (.ref 27) rfl rfl
#print axioms checked39020

def compiled : Program Load := [(0,machineProc0), (668,machineProc668), (800,machineProc800), (856,machineProc856), (1508,machineProc1508), (2204,machineProc2204), (2460,machineProc2460), (2536,machineProc2536), (4020,machineProc4020), (4676,machineProc4676), (4740,machineProc4740), (4860,machineProc4860), (4940,machineProc4940), (5148,machineProc5148), (5264,machineProc5264), (5928,machineProc5928), (6004,machineProc6004), (6120,machineProc6120), (6720,machineProc6720), (6768,machineProc6768), (7400,machineProc7400), (7784,machineProc7784), (8128,machineProc8128), (8312,machineProc8312), (8612,machineProc8612), (8812,machineProc8812), (9400,machineProc9400), (9716,machineProc9716), (9904,machineProc9904), (9964,machineProc9964), (10604,machineProc10604), (10908,machineProc10908), (11460,machineProc11460), (11768,machineProc11768), (12176,machineProc12176), (12224,machineProc12224), (12476,machineProc12476), (12852,machineProc12852), (13668,machineProc13668), (14388,machineProc14388), (14732,machineProc14732), (15068,machineProc15068), (15224,machineProc15224), (15344,machineProc15344), (15400,machineProc15400), (15900,machineProc15900), (16664,machineProc16664), (18152,machineProc18152), (18272,machineProc18272), (18408,machineProc18408), (18628,machineProc18628), (18748,machineProc18748), (18888,machineProc18888), (19676,machineProc19676), (19872,machineProc19872), (20124,machineProc20124), (20192,machineProc20192), (20716,machineProc20716), (21008,machineProc21008), (21072,machineProc21072), (21128,machineProc21128), (21544,machineProc21544), (21816,machineProc21816), (22072,machineProc22072), (22660,machineProc22660), (22876,machineProc22876), (23076,machineProc23076), (23496,machineProc23496), (23972,machineProc23972), (24188,machineProc24188), (24396,machineProc24396), (24840,machineProc24840), (25900,machineProc25900), (26068,machineProc26068), (26248,machineProc26248), (26436,machineProc26436), (26964,machineProc26964), (27240,machineProc27240), (27484,machineProc27484), (27684,machineProc27684), (27800,machineProc27800), (27936,machineProc27936), (28076,machineProc28076), (28148,machineProc28148), (28560,machineProc28560), (28804,machineProc28804), (29360,machineProc29360), (29432,machineProc29432), (29652,machineProc29652), (29784,machineProc29784), (30352,machineProc30352), (30416,machineProc30416), (30628,machineProc30628), (31024,machineProc31024), (31192,machineProc31192), (31436,machineProc31436), (31512,machineProc31512), (31792,machineProc31792), (31932,machineProc31932), (32200,machineProc32200), (32320,machineProc32320), (32436,machineProc32436), (32940,machineProc32940), (33048,machineProc33048), (33216,machineProc33216), (33548,machineProc33548), (34036,machineProc34036), (34424,machineProc34424), (34712,machineProc34712), (35184,machineProc35184), (35880,machineProc35880), (36228,machineProc36228), (36688,machineProc36688), (37376,machineProc37376), (37680,machineProc37680), (37792,machineProc37792), (38000,machineProc38000), (38120,machineProc38120), (38452,machineProc38452), (38596,machineProc38596), (39020,machineProc39020)]
def expected : Program Arg := [(0,vmProc0), (668,vmProc668), (800,vmProc800), (856,vmProc856), (1508,vmProc1508), (2204,vmProc2204), (2460,vmProc2460), (2536,vmProc2536), (4020,vmProc4020), (4676,vmProc4676), (4740,vmProc4740), (4860,vmProc4860), (4940,vmProc4940), (5148,vmProc5148), (5264,vmProc5264), (5928,vmProc5928), (6004,vmProc6004), (6120,vmProc6120), (6720,vmProc6720), (6768,vmProc6768), (7400,vmProc7400), (7784,vmProc7784), (8128,vmProc8128), (8312,vmProc8312), (8612,vmProc8612), (8812,vmProc8812), (9400,vmProc9400), (9716,vmProc9716), (9904,vmProc9904), (9964,vmProc9964), (10604,vmProc10604), (10908,vmProc10908), (11460,vmProc11460), (11768,vmProc11768), (12176,vmProc12176), (12224,vmProc12224), (12476,vmProc12476), (12852,vmProc12852), (13668,vmProc13668), (14388,vmProc14388), (14732,vmProc14732), (15068,vmProc15068), (15224,vmProc15224), (15344,vmProc15344), (15400,vmProc15400), (15900,vmProc15900), (16664,vmProc16664), (18152,vmProc18152), (18272,vmProc18272), (18408,vmProc18408), (18628,vmProc18628), (18748,vmProc18748), (18888,vmProc18888), (19676,vmProc19676), (19872,vmProc19872), (20124,vmProc20124), (20192,vmProc20192), (20716,vmProc20716), (21008,vmProc21008), (21072,vmProc21072), (21128,vmProc21128), (21544,vmProc21544), (21816,vmProc21816), (22072,vmProc22072), (22660,vmProc22660), (22876,vmProc22876), (23076,vmProc23076), (23496,vmProc23496), (23972,vmProc23972), (24188,vmProc24188), (24396,vmProc24396), (24840,vmProc24840), (25900,vmProc25900), (26068,vmProc26068), (26248,vmProc26248), (26436,vmProc26436), (26964,vmProc26964), (27240,vmProc27240), (27484,vmProc27484), (27684,vmProc27684), (27800,vmProc27800), (27936,vmProc27936), (28076,vmProc28076), (28148,vmProc28148), (28560,vmProc28560), (28804,vmProc28804), (29360,vmProc29360), (29432,vmProc29432), (29652,vmProc29652), (29784,vmProc29784), (30352,vmProc30352), (30416,vmProc30416), (30628,vmProc30628), (31024,vmProc31024), (31192,vmProc31192), (31436,vmProc31436), (31512,vmProc31512), (31792,vmProc31792), (31932,vmProc31932), (32200,vmProc32200), (32320,vmProc32320), (32436,vmProc32436), (32940,vmProc32940), (33048,vmProc33048), (33216,vmProc33216), (33548,vmProc33548), (34036,vmProc34036), (34424,vmProc34424), (34712,vmProc34712), (35184,vmProc35184), (35880,vmProc35880), (36228,vmProc36228), (36688,vmProc36688), (37376,vmProc37376), (37680,vmProc37680), (37792,vmProc37792), (38000,vmProc38000), (38120,vmProc38120), (38452,vmProc38452), (38596,vmProc38596), (39020,vmProc39020)]
theorem checked_program (resume : Nat → Nat → Word) (depth : Nat) (sp lr : Word)
    (target : Nat) (args : List Word) :
    enter compiled resume depth sp lr target args =
      (invoke expected depth target args).map (fun v => (v,lr,sp)) :=
  linked_correct compiled resume depth sp lr target args
#print axioms checked_program
end BAIFAIProver.Arm64
