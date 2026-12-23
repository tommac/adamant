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

def native856 : List (Row Load) := [.call 30504 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .call 30504 [(.wide 404 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .call 30504 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .pair .eq (.ldr 0) (.wide 7 []), .pair .eq (.ldr 1) (.wide 4 []), .call 31284 [(.wide 200 []), (.wide 25 []), (.wide 1 []), (.ldr 3)], .pair .eq (.ldr 1) (.wide 1 []), .call 31284 [(.wide 200 []), (.wide 26 []), (.wide 1 []), (.ldr 3)], .call 31284 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 9) (.ldr 10) (.ldr 11), .sel (.ldr 7) (.ldr 8) (.ldr 12), .pair .eq (.ldr 0) (.wide 8 []), .pair .eq (.ldr 1) (.wide 4 []), .call 31284 [(.wide 200 []), (.wide 27 []), (.wide 1 []), (.ldr 3)], .call 31284 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 15) (.ldr 16) (.ldr 17), .pair .eq (.ldr 0) (.wide 9 []), .pair .eq (.ldr 1) (.wide 3 []), .call 31284 [(.wide 200 []), (.wide 28 []), (.wide 1 []), (.ldr 3)], .call 31284 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 20) (.ldr 21) (.ldr 22), .call 31284 [(.wide 404 []), (.wide 3 []), (.wide 1 []), (.ldr 4)], .sel (.ldr 19) (.ldr 23) (.ldr 24), .sel (.ldr 14) (.ldr 18) (.ldr 25), .sel (.ldr 6) (.ldr 13) (.ldr 26)]
def source856 : List (Row Arg) := [.call 30504 [(.imm 200), (.imm 1), (.imm 1), (.ref 2)], .call 30504 [(.imm 404), (.imm 1), (.imm 1), (.ref 2)], .call 30504 [(.imm 405), (.imm 1), (.imm 1), (.ref 2)], .pair .eq (.ref 0) (.imm 7), .pair .eq (.ref 1) (.imm 4), .call 31284 [(.imm 200), (.imm 25), (.imm 1), (.ref 3)], .pair .eq (.ref 1) (.imm 1), .call 31284 [(.imm 200), (.imm 26), (.imm 1), (.ref 3)], .call 31284 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 9) (.ref 10) (.ref 11), .sel (.ref 7) (.ref 8) (.ref 12), .pair .eq (.ref 0) (.imm 8), .pair .eq (.ref 1) (.imm 4), .call 31284 [(.imm 200), (.imm 27), (.imm 1), (.ref 3)], .call 31284 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 15) (.ref 16) (.ref 17), .pair .eq (.ref 0) (.imm 9), .pair .eq (.ref 1) (.imm 3), .call 31284 [(.imm 200), (.imm 28), (.imm 1), (.ref 3)], .call 31284 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 20) (.ref 21) (.ref 22), .call 31284 [(.imm 404), (.imm 3), (.imm 1), (.ref 4)], .sel (.ref 19) (.ref 23) (.ref 24), .sel (.ref 14) (.ref 18) (.ref 25), .sel (.ref 6) (.ref 13) (.ref 26)]
def machineProc856 : Proc Load := ⟨3, native856, (.ldr 27), 240⟩
def vmProc856 : Proc Arg := ⟨3, source856, (.ref 27), 240⟩
theorem checked856 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native856 (.ldr 27) =
      (vm calls (.ref 27) source856 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native856 (.ldr 27)
    source856 (.ref 27) rfl rfl
#print axioms checked856

def native1508 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .ushr (.ldr 7) (.wide 2 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 7) (.wide 1 []), .pair .bit_and (.ldr 10) (.wide 1 []), .pair .ushr (.ldr 7) (.wide 0 []), .pair .bit_and (.ldr 12) (.wide 1 []), .pair .ushr (.ldr 7) (.wide 4 []), .pair .bit_and (.ldr 14) (.wide 1 []), .pair .eq (.ldr 15) (.wide 1 []), .call 35700 [(.ldr 7), (.ldr 1), (.ldr 3)], .sel (.ldr 16) (.ldr 17) (.wide 1 []), .call 35700 [(.ldr 7), (.ldr 1), (.ldr 3)], .pair .eq (.ldr 13) (.wide 1 []), .pair .shl (.wide 3 []) (.wide 8 []), .pair .eq (.ldr 15) (.wide 1 []), .sel (.ldr 22) (.wide 0 []) (.wide 3 []), .sel (.ldr 20) (.ldr 21) (.ldr 23), .pair .eq (.ldr 9) (.wide 1 []), .pair .eq (.ldr 11) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .pair .shl (.wide 3 []) (.wide 8 []), .pair .bit_or (.ldr 5) (.ldr 28), .pair .shl (.wide 1 []) (.wide 8 []), .sel (.ldr 27) (.ldr 29) (.ldr 30), .pair .eq (.ldr 5) (.wide 1 []), .pair .eq (.ldr 5) (.wide 2 []), .sel (.ldr 33) (.ldr 19) (.ldr 24), .sel (.ldr 32) (.ldr 18) (.ldr 34), .sel (.ldr 26) (.ldr 31) (.ldr 35), .sel (.ldr 25) (.wide 0 []) (.ldr 36)]
def source1508 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 6) (.imm 255), .pair .ushr (.ref 7) (.imm 2), .pair .bit_and (.ref 8) (.imm 1), .pair .ushr (.ref 7) (.imm 1), .pair .bit_and (.ref 10) (.imm 1), .pair .ushr (.ref 7) (.imm 0), .pair .bit_and (.ref 12) (.imm 1), .pair .ushr (.ref 7) (.imm 4), .pair .bit_and (.ref 14) (.imm 1), .pair .eq (.ref 15) (.imm 1), .call 35700 [(.ref 7), (.ref 1), (.ref 3)], .sel (.ref 16) (.ref 17) (.imm 1), .call 35700 [(.ref 7), (.ref 1), (.ref 3)], .pair .eq (.ref 13) (.imm 1), .pair .shl (.imm 3) (.imm 8), .pair .eq (.ref 15) (.imm 1), .sel (.ref 22) (.imm 0) (.imm 3), .sel (.ref 20) (.ref 21) (.ref 23), .pair .eq (.ref 9) (.imm 1), .pair .eq (.ref 11) (.imm 1), .pair .eq (.ref 2) (.imm 1), .pair .shl (.imm 3) (.imm 8), .pair .bit_or (.ref 5) (.ref 28), .pair .shl (.imm 1) (.imm 8), .sel (.ref 27) (.ref 29) (.ref 30), .pair .eq (.ref 5) (.imm 1), .pair .eq (.ref 5) (.imm 2), .sel (.ref 33) (.ref 19) (.ref 24), .sel (.ref 32) (.ref 18) (.ref 34), .sel (.ref 26) (.ref 31) (.ref 35), .sel (.ref 25) (.imm 0) (.ref 36)]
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

def native6768 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 17 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 18 []), .pair .bit_and (.ldr 10) (.wide 255 []), .pair .ge (.ldr 5) (.wide 2 []), .pair .le (.ldr 5) (.wide 124 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 13) (.ldr 14) (.wide 0 []), .sel (.ldr 12) (.ldr 15) (.wide 0 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 0 [⟨1, 4⟩]), .sel (.ldr 17) (.ldr 18) (.wide 0 []), .pair .le (.ldr 2) (.ldr 3), .pair .eq (.ldr 9) (.wide 1 []), .pair .lt (.ldr 11) (.wide 255 []), .sel (.ldr 21) (.wide 1 []) (.ldr 22), .sel (.ldr 20) (.ldr 23) (.wide 0 []), .pair .eq (.ldr 9) (.wide 1 []), .sel (.ldr 25) (.wide 200 []) (.wide 201 []), .sel (.ldr 24) (.ldr 26) (.wide 507 []), .sel (.ldr 19) (.ldr 27) (.wide 413 []), .sel (.ldr 16) (.ldr 28) (.wide 400 [])]
def source6768 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 0) (.imm 17), .pair .bit_and (.ref 8) (.imm 1), .pair .ushr (.ref 0) (.imm 18), .pair .bit_and (.ref 10) (.imm 255), .pair .ge (.ref 5) (.imm 2), .pair .le (.ref 5) (.imm 124), .pair .eq (.ref 7) (.imm 1), .sel (.ref 13) (.ref 14) (.imm 0), .sel (.ref 12) (.ref 15) (.imm 0), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 262144), .sel (.ref 17) (.ref 18) (.imm 0), .pair .le (.ref 2) (.ref 3), .pair .eq (.ref 9) (.imm 1), .pair .lt (.ref 11) (.imm 255), .sel (.ref 21) (.imm 1) (.ref 22), .sel (.ref 20) (.ref 23) (.imm 0), .pair .eq (.ref 9) (.imm 1), .sel (.ref 25) (.imm 200) (.imm 201), .sel (.ref 24) (.ref 26) (.imm 507), .sel (.ref 19) (.ref 27) (.imm 413), .sel (.ref 16) (.ref 28) (.imm 400)]
def machineProc6768 : Proc Load := ⟨4, native6768, (.ldr 29), 256⟩
def vmProc6768 : Proc Arg := ⟨4, source6768, (.ref 29), 256⟩
theorem checked6768 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 256 native6768 (.ldr 29) =
      (vm calls (.ref 29) source6768 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 256 native6768 (.ldr 29)
    source6768 (.ref 29) rfl rfl
#print axioms checked6768

def native7336 : List (Row Load) := [.call 30388 [(.ldr 1)], .pair .eq (.ldr 4) (.wide 2 []), .sel (.ldr 5) (.wide 0 []) (.wide 1 []), .pair .bit_and (.ldr 3) (.wide 1 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 4) (.wide 2 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.ldr 10), .call 30504 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 30504 [(.wide 204 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 30504 [(.wide 401 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 30504 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .pair .eq (.ldr 4) (.wide 6 []), .call 31284 [(.wide 204 []), (.wide 19 []), (.wide 0 []), (.ldr 13)], .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 11) (.wide 1 []), .call 31284 [(.wide 200 []), (.wide 10 []), (.ldr 6), (.ldr 12)], .call 31284 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 15)], .sel (.ldr 19) (.ldr 20) (.ldr 21), .pair .eq (.ldr 2) (.wide 0 []), .call 31284 [(.wide 401 []), (.wide 11 []), (.wide 1 []), (.ldr 14)], .call 32764 [(.ldr 0), (.ldr 4), (.ldr 6), (.ldr 7)], .sel (.ldr 23) (.ldr 24) (.ldr 25), .sel (.ldr 18) (.ldr 22) (.ldr 26), .sel (.ldr 16) (.ldr 17) (.ldr 27)]
def source7336 : List (Row Arg) := [.call 30388 [(.ref 1)], .pair .eq (.ref 4) (.imm 2), .sel (.ref 5) (.imm 0) (.imm 1), .pair .bit_and (.ref 3) (.imm 1), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 4) (.imm 2), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.imm 1) (.ref 10), .call 30504 [(.imm 200), (.imm 1), (.imm 1), (.ref 7)], .call 30504 [(.imm 204), (.imm 1), (.imm 1), (.ref 7)], .call 30504 [(.imm 401), (.imm 1), (.imm 1), (.ref 7)], .call 30504 [(.imm 405), (.imm 1), (.imm 1), (.ref 7)], .pair .eq (.ref 4) (.imm 6), .call 31284 [(.imm 204), (.imm 19), (.imm 0), (.ref 13)], .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 11) (.imm 1), .call 31284 [(.imm 200), (.imm 10), (.ref 6), (.ref 12)], .call 31284 [(.imm 405), (.imm 30), (.imm 1), (.ref 15)], .sel (.ref 19) (.ref 20) (.ref 21), .pair .eq (.ref 2) (.imm 0), .call 31284 [(.imm 401), (.imm 11), (.imm 1), (.ref 14)], .call 32764 [(.ref 0), (.ref 4), (.ref 6), (.ref 7)], .sel (.ref 23) (.ref 24) (.ref 25), .sel (.ref 18) (.ref 22) (.ref 26), .sel (.ref 16) (.ref 17) (.ref 27)]
def machineProc7336 : Proc Load := ⟨4, native7336, (.ldr 28), 240⟩
def vmProc7336 : Proc Arg := ⟨4, source7336, (.ref 28), 240⟩
theorem checked7336 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native7336 (.ldr 28) =
      (vm calls (.ref 28) source7336 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native7336 (.ldr 28)
    source7336 (.ref 28) rfl rfl
#print axioms checked7336

def native7968 : List (Row Load) := [.pair .bit_and (.ldr 1) (.wide 3 []), .pair .eq (.ldr 3) (.wide 3 []), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 5) (.wide 32767 []), .call 4740 [(.ldr 6)], .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 7) (.wide 65535 []), .pair .shl (.ldr 9) (.wide 32 []), .pair .bit_or (.ldr 8) (.ldr 10), .pair .bit_and (.ldr 2) (.wide 255 []), .pair .bit_and (.ldr 11) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65280⟩]), .pair .bit_and (.ldr 12) (.wide 255 []), .pair .shl (.ldr 14) (.wide 48 []), .pair .bit_or (.ldr 13) (.ldr 15), .pair .bit_and (.ldr 16) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65279⟩]), .pair .bit_and (.wide 0 []) (.wide 1 []), .pair .shl (.ldr 18) (.wide 56 []), .pair .bit_or (.ldr 17) (.ldr 19), .sel (.ldr 4) (.ldr 20) (.ldr 0)]
def source7968 : List (Row Arg) := [.pair .bit_and (.ref 1) (.imm 3), .pair .eq (.ref 3) (.imm 3), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 5) (.imm 32767), .call 4740 [(.ref 6)], .pair .bit_and (.ref 0) (.imm 18446462603027808255), .pair .bit_and (.ref 7) (.imm 65535), .pair .shl (.ref 9) (.imm 32), .pair .bit_or (.ref 8) (.ref 10), .pair .bit_and (.ref 2) (.imm 255), .pair .bit_and (.ref 11) (.imm 18374967954648334335), .pair .bit_and (.ref 12) (.imm 255), .pair .shl (.ref 14) (.imm 48), .pair .bit_or (.ref 13) (.ref 15), .pair .bit_and (.ref 16) (.imm 18374686479671623679), .pair .bit_and (.imm 0) (.imm 1), .pair .shl (.ref 18) (.imm 56), .pair .bit_or (.ref 17) (.ref 19), .sel (.ref 4) (.ref 20) (.ref 0)]
def machineProc7968 : Proc Load := ⟨3, native7968, (.ldr 21), 192⟩
def vmProc7968 : Proc Arg := ⟨3, source7968, (.ref 21), 192⟩
theorem checked7968 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native7968 (.ldr 21) =
      (vm calls (.ref 21) source7968 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native7968 (.ldr 21)
    source7968 (.ref 21) rfl rfl
#print axioms checked7968

def native8352 : List (Row Load) := [.pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 4) (.ldr 5), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 2 []), .pair .eq (.ldr 1) (.wide 5 []), .sel (.ldr 9) (.wide 3 []) (.wide 0 []), .sel (.ldr 8) (.wide 2 []) (.ldr 10), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 1) (.wide 5 []), .sel (.ldr 13) (.wide 3 []) (.wide 0 []), .sel (.ldr 12) (.ldr 14) (.wide 0 []), .sel (.ldr 7) (.ldr 11) (.ldr 15), .sel (.ldr 6) (.ldr 16) (.wide 0 [])]
def source8352 : List (Row Arg) := [.pair .bit_and (.ref 2) (.imm 4294967295), .pair .bit_and (.ref 3) (.imm 4294967295), .pair .eq (.ref 4) (.ref 5), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 2), .pair .eq (.ref 1) (.imm 5), .sel (.ref 9) (.imm 3) (.imm 0), .sel (.ref 8) (.imm 2) (.ref 10), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 1) (.imm 5), .sel (.ref 13) (.imm 3) (.imm 0), .sel (.ref 12) (.ref 14) (.imm 0), .sel (.ref 7) (.ref 11) (.ref 15), .sel (.ref 6) (.ref 16) (.imm 0)]
def machineProc8352 : Proc Load := ⟨4, native8352, (.ldr 17), 160⟩
def vmProc8352 : Proc Arg := ⟨4, source8352, (.ref 17), 160⟩
theorem checked8352 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native8352 (.ldr 17) =
      (vm calls (.ref 17) source8352 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native8352 (.ldr 17)
    source8352 (.ref 17) rfl rfl
#print axioms checked8352

def native8696 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 3) (.ldr 4), .pair .bit_xor (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 7) (.ldr 5), .pair .bit_xor (.ldr 6) (.ldr 8), .pair .bit_and (.ldr 9) (.wide 65535 [⟨1, 65535⟩])]
def source8696 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .bit_and (.ref 3) (.ref 4), .pair .bit_xor (.ref 3) (.imm 4294967295), .pair .bit_and (.ref 7) (.ref 5), .pair .bit_xor (.ref 6) (.ref 8), .pair .bit_and (.ref 9) (.imm 4294967295)]
def machineProc8696 : Proc Load := ⟨3, native8696, (.ldr 10), 96⟩
def vmProc8696 : Proc Arg := ⟨3, source8696, (.ref 10), 96⟩
theorem checked8696 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native8696 (.ldr 10) =
      (vm calls (.ref 10) source8696 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native8696 (.ldr 10)
    source8696 (.ref 10) rfl rfl
#print axioms checked8696

def native8880 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 5) (.ldr 7) (.wide 0 []), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 1) (.wide 0 []), .sel (.ldr 10) (.wide 1 []) (.wide 0 []), .sel (.ldr 9) (.ldr 11) (.wide 0 []), .sel (.ldr 4) (.ldr 8) (.ldr 12), .sel (.ldr 3) (.wide 1 []) (.ldr 13)]
def source8880 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 1), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 5) (.ref 7) (.imm 0), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 1) (.imm 0), .sel (.ref 10) (.imm 1) (.imm 0), .sel (.ref 9) (.ref 11) (.imm 0), .sel (.ref 4) (.ref 8) (.ref 12), .sel (.ref 3) (.imm 1) (.ref 13)]
def machineProc8880 : Proc Load := ⟨3, native8880, (.ldr 14), 128⟩
def vmProc8880 : Proc Arg := ⟨3, source8880, (.ref 14), 128⟩
theorem checked8880 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native8880 (.ldr 14) =
      (vm calls (.ref 14) source8880 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native8880 (.ldr 14)
    source8880 (.ref 14) rfl rfl
#print axioms checked8880

def native9180 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .call 16228 [(.ldr 3)], .call 17752 [(.ldr 3), (.ldr 5), (.ldr 6)], .pair .wadd (.ldr 7) (.ldr 8), .pair .bit_and (.ldr 9) (.wide 65535 [⟨1, 65535⟩])]
def source9180 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 4294967295), .call 16228 [(.ref 3)], .call 17752 [(.ref 3), (.ref 5), (.ref 6)], .pair .wadd (.ref 7) (.ref 8), .pair .bit_and (.ref 9) (.imm 4294967295)]
def machineProc9180 : Proc Load := ⟨2, native9180, (.ldr 10), 96⟩
def vmProc9180 : Proc Arg := ⟨2, source9180, (.ref 10), 96⟩
theorem checked9180 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native9180 (.ldr 10) =
      (vm calls (.ref 10) source9180 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native9180 (.ldr 10)
    source9180 (.ref 10) rfl rfl
#print axioms checked9180

def native9380 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 20 []), .pair .bit_and (.ldr 4) (.wide 15 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 6) (.wide 15 []), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 8) (.wide 65535 []), .pair .shl (.ldr 7) (.wide 2 []), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 11) (.wide 255 []), .pair .ushr (.ldr 1) (.wide 8 []), .pair .bit_and (.ldr 13) (.wide 1 []), .call 4940 [(.ldr 2), (.ldr 3)], .pair .eq (.ldr 12) (.wide 1 []), .pair .eq (.ldr 12) (.wide 6 []), .pair .eq (.ldr 12) (.wide 17 []), .sel (.ldr 18) (.wide 17 []) (.wide 0 []), .sel (.ldr 17) (.wide 6 []) (.ldr 19), .sel (.ldr 16) (.wide 1 []) (.ldr 20), .pair .eq (.ldr 5) (.wide 4 []), .pair .ge (.ldr 7) (.wide 5 []), .pair .ge (.ldr 9) (.ldr 10), .pair .eq (.ldr 14) (.wide 1 []), .pair .eq (.ldr 15) (.wide 1 []), .sel (.ldr 26) (.ldr 21) (.wide 0 []), .sel (.ldr 25) (.ldr 27) (.wide 0 []), .sel (.ldr 24) (.ldr 28) (.wide 0 []), .sel (.ldr 23) (.ldr 29) (.wide 0 []), .sel (.ldr 22) (.ldr 30) (.wide 0 [])]
def source9380 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 20), .pair .bit_and (.ref 4) (.imm 15), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 6) (.imm 15), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 8) (.imm 65535), .pair .shl (.ref 7) (.imm 2), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 11) (.imm 255), .pair .ushr (.ref 1) (.imm 8), .pair .bit_and (.ref 13) (.imm 1), .call 4940 [(.ref 2), (.ref 3)], .pair .eq (.ref 12) (.imm 1), .pair .eq (.ref 12) (.imm 6), .pair .eq (.ref 12) (.imm 17), .sel (.ref 18) (.imm 17) (.imm 0), .sel (.ref 17) (.imm 6) (.ref 19), .sel (.ref 16) (.imm 1) (.ref 20), .pair .eq (.ref 5) (.imm 4), .pair .ge (.ref 7) (.imm 5), .pair .ge (.ref 9) (.ref 10), .pair .eq (.ref 14) (.imm 1), .pair .eq (.ref 15) (.imm 1), .sel (.ref 26) (.ref 21) (.imm 0), .sel (.ref 25) (.ref 27) (.imm 0), .sel (.ref 24) (.ref 28) (.imm 0), .sel (.ref 23) (.ref 29) (.imm 0), .sel (.ref 22) (.ref 30) (.imm 0)]
def machineProc9380 : Proc Load := ⟨4, native9380, (.ldr 31), 272⟩
def vmProc9380 : Proc Arg := ⟨4, source9380, (.ref 31), 272⟩
theorem checked9380 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native9380 (.ldr 31) =
      (vm calls (.ref 31) source9380 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native9380 (.ldr 31)
    source9380 (.ref 31) rfl rfl
#print axioms checked9380

def native9968 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .bit_and (.ldr 2) (.wide 255 []), .pair .bit_or (.ldr 5) (.ldr 7), .sel (.ldr 6) (.ldr 8) (.ldr 5), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .bit_and (.ldr 0) (.wide 65280 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 10) (.wide 255 []), .pair .shl (.ldr 12) (.wide 0 []), .pair .bit_or (.ldr 11) (.ldr 13), .pair .bit_and (.ldr 14) (.wide 255 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 9) (.wide 255 []), .pair .shl (.ldr 16) (.wide 8 []), .pair .bit_or (.ldr 15) (.ldr 17)]
def source9968 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 4) (.imm 255), .pair .eq (.ref 3) (.imm 1), .pair .bit_and (.ref 2) (.imm 255), .pair .bit_or (.ref 5) (.ref 7), .sel (.ref 6) (.ref 8) (.ref 5), .pair .bit_and (.ref 1) (.imm 255), .pair .bit_and (.ref 0) (.imm 18446744073709551360), .pair .bit_and (.ref 10) (.imm 255), .pair .shl (.ref 12) (.imm 0), .pair .bit_or (.ref 11) (.ref 13), .pair .bit_and (.ref 14) (.imm 18446744073709486335), .pair .bit_and (.ref 9) (.imm 255), .pair .shl (.ref 16) (.imm 8), .pair .bit_or (.ref 15) (.ref 17)]
def machineProc9968 : Proc Load := ⟨4, native9968, (.ldr 18), 160⟩
def vmProc9968 : Proc Arg := ⟨4, source9968, (.ref 18), 160⟩
theorem checked9968 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native9968 (.ldr 18) =
      (vm calls (.ref 18) source9968 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native9968 (.ldr 18)
    source9968 (.ref 18) rfl rfl
#print axioms checked9968

def native10284 : List (Row Load) := [.pair .wadd (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 1) (.wide 15 [])]
def source10284 : List (Row Arg) := [.pair .wadd (.ref 0) (.imm 1), .pair .bit_and (.ref 1) (.imm 15)]
def machineProc10284 : Proc Load := ⟨1, native10284, (.ldr 2), 32⟩
def vmProc10284 : Proc Arg := ⟨1, source10284, (.ref 2), 32⟩
theorem checked10284 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native10284 (.ldr 2) =
      (vm calls (.ref 2) source10284 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native10284 (.ldr 2)
    source10284 (.ref 2) rfl rfl
#print axioms checked10284

def native10344 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 2 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 4 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 5 []), .pair .bit_and (.ldr 10) (.wide 1 []), .call 30268 [(.ldr 3), (.ldr 9)], .call 30504 [(.wide 200 []), (.wide 1 []), (.wide 0 []), (.ldr 11)], .call 30504 [(.wide 301 []), (.wide 1 []), (.wide 0 []), (.ldr 11)], .call 30504 [(.wide 304 []), (.wide 1 []), (.wide 0 []), (.ldr 11)], .call 30504 [(.wide 404 []), (.wide 1 []), (.wide 0 []), (.ldr 11)], .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 7) (.wide 1 []), .call 31284 [(.wide 404 []), (.wide 3 []), (.ldr 1), (.ldr 16)], .pair .eq (.ldr 12) (.wide 1 []), .call 31284 [(.wide 304 []), (.wide 1 []), (.wide 0 []), (.ldr 15)], .call 31284 [(.wide 200 []), (.wide 1 []), (.ldr 1), (.ldr 13)], .sel (.ldr 20) (.ldr 21) (.ldr 22), .sel (.ldr 18) (.ldr 19) (.ldr 23), .pair .eq (.ldr 5) (.wide 1 []), .call 31284 [(.wide 301 []), (.wide 2 []), (.wide 0 []), (.ldr 14)], .call 31284 [(.wide 404 []), (.wide 3 []), (.ldr 1), (.ldr 16)], .sel (.ldr 25) (.ldr 26) (.ldr 27), .sel (.ldr 17) (.ldr 24) (.ldr 28)]
def source10344 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 2) (.imm 1), .pair .ushr (.ref 0) (.imm 1), .pair .bit_and (.ref 4) (.imm 1), .pair .ushr (.ref 0) (.imm 2), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 0) (.imm 4), .pair .bit_and (.ref 8) (.imm 1), .pair .ushr (.ref 0) (.imm 5), .pair .bit_and (.ref 10) (.imm 1), .call 30268 [(.ref 3), (.ref 9)], .call 30504 [(.imm 200), (.imm 1), (.imm 0), (.ref 11)], .call 30504 [(.imm 301), (.imm 1), (.imm 0), (.ref 11)], .call 30504 [(.imm 304), (.imm 1), (.imm 0), (.ref 11)], .call 30504 [(.imm 404), (.imm 1), (.imm 0), (.ref 11)], .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 7) (.imm 1), .call 31284 [(.imm 404), (.imm 3), (.ref 1), (.ref 16)], .pair .eq (.ref 12) (.imm 1), .call 31284 [(.imm 304), (.imm 1), (.imm 0), (.ref 15)], .call 31284 [(.imm 200), (.imm 1), (.ref 1), (.ref 13)], .sel (.ref 20) (.ref 21) (.ref 22), .sel (.ref 18) (.ref 19) (.ref 23), .pair .eq (.ref 5) (.imm 1), .call 31284 [(.imm 301), (.imm 2), (.imm 0), (.ref 14)], .call 31284 [(.imm 404), (.imm 3), (.ref 1), (.ref 16)], .sel (.ref 25) (.ref 26) (.ref 27), .sel (.ref 17) (.ref 24) (.ref 28)]
def machineProc10344 : Proc Load := ⟨2, native10344, (.ldr 29), 256⟩
def vmProc10344 : Proc Arg := ⟨2, source10344, (.ref 29), 256⟩
theorem checked10344 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 256 native10344 (.ldr 29) =
      (vm calls (.ref 29) source10344 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 256 native10344 (.ldr 29)
    source10344 (.ref 29) rfl rfl
#print axioms checked10344

def native10984 : List (Row Load) := [.call 19892 [(.ldr 0)], .call 19892 [(.ldr 1)], .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 65535 []), .pair .gt (.ldr 7) (.ldr 5), .pair .eq (.ldr 2) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 8) (.wide 2 []) (.wide 1 []), .sel (.ldr 10) (.ldr 11) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 13) (.wide 2 []) (.wide 0 []), .sel (.ldr 9) (.ldr 12) (.ldr 14)]
def source10984 : List (Row Arg) := [.call 19892 [(.ref 0)], .call 19892 [(.ref 1)], .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 6) (.imm 65535), .pair .gt (.ref 7) (.ref 5), .pair .eq (.ref 2) (.imm 1), .pair .eq (.ref 3) (.imm 1), .sel (.ref 8) (.imm 2) (.imm 1), .sel (.ref 10) (.ref 11) (.imm 1), .pair .eq (.ref 3) (.imm 1), .sel (.ref 13) (.imm 2) (.imm 0), .sel (.ref 9) (.ref 12) (.ref 14)]
def machineProc10984 : Proc Load := ⟨2, native10984, (.ldr 15), 144⟩
def vmProc10984 : Proc Arg := ⟨2, source10984, (.ref 15), 144⟩
theorem checked10984 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native10984 (.ldr 15) =
      (vm calls (.ref 15) source10984 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native10984 (.ldr 15)
    source10984 (.ref 15) rfl rfl
#print axioms checked10984

def native11288 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 7) (.wide 2 []), .pair .bit_and (.ldr 10) (.wide 1 []), .pair .ushr (.ldr 7) (.wide 1 []), .pair .bit_and (.ldr 12) (.wide 1 []), .call 26944 [(.ldr 1), (.ldr 2)], .call 20952 [(.ldr 1), (.ldr 2)], .pair .eq (.ldr 11) (.wide 1 []), .pair .eq (.ldr 13) (.wide 1 []), .pair .shl (.wide 2 []) (.wide 8 []), .pair .bit_or (.wide 1 []) (.ldr 18), .pair .shl (.wide 1 []) (.wide 8 []), .sel (.ldr 17) (.ldr 19) (.ldr 20), .sel (.ldr 16) (.wide 0 []) (.ldr 21), .call 1508 [(.ldr 0), (.ldr 14), (.ldr 15), (.ldr 3)], .pair .eq (.ldr 9) (.wide 0 []), .pair .eq (.ldr 11) (.wide 1 []), .pair .shl (.wide 1 []) (.wide 8 []), .sel (.ldr 25) (.wide 0 []) (.ldr 26), .pair .eq (.ldr 5) (.wide 0 []), .sel (.ldr 28) (.ldr 22) (.ldr 23), .sel (.ldr 24) (.ldr 27) (.ldr 29)]
def source11288 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 6) (.imm 255), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 8) (.imm 1), .pair .ushr (.ref 7) (.imm 2), .pair .bit_and (.ref 10) (.imm 1), .pair .ushr (.ref 7) (.imm 1), .pair .bit_and (.ref 12) (.imm 1), .call 26944 [(.ref 1), (.ref 2)], .call 20952 [(.ref 1), (.ref 2)], .pair .eq (.ref 11) (.imm 1), .pair .eq (.ref 13) (.imm 1), .pair .shl (.imm 2) (.imm 8), .pair .bit_or (.imm 1) (.ref 18), .pair .shl (.imm 1) (.imm 8), .sel (.ref 17) (.ref 19) (.ref 20), .sel (.ref 16) (.imm 0) (.ref 21), .call 1508 [(.ref 0), (.ref 14), (.ref 15), (.ref 3)], .pair .eq (.ref 9) (.imm 0), .pair .eq (.ref 11) (.imm 1), .pair .shl (.imm 1) (.imm 8), .sel (.ref 25) (.imm 0) (.ref 26), .pair .eq (.ref 5) (.imm 0), .sel (.ref 28) (.ref 22) (.ref 23), .sel (.ref 24) (.ref 27) (.ref 29)]
def machineProc11288 : Proc Load := ⟨4, native11288, (.ldr 30), 256⟩
def vmProc11288 : Proc Arg := ⟨4, source11288, (.ref 30), 256⟩
theorem checked11288 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 256 native11288 (.ldr 30) =
      (vm calls (.ref 30) source11288 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 256 native11288 (.ldr 30)
    source11288 (.ref 30) rfl rfl
#print axioms checked11288

def native11840 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 3) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 5) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 32 []), .pair .bit_and (.ldr 7) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 9) (.wide 65535 [⟨1, 65535⟩]), .call 16704 [(.ldr 4)], .pair .wadd (.ldr 10) (.ldr 11), .call 8696 [(.ldr 4), (.ldr 6), (.ldr 8)], .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 13) (.ldr 14), .pair .wadd (.ldr 12) (.ldr 15), .pair .bit_and (.ldr 16) (.wide 65535 [⟨1, 65535⟩])]
def source11840 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 3) (.imm 4294967295), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 5) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 32), .pair .bit_and (.ref 7) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 9) (.imm 4294967295), .call 16704 [(.ref 4)], .pair .wadd (.ref 10) (.ref 11), .call 8696 [(.ref 4), (.ref 6), (.ref 8)], .pair .bit_and (.ref 2) (.imm 4294967295), .pair .wadd (.ref 13) (.ref 14), .pair .wadd (.ref 12) (.ref 15), .pair .bit_and (.ref 16) (.imm 4294967295)]
def machineProc11840 : Proc Load := ⟨3, native11840, (.ldr 17), 160⟩
def vmProc11840 : Proc Arg := ⟨3, source11840, (.ref 17), 160⟩
theorem checked11840 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native11840 (.ldr 17) =
      (vm calls (.ref 17) source11840 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native11840 (.ldr 17)
    source11840 (.ref 17) rfl rfl
#print axioms checked11840

def native12148 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65280⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 5) (.wide 255 []), .pair .shl (.ldr 7) (.wide 16 []), .pair .bit_or (.ldr 6) (.ldr 8), .pair .bit_and (.ldr 2) (.wide 65535 []), .pair .bit_and (.ldr 9) (.wide 65535 [⟨1, 255⟩, ⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 10) (.wide 65535 []), .pair .shl (.ldr 12) (.wide 24 []), .pair .bit_or (.ldr 11) (.ldr 13), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .bit_and (.ldr 14) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩, ⟨3, 65280⟩]), .pair .bit_and (.ldr 15) (.wide 65535 []), .pair .shl (.ldr 17) (.wide 40 []), .pair .bit_or (.ldr 16) (.ldr 18), .pair .bit_and (.ldr 19) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65279⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 21) (.wide 56 []), .pair .bit_or (.ldr 20) (.ldr 22)]
def source12148 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .bit_and (.ref 1) (.imm 255), .pair .bit_and (.ref 4) (.imm 18446744073692839935), .pair .bit_and (.ref 5) (.imm 255), .pair .shl (.ref 7) (.imm 16), .pair .bit_or (.ref 6) (.ref 8), .pair .bit_and (.ref 2) (.imm 65535), .pair .bit_and (.ref 9) (.imm 18446742974214701055), .pair .bit_and (.ref 10) (.imm 65535), .pair .shl (.ref 12) (.imm 24), .pair .bit_or (.ref 11) (.ref 13), .pair .bit_and (.ref 3) (.imm 65535), .pair .bit_and (.ref 14) (.imm 18374687579183251455), .pair .bit_and (.ref 15) (.imm 65535), .pair .shl (.ref 17) (.imm 40), .pair .bit_or (.ref 16) (.ref 18), .pair .bit_and (.ref 19) (.imm 18374686479671623679), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 21) (.imm 56), .pair .bit_or (.ref 20) (.ref 22)]
def machineProc12148 : Proc Load := ⟨4, native12148, (.ldr 23), 208⟩
def vmProc12148 : Proc Arg := ⟨4, source12148, (.ref 23), 208⟩
theorem checked12148 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native12148 (.ldr 23) =
      (vm calls (.ref 23) source12148 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native12148 (.ldr 23)
    source12148 (.ref 23) rfl rfl
#print axioms checked12148

def native12556 : List (Row Load) := [.pair .bit_xor (.ldr 0) (.ldr 1)]
def source12556 : List (Row Arg) := [.pair .bit_xor (.ref 0) (.ref 1)]
def machineProc12556 : Proc Load := ⟨2, native12556, (.ldr 2), 32⟩
def vmProc12556 : Proc Arg := ⟨2, source12556, (.ref 2), 32⟩
theorem checked12556 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native12556 (.ldr 2) =
      (vm calls (.ref 2) source12556 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native12556 (.ldr 2)
    source12556 (.ref 2) rfl rfl
#print axioms checked12556

def native12604 : List (Row Load) := [.pair .lt (.ldr 1) (.wide 14 []), .pair .gt (.ldr 1) (.wide 9014 []), .pair .eq (.ldr 0) (.wide 2054 []), .pair .eq (.ldr 0) (.wide 2048 []), .pair .eq (.ldr 0) (.wide 34525 []), .sel (.ldr 6) (.wide 3 []) (.wide 0 []), .sel (.ldr 5) (.wide 2 []) (.ldr 7), .sel (.ldr 4) (.wide 1 []) (.ldr 8), .sel (.ldr 3) (.wide 0 []) (.ldr 9), .sel (.ldr 2) (.wide 0 []) (.ldr 10)]
def source12604 : List (Row Arg) := [.pair .lt (.ref 1) (.imm 14), .pair .gt (.ref 1) (.imm 9014), .pair .eq (.ref 0) (.imm 2054), .pair .eq (.ref 0) (.imm 2048), .pair .eq (.ref 0) (.imm 34525), .sel (.ref 6) (.imm 3) (.imm 0), .sel (.ref 5) (.imm 2) (.ref 7), .sel (.ref 4) (.imm 1) (.ref 8), .sel (.ref 3) (.imm 0) (.ref 9), .sel (.ref 2) (.imm 0) (.ref 10)]
def machineProc12604 : Proc Load := ⟨2, native12604, (.ldr 11), 112⟩
def vmProc12604 : Proc Arg := ⟨2, source12604, (.ref 11), 112⟩
theorem checked12604 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native12604 (.ldr 11) =
      (vm calls (.ref 11) source12604 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native12604 (.ldr 11)
    source12604 (.ref 11) rfl rfl
#print axioms checked12604

def native12856 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 24 []), .pair .bit_and (.ldr 8) (.wide 65535 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .eq (.ldr 9) (.wide 65535 []), .pair .bit_and (.ldr 2) (.wide 65535 []), .pair .eq (.ldr 9) (.ldr 12), .sel (.ldr 11) (.wide 1 []) (.ldr 13), .pair .bit_and (.ldr 5) (.ldr 10), .pair .eq (.ldr 15) (.ldr 10), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .eq (.ldr 7) (.ldr 17), .sel (.ldr 16) (.wide 1 []) (.wide 0 []), .sel (.ldr 14) (.ldr 19) (.wide 0 []), .sel (.ldr 18) (.ldr 20) (.wide 0 [])]
def source12856 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 6) (.imm 255), .pair .ushr (.ref 0) (.imm 24), .pair .bit_and (.ref 8) (.imm 65535), .pair .bit_and (.ref 3) (.imm 65535), .pair .eq (.ref 9) (.imm 65535), .pair .bit_and (.ref 2) (.imm 65535), .pair .eq (.ref 9) (.ref 12), .sel (.ref 11) (.imm 1) (.ref 13), .pair .bit_and (.ref 5) (.ref 10), .pair .eq (.ref 15) (.ref 10), .pair .bit_and (.ref 1) (.imm 255), .pair .eq (.ref 7) (.ref 17), .sel (.ref 16) (.imm 1) (.imm 0), .sel (.ref 14) (.ref 19) (.imm 0), .sel (.ref 18) (.ref 20) (.imm 0)]
def machineProc12856 : Proc Load := ⟨4, native12856, (.ldr 21), 192⟩
def vmProc12856 : Proc Arg := ⟨4, source12856, (.ref 21), 192⟩
theorem checked12856 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native12856 (.ldr 21) =
      (vm calls (.ref 21) source12856 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native12856 (.ldr 21)
    source12856 (.ref 21) rfl rfl
#print axioms checked12856

def native13232 : List (Row Load) := [.pair .bit_xor (.ldr 1) (.ldr 2), .pair .wmul (.ldr 3) (.wide 435 [⟨2, 256⟩]), .pair .bit_xor (.ldr 4) (.wide 8997 [⟨1, 33826⟩, ⟨2, 40164⟩, ⟨3, 52210⟩]), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.ldr 2), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .wadd (.ldr 1) (.ldr 2), .pair .eq (.ldr 0) (.wide 2 []), .pair .wadd (.ldr 2) (.wide 1 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .bit_and (.ldr 5) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 32767⟩]), .pair .eq (.ldr 0) (.wide 4 []), .pair .wmul (.ldr 1) (.ldr 2), .pair .eq (.ldr 0) (.wide 5 []), .pair .lt (.ldr 1) (.wide 0 []), .pair .gt (.ldr 1) (.ldr 2), .sel (.ldr 19) (.ldr 2) (.ldr 1), .sel (.ldr 18) (.wide 0 []) (.ldr 20), .pair .eq (.ldr 0) (.wide 6 []), .pair .gt (.ldr 1) (.ldr 2), .sel (.ldr 23) (.ldr 1) (.ldr 2), .pair .eq (.ldr 0) (.wide 7 []), .pair .wsub (.ldr 2) (.ldr 1), .sel (.ldr 8) (.ldr 26) (.ldr 2), .sel (.ldr 25) (.ldr 27) (.ldr 2), .sel (.ldr 22) (.ldr 24) (.ldr 28), .sel (.ldr 17) (.ldr 21) (.ldr 29), .sel (.ldr 15) (.ldr 16) (.ldr 30), .sel (.ldr 13) (.ldr 14) (.ldr 31), .sel (.ldr 11) (.ldr 12) (.ldr 32), .sel (.ldr 9) (.ldr 10) (.ldr 33)]
def source13232 : List (Row Arg) := [.pair .bit_xor (.ref 1) (.ref 2), .pair .wmul (.ref 3) (.imm 1099511628211), .pair .bit_xor (.ref 4) (.imm 14695981039346656037), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.ref 2), .sel (.ref 6) (.ref 7) (.imm 0), .pair .eq (.ref 0) (.imm 1), .pair .wadd (.ref 1) (.ref 2), .pair .eq (.ref 0) (.imm 2), .pair .wadd (.ref 2) (.imm 1), .pair .eq (.ref 0) (.imm 3), .pair .bit_and (.ref 5) (.imm 9223372036854775807), .pair .eq (.ref 0) (.imm 4), .pair .wmul (.ref 1) (.ref 2), .pair .eq (.ref 0) (.imm 5), .pair .lt (.ref 1) (.imm 0), .pair .gt (.ref 1) (.ref 2), .sel (.ref 19) (.ref 2) (.ref 1), .sel (.ref 18) (.imm 0) (.ref 20), .pair .eq (.ref 0) (.imm 6), .pair .gt (.ref 1) (.ref 2), .sel (.ref 23) (.ref 1) (.ref 2), .pair .eq (.ref 0) (.imm 7), .pair .wsub (.ref 2) (.ref 1), .sel (.ref 8) (.ref 26) (.ref 2), .sel (.ref 25) (.ref 27) (.ref 2), .sel (.ref 22) (.ref 24) (.ref 28), .sel (.ref 17) (.ref 21) (.ref 29), .sel (.ref 15) (.ref 16) (.ref 30), .sel (.ref 13) (.ref 14) (.ref 31), .sel (.ref 11) (.ref 12) (.ref 32), .sel (.ref 9) (.ref 10) (.ref 33)]
def machineProc13232 : Proc Load := ⟨3, native13232, (.ldr 34), 288⟩
def vmProc13232 : Proc Arg := ⟨3, source13232, (.ref 34), 288⟩
theorem checked13232 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 288 native13232 (.ldr 34) =
      (vm calls (.ref 34) source13232 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 288 native13232 (.ldr 34)
    source13232 (.ref 34) rfl rfl
#print axioms checked13232

def native13952 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 24 []), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .bit_and (.ldr 1) (.wide 65535 []), .pair .bit_and (.ldr 4) (.ldr 7), .pair .eq (.ldr 6) (.wide 65535 []), .pair .bit_and (.ldr 2) (.wide 65535 []), .sel (.ldr 9) (.ldr 10) (.ldr 6), .pair .bit_and (.ldr 0) (.wide 0 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 8) (.wide 65535 []), .pair .shl (.ldr 13) (.wide 0 []), .pair .bit_or (.ldr 12) (.ldr 14), .pair .bit_and (.ldr 15) (.wide 65535 [⟨1, 255⟩, ⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 11) (.wide 65535 []), .pair .shl (.ldr 17) (.wide 24 []), .pair .bit_or (.ldr 16) (.ldr 18)]
def source13952 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 3) (.imm 65535), .pair .ushr (.ref 0) (.imm 24), .pair .bit_and (.ref 5) (.imm 65535), .pair .bit_and (.ref 1) (.imm 65535), .pair .bit_and (.ref 4) (.ref 7), .pair .eq (.ref 6) (.imm 65535), .pair .bit_and (.ref 2) (.imm 65535), .sel (.ref 9) (.ref 10) (.ref 6), .pair .bit_and (.ref 0) (.imm 18446744073709486080), .pair .bit_and (.ref 8) (.imm 65535), .pair .shl (.ref 13) (.imm 0), .pair .bit_or (.ref 12) (.ref 14), .pair .bit_and (.ref 15) (.imm 18446742974214701055), .pair .bit_and (.ref 11) (.imm 65535), .pair .shl (.ref 17) (.imm 24), .pair .bit_or (.ref 16) (.ref 18)]
def machineProc13952 : Proc Load := ⟨3, native13952, (.ldr 19), 176⟩
def vmProc13952 : Proc Arg := ⟨3, source13952, (.ref 19), 176⟩
theorem checked13952 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native13952 (.ldr 19) =
      (vm calls (.ref 19) source13952 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native13952 (.ldr 19)
    source13952 (.ref 19) rfl rfl
#print axioms checked13952

def native14296 : List (Row Load) := [.call 30504 [(.wide 200 []), (.wide 1 []), (.wide 0 []), (.ldr 2)], .call 30504 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .pair .eq (.ldr 0) (.wide 1 []), .call 31284 [(.wide 200 []), (.wide 4 []), (.ldr 1), (.ldr 3)], .pair .eq (.ldr 0) (.wide 2 []), .call 31284 [(.wide 200 []), (.wide 5 []), (.ldr 1), (.ldr 3)], .pair .eq (.ldr 0) (.wide 3 []), .call 31284 [(.wide 200 []), (.wide 6 []), (.ldr 1), (.ldr 4)], .call 31284 [(.wide 200 []), (.wide 7 []), (.ldr 1), (.ldr 3)], .sel (.ldr 9) (.ldr 10) (.ldr 11), .sel (.ldr 7) (.ldr 8) (.ldr 12), .sel (.ldr 5) (.ldr 6) (.ldr 13)]
def source14296 : List (Row Arg) := [.call 30504 [(.imm 200), (.imm 1), (.imm 0), (.ref 2)], .call 30504 [(.imm 200), (.imm 1), (.imm 1), (.ref 2)], .pair .eq (.ref 0) (.imm 1), .call 31284 [(.imm 200), (.imm 4), (.ref 1), (.ref 3)], .pair .eq (.ref 0) (.imm 2), .call 31284 [(.imm 200), (.imm 5), (.ref 1), (.ref 3)], .pair .eq (.ref 0) (.imm 3), .call 31284 [(.imm 200), (.imm 6), (.ref 1), (.ref 4)], .call 31284 [(.imm 200), (.imm 7), (.ref 1), (.ref 3)], .sel (.ref 9) (.ref 10) (.ref 11), .sel (.ref 7) (.ref 8) (.ref 12), .sel (.ref 5) (.ref 6) (.ref 13)]
def machineProc14296 : Proc Load := ⟨3, native14296, (.ldr 14), 128⟩
def vmProc14296 : Proc Arg := ⟨3, source14296, (.ref 14), 128⟩
theorem checked14296 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native14296 (.ldr 14) =
      (vm calls (.ref 14) source14296 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native14296 (.ldr 14)
    source14296 (.ref 14) rfl rfl
#print axioms checked14296

def native14632 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .wadd (.ldr 1) (.ldr 2), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .ushr (.ldr 3) (.wide 16 []), .pair .wadd (.ldr 4) (.ldr 5), .pair .bit_xor (.ldr 6) (.wide 65535 []), .pair .bit_and (.ldr 7) (.wide 65535 [])]
def source14632 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .wadd (.ref 1) (.ref 2), .pair .bit_and (.ref 3) (.imm 65535), .pair .ushr (.ref 3) (.imm 16), .pair .wadd (.ref 4) (.ref 5), .pair .bit_xor (.ref 6) (.imm 65535), .pair .bit_and (.ref 7) (.imm 65535)]
def machineProc14632 : Proc Load := ⟨1, native14632, (.ldr 8), 80⟩
def vmProc14632 : Proc Arg := ⟨1, source14632, (.ref 8), 80⟩
theorem checked14632 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native14632 (.ldr 8) =
      (vm calls (.ref 8) source14632 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native14632 (.ldr 8)
    source14632 (.ref 8) rfl rfl
#print axioms checked14632

def native14788 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 2048 []), .pair .le (.ldr 1) (.wide 1472 []), .sel (.ldr 3) (.wide 1 []) (.wide 0 []), .sel (.ldr 2) (.ldr 4) (.wide 0 [])]
def source14788 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 2048), .pair .le (.ref 1) (.imm 1472), .sel (.ref 3) (.imm 1) (.imm 0), .sel (.ref 2) (.ref 4) (.imm 0)]
def machineProc14788 : Proc Load := ⟨2, native14788, (.ldr 5), 64⟩
def vmProc14788 : Proc Arg := ⟨2, source14788, (.ref 5), 64⟩
theorem checked14788 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native14788 (.ldr 5) =
      (vm calls (.ref 5) source14788 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native14788 (.ldr 5)
    source14788 (.ref 5) rfl rfl
#print axioms checked14788

def native14908 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65532 [⟨1, 4095⟩, ⟨2, 65532⟩, ⟨3, 4095⟩])]
def source14908 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 1152921487695413244)]
def machineProc14908 : Proc Load := ⟨1, native14908, (.ldr 1), 32⟩
def vmProc14908 : Proc Arg := ⟨1, source14908, (.ref 1), 32⟩
theorem checked14908 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native14908 (.ldr 1) =
      (vm calls (.ref 1) source14908 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native14908 (.ldr 1)
    source14908 (.ref 1) rfl rfl
#print axioms checked14908

def native14964 : List (Row Load) := [.pair .shl (.wide 1 []) (.wide 53 []), .pair .shl (.wide 1 []) (.wide 54 []), .pair .bit_or (.ldr 1) (.ldr 2), .pair .bit_or (.wide 1799 []) (.wide 128 []), .pair .bit_or (.ldr 4) (.ldr 2), .pair .bit_or (.wide 1799 []) (.wide 128 []), .pair .bit_or (.ldr 6) (.ldr 3), .pair .bit_or (.wide 1799 []) (.ldr 3), .pair .bit_or (.wide 1027 []) (.ldr 3), .pair .bit_or (.wide 1799 []) (.wide 192 []), .pair .bit_or (.ldr 10) (.ldr 1), .pair .bit_or (.wide 1799 []) (.wide 64 []), .pair .bit_or (.ldr 12) (.ldr 3), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .eq (.ldr 0) (.wide 4 []), .pair .eq (.ldr 0) (.wide 5 []), .pair .eq (.ldr 0) (.wide 6 []), .sel (.ldr 19) (.ldr 13) (.wide 0 []), .sel (.ldr 18) (.ldr 11) (.ldr 20), .sel (.ldr 17) (.ldr 9) (.ldr 21), .sel (.ldr 16) (.ldr 8) (.ldr 22), .sel (.ldr 15) (.ldr 7) (.ldr 23), .sel (.ldr 14) (.ldr 5) (.ldr 24)]
def source14964 : List (Row Arg) := [.pair .shl (.imm 1) (.imm 53), .pair .shl (.imm 1) (.imm 54), .pair .bit_or (.ref 1) (.ref 2), .pair .bit_or (.imm 1799) (.imm 128), .pair .bit_or (.ref 4) (.ref 2), .pair .bit_or (.imm 1799) (.imm 128), .pair .bit_or (.ref 6) (.ref 3), .pair .bit_or (.imm 1799) (.ref 3), .pair .bit_or (.imm 1027) (.ref 3), .pair .bit_or (.imm 1799) (.imm 192), .pair .bit_or (.ref 10) (.ref 1), .pair .bit_or (.imm 1799) (.imm 64), .pair .bit_or (.ref 12) (.ref 3), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 0) (.imm 3), .pair .eq (.ref 0) (.imm 4), .pair .eq (.ref 0) (.imm 5), .pair .eq (.ref 0) (.imm 6), .sel (.ref 19) (.ref 13) (.imm 0), .sel (.ref 18) (.ref 11) (.ref 20), .sel (.ref 17) (.ref 9) (.ref 21), .sel (.ref 16) (.ref 8) (.ref 22), .sel (.ref 15) (.ref 7) (.ref 23), .sel (.ref 14) (.ref 5) (.ref 24)]
def machineProc14964 : Proc Load := ⟨1, native14964, (.ldr 25), 224⟩
def vmProc14964 : Proc Arg := ⟨1, source14964, (.ref 25), 224⟩
theorem checked14964 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native14964 (.ldr 25) =
      (vm calls (.ref 25) source14964 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native14964 (.ldr 25)
    source14964 (.ref 25) rfl rfl
#print axioms checked14964

def native15464 : List (Row Load) := [.call 30388 [(.ldr 0)], .pair .eq (.ldr 3) (.wide 2 []), .sel (.ldr 4) (.wide 0 []) (.wide 1 []), .pair .ushr (.ldr 1) (.wide 5 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 3) (.wide 2 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.ldr 10), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 3) (.wide 3 []), .sel (.ldr 13) (.wide 1 []) (.wide 0 []), .sel (.ldr 12) (.wide 1 []) (.ldr 14), .call 30504 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 30504 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .pair .gt (.ldr 2) (.wide 0 []), .call 14296 [(.ldr 2), (.ldr 5), (.ldr 7)], .call 10344 [(.ldr 1), (.ldr 5)], .sel (.ldr 18) (.ldr 19) (.ldr 20), .pair .eq (.ldr 3) (.wide 6 []), .call 30504 [(.wide 204 []), (.wide 1 []), (.wide 1 []), (.ldr 7)], .call 31284 [(.wide 204 []), (.wide 19 []), (.wide 0 []), (.ldr 23)], .pair .eq (.ldr 2) (.wide 5 []), .pair .eq (.ldr 15) (.wide 1 []), .call 31284 [(.wide 200 []), (.wide 8 []), (.ldr 5), (.ldr 16)], .call 31284 [(.wide 405 []), (.wide 30 []), (.wide 0 []), (.ldr 17)], .sel (.ldr 26) (.ldr 27) (.ldr 28), .pair .eq (.ldr 11) (.wide 1 []), .call 31284 [(.wide 405 []), (.wide 30 []), (.wide 0 []), (.ldr 17)], .sel (.ldr 30) (.ldr 21) (.ldr 31), .sel (.ldr 25) (.ldr 29) (.ldr 32), .sel (.ldr 22) (.ldr 24) (.ldr 33)]
def source15464 : List (Row Arg) := [.call 30388 [(.ref 0)], .pair .eq (.ref 3) (.imm 2), .sel (.ref 4) (.imm 0) (.imm 1), .pair .ushr (.ref 1) (.imm 5), .pair .bit_and (.ref 6) (.imm 1), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 3) (.imm 2), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.imm 1) (.ref 10), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 3) (.imm 3), .sel (.ref 13) (.imm 1) (.imm 0), .sel (.ref 12) (.imm 1) (.ref 14), .call 30504 [(.imm 200), (.imm 1), (.imm 1), (.ref 7)], .call 30504 [(.imm 405), (.imm 1), (.imm 1), (.ref 7)], .pair .gt (.ref 2) (.imm 0), .call 14296 [(.ref 2), (.ref 5), (.ref 7)], .call 10344 [(.ref 1), (.ref 5)], .sel (.ref 18) (.ref 19) (.ref 20), .pair .eq (.ref 3) (.imm 6), .call 30504 [(.imm 204), (.imm 1), (.imm 1), (.ref 7)], .call 31284 [(.imm 204), (.imm 19), (.imm 0), (.ref 23)], .pair .eq (.ref 2) (.imm 5), .pair .eq (.ref 15) (.imm 1), .call 31284 [(.imm 200), (.imm 8), (.ref 5), (.ref 16)], .call 31284 [(.imm 405), (.imm 30), (.imm 0), (.ref 17)], .sel (.ref 26) (.ref 27) (.ref 28), .pair .eq (.ref 11) (.imm 1), .call 31284 [(.imm 405), (.imm 30), (.imm 0), (.ref 17)], .sel (.ref 30) (.ref 21) (.ref 31), .sel (.ref 25) (.ref 29) (.ref 32), .sel (.ref 22) (.ref 24) (.ref 33)]
def machineProc15464 : Proc Load := ⟨3, native15464, (.ldr 34), 288⟩
def vmProc15464 : Proc Arg := ⟨3, source15464, (.ref 34), 288⟩
theorem checked15464 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 288 native15464 (.ldr 34) =
      (vm calls (.ref 34) source15464 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 288 native15464 (.ldr 34)
    source15464 (.ref 34) rfl rfl
#print axioms checked15464

def native16228 : List (Row Load) := [.call 31116 [(.ldr 0), (.wide 2 [])], .call 31116 [(.ldr 0), (.wide 13 [])], .pair .bit_xor (.ldr 1) (.ldr 2), .call 31116 [(.ldr 0), (.wide 22 [])], .pair .bit_xor (.ldr 3) (.ldr 4)]
def source16228 : List (Row Arg) := [.call 31116 [(.ref 0), (.imm 2)], .call 31116 [(.ref 0), (.imm 13)], .pair .bit_xor (.ref 1) (.ref 2), .call 31116 [(.ref 0), (.imm 22)], .pair .bit_xor (.ref 3) (.ref 4)]
def machineProc16228 : Proc Load := ⟨1, native16228, (.ldr 5), 64⟩
def vmProc16228 : Proc Arg := ⟨1, source16228, (.ref 5), 64⟩
theorem checked16228 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native16228 (.ldr 5) =
      (vm calls (.ref 5) source16228 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native16228 (.ldr 5)
    source16228 (.ref 5) rfl rfl
#print axioms checked16228

def native16348 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .call 31116 [(.ldr 1), (.wide 17 [])], .call 31116 [(.ldr 1), (.wide 19 [])], .pair .bit_xor (.ldr 2) (.ldr 3), .pair .ushr (.ldr 1) (.wide 10 []), .pair .bit_xor (.ldr 4) (.ldr 5)]
def source16348 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .call 31116 [(.ref 1), (.imm 17)], .call 31116 [(.ref 1), (.imm 19)], .pair .bit_xor (.ref 2) (.ref 3), .pair .ushr (.ref 1) (.imm 10), .pair .bit_xor (.ref 4) (.ref 5)]
def machineProc16348 : Proc Load := ⟨1, native16348, (.ldr 6), 64⟩
def vmProc16348 : Proc Arg := ⟨1, source16348, (.ref 6), 64⟩
theorem checked16348 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native16348 (.ldr 6) =
      (vm calls (.ref 6) source16348 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native16348 (.ldr 6)
    source16348 (.ref 6) rfl rfl
#print axioms checked16348

def native16484 : List (Row Load) := [.pair .bit_xor (.ldr 0) (.ldr 1), .pair .ushr (.ldr 3) (.wide 30 []), .pair .bit_xor (.ldr 3) (.ldr 4), .pair .wmul (.ldr 5) (.wide 58809 [⟨1, 7396⟩, ⟨2, 18285⟩, ⟨3, 48984⟩]), .pair .wadd (.ldr 6) (.ldr 2), .pair .ushr (.ldr 6) (.wide 27 []), .pair .bit_xor (.ldr 7) (.ldr 8), .pair .wmul (.ldr 9) (.wide 4587 [⟨1, 4913⟩, ⟨2, 18875⟩, ⟨3, 38096⟩]), .pair .ushr (.ldr 10) (.wide 31 []), .pair .bit_xor (.ldr 10) (.ldr 11)]
def source16484 : List (Row Arg) := [.pair .bit_xor (.ref 0) (.ref 1), .pair .ushr (.ref 3) (.imm 30), .pair .bit_xor (.ref 3) (.ref 4), .pair .wmul (.ref 5) (.imm 13787848793156543929), .pair .wadd (.ref 6) (.ref 2), .pair .ushr (.ref 6) (.imm 27), .pair .bit_xor (.ref 7) (.ref 8), .pair .wmul (.ref 9) (.imm 10723151780598845931), .pair .ushr (.ref 10) (.imm 31), .pair .bit_xor (.ref 10) (.ref 11)]
def machineProc16484 : Proc Load := ⟨3, native16484, (.ldr 12), 112⟩
def vmProc16484 : Proc Arg := ⟨3, source16484, (.ref 12), 112⟩
theorem checked16484 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native16484 (.ldr 12) =
      (vm calls (.ref 12) source16484 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native16484 (.ldr 12)
    source16484 (.ref 12) rfl rfl
#print axioms checked16484

def native16704 : List (Row Load) := [.call 31116 [(.ldr 0), (.wide 6 [])], .call 31116 [(.ldr 0), (.wide 11 [])], .pair .bit_xor (.ldr 1) (.ldr 2), .call 31116 [(.ldr 0), (.wide 25 [])], .pair .bit_xor (.ldr 3) (.ldr 4)]
def source16704 : List (Row Arg) := [.call 31116 [(.ref 0), (.imm 6)], .call 31116 [(.ref 0), (.imm 11)], .pair .bit_xor (.ref 1) (.ref 2), .call 31116 [(.ref 0), (.imm 25)], .pair .bit_xor (.ref 3) (.ref 4)]
def machineProc16704 : Proc Load := ⟨1, native16704, (.ldr 5), 64⟩
def vmProc16704 : Proc Arg := ⟨1, source16704, (.ref 5), 64⟩
theorem checked16704 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native16704 (.ldr 5) =
      (vm calls (.ref 5) source16704 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native16704 (.ldr 5)
    source16704 (.ref 5) rfl rfl
#print axioms checked16704

def native16824 : List (Row Load) := [.pair .wadd (.ldr 0) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .pair .ge (.ldr 3) (.ldr 1), .sel (.ldr 5) (.wide 1 []) (.wide 0 []), .sel (.ldr 4) (.ldr 6) (.wide 0 [])]
def source16824 : List (Row Arg) := [.pair .wadd (.ref 0) (.imm 1), .pair .eq (.ref 2) (.imm 1), .pair .ge (.ref 3) (.ref 1), .sel (.ref 5) (.imm 1) (.imm 0), .sel (.ref 4) (.ref 6) (.imm 0)]
def machineProc16824 : Proc Load := ⟨3, native16824, (.ldr 7), 80⟩
def vmProc16824 : Proc Arg := ⟨3, source16824, (.ref 7), 80⟩
theorem checked16824 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native16824 (.ldr 7) =
      (vm calls (.ref 7) source16824 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native16824 (.ldr 7)
    source16824 (.ref 7) rfl rfl
#print axioms checked16824

def native16964 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 255 []), .pair .ushr (.ldr 0) (.wide 8 []), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .ushr (.ldr 7) (.wide 2 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 7) (.wide 1 []), .pair .bit_and (.ldr 10) (.wide 1 []), .pair .ushr (.ldr 7) (.wide 0 []), .pair .bit_and (.ldr 12) (.wide 1 []), .pair .ushr (.ldr 7) (.wide 4 []), .pair .bit_and (.ldr 14) (.wide 1 []), .call 26944 [(.ldr 1), (.ldr 2)], .pair .eq (.ldr 9) (.wide 1 []), .pair .shl (.wide 4 []) (.wide 8 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .eq (.ldr 11) (.wide 1 []), .pair .eq (.ldr 15) (.wide 1 []), .pair .shl (.wide 1 []) (.wide 8 []), .pair .bit_or (.wide 2 []) (.ldr 22), .sel (.ldr 21) (.ldr 23) (.ldr 5), .sel (.ldr 20) (.ldr 24) (.ldr 5), .pair .eq (.ldr 5) (.wide 2 []), .pair .eq (.ldr 16) (.wide 1 []), .pair .gt (.ldr 3) (.wide 0 []), .pair .eq (.ldr 13) (.wide 1 []), .sel (.ldr 29) (.wide 0 []) (.wide 2 []), .pair .eq (.ldr 13) (.wide 1 []), .sel (.ldr 31) (.wide 3 []) (.wide 2 []), .pair .shl (.ldr 32) (.wide 8 []), .pair .bit_or (.ldr 30) (.ldr 33), .pair .eq (.ldr 13) (.wide 1 []), .pair .shl (.wide 3 []) (.wide 8 []), .sel (.ldr 35) (.ldr 36) (.wide 2 []), .sel (.ldr 28) (.ldr 34) (.ldr 37), .sel (.ldr 27) (.ldr 38) (.wide 2 []), .sel (.ldr 26) (.ldr 39) (.wide 0 []), .sel (.ldr 19) (.ldr 25) (.ldr 40), .sel (.ldr 17) (.ldr 18) (.ldr 41)]
def source16964 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 255), .pair .ushr (.ref 0) (.imm 8), .pair .bit_and (.ref 6) (.imm 255), .pair .ushr (.ref 7) (.imm 2), .pair .bit_and (.ref 8) (.imm 1), .pair .ushr (.ref 7) (.imm 1), .pair .bit_and (.ref 10) (.imm 1), .pair .ushr (.ref 7) (.imm 0), .pair .bit_and (.ref 12) (.imm 1), .pair .ushr (.ref 7) (.imm 4), .pair .bit_and (.ref 14) (.imm 1), .call 26944 [(.ref 1), (.ref 2)], .pair .eq (.ref 9) (.imm 1), .pair .shl (.imm 4) (.imm 8), .pair .eq (.ref 5) (.imm 1), .pair .eq (.ref 11) (.imm 1), .pair .eq (.ref 15) (.imm 1), .pair .shl (.imm 1) (.imm 8), .pair .bit_or (.imm 2) (.ref 22), .sel (.ref 21) (.ref 23) (.ref 5), .sel (.ref 20) (.ref 24) (.ref 5), .pair .eq (.ref 5) (.imm 2), .pair .eq (.ref 16) (.imm 1), .pair .gt (.ref 3) (.imm 0), .pair .eq (.ref 13) (.imm 1), .sel (.ref 29) (.imm 0) (.imm 2), .pair .eq (.ref 13) (.imm 1), .sel (.ref 31) (.imm 3) (.imm 2), .pair .shl (.ref 32) (.imm 8), .pair .bit_or (.ref 30) (.ref 33), .pair .eq (.ref 13) (.imm 1), .pair .shl (.imm 3) (.imm 8), .sel (.ref 35) (.ref 36) (.imm 2), .sel (.ref 28) (.ref 34) (.ref 37), .sel (.ref 27) (.ref 38) (.imm 2), .sel (.ref 26) (.ref 39) (.imm 0), .sel (.ref 19) (.ref 25) (.ref 40), .sel (.ref 17) (.ref 18) (.ref 41)]
def machineProc16964 : Proc Load := ⟨4, native16964, (.ldr 42), 352⟩
def vmProc16964 : Proc Arg := ⟨4, source16964, (.ref 42), 352⟩
theorem checked16964 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 352 native16964 (.ldr 42) =
      (vm calls (.ref 42) source16964 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 352 native16964 (.ldr 42)
    source16964 (.ref 42) rfl rfl
#print axioms checked16964

def native17752 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 3) (.ldr 4), .pair .bit_and (.ldr 3) (.ldr 5), .pair .bit_xor (.ldr 6) (.ldr 7), .pair .bit_and (.ldr 4) (.ldr 5), .pair .bit_xor (.ldr 8) (.ldr 9), .pair .bit_and (.ldr 10) (.wide 65535 [⟨1, 65535⟩])]
def source17752 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .bit_and (.ref 3) (.ref 4), .pair .bit_and (.ref 3) (.ref 5), .pair .bit_xor (.ref 6) (.ref 7), .pair .bit_and (.ref 4) (.ref 5), .pair .bit_xor (.ref 8) (.ref 9), .pair .bit_and (.ref 10) (.imm 4294967295)]
def machineProc17752 : Proc Load := ⟨3, native17752, (.ldr 11), 112⟩
def vmProc17752 : Proc Arg := ⟨3, source17752, (.ref 11), 112⟩
theorem checked17752 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native17752 (.ldr 11) =
      (vm calls (.ref 11) source17752 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native17752 (.ldr 11)
    source17752 (.ref 11) rfl rfl
#print axioms checked17752

def native17948 : List (Row Load) := [.pair .wadd (.ldr 0) (.ldr 1), .pair .ushr (.ldr 3) (.wide 16 []), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .ushr (.ldr 3) (.wide 0 []), .pair .bit_and (.ldr 7) (.wide 65535 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 4) (.ldr 2), .sel (.ldr 9) (.ldr 10) (.wide 0 []), .pair .le (.ldr 6) (.ldr 8), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 11) (.ldr 13) (.wide 0 [])]
def source17948 : List (Row Arg) := [.pair .wadd (.ref 0) (.ref 1), .pair .ushr (.ref 3) (.imm 16), .pair .bit_and (.ref 5) (.imm 65535), .pair .ushr (.ref 3) (.imm 0), .pair .bit_and (.ref 7) (.imm 65535), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 4) (.ref 2), .sel (.ref 9) (.ref 10) (.imm 0), .pair .le (.ref 6) (.ref 8), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 11) (.ref 13) (.imm 0)]
def machineProc17948 : Proc Load := ⟨4, native17948, (.ldr 14), 128⟩
def vmProc17948 : Proc Arg := ⟨4, source17948, (.ref 14), 128⟩
theorem checked17948 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native17948 (.ldr 14) =
      (vm calls (.ref 14) source17948 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native17948 (.ldr 14)
    source17948 (.ref 14) rfl rfl
#print axioms checked17948

def native18200 : List (Row Load) := [.pair .bit_xor (.ldr 0) (.ldr 1), .pair .wmul (.ldr 2) (.wide 435 [⟨2, 256⟩])]
def source18200 : List (Row Arg) := [.pair .bit_xor (.ref 0) (.ref 1), .pair .wmul (.ref 2) (.imm 1099511628211)]
def machineProc18200 : Proc Load := ⟨2, native18200, (.ldr 3), 48⟩
def vmProc18200 : Proc Arg := ⟨2, source18200, (.ref 3), 48⟩
theorem checked18200 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native18200 (.ldr 3) =
      (vm calls (.ref 3) source18200 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native18200 (.ldr 3)
    source18200 (.ref 3) rfl rfl
#print axioms checked18200

def native18268 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 32767 []), .pair .bit_and (.ldr 1) (.wide 65535 []), .pair .bit_and (.ldr 2) (.wide 255 []), .pair .bit_and (.ldr 3) (.wide 511 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .ushr (.ldr 7) (.wide 1 []), .pair .bit_and (.ldr 4) (.wide 32767 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .shl (.ldr 11) (.wide 15 []), .pair .bit_or (.ldr 10) (.ldr 12), .pair .bit_and (.ldr 13) (.wide 65535 [⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .shl (.ldr 15) (.wide 16 []), .pair .bit_or (.ldr 14) (.ldr 16), .pair .bit_and (.ldr 17) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65280⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 6) (.wide 255 []), .pair .shl (.ldr 19) (.wide 32 []), .pair .bit_or (.ldr 18) (.ldr 20), .pair .bit_and (.ldr 21) (.wide 65535 [⟨1, 65535⟩, ⟨2, 255⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 9) (.wide 255 []), .pair .shl (.ldr 23) (.wide 40 []), .pair .bit_or (.ldr 22) (.ldr 24), .call 32004 [(.ldr 25)], .pair .bit_and (.ldr 25) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩]), .pair .bit_and (.ldr 26) (.wide 65535 []), .pair .shl (.ldr 28) (.wide 48 []), .pair .bit_or (.ldr 27) (.ldr 29)]
def source18268 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 32767), .pair .bit_and (.ref 1) (.imm 65535), .pair .bit_and (.ref 2) (.imm 255), .pair .bit_and (.ref 3) (.imm 511), .pair .bit_and (.ref 7) (.imm 1), .pair .ushr (.ref 7) (.imm 1), .pair .bit_and (.ref 4) (.imm 18446744073709518847), .pair .bit_and (.ref 8) (.imm 1), .pair .shl (.ref 11) (.imm 15), .pair .bit_or (.ref 10) (.ref 12), .pair .bit_and (.ref 13) (.imm 18446744069414649855), .pair .bit_and (.ref 5) (.imm 65535), .pair .shl (.ref 15) (.imm 16), .pair .bit_or (.ref 14) (.ref 16), .pair .bit_and (.ref 17) (.imm 18446742978492891135), .pair .bit_and (.ref 6) (.imm 255), .pair .shl (.ref 19) (.imm 32), .pair .bit_or (.ref 18) (.ref 20), .pair .bit_and (.ref 21) (.imm 18446463698244468735), .pair .bit_and (.ref 9) (.imm 255), .pair .shl (.ref 23) (.imm 40), .pair .bit_or (.ref 22) (.ref 24), .call 32004 [(.ref 25)], .pair .bit_and (.ref 25) (.imm 281474976710655), .pair .bit_and (.ref 26) (.imm 65535), .pair .shl (.ref 28) (.imm 48), .pair .bit_or (.ref 27) (.ref 29)]
def machineProc18268 : Proc Load := ⟨4, native18268, (.ldr 30), 256⟩
def vmProc18268 : Proc Arg := ⟨4, source18268, (.ref 30), 256⟩
theorem checked18268 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 256 native18268 (.ldr 30) =
      (vm calls (.ref 30) source18268 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 256 native18268 (.ldr 30)
    source18268 (.ref 30) rfl rfl
#print axioms checked18268

def native18792 : List (Row Load) := [.pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 15 []), .sel (.ldr 4) (.ldr 5) (.wide 0 []), .pair .ushr (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .eq (.ldr 8) (.wide 1 []), .sel (.ldr 6) (.ldr 9) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .pair .lt (.ldr 3) (.wide 64 []), .sel (.ldr 12) (.wide 200 []) (.wide 429 []), .sel (.ldr 11) (.ldr 13) (.wide 403 []), .sel (.ldr 10) (.ldr 14) (.wide 404 [])]
def source18792 : List (Row Arg) := [.pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 15), .sel (.ref 4) (.ref 5) (.imm 0), .pair .ushr (.ref 0) (.ref 1), .pair .bit_and (.ref 7) (.imm 1), .pair .eq (.ref 8) (.imm 1), .sel (.ref 6) (.ref 9) (.imm 0), .pair .eq (.ref 2) (.imm 1), .pair .lt (.ref 3) (.imm 64), .sel (.ref 12) (.imm 200) (.imm 429), .sel (.ref 11) (.ref 13) (.imm 403), .sel (.ref 10) (.ref 14) (.imm 404)]
def machineProc18792 : Proc Load := ⟨4, native18792, (.ldr 15), 144⟩
def vmProc18792 : Proc Arg := ⟨4, source18792, (.ref 15), 144⟩
theorem checked18792 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native18792 (.ldr 15) =
      (vm calls (.ref 15) source18792 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native18792 (.ldr 15)
    source18792 (.ref 15) rfl rfl
#print axioms checked18792

def native19084 : List (Row Load) := [.pair .wadd (.ldr 0) (.ldr 1), .pair .shr (.ldr 2) (.wide 16 [])]
def source19084 : List (Row Arg) := [.pair .wadd (.ref 0) (.ref 1), .pair .shr (.ref 2) (.imm 16)]
def machineProc19084 : Proc Load := ⟨2, native19084, (.ldr 3), 48⟩
def vmProc19084 : Proc Arg := ⟨2, source19084, (.ref 3), 48⟩
theorem checked19084 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native19084 (.ldr 3) =
      (vm calls (.ref 3) source19084 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native19084 (.ldr 3)
    source19084 (.ref 3) rfl rfl
#print axioms checked19084

def native19148 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65528 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩])]
def source19148 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 18446744073709551608)]
def machineProc19148 : Proc Load := ⟨1, native19148, (.ldr 1), 32⟩
def vmProc19148 : Proc Arg := ⟨1, source19148, (.ref 1), 32⟩
theorem checked19148 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native19148 (.ldr 1) =
      (vm calls (.ref 1) source19148 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native19148 (.ldr 1)
    source19148 (.ref 1) rfl rfl
#print axioms checked19148

def native19204 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .bit_and (.ldr 1) (.wide 65535 []), .pair .eq (.ldr 4) (.ldr 5), .pair .ushr (.ldr 2) (.wide 15 []), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 9 []), .pair .bit_and (.ldr 9) (.wide 1 []), .pair .bit_and (.ldr 2) (.wide 15 []), .pair .eq (.ldr 8) (.wide 1 []), .pair .eq (.ldr 10) (.wide 0 []), .pair .eq (.ldr 11) (.wide 0 []), .pair .gt (.ldr 3) (.wide 0 []), .sel (.ldr 15) (.wide 1 []) (.wide 0 []), .pair .eq (.ldr 11) (.wide 3 []), .sel (.ldr 17) (.wide 3 []) (.wide 0 []), .sel (.ldr 14) (.ldr 16) (.ldr 18), .sel (.ldr 13) (.ldr 19) (.wide 0 []), .sel (.ldr 12) (.ldr 20) (.wide 0 []), .sel (.ldr 6) (.ldr 21) (.wide 0 [])]
def source19204 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .bit_and (.ref 1) (.imm 65535), .pair .eq (.ref 4) (.ref 5), .pair .ushr (.ref 2) (.imm 15), .pair .bit_and (.ref 7) (.imm 1), .pair .ushr (.ref 2) (.imm 9), .pair .bit_and (.ref 9) (.imm 1), .pair .bit_and (.ref 2) (.imm 15), .pair .eq (.ref 8) (.imm 1), .pair .eq (.ref 10) (.imm 0), .pair .eq (.ref 11) (.imm 0), .pair .gt (.ref 3) (.imm 0), .sel (.ref 15) (.imm 1) (.imm 0), .pair .eq (.ref 11) (.imm 3), .sel (.ref 17) (.imm 3) (.imm 0), .sel (.ref 14) (.ref 16) (.ref 18), .sel (.ref 13) (.ref 19) (.imm 0), .sel (.ref 12) (.ref 20) (.imm 0), .sel (.ref 6) (.ref 21) (.imm 0)]
def machineProc19204 : Proc Load := ⟨4, native19204, (.ldr 22), 192⟩
def vmProc19204 : Proc Arg := ⟨4, source19204, (.ref 22), 192⟩
theorem checked19204 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native19204 (.ldr 22) =
      (vm calls (.ref 22) source19204 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native19204 (.ldr 22)
    source19204 (.ref 22) rfl rfl
#print axioms checked19204

def native19620 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .gt (.ldr 2) (.wide 0 []), .pair .eq (.ldr 1) (.ldr 2), .sel (.ldr 4) (.ldr 5) (.wide 0 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 3) (.wide 2 []), .sel (.ldr 8) (.wide 2 []) (.wide 0 []), .sel (.ldr 7) (.wide 1 []) (.ldr 9), .pair .eq (.ldr 3) (.wide 2 []), .sel (.ldr 11) (.wide 2 []) (.wide 0 []), .sel (.ldr 6) (.ldr 10) (.ldr 12)]
def source19620 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .gt (.ref 2) (.imm 0), .pair .eq (.ref 1) (.ref 2), .sel (.ref 4) (.ref 5) (.imm 0), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 3) (.imm 2), .sel (.ref 8) (.imm 2) (.imm 0), .sel (.ref 7) (.imm 1) (.ref 9), .pair .eq (.ref 3) (.imm 2), .sel (.ref 11) (.imm 2) (.imm 0), .sel (.ref 6) (.ref 10) (.ref 12)]
def machineProc19620 : Proc Load := ⟨3, native19620, (.ldr 13), 128⟩
def vmProc19620 : Proc Arg := ⟨3, source19620, (.ref 13), 128⟩
theorem checked19620 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native19620 (.ldr 13) =
      (vm calls (.ref 13) source19620 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native19620 (.ldr 13)
    source19620 (.ref 13) rfl rfl
#print axioms checked19620

def native19892 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 1) (.wide 15 []), .pair .ushr (.ldr 0) (.wide 20 []), .pair .bit_and (.ldr 3) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 21 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .eq (.ldr 6) (.wide 1 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .gt (.ldr 2) (.wide 0 []), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.ldr 10), .sel (.ldr 7) (.ldr 11) (.wide 0 [])]
def source19892 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 1) (.imm 15), .pair .ushr (.ref 0) (.imm 20), .pair .bit_and (.ref 3) (.imm 1), .pair .ushr (.ref 0) (.imm 21), .pair .bit_and (.ref 5) (.imm 1), .pair .eq (.ref 6) (.imm 1), .pair .eq (.ref 4) (.imm 1), .pair .gt (.ref 2) (.imm 0), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.imm 1) (.ref 10), .sel (.ref 7) (.ref 11) (.imm 0)]
def machineProc19892 : Proc Load := ⟨1, native19892, (.ldr 12), 112⟩
def vmProc19892 : Proc Arg := ⟨1, source19892, (.ref 12), 112⟩
theorem checked19892 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native19892 (.ldr 12) =
      (vm calls (.ref 12) source19892 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native19892 (.ldr 12)
    source19892 (.ref 12) rfl rfl
#print axioms checked19892

def native20148 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 17 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 18 []), .pair .bit_and (.ldr 10) (.wide 255 []), .pair .ge (.ldr 5) (.wide 1 []), .pair .le (.ldr 5) (.wide 64 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 13) (.ldr 14) (.wide 0 []), .sel (.ldr 12) (.ldr 15) (.wide 0 []), .pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 16384 []), .sel (.ldr 17) (.ldr 18) (.wide 0 []), .call 8880 [(.ldr 2), (.ldr 9), (.ldr 3)], .pair .eq (.ldr 20) (.wide 1 []), .pair .eq (.ldr 9) (.wide 1 []), .pair .lt (.ldr 11) (.wide 255 []), .sel (.ldr 22) (.wide 1 []) (.ldr 23), .pair .eq (.ldr 9) (.wide 1 []), .sel (.ldr 25) (.wide 200 []) (.wide 201 []), .sel (.ldr 24) (.ldr 26) (.wide 507 []), .sel (.ldr 21) (.ldr 27) (.wide 409 []), .sel (.ldr 19) (.ldr 28) (.wide 413 []), .sel (.ldr 16) (.ldr 29) (.wide 400 [])]
def source20148 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 0) (.imm 17), .pair .bit_and (.ref 8) (.imm 1), .pair .ushr (.ref 0) (.imm 18), .pair .bit_and (.ref 10) (.imm 255), .pair .ge (.ref 5) (.imm 1), .pair .le (.ref 5) (.imm 64), .pair .eq (.ref 7) (.imm 1), .sel (.ref 13) (.ref 14) (.imm 0), .sel (.ref 12) (.ref 15) (.imm 0), .pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 16384), .sel (.ref 17) (.ref 18) (.imm 0), .call 8880 [(.ref 2), (.ref 9), (.ref 3)], .pair .eq (.ref 20) (.imm 1), .pair .eq (.ref 9) (.imm 1), .pair .lt (.ref 11) (.imm 255), .sel (.ref 22) (.imm 1) (.ref 23), .pair .eq (.ref 9) (.imm 1), .sel (.ref 25) (.imm 200) (.imm 201), .sel (.ref 24) (.ref 26) (.imm 507), .sel (.ref 21) (.ref 27) (.imm 409), .sel (.ref 19) (.ref 28) (.imm 413), .sel (.ref 16) (.ref 29) (.imm 400)]
def machineProc20148 : Proc Load := ⟨4, native20148, (.ldr 30), 256⟩
def vmProc20148 : Proc Arg := ⟨4, source20148, (.ref 30), 256⟩
theorem checked20148 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 256 native20148 (.ldr 30) =
      (vm calls (.ref 30) source20148 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 256 native20148 (.ldr 30)
    source20148 (.ref 30) rfl rfl
#print axioms checked20148

def native20736 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 2) (.wide 0 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 7) (.wide 422 []) (.wide 200 []), .sel (.ldr 6) (.wide 422 []) (.ldr 8), .sel (.ldr 5) (.wide 401 []) (.ldr 9), .sel (.ldr 4) (.wide 400 []) (.ldr 10)]
def source20736 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 2) (.imm 0), .pair .eq (.ref 3) (.imm 1), .sel (.ref 7) (.imm 422) (.imm 200), .sel (.ref 6) (.imm 422) (.ref 8), .sel (.ref 5) (.imm 401) (.ref 9), .sel (.ref 4) (.imm 400) (.ref 10)]
def machineProc20736 : Proc Load := ⟨4, native20736, (.ldr 11), 112⟩
def vmProc20736 : Proc Arg := ⟨4, source20736, (.ref 11), 112⟩
theorem checked20736 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native20736 (.ldr 11) =
      (vm calls (.ref 11) source20736 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native20736 (.ldr 11)
    source20736 (.ref 11) rfl rfl
#print axioms checked20736

def native20952 : List (Row Load) := [.pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .wsub (.ldr 2) (.ldr 3), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65535⟩]), .pair .gt (.ldr 5) (.wide 0 []), .pair .lt (.ldr 5) (.wide 0 [⟨1, 32768⟩]), .sel (.ldr 7) (.wide 1 []) (.wide 0 []), .sel (.ldr 6) (.ldr 8) (.wide 0 [])]
def source20952 : List (Row Arg) := [.pair .bit_and (.ref 1) (.imm 4294967295), .pair .bit_and (.ref 0) (.imm 4294967295), .pair .wsub (.ref 2) (.ref 3), .pair .bit_and (.ref 4) (.imm 4294967295), .pair .gt (.ref 5) (.imm 0), .pair .lt (.ref 5) (.imm 2147483648), .sel (.ref 7) (.imm 1) (.imm 0), .sel (.ref 6) (.ref 8) (.imm 0)]
def machineProc20952 : Proc Load := ⟨2, native20952, (.ldr 9), 96⟩
def vmProc20952 : Proc Arg := ⟨2, source20952, (.ref 9), 96⟩
theorem checked20952 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native20952 (.ldr 9) =
      (vm calls (.ref 9) source20952 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native20952 (.ldr 9)
    source20952 (.ref 9) rfl rfl
#print axioms checked20952

def native21152 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 3 []), .pair .eq (.ldr 1) (.wide 3 []), .pair .ushr (.ldr 0) (.wide 7 []), .pair .bit_and (.ldr 3) (.wide 1 []), .pair .eq (.ldr 4) (.wide 0 []), .pair .ushr (.ldr 0) (.wide 53 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 54 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .bit_and (.ldr 7) (.ldr 9), .pair .eq (.ldr 10) (.wide 1 []), .sel (.ldr 11) (.wide 1 []) (.wide 0 []), .sel (.ldr 5) (.ldr 12) (.wide 1 []), .pair .eq (.ldr 9) (.wide 0 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 15) (.wide 1 []) (.wide 0 []), .sel (.ldr 14) (.ldr 16) (.wide 1 []), .pair .eq (.ldr 13) (.wide 1 []), .sel (.ldr 18) (.ldr 17) (.wide 0 []), .sel (.ldr 2) (.ldr 19) (.wide 1 [])]
def source21152 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 3), .pair .eq (.ref 1) (.imm 3), .pair .ushr (.ref 0) (.imm 7), .pair .bit_and (.ref 3) (.imm 1), .pair .eq (.ref 4) (.imm 0), .pair .ushr (.ref 0) (.imm 53), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 0) (.imm 54), .pair .bit_and (.ref 8) (.imm 1), .pair .bit_and (.ref 7) (.ref 9), .pair .eq (.ref 10) (.imm 1), .sel (.ref 11) (.imm 1) (.imm 0), .sel (.ref 5) (.ref 12) (.imm 1), .pair .eq (.ref 9) (.imm 0), .pair .eq (.ref 7) (.imm 1), .sel (.ref 15) (.imm 1) (.imm 0), .sel (.ref 14) (.ref 16) (.imm 1), .pair .eq (.ref 13) (.imm 1), .sel (.ref 18) (.ref 17) (.imm 0), .sel (.ref 2) (.ref 19) (.imm 1)]
def machineProc21152 : Proc Load := ⟨1, native21152, (.ldr 20), 176⟩
def vmProc21152 : Proc Arg := ⟨1, source21152, (.ref 20), 176⟩
theorem checked21152 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native21152 (.ldr 20) =
      (vm calls (.ref 20) source21152 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native21152 (.ldr 20)
    source21152 (.ref 20) rfl rfl
#print axioms checked21152

def native21572 : List (Row Load) := [.call 30388 [(.ldr 0)], .pair .bit_and (.ldr 3) (.wide 1 []), .call 30504 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .call 30504 [(.wide 204 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .call 30504 [(.wide 400 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .call 30504 [(.wide 401 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .call 30504 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 5)], .pair .eq (.ldr 4) (.wide 6 []), .call 31284 [(.wide 204 []), (.wide 19 []), (.wide 0 []), (.ldr 7)], .pair .ne (.ldr 4) (.wide 3 []), .call 31284 [(.wide 405 []), (.wide 20 []), (.wide 1 []), (.ldr 10)], .pair .lt (.ldr 1) (.wide 1 []), .call 31284 [(.wide 400 []), (.wide 24 []), (.wide 1 []), (.ldr 8)], .pair .gt (.ldr 1) (.wide 29 []), .call 31284 [(.wide 400 []), (.wide 24 []), (.wide 1 []), (.ldr 8)], .pair .eq (.ldr 1) (.wide 2 []), .call 31284 [(.wide 202 []), (.wide 21 []), (.wide 0 []), (.ldr 7)], .pair .le (.ldr 1) (.wide 5 []), .call 31284 [(.wide 200 []), (.wide 21 []), (.wide 1 []), (.ldr 6)], .pair .ge (.ldr 1) (.wide 27 []), .call 31284 [(.wide 200 []), (.wide 21 []), (.wide 1 []), (.ldr 6)], .pair .eq (.ldr 2) (.wide 1 []), .call 31284 [(.wide 200 []), (.wide 22 []), (.wide 1 []), (.ldr 6)], .call 31284 [(.wide 401 []), (.wide 23 []), (.wide 1 []), (.ldr 9)], .sel (.ldr 25) (.ldr 26) (.ldr 27), .sel (.ldr 23) (.ldr 24) (.ldr 28), .sel (.ldr 21) (.ldr 22) (.ldr 29), .sel (.ldr 19) (.ldr 20) (.ldr 30), .sel (.ldr 17) (.ldr 18) (.ldr 31), .sel (.ldr 15) (.ldr 16) (.ldr 32), .sel (.ldr 13) (.ldr 14) (.ldr 33), .sel (.ldr 11) (.ldr 12) (.ldr 34)]
def source21572 : List (Row Arg) := [.call 30388 [(.ref 0)], .pair .bit_and (.ref 3) (.imm 1), .call 30504 [(.imm 200), (.imm 1), (.imm 1), (.ref 5)], .call 30504 [(.imm 204), (.imm 1), (.imm 1), (.ref 5)], .call 30504 [(.imm 400), (.imm 1), (.imm 1), (.ref 5)], .call 30504 [(.imm 401), (.imm 1), (.imm 1), (.ref 5)], .call 30504 [(.imm 405), (.imm 1), (.imm 1), (.ref 5)], .pair .eq (.ref 4) (.imm 6), .call 31284 [(.imm 204), (.imm 19), (.imm 0), (.ref 7)], .pair .ne (.ref 4) (.imm 3), .call 31284 [(.imm 405), (.imm 20), (.imm 1), (.ref 10)], .pair .lt (.ref 1) (.imm 1), .call 31284 [(.imm 400), (.imm 24), (.imm 1), (.ref 8)], .pair .gt (.ref 1) (.imm 29), .call 31284 [(.imm 400), (.imm 24), (.imm 1), (.ref 8)], .pair .eq (.ref 1) (.imm 2), .call 31284 [(.imm 202), (.imm 21), (.imm 0), (.ref 7)], .pair .le (.ref 1) (.imm 5), .call 31284 [(.imm 200), (.imm 21), (.imm 1), (.ref 6)], .pair .ge (.ref 1) (.imm 27), .call 31284 [(.imm 200), (.imm 21), (.imm 1), (.ref 6)], .pair .eq (.ref 2) (.imm 1), .call 31284 [(.imm 200), (.imm 22), (.imm 1), (.ref 6)], .call 31284 [(.imm 401), (.imm 23), (.imm 1), (.ref 9)], .sel (.ref 25) (.ref 26) (.ref 27), .sel (.ref 23) (.ref 24) (.ref 28), .sel (.ref 21) (.ref 22) (.ref 29), .sel (.ref 19) (.ref 20) (.ref 30), .sel (.ref 17) (.ref 18) (.ref 31), .sel (.ref 15) (.ref 16) (.ref 32), .sel (.ref 13) (.ref 14) (.ref 33), .sel (.ref 11) (.ref 12) (.ref 34)]
def machineProc21572 : Proc Load := ⟨4, native21572, (.ldr 35), 304⟩
def vmProc21572 : Proc Arg := ⟨4, source21572, (.ref 35), 304⟩
theorem checked21572 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 304 native21572 (.ldr 35) =
      (vm calls (.ref 35) source21572 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 304 native21572 (.ldr 35)
    source21572 (.ref 35) rfl rfl
#print axioms checked21572

def native22388 : List (Row Load) := [.pair .ge (.ldr 2) (.wide 1 []), .pair .le (.ldr 2) (.wide 512 []), .sel (.ldr 3) (.ldr 4) (.wide 0 []), .pair .ge (.ldr 2) (.wide 1 []), .pair .le (.ldr 2) (.wide 1024 []), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .eq (.ldr 0) (.wide 4 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 0 []), .pair .eq (.ldr 0) (.wide 2 []), .sel (.ldr 5) (.wide 200 []) (.wide 400 []), .pair .eq (.ldr 0) (.wide 5 []), .sel (.ldr 8) (.wide 200 []) (.wide 400 []), .pair .eq (.ldr 0) (.wide 3 []), .sel (.ldr 16) (.wide 200 []) (.wide 400 []), .sel (.ldr 14) (.ldr 15) (.ldr 17), .sel (.ldr 12) (.ldr 13) (.ldr 18), .sel (.ldr 11) (.wide 401 []) (.ldr 19), .sel (.ldr 10) (.wide 200 []) (.ldr 20), .sel (.ldr 9) (.wide 403 []) (.ldr 21)]
def source22388 : List (Row Arg) := [.pair .ge (.ref 2) (.imm 1), .pair .le (.ref 2) (.imm 512), .sel (.ref 3) (.ref 4) (.imm 0), .pair .ge (.ref 2) (.imm 1), .pair .le (.ref 2) (.imm 1024), .sel (.ref 6) (.ref 7) (.imm 0), .pair .eq (.ref 0) (.imm 4), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 0), .pair .eq (.ref 0) (.imm 2), .sel (.ref 5) (.imm 200) (.imm 400), .pair .eq (.ref 0) (.imm 5), .sel (.ref 8) (.imm 200) (.imm 400), .pair .eq (.ref 0) (.imm 3), .sel (.ref 16) (.imm 200) (.imm 400), .sel (.ref 14) (.ref 15) (.ref 17), .sel (.ref 12) (.ref 13) (.ref 18), .sel (.ref 11) (.imm 401) (.ref 19), .sel (.ref 10) (.imm 200) (.ref 20), .sel (.ref 9) (.imm 403) (.ref 21)]
def machineProc22388 : Proc Load := ⟨3, native22388, (.ldr 22), 192⟩
def vmProc22388 : Proc Arg := ⟨3, source22388, (.ref 22), 192⟩
theorem checked22388 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native22388 (.ldr 22) =
      (vm calls (.ref 22) source22388 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native22388 (.ldr 22)
    source22388 (.ref 22) rfl rfl
#print axioms checked22388

def native22864 : List (Row Load) := [.pair .lt (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .gt (.ldr 1) (.wide 7 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .shl (.wide 1 []) (.ldr 1), .pair .bit_xor (.wide 255 []) (.ldr 7), .pair .bit_and (.ldr 6) (.ldr 8), .sel (.ldr 4) (.ldr 5) (.ldr 9), .sel (.ldr 2) (.ldr 3) (.ldr 10)]
def source22864 : List (Row Arg) := [.pair .lt (.ref 1) (.imm 0), .pair .bit_and (.ref 0) (.imm 255), .pair .gt (.ref 1) (.imm 7), .pair .bit_and (.ref 0) (.imm 255), .pair .bit_and (.ref 0) (.imm 255), .pair .shl (.imm 1) (.ref 1), .pair .bit_xor (.imm 255) (.ref 7), .pair .bit_and (.ref 6) (.ref 8), .sel (.ref 4) (.ref 5) (.ref 9), .sel (.ref 2) (.ref 3) (.ref 10)]
def machineProc22864 : Proc Load := ⟨2, native22864, (.ldr 11), 112⟩
def vmProc22864 : Proc Arg := ⟨2, source22864, (.ref 11), 112⟩
theorem checked22864 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native22864 (.ldr 11) =
      (vm calls (.ref 11) source22864 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native22864 (.ldr 11)
    source22864 (.ref 11) rfl rfl
#print axioms checked22864

def native23080 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 32768 []), .pair .le (.ldr 1) (.wide 1232 []), .sel (.ldr 3) (.wide 1 []) (.wide 0 []), .pair .eq (.ldr 0) (.wide 34560 []), .pair .ge (.ldr 1) (.wide 16 []), .sel (.ldr 6) (.wide 2 []) (.wide 0 []), .sel (.ldr 5) (.ldr 7) (.wide 0 []), .sel (.ldr 2) (.ldr 4) (.ldr 8)]
def source23080 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 32768), .pair .le (.ref 1) (.imm 1232), .sel (.ref 3) (.imm 1) (.imm 0), .pair .eq (.ref 0) (.imm 34560), .pair .ge (.ref 1) (.imm 16), .sel (.ref 6) (.imm 2) (.imm 0), .sel (.ref 5) (.ref 7) (.imm 0), .sel (.ref 2) (.ref 4) (.ref 8)]
def machineProc23080 : Proc Load := ⟨2, native23080, (.ldr 9), 96⟩
def vmProc23080 : Proc Arg := ⟨2, source23080, (.ref 9), 96⟩
theorem checked23080 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native23080 (.ldr 9) =
      (vm calls (.ref 9) source23080 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native23080 (.ldr 9)
    source23080 (.ref 9) rfl rfl
#print axioms checked23080

def native23288 : List (Row Load) := [.pair .ushr (.ldr 2) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 1 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 2 []), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .eq (.ldr 1) (.wide 80 []), .pair .eq (.ldr 1) (.wide 443 []), .sel (.ldr 10) (.wide 1 []) (.ldr 11), .pair .eq (.ldr 9) (.wide 1 []), .pair .gt (.ldr 3) (.wide 0 []), .sel (.ldr 13) (.ldr 14) (.wide 1 []), .sel (.ldr 15) (.wide 1 []) (.wide 2 []), .pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 19) (.wide 1 []) (.ldr 16), .sel (.ldr 12) (.ldr 20) (.wide 0 []), .sel (.ldr 18) (.wide 0 []) (.ldr 21), .sel (.ldr 17) (.wide 1 []) (.ldr 22)]
def source23288 : List (Row Arg) := [.pair .ushr (.ref 2) (.imm 0), .pair .bit_and (.ref 4) (.imm 1), .pair .ushr (.ref 2) (.imm 1), .pair .bit_and (.ref 6) (.imm 1), .pair .ushr (.ref 2) (.imm 2), .pair .bit_and (.ref 8) (.imm 1), .pair .eq (.ref 1) (.imm 80), .pair .eq (.ref 1) (.imm 443), .sel (.ref 10) (.imm 1) (.ref 11), .pair .eq (.ref 9) (.imm 1), .pair .gt (.ref 3) (.imm 0), .sel (.ref 13) (.ref 14) (.imm 1), .sel (.ref 15) (.imm 1) (.imm 2), .pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 5) (.imm 1), .pair .eq (.ref 7) (.imm 1), .sel (.ref 19) (.imm 1) (.ref 16), .sel (.ref 12) (.ref 20) (.imm 0), .sel (.ref 18) (.imm 0) (.ref 21), .sel (.ref 17) (.imm 1) (.ref 22)]
def machineProc23288 : Proc Load := ⟨4, native23288, (.ldr 23), 208⟩
def vmProc23288 : Proc Arg := ⟨4, source23288, (.ref 23), 208⟩
theorem checked23288 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native23288 (.ldr 23) =
      (vm calls (.ref 23) source23288 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native23288 (.ldr 23)
    source23288 (.ref 23) rfl rfl
#print axioms checked23288

def native23732 : List (Row Load) := [.pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 3) (.wide 1 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65023⟩]), .pair .bit_and (.ldr 7) (.wide 1 []), .pair .shl (.ldr 9) (.wide 57 []), .pair .bit_or (.ldr 8) (.ldr 10), .sel (.ldr 5) (.ldr 11) (.ldr 0), .pair .ushr (.ldr 1) (.wide 1 []), .pair .bit_and (.ldr 13) (.wide 1 []), .pair .eq (.ldr 14) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 1 []), .pair .bit_and (.ldr 16) (.wide 3 []), .pair .bit_and (.ldr 12) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 62463⟩]), .pair .bit_and (.ldr 17) (.wide 3 []), .pair .shl (.ldr 19) (.wide 58 []), .pair .bit_or (.ldr 18) (.ldr 20), .sel (.ldr 15) (.ldr 21) (.ldr 12), .pair .ushr (.ldr 1) (.wide 2 []), .pair .bit_and (.ldr 23) (.wide 1 []), .pair .eq (.ldr 24) (.wide 1 []), .pair .bit_and (.ldr 22) (.wide 65535 [⟨1, 65295⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 3 []) (.wide 15 []), .pair .shl (.ldr 27) (.wide 20 []), .pair .bit_or (.ldr 26) (.ldr 28), .sel (.ldr 25) (.ldr 29) (.ldr 22), .pair .ushr (.ldr 1) (.wide 3 []), .pair .bit_and (.ldr 31) (.wide 1 []), .pair .eq (.ldr 32) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 3 []), .pair .bit_and (.ldr 34) (.wide 1 []), .pair .bit_and (.ldr 30) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 61439⟩]), .pair .bit_and (.ldr 35) (.wide 1 []), .pair .shl (.ldr 37) (.wide 60 []), .pair .bit_or (.ldr 36) (.ldr 38), .sel (.ldr 33) (.ldr 39) (.ldr 30), .pair .ushr (.ldr 1) (.wide 4 []), .pair .bit_and (.ldr 41) (.wide 1 []), .pair .eq (.ldr 42) (.wide 1 []), .pair .ushr (.ldr 2) (.wide 4 []), .pair .bit_and (.ldr 44) (.wide 1 []), .pair .bit_and (.ldr 40) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 49151⟩]), .pair .bit_and (.ldr 45) (.wide 1 []), .pair .shl (.ldr 47) (.wide 62 []), .pair .bit_or (.ldr 46) (.ldr 48), .sel (.ldr 43) (.ldr 49) (.ldr 40), .pair .bit_and (.ldr 1) (.wide 31 []), .pair .gt (.ldr 51) (.wide 0 []), .pair .bit_and (.ldr 50) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65279⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 54) (.wide 56 []), .pair .bit_or (.ldr 53) (.ldr 55), .sel (.ldr 52) (.ldr 56) (.ldr 50)]
def source23732 : List (Row Arg) := [.pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 3) (.imm 1), .pair .eq (.ref 4) (.imm 1), .pair .ushr (.ref 2) (.imm 0), .pair .bit_and (.ref 6) (.imm 1), .pair .bit_and (.ref 0) (.imm 18302628885633695743), .pair .bit_and (.ref 7) (.imm 1), .pair .shl (.ref 9) (.imm 57), .pair .bit_or (.ref 8) (.ref 10), .sel (.ref 5) (.ref 11) (.ref 0), .pair .ushr (.ref 1) (.imm 1), .pair .bit_and (.ref 13) (.imm 1), .pair .eq (.ref 14) (.imm 1), .pair .ushr (.ref 2) (.imm 1), .pair .bit_and (.ref 16) (.imm 3), .pair .bit_and (.ref 12) (.imm 17582052945254416383), .pair .bit_and (.ref 17) (.imm 3), .pair .shl (.ref 19) (.imm 58), .pair .bit_or (.ref 18) (.ref 20), .sel (.ref 15) (.ref 21) (.ref 12), .pair .ushr (.ref 1) (.imm 2), .pair .bit_and (.ref 23) (.imm 1), .pair .eq (.ref 24) (.imm 1), .pair .bit_and (.ref 22) (.imm 18446744073693822975), .pair .bit_and (.imm 3) (.imm 15), .pair .shl (.ref 27) (.imm 20), .pair .bit_or (.ref 26) (.ref 28), .sel (.ref 25) (.ref 29) (.ref 22), .pair .ushr (.ref 1) (.imm 3), .pair .bit_and (.ref 31) (.imm 1), .pair .eq (.ref 32) (.imm 1), .pair .ushr (.ref 2) (.imm 3), .pair .bit_and (.ref 34) (.imm 1), .pair .bit_and (.ref 30) (.imm 17293822569102704639), .pair .bit_and (.ref 35) (.imm 1), .pair .shl (.ref 37) (.imm 60), .pair .bit_or (.ref 36) (.ref 38), .sel (.ref 33) (.ref 39) (.ref 30), .pair .ushr (.ref 1) (.imm 4), .pair .bit_and (.ref 41) (.imm 1), .pair .eq (.ref 42) (.imm 1), .pair .ushr (.ref 2) (.imm 4), .pair .bit_and (.ref 44) (.imm 1), .pair .bit_and (.ref 40) (.imm 13835058055282163711), .pair .bit_and (.ref 45) (.imm 1), .pair .shl (.ref 47) (.imm 62), .pair .bit_or (.ref 46) (.ref 48), .sel (.ref 43) (.ref 49) (.ref 40), .pair .bit_and (.ref 1) (.imm 31), .pair .gt (.ref 51) (.imm 0), .pair .bit_and (.ref 50) (.imm 18374686479671623679), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 54) (.imm 56), .pair .bit_or (.ref 53) (.ref 55), .sel (.ref 52) (.ref 56) (.ref 50)]
def machineProc23732 : Proc Load := ⟨3, native23732, (.ldr 57), 480⟩
def vmProc23732 : Proc Arg := ⟨3, source23732, (.ref 57), 480⟩
theorem checked23732 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 480 native23732 (.ldr 57) =
      (vm calls (.ref 57) source23732 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 480 native23732 (.ldr 57)
    source23732 (.ref 57) rfl rfl
#print axioms checked23732

def native24792 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 5) (.wide 1 []) (.wide 109 []), .sel (.ldr 4) (.ldr 6) (.wide 40 []), .sel (.ldr 3) (.ldr 7) (.wide 40 [])]
def source24792 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 1), .sel (.ref 5) (.imm 1) (.imm 109), .sel (.ref 4) (.ref 6) (.imm 40), .sel (.ref 3) (.ref 7) (.imm 40)]
def machineProc24792 : Proc Load := ⟨3, native24792, (.ldr 8), 80⟩
def vmProc24792 : Proc Arg := ⟨3, source24792, (.ref 8), 80⟩
theorem checked24792 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native24792 (.ldr 8) =
      (vm calls (.ref 8) source24792 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native24792 (.ldr 8)
    source24792 (.ref 8) rfl rfl
#print axioms checked24792

def native24960 : List (Row Load) := [.call 6120 [(.ldr 0)], .call 34268 [(.ldr 0)], .pair .bit_and (.ldr 1) (.ldr 4), .pair .ne (.ldr 6) (.wide 0 []), .pair .bit_and (.ldr 2) (.ldr 5), .pair .eq (.ldr 8) (.ldr 5), .pair .le (.ldr 0) (.wide 5 []), .pair .eq (.ldr 0) (.wide 27 []), .pair .eq (.ldr 3) (.wide 0 []), .pair .eq (.ldr 0) (.wide 21 []), .sel (.ldr 9) (.wide 200 []) (.wide 403 []), .sel (.ldr 7) (.ldr 14) (.wide 404 []), .sel (.ldr 13) (.wide 200 []) (.ldr 15), .sel (.ldr 12) (.wide 401 []) (.ldr 16), .sel (.ldr 11) (.wide 200 []) (.ldr 17), .sel (.ldr 10) (.wide 200 []) (.ldr 18)]
def source24960 : List (Row Arg) := [.call 6120 [(.ref 0)], .call 34268 [(.ref 0)], .pair .bit_and (.ref 1) (.ref 4), .pair .ne (.ref 6) (.imm 0), .pair .bit_and (.ref 2) (.ref 5), .pair .eq (.ref 8) (.ref 5), .pair .le (.ref 0) (.imm 5), .pair .eq (.ref 0) (.imm 27), .pair .eq (.ref 3) (.imm 0), .pair .eq (.ref 0) (.imm 21), .sel (.ref 9) (.imm 200) (.imm 403), .sel (.ref 7) (.ref 14) (.imm 404), .sel (.ref 13) (.imm 200) (.ref 15), .sel (.ref 12) (.imm 401) (.ref 16), .sel (.ref 11) (.imm 200) (.ref 17), .sel (.ref 10) (.imm 200) (.ref 18)]
def machineProc24960 : Proc Load := ⟨4, native24960, (.ldr 19), 176⟩
def vmProc24960 : Proc Arg := ⟨4, source24960, (.ref 19), 176⟩
theorem checked24960 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native24960 (.ldr 19) =
      (vm calls (.ref 19) source24960 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native24960 (.ldr 19)
    source24960 (.ref 19) rfl rfl
#print axioms checked24960

def native25328 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .call 27060 [(.ldr 1)], .pair .wadd (.ldr 4) (.ldr 5), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .call 16348 [(.ldr 3)], .pair .wadd (.ldr 7) (.ldr 8), .pair .wadd (.ldr 6) (.ldr 9), .pair .bit_and (.ldr 10) (.wide 65535 [⟨1, 65535⟩])]
def source25328 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .call 27060 [(.ref 1)], .pair .wadd (.ref 4) (.ref 5), .pair .bit_and (.ref 2) (.imm 4294967295), .call 16348 [(.ref 3)], .pair .wadd (.ref 7) (.ref 8), .pair .wadd (.ref 6) (.ref 9), .pair .bit_and (.ref 10) (.imm 4294967295)]
def machineProc25328 : Proc Load := ⟨4, native25328, (.ldr 11), 112⟩
def vmProc25328 : Proc Arg := ⟨4, source25328, (.ref 11), 112⟩
theorem checked25328 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native25328 (.ldr 11) =
      (vm calls (.ref 11) source25328 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native25328 (.ldr 11)
    source25328 (.ref 11) rfl rfl
#print axioms checked25328

def native25508 : List (Row Load) := [.pair .wsub (.ldr 0) (.ldr 1), .pair .eq (.ldr 3) (.wide 1 []), .pair .gt (.ldr 2) (.wide 0 []), .pair .ge (.ldr 4) (.ldr 2), .sel (.ldr 7) (.wide 1 []) (.wide 0 []), .sel (.ldr 6) (.ldr 8) (.wide 0 []), .sel (.ldr 5) (.ldr 9) (.wide 0 [])]
def source25508 : List (Row Arg) := [.pair .wsub (.ref 0) (.ref 1), .pair .eq (.ref 3) (.imm 1), .pair .gt (.ref 2) (.imm 0), .pair .ge (.ref 4) (.ref 2), .sel (.ref 7) (.imm 1) (.imm 0), .sel (.ref 6) (.ref 8) (.imm 0), .sel (.ref 5) (.ref 9) (.imm 0)]
def machineProc25508 : Proc Load := ⟨4, native25508, (.ldr 10), 96⟩
def vmProc25508 : Proc Arg := ⟨4, source25508, (.ref 10), 96⟩
theorem checked25508 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native25508 (.ldr 10) =
      (vm calls (.ref 10) source25508 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native25508 (.ldr 10)
    source25508 (.ref 10) rfl rfl
#print axioms checked25508

def native25696 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 1 []), .pair .le (.ldr 0) (.wide 8 []), .sel (.ldr 4) (.ldr 5) (.wide 0 []), .pair .wsub (.ldr 0) (.wide 1 []), .pair .ushr (.ldr 2) (.ldr 7), .pair .bit_and (.ldr 8) (.wide 1 []), .pair .eq (.ldr 9) (.wide 1 []), .sel (.ldr 6) (.ldr 10) (.wide 0 []), .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 12) (.ldr 13) (.wide 0 []), .pair .eq (.ldr 1) (.wide 3 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 18) (.wide 200 []) (.wide 401 []), .sel (.ldr 17) (.ldr 19) (.wide 405 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 21) (.wide 200 []) (.wide 401 []), .sel (.ldr 14) (.wide 200 []) (.ldr 22), .sel (.ldr 16) (.ldr 20) (.ldr 23), .sel (.ldr 11) (.ldr 24) (.wide 404 []), .sel (.ldr 15) (.wide 403 []) (.ldr 25)]
def source25696 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 1), .pair .le (.ref 0) (.imm 8), .sel (.ref 4) (.ref 5) (.imm 0), .pair .wsub (.ref 0) (.imm 1), .pair .ushr (.ref 2) (.ref 7), .pair .bit_and (.ref 8) (.imm 1), .pair .eq (.ref 9) (.imm 1), .sel (.ref 6) (.ref 10) (.imm 0), .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 1), .sel (.ref 12) (.ref 13) (.imm 0), .pair .eq (.ref 1) (.imm 3), .pair .eq (.ref 0) (.imm 3), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 3) (.imm 1), .sel (.ref 18) (.imm 200) (.imm 401), .sel (.ref 17) (.ref 19) (.imm 405), .pair .eq (.ref 3) (.imm 1), .sel (.ref 21) (.imm 200) (.imm 401), .sel (.ref 14) (.imm 200) (.ref 22), .sel (.ref 16) (.ref 20) (.ref 23), .sel (.ref 11) (.ref 24) (.imm 404), .sel (.ref 15) (.imm 403) (.ref 25)]
def machineProc25696 : Proc Load := ⟨4, native25696, (.ldr 26), 224⟩
def vmProc25696 : Proc Arg := ⟨4, source25696, (.ref 26), 224⟩
theorem checked25696 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native25696 (.ldr 26) =
      (vm calls (.ref 26) source25696 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native25696 (.ldr 26)
    source25696 (.ref 26) rfl rfl
#print axioms checked25696

def native26224 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 24 []), .pair .bit_and (.ldr 5) (.wide 255 []), .pair .eq (.ldr 4) (.wide 43518 []), .pair .eq (.ldr 6) (.wide 127 []), .pair .eq (.ldr 6) (.wide 0 []), .sel (.ldr 8) (.wide 1 []) (.ldr 9), .sel (.ldr 10) (.wide 0 []) (.ldr 2), .sel (.ldr 7) (.wide 0 []) (.ldr 11), .pair .eq (.ldr 1) (.wide 0 []), .sel (.ldr 13) (.wide 1 []) (.ldr 12)]
def source26224 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 3) (.imm 65535), .pair .ushr (.ref 0) (.imm 24), .pair .bit_and (.ref 5) (.imm 255), .pair .eq (.ref 4) (.imm 43518), .pair .eq (.ref 6) (.imm 127), .pair .eq (.ref 6) (.imm 0), .sel (.ref 8) (.imm 1) (.ref 9), .sel (.ref 10) (.imm 0) (.ref 2), .sel (.ref 7) (.imm 0) (.ref 11), .pair .eq (.ref 1) (.imm 0), .sel (.ref 13) (.imm 1) (.ref 12)]
def machineProc26224 : Proc Load := ⟨3, native26224, (.ldr 14), 128⟩
def vmProc26224 : Proc Arg := ⟨3, source26224, (.ref 14), 128⟩
theorem checked26224 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 128 native26224 (.ldr 14) =
      (vm calls (.ref 14) source26224 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 128 native26224 (.ldr 14)
    source26224 (.ref 14) rfl rfl
#print axioms checked26224

def native26500 : List (Row Load) := [.pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 7 []), .sel (.ldr 3) (.ldr 4) (.wide 0 []), .pair .ushr (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 5) (.ldr 8) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 10) (.wide 1 []) (.wide 0 []), .sel (.ldr 9) (.ldr 11) (.wide 0 [])]
def source26500 : List (Row Arg) := [.pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 7), .sel (.ref 3) (.ref 4) (.imm 0), .pair .ushr (.ref 0) (.ref 1), .pair .bit_and (.ref 6) (.imm 1), .pair .eq (.ref 7) (.imm 1), .sel (.ref 5) (.ref 8) (.imm 0), .pair .eq (.ref 2) (.imm 1), .sel (.ref 10) (.imm 1) (.imm 0), .sel (.ref 9) (.ref 11) (.imm 0)]
def machineProc26500 : Proc Load := ⟨3, native26500, (.ldr 12), 112⟩
def vmProc26500 : Proc Arg := ⟨3, source26500, (.ref 12), 112⟩
theorem checked26500 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native26500 (.ldr 12) =
      (vm calls (.ref 12) source26500 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native26500 (.ldr 12)
    source26500 (.ref 12) rfl rfl
#print axioms checked26500

def native26744 : List (Row Load) := [.pair .lt (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .gt (.ldr 1) (.wide 7 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .bit_and (.ldr 0) (.wide 255 []), .pair .shl (.wide 1 []) (.ldr 1), .pair .bit_or (.ldr 6) (.ldr 7), .sel (.ldr 4) (.ldr 5) (.ldr 8), .sel (.ldr 2) (.ldr 3) (.ldr 9)]
def source26744 : List (Row Arg) := [.pair .lt (.ref 1) (.imm 0), .pair .bit_and (.ref 0) (.imm 255), .pair .gt (.ref 1) (.imm 7), .pair .bit_and (.ref 0) (.imm 255), .pair .bit_and (.ref 0) (.imm 255), .pair .shl (.imm 1) (.ref 1), .pair .bit_or (.ref 6) (.ref 7), .sel (.ref 4) (.ref 5) (.ref 8), .sel (.ref 2) (.ref 3) (.ref 9)]
def machineProc26744 : Proc Load := ⟨2, native26744, (.ldr 10), 96⟩
def vmProc26744 : Proc Arg := ⟨2, source26744, (.ref 10), 96⟩
theorem checked26744 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native26744 (.ldr 10) =
      (vm calls (.ref 10) source26744 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native26744 (.ldr 10)
    source26744 (.ref 10) rfl rfl
#print axioms checked26744

def native26944 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 2) (.ldr 3), .sel (.ldr 4) (.wide 1 []) (.wide 0 [])]
def source26944 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .eq (.ref 2) (.ref 3), .sel (.ref 4) (.imm 1) (.imm 0)]
def machineProc26944 : Proc Load := ⟨2, native26944, (.ldr 5), 64⟩
def vmProc26944 : Proc Arg := ⟨2, source26944, (.ref 5), 64⟩
theorem checked26944 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native26944 (.ldr 5) =
      (vm calls (.ref 5) source26944 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native26944 (.ldr 5)
    source26944 (.ref 5) rfl rfl
#print axioms checked26944

def native27060 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .call 31116 [(.ldr 1), (.wide 7 [])], .call 31116 [(.ldr 1), (.wide 18 [])], .pair .bit_xor (.ldr 2) (.ldr 3), .pair .ushr (.ldr 1) (.wide 3 []), .pair .bit_xor (.ldr 4) (.ldr 5)]
def source27060 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .call 31116 [(.ref 1), (.imm 7)], .call 31116 [(.ref 1), (.imm 18)], .pair .bit_xor (.ref 2) (.ref 3), .pair .ushr (.ref 1) (.imm 3), .pair .bit_xor (.ref 4) (.ref 5)]
def machineProc27060 : Proc Load := ⟨1, native27060, (.ldr 6), 64⟩
def vmProc27060 : Proc Arg := ⟨1, source27060, (.ref 6), 64⟩
theorem checked27060 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native27060 (.ldr 6) =
      (vm calls (.ref 6) source27060 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native27060 (.ldr 6)
    source27060 (.ref 6) rfl rfl
#print axioms checked27060

def native27196 : List (Row Load) := [.pair .wadd (.ldr 0) (.ldr 1), .pair .gt (.ldr 3) (.ldr 2), .pair .lt (.ldr 3) (.wide 0 []), .sel (.ldr 5) (.wide 0 []) (.ldr 3), .sel (.ldr 4) (.ldr 2) (.ldr 6)]
def source27196 : List (Row Arg) := [.pair .wadd (.ref 0) (.ref 1), .pair .gt (.ref 3) (.ref 2), .pair .lt (.ref 3) (.imm 0), .sel (.ref 5) (.imm 0) (.ref 3), .sel (.ref 4) (.ref 2) (.ref 6)]
def machineProc27196 : Proc Load := ⟨3, native27196, (.ldr 7), 80⟩
def vmProc27196 : Proc Arg := ⟨3, source27196, (.ref 7), 80⟩
theorem checked27196 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native27196 (.ldr 7) =
      (vm calls (.ref 7) source27196 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native27196 (.ldr 7)
    source27196 (.ref 7) rfl rfl
#print axioms checked27196

def native27336 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .sel (.ldr 1) (.wide 2 []) (.wide 1 [])]
def source27336 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .sel (.ref 1) (.imm 2) (.imm 1)]
def machineProc27336 : Proc Load := ⟨1, native27336, (.ldr 2), 32⟩
def vmProc27336 : Proc Arg := ⟨1, source27336, (.ref 2), 32⟩
theorem checked27336 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native27336 (.ldr 2) =
      (vm calls (.ref 2) source27336 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native27336 (.ldr 2)
    source27336 (.ref 2) rfl rfl
#print axioms checked27336

def native27408 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 15 []), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 48 []), .pair .bit_and (.ldr 4) (.wide 65535 []), .call 32004 [(.ldr 0)], .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 3) (.wide 1 []), .pair .eq (.ldr 5) (.ldr 6), .sel (.ldr 9) (.wide 1 []) (.wide 0 []), .sel (.ldr 8) (.ldr 10) (.wide 0 []), .sel (.ldr 7) (.ldr 11) (.wide 0 [])]
def source27408 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 15), .pair .bit_and (.ref 2) (.imm 1), .pair .ushr (.ref 0) (.imm 48), .pair .bit_and (.ref 4) (.imm 65535), .call 32004 [(.ref 0)], .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 3) (.imm 1), .pair .eq (.ref 5) (.ref 6), .sel (.ref 9) (.imm 1) (.imm 0), .sel (.ref 8) (.ref 10) (.imm 0), .sel (.ref 7) (.ref 11) (.imm 0)]
def machineProc27408 : Proc Load := ⟨2, native27408, (.ldr 12), 112⟩
def vmProc27408 : Proc Arg := ⟨2, source27408, (.ref 12), 112⟩
theorem checked27408 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native27408 (.ldr 12) =
      (vm calls (.ref 12) source27408 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native27408 (.ldr 12)
    source27408 (.ref 12) rfl rfl
#print axioms checked27408

def native27652 : List (Row Load) := [.pair .bit_and (.wide 0 []) (.wide 255 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 1 []) (.wide 255 []), .pair .shl (.ldr 1) (.wide 8 []), .pair .bit_or (.ldr 0) (.ldr 2), .pair .bit_and (.ldr 3) (.wide 65535 [⟨1, 61695⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 1 []) (.wide 15 []), .pair .shl (.ldr 5) (.wide 24 []), .pair .bit_or (.ldr 4) (.ldr 6), .pair .bit_and (.ldr 7) (.wide 65535 [⟨1, 4095⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 1 []) (.wide 15 []), .pair .shl (.ldr 9) (.wide 28 []), .pair .bit_or (.ldr 8) (.ldr 10), .pair .bit_and (.ldr 11) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65280⟩]), .pair .bit_and (.wide 4 []) (.wide 255 []), .pair .shl (.ldr 13) (.wide 48 []), .pair .bit_or (.ldr 12) (.ldr 14), .pair .bit_and (.ldr 15) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 65023⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 17) (.wide 57 []), .pair .bit_or (.ldr 16) (.ldr 18), .pair .bit_and (.ldr 19) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 61439⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 21) (.wide 60 []), .pair .bit_or (.ldr 20) (.ldr 22), .pair .bit_and (.ldr 23) (.wide 65535 [⟨1, 65535⟩, ⟨2, 65535⟩, ⟨3, 57343⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 25) (.wide 61 []), .pair .bit_or (.ldr 24) (.ldr 26)]
def source27652 : List (Row Arg) := [.pair .bit_and (.imm 0) (.imm 18446744073709486335), .pair .bit_and (.imm 1) (.imm 255), .pair .shl (.ref 1) (.imm 8), .pair .bit_or (.ref 0) (.ref 2), .pair .bit_and (.ref 3) (.imm 18446744073457893375), .pair .bit_and (.imm 1) (.imm 15), .pair .shl (.ref 5) (.imm 24), .pair .bit_or (.ref 4) (.ref 6), .pair .bit_and (.ref 7) (.imm 18446744069683019775), .pair .bit_and (.imm 1) (.imm 15), .pair .shl (.ref 9) (.imm 28), .pair .bit_or (.ref 8) (.ref 10), .pair .bit_and (.ref 11) (.imm 18374967954648334335), .pair .bit_and (.imm 4) (.imm 255), .pair .shl (.ref 13) (.imm 48), .pair .bit_or (.ref 12) (.ref 14), .pair .bit_and (.ref 15) (.imm 18302628885633695743), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 17) (.imm 57), .pair .bit_or (.ref 16) (.ref 18), .pair .bit_and (.ref 19) (.imm 17293822569102704639), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 21) (.imm 60), .pair .bit_or (.ref 20) (.ref 22), .pair .bit_and (.ref 23) (.imm 16140901064495857663), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 25) (.imm 61), .pair .bit_or (.ref 24) (.ref 26)]
def machineProc27652 : Proc Load := ⟨0, native27652, (.ldr 27), 240⟩
def vmProc27652 : Proc Arg := ⟨0, source27652, (.ref 27), 240⟩
theorem checked27652 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native27652 (.ldr 27) =
      (vm calls (.ref 27) source27652 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native27652 (.ldr 27)
    source27652 (.ref 27) rfl rfl
#print axioms checked27652

def native28208 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .sel (.ldr 1) (.wide 1 []) (.wide 0 [])]
def source28208 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .sel (.ref 1) (.imm 1) (.imm 0)]
def machineProc28208 : Proc Load := ⟨1, native28208, (.ldr 2), 32⟩
def vmProc28208 : Proc Arg := ⟨1, source28208, (.ref 2), 32⟩
theorem checked28208 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 32 native28208 (.ldr 2) =
      (vm calls (.ref 2) source28208 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 32 native28208 (.ldr 2)
    source28208 (.ref 2) rfl rfl
#print axioms checked28208

def native28280 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 0) (.wide 3 []), .pair .eq (.ldr 0) (.wide 4 []), .sel (.ldr 4) (.wide 3 [⟨1, 50176⟩]) (.wide 0 []), .sel (.ldr 3) (.wide 9 [⟨1, 33792⟩]) (.ldr 5), .sel (.ldr 2) (.wide 8 [⟨1, 33792⟩]) (.ldr 6), .sel (.ldr 1) (.wide 0 [⟨1, 33792⟩]) (.ldr 7)]
def source28280 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 0) (.imm 3), .pair .eq (.ref 0) (.imm 4), .sel (.ref 4) (.imm 3288334339) (.imm 0), .sel (.ref 3) (.imm 2214592521) (.ref 5), .sel (.ref 2) (.imm 2214592520) (.ref 6), .sel (.ref 1) (.imm 2214592512) (.ref 7)]
def machineProc28280 : Proc Load := ⟨1, native28280, (.ldr 8), 80⟩
def vmProc28280 : Proc Arg := ⟨1, source28280, (.ref 8), 80⟩
theorem checked28280 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native28280 (.ldr 8) =
      (vm calls (.ref 8) source28280 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native28280 (.ldr 8)
    source28280 (.ref 8) rfl rfl
#print axioms checked28280

def native28500 : List (Row Load) := [.pair .bit_or (.ldr 0) (.ldr 1), .pair .bit_or (.ldr 2) (.ldr 3), .pair .bit_or (.ldr 4) (.ldr 5), .pair .eq (.ldr 6) (.wide 0 []), .sel (.ldr 7) (.wide 1 []) (.wide 0 [])]
def source28500 : List (Row Arg) := [.pair .bit_or (.ref 0) (.ref 1), .pair .bit_or (.ref 2) (.ref 3), .pair .bit_or (.ref 4) (.ref 5), .pair .eq (.ref 6) (.imm 0), .sel (.ref 7) (.imm 1) (.imm 0)]
def machineProc28500 : Proc Load := ⟨4, native28500, (.ldr 8), 80⟩
def vmProc28500 : Proc Arg := ⟨4, source28500, (.ref 8), 80⟩
theorem checked28500 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native28500 (.ldr 8) =
      (vm calls (.ref 8) source28500 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native28500 (.ldr 8)
    source28500 (.ref 8) rfl rfl
#print axioms checked28500

def native28632 : List (Row Load) := [.pair .wadd (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 2) (.wide 65535 [])]
def source28632 : List (Row Arg) := [.pair .wadd (.ref 0) (.ref 1), .pair .bit_and (.ref 2) (.imm 65535)]
def machineProc28632 : Proc Load := ⟨2, native28632, (.ldr 3), 48⟩
def vmProc28632 : Proc Arg := ⟨2, source28632, (.ref 3), 48⟩
theorem checked28632 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native28632 (.ldr 3) =
      (vm calls (.ref 3) source28632 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native28632 (.ldr 3)
    source28632 (.ref 3) rfl rfl
#print axioms checked28632

def native28696 : List (Row Load) := [.call 27408 [(.ldr 0), (.ldr 1)], .call 27408 [(.ldr 2), (.ldr 3)], .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 6) (.wide 32767 []), .pair .ushr (.ldr 2) (.wide 0 []), .pair .bit_and (.ldr 8) (.wide 32767 []), .pair .wsub (.ldr 9) (.ldr 7), .pair .bit_and (.ldr 10) (.wide 32767 []), .pair .gt (.ldr 11) (.wide 0 []), .pair .lt (.ldr 11) (.wide 16384 []), .sel (.ldr 12) (.ldr 13) (.wide 0 []), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 5) (.wide 1 []), .sel (.ldr 14) (.wide 2 []) (.wide 1 []), .sel (.ldr 16) (.ldr 17) (.wide 1 []), .pair .eq (.ldr 5) (.wide 1 []), .sel (.ldr 19) (.wide 2 []) (.wide 0 []), .sel (.ldr 15) (.ldr 18) (.ldr 20)]
def source28696 : List (Row Arg) := [.call 27408 [(.ref 0), (.ref 1)], .call 27408 [(.ref 2), (.ref 3)], .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 6) (.imm 32767), .pair .ushr (.ref 2) (.imm 0), .pair .bit_and (.ref 8) (.imm 32767), .pair .wsub (.ref 9) (.ref 7), .pair .bit_and (.ref 10) (.imm 32767), .pair .gt (.ref 11) (.imm 0), .pair .lt (.ref 11) (.imm 16384), .sel (.ref 12) (.ref 13) (.imm 0), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 5) (.imm 1), .sel (.ref 14) (.imm 2) (.imm 1), .sel (.ref 16) (.ref 17) (.imm 1), .pair .eq (.ref 5) (.imm 1), .sel (.ref 19) (.imm 2) (.imm 0), .sel (.ref 15) (.ref 18) (.ref 20)]
def machineProc28696 : Proc Load := ⟨4, native28696, (.ldr 21), 192⟩
def vmProc28696 : Proc Arg := ⟨4, source28696, (.ref 21), 192⟩
theorem checked28696 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 192 native28696 (.ldr 21) =
      (vm calls (.ref 21) source28696 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 192 native28696 (.ldr 21)
    source28696 (.ref 21) rfl rfl
#print axioms checked28696

def native29092 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 31 []), .pair .shl (.ldr 2) (.ldr 3), .pair .wsub (.wide 32 []) (.ldr 3), .pair .bit_and (.ldr 5) (.wide 31 []), .pair .ushr (.ldr 2) (.ldr 6), .pair .bit_or (.ldr 4) (.ldr 7), .pair .bit_and (.ldr 8) (.wide 65535 [⟨1, 65535⟩])]
def source29092 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 31), .pair .shl (.ref 2) (.ref 3), .pair .wsub (.imm 32) (.ref 3), .pair .bit_and (.ref 5) (.imm 31), .pair .ushr (.ref 2) (.ref 6), .pair .bit_or (.ref 4) (.ref 7), .pair .bit_and (.ref 8) (.imm 4294967295)]
def machineProc29092 : Proc Load := ⟨2, native29092, (.ldr 9), 96⟩
def vmProc29092 : Proc Arg := ⟨2, source29092, (.ref 9), 96⟩
theorem checked29092 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native29092 (.ldr 9) =
      (vm calls (.ref 9) source29092 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native29092 (.ldr 9)
    source29092 (.ref 9) rfl rfl
#print axioms checked29092

def native29260 : List (Row Load) := [.pair .ge (.ldr 1) (.wide 0 []), .pair .le (.ldr 1) (.wide 7 []), .sel (.ldr 3) (.ldr 4) (.wide 0 []), .pair .ushr (.ldr 0) (.ldr 1), .pair .bit_and (.ldr 6) (.wide 1 []), .pair .eq (.ldr 7) (.wide 1 []), .sel (.ldr 5) (.ldr 8) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 10) (.wide 200 []) (.wide 500 []), .sel (.ldr 9) (.ldr 11) (.wide 404 [])]
def source29260 : List (Row Arg) := [.pair .ge (.ref 1) (.imm 0), .pair .le (.ref 1) (.imm 7), .sel (.ref 3) (.ref 4) (.imm 0), .pair .ushr (.ref 0) (.ref 1), .pair .bit_and (.ref 6) (.imm 1), .pair .eq (.ref 7) (.imm 1), .sel (.ref 5) (.ref 8) (.imm 0), .pair .eq (.ref 2) (.imm 1), .sel (.ref 10) (.imm 200) (.imm 500), .sel (.ref 9) (.ref 11) (.imm 404)]
def machineProc29260 : Proc Load := ⟨3, native29260, (.ldr 12), 112⟩
def vmProc29260 : Proc Arg := ⟨3, source29260, (.ref 12), 112⟩
theorem checked29260 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native29260 (.ldr 12) =
      (vm calls (.ref 12) source29260 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native29260 (.ldr 12)
    source29260 (.ref 12) rfl rfl
#print axioms checked29260

def native29504 : List (Row Load) := [.call 18200 [(.ldr 0), (.ldr 1)], .call 18200 [(.ldr 3), (.ldr 2)]]
def source29504 : List (Row Arg) := [.call 18200 [(.ref 0), (.ref 1)], .call 18200 [(.ref 3), (.ref 2)]]
def machineProc29504 : Proc Load := ⟨3, native29504, (.ldr 4), 48⟩
def vmProc29504 : Proc Arg := ⟨3, source29504, (.ref 4), 48⟩
theorem checked29504 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native29504 (.ldr 4) =
      (vm calls (.ref 4) source29504 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native29504 (.ldr 4)
    source29504 (.ref 4) rfl rfl
#print axioms checked29504

def native29580 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 5) (.wide 1 []), .pair .bit_or (.ldr 1) (.ldr 2), .pair .eq (.ldr 4) (.wide 1 []), .pair .eq (.ldr 6) (.wide 1 []), .pair .eq (.ldr 7) (.wide 0 []), .pair .gt (.ldr 3) (.wide 0 []), .sel (.ldr 11) (.wide 1 []) (.wide 0 []), .sel (.ldr 10) (.ldr 12) (.wide 0 []), .sel (.ldr 9) (.ldr 13) (.wide 0 []), .sel (.ldr 8) (.ldr 14) (.wide 0 [])]
def source29580 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 1), .pair .ushr (.ref 0) (.imm 1), .pair .bit_and (.ref 5) (.imm 1), .pair .bit_or (.ref 1) (.ref 2), .pair .eq (.ref 4) (.imm 1), .pair .eq (.ref 6) (.imm 1), .pair .eq (.ref 7) (.imm 0), .pair .gt (.ref 3) (.imm 0), .sel (.ref 11) (.imm 1) (.imm 0), .sel (.ref 10) (.ref 12) (.imm 0), .sel (.ref 9) (.ref 13) (.imm 0), .sel (.ref 8) (.ref 14) (.imm 0)]
def machineProc29580 : Proc Load := ⟨4, native29580, (.ldr 15), 144⟩
def vmProc29580 : Proc Arg := ⟨4, source29580, (.ref 15), 144⟩
theorem checked29580 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native29580 (.ldr 15) =
      (vm calls (.ref 15) source29580 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native29580 (.ldr 15)
    source29580 (.ref 15) rfl rfl
#print axioms checked29580

def native29860 : List (Row Load) := [.pair .wadd (.ldr 0) (.wide 1 []), .pair .le (.ldr 3) (.ldr 1), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 5) (.wide 2 []) (.wide 3 []), .sel (.ldr 4) (.wide 1 []) (.ldr 6)]
def source29860 : List (Row Arg) := [.pair .wadd (.ref 0) (.imm 1), .pair .le (.ref 3) (.ref 1), .pair .eq (.ref 2) (.imm 1), .sel (.ref 5) (.imm 2) (.imm 3), .sel (.ref 4) (.imm 1) (.ref 6)]
def machineProc29860 : Proc Load := ⟨3, native29860, (.ldr 7), 80⟩
def vmProc29860 : Proc Arg := ⟨3, source29860, (.ref 7), 80⟩
theorem checked29860 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native29860 (.ldr 7) =
      (vm calls (.ref 7) source29860 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native29860 (.ldr 7)
    source29860 (.ref 7) rfl rfl
#print axioms checked29860

def native30000 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 56 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .ushr (.ldr 0) (.wide 40 []), .pair .bit_and (.ldr 6) (.wide 65535 []), .pair .bit_xor (.ldr 1) (.ldr 2), .pair .eq (.ldr 5) (.wide 1 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .eq (.ldr 7) (.ldr 10), .pair .eq (.ldr 8) (.wide 0 []), .sel (.ldr 12) (.wide 1 []) (.wide 0 []), .sel (.ldr 11) (.ldr 13) (.wide 0 []), .sel (.ldr 9) (.ldr 14) (.wide 0 [])]
def source30000 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 56), .pair .bit_and (.ref 4) (.imm 1), .pair .ushr (.ref 0) (.imm 40), .pair .bit_and (.ref 6) (.imm 65535), .pair .bit_xor (.ref 1) (.ref 2), .pair .eq (.ref 5) (.imm 1), .pair .bit_and (.ref 3) (.imm 65535), .pair .eq (.ref 7) (.ref 10), .pair .eq (.ref 8) (.imm 0), .sel (.ref 12) (.imm 1) (.imm 0), .sel (.ref 11) (.ref 13) (.imm 0), .sel (.ref 9) (.ref 14) (.imm 0)]
def machineProc30000 : Proc Load := ⟨4, native30000, (.ldr 15), 144⟩
def vmProc30000 : Proc Arg := ⟨4, source30000, (.ref 15), 144⟩
theorem checked30000 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native30000 (.ldr 15) =
      (vm calls (.ref 15) source30000 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native30000 (.ldr 15)
    source30000 (.ref 15) rfl rfl
#print axioms checked30000

def native30268 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 3) (.wide 1 []) (.wide 0 []), .sel (.ldr 2) (.ldr 4) (.wide 0 [])]
def source30268 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 1) (.imm 1), .sel (.ref 3) (.imm 1) (.imm 0), .sel (.ref 2) (.ref 4) (.imm 0)]
def machineProc30268 : Proc Load := ⟨2, native30268, (.ldr 5), 64⟩
def vmProc30268 : Proc Arg := ⟨2, source30268, (.ref 5), 64⟩
theorem checked30268 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native30268 (.ldr 5) =
      (vm calls (.ref 5) source30268 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native30268 (.ldr 5)
    source30268 (.ref 5) rfl rfl
#print axioms checked30268

def native30388 : List (Row Load) := [.pair .lt (.ldr 0) (.wide 1 []), .pair .gt (.ldr 0) (.wide 6 []), .sel (.ldr 2) (.wide 0 []) (.ldr 0), .sel (.ldr 1) (.wide 0 []) (.ldr 3)]
def source30388 : List (Row Arg) := [.pair .lt (.ref 0) (.imm 1), .pair .gt (.ref 0) (.imm 6), .sel (.ref 2) (.imm 0) (.ref 0), .sel (.ref 1) (.imm 0) (.ref 3)]
def machineProc30388 : Proc Load := ⟨1, native30388, (.ldr 4), 48⟩
def vmProc30388 : Proc Arg := ⟨1, source30388, (.ref 4), 48⟩
theorem checked30388 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native30388 (.ldr 4) =
      (vm calls (.ref 4) source30388 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native30388 (.ldr 4)
    source30388 (.ref 4) rfl rfl
#print axioms checked30388

def native30504 : List (Row Load) := [.pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 4) (.wide 16 []) (.wide 0 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 6) (.wide 32 []) (.wide 0 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 8) (.wide 128 []) (.wide 0 []), .pair .bit_or (.wide 15 []) (.ldr 5), .pair .bit_or (.ldr 7) (.ldr 9), .pair .bit_or (.ldr 10) (.ldr 11), .pair .eq (.ldr 0) (.wide 200 []), .pair .bit_or (.ldr 12) (.wide 64 []), .pair .eq (.ldr 0) (.wide 201 []), .pair .bit_or (.ldr 12) (.wide 96 []), .pair .eq (.ldr 0) (.wide 204 []), .pair .bit_or (.ldr 12) (.wide 96 []), .pair .eq (.ldr 0) (.wide 301 []), .pair .eq (.ldr 0) (.wide 304 []), .pair .bit_or (.ldr 12) (.wide 96 []), .sel (.ldr 20) (.ldr 12) (.ldr 21), .sel (.ldr 19) (.ldr 12) (.ldr 22), .sel (.ldr 17) (.ldr 18) (.ldr 23), .sel (.ldr 15) (.ldr 16) (.ldr 24), .sel (.ldr 13) (.ldr 14) (.ldr 25)]
def source30504 : List (Row Arg) := [.pair .eq (.ref 1) (.imm 1), .sel (.ref 4) (.imm 16) (.imm 0), .pair .eq (.ref 2) (.imm 1), .sel (.ref 6) (.imm 32) (.imm 0), .pair .eq (.ref 3) (.imm 1), .sel (.ref 8) (.imm 128) (.imm 0), .pair .bit_or (.imm 15) (.ref 5), .pair .bit_or (.ref 7) (.ref 9), .pair .bit_or (.ref 10) (.ref 11), .pair .eq (.ref 0) (.imm 200), .pair .bit_or (.ref 12) (.imm 64), .pair .eq (.ref 0) (.imm 201), .pair .bit_or (.ref 12) (.imm 96), .pair .eq (.ref 0) (.imm 204), .pair .bit_or (.ref 12) (.imm 96), .pair .eq (.ref 0) (.imm 301), .pair .eq (.ref 0) (.imm 304), .pair .bit_or (.ref 12) (.imm 96), .sel (.ref 20) (.ref 12) (.ref 21), .sel (.ref 19) (.ref 12) (.ref 22), .sel (.ref 17) (.ref 18) (.ref 23), .sel (.ref 15) (.ref 16) (.ref 24), .sel (.ref 13) (.ref 14) (.ref 25)]
def machineProc30504 : Proc Load := ⟨4, native30504, (.ldr 26), 224⟩
def vmProc30504 : Proc Arg := ⟨4, source30504, (.ref 26), 224⟩
theorem checked30504 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native30504 (.ldr 26) =
      (vm calls (.ref 26) source30504 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native30504 (.ldr 26)
    source30504 (.ref 26) rfl rfl
#print axioms checked30504

def native31008 : List (Row Load) := [.pair .wadd (.ldr 0) (.wide 1 []), .pair .bit_and (.ldr 1) (.wide 65535 [⟨1, 65535⟩]), .pair .eq (.ldr 2) (.wide 0 []), .sel (.ldr 3) (.wide 1 []) (.ldr 2)]
def source31008 : List (Row Arg) := [.pair .wadd (.ref 0) (.imm 1), .pair .bit_and (.ref 1) (.imm 4294967295), .pair .eq (.ref 2) (.imm 0), .sel (.ref 3) (.imm 1) (.ref 2)]
def machineProc31008 : Proc Load := ⟨1, native31008, (.ldr 4), 48⟩
def vmProc31008 : Proc Arg := ⟨1, source31008, (.ref 4), 48⟩
theorem checked31008 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 48 native31008 (.ldr 4) =
      (vm calls (.ref 4) source31008 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 48 native31008 (.ldr 4)
    source31008 (.ref 4) rfl rfl
#print axioms checked31008

def native31116 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_and (.ldr 1) (.wide 31 []), .pair .ushr (.ldr 2) (.ldr 3), .pair .wsub (.wide 32 []) (.ldr 3), .pair .bit_and (.ldr 5) (.wide 31 []), .pair .shl (.ldr 2) (.ldr 6), .pair .bit_or (.ldr 4) (.ldr 7), .pair .bit_and (.ldr 8) (.wide 65535 [⟨1, 65535⟩])]
def source31116 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 4294967295), .pair .bit_and (.ref 1) (.imm 31), .pair .ushr (.ref 2) (.ref 3), .pair .wsub (.imm 32) (.ref 3), .pair .bit_and (.ref 5) (.imm 31), .pair .shl (.ref 2) (.ref 6), .pair .bit_or (.ref 4) (.ref 7), .pair .bit_and (.ref 8) (.imm 4294967295)]
def machineProc31116 : Proc Load := ⟨2, native31116, (.ldr 9), 96⟩
def vmProc31116 : Proc Arg := ⟨2, source31116, (.ref 9), 96⟩
theorem checked31116 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 96 native31116 (.ldr 9) =
      (vm calls (.ref 9) source31116 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 96 native31116 (.ldr 9)
    source31116 (.ref 9) rfl rfl
#print axioms checked31116

def native31284 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65280⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 5) (.wide 255 []), .pair .shl (.ldr 7) (.wide 16 []), .pair .bit_or (.ldr 6) (.ldr 8), .pair .bit_and (.ldr 2) (.wide 1 []), .pair .bit_and (.ldr 9) (.wide 65535 [⟨1, 65279⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 10) (.wide 1 []), .pair .shl (.ldr 12) (.wide 24 []), .pair .bit_or (.ldr 11) (.ldr 13), .pair .bit_and (.ldr 3) (.wide 255 []), .pair .bit_and (.ldr 14) (.wide 65535 [⟨1, 511⟩, ⟨2, 65534⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 15) (.wide 255 []), .pair .shl (.ldr 17) (.wide 25 []), .pair .bit_or (.ldr 16) (.ldr 18)]
def source31284 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .bit_and (.ref 1) (.imm 255), .pair .bit_and (.ref 4) (.imm 18446744073692839935), .pair .bit_and (.ref 5) (.imm 255), .pair .shl (.ref 7) (.imm 16), .pair .bit_or (.ref 6) (.ref 8), .pair .bit_and (.ref 2) (.imm 1), .pair .bit_and (.ref 9) (.imm 18446744073692774399), .pair .bit_and (.ref 10) (.imm 1), .pair .shl (.ref 12) (.imm 24), .pair .bit_or (.ref 11) (.ref 13), .pair .bit_and (.ref 3) (.imm 255), .pair .bit_and (.ref 14) (.imm 18446744065153171455), .pair .bit_and (.ref 15) (.imm 255), .pair .shl (.ref 17) (.imm 25), .pair .bit_or (.ref 16) (.ref 18)]
def machineProc31284 : Proc Load := ⟨4, native31284, (.ldr 19), 176⟩
def vmProc31284 : Proc Arg := ⟨4, source31284, (.ref 19), 176⟩
theorem checked31284 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 176 native31284 (.ldr 19) =
      (vm calls (.ref 19) source31284 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 176 native31284 (.ldr 19)
    source31284 (.ref 19) rfl rfl
#print axioms checked31284

def native31616 : List (Row Load) := [.pair .eq (.ldr 0) (.wide 64 []), .pair .eq (.ldr 0) (.wide 21 []), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 4) (.ldr 5) (.wide 0 []), .pair .eq (.ldr 2) (.wide 30 []), .pair .eq (.ldr 2) (.wide 27 []), .sel (.ldr 7) (.wide 1 []) (.ldr 8), .pair .eq (.ldr 2) (.wide 36 []), .pair .eq (.ldr 2) (.wide 37 []), .sel (.ldr 11) (.wide 5 []) (.wide 6 []), .sel (.ldr 10) (.wide 4 []) (.ldr 12), .sel (.ldr 9) (.wide 3 []) (.ldr 13), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 15) (.wide 2 []) (.wide 7 []), .sel (.ldr 6) (.wide 1 []) (.ldr 16), .sel (.ldr 3) (.ldr 14) (.ldr 17)]
def source31616 : List (Row Arg) := [.pair .eq (.ref 0) (.imm 64), .pair .eq (.ref 0) (.imm 21), .pair .eq (.ref 1) (.imm 1), .sel (.ref 4) (.ref 5) (.imm 0), .pair .eq (.ref 2) (.imm 30), .pair .eq (.ref 2) (.imm 27), .sel (.ref 7) (.imm 1) (.ref 8), .pair .eq (.ref 2) (.imm 36), .pair .eq (.ref 2) (.imm 37), .sel (.ref 11) (.imm 5) (.imm 6), .sel (.ref 10) (.imm 4) (.ref 12), .sel (.ref 9) (.imm 3) (.ref 13), .pair .eq (.ref 1) (.imm 1), .sel (.ref 15) (.imm 2) (.imm 7), .sel (.ref 6) (.imm 1) (.ref 16), .sel (.ref 3) (.ref 14) (.ref 17)]
def machineProc31616 : Proc Load := ⟨3, native31616, (.ldr 18), 160⟩
def vmProc31616 : Proc Arg := ⟨3, source31616, (.ref 18), 160⟩
theorem checked31616 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native31616 (.ldr 18) =
      (vm calls (.ref 18) source31616 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native31616 (.ldr 18)
    source31616 (.ref 18) rfl rfl
#print axioms checked31616

def native32004 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 1) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 5) (.wide 65535 []), .pair .wadd (.ldr 2) (.wide 40503 []), .pair .shl (.ldr 4) (.wide 1 []), .pair .shl (.ldr 6) (.wide 3 []), .pair .bit_xor (.ldr 8) (.ldr 9), .pair .bit_xor (.ldr 7) (.ldr 10), .pair .wmul (.ldr 11) (.wide 62557 [⟨1, 1126⟩]), .pair .ushr (.ldr 12) (.wide 16 []), .pair .bit_xor (.ldr 12) (.ldr 13), .pair .ushr (.ldr 14) (.wide 0 []), .pair .bit_and (.ldr 15) (.wide 65535 [])]
def source32004 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 1) (.imm 65535), .pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 3) (.imm 65535), .pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 5) (.imm 65535), .pair .wadd (.ref 2) (.imm 40503), .pair .shl (.ref 4) (.imm 1), .pair .shl (.ref 6) (.imm 3), .pair .bit_xor (.ref 8) (.ref 9), .pair .bit_xor (.ref 7) (.ref 10), .pair .wmul (.ref 11) (.imm 73856093), .pair .ushr (.ref 12) (.imm 16), .pair .bit_xor (.ref 12) (.ref 13), .pair .ushr (.ref 14) (.imm 0), .pair .bit_and (.ref 15) (.imm 65535)]
def machineProc32004 : Proc Load := ⟨1, native32004, (.ldr 16), 144⟩
def vmProc32004 : Proc Arg := ⟨1, source32004, (.ref 16), 144⟩
theorem checked32004 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native32004 (.ldr 16) =
      (vm calls (.ref 16) source32004 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native32004 (.ldr 16)
    source32004 (.ref 16) rfl rfl
#print axioms checked32004

def native32292 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 16 []), .pair .bit_and (.ldr 2) (.wide 15 []), .pair .ushr (.ldr 0) (.wide 20 []), .pair .bit_and (.ldr 4) (.wide 1 []), .pair .gt (.ldr 3) (.wide 0 []), .pair .wsub (.ldr 3) (.wide 1 []), .sel (.ldr 6) (.ldr 7) (.wide 0 []), .pair .eq (.ldr 5) (.wide 1 []), .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65520⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.ldr 8) (.wide 15 []), .pair .shl (.ldr 11) (.wide 16 []), .pair .bit_or (.ldr 10) (.ldr 12), .sel (.ldr 9) (.ldr 0) (.ldr 13), .pair .bit_and (.ldr 0) (.wide 65535 [⟨1, 65519⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 1 []) (.wide 1 []), .pair .shl (.ldr 16) (.wide 20 []), .pair .bit_or (.ldr 15) (.ldr 17), .pair .bit_and (.ldr 18) (.wide 65535 [⟨1, 65520⟩, ⟨2, 65535⟩, ⟨3, 65535⟩]), .pair .bit_and (.wide 0 []) (.wide 15 []), .pair .shl (.ldr 20) (.wide 16 []), .pair .bit_or (.ldr 19) (.ldr 21), .pair .eq (.ldr 1) (.wide 1 []), .sel (.ldr 23) (.ldr 22) (.ldr 14)]
def source32292 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 16), .pair .bit_and (.ref 2) (.imm 15), .pair .ushr (.ref 0) (.imm 20), .pair .bit_and (.ref 4) (.imm 1), .pair .gt (.ref 3) (.imm 0), .pair .wsub (.ref 3) (.imm 1), .sel (.ref 6) (.ref 7) (.imm 0), .pair .eq (.ref 5) (.imm 1), .pair .bit_and (.ref 0) (.imm 18446744073708568575), .pair .bit_and (.ref 8) (.imm 15), .pair .shl (.ref 11) (.imm 16), .pair .bit_or (.ref 10) (.ref 12), .sel (.ref 9) (.ref 0) (.ref 13), .pair .bit_and (.ref 0) (.imm 18446744073708503039), .pair .bit_and (.imm 1) (.imm 1), .pair .shl (.ref 16) (.imm 20), .pair .bit_or (.ref 15) (.ref 17), .pair .bit_and (.ref 18) (.imm 18446744073708568575), .pair .bit_and (.imm 0) (.imm 15), .pair .shl (.ref 20) (.imm 16), .pair .bit_or (.ref 19) (.ref 21), .pair .eq (.ref 1) (.imm 1), .sel (.ref 23) (.ref 22) (.ref 14)]
def machineProc32292 : Proc Load := ⟨2, native32292, (.ldr 24), 208⟩
def vmProc32292 : Proc Arg := ⟨2, source32292, (.ref 24), 208⟩
theorem checked32292 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 208 native32292 (.ldr 24) =
      (vm calls (.ref 24) source32292 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 208 native32292 (.ldr 24)
    source32292 (.ref 24) rfl rfl
#print axioms checked32292

def native32764 : List (Row Load) := [.call 30504 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 3)], .call 30504 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 3)], .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 1) (.wide 2 []), .sel (.ldr 7) (.wide 1 []) (.wide 0 []), .sel (.ldr 6) (.wide 1 []) (.ldr 8), .pair .eq (.ldr 0) (.wide 4 []), .pair .eq (.ldr 0) (.wide 5 []), .sel (.ldr 11) (.wide 17 []) (.wide 18 []), .sel (.ldr 10) (.wide 16 []) (.ldr 12), .pair .eq (.ldr 0) (.wide 2 []), .pair .eq (.ldr 9) (.wide 1 []), .call 31284 [(.wide 200 []), (.wide 12 []), (.ldr 2), (.ldr 4)], .call 31284 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 15) (.ldr 16) (.ldr 17), .pair .eq (.ldr 0) (.wide 3 []), .call 36176 [(.ldr 1), (.ldr 2), (.ldr 3)], .pair .ge (.ldr 0) (.wide 4 []), .pair .le (.ldr 0) (.wide 6 []), .sel (.ldr 21) (.ldr 22) (.wide 0 []), .pair .eq (.ldr 1) (.wide 3 []), .call 31284 [(.wide 200 []), (.ldr 13), (.wide 1 []), (.ldr 4)], .call 31284 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 5)], .sel (.ldr 24) (.ldr 25) (.ldr 26), .call 856 [(.ldr 0), (.ldr 1), (.ldr 3)], .sel (.ldr 23) (.ldr 27) (.ldr 28), .sel (.ldr 19) (.ldr 20) (.ldr 29), .sel (.ldr 14) (.ldr 18) (.ldr 30)]
def source32764 : List (Row Arg) := [.call 30504 [(.imm 200), (.imm 1), (.imm 1), (.ref 3)], .call 30504 [(.imm 405), (.imm 1), (.imm 1), (.ref 3)], .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 1) (.imm 2), .sel (.ref 7) (.imm 1) (.imm 0), .sel (.ref 6) (.imm 1) (.ref 8), .pair .eq (.ref 0) (.imm 4), .pair .eq (.ref 0) (.imm 5), .sel (.ref 11) (.imm 17) (.imm 18), .sel (.ref 10) (.imm 16) (.ref 12), .pair .eq (.ref 0) (.imm 2), .pair .eq (.ref 9) (.imm 1), .call 31284 [(.imm 200), (.imm 12), (.ref 2), (.ref 4)], .call 31284 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 15) (.ref 16) (.ref 17), .pair .eq (.ref 0) (.imm 3), .call 36176 [(.ref 1), (.ref 2), (.ref 3)], .pair .ge (.ref 0) (.imm 4), .pair .le (.ref 0) (.imm 6), .sel (.ref 21) (.ref 22) (.imm 0), .pair .eq (.ref 1) (.imm 3), .call 31284 [(.imm 200), (.ref 13), (.imm 1), (.ref 4)], .call 31284 [(.imm 405), (.imm 30), (.imm 1), (.ref 5)], .sel (.ref 24) (.ref 25) (.ref 26), .call 856 [(.ref 0), (.ref 1), (.ref 3)], .sel (.ref 23) (.ref 27) (.ref 28), .sel (.ref 19) (.ref 20) (.ref 29), .sel (.ref 14) (.ref 18) (.ref 30)]
def machineProc32764 : Proc Load := ⟨4, native32764, (.ldr 31), 272⟩
def vmProc32764 : Proc Arg := ⟨4, source32764, (.ref 31), 272⟩
theorem checked32764 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 272 native32764 (.ldr 31) =
      (vm calls (.ref 31) source32764 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 272 native32764 (.ldr 31)
    source32764 (.ref 31) rfl rfl
#print axioms checked32764

def native33460 : List (Row Load) := [.pair .ge (.ldr 1) (.wide 1 []), .pair .le (.ldr 1) (.wide 6 []), .sel (.ldr 4) (.ldr 5) (.wide 0 []), .pair .ge (.ldr 3) (.wide 0 []), .pair .le (.ldr 3) (.wide 16384 []), .sel (.ldr 7) (.ldr 8) (.wide 0 []), .pair .eq (.ldr 0) (.wide 0 []), .pair .eq (.ldr 1) (.wide 1 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 12) (.wide 200 []) (.wide 401 []), .sel (.ldr 11) (.wide 200 []) (.ldr 13), .sel (.ldr 9) (.ldr 14) (.wide 413 []), .sel (.ldr 6) (.ldr 15) (.wide 400 []), .sel (.ldr 10) (.wide 400 []) (.ldr 16)]
def source33460 : List (Row Arg) := [.pair .ge (.ref 1) (.imm 1), .pair .le (.ref 1) (.imm 6), .sel (.ref 4) (.ref 5) (.imm 0), .pair .ge (.ref 3) (.imm 0), .pair .le (.ref 3) (.imm 16384), .sel (.ref 7) (.ref 8) (.imm 0), .pair .eq (.ref 0) (.imm 0), .pair .eq (.ref 1) (.imm 1), .pair .eq (.ref 2) (.imm 1), .sel (.ref 12) (.imm 200) (.imm 401), .sel (.ref 11) (.imm 200) (.ref 13), .sel (.ref 9) (.ref 14) (.imm 413), .sel (.ref 6) (.ref 15) (.imm 400), .sel (.ref 10) (.imm 400) (.ref 16)]
def machineProc33460 : Proc Load := ⟨4, native33460, (.ldr 17), 160⟩
def vmProc33460 : Proc Arg := ⟨4, source33460, (.ref 17), 160⟩
theorem checked33460 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native33460 (.ldr 17) =
      (vm calls (.ref 17) source33460 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native33460 (.ldr 17)
    source33460 (.ref 17) rfl rfl
#print axioms checked33460

def native33808 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 32 []), .pair .bit_and (.ldr 6) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 8) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 3) (.ldr 5), .pair .bit_and (.ldr 10) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 9) (.ldr 11), .call 29092 [(.ldr 12), (.wide 16 [])], .pair .wadd (.ldr 7) (.ldr 13), .pair .bit_and (.ldr 14) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 5) (.ldr 15), .call 29092 [(.ldr 16), (.wide 12 [])], .pair .wadd (.ldr 11) (.ldr 17), .pair .bit_and (.ldr 18) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 13) (.ldr 19), .call 29092 [(.ldr 20), (.wide 8 [])], .pair .wadd (.ldr 15) (.ldr 21), .pair .bit_and (.ldr 22) (.wide 65535 [⟨1, 65535⟩]), .pair .shl (.ldr 23) (.wide 32 []), .pair .bit_or (.ldr 24) (.ldr 21)]
def source33808 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 32), .pair .bit_and (.ref 6) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 8) (.imm 4294967295), .pair .wadd (.ref 3) (.ref 5), .pair .bit_and (.ref 10) (.imm 4294967295), .pair .bit_xor (.ref 9) (.ref 11), .call 29092 [(.ref 12), (.imm 16)], .pair .wadd (.ref 7) (.ref 13), .pair .bit_and (.ref 14) (.imm 4294967295), .pair .bit_xor (.ref 5) (.ref 15), .call 29092 [(.ref 16), (.imm 12)], .pair .wadd (.ref 11) (.ref 17), .pair .bit_and (.ref 18) (.imm 4294967295), .pair .bit_xor (.ref 13) (.ref 19), .call 29092 [(.ref 20), (.imm 8)], .pair .wadd (.ref 15) (.ref 21), .pair .bit_and (.ref 22) (.imm 4294967295), .pair .shl (.ref 23) (.imm 32), .pair .bit_or (.ref 24) (.ref 21)]
def machineProc33808 : Proc Load := ⟨2, native33808, (.ldr 25), 224⟩
def vmProc33808 : Proc Arg := ⟨2, source33808, (.ref 25), 224⟩
theorem checked33808 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 224 native33808 (.ldr 25) =
      (vm calls (.ref 25) source33808 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 224 native33808 (.ldr 25)
    source33808 (.ref 25) rfl rfl
#print axioms checked33808

def native34268 : List (Row Load) := [.pair .le (.ldr 0) (.wide 7 []), .pair .le (.ldr 0) (.wide 9 []), .pair .eq (.ldr 0) (.wide 10 []), .pair .le (.ldr 0) (.wide 12 []), .pair .eq (.ldr 0) (.wide 13 []), .pair .eq (.ldr 0) (.wide 14 []), .pair .eq (.ldr 0) (.wide 15 []), .pair .eq (.ldr 0) (.wide 16 []), .pair .eq (.ldr 0) (.wide 17 []), .pair .eq (.ldr 0) (.wide 18 []), .pair .eq (.ldr 0) (.wide 19 []), .pair .eq (.ldr 0) (.wide 20 []), .pair .eq (.ldr 0) (.wide 23 []), .pair .eq (.ldr 0) (.wide 24 []), .pair .eq (.ldr 0) (.wide 26 []), .sel (.ldr 15) (.wide 66 []) (.wide 1 []), .sel (.ldr 14) (.wide 2 []) (.ldr 16), .sel (.ldr 13) (.wide 4 []) (.ldr 17), .sel (.ldr 12) (.wide 128 []) (.ldr 18), .sel (.ldr 11) (.wide 1 []) (.ldr 19), .sel (.ldr 10) (.wide 64 []) (.ldr 20), .sel (.ldr 9) (.wide 4 []) (.ldr 21), .sel (.ldr 8) (.wide 2 []) (.ldr 22), .sel (.ldr 7) (.wide 1 []) (.ldr 23), .sel (.ldr 6) (.wide 72 []) (.ldr 24), .sel (.ldr 5) (.wide 8 []) (.ldr 25), .sel (.ldr 4) (.wide 8 []) (.ldr 26), .sel (.ldr 3) (.wide 64 []) (.ldr 27), .sel (.ldr 2) (.wide 2 []) (.ldr 28), .sel (.ldr 1) (.wide 1 []) (.ldr 29)]
def source34268 : List (Row Arg) := [.pair .le (.ref 0) (.imm 7), .pair .le (.ref 0) (.imm 9), .pair .eq (.ref 0) (.imm 10), .pair .le (.ref 0) (.imm 12), .pair .eq (.ref 0) (.imm 13), .pair .eq (.ref 0) (.imm 14), .pair .eq (.ref 0) (.imm 15), .pair .eq (.ref 0) (.imm 16), .pair .eq (.ref 0) (.imm 17), .pair .eq (.ref 0) (.imm 18), .pair .eq (.ref 0) (.imm 19), .pair .eq (.ref 0) (.imm 20), .pair .eq (.ref 0) (.imm 23), .pair .eq (.ref 0) (.imm 24), .pair .eq (.ref 0) (.imm 26), .sel (.ref 15) (.imm 66) (.imm 1), .sel (.ref 14) (.imm 2) (.ref 16), .sel (.ref 13) (.imm 4) (.ref 17), .sel (.ref 12) (.imm 128) (.ref 18), .sel (.ref 11) (.imm 1) (.ref 19), .sel (.ref 10) (.imm 64) (.ref 20), .sel (.ref 9) (.imm 4) (.ref 21), .sel (.ref 8) (.imm 2) (.ref 22), .sel (.ref 7) (.imm 1) (.ref 23), .sel (.ref 6) (.imm 72) (.ref 24), .sel (.ref 5) (.imm 8) (.ref 25), .sel (.ref 4) (.imm 8) (.ref 26), .sel (.ref 3) (.imm 64) (.ref 27), .sel (.ref 2) (.imm 2) (.ref 28), .sel (.ref 1) (.imm 1) (.ref 29)]
def machineProc34268 : Proc Load := ⟨1, native34268, (.ldr 30), 256⟩
def vmProc34268 : Proc Arg := ⟨1, source34268, (.ref 30), 256⟩
theorem checked34268 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 256 native34268 (.ldr 30) =
      (vm calls (.ref 30) source34268 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 256 native34268 (.ldr 30)
    source34268 (.ref 30) rfl rfl
#print axioms checked34268

def native34956 : List (Row Load) := [.pair .eq (.ldr 2) (.wide 6 []), .pair .eq (.ldr 2) (.wide 17 []), .pair .eq (.ldr 2) (.wide 58 []), .sel (.ldr 6) (.wide 58 []) (.wide 0 []), .sel (.ldr 5) (.wide 17 []) (.ldr 7), .sel (.ldr 4) (.wide 6 []) (.ldr 8), .pair .eq (.ldr 0) (.wide 6 []), .pair .le (.ldr 1) (.wide 65535 []), .pair .eq (.ldr 3) (.wide 1 []), .sel (.ldr 12) (.ldr 9) (.wide 0 []), .sel (.ldr 11) (.ldr 13) (.wide 0 []), .sel (.ldr 10) (.ldr 14) (.wide 0 [])]
def source34956 : List (Row Arg) := [.pair .eq (.ref 2) (.imm 6), .pair .eq (.ref 2) (.imm 17), .pair .eq (.ref 2) (.imm 58), .sel (.ref 6) (.imm 58) (.imm 0), .sel (.ref 5) (.imm 17) (.ref 7), .sel (.ref 4) (.imm 6) (.ref 8), .pair .eq (.ref 0) (.imm 6), .pair .le (.ref 1) (.imm 65535), .pair .eq (.ref 3) (.imm 1), .sel (.ref 12) (.ref 9) (.imm 0), .sel (.ref 11) (.ref 13) (.imm 0), .sel (.ref 10) (.ref 14) (.imm 0)]
def machineProc34956 : Proc Load := ⟨4, native34956, (.ldr 15), 144⟩
def vmProc34956 : Proc Arg := ⟨4, source34956, (.ref 15), 144⟩
theorem checked34956 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 144 native34956 (.ldr 15) =
      (vm calls (.ref 15) source34956 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 144 native34956 (.ldr 15)
    source34956 (.ref 15) rfl rfl
#print axioms checked34956

def native35260 : List (Row Load) := [.pair .bit_and (.ldr 1) (.wide 65535 []), .pair .ushr (.ldr 1) (.wide 16 []), .pair .bit_and (.ldr 3) (.wide 65535 []), .pair .wadd (.ldr 0) (.ldr 4), .pair .wadd (.ldr 5) (.ldr 2)]
def source35260 : List (Row Arg) := [.pair .bit_and (.ref 1) (.imm 65535), .pair .ushr (.ref 1) (.imm 16), .pair .bit_and (.ref 3) (.imm 65535), .pair .wadd (.ref 0) (.ref 4), .pair .wadd (.ref 5) (.ref 2)]
def machineProc35260 : Proc Load := ⟨2, native35260, (.ldr 6), 64⟩
def vmProc35260 : Proc Arg := ⟨2, source35260, (.ref 6), 64⟩
theorem checked35260 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native35260 (.ldr 6) =
      (vm calls (.ref 6) source35260 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native35260 (.ldr 6)
    source35260 (.ref 6) rfl rfl
#print axioms checked35260

def native35372 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 65535 []), .pair .bit_and (.ldr 1) (.wide 15 []), .pair .shl (.ldr 2) (.wide 16 []), .pair .bit_or (.ldr 2) (.ldr 4), .pair .ushr (.ldr 5) (.ldr 3), .pair .wsub (.wide 0 []) (.ldr 6), .pair .bit_and (.ldr 6) (.ldr 7), .pair .shl (.ldr 8) (.ldr 3), .pair .ushr (.ldr 9) (.wide 16 []), .pair .bit_or (.ldr 9) (.ldr 10), .pair .bit_and (.ldr 11) (.wide 65535 [])]
def source35372 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 65535), .pair .bit_and (.ref 1) (.imm 15), .pair .shl (.ref 2) (.imm 16), .pair .bit_or (.ref 2) (.ref 4), .pair .ushr (.ref 5) (.ref 3), .pair .wsub (.imm 0) (.ref 6), .pair .bit_and (.ref 6) (.ref 7), .pair .shl (.ref 8) (.ref 3), .pair .ushr (.ref 9) (.imm 16), .pair .bit_or (.ref 9) (.ref 10), .pair .bit_and (.ref 11) (.imm 65535)]
def machineProc35372 : Proc Load := ⟨2, native35372, (.ldr 12), 112⟩
def vmProc35372 : Proc Arg := ⟨2, source35372, (.ref 12), 112⟩
theorem checked35372 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 112 native35372 (.ldr 12) =
      (vm calls (.ref 12) source35372 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 112 native35372 (.ldr 12)
    source35372 (.ref 12) rfl rfl
#print axioms checked35372

def native35580 : List (Row Load) := [.pair .ge (.ldr 0) (.wide 0 []), .pair .lt (.ldr 0) (.ldr 1), .sel (.ldr 3) (.wide 1 []) (.wide 0 []), .sel (.ldr 2) (.ldr 4) (.wide 0 [])]
def source35580 : List (Row Arg) := [.pair .ge (.ref 0) (.imm 0), .pair .lt (.ref 0) (.ref 1), .sel (.ref 3) (.imm 1) (.imm 0), .sel (.ref 2) (.ref 4) (.imm 0)]
def machineProc35580 : Proc Load := ⟨2, native35580, (.ldr 5), 64⟩
def vmProc35580 : Proc Arg := ⟨2, source35580, (.ref 5), 64⟩
theorem checked35580 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 64 native35580 (.ldr 5) =
      (vm calls (.ref 5) source35580 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 64 native35580 (.ldr 5)
    source35580 (.ref 5) rfl rfl
#print axioms checked35580

def native35700 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 3) (.wide 1 []), .pair .gt (.ldr 2) (.wide 0 []), .pair .eq (.ldr 4) (.wide 1 []), .sel (.ldr 6) (.wide 5 []) (.wide 0 []), .sel (.ldr 5) (.wide 4 []) (.ldr 7), .pair .eq (.ldr 4) (.wide 1 []), .sel (.ldr 9) (.wide 0 []) (.wide 2 []), .sel (.ldr 5) (.wide 3 []) (.ldr 10), .pair .eq (.ldr 1) (.wide 1 []), .pair .shl (.ldr 8) (.wide 8 []), .pair .bit_or (.ldr 11) (.ldr 13), .pair .shl (.wide 3 []) (.wide 8 []), .pair .bit_or (.wide 2 []) (.ldr 15), .sel (.ldr 12) (.ldr 14) (.ldr 16)]
def source35700 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 3) (.imm 1), .pair .gt (.ref 2) (.imm 0), .pair .eq (.ref 4) (.imm 1), .sel (.ref 6) (.imm 5) (.imm 0), .sel (.ref 5) (.imm 4) (.ref 7), .pair .eq (.ref 4) (.imm 1), .sel (.ref 9) (.imm 0) (.imm 2), .sel (.ref 5) (.imm 3) (.ref 10), .pair .eq (.ref 1) (.imm 1), .pair .shl (.ref 8) (.imm 8), .pair .bit_or (.ref 11) (.ref 13), .pair .shl (.imm 3) (.imm 8), .pair .bit_or (.imm 2) (.ref 15), .sel (.ref 12) (.ref 14) (.ref 16)]
def machineProc35700 : Proc Load := ⟨3, native35700, (.ldr 17), 160⟩
def vmProc35700 : Proc Arg := ⟨3, source35700, (.ref 17), 160⟩
theorem checked35700 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native35700 (.ldr 17) =
      (vm calls (.ref 17) source35700 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native35700 (.ldr 17)
    source35700 (.ref 17) rfl rfl
#print axioms checked35700

def native36032 : List (Row Load) := [.pair .bit_and (.ldr 0) (.wide 255 []), .pair .bit_and (.ldr 1) (.wide 255 []), .pair .bit_and (.ldr 3) (.ldr 4), .pair .bit_and (.ldr 5) (.wide 111 []), .pair .eq (.ldr 2) (.wide 1 []), .sel (.ldr 7) (.ldr 6) (.ldr 5)]
def source36032 : List (Row Arg) := [.pair .bit_and (.ref 0) (.imm 255), .pair .bit_and (.ref 1) (.imm 255), .pair .bit_and (.ref 3) (.ref 4), .pair .bit_and (.ref 5) (.imm 111), .pair .eq (.ref 2) (.imm 1), .sel (.ref 7) (.ref 6) (.ref 5)]
def machineProc36032 : Proc Load := ⟨3, native36032, (.ldr 8), 80⟩
def vmProc36032 : Proc Arg := ⟨3, source36032, (.ref 8), 80⟩
theorem checked36032 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 80 native36032 (.ldr 8) =
      (vm calls (.ref 8) source36032 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 80 native36032 (.ldr 8)
    source36032 (.ref 8) rfl rfl
#print axioms checked36032

def native36176 : List (Row Load) := [.call 30504 [(.wide 200 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .call 30504 [(.wide 405 []), (.wide 1 []), (.wide 1 []), (.ldr 2)], .pair .eq (.ldr 0) (.wide 1 []), .pair .eq (.ldr 0) (.wide 2 []), .sel (.ldr 6) (.wide 1 []) (.wide 0 []), .sel (.ldr 5) (.wide 1 []) (.ldr 7), .pair .eq (.ldr 0) (.wide 4 []), .call 31284 [(.wide 200 []), (.wide 13 []), (.wide 1 []), (.ldr 3)], .pair .eq (.ldr 0) (.wide 5 []), .call 31284 [(.wide 200 []), (.wide 14 []), (.wide 1 []), (.ldr 3)], .pair .eq (.ldr 8) (.wide 1 []), .call 31284 [(.wide 200 []), (.wide 15 []), (.ldr 1), (.ldr 3)], .call 31284 [(.wide 405 []), (.wide 30 []), (.wide 1 []), (.ldr 4)], .sel (.ldr 13) (.ldr 14) (.ldr 15), .sel (.ldr 11) (.ldr 12) (.ldr 16), .sel (.ldr 9) (.ldr 10) (.ldr 17)]
def source36176 : List (Row Arg) := [.call 30504 [(.imm 200), (.imm 1), (.imm 1), (.ref 2)], .call 30504 [(.imm 405), (.imm 1), (.imm 1), (.ref 2)], .pair .eq (.ref 0) (.imm 1), .pair .eq (.ref 0) (.imm 2), .sel (.ref 6) (.imm 1) (.imm 0), .sel (.ref 5) (.imm 1) (.ref 7), .pair .eq (.ref 0) (.imm 4), .call 31284 [(.imm 200), (.imm 13), (.imm 1), (.ref 3)], .pair .eq (.ref 0) (.imm 5), .call 31284 [(.imm 200), (.imm 14), (.imm 1), (.ref 3)], .pair .eq (.ref 8) (.imm 1), .call 31284 [(.imm 200), (.imm 15), (.ref 1), (.ref 3)], .call 31284 [(.imm 405), (.imm 30), (.imm 1), (.ref 4)], .sel (.ref 13) (.ref 14) (.ref 15), .sel (.ref 11) (.ref 12) (.ref 16), .sel (.ref 9) (.ref 10) (.ref 17)]
def machineProc36176 : Proc Load := ⟨3, native36176, (.ldr 18), 160⟩
def vmProc36176 : Proc Arg := ⟨3, source36176, (.ref 18), 160⟩
theorem checked36176 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 160 native36176 (.ldr 18) =
      (vm calls (.ref 18) source36176 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 160 native36176 (.ldr 18)
    source36176 (.ref 18) rfl rfl
#print axioms checked36176

def native36600 : List (Row Load) := [.pair .ushr (.ldr 0) (.wide 32 []), .pair .bit_and (.ldr 2) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 0) (.wide 0 []), .pair .bit_and (.ldr 4) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 32 []), .pair .bit_and (.ldr 6) (.wide 65535 [⟨1, 65535⟩]), .pair .ushr (.ldr 1) (.wide 0 []), .pair .bit_and (.ldr 8) (.wide 65535 [⟨1, 65535⟩]), .pair .wadd (.ldr 3) (.ldr 5), .pair .bit_and (.ldr 10) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 9) (.ldr 11), .call 29092 [(.ldr 12), (.wide 16 [])], .pair .wadd (.ldr 7) (.ldr 13), .pair .bit_and (.ldr 14) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 5) (.ldr 15), .call 29092 [(.ldr 16), (.wide 12 [])], .pair .wadd (.ldr 11) (.ldr 17), .pair .bit_and (.ldr 18) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 13) (.ldr 19), .call 29092 [(.ldr 20), (.wide 8 [])], .pair .wadd (.ldr 15) (.ldr 21), .pair .bit_and (.ldr 22) (.wide 65535 [⟨1, 65535⟩]), .pair .bit_xor (.ldr 17) (.ldr 23), .call 29092 [(.ldr 24), (.wide 7 [])], .pair .shl (.ldr 19) (.wide 32 []), .pair .bit_or (.ldr 26) (.ldr 25)]
def source36600 : List (Row Arg) := [.pair .ushr (.ref 0) (.imm 32), .pair .bit_and (.ref 2) (.imm 4294967295), .pair .ushr (.ref 0) (.imm 0), .pair .bit_and (.ref 4) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 32), .pair .bit_and (.ref 6) (.imm 4294967295), .pair .ushr (.ref 1) (.imm 0), .pair .bit_and (.ref 8) (.imm 4294967295), .pair .wadd (.ref 3) (.ref 5), .pair .bit_and (.ref 10) (.imm 4294967295), .pair .bit_xor (.ref 9) (.ref 11), .call 29092 [(.ref 12), (.imm 16)], .pair .wadd (.ref 7) (.ref 13), .pair .bit_and (.ref 14) (.imm 4294967295), .pair .bit_xor (.ref 5) (.ref 15), .call 29092 [(.ref 16), (.imm 12)], .pair .wadd (.ref 11) (.ref 17), .pair .bit_and (.ref 18) (.imm 4294967295), .pair .bit_xor (.ref 13) (.ref 19), .call 29092 [(.ref 20), (.imm 8)], .pair .wadd (.ref 15) (.ref 21), .pair .bit_and (.ref 22) (.imm 4294967295), .pair .bit_xor (.ref 17) (.ref 23), .call 29092 [(.ref 24), (.imm 7)], .pair .shl (.ref 19) (.imm 32), .pair .bit_or (.ref 26) (.ref 25)]
def machineProc36600 : Proc Load := ⟨2, native36600, (.ldr 27), 240⟩
def vmProc36600 : Proc Arg := ⟨2, source36600, (.ref 27), 240⟩
theorem checked36600 (calls : Calls) (args : List Word) (sp lr : Word) :
    execute calls args sp lr 240 native36600 (.ldr 27) =
      (vm calls (.ref 27) source36600 args.length (fun i => args[i]?)).map
        (fun v => (v,lr,sp)) :=
  function_correct calls args sp lr 240 native36600 (.ldr 27)
    source36600 (.ref 27) rfl rfl
#print axioms checked36600

def compiled : Program Load := [(0,machineProc0), (668,machineProc668), (800,machineProc800), (856,machineProc856), (1508,machineProc1508), (2204,machineProc2204), (2460,machineProc2460), (2536,machineProc2536), (4020,machineProc4020), (4676,machineProc4676), (4740,machineProc4740), (4860,machineProc4860), (4940,machineProc4940), (5148,machineProc5148), (5264,machineProc5264), (5928,machineProc5928), (6004,machineProc6004), (6120,machineProc6120), (6720,machineProc6720), (6768,machineProc6768), (7336,machineProc7336), (7968,machineProc7968), (8352,machineProc8352), (8696,machineProc8696), (8880,machineProc8880), (9180,machineProc9180), (9380,machineProc9380), (9968,machineProc9968), (10284,machineProc10284), (10344,machineProc10344), (10984,machineProc10984), (11288,machineProc11288), (11840,machineProc11840), (12148,machineProc12148), (12556,machineProc12556), (12604,machineProc12604), (12856,machineProc12856), (13232,machineProc13232), (13952,machineProc13952), (14296,machineProc14296), (14632,machineProc14632), (14788,machineProc14788), (14908,machineProc14908), (14964,machineProc14964), (15464,machineProc15464), (16228,machineProc16228), (16348,machineProc16348), (16484,machineProc16484), (16704,machineProc16704), (16824,machineProc16824), (16964,machineProc16964), (17752,machineProc17752), (17948,machineProc17948), (18200,machineProc18200), (18268,machineProc18268), (18792,machineProc18792), (19084,machineProc19084), (19148,machineProc19148), (19204,machineProc19204), (19620,machineProc19620), (19892,machineProc19892), (20148,machineProc20148), (20736,machineProc20736), (20952,machineProc20952), (21152,machineProc21152), (21572,machineProc21572), (22388,machineProc22388), (22864,machineProc22864), (23080,machineProc23080), (23288,machineProc23288), (23732,machineProc23732), (24792,machineProc24792), (24960,machineProc24960), (25328,machineProc25328), (25508,machineProc25508), (25696,machineProc25696), (26224,machineProc26224), (26500,machineProc26500), (26744,machineProc26744), (26944,machineProc26944), (27060,machineProc27060), (27196,machineProc27196), (27336,machineProc27336), (27408,machineProc27408), (27652,machineProc27652), (28208,machineProc28208), (28280,machineProc28280), (28500,machineProc28500), (28632,machineProc28632), (28696,machineProc28696), (29092,machineProc29092), (29260,machineProc29260), (29504,machineProc29504), (29580,machineProc29580), (29860,machineProc29860), (30000,machineProc30000), (30268,machineProc30268), (30388,machineProc30388), (30504,machineProc30504), (31008,machineProc31008), (31116,machineProc31116), (31284,machineProc31284), (31616,machineProc31616), (32004,machineProc32004), (32292,machineProc32292), (32764,machineProc32764), (33460,machineProc33460), (33808,machineProc33808), (34268,machineProc34268), (34956,machineProc34956), (35260,machineProc35260), (35372,machineProc35372), (35580,machineProc35580), (35700,machineProc35700), (36032,machineProc36032), (36176,machineProc36176), (36600,machineProc36600)]
def expected : Program Arg := [(0,vmProc0), (668,vmProc668), (800,vmProc800), (856,vmProc856), (1508,vmProc1508), (2204,vmProc2204), (2460,vmProc2460), (2536,vmProc2536), (4020,vmProc4020), (4676,vmProc4676), (4740,vmProc4740), (4860,vmProc4860), (4940,vmProc4940), (5148,vmProc5148), (5264,vmProc5264), (5928,vmProc5928), (6004,vmProc6004), (6120,vmProc6120), (6720,vmProc6720), (6768,vmProc6768), (7336,vmProc7336), (7968,vmProc7968), (8352,vmProc8352), (8696,vmProc8696), (8880,vmProc8880), (9180,vmProc9180), (9380,vmProc9380), (9968,vmProc9968), (10284,vmProc10284), (10344,vmProc10344), (10984,vmProc10984), (11288,vmProc11288), (11840,vmProc11840), (12148,vmProc12148), (12556,vmProc12556), (12604,vmProc12604), (12856,vmProc12856), (13232,vmProc13232), (13952,vmProc13952), (14296,vmProc14296), (14632,vmProc14632), (14788,vmProc14788), (14908,vmProc14908), (14964,vmProc14964), (15464,vmProc15464), (16228,vmProc16228), (16348,vmProc16348), (16484,vmProc16484), (16704,vmProc16704), (16824,vmProc16824), (16964,vmProc16964), (17752,vmProc17752), (17948,vmProc17948), (18200,vmProc18200), (18268,vmProc18268), (18792,vmProc18792), (19084,vmProc19084), (19148,vmProc19148), (19204,vmProc19204), (19620,vmProc19620), (19892,vmProc19892), (20148,vmProc20148), (20736,vmProc20736), (20952,vmProc20952), (21152,vmProc21152), (21572,vmProc21572), (22388,vmProc22388), (22864,vmProc22864), (23080,vmProc23080), (23288,vmProc23288), (23732,vmProc23732), (24792,vmProc24792), (24960,vmProc24960), (25328,vmProc25328), (25508,vmProc25508), (25696,vmProc25696), (26224,vmProc26224), (26500,vmProc26500), (26744,vmProc26744), (26944,vmProc26944), (27060,vmProc27060), (27196,vmProc27196), (27336,vmProc27336), (27408,vmProc27408), (27652,vmProc27652), (28208,vmProc28208), (28280,vmProc28280), (28500,vmProc28500), (28632,vmProc28632), (28696,vmProc28696), (29092,vmProc29092), (29260,vmProc29260), (29504,vmProc29504), (29580,vmProc29580), (29860,vmProc29860), (30000,vmProc30000), (30268,vmProc30268), (30388,vmProc30388), (30504,vmProc30504), (31008,vmProc31008), (31116,vmProc31116), (31284,vmProc31284), (31616,vmProc31616), (32004,vmProc32004), (32292,vmProc32292), (32764,vmProc32764), (33460,vmProc33460), (33808,vmProc33808), (34268,vmProc34268), (34956,vmProc34956), (35260,vmProc35260), (35372,vmProc35372), (35580,vmProc35580), (35700,vmProc35700), (36032,vmProc36032), (36176,vmProc36176), (36600,vmProc36600)]
theorem checked_program (resume : Nat → Nat → Word) (depth : Nat) (sp lr : Word)
    (target : Nat) (args : List Word) :
    enter compiled resume depth sp lr target args =
      (invoke expected depth target args).map (fun v => (v,lr,sp)) :=
  linked_correct compiled resume depth sp lr target args
#print axioms checked_program
end BAIFAIProver.Arm64
