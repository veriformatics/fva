import FVA.Proof.Exec.Det
import FVA.Proof.Lib.Attr

/-!
# Symbolic execution by unique reference-stepper steps (U8 L1)

`walk k c` = `k` steps of `Ref.step`, each the spec's only one (`uniqueStep`): no NaN result, no
growth, no host call, no pending trap choice. A walk carries `Must` back to its start
(`must_of_walk`) and is an execution of the spec (`steps_of_walk`), so a proof runs the program
symbolically while its control flow is fixed, then splits on the next branch condition.
`simp only [walk, wasm_step]` unfolds a walk over a concrete instruction list.
-/

namespace FVA.Wasm.Exec.Ref

open FVA.Wasm FVA.Wasm.Exec

/-- `k` unique steps from `c`. -/
def walk : Nat → Config → Option Config
  | 0, c => some c
  | k + 1, c => bif uniqueStep false c then (step c).bind (walk k) else none

@[simp] theorem walk_zero (c : Config) : walk 0 c = some c := rfl

theorem walk_add (a b : Nat) (c : Config) : walk (a + b) c = (walk a c).bind (walk b) := by
  induction a generalizing c with
  | zero => simp [walk]
  | succ a ih =>
    rw [Nat.add_right_comm]
    simp only [walk]
    cases uniqueStep false c <;> simp only [Bool.cond_false, Bool.cond_true, Option.bind_none]
    cases step c <;> simp [ih]

/-- Splits a walk at its first `a` steps. -/
theorem walk_split {a b : Nat} {c m c' : Config} (h₁ : walk a c = some m)
    (h₂ : walk b m = some c') : walk (a + b) c = some c' := by
  rw [walk_add, h₁]; exact h₂

theorem must_of_walk {H : HostSem} {Q : Outcome → Prop} {k : Nat} {c c' : Config}
    (h : walk k c = some c') (hc : Must H Q c') : Must H Q c := by
  induction k generalizing c with
  | zero => cases h; exact hc
  | succ k ih =>
    cases hu : uniqueStep false c with
    | false => simp only [walk, hu, Bool.cond_false, reduceCtorEq] at h
    | true =>
      simp only [walk, hu, Bool.cond_true] at h
      cases hd : step c with
      | none => simp only [hd, Option.bind_none, reduceCtorEq] at h
      | some d =>
        simp only [hd, Option.bind_some] at h
        exact must_of_step hd hu (ih h)

/-- A walk is an execution of the spec. -/
theorem steps_of_walk {H : HostSem} {k : Nat} {c c' : Config} (h : walk k c = some c') :
    Steps H c c' := by
  induction k generalizing c with
  | zero => cases h; exact Relation.ReflTransGen.refl
  | succ k ih =>
    cases hu : uniqueStep false c with
    | false => simp only [walk, hu, Bool.cond_false, reduceCtorEq] at h
    | true =>
      simp only [walk, hu, Bool.cond_true] at h
      cases hd : step c with
      | none => simp only [hd, Option.bind_none, reduceCtorEq] at h
      | some d =>
        simp only [hd, Option.bind_some] at h
        exact Relation.ReflTransGen.head (step_sound hd) (ih h)

theorem may_of_walk {H : HostSem} {Q : Outcome → Prop} {k : Nat} {c c' : Config}
    (h : walk k c = some c') (hm : May H Q c') : May H Q c := by
  obtain ⟨d, o, hs, hf, hq⟩ := hm
  exact ⟨d, o, (steps_of_walk h).trans hs, hf, hq⟩

/-- `must_of_step` with the successor left implicit, so a tactic computes it from the step. -/
theorem must_of_step' {H : HostSem} {Q : Outcome → Prop} {c : Config}
    (hu : uniqueStep false c = true) (hs : (step c).isSome = true)
    (h : ∀ c', step c = some c' → Must H Q c') : Must H Q c := by
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hs
  exact must_of_step hc' hu (h c' hc')

/-- A walk that ends in a final configuration proves `Must` of its start. -/
theorem must_of_walk_final {H : HostSem} {Q : Outcome → Prop} {k : Nat} {c c' : Config}
    {o : Outcome} (h : walk k c = some c') (hf : Final c' o) (hq : Q o) : Must H Q c :=
  must_of_walk h (Must.done hf hq)

-- every non-constant instruction: `toVal (.plain i) = none` by `rfl` (generated per constructor of
-- `Instr`: `simp only` cannot discharge a catch-all match's side conditions)
@[wasm_step] theorem toVal_iunop {w} {op} : toVal (.plain (.iunop w op)) = none := id rfl
@[wasm_step] theorem toVal_ibinop {w} {op} : toVal (.plain (.ibinop w op)) = none := id rfl
@[wasm_step] theorem toVal_itestEqz {w} : toVal (.plain (.itestEqz w)) = none := id rfl
@[wasm_step] theorem toVal_irelop {w} {op} : toVal (.plain (.irelop w op)) = none := id rfl
@[wasm_step] theorem toVal_funop {w} {op} : toVal (.plain (.funop w op)) = none := id rfl
@[wasm_step] theorem toVal_fbinop {w} {op} : toVal (.plain (.fbinop w op)) = none := id rfl
@[wasm_step] theorem toVal_frelop {w} {op} : toVal (.plain (.frelop w op)) = none := id rfl
@[wasm_step] theorem toVal_cvtop {op} : toVal (.plain (.cvtop op)) = none := id rfl
@[wasm_step] theorem toVal_refIsNull : toVal (.plain (.refIsNull)) = none := id rfl
@[wasm_step] theorem toVal_refFunc {x} : toVal (.plain (.refFunc x)) = none := id rfl
@[wasm_step] theorem toVal_drop : toVal (.plain (.drop)) = none := id rfl
@[wasm_step] theorem toVal_select {ts} : toVal (.plain (.select ts)) = none := id rfl
@[wasm_step] theorem toVal_localGet {x} : toVal (.plain (.localGet x)) = none := id rfl
@[wasm_step] theorem toVal_localSet {x} : toVal (.plain (.localSet x)) = none := id rfl
@[wasm_step] theorem toVal_localTee {x} : toVal (.plain (.localTee x)) = none := id rfl
@[wasm_step] theorem toVal_globalGet {x} : toVal (.plain (.globalGet x)) = none := id rfl
@[wasm_step] theorem toVal_globalSet {x} : toVal (.plain (.globalSet x)) = none := id rfl
@[wasm_step] theorem toVal_tableGet {x} : toVal (.plain (.tableGet x)) = none := id rfl
@[wasm_step] theorem toVal_tableSet {x} : toVal (.plain (.tableSet x)) = none := id rfl
@[wasm_step] theorem toVal_tableSize {x} : toVal (.plain (.tableSize x)) = none := id rfl
@[wasm_step] theorem toVal_tableGrow {x} : toVal (.plain (.tableGrow x)) = none := id rfl
@[wasm_step] theorem toVal_tableFill {x} : toVal (.plain (.tableFill x)) = none := id rfl
@[wasm_step] theorem toVal_tableCopy {x} {y} : toVal (.plain (.tableCopy x y)) = none := id rfl
@[wasm_step] theorem toVal_tableInit {x} {y} : toVal (.plain (.tableInit x y)) = none := id rfl
@[wasm_step] theorem toVal_elemDrop {x} : toVal (.plain (.elemDrop x)) = none := id rfl
@[wasm_step] theorem toVal_load {t} {m} : toVal (.plain (.load t m)) = none := id rfl
@[wasm_step] theorem toVal_loadPacked {w} {p} {sx} {m} :
    toVal (.plain (.loadPacked w p sx m)) = none := id rfl
@[wasm_step] theorem toVal_store {t} {m} : toVal (.plain (.store t m)) = none := id rfl
@[wasm_step] theorem toVal_storePacked {w} {p} {m} :
    toVal (.plain (.storePacked w p m)) = none := id rfl
@[wasm_step] theorem toVal_memorySize : toVal (.plain (.memorySize)) = none := id rfl
@[wasm_step] theorem toVal_memoryGrow : toVal (.plain (.memoryGrow)) = none := id rfl
@[wasm_step] theorem toVal_memoryFill : toVal (.plain (.memoryFill)) = none := id rfl
@[wasm_step] theorem toVal_memoryCopy : toVal (.plain (.memoryCopy)) = none := id rfl
@[wasm_step] theorem toVal_memoryInit {x} : toVal (.plain (.memoryInit x)) = none := id rfl
@[wasm_step] theorem toVal_dataDrop {x} : toVal (.plain (.dataDrop x)) = none := id rfl
@[wasm_step] theorem toVal_unreachable : toVal (.plain (.unreachable)) = none := id rfl
@[wasm_step] theorem toVal_nop : toVal (.plain (.nop)) = none := id rfl
@[wasm_step] theorem toVal_block {bt} {body} : toVal (.plain (.block bt body)) = none := id rfl
@[wasm_step] theorem toVal_loop {bt} {body} : toVal (.plain (.loop bt body)) = none := id rfl
@[wasm_step] theorem toVal_if_ {bt} {thn} {els} : toVal (.plain (.if_ bt thn els)) = none := id rfl
@[wasm_step] theorem toVal_br {l} : toVal (.plain (.br l)) = none := id rfl
@[wasm_step] theorem toVal_brIf {l} : toVal (.plain (.brIf l)) = none := id rfl
@[wasm_step] theorem toVal_brTable {ls} {l} : toVal (.plain (.brTable ls l)) = none := id rfl
@[wasm_step] theorem toVal_return_ : toVal (.plain (.return_)) = none := id rfl
@[wasm_step] theorem toVal_call {x} : toVal (.plain (.call x)) = none := id rfl
@[wasm_step] theorem toVal_callIndirect {x} {y} :
    toVal (.plain (.callIndirect x y)) = none := id rfl
@[wasm_step] theorem toVal_refAsNonNull : toVal (.plain .refAsNonNull) = none := id rfl
@[wasm_step] theorem toVal_callRef {x} : toVal (.plain (.callRef x)) = none := id rfl
@[wasm_step] theorem toVal_returnCall {x} : toVal (.plain (.returnCall x)) = none := id rfl
@[wasm_step] theorem toVal_returnCallIndirect {x} {y} :
    toVal (.plain (.returnCallIndirect x y)) = none := id rfl
@[wasm_step] theorem toVal_returnCallRef {x} : toVal (.plain (.returnCallRef x)) = none := id rfl
@[wasm_step] theorem toVal_brOnNull {l} : toVal (.plain (.brOnNull l)) = none := id rfl
@[wasm_step] theorem toVal_brOnNonNull {l} : toVal (.plain (.brOnNonNull l)) = none := id rfl
@[wasm_step] theorem toVal_throw {x} : toVal (.plain (.throw x)) = none := id rfl
@[wasm_step] theorem toVal_throwRef : toVal (.plain .throwRef) = none := id rfl
@[wasm_step] theorem toVal_tryTable {bt} {cs} {body} :
    toVal (.plain (.tryTable bt cs body)) = none := id rfl

/-- A single value is no pending trap (the value may be a symbolic `if`). -/
@[wasm_step] theorem isTrapOnly_val (v : Val) : isTrapOnly [v.instr] = false := isTrapOnly_vals [v]

-- the instruction-list walkers, one propositional lemma per case: unfolding their equations
-- definitionally leaves `match toVal e` for the kernel, which then evaluates `toVal` on a
-- symbolic value through `Nat` arithmetic (recursion as deep as a constant like `4294967295`)
@[wasm_step] theorem seq_nil (s : Store) (f : Frame) (vs : List Val) : seq s f vs [] = .final := by
  rw [seq]
@[wasm_step] theorem seq_cons_none {s : Store} {f : Frame} {vs : List Val} {e : AInstr}
    (rest : List AInstr) (h : toVal e = none) : seq s f vs (e :: rest) = atInstr s f vs e rest := by
  rw [seq, h]
@[wasm_step] theorem seqUnique_nil (s : Store) (f : Frame) (vs : List Val) :
    seqUnique false s f vs [] = true := by
  rw [seqUnique]
@[wasm_step] theorem seqUnique_cons_none {s : Store} {f : Frame} {vs : List Val} {e : AInstr}
    (rest : List AInstr) (h : toVal e = none) :
    seqUnique false s f vs (e :: rest) = atUnique false s f vs e rest := by
  rw [seqUnique, h]
@[wasm_step] theorem seqTraps_nil : seqTraps [] = false := by
  rw [seqTraps]
@[wasm_step] theorem seqThrow_nil (vs : List Val) : seqThrow vs [] = none := by
  rw [seqThrow]
@[wasm_step] theorem seqThrow_cons_none {vs : List Val} {e : AInstr} (rest : List AInstr)
    (h : toVal e = none) : seqThrow vs (e :: rest) = atThrow vs e rest := by
  rw [seqThrow, h]
@[wasm_step] theorem seqTraps_cons_none {e : AInstr} (rest : List AInstr) (h : toVal e = none) :
    seqTraps (e :: rest) = atTrap e := by
  rw [seqTraps, h]

-- a value at the head (a stack entry `v.instr`, or a constant whose literal is in range): no
-- side condition with a fresh variable, so simp's discharger never has to invent `v`
@[wasm_step] theorem seq_cons_val (s : Store) (f : Frame) (vs : List Val) (v : Val)
    (rest : List AInstr) : seq s f vs (v.instr :: rest) = seq s f (v :: vs) rest := by
  rw [seq, toVal_instr]
@[wasm_step] theorem seqUnique_cons_val (s : Store) (f : Frame) (vs : List Val) (v : Val)
    (rest : List AInstr) :
    seqUnique false s f vs (v.instr :: rest) = seqUnique false s f (v :: vs) rest := by
  rw [seqUnique, toVal_instr]
@[wasm_step] theorem seqTraps_cons_val (v : Val) (rest : List AInstr) :
    seqTraps (v.instr :: rest) = seqTraps rest := by
  rw [seqTraps, toVal_instr]
@[wasm_step] theorem seqThrow_cons_val (vs : List Val) (v : Val) (rest : List AInstr) :
    seqThrow vs (v.instr :: rest) = seqThrow (v :: vs) rest := by
  rw [seqThrow, toVal_instr]
-- literal reference values at the head (the stepper's outputs `[.refAnyAddr …]` etc. match no
-- `v.instr` pattern): the same pushes, stated on the literal forms
@[wasm_step] theorem seq_cons_refNull (s : Store) (f : Frame) (vs : List Val)
    (rest : List AInstr) :
    seq s f vs (.refNullAddr :: rest) =
      seq s f ((Val.ref .null) :: vs) rest :=
  seq_cons_val s f vs (Val.ref .null) rest
@[wasm_step] theorem seqUnique_cons_refNull (s : Store) (f : Frame) (vs : List Val)
    (rest : List AInstr) :
    seqUnique false s f vs (.refNullAddr :: rest) =
      seqUnique false s f ((Val.ref .null) :: vs) rest :=
  seqUnique_cons_val s f vs (Val.ref .null) rest
@[wasm_step] theorem seqTraps_cons_refNull (rest : List AInstr) :
    seqTraps (.refNullAddr :: rest) = seqTraps rest := seqTraps_cons_val (Val.ref .null) rest
@[wasm_step] theorem seqThrow_cons_refNull (vs : List Val) (rest : List AInstr) :
    seqThrow vs (.refNullAddr :: rest) = seqThrow ((Val.ref .null) :: vs) rest :=
  seqThrow_cons_val vs (Val.ref .null) rest
@[wasm_step] theorem seq_cons_refFunc (s : Store) (f : Frame) (vs : List Val) (a : Nat)
    (rest : List AInstr) :
    seq s f vs ((.refFuncAddr a) :: rest) =
      seq s f ((Val.ref (.func a)) :: vs) rest :=
  seq_cons_val s f vs (Val.ref (.func a)) rest
@[wasm_step] theorem seqUnique_cons_refFunc (s : Store) (f : Frame) (vs : List Val) (a : Nat)
    (rest : List AInstr) :
    seqUnique false s f vs ((.refFuncAddr a) :: rest) =
      seqUnique false s f ((Val.ref (.func a)) :: vs) rest :=
  seqUnique_cons_val s f vs (Val.ref (.func a)) rest
@[wasm_step] theorem seqTraps_cons_refFunc (a : Nat) (rest : List AInstr) :
    seqTraps ((.refFuncAddr a) :: rest) = seqTraps rest :=
  seqTraps_cons_val (Val.ref (.func a)) rest
@[wasm_step] theorem seqThrow_cons_refFunc (vs : List Val) (a : Nat) (rest : List AInstr) :
    seqThrow vs ((.refFuncAddr a) :: rest) = seqThrow ((Val.ref (.func a)) :: vs) rest :=
  seqThrow_cons_val vs (Val.ref (.func a)) rest
@[wasm_step] theorem seq_cons_refExn (s : Store) (f : Frame) (vs : List Val) (a : Nat)
    (rest : List AInstr) :
    seq s f vs ((.refExnAddr a) :: rest) =
      seq s f ((Val.ref (.exn a)) :: vs) rest :=
  seq_cons_val s f vs (Val.ref (.exn a)) rest
@[wasm_step] theorem seqUnique_cons_refExn (s : Store) (f : Frame) (vs : List Val) (a : Nat)
    (rest : List AInstr) :
    seqUnique false s f vs ((.refExnAddr a) :: rest) =
      seqUnique false s f ((Val.ref (.exn a)) :: vs) rest :=
  seqUnique_cons_val s f vs (Val.ref (.exn a)) rest
@[wasm_step] theorem seqTraps_cons_refExn (a : Nat) (rest : List AInstr) :
    seqTraps ((.refExnAddr a) :: rest) = seqTraps rest := seqTraps_cons_val (Val.ref (.exn a)) rest
@[wasm_step] theorem seqThrow_cons_refExn (vs : List Val) (a : Nat) (rest : List AInstr) :
    seqThrow vs ((.refExnAddr a) :: rest) = seqThrow ((Val.ref (.exn a)) :: vs) rest :=
  seqThrow_cons_val vs (Val.ref (.exn a)) rest
@[wasm_step] theorem seq_cons_refAny (s : Store) (f : Frame) (vs : List Val) (v : AnyVal)
    (rest : List AInstr) :
    seq s f vs ((.refAnyAddr v) :: rest) =
      seq s f ((Val.ref (.any v)) :: vs) rest :=
  seq_cons_val s f vs (Val.ref (.any v)) rest
@[wasm_step] theorem seqUnique_cons_refAny (s : Store) (f : Frame) (vs : List Val) (v : AnyVal)
    (rest : List AInstr) :
    seqUnique false s f vs ((.refAnyAddr v) :: rest) =
      seqUnique false s f ((Val.ref (.any v)) :: vs) rest :=
  seqUnique_cons_val s f vs (Val.ref (.any v)) rest
@[wasm_step] theorem seqTraps_cons_refAny (v : AnyVal) (rest : List AInstr) :
    seqTraps ((.refAnyAddr v) :: rest) = seqTraps rest := seqTraps_cons_val (Val.ref (.any v)) rest
@[wasm_step] theorem seqThrow_cons_refAny (vs : List Val) (v : AnyVal) (rest : List AInstr) :
    seqThrow vs ((.refAnyAddr v) :: rest) = seqThrow ((Val.ref (.any v)) :: vs) rest :=
  seqThrow_cons_val vs (Val.ref (.any v)) rest
@[wasm_step] theorem seq_cons_refExtern (s : Store) (f : Frame) (vs : List Val) (v : AnyVal)
    (rest : List AInstr) :
    seq s f vs ((.refExternAddr v) :: rest) =
      seq s f ((Val.ref (.extern v)) :: vs) rest :=
  seq_cons_val s f vs (Val.ref (.extern v)) rest
@[wasm_step] theorem seqUnique_cons_refExtern (s : Store) (f : Frame) (vs : List Val) (v : AnyVal)
    (rest : List AInstr) :
    seqUnique false s f vs ((.refExternAddr v) :: rest) =
      seqUnique false s f ((Val.ref (.extern v)) :: vs) rest :=
  seqUnique_cons_val s f vs (Val.ref (.extern v)) rest
@[wasm_step] theorem seqTraps_cons_refExtern (v : AnyVal) (rest : List AInstr) :
    seqTraps ((.refExternAddr v) :: rest) = seqTraps rest :=
  seqTraps_cons_val (Val.ref (.extern v)) rest
@[wasm_step] theorem seqThrow_cons_refExtern (vs : List Val) (v : AnyVal) (rest : List AInstr) :
    seqThrow vs ((.refExternAddr v) :: rest) = seqThrow ((Val.ref (.extern v)) :: vs) rest :=
  seqThrow_cons_val vs (Val.ref (.extern v)) rest
@[wasm_step] theorem seq_cons_i32 (s : Store) (f : Frame) (vs : List Val) (n : Nat)
    (rest : List AInstr) (h : n < 2 ^ 32) :
    seq s f vs (.plain (.iconst .w32 n) :: rest) =
      seq s f (.i32 (BitVec.ofNat 32 n) :: vs) rest := by
  have : n < 4294967296 := h
  rw [seq]; simp [toVal, Nat.blt_eq, this]
@[wasm_step] theorem seq_cons_i64 (s : Store) (f : Frame) (vs : List Val) (n : Nat)
    (rest : List AInstr) (h : n < 2 ^ 64) :
    seq s f vs (.plain (.iconst .w64 n) :: rest) =
      seq s f (.i64 (BitVec.ofNat 64 n) :: vs) rest := by
  have : n < 18446744073709551616 := h
  rw [seq]; simp [toVal, Nat.blt_eq, this]
@[wasm_step] theorem seqUnique_cons_i32 (s : Store) (f : Frame) (vs : List Val) (n : Nat)
    (rest : List AInstr) (h : n < 2 ^ 32) :
    seqUnique false s f vs (.plain (.iconst .w32 n) :: rest) =
      seqUnique false s f (.i32 (BitVec.ofNat 32 n) :: vs) rest := by
  have : n < 4294967296 := h
  rw [seqUnique]; simp [toVal, Nat.blt_eq, this]
@[wasm_step] theorem seqUnique_cons_i64 (s : Store) (f : Frame) (vs : List Val) (n : Nat)
    (rest : List AInstr) (h : n < 2 ^ 64) :
    seqUnique false s f vs (.plain (.iconst .w64 n) :: rest) =
      seqUnique false s f (.i64 (BitVec.ofNat 64 n) :: vs) rest := by
  have : n < 18446744073709551616 := h
  rw [seqUnique]; simp [toVal, Nat.blt_eq, this]
@[wasm_step] theorem seqTraps_cons_i32 (n : Nat) (rest : List AInstr) (h : n < 2 ^ 32) :
    seqTraps (.plain (.iconst .w32 n) :: rest) = seqTraps rest := by
  have : n < 4294967296 := h
  rw [seqTraps]; simp [toVal, Nat.blt_eq, this]
@[wasm_step] theorem seqTraps_cons_i64 (n : Nat) (rest : List AInstr) (h : n < 2 ^ 64) :
    seqTraps (.plain (.iconst .w64 n) :: rest) = seqTraps rest := by
  have : n < 18446744073709551616 := h
  rw [seqTraps]; simp [toVal, Nat.blt_eq, this]
@[wasm_step] theorem seqThrow_cons_i32 (vs : List Val) (n : Nat) (rest : List AInstr)
    (h : n < 2 ^ 32) :
    seqThrow vs (.plain (.iconst .w32 n) :: rest) =
      seqThrow (.i32 (BitVec.ofNat 32 n) :: vs) rest := by
  have : n < 4294967296 := h
  rw [seqThrow]; simp [toVal, Nat.blt_eq, this]
@[wasm_step] theorem seqThrow_cons_i64 (vs : List Val) (n : Nat) (rest : List AInstr)
    (h : n < 2 ^ 64) :
    seqThrow vs (.plain (.iconst .w64 n) :: rest) =
      seqThrow (.i64 (BitVec.ofNat 64 n) :: vs) rest := by
  have : n < 18446744073709551616 := h
  rw [seqThrow]; simp [toVal, Nat.blt_eq, this]
-- float constants (D125: a wasi-sdk -O2 float function's blocks start `f32.const`/`f64.const`)
@[wasm_step] theorem seq_cons_f32 (s : Store) (f : Frame) (vs : List Val) (n : Nat)
    (rest : List AInstr) (h : n < 2 ^ 32) :
    seq s f vs (.plain (.fconst .w32 n) :: rest) =
      seq s f (.f32 (BitVec.ofNat 32 n) :: vs) rest := by
  have : n < 4294967296 := h
  rw [seq]; simp [toVal, Nat.blt_eq, this]
@[wasm_step] theorem seq_cons_f64 (s : Store) (f : Frame) (vs : List Val) (n : Nat)
    (rest : List AInstr) (h : n < 2 ^ 64) :
    seq s f vs (.plain (.fconst .w64 n) :: rest) =
      seq s f (.f64 (BitVec.ofNat 64 n) :: vs) rest := by
  have : n < 18446744073709551616 := h
  rw [seq]; simp [toVal, Nat.blt_eq, this]
@[wasm_step] theorem seqUnique_cons_f32 (s : Store) (f : Frame) (vs : List Val) (n : Nat)
    (rest : List AInstr) (h : n < 2 ^ 32) :
    seqUnique false s f vs (.plain (.fconst .w32 n) :: rest) =
      seqUnique false s f (.f32 (BitVec.ofNat 32 n) :: vs) rest := by
  have : n < 4294967296 := h
  rw [seqUnique]; simp [toVal, Nat.blt_eq, this]
@[wasm_step] theorem seqUnique_cons_f64 (s : Store) (f : Frame) (vs : List Val) (n : Nat)
    (rest : List AInstr) (h : n < 2 ^ 64) :
    seqUnique false s f vs (.plain (.fconst .w64 n) :: rest) =
      seqUnique false s f (.f64 (BitVec.ofNat 64 n) :: vs) rest := by
  have : n < 18446744073709551616 := h
  rw [seqUnique]; simp [toVal, Nat.blt_eq, this]
@[wasm_step] theorem seqTraps_cons_f32 (n : Nat) (rest : List AInstr) (h : n < 2 ^ 32) :
    seqTraps (.plain (.fconst .w32 n) :: rest) = seqTraps rest := by
  have : n < 4294967296 := h
  rw [seqTraps]; simp [toVal, Nat.blt_eq, this]
@[wasm_step] theorem seqTraps_cons_f64 (n : Nat) (rest : List AInstr) (h : n < 2 ^ 64) :
    seqTraps (.plain (.fconst .w64 n) :: rest) = seqTraps rest := by
  have : n < 18446744073709551616 := h
  rw [seqTraps]; simp [toVal, Nat.blt_eq, this]
@[wasm_step] theorem seqThrow_cons_f32 (vs : List Val) (n : Nat) (rest : List AInstr)
    (h : n < 2 ^ 32) :
    seqThrow vs (.plain (.fconst .w32 n) :: rest) =
      seqThrow (.f32 (BitVec.ofNat 32 n) :: vs) rest := by
  have : n < 4294967296 := h
  rw [seqThrow]; simp [toVal, Nat.blt_eq, this]
@[wasm_step] theorem seqThrow_cons_f64 (vs : List Val) (n : Nat) (rest : List AInstr)
    (h : n < 2 ^ 64) :
    seqThrow vs (.plain (.fconst .w64 n) :: rest) =
      seqThrow (.f64 (BitVec.ofNat 64 n) :: vs) rest := by
  have : n < 18446744073709551616 := h
  rw [seqThrow]; simp [toVal, Nat.blt_eq, this]

-- the non-value cases of the mutual walkers, likewise propositional
@[wasm_step] theorem atUnique_label (s : Store) (f : Frame) (vs : List Val) (n : Nat)
    (cont : List Instr) (body rest : List AInstr) :
    atUnique false s f vs (.label n cont body) rest = seqUnique false s f [] body := by
  unfold atUnique; rfl
@[wasm_step] theorem atUnique_frame (s : Store) (f : Frame) (vs : List Val) (n : Nat) (fi : Frame)
    (body rest : List AInstr) :
    atUnique false s f vs (.frame n fi body) rest = seqUnique false s fi [] body := by
  unfold atUnique; rfl
@[wasm_step] theorem atUnique_handler (s : Store) (f : Frame) (vs : List Val) (n : Nat)
    (cs : List Catch) (body rest : List AInstr) :
    atUnique false s f vs (.handler n cs body) rest = seqUnique false s f [] body := by
  unfold atUnique; rfl
@[wasm_step] theorem atUnique_invoke (s : Store) (f : Frame) (vs : List Val) (a : Nat)
    (rest : List AInstr) :
    atUnique false s f vs (.invoke a) rest = match s.funcs[a]? with
      | some (.host ..) => false
      | _ => true := by unfold atUnique; rfl
@[wasm_step] theorem atUnique_returnInvoke (s : Store) (f : Frame) (vs : List Val) (a : Nat)
    (rest : List AInstr) : atUnique false s f vs (.returnInvoke a) rest = true := by
  unfold atUnique; rfl
attribute [wasm_step] atUnique_plain
@[wasm_step] theorem atUnique_throwRef (s : Store) (f : Frame) (vs : List Val)
    (rest : List AInstr) :
    atUnique false s f vs (.plain .throwRef) rest = match vs with
      | .ref (.exn _) :: vs' => vs'.isEmpty && rest.isEmpty
      | _ => true := by unfold atUnique; rfl
@[wasm_step] theorem atUnique_trap (s : Store) (f : Frame) (vs : List Val) (rest : List AInstr) :
    atUnique false s f vs .trap rest = false := by unfold atUnique; rfl
@[wasm_step] theorem atTrap_trap : atTrap .trap = true := by unfold atTrap; rfl
@[wasm_step] theorem atTrap_label (n : Nat) (cont : List Instr) (body : List AInstr) :
    atTrap (.label n cont body) = seqTraps body := by unfold atTrap; rfl
@[wasm_step] theorem atTrap_frame (n : Nat) (fi : Frame) (body : List AInstr) :
    atTrap (.frame n fi body) = seqTraps body := by unfold atTrap; rfl
@[wasm_step] theorem atTrap_handler (n : Nat) (cs : List Catch) (body : List AInstr) :
    atTrap (.handler n cs body) = seqTraps body := by unfold atTrap; rfl
@[wasm_step] theorem atTrap_returnInvoke (a : Nat) : atTrap (.returnInvoke a) = false := by
  unfold atTrap; rfl
@[wasm_step] theorem atTrap_plain (i : Instr) : atTrap (.plain i) = false := by unfold atTrap; rfl
@[wasm_step] theorem atThrow_plain {vs : List Val} {i : Instr} (rest : List AInstr)
    (h : i ≠ .throwRef) : atThrow vs (.plain i) rest = none := by
  cases i <;> first | rfl | exact absurd rfl h
@[wasm_step] theorem atThrow_throwRef (vs : List Val) (rest : List AInstr) :
    atThrow vs (.plain .throwRef) rest = match vs with
      | .ref (.exn a) :: _ => some (.inl a)
      | _ => none := by unfold atThrow; rfl
@[wasm_step] theorem atThrow_label (vs : List Val) (n : Nat) (cont : List Instr)
    (body rest : List AInstr) :
    atThrow vs (.label n cont body) rest = match seqThrow [] body with
      | some (.inl a) => some (.inl a)
      | some (.inr body') => some (.inr (vals vs.reverse ++ [.label n cont body'] ++ rest))
      | none => none := by unfold atThrow; rfl
@[wasm_step] theorem atThrow_frame (vs : List Val) (n : Nat) (fi : Frame)
    (body rest : List AInstr) :
    atThrow vs (.frame n fi body) rest = match seqThrow [] body with
      | some (.inl a) => some (.inl a)
      | some (.inr body') => some (.inr (vals vs.reverse ++ [.frame n fi body'] ++ rest))
      | none => none := by unfold atThrow; rfl
@[wasm_step] theorem atThrow_handler (vs : List Val) (n : Nat) (cs : List Catch)
    (body rest : List AInstr) :
    atThrow vs (.handler n cs body) rest = match seqThrow [] body with
      | some (.inl a) => bif isThrowing body then none
        else some (.inr (vals vs.reverse ++ [.handler n cs (throwing a)] ++ rest))
      | some (.inr body') => some (.inr (vals vs.reverse ++ [.handler n cs body'] ++ rest))
      | none => none := by unfold atThrow; rfl
@[wasm_step] theorem atThrow_invoke (vs : List Val) (a : Nat) (rest : List AInstr) :
    atThrow vs (.invoke a) rest = none := by unfold atThrow; rfl
@[wasm_step] theorem atThrow_returnInvoke (vs : List Val) (a : Nat) (rest : List AInstr) :
    atThrow vs (.returnInvoke a) rest = none := by unfold atThrow; rfl
@[wasm_step] theorem atThrow_trap (vs : List Val) (rest : List AInstr) :
    atThrow vs .trap rest = none := by unfold atThrow; rfl
@[wasm_step] theorem atTrap_invoke (a : Nat) : atTrap (.invoke a) = false := by unfold atTrap; rfl
@[wasm_step] theorem atInstr_trap (s : Store) (f : Frame) (vs : List Val) (rest : List AInstr) :
    atInstr s f vs .trap rest =
      bif vs.isEmpty && rest.isEmpty then .final else .step s f [.trap] := by
  unfold atInstr; rfl
@[wasm_step] theorem atInstr_label (s : Store) (f : Frame) (vs : List Val) (n : Nat)
    (cont : List Instr) (body rest : List AInstr) :
    atInstr s f vs (.label n cont body) rest = match seq s f [] body with
      | .final =>
        .step s f (vals vs.reverse ++ (bif isTrapOnly body then [.trap] else body) ++ rest)
      | .step s' f' body' => .step s' f' (vals vs.reverse ++ [.label n cont body'] ++ rest)
      | .br 0 bvs => bif Nat.blt bvs.length n then .stuck
        else .step s f (vals vs.reverse ++ vals (bvs.take n).reverse ++ cont.map .plain ++ rest)
      | .br (k + 1) bvs => .br k bvs
      | .ret bvs => .ret bvs
      | .retInvoke a args => .retInvoke a args
      | .thrown a => .step s f (vals vs.reverse ++ throwing a ++ rest)
      | .host a args k => .host a args (.seq vs.reverse (.label n cont k) rest)
      | .stuck => .stuck := by unfold atInstr; rfl
@[wasm_step] theorem atInstr_frame (s : Store) (f : Frame) (vs : List Val) (n : Nat) (fi : Frame)
    (body rest : List AInstr) :
    atInstr s f vs (.frame n fi body) rest = match seq s fi [] body with
      | .final => bif isTrapOnly body then .step s f (vals vs.reverse ++ [.trap] ++ rest)
        else bif Nat.beq body.length n then .step s f (vals vs.reverse ++ body ++ rest)
        else .stuck
      | .step s' fi' body' => .step s' f (vals vs.reverse ++ [.frame n fi' body'] ++ rest)
      | .ret bvs => bif Nat.blt bvs.length n then .stuck
        else .step s f (vals vs.reverse ++ vals (bvs.take n).reverse ++ rest)
      | .retInvoke a args => .step s f (vals vs.reverse ++ vals args ++ [.invoke a] ++ rest)
      | .thrown a => .step s f (vals vs.reverse ++ throwing a ++ rest)
      | .br _ _ => .stuck
      | .host a args k => .host a args (.seq vs.reverse (.frame n fi k) rest)
      | .stuck => .stuck := by unfold atInstr; rfl
@[wasm_step] theorem atInstr_handler (s : Store) (f : Frame) (vs : List Val) (n : Nat)
    (cs : List Catch) (body rest : List AInstr) :
    atInstr s f vs (.handler n cs body) rest = match seq s f [] body with
      | .final =>
        .step s f (vals vs.reverse ++ (bif isTrapOnly body then [.trap] else body) ++ rest)
      | .step s' f' body' => .step s' f' (vals vs.reverse ++ [.handler n cs body'] ++ rest)
      | .br k bvs => .br k bvs
      | .ret bvs => .ret bvs
      | .retInvoke a args => .retInvoke a args
      | .thrown a => match cs with
        | [] => .step s f (vals vs.reverse ++ throwing a ++ rest)
        | c :: cs' => match catchStep s f a c with
          | some out => .step s f (vals vs.reverse ++ out ++ rest)
          | none => .step s f (vals vs.reverse ++ [.handler n cs' (throwing a)] ++ rest)
      | .host a args k => .host a args (.seq vs.reverse (.handler n cs k) rest)
      | .stuck => .stuck := by unfold atInstr; rfl
@[wasm_step] theorem atInstr_returnInvoke (s : Store) (f : Frame) (vs : List Val) (a : Nat)
    (rest : List AInstr) :
    atInstr s f vs (.returnInvoke a) rest = match s.funcs[a]? with
      | some fn => match fn.type.expand with
        | some ft => bif Nat.blt vs.length ft.params.length then .stuck
          else .retInvoke a (vs.take ft.params.length).reverse
        | none => .stuck
      | none => .stuck := by unfold atInstr; rfl
@[wasm_step] theorem atInstr_throwRef (s : Store) (f : Frame) (vs : List Val)
    (rest : List AInstr) :
    atInstr s f vs (.plain .throwRef) rest = match vs with
      | .ref (.exn a) :: vs' =>
        bif vs'.isEmpty && rest.isEmpty then .thrown a else .step s f (throwing a)
      | .ref .null :: vs' => .step s f (vals vs'.reverse ++ [.trap] ++ rest)
      | _ => .stuck := by unfold atInstr; rfl
@[wasm_step] theorem atInstr_invoke (s : Store) (f : Frame) (vs : List Val) (a : Nat)
    (rest : List AInstr) :
    atInstr s f vs (.invoke a) rest = match s.funcs[a]? with
      | some (.wasm dt inst code) => match dt.expand with
        | some ft =>
          bif Nat.blt vs.length ft.params.length then .stuck
          else .step s f (vals (vs.drop ft.params.length).reverse ++
            [.frame ft.results.length
              ⟨(vs.take ft.params.length).reverse.map some ++ code.localDefaults, inst⟩
              [.label ft.results.length [] (code.body.map .plain)]] ++ rest)
        | none => .stuck
      | some (.host dt _) => match dt.expand with
        | some ft =>
          bif Nat.blt vs.length ft.params.length then .stuck
          else .host a (vs.take ft.params.length).reverse
            (.seq (vs.drop ft.params.length).reverse .hole rest)
        | none => .stuck
      | none => .stuck := by unfold atInstr; rfl
@[wasm_step] theorem atInstr_br (s : Store) (f : Frame) (vs : List Val) (k : Nat)
    (rest : List AInstr) : atInstr s f vs (.plain (.br k)) rest = .br k vs := by unfold atInstr; rfl
@[wasm_step] theorem atInstr_return (s : Store) (f : Frame) (vs : List Val) (rest : List AInstr) :
    atInstr s f vs (.plain .return_) rest = .ret vs := by unfold atInstr; rfl
@[wasm_step] theorem atInstr_instr (s : Store) (f : Frame) (vs : List Val) {i : Instr}
    (rest : List AInstr) (hb : ∀ k, i ≠ .br k) (hr : i ≠ .return_) (ht : i ≠ .throwRef) :
    atInstr s f vs (.plain i) rest = match instrStep s f i vs with
      | some (s', f', stk, out) => .step s' f' (vals stk.reverse ++ out ++ rest)
      | none => .stuck := atInstr_plain hb hr ht
attribute [wasm_step] reduceCtorEq ne_eq not_false_eq_true implies_true forall_const
  Instr.br.injEq
-- value comparisons (`select`, `br_if`, `if`): `==` as `decide`, settled by hypotheses or literals
@[wasm_step] theorem beq_decide' {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (a b : α) :
    (a == b) = decide (a = b) := by
  by_cases h : a = b <;> simp [h]
attribute [wasm_step] eq_self List.flatMap_cons List.flatMap_nil List.replicate_succ
  List.replicate_zero
-- `Nat.blt`/`Nat.beq` on lengths and indices: decided by the literal simprocs
@[wasm_step] theorem blt_decide (a b : Nat) : Nat.blt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff]
@[wasm_step] theorem beq_decide (a b : Nat) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]

-- constants with an in-range literal (the side condition closes by `decide` on a numeral)
@[wasm_step] theorem toVal_iconst32 {n : Nat} (h : n < 2 ^ 32) :
    toVal (.plain (.iconst .w32 n)) = some (.i32 (BitVec.ofNat 32 n)) := by
  have : n < 4294967296 := h
  simp [toVal, Nat.blt_eq, this]
@[wasm_step] theorem toVal_iconst64 {n : Nat} (h : n < 2 ^ 64) :
    toVal (.plain (.iconst .w64 n)) = some (.i64 (BitVec.ofNat 64 n)) := by
  have : n < 18446744073709551616 := h
  simp [toVal, Nat.blt_eq, this]
@[wasm_step] theorem toVal_fconst32 {n : Nat} (h : n < 2 ^ 32) :
    toVal (.plain (.fconst .w32 n)) = some (.f32 (BitVec.ofNat 32 n)) := by
  have : n < 4294967296 := h
  simp [toVal, Nat.blt_eq, this]
@[wasm_step] theorem toVal_fconst64 {n : Nat} (h : n < 2 ^ 64) :
    toVal (.plain (.fconst .w64 n)) = some (.f64 (BitVec.ofNat 64 n)) := by
  have : n < 18446744073709551616 := h
  simp [toVal, Nat.blt_eq, this]
@[wasm_step] theorem toVal_refNull (ht : HeapType) : toVal (.plain (.refNull ht)) = none := id rfl
@[wasm_step] theorem toVal_refNullAddr : toVal .refNullAddr = some (.ref .null) := id rfl
@[wasm_step] theorem toVal_refAnyAddr (v : AnyVal) : toVal (.refAnyAddr v) = some (.ref (.any v)) :=
  id rfl
@[wasm_step] theorem toVal_refExternAddr (v : AnyVal) :
    toVal (.refExternAddr v) = some (.ref (.extern v)) := id rfl
@[wasm_step] theorem toVal_refEq : toVal (.plain .refEq) = none := id rfl
@[wasm_step] theorem toVal_refTest {t} : toVal (.plain (.refTest t)) = none := id rfl
@[wasm_step] theorem toVal_refCast {t} : toVal (.plain (.refCast t)) = none := id rfl
@[wasm_step] theorem toVal_brOnCast {l t₁ t₂} : toVal (.plain (.brOnCast l t₁ t₂)) = none := id rfl
@[wasm_step] theorem toVal_brOnCastFail {l t₁ t₂} : toVal (.plain (.brOnCastFail l t₁ t₂)) = none :=
  id rfl
@[wasm_step] theorem toVal_structNew {x} : toVal (.plain (.structNew x)) = none := id rfl
@[wasm_step] theorem toVal_structNewDefault {x} : toVal (.plain (.structNewDefault x)) = none :=
  id rfl
@[wasm_step] theorem toVal_structGet {sx x i} : toVal (.plain (.structGet sx x i)) = none := id rfl
@[wasm_step] theorem toVal_structSet {x i} : toVal (.plain (.structSet x i)) = none := id rfl
@[wasm_step] theorem toVal_arrayNew {x} : toVal (.plain (.arrayNew x)) = none := id rfl
@[wasm_step] theorem toVal_arrayNewDefault {x} : toVal (.plain (.arrayNewDefault x)) = none :=
  id rfl
@[wasm_step] theorem toVal_arrayNewFixed {x n} : toVal (.plain (.arrayNewFixed x n)) = none :=
  id rfl
@[wasm_step] theorem toVal_arrayNewData {x y} : toVal (.plain (.arrayNewData x y)) = none := id rfl
@[wasm_step] theorem toVal_arrayNewElem {x y} : toVal (.plain (.arrayNewElem x y)) = none := id rfl
@[wasm_step] theorem toVal_arrayGet {sx x} : toVal (.plain (.arrayGet sx x)) = none := id rfl
@[wasm_step] theorem toVal_arraySet {x} : toVal (.plain (.arraySet x)) = none := id rfl
@[wasm_step] theorem toVal_arrayLen : toVal (.plain .arrayLen) = none := id rfl
@[wasm_step] theorem toVal_arrayFill {x} : toVal (.plain (.arrayFill x)) = none := id rfl
@[wasm_step] theorem toVal_arrayCopy {x y} : toVal (.plain (.arrayCopy x y)) = none := id rfl
@[wasm_step] theorem toVal_arrayInitData {x y} : toVal (.plain (.arrayInitData x y)) = none :=
  id rfl
@[wasm_step] theorem toVal_arrayInitElem {x y} : toVal (.plain (.arrayInitElem x y)) = none :=
  id rfl
@[wasm_step] theorem toVal_refI31 : toVal (.plain .refI31) = none := id rfl
@[wasm_step] theorem toVal_i31Get {sx} : toVal (.plain (.i31Get sx)) = none := id rfl
@[wasm_step] theorem toVal_anyConvertExtern : toVal (.plain .anyConvertExtern) = none := id rfl
@[wasm_step] theorem toVal_externConvertAny : toVal (.plain .externConvertAny) = none := id rfl
@[wasm_step] theorem toVal_refExnAddr (a : Nat) : toVal (.refExnAddr a) = some (.ref (.exn a)) :=
  id rfl

-- `isTrapOnly` by cases, never unfolded (its catch-all match would block a symbolic value)
@[wasm_step] theorem isTrapOnly_nil : isTrapOnly [] = false := id rfl
@[wasm_step] theorem isTrapOnly_trap : isTrapOnly [.trap] = true := id rfl
@[wasm_step] theorem isTrapOnly_cons₂ (a b : AInstr) (l : List AInstr) :
    isTrapOnly (a :: b :: l) = false := by
  cases a <;> rfl
@[wasm_step] theorem isTrapOnly_plain (i : Instr) : isTrapOnly [.plain i] = false := id rfl
@[wasm_step] theorem isTrapOnly_label (n : Nat) (c : List Instr) (b : List AInstr) :
    isTrapOnly [.label n c b] = false := id rfl
@[wasm_step] theorem isTrapOnly_frame (n : Nat) (f : Frame) (b : List AInstr) :
    isTrapOnly [.frame n f b] = false := id rfl
@[wasm_step] theorem isTrapOnly_invoke (a : Nat) : isTrapOnly [.invoke a] = false := id rfl
@[wasm_step] theorem isTrapOnly_handler (n : Nat) (cs : List Catch) (b : List AInstr) :
    isTrapOnly [.handler n cs b] = false := id rfl
@[wasm_step] theorem isTrapOnly_returnInvoke (a : Nat) : isTrapOnly [.returnInvoke a] = false :=
  id rfl

@[wasm_step] theorem toVal_invoke (a : Nat) : toVal (.invoke a) = none := id rfl
@[wasm_step] theorem toVal_label (n : Nat) (c : List Instr) (b : List AInstr) :
    toVal (.label n c b) = none := id rfl
@[wasm_step] theorem toVal_frame (n : Nat) (f : Frame) (b : List AInstr) :
    toVal (.frame n f b) = none := id rfl
@[wasm_step] theorem toVal_handler (n : Nat) (cs : List Catch) (b : List AInstr) :
    toVal (.handler n cs b) = none := id rfl
@[wasm_step] theorem toVal_returnInvoke (a : Nat) : toVal (.returnInvoke a) = none := id rfl
@[wasm_step] theorem toVal_trap : toVal .trap = none := id rfl

attribute [wasm_step] walk uniqueStep instrUnique numUnique step runDet
  instrStep numStep toVal_instr isTrapOnly_vals gcStep arrayFillStep arrayCopyStep
  arrayInitElemStep arrayInitDataStep initDataSrc lacks refHasType StorageType.sx
  Valid.Check.defSub_self
attribute [wasm_step] StorageType.byteWidth StorageType.ofBytes StorageType.packVal
  StorageType.unpacked FieldVal.unpackAs packFields bytesLE NumType.bytes NumType.val
  PackType.width Store.addStruct Store.addArray Store.setStruct Store.setArray ValType.default
attribute [wasm_step] BlockType.expand DefType.expand DefType.comp DefType.unroll
  SubType.subst CompType.mapHeap FieldType.mapHeap StorageType.mapHeap HeapType.mapUse
  FuncType.mapHeap ValType.mapHeap
  Option.join_some Option.join_none
  Func.localDefaults ValType.default mem0 tableAt callTarget
  numOut iunop ibinop irelop NumType.val NumType.bytes PackSize.bits packedVal

-- the generic rewriting a step needs, so `simp only [wasm_step]` runs without the default set
-- (its arithmetic simp lemmas leave proof steps the kernel can only check by unfolding `Nat`
-- arithmetic on symbolic values, recursion as deep as a literal like `4294967295`)
attribute [wasm_step] List.map_cons List.map_nil List.cons_append List.nil_append List.append_nil
  List.reverse_cons List.reverse_nil List.singleton_append List.length_cons List.length_nil
  List.take_succ_cons List.take_zero List.drop_succ_cons List.drop_zero List.isEmpty_nil
  List.isEmpty_cons List.getElem?_cons_zero List.getElem?_cons_succ List.set_cons_zero
  List.set_cons_succ List.reverse_append List.append_assoc Bool.cond_true Bool.cond_false
  Bool.and_true Bool.true_and Bool.and_false Bool.false_and Bool.not_true Bool.not_false
  Option.bind_some Option.bind_none Option.map_some Option.map_none Option.some.injEq
  Option.getD_some Option.getD_none Option.isSome_some ite_true ite_false Nat.blt_eq Nat.beq_eq
  decide_true decide_false
-- literal-only arithmetic (the kernel checks it with GMP)
attribute [wasm_step] Nat.reducePow Nat.reduceLT Nat.reduceGT Nat.reduceLeDiff Nat.reduceAdd
  Nat.reduceSub
  Nat.reduceMul Nat.reduceMod Nat.reduceDiv Nat.reduceBEq Nat.reduceBNe Nat.reduceEqDiff

/-- One unique step stated on the configuration's parts, never through `step`: a proof through
`step`'s `Option` result makes the kernel evaluate `Nat` arithmetic of symbolic payloads next to
large literals (recursion as deep as `4294967295`), while `seq`-level rewrites stay cheap. -/
theorem must_of_seq {H : HostSem} {Q : Outcome → Prop} {s : Store} {f : Frame}
    {l : List AInstr} {s' : Store} {f' : Frame} {l' : List AInstr}
    (hu : seqUnique false s f [] l = true) (hs : seq s f [] l = .step s' f' l')
    (h : Must H Q ⟨s', f', l'⟩) : Must H Q ⟨s, f, l⟩ :=
  must_of_step (by simp only [step, hs]) (by simpa only [uniqueStep] using hu) h

open Lean Meta in
/-- The instruction the next step of `l` (an `AInstr` list literal) executes: the first one that
is no value, inside the innermost `label`/`frame`/`handler` it opens. -/
partial def nextInstr (l : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let l ← whnfD l
  let some (_, e, rest) := l.app3? ``List.cons | return none
  let e ← whnfD e
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``AInstr.label, #[_, _, body] | some ``AInstr.frame, #[_, _, body]
  | some ``AInstr.handler, #[_, _, body] =>
    return (← nextInstr body).getD e
  | some ``AInstr.plain, #[i] =>
    let i ← whnfD i
    if i.isAppOf ``Instr.iconst || i.isAppOf ``Instr.fconst then nextInstr rest else return some i
  | _, _ => return some e

open Lean Meta Elab Tactic in
/-- One unique reference step on a goal `Must H Q ⟨s, f, l⟩`: simp (`only [wasm_step, lemmas]`)
computes `seq s f [] l` to `.step s' f' l'` and shows uniqueness; the goal moves to
`Must H Q ⟨s', f', l'⟩` through `must_of_seq`. A configuration without free variables (a call on
concrete inputs) that simp leaves uncomputed (conversions) or steps without showing uniqueness
(a float result's NaN check: D125's constant lemmas let simp reach `f64.add`) is stepped by
evaluation instead, the kernel checking both equations by reduction; with free variables that
would unfold `Nat` arithmetic next to large literals digit by digit, so the error names the
instruction instead. -/
elab "wasm_step1" " [" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← whnfR (← instantiateMVars (← g.getType))
  let some (H, Q, c) := ty.consumeMData.app3? ``Must
    | throwError "wasm_step1: the goal is no `Must`"
  let c ← whnfR c
  let some (s, f, l) := c.app3? ``Config.mk | throwError "wasm_step1: no literal configuration"
  let stx ← `(tactic| simp only [wasm_step, $xs,*])
  let { ctx, simprocs, .. } ← mkSimpContext stx (eraseLocal := false)
  let nil ← mkListLit (mkConst ``Val) []
  let e ← mkAppM ``seq #[s, f, nil, l]
  let u ← mkAppM ``seqUnique #[mkConst ``Bool.false, s, f, nil, l]
  let tt := mkConst ``Bool.true
  let e' ← instantiateMVars e
  let closed := !e'.hasFVar && !e'.hasMVar
  let (r, _) ← simp e ctx simprocs
  let out ← instantiateMVars r.expr
  let bySimp ← match (← whnfR out).consumeMData.app3? ``Out.step with
    | some (s', f', l') =>
      let hu ← mkFreshExprMVar (← mkEq u tt)
      let rest ← evalTacticAt stx hu.mvarId!
      if rest.isEmpty then pure (some (s', f', l', ← r.getProof, hu))
      else if closed then pure none
      else throwError "wasm_step1: uniqueness of the step is not shown"
    | none => pure none
  let (s', f', l', hs, hu) ← match bySimp with
    | some x => pure x
    | none =>
      let i := ((← nextInstr l).map fun i => m!" at `{i}`").getD m!""
      unless closed do
        throwError m!"wasm_step1: the next step{i} is not computed: give the facts its branch " ++
          m!"needs (memory reads, locals, conditions) as lemmas, or state the call on concrete " ++
          m!"inputs (then the step is evaluated)"
      let ev ← withTransparency .all <| whnf e
      let some (s', f', l') := ev.app3? ``Out.step
        | throwError m!"wasm_step1: the next step{i} evaluates to no step: {ev}"
      unless ← withTransparency .all <| isDefEq u tt do
        throwError m!"wasm_step1: the next step{i} is a choice point (several successors)"
      pure (s', f', l', ← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e ev),
        ← mkExpectedTypeHint (← mkEqRefl tt) (← mkEq u tt))
  let next ← mkFreshExprMVar (← mkAppM ``Must #[H, Q, ← mkAppM ``Config.mk #[s', f', l']])
  g.assign (← mkAppM ``must_of_seq #[hu, hs, next])
  replaceMainGoal [next.mvarId!]

/-- `wasm_run [lemmas]` on a goal `Must H Q c`: `wasm_step1` until `c` is final (or the next step
is a choice point or needs a fact the lemmas lack). -/
macro "wasm_run" " [" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| repeat wasm_step1 [$ls,*])

end FVA.Wasm.Exec.Ref
