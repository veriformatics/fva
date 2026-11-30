import FVA.Impl.Exec.Det

/-!
# Module preparation + instantiation (verified implementation)

`Module.Prepared` executed (3.0 `$instantiate` up to the initialization code, contract U31 C4):
one store threaded through the globals' initializers (each global appended at its address once
its value is known: X7's one allocation), then the table initializers, then the element
expressions; each initializer run by `runDet`, so the run it finds is every execution's
(`FVA.Proof.Exec.Instantiate`: soundness + uniqueness). Then `allocModule` over the evaluated
store with its original globals, and `instantiate` runs the initialization code.
-/

namespace FVA.Wasm.Exec.Ref

open FVA.Wasm FVA.Wasm.Exec

/-- The reference a value is, if any. -/
def asRef : Val → Option Ref
  | .ref r => some r
  | _ => none

/-- Constant instructions (3.0 `Instr_const`): constants, `ref.null`, `ref.func`, `global.get`,
the GC constructors and the reference conversions; they change the store's heap alone. -/
def isConstInstr : Instr → Bool
  | .iconst .. | .fconst .. | .refNull _ | .refFunc _ | .globalGet _ | .refI31 | .structNew _
  | .structNewDefault _ | .arrayNew _ | .arrayNewDefault _ | .arrayNewFixed _ _
  | .anyConvertExtern | .externConvertAny => true
  | _ => false

/-- `Eval_expr` within `fuel` steps: the store a constant expression leaves (an allocating
initializer extends the heap) and its value; `none` when it holds a non-constant instruction. -/
def evalExpr (fuel : Nat) (s : Store) (inst : ModuleInst) (e : Expr) : Option (Store × Val) :=
  bif !e.all isConstInstr then none else
  match runDet fuel ⟨s, ⟨[], inst⟩, e.map .plain⟩ with
  | some c => match c.instrs with
    | [a] => (toVal a).map (c.store, ·)
    | _ => none
  | none => none

/-- `EvalGlobals`: each global's initializer, then the global appended at the next address. -/
def evalGlobals (fuel : Nat) (dts : List DefType) :
    Store → ModuleInst → List Global → Option (Store × ModuleInst × List Val)
  | s, inst, [] => some (s, inst, [])
  | s, inst, g :: gs => do
    let (s₁, v) ← evalExpr fuel s inst g.init
    let (s', inst', vs) ← evalGlobals fuel dts
      { s₁ with globals := s₁.globals ++ [⟨g.type.close dts, v⟩] }
      { inst with globals := inst.globals ++ [s₁.globals.length] } gs
    pure (s', inst', v :: vs)

/-- `EvalExprs`: reference-valued expressions in order, the store threaded. -/
def evalRefs (fuel : Nat) (inst : ModuleInst) : Store → List Expr → Option (Store × List Ref)
  | s, [] => some (s, [])
  | s, e :: es => do
    let (s₁, v) ← evalExpr fuel s inst e
    let r ← asRef v
    let (s', rs) ← evalRefs fuel inst s₁ es
    pure (s', r :: rs)

/-- `EvalExprss`: lists of expressions in order, the store threaded. -/
def evalRefss (fuel : Nat) (inst : ModuleInst) :
    Store → List (List Expr) → Option (Store × List (List Ref))
  | s, [] => some (s, [])
  | s, es :: ess => do
    let (s₁, rs) ← evalRefs fuel inst s es
    let (s', rss) ← evalRefss fuel inst s₁ ess
    pure (s', rs :: rss)

/-- The evaluated store of `Module.Prepared` (before `allocModule`) and the initial values:
globals, then table initializers, then element expressions, one store threaded through all;
`none` on a failing initializer or one that allocates a function. -/
def prepareVals (fuel : Nat) (s : Store) (m : Module) (imports : List ExternVal) :
    Option (Store × List Val × List Ref × List (List Ref)) := do
  let (s₁, inst₁, gvals) ← evalGlobals fuel m.defTypes s (instZero s m imports) m.globals
  let (s₂, trefs) ← evalRefs fuel inst₁ s₁ (m.tables.map (·.init))
  let (s₃, erefs) ← evalRefss fuel inst₁ s₂ (m.elems.map (·.init))
  guard (Nat.beq s₃.funcs.length s.funcs.length)
  pure (s₃, gvals, trefs, erefs)

/-- `Module.Prepared` within `fuel` steps per initializer: `allocModule` over the evaluated store
with its original globals (the evaluated ones allocated once, X7). -/
def prepare (fuel : Nat) (s : Store) (m : Module) (imports : List ExternVal) :
    Option (Store × ModuleInst) := do
  let (s₃, gvals, trefs, erefs) ← prepareVals fuel s m imports
  pure (allocModule { s₃ with globals := s.globals } m imports gvals trefs erefs)

/-- Instantiate `m` in `s` with `imports` (3.0 `$instantiate`): `prepare`, then the
initialization code within `fuel` steps. `none` on a failing initializer, a trap or exhausted
fuel; import matching is checked separately. -/
def instantiate (fuel : Nat) (s : Store) (m : Module) (imports : List ExternVal) :
    Option (Store × ModuleInst) := do
  let (s₁, inst) ← prepare fuel s m imports
  let c ← run fuel ⟨s₁, ⟨[], inst⟩, (initCode m).map .plain⟩
  match c.instrs with
  | [] => some (c.store, inst)
  | _ => none

end FVA.Wasm.Exec.Ref
