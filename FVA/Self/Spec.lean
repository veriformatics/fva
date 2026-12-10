import FVA.Spec.Binary.Module
import FVA.Spec.Claims
import FVA.Spec.ClaimAttr
import FVA.Spec.Exec.Instantiate
import FVA.Spec.Trust
import FVA.Spec.Valid.Soundness
import FVA.Impl.Decode
import FVA.Impl.Exec.Prepare
import FVA.Impl.Valid
import FVA.Impl.Numerics.Float
import FVA.Trust.Verdict
import FVA.Impl.Cert.Sort
import FVA.Impl.Cert.Compile
import FvaRecheck.Policy
import FvaRecheck.Rules

/-!
# FVA's guarantees about itself (the self package's claims)

Each claim relates a verified implementation (`FVA.Impl.*`, `FVA.Trust.verdict`, the shared
re-check's `FvaRecheck.Policy` + `FvaRecheck.Rules`: the subjects) to the reviewed-once spec
(`FVA.Spec.*`, `FvaRecheck.Spec*`: the base). `fva trust` on this module is the gate's
self-verification check (contract U7 S1); the proofs live in `FVA.Self.Proof`.
-/

namespace FVA.Self

open FVA.Wasm FVA.Wasm.Binary FVA.Wasm.Exec FVA.Wasm.Num

/-- Every module the decoder returns is the one the binary grammar assigns the bytes. -/
@[fva_claim] def DecodeSound : Prop :=
  ∀ (b : List UInt8) (m : Module), Decode.decode (pack b) b.length = .ok m → ModuleB m b

/-- The decoder returns the module of every encoding in the supported profile. -/
@[fva_claim] def DecodeComplete : Prop :=
  ∀ (b : List UInt8) (m : Module), ModuleB m b → Decode.decode (pack b) b.length = .ok m

/-- Every step of the reference stepper is a step of the execution semantics. -/
@[fva_claim] def StepSound : Prop :=
  ∀ (H : HostSem) (c c' : Config), Ref.step c = some c' → Step H c c'

/-- A stepper run that stops reaches a final configuration through semantic steps. -/
@[fva_claim] def RunSound : Prop :=
  ∀ (H : HostSem) (n : Nat) (c c' : Config), Ref.run n c = some c' →
    Steps H c c' ∧ ∃ o, Final c' o

/-- A deterministic run's final states satisfy every postcondition they satisfy along all
executions (total correctness from one run). -/
@[fva_claim] def RunDetMust : Prop :=
  ∀ (H : HostSem) (Q : Outcome → Prop) (n : Nat) (c c' : Config), Ref.runDet n c = some c' →
    (∀ o, Final c' o → Q o) → Must H Q c

/-- With matching imports, the instantiation the implementation computes is the spec's. -/
@[fva_claim] def InstantiateSound : Prop :=
  ∀ (H : HostSem) (fuel : Nat) (s s' : Store) (m : Module) (imports : List ExternVal)
    (inst : ModuleInst), ImportsMatch s m imports →
      Ref.instantiate fuel s m imports = some (s', inst) → Instantiated H m s imports s' inst

/-- Float addition (binary32 and binary64): the implementation's result is one the IEEE spec
allows. -/
@[fva_claim] def FaddSound : Prop :=
  ∀ F ∈ [f32fmt, f64fmt], ∀ z₁ z₂ : FVal, z₁.WF F → z₂.WF F → Impl.fadd F z₁ z₂ ∈ fadd F z₁ z₂

/-- Float multiplication (binary32 and binary64). -/
@[fva_claim] def FmulSound : Prop :=
  ∀ F ∈ [f32fmt, f64fmt], ∀ z₁ z₂ : FVal, z₁.WF F → z₂.WF F → Impl.fmul F z₁ z₂ ∈ fmul F z₁ z₂

/-- Float division (binary32 and binary64). -/
@[fva_claim] def FdivSound : Prop :=
  ∀ F ∈ [f32fmt, f64fmt], ∀ z₁ z₂ : FVal, z₁.WF F → z₂.WF F → Impl.fdiv F z₁ z₂ ∈ fdiv F z₁ z₂

/-- The trust verdict passes exactly when the reviewed verdict spec holds. -/
@[fva_claim] def VerdictCorrect : Prop :=
  ∀ r : FVA.Trust.Report, FVA.Trust.verdict r = .pass ↔ FVA.Trust.Pass r

/-- The shared re-check's policy evaluator passes exactly the run lists its reviewed acceptance
rule passes, for every policy (fva's, fvdep's and fvapi's included). -/
@[fva_claim] def RecheckPolicyCorrect : Prop :=
  ∀ (p : FvaRecheck.Policy) (sel : List String) (runs : List FvaRecheck.Run),
    FvaRecheck.Policy.eval p sel runs = true ↔ FvaRecheck.Pass p sel runs

/-- The shared re-check's canary evaluator passes exactly what the reviewed coverage rule
passes. -/
@[fva_claim] def RecheckCoveredCorrect : Prop :=
  ∀ (sel bad : List String) (known : List (String × String)) (runs : List FvaRecheck.CanaryRun),
    FvaRecheck.covered sel bad known runs = true ↔ FvaRecheck.Covered sel bad known runs

/-- The shared re-check's classifier gives every kernel run the status the reviewed status rules
assign it. -/
@[fva_claim] def RecheckClassifyCorrect : Prop :=
  ∀ (re : FvaRecheck.Search) (rules : List FvaRecheck.Rule) (o : FvaRecheck.Obs),
    FvaRecheck.Classify re rules o (FvaRecheck.classify re rules o)

/-- The sorted-integers certificate checker accepts only outputs in relation `SortedPerm`. -/
@[fva_claim] def CertSortSound : Prop :=
  ∀ i o : FVA.Cert.Blob, FVA.Cert.SortedPerm.check i o = true →
    FVA.Cert.Accepted FVA.Cert.SortedPerm i o

/-- The toy compiler's certificate checker accepts only outputs in relation `Compiled`. -/
@[fva_claim] def CertCompileSound : Prop :=
  ∀ i o : FVA.Cert.Blob, FVA.Cert.Compiled.check i o = true →
    FVA.Cert.Accepted FVA.Cert.Compiled i o

/-- The validator accepts only modules the typing rules make valid. -/
@[fva_claim] def ValidateSound : Prop :=
  ∀ m : Module, FVA.Wasm.Valid.validate m = true → FVA.Wasm.Valid.ModuleValid m

/-- The validator accepts every module the typing rules make valid. -/
@[fva_claim] def ValidateComplete : Prop :=
  ∀ m : Module, FVA.Wasm.Valid.ModuleValid m → FVA.Wasm.Valid.validate m = true

/-- Validated modules never get stuck: every configuration reachable from a well-typed call of an
export of a module the validator accepts is well typed and final or steps. -/
@[fva_claim] def NeverStuck : Prop := FVA.Wasm.Valid.NeverStuck FVA.Wasm.Valid.validate

end FVA.Self
