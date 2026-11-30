import FVATest.Subjects.EdgerCpm.LoaderSetup
import FVA.Proof.Exec.Instantiate

namespace Subjects.EdgerCpm.Existence

open FVA.Wasm FVA.Wasm.Exec FVA.Wasm.Exec.Ref

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

/-- The prepared store + initial values (3.0 `$instantiate`: the globals, then the element
expressions, one store threaded through them). -/
noncomputable def prepared? : Option (Store × List Val × List Ref × List (List Ref)) :=
  prepareVals 100 env Lifted.module imports

theorem prepared_some : prepared?.isSome := by decide +kernel
noncomputable def prepared : Store × List Val × List Ref × List (List Ref) :=
  prepared?.get prepared_some

/-- By `Prod.eta` rewrites: elaborating `(Option.some_get prepared_some).symm` against the tuple
directly makes the unifier evaluate the whole preparation (> 24 GiB in 70 s). -/
theorem prepared_eq : prepareVals 100 env Lifted.module imports =
    some (prepared.1, prepared.2.1, prepared.2.2.1, prepared.2.2.2) := by
  rw [Prod.eta prepared.2.2, Prod.eta prepared.2, Prod.eta prepared]
  exact (Option.some_get prepared_some).symm

noncomputable def globalValues : List Val := prepared.2.1
noncomputable def elementValues : List (List Ref) := prepared.2.2.2

noncomputable def allocation : Store × ModuleInst :=
  allocModule env Lifted.module imports globalValues [] elementValues

/-- The prepared allocation is `allocation`: preparation changes no store part but the globals
it appends, and edgeR.so defines no table. -/
theorem allocation_eq : allocModule { prepared.1 with globals := env.globals } Lifted.module
    imports prepared.2.1 prepared.2.2.1 prepared.2.2.2 = allocation := by
  kernel_rfl

end Subjects.EdgerCpm.Existence
