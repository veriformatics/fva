import FVATest.Subjects.Bustools.Spec
import FVATest.Subjects.Bustools.Run.Start

/-! The per-commit proofs (contract U29f): the import claim (the lifted module's import list,
compared by the kernel) and `run_start` (the checkpoint generator's start world = the claim's
`start`). `ProofRun` = the whole run's proof of `fromtext`, built on the schedule alone. -/

namespace Subjects.Bustools

theorem wasiImports_holds : wasiImports := by
  unfold wasiImports
  decide +kernel

/-- `fva checkpoint`'s start world (`Run.start`) is the claim's `start`. -/
theorem run_start : Run.start = start := by kernel_rfl

end Subjects.Bustools
