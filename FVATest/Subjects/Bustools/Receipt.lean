import FVATest.Subjects.Bustools.Spec
import FVATest.Subjects.Bustools.Run.Run
import FVATest.Subjects.Bustools.Run.Valid

/-! The scheduled replay's root (U29d I8): the import claim's proof carries fromtext's whole run
(`Run.run_eq`: every leaf) and its launch (`Run.launches`: validation + instantiation), so the
scheduled `fva trust` replays each of them in every run-set kernel. U29f's claim (exit 0 ∧ the
exact stdout) replaces this receipt. Built on the schedule alone. -/

namespace Subjects.Bustools

theorem wasiImports_receipt : wasiImports := by
  have _run := Run.run_eq
  have _launch := Run.launches
  unfold wasiImports
  decide +kernel

end Subjects.Bustools
