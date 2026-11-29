import FVATest.Subjects.WasiGc.Spec
import FVATest.Subjects.WasiGc.Run.Run
import FVATest.Subjects.WasiGc.Run.Valid
import FVA.Proof.Lib.Witness

/-! Proof of `countsGC` through `fva checkpoint`'s modules (U29d I10; `checkpoints` writes them
into `Run/`): `Run.launches` = the claim's first conjunct, `Run.run_eq` = the run from the
generated start world to `Run.final`, and `launch_sysMust` carries its exit to every launch. The
same proof, renamed, is the fresh-project recipe's (`recipe`). -/

namespace Subjects.WasiGc

open FVA.Wasm FVA.Wasm.Exec FVA.Wasm.Exec.Machine FVA.Wasi

/-- The generated start world is the claim's. -/
theorem run_start : Run.start = start := by kernel_rfl

theorem countsGC_ofRun : countsGC := by
  refine ⟨Run.launches, fun c mem hl => ?_⟩
  have hex : ((world Lifted.module 0).restrict (E Lifted.module 0)).exited = State.exited := rfl
  have he : ((world Lifted.module 0).restrict (E Lifted.module 0)).exited Run.final.1 = some 0 := by
    rw [hex]; decide +kernel
  have ho : Run.final.1.stdout = report seq := by decide +kernel
  rw [← run_start]
  exact launch_sysMust Run.inst_eq Run.start_export Run.memory_export Run.run_eq
    (sysMust_exited he ⟨Run.final.1, _, rfl, ho⟩) c mem hl

/-- The domain is inhabited (U37): the launch the claim's first conjunct proves. -/
@[fva_witness countsGC] theorem countsGC_domainRun : fva_obligation% countsGC :=
  countsGC_ofRun.1

end Subjects.WasiGc
