import FVATest.Subjects.Bustools.Proof
import FVATest.Subjects.Bustools.Run.Run
import FVATest.Subjects.Bustools.Run.Valid
import FVA.Proof.Lib.Witness

/-! Proof of `fromtext` (contract U29f) through `fva checkpoint`'s modules: `Run.launches` = the
claim's first conjunct, `Run.run_eq` = the run from the generated start world to `Run.final`
(1,114,020 transitions), and `launch_sysMust` carries `_start`'s return with the exact stdout to
every launch. The scheduled replay's root: its export carries every segment theorem
(`scripts/check-receipt`), so each run-set kernel replays the whole run. -/

namespace Subjects.Bustools

open FVA.Wasm FVA.Wasm.Exec FVA.Wasm.Exec.Machine FVA.Wasi

theorem fromtext_proof : fromtext := by
  refine ⟨Run.launches, fun c mem h => ?_⟩
  have hl : ((world Lifted.module 0).restrict (E Lifted.module 0)).exited Run.final.1 = none := by
    kernel_rfl
  have hv : Run.final.2.abs.instrs = vals ([] : List Val) := by kernel_rfl
  have ho : Run.final.1.stdout = Out.blob.data := by kernel_rfl
  rw [← run_start]
  exact launch_sysMust Run.inst_eq Run.start_export Run.memory_export Run.run_eq
    (sysMust_returned hl hv ⟨Run.final.1, _, rfl, ho⟩) c mem h

/-- The domain is inhabited (U37): the launch the claim's first conjunct proves. -/
@[fva_witness fromtext] theorem fromtext_domain : fva_obligation% fromtext := fromtext_proof.1

end Subjects.Bustools
