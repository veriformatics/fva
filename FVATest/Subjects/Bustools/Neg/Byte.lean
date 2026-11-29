import FVATest.Subjects.Bustools.Run.Run
import FVATest.Subjects.Bustools.Out

/-! Negative (contract U29f E3, scheduled: it needs the whole run): `Out`'s first byte `B` (0x42)
read as `C` (0x43). The run's stdout is not that one, so the kernel rejects `out_neg`;
`ProofRun`'s `ho` = the building control. -/

namespace Subjects.Bustools.Neg

open FVA.Wasi

theorem out_neg : Run.final.1.stdout = 0x43 :: Out.blob.data.tail := by kernel_rfl

end Subjects.Bustools.Neg
