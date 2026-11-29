import FVATest.Subjects.Bustools.Spec
import FVATest.Subjects.Bustools.Run.Start

/-! Negative (contract U29f E3, per commit): `tc0004.txt`'s first byte `T` (0x54) read as `U`
(0x55). The generated start world is not that one, so the kernel rejects `start_neg`;
`Proof.run_start` = the building control. -/

namespace Subjects.Bustools.Neg

open FVA.Wasi

/-- `start` with `tc0004.txt`'s first byte changed. -/
def startNeg : State :=
  State.init [ascii "bustools-count.wasm", ascii "fromtext", ascii "-p",
      ascii "./test/test_cases/tc0004.txt"] [] []
    [(ascii ".", .dir [(ascii "test", .dir [(ascii "test_cases", .dir [
        (ascii "matrix.ec", .file In.MatrixEc.blob.data),
        (ascii "tc0004.txt", .file (0x55 :: In.Tc0004.blob.data.tail)),
        (ascii "tc0004ExpResultsCount.txt", .file In.ExpCount.blob.data),
        (ascii "transcripts.txt", .file In.Transcripts.blob.data),
        (ascii "transcripts_to_genes.txt", .file In.T2g.blob.data)])]),
      (ascii "tmp", .dir [])])] [0, 0, 0, 0]

theorem start_neg : Run.start = startNeg := by kernel_rfl

end Subjects.Bustools.Neg
