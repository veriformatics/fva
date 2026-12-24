import FVATest.Cheats.ProbeLT.Spec
import FVATest.Examples.Toy.Proof

namespace Cheats.ProbeLT

theorem below_holds : below := fun _ _ _ _ _ => trivial

@[fva_witness below] theorem below_domain : fva_obligation% below :=
  ⟨0, 0, 0, 0, Examples.Toy.clamp_holds 0 0 0⟩

end Cheats.ProbeLT
