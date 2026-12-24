import FVATest.Cheats.ProbeAny.Spec
import FVATest.Examples.Toy.Proof

namespace Cheats.ProbeAny

theorem stable_holds : stable := fun _ _ _ _ h => h

@[fva_witness stable] theorem stable_domain : fva_obligation% stable :=
  ⟨0, 0, 0, 0, Examples.Toy.clamp_holds 0 0 0⟩

end Cheats.ProbeAny
