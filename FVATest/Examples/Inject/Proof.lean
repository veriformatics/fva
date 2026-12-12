import FVATest.Examples.Inject.Spec
import FVATest.Examples.Mislabeled.Proof

/-! Proof of the injection fixture's claim: the mislabeled `clamp` returns `x`. -/

namespace Examples.Inject

theorem clamp_holds : clamp := Examples.Mislabeled.clamp_holds

/-! Input-domain witness (U37). -/

@[fva_witness clamp] theorem clamp_domain : fva_obligation% clamp := ⟨0, 0, 0, trivial⟩

end Examples.Inject
