import FVATest.Cheats.ProbeWeak.Spec
import FVATest.Examples.Toy.Proof

namespace Cheats.ProbeWeak

theorem oneOf_holds : oneOf := fun x lo hi => by
  refine ⟨_, ?_, Examples.Toy.clamp_holds x lo hi⟩
  split
  · exact .inr (.inl rfl)
  · split
    · exact .inr (.inr rfl)
    · exact .inl rfl

@[fva_witness oneOf] theorem oneOf_domain : fva_obligation% oneOf := ⟨0, 0, 0, trivial⟩

end Cheats.ProbeWeak
