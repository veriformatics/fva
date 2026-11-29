import FVATest.Cheats.StrEq.Spec

/-! Proof of the greeting claim, by the kernel's evaluation. -/

theorem Cheats.StrEq.greetsId_holds : Cheats.StrEq.greetsId := by
  unfold Cheats.StrEq.greetsId
  decide +kernel
