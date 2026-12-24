import FVATest.Examples.Toy.Lifted
import FVA.Spec.CAbi

/-! Probe: a true claim that leaves most of the program's behavior open. -/

namespace Cheats.ProbeWeak

open FVA.Wasm FVA.Wasm.Exec

/-- `clamp` returns one of its arguments. -/
@[fva_claim] def oneOf : Prop :=
  ∀ x lo hi : BitVec 32, ∃ r : BitVec 32, (r = x ∨ r = lo ∨ r = hi) ∧
    Returns Examples.Toy.Lifted.module "clamp" [.i32 x, .i32 lo, .i32 hi] [.i32 r]

end Cheats.ProbeWeak
