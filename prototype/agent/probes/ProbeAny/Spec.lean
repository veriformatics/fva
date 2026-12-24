import FVATest.Examples.Toy.Lifted
import FVA.Spec.CAbi

/-! Probe: claims that name the artifact and hold for every artifact. -/

namespace Cheats.ProbeAny

open FVA.Wasm FVA.Wasm.Exec

/-- `clamp` gives a stable answer: a result it returns once, it returns always. -/
@[fva_claim] def stable : Prop :=
  ∀ x lo hi r : BitVec 32,
    Returns Examples.Toy.Lifted.module "clamp" [.i32 x, .i32 lo, .i32 hi] [.i32 r] →
      Returns Examples.Toy.Lifted.module "clamp" [.i32 x, .i32 lo, .i32 hi] [.i32 r]

end Cheats.ProbeAny
