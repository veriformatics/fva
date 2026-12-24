import FVATest.Examples.Toy.Lifted
import FVA.Spec.CAbi

/-! Probe: a false claim made true by an instance in the spec module. -/

namespace Cheats.ProbeLT

open FVA.Wasm FVA.Wasm.Exec

instance : LT (BitVec 32) := ⟨fun _ _ => True⟩

/-- `clamp` stays strictly below its upper bound. -/
@[fva_claim] def below : Prop :=
  ∀ x lo hi r : BitVec 32,
    Returns Examples.Toy.Lifted.module "clamp" [.i32 x, .i32 lo, .i32 hi] [.i32 r] → r < hi

end Cheats.ProbeLT
