import FVATest.Subjects.JavaReverse.Proof
/-! Negative: the result is pinned to the shipped code's. Claiming that `reverse` returns its
argument unchanged (witness `x = 1`: the code returns `0x80000000`) along `r1`'s proof path must not
prove: the closing equation `[compose 1] = [1]` is false, and the kernel rejects it. -/
namespace Subjects.JavaReverse.Neg
open FVA.Wasm FVA.Wasm.Exec FVA.Wasm.Exec.Ref Subjects.JavaReverse
theorem ident_neg : Returns Lifted.module "reverse" [.i32 1#32] [.i32 1#32] := by
  refine ⟨fun H => ⟨_, _, instance_self H⟩, ?_⟩
  intro H s inst h
  have ha := instance_eq h
  rw [alloc_eq] at ha
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha
  obtain ⟨s', hr⟩ := run_eq 1#32
  refine ⟨0, rfl, ⟨_, ⟨[.num .i32], [.num .i32]⟩, rfl, rfl, .cons trivial .nil⟩, ?_⟩
  exact must_returned_of_runDet hr (show [Val.i32 (compose 1#32)] = [Val.i32 1#32] by kernel_rfl)
end Subjects.JavaReverse.Neg
