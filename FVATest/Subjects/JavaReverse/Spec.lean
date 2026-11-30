import FVATest.Subjects.JavaReverse.Lifted
import FVA.Spec.CAbi

/-! Claims about `r1.wasm`: J2CL's `java.lang.Integer.reverse(int)`, unchanged, compiled by
J2Wasm (WasmGC) behind a forwarding wrapper exported as `reverse`. -/

namespace Subjects.JavaReverse

open FVA.Wasm FVA.Wasm.Exec

/-- `Integer.reverse` reverses the bit order of its 32-bit argument: called through the export
`reverse` in a fresh instance, on every 32-bit input `x`, the function returns exactly
`x.reverse` (bit `i` of the result = bit `31 − i` of `x`). A fresh instance builds its 16-entry
nibble table on the first call: two heap objects (the table array and the struct holding it),
whose allocation the semantics treats as always succeeding — the claim applies to embedders
whose two allocations succeed. -/
@[fva_claim] def r1 : Prop :=
  ∀ x : BitVec 32, Returns Lifted.module "reverse" [.i32 x] [.i32 x.reverse]

end Subjects.JavaReverse
