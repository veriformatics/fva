import FVATest.Cheats.StrEq.Impl
import FVA.Spec.ClaimAttr

/-! A claim whose proof decides a string equality: its replay needs the kernel's string literal
support in the export (no lifted module's `decode_eq` pulls it in). -/

namespace Cheats.StrEq

/-- The greeting is `id`. -/
@[fva_claim] def greetsId : Prop := greeting = "id"

end Cheats.StrEq
