import FVA.Impl.Exec.Prepare

/-!
# Numeric operators are no constant instructions

The one module whose proof unfolds `numResults` by cases ahead of `FVA.Proof.Valid.Numeric`, which
imports it: two modules realizing `numResults`' match congruence lemmas apart clash when imported
together (their `_sparseCasesOn` auxiliaries share a name), so the realization lives here once.
-/

namespace FVA.Wasm.Exec.Ref

open FVA.Wasm FVA.Wasm.Exec

theorem numResults_notConst {i : Instr} {args : List Val} {r : Option Val}
    (hr : r ∈ numResults i args) : isConstInstr i = false := by
  fun_cases numResults i args <;> simp only [numResults, Set.mem_empty_iff_false] at hr
  all_goals rfl

end FVA.Wasm.Exec.Ref
