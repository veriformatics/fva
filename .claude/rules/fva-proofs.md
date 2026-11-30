---
paths:
  - "FVA/Proof/**"
  - "FVATest/Subjects/**"
---

# Proof elaboration

- A fact about a computed value (`decide +kernel`, `kernel_rfl`, `x?.get h` of a run) → state and prove it so the elaborator unifies syntactically: `Prod.eta` rewrites for tuple shapes, `Option.some_get` against the bare value. A proof term elaborated against an unfolded or componentwise form makes the elaborator's defeq evaluate the computation, without the kernel's sharing (a 43-initializer preparation: > 24 GiB in 70 s, `FVATest/Subjects/EdgerCpm/LoaderValues.lean`).
- `numResults`' match congruence lemmas (realized on demand by `fun_cases` and `simp only [numResults]`) live in `FVA.Proof.Exec.ConstNumeric`: a module unfolding `numResults` by cases imports it, directly or through `FVA.Proof.Valid.Numeric`. Two modules realizing them apart fail on a joint import (`environment already contains …_sparseCasesOn_N`).
