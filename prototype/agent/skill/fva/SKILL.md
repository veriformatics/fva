---
name: fva
description: Formally verify a compiled program (C, C++, Rust, Zig → wasm) or certify a program's output with FVA: Lean proofs about the shipped .wasm bytes, checked by independent kernels, with a small human-reviewed spec. Use when asked to formally verify, prove correct, or check a verification claim of code in a repo.
---

# FVA (PROTOTYPE skill, D6)

Tools = the `fva` MCP server (`fva-mcp`); full recipes = resource `fva://guide` (AGENT.md): read it before the first claim.

## Flow

1. `fva_doctor` → fix every failed check first (each carries `fix`); never work around a `kernels` or `lean` mismatch.
2. Artifact: `fva_compile_c` (or the project's own build) → the `.wasm` = what gets verified; the source + compiler stay untrusted.
3. `fva_init <dir> --lib L --wasm f.wasm` → `L/Lifted.lean` (generated, never edited), `L/Spec.lean`, `L/Proof.lean`.
4. Requirements → `L/requirements.md` (`## <id>` each), drafted from README/issues/source for the user to approve.
5. Claims (`L/Spec.lean` + every project module it imports = the review surface a person reads; `fva_trust` counts it): `@[fva_claim] def …`, docstring = the requirement in plain words. Smallest spec that states the requirement: reuse FVA's claim forms (`Returns`, `ReturnsAfterWrite`, `CallWithin`); no restated implementation. Attack each claim before proving it (quantifiers, edge cases, premises that can hold together).
6. Proofs (`L/Proof.lean`): one theorem per claim + an `@[fva_witness]` theorem for each claim with binders or premises. `fva_build` until clean.
7. `fva_trust` = the verdict (pass | fail + [tags]). `lake build` success proves nothing.
8. Defect found → prove it on the artifact (`fva_call` for one concrete call); never weaken a claim silently.

## Report

Verdict + rc, the review surface (lines a person must read), each claim's attachment (artifact / accepted output), every requirement left weaker or open, any defect proven. Saved plain-English review: `fva_explain_saved` (regeneration = `fva explain`, needs signed-in codex). A PASS = proven, not reviewed: the user still reads `Spec.lean` (or the review desk) before calling it verified.
