import FVA.Proof.Lib

/-!
# `FVA.Proof.Lib` from a consumer's import (D125, D126)

A consumer proof imports `FVA.Proof.Lib` alone. Blocks a wasi-sdk -O2 float function starts with
`f32.const`/`f64.const` step by the `wasm_step` + `wasm_access` sets, as integer constants do;
`NoHost` names the host-free semantics `instantiable_alloc` takes.
-/

namespace FVA.Wasm.Exec.Ref

open FVA.Wasm FVA.Wasm.Exec

/-- `f64.const 1.0`, `f32.const 1.0` (IEEE bits). -/
def floatHead : List AInstr :=
  [.plain (.fconst .w64 4607182418800017408), .plain (.fconst .w32 1065353216)]

example (s : Store) (f : Frame) : seq s f [] floatHead = .final := by
  simp only [floatHead, wasm_step]
example (s : Store) (f : Frame) : seqUnique false s f [] floatHead = true := by
  simp only [floatHead, wasm_step]
example : seqTraps floatHead = false := by
  simp only [floatHead, wasm_step]
example : seqThrow [] floatHead = none := by
  simp only [floatHead, wasm_step]
example (s : Store) (f : Frame) : seqAccess s f [] floatHead = none := by
  simp only [floatHead, wasm_access, wasm_step]

example (m : Module) (hi : m.imports = []) (hg : m.globals = []) (ht : m.nullTables = true)
    (he : m.elems = []) (hd : m.datas = []) (hs : m.start = none) :
    ∃ s inst, Instance m NoHost s inst :=
  instantiable_alloc hi hg ht he hd hs NoHost

end FVA.Wasm.Exec.Ref
