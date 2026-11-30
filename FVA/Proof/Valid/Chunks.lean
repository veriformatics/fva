import FVA.Proof.Valid.Validator

/-!
# Validation in chunks (proof tooling)

The kernel's evaluation of `validate` on a large module outgrows memory as one declaration (a
627 KB module: 24 GB in 4 min), so a generated proof checks the function bodies in chunks of
`(funcs.drop a).take n`, each its own declaration, and the remaining checks once
(`validateShell`); `valid_of_chunks` assembles `ModuleValid`.
-/

namespace FVA.Wasm.Valid

open FVA.Wasm

/-- `validate` without the function bodies. -/
def validateShell (m : Module) : Bool :=
  let dts := m.defTypes
  let C := moduleContext m
  let C' := { C with globals := importGlobals dts m.imports }
  Check.typesSeq m.types 0 && m.defTypes.all (fun d => Check.memberOk d.group d.idx) &&
    Nat.ble C.mems.length 1 &&
  m.imports.all (fun im => Check.importDesc C im.desc) &&
  m.tags.all (fun t => Check.tagType C t.type) &&
  Check.globals C' dts m.globals &&
  m.mems.all (Check.limits (2 ^ 16)) &&
  m.tables.all (fun t => Check.limits (2 ^ 32 - 1) t.type.limits &&
    Check.heapSrc dts.length t.type.elem.heap &&
    Check.constExpr C' t.init [.ref (t.type.elem.close dts)]) &&
  m.elems.all (fun e => Check.heapSrc dts.length e.type.heap &&
    e.init.all (fun ex => Check.constExpr C ex [.ref (e.type.close dts)]) &&
    Check.elemMode C (e.type.close dts) e.mode) &&
  m.datas.all (fun d => Check.dataMode C d.mode) &&
  m.elems.all (fun e => Nat.blt e.init.length (2 ^ 32)) &&
  m.datas.all (fun d => Nat.blt d.init.length (2 ^ 32)) &&
  (match m.start with
    | none => true
    | some x => match C.funcType x with
      | some ⟨[], []⟩ => true
      | _ => false) &&
  m.exports.all (fun ex => Check.exportDesc C ex.desc) &&
  Check.distinct (m.exports.map (·.name))

theorem validate_of_shell {m : Module} (hs : validateShell m = true)
    (hf : m.funcs.all (Check.func (moduleContext m)) = true) : validate m = true := by
  simp only [validateShell, Bool.and_eq_true] at hs
  simp only [validate, Bool.and_eq_true, hf, and_true]
  tauto

/-- The elements from index `a` on satisfy `p`, given the chunk of `n` from `a` and the rest from
`a + n`. -/
theorem all_drop_of {α : Type} {p : α → Bool} {l : List α} (a n : Nat)
    (h : ((l.drop a).take n).all p = true) (k : (l.drop (a + n)).all p = true) :
    (l.drop a).all p = true := by
  rw [← List.take_append_drop n (l.drop a), List.all_append, h, List.drop_drop, k]
  rfl

/-- A module is valid once its shell checks pass and its function bodies do, from index 0 on. -/
theorem valid_of_chunks {m : Module} (hs : validateShell m = true)
    (hf : (m.funcs.drop 0).all (Check.func (moduleContext m)) = true) : ModuleValid m :=
  validate_sound (validate_of_shell hs (by simpa using hf))

end FVA.Wasm.Valid
