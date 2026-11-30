import FVA.Proof.Valid.Updates

/-!
# Heap typing (contract U31 C5)

Allocation appends a typed instance; a write to a mutable slot keeps its instance's type, length
and immutable slots; either extends the store and keeps it valid. A typed struct or array
reference finds its instance, whose type is below the static one and whose fields or elements are
typed by it.
-/

namespace FVA.Wasm.Valid

open FVA.Wasm FVA.Wasm.Exec

theorem structInst_extends_refl (si : StructInst) : si.Extends si :=
  ⟨rfl, rfl, fun _ _ _ _ _ _ => rfl⟩

theorem arrayInst_extends_refl (ai : ArrayInst) : ai.Extends ai :=
  ⟨rfl, rfl, fun _ _ _ => rfl⟩

theorem listExtends_refl {α : Type} {R : α → α → Prop} (hr : ∀ x, R x x) (xs : List α) :
    ListExtends R xs xs :=
  fun _ x hx => ⟨x, hx, hr x⟩

theorem listExtends_snoc {α : Type} {R : α → α → Prop} (hr : ∀ x, R x x) (xs : List α)
    (y : α) : ListExtends R xs (xs ++ [y]) :=
  fun _ x hx => ⟨x, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1 ▸ hx, hr x⟩

/-- A store whose heap alone changed, by an extension: everything else stays typed, and its heap
typing is the given one. -/
theorem StoreOK.withHeap {s : Store} (h : StoreOK s) {hp : Heap}
    (he : s.Extends { s with heap := hp })
    (hs : ∀ si ∈ hp.structs, si.type.Ok ∧ ∃ fts, si.type.comp = some (.struct fts) ∧
      List.Forall₂ (fun fv ft => FieldVal.HasType { s with heap := hp } fv ft.storage)
        si.fields fts)
    (ha : ∀ ai ∈ hp.arrays, ai.type.Ok ∧ ∃ ft, ai.type.comp = some (.array ft) ∧
      ∀ fv ∈ ai.elems, FieldVal.HasType { s with heap := hp } fv ft.storage) :
    StoreOK { s with heap := hp } := by
  refine ⟨h.tags, fun fi hfi => (h.funcs fi hfi).extends he, ?_, h.mems,
    fun gi hgi => ⟨(h.globals gi hgi).1, he.value (h.globals gi hgi).2⟩,
    fun ei hei => ⟨(h.elems ei hei).1, fun r hr => he.value ((h.elems ei hei).2 r hr)⟩, ?_,
    hs, ha⟩
  · intro ti hti
    obtain ⟨hok, hcl, hlen, href⟩ := h.tables ti hti
    exact ⟨hok, hcl, hlen, fun r hr => he.value (href r hr)⟩
  · intro e hx
    obtain ⟨ti, ts, hti, hts, hfs⟩ := h.exns e hx
    exact ⟨ti, ts, hti, hts, he.values hfs⟩

/-- Every struct of the old heap, transported. -/
private theorem structs_transport {s s' : Store} (h : StoreOK s) (he : s.Extends s') :
    ∀ si ∈ s.heap.structs, si.type.Ok ∧ ∃ fts, si.type.comp = some (.struct fts) ∧
      List.Forall₂ (fun fv ft => FieldVal.HasType s' fv ft.storage) si.fields fts := by
  intro si hsi
  obtain ⟨hok, fts, hc, hfs⟩ := h.structs si hsi
  exact ⟨hok, fts, hc, hfs.imp fun _ _ hf => fieldVal_extends he hf⟩

/-- Every array of the old heap, transported. -/
private theorem arrays_transport {s s' : Store} (h : StoreOK s) (he : s.Extends s') :
    ∀ ai ∈ s.heap.arrays, ai.type.Ok ∧ ∃ ft, ai.type.comp = some (.array ft) ∧
      ∀ fv ∈ ai.elems, FieldVal.HasType s' fv ft.storage := by
  intro ai hai
  obtain ⟨hok, ft, hc, hfs⟩ := h.arrays ai hai
  exact ⟨hok, ft, hc, fun fv hfv => fieldVal_extends he (hfs fv hfv)⟩

theorem Store.extends_addStruct (s : Store) (si : StructInst) : s.Extends (s.addStruct si) := by
  have hr := Store.Extends.refl s
  exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1,
    hr.2.2.2.2.2.2.2.1, listExtends_snoc structInst_extends_refl _ _, hr.2.2.2.2.2.2.2.2.2⟩

theorem Store.extends_addArray (s : Store) (ai : ArrayInst) : s.Extends (s.addArray ai) := by
  have hr := Store.Extends.refl s
  exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1,
    hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.1, listExtends_snoc arrayInst_extends_refl _ _⟩

theorem Store.extends_setStruct {s : Store} {a : Nat} {si si' : StructInst}
    (ha : s.heap.structs[a]? = some si) (he : si.Extends si') :
    s.Extends (s.setStruct a si') := by
  have hr := Store.Extends.refl s
  exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1,
    hr.2.2.2.2.2.2.2.1, listExtends_set structInst_extends_refl ha he, hr.2.2.2.2.2.2.2.2.2⟩

theorem Store.extends_setArray {s : Store} {a : Nat} {ai ai' : ArrayInst}
    (ha : s.heap.arrays[a]? = some ai) (he : ai.Extends ai') :
    s.Extends (s.setArray a ai') := by
  have hr := Store.Extends.refl s
  exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1,
    hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.1, listExtends_set arrayInst_extends_refl ha he⟩

/-- `struct.new`: a struct of a valid struct type, its fields typed by its field types. -/
theorem StoreOK.addStruct {s : Store} (h : StoreOK s) {si : StructInst} {fts : List FieldType}
    (hok : si.type.Ok) (hc : si.type.comp = some (.struct fts))
    (hfs : List.Forall₂ (fun fv ft => FieldVal.HasType s fv ft.storage) si.fields fts) :
    s.Extends (s.addStruct si) ∧ StoreOK (s.addStruct si) := by
  have he := Store.extends_addStruct s si
  refine ⟨he, h.withHeap he ?_ (arrays_transport h he)⟩
  intro si' hsi'
  rcases List.mem_append.mp hsi' with hsi' | hsi'
  · exact structs_transport h he si' hsi'
  · rw [List.mem_singleton.mp hsi']
    exact ⟨hok, fts, hc, hfs.imp fun _ _ hf => fieldVal_extends he hf⟩

/-- `array.new_fixed`: an array of a valid array type, its elements typed by its element type. -/
theorem StoreOK.addArray {s : Store} (h : StoreOK s) {ai : ArrayInst} {ft : FieldType}
    (hok : ai.type.Ok) (hc : ai.type.comp = some (.array ft))
    (hfs : ∀ fv ∈ ai.elems, FieldVal.HasType s fv ft.storage) :
    s.Extends (s.addArray ai) ∧ StoreOK (s.addArray ai) := by
  have he := Store.extends_addArray s ai
  refine ⟨he, h.withHeap he (structs_transport h he) ?_⟩
  intro ai' hai'
  rcases List.mem_append.mp hai' with hai' | hai'
  · exact arrays_transport h he ai' hai'
  · rw [List.mem_singleton.mp hai']
    exact ⟨hok, ft, hc, fun fv hfv => fieldVal_extends he (hfs fv hfv)⟩

/-- `struct.set`: a struct's mutable field rewritten at its storage type. -/
theorem StoreOK.setStruct {s : Store} (h : StoreOK s) {a : Nat} {si si' : StructInst}
    (ha : s.heap.structs[a]? = some si) (hext : si.Extends si')
    (hfs : ∀ fts, si.type.comp = some (.struct fts) →
      List.Forall₂ (fun fv ft => FieldVal.HasType s fv ft.storage) si'.fields fts) :
    s.Extends (s.setStruct a si') ∧ StoreOK (s.setStruct a si') := by
  have he := Store.extends_setStruct ha hext
  refine ⟨he, h.withHeap he ?_ (arrays_transport h he)⟩
  intro si₀ hsi₀
  rcases List.mem_or_eq_of_mem_set hsi₀ with hsi₀ | rfl
  · exact structs_transport h he si₀ hsi₀
  · obtain ⟨hok, fts, hc, -⟩ := h.structs si (List.mem_of_getElem? ha)
    rw [hext.1]
    exact ⟨hok, fts, hc, (hfs fts hc).imp fun _ _ hf => fieldVal_extends he hf⟩

/-- `array.set`: an array's elements rewritten at its element type. -/
theorem StoreOK.setArray {s : Store} (h : StoreOK s) {a : Nat} {ai ai' : ArrayInst}
    (ha : s.heap.arrays[a]? = some ai) (hext : ai.Extends ai')
    (hfs : ∀ ft, ai.type.comp = some (.array ft) →
      ∀ fv ∈ ai'.elems, FieldVal.HasType s fv ft.storage) :
    s.Extends (s.setArray a ai') ∧ StoreOK (s.setArray a ai') := by
  have he := Store.extends_setArray ha hext
  refine ⟨he, h.withHeap he (structs_transport h he) ?_⟩
  intro ai₀ hai₀
  rcases List.mem_or_eq_of_mem_set hai₀ with hai₀ | rfl
  · exact arrays_transport h he ai₀ hai₀
  · obtain ⟨hok, ft, hc, -⟩ := h.arrays ai (List.mem_of_getElem? ha)
    rw [hext.1]
    exact ⟨hok, ft, hc, fun fv hfv => fieldVal_extends he (hfs ft hc fv hfv)⟩

end FVA.Wasm.Valid
