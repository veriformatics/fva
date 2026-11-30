import FVA.Proof.Valid.InstantiateContext

namespace FVA.Wasm.Valid.InitProof

open FVA.Wasm FVA.Wasm.Exec

/-- Fresh store entries are checked against their initializer values; existing entries move
through the given extension, the prepared heap `hp` by its own typing; function typing uses
allocation metadata, not recursive StoreOK. -/
theorem alloc_store {s : Store} {hp : Heap} {m : Module} {imports : List ExternVal}
    (hv : ModuleValid m) (hm : ImportsMatch s m imports) (hs : StoreOK s)
    (gvals : List Val) (trefs : List Ref) (erefs : List (List Ref))
    (hext : s.Extends (allocModule { s with heap := hp } m imports gvals trefs erefs).1)
    (hg : List.Forall₂ (fun g v =>
      Val.HasType (allocModule { s with heap := hp } m imports gvals trefs erefs).1 v
        (g.type.close m.defTypes).val) m.globals gvals)
    (ht : List.Forall₂ (fun t r =>
      Val.HasType (allocModule { s with heap := hp } m imports gvals trefs erefs).1
        (.ref r) (.ref (t.type.elem.close m.defTypes))) m.tables trefs)
    (he : List.Forall₂ (fun e rs => ∀ r ∈ rs,
      Val.HasType (allocModule { s with heap := hp } m imports gvals trefs erefs).1
        (.ref r) (.ref (e.type.close m.defTypes))) m.elems erefs)
    (hstructs : ∀ si ∈ hp.structs, si.type.Ok ∧ ∃ fts, si.type.comp = some (.struct fts) ∧
      List.Forall₂ (fun fv ft => FieldVal.HasType
        (allocModule { s with heap := hp } m imports gvals trefs erefs).1 fv ft.storage)
        si.fields fts)
    (harrays : ∀ ai ∈ hp.arrays, ai.type.Ok ∧ ∃ ft, ai.type.comp = some (.array ft) ∧
      ∀ fv ∈ ai.elems, FieldVal.HasType
        (allocModule { s with heap := hp } m imports gvals trefs erefs).1 fv ft.storage) :
    StoreOK (allocModule { s with heap := hp } m imports gvals trefs erefs).1 := by
  have hd := defTypes_closed hv.types
  obtain ⟨C, hinst, hctx⟩ := alloc_instance (s := { s with heap := hp }) hv hm gvals trefs erefs
    hg.length_eq ht.length_eq he.length_eq
  constructor
  · intro ti hti
    change ti ∈ s.tags ++ m.tags.map _ at hti
    rcases List.mem_append.mp hti with hti | hti
    · exact hs.tags ti hti
    · obtain ⟨t, htm, rfl⟩ := List.mem_map.mp hti
      obtain ⟨ts, hts⟩ := hv.tags t htm
      simp only [Context.typeAt, Option.bind_eq_some_iff] at hts
      obtain ⟨dt, hdt, hexp⟩ := hts
      change m.defTypes[t.type]? = some dt at hdt
      refine ⟨?_, ts, ?_⟩
      · rw [defTypes_getD hdt]
        exact hd dt (List.mem_of_getElem? hdt)
      · rw [defTypes_getD hdt]
        exact hexp
  · intro fi hfi
    change fi ∈ s.funcs ++ m.funcs.map _ at hfi
    rcases List.mem_append.mp hfi with hfi | hfi
    · exact (hs.funcs fi hfi).extends hext
    · obtain ⟨fn, hfn, rfl⟩ := List.mem_map.mp hfi
      obtain ⟨dt, hft⟩ := hv.funcs fn hfn
      have hdt : m.defTypes[fn.type]? = some dt := hft.1
      have hcode := FuncT.transport hft hctx (fun _ hx => by simp [moduleContext] at hx)
      refine ⟨?_, C, hinst, ?_⟩
      · rw [defTypes_getD hdt]
        exact defTypes_ok hv.types hv.groups dt (List.mem_of_getElem? hdt)
      · rw [defTypes_getD hdt]
        exact hcode
  · intro ti hti
    change ti ∈ s.tables ++ (m.tables.zip trefs).map _ at hti
    rcases List.mem_append.mp hti with hti | hti
    · obtain ⟨htt, hcl, hlen, hvals⟩ := hs.tables ti hti
      exact ⟨htt, hcl, hlen, fun r hr => hext.value (hvals r hr)⟩
    · obtain ⟨⟨tt, r₀⟩, hpair, rfl⟩ := List.mem_map.mp hti
      have htt := (List.of_mem_zip hpair).1
      obtain ⟨hok, hsrc, -, -⟩ := hv.tables tt htt
      refine ⟨hok, closed_closeHeap hd hsrc, List.length_replicate, ?_⟩
      intro r hr
      rw [(List.mem_replicate.mp hr).2]
      exact List.forall₂_zip ht hpair
  · intro mi hmi
    change mi ∈ s.mems ++ m.mems.map _ at hmi
    rcases List.mem_append.mp hmi with hmi | hmi
    · exact hs.mems mi hmi
    · obtain ⟨lim, hlim, rfl⟩ := List.mem_map.mp hmi
      exact hv.mems lim hlim
  · intro gi hgi
    change gi ∈ s.globals ++ (m.globals.zip gvals).map _ at hgi
    rcases List.mem_append.mp hgi with hgi | hgi
    · exact ⟨(hs.globals gi hgi).1, hext.value (hs.globals gi hgi).2⟩
    · obtain ⟨⟨g, v⟩, hpair, rfl⟩ := List.mem_map.mp hgi
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp (List.of_mem_zip hpair).1
      exact ⟨ValType.closed_close hd (hv.globals k g hk).1, List.forall₂_zip hg hpair⟩
  · intro ei hei
    change ei ∈ s.elems ++ (m.elems.zip erefs).map _ at hei
    rcases List.mem_append.mp hei with hei | hei
    · exact ⟨(hs.elems ei hei).1, fun r hr => hext.value ((hs.elems ei hei).2 r hr)⟩
    · obtain ⟨⟨e, rs⟩, hpair, rfl⟩ := List.mem_map.mp hei
      exact ⟨closed_closeHeap hd (hv.elems e (List.of_mem_zip hpair).1).1,
        List.forall₂_zip he hpair⟩
  · intro e hx
    obtain ⟨ti, ts, hti, hts, hfs⟩ := hs.exns e hx
    exact ⟨ti, ts, lookup_append hti, hts, hext.values hfs⟩
  · exact hstructs
  · exact harrays

end FVA.Wasm.Valid.InitProof
