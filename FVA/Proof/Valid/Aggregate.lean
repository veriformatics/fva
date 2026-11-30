import FVA.Proof.Valid.Heap
import FVA.Proof.Valid.Control

/-!
# Aggregate instructions keep typing (contract U31 C5, C6)

Each struct + array reduction's result is typed by the redex's type: a read through a typed
reference finds an instance whose type is below the static one (`DefType.Ok.comp_sub`), so its
field or element is typed by a subtype of the static field type; an allocation's fields are
packed at their storage types; a write packs at the static field type, which the instance's
mutable field type equals (invariance).
-/

namespace FVA.Wasm.Valid

open FVA.Wasm FVA.Wasm.Exec

/-! ## Field values -/

theorem StorageType.Sub.unpacked {a b : StorageType} (h : a.Sub b) :
    a.unpacked.Sub b.unpacked := by
  cases a <;> cases b <;> simp only [StorageType.Sub] at h
  case val.val => exact h
  case pack.pack => exact ValType.Sub.refl _

theorem fieldVal_sub {s : Store} {fv : FieldVal} {a b : StorageType}
    (h : FieldVal.HasType s fv a) (hab : a.Sub b) : FieldVal.HasType s fv b := by
  cases fv <;> cases a <;> cases b <;>
    simp only [FieldVal.HasType, StorageType.Sub] at h hab ⊢
  · exact h.sub hab
  · exact h.trans hab

theorem packVal_typed {s : Store} {t : StorageType} {v : Val} {fv : FieldVal}
    (hv : v.HasType s t.unpacked) (h : t.packVal v = some fv) : FieldVal.HasType s fv t := by
  cases t with
  | val t =>
    simp only [StorageType.packVal, Option.some.injEq] at h
    subst h
    exact hv
  | pack p =>
    cases v <;> simp only [StorageType.packVal, reduceCtorEq, Option.some.injEq] at h
    subst h
    rfl

theorem packVal_some {s : Store} {t : StorageType} {v : Val} (hv : v.HasType s t.unpacked) :
    ∃ fv, t.packVal v = some fv := by
  cases t with
  | val t => exact ⟨_, rfl⟩
  | pack p =>
    cases v <;> simp_all [StorageType.unpacked, Val.HasType, StorageType.packVal]

theorem unpackAs_typed {s : Store} {fv : FieldVal} {a b : StorageType} {sx : Option Sx}
    {v : Val} (hf : FieldVal.HasType s fv a) (hab : a.Sub b) (h : fv.unpackAs b sx = some v) :
    v.HasType s b.unpacked := by
  have hb := fieldVal_sub hf hab
  cases fv <;> cases b <;> simp only [FieldVal.HasType] at hb
  · cases sx <;> simp only [FieldVal.unpackAs, reduceCtorEq, Option.some.injEq] at h
    subst h
    exact hb
  · cases sx <;> simp only [FieldVal.unpackAs, reduceCtorEq] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      trivial
    · cases h

theorem unpackAs_some {s : Store} {fv : FieldVal} {a b : StorageType} {sx : Option Sx}
    (hf : FieldVal.HasType s fv a) (hab : a.Sub b) (hsx : sx.isSome = b.isPacked) :
    ∃ v, fv.unpackAs b sx = some v := by
  have hb := fieldVal_sub hf hab
  cases fv <;> cases b <;> simp only [FieldVal.HasType] at hb
  · cases sx <;> simp_all [StorageType.isPacked, FieldVal.unpackAs]
  · subst hb
    cases sx <;> simp_all [StorageType.isPacked, FieldVal.unpackAs]

theorem packFields_typed {s : Store} :
    ∀ {fts : List FieldType} {vs : List Val} {fvs : List FieldVal},
      List.Forall₂ (Val.HasType s) vs (fts.map (·.storage.unpacked)) →
      packFields fts vs = some fvs →
      List.Forall₂ (fun fv ft => FieldVal.HasType s fv ft.storage) fvs fts
  | [], [], fvs, _, h => by
    simp only [packFields, Option.some.injEq] at h
    subst h
    exact .nil
  | ft :: fts, v :: vs, fvs, .cons hv hvs, h => by
    simp only [packFields, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨fv, hfv, fvs', hfvs, rfl⟩ := h
    exact .cons (packVal_typed hv hfv) (packFields_typed hvs hfvs)
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h

/-! ## References to instances -/

/-- A struct reference typed below `dt`: its instance, whose valid struct type's fields (fields
typed by them) are fieldwise subtypes of `dt`'s. -/
theorem struct_inst {s : Store} (hok : StoreOK s) {a : Nat} {n : Bool} {dt : DefType}
    {fts : List FieldType} (hc : dt.comp = some (.struct fts))
    (hv : Val.HasType s (.ref (.any (.struct a))) (.ref ⟨n, .def_ dt⟩)) :
    ∃ si fts', s.heap.structs[a]? = some si ∧ si.type.comp = some (.struct fts') ∧
      List.Forall₂ (fun fv ft => FieldVal.HasType s fv ft.storage) si.fields fts' ∧
      List.Forall₂ FieldType.Sub (fts'.take fts.length) fts := by
  obtain ⟨h, hh, hsub⟩ := hv
  cases hsi : s.heap.structs[a]? with
  | none => simp [AnyVal.heapType, hsi] at hh
  | some si =>
    simp only [AnyVal.heapType, hsi, Option.map_some, Option.some.injEq] at hh
    subst hh
    have hds := HeapType.Sub.def_inv hsub.2
    obtain ⟨hok', fts', hc', hfs⟩ := hok.structs si (List.mem_of_getElem? hsi)
    obtain ⟨c, c', hc₁, hc₂, hcs⟩ := hok'.comp_sub hds
    rw [hc'] at hc₁
    rw [hc] at hc₂
    cases hc₁
    cases hc₂
    exact ⟨si, fts', rfl, hc', hfs, hcs⟩

/-- An array reference typed below `dt`: its instance, whose valid array type's element type
(elements typed by it) is below `dt`'s. -/
theorem array_inst {s : Store} (hok : StoreOK s) {a : Nat} {n : Bool} {dt : DefType}
    {ft : FieldType} (hc : dt.comp = some (.array ft))
    (hv : Val.HasType s (.ref (.any (.array a))) (.ref ⟨n, .def_ dt⟩)) :
    ∃ ai ft', s.heap.arrays[a]? = some ai ∧ ai.type.comp = some (.array ft') ∧
      (∀ fv ∈ ai.elems, FieldVal.HasType s fv ft'.storage) ∧ FieldType.Sub ft' ft := by
  obtain ⟨h, hh, hsub⟩ := hv
  cases hai : s.heap.arrays[a]? with
  | none => simp [AnyVal.heapType, hai] at hh
  | some ai =>
    simp only [AnyVal.heapType, hai, Option.map_some, Option.some.injEq] at hh
    subst hh
    have hds := HeapType.Sub.def_inv hsub.2
    obtain ⟨hok', ft', hc', hfs⟩ := hok.arrays ai (List.mem_of_getElem? hai)
    obtain ⟨c, c', hc₁, hc₂, hcs⟩ := hok'.comp_sub hds
    rw [hc'] at hc₁
    rw [hc] at hc₂
    cases hc₁
    cases hc₂
    exact ⟨ai, ft', rfl, hc', hfs, hcs⟩

/-- Field `i` of a struct type below `dt`'s field types: a subtype of `dt`'s field `i`. -/
theorem field_sub {fts' fts : List FieldType} (h : List.Forall₂ FieldType.Sub (fts'.take fts.length)
    fts) {i : Nat} {ft : FieldType} (hi : fts[i]? = some ft) :
    ∃ ft', fts'[i]? = some ft' ∧ FieldType.Sub ft' ft := by
  obtain ⟨ft', hft', hsub⟩ := forall₂_lookup_right h hi
  have hlt : i < fts.length := (List.getElem?_eq_some_iff.mp hi).1
  simp only [List.getElem?_take, hlt, ↓reduceIte] at hft'
  exact ⟨ft', hft', hsub⟩

/-! ## Redexes -/

/-- An instance's defined types are valid. -/
theorem FrameCtx.typeOk {s : Store} {f : Frame} {C : Context} (hf : FrameCtx s f C) {x : Nat}
    {dt : DefType} (hx : f.inst.types[x]? = some dt) : dt.Ok := by
  obtain ⟨C₀, ls, ret, ⟨C₁, ts, hi, _, rfl⟩, rfl⟩ := hf
  exact hi.typesOk dt (List.mem_of_getElem? hx)

/-- A context type index the frame's instance resolves. -/
theorem FrameCtx.typeEq {s : Store} {f : Frame} {C : Context} (hf : FrameCtx s f C) {x : Nat}
    {dt dt' : DefType} (hx : f.inst.types[x]? = some dt) (hx' : C.types[x]? = some dt') :
    dt' = dt := by
  rw [hf.types, hx] at hx'
  exact (Option.some.inj hx').symm

/-- `replace_fixed` into another store and context (an allocation's result is typed in the grown
store). -/
theorem ASeqT.replace_fixed_to {s s' : Store} {C D : Context} {vs : List Val} {e : AInstr}
    {a b : List OpType} {out : List AInstr} (h : ASeqT s C (vals vs ++ [e]) ⟨a, b⟩)
    (arity : ∀ {x y}, AInstrT s C e ⟨x, y⟩ → vs.length = x.length)
    (replacement : ∀ {x y}, AInstrT s C e ⟨x, y⟩ → List.Forall₂ (HasOpType s) vs x →
      ASeqT s' D out ⟨[], y⟩) : ASeqT s' D out ⟨a, b⟩ := by
  obtain ⟨p, x, y, hp, hout, he, hvs⟩ := h.fixed_arity_inv arity
  have hnew : ASeqT s' D out ⟨p, p ++ y⟩ := by
    simpa only [List.append_nil] using (replacement he hvs).frame p
  exact .sub (hnew.input hp) hout

theorem packFields_len : ∀ {fts : List FieldType} {vs : List Val} {fvs : List FieldVal},
    packFields fts vs = some fvs → vs.length = fts.length
  | [], [], _, _ => rfl
  | _ :: _, _ :: _, _, h => by
    simp only [packFields, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, _, h, _⟩ := h
    simp [packFields_len h]
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [packFields] at h

/-- `struct.new x`: the operands packed at `x`'s field types make a valid instance. -/
theorem ASeqT.structNew_store {s : Store} {f : Frame} {C : Context} {x : Nat} {dt : DefType}
    {fts : List FieldType} {vs : List Val} {fvs : List FieldVal} {a b : List OpType}
    (hok : StoreOK s) (hf : FrameCtx s f C)
    (h : ASeqT s C (vals vs ++ [.plain (.structNew x)]) ⟨a, b⟩)
    (hx : f.inst.types[x]? = some dt) (hc : dt.comp = some (.struct fts))
    (hp : packFields fts vs = some fvs) :
    s.Extends (s.addStruct ⟨dt, fvs⟩) ∧ StoreOK (s.addStruct ⟨dt, fvs⟩) := by
  obtain ⟨p, ins, out, -, -, hi, hvs⟩ := h.fixed_arity_inv (by
    intro ins out hi
    cases hi with | plain hi =>
      cases hi with | structNew hx' hc' =>
        rw [hf.typeEq hx hx', hc] at hc'
        cases hc'
        simp [ops, packFields_len hp])
  cases hi with | plain hi =>
    cases hi with | structNew hx' hc' =>
      rw [hf.typeEq hx hx', hc] at hc'
      cases hc'
      have hvs' := hasOp_ops_iff.mp hvs
      exact hok.addStruct (hf.typeOk hx) hc (packFields_typed hvs' hp)

/-- `struct.new x`'s result: the new instance's reference at `x`'s type. -/
theorem ASeqT.structNew {s s' : Store} {f : Frame} {C D : Context} {x n : Nat} {dt : DefType}
    {fts : List FieldType} {vs : List Val} {fvs : List FieldVal} {a b : List OpType}
    (hf : FrameCtx s f C) (h : ASeqT s C (vals vs ++ [.plain (.structNew x)]) ⟨a, b⟩)
    (hx : f.inst.types[x]? = some dt) (hc : dt.comp = some (.struct fts))
    (hp : packFields fts vs = some fvs) (hn : (AnyVal.struct n).heapType s' = some (.def_ dt)) :
    ASeqT s' D [.refAnyAddr (.struct n)] ⟨a, b⟩ := by
  apply h.replace_fixed_to
  · intro ins out hi
    cases hi with | plain hi =>
      cases hi with | structNew hx' hc' =>
        rw [hf.typeEq hx hx', hc] at hc'
        cases hc'
        simp [ops, packFields_len hp]
  · intro ins out hi _
    cases hi with | plain hi =>
      cases hi with | structNew hx' hc' =>
        rw [hf.typeEq hx hx']
        exact .single (.refAnyAddr hn)

theorem default_typed {s : Store} {t : ValType} {v : Val} (h : t.default = some v) :
    v.HasType s t := by
  cases t with
  | num n => cases n <;> simp only [ValType.default, Option.some.injEq] at h <;> subst h <;> trivial
  | ref r =>
    simp only [ValType.default] at h
    split at h
    · rename_i hn
      simp only [Option.some.injEq] at h
      subst h
      exact hn
    · cases h

theorem defaults_typed {s : Store} : ∀ {fts : List FieldType} {vs : List Val},
    fts.mapM (·.storage.unpacked.default) = some vs →
      List.Forall₂ (Val.HasType s) vs (fts.map (·.storage.unpacked))
  | [], vs, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    exact .nil
  | ft :: fts, vs, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨v, hv, vs', hvs, rfl⟩ := h
    exact .cons (default_typed hv) (defaults_typed hvs)

/-- `struct.new_default x`: the defaults of `x`'s fields, then `struct.new x`. -/
theorem ASeqT.structNewDefault {s : Store} {f : Frame} {C : Context} {x : Nat} {dt : DefType}
    {fts : List FieldType} {vs : List Val} {a b : List OpType} (hf : FrameCtx s f C)
    (h : ASeqT s C [.plain (.structNewDefault x)] ⟨a, b⟩)
    (hx : f.inst.types[x]? = some dt) (hc : dt.comp = some (.struct fts))
    (hd : fts.mapM (·.storage.unpacked.default) = some vs) :
    ASeqT s C (vals vs ++ [.plain (.structNew x)]) ⟨a, b⟩ := by
  apply h.replace_fixed (vs := [])
  · intro ins out hi
    cases hi with | plain hi => cases hi; rfl
  · intro ins out hi _
    cases hi with | plain hi =>
      cases hi with | structNewDefault hx' hc' =>
        have he := hf.typeEq hx hx'
        subst he
        rw [hc] at hc'
        cases hc'
        exact ASeqT.snoc (t₀ := []) (ASeqT.values (defaults_typed hd)) (Matches.refl _)
          (.plain (.structNew hx' hc))

/-- `struct.get sx x i` through a typed reference: the field of a subtype, read at `x`'s field
type. -/
theorem ASeqT.structGet {s : Store} {f : Frame} {C : Context} {sx : Option Sx} {x i a : Nat}
    {dt : DefType} {fts : List FieldType} {ft : FieldType} {si : StructInst} {fv : FieldVal}
    {v : Val} {a' b : List OpType} (hok : StoreOK s) (hf : FrameCtx s f C)
    (h : ASeqT s C [.refAnyAddr (.struct a), .plain (.structGet sx x i)] ⟨a', b⟩)
    (hx : f.inst.types[x]? = some dt) (hc : dt.comp = some (.struct fts))
    (hi : fts[i]? = some ft) (hsi : s.heap.structs[a]? = some si)
    (hfv : si.fields[i]? = some fv) (hv : fv.unpackAs ft.storage sx = some v) :
    ASeqT s C [v.instr] ⟨a', b⟩ := by
  apply h.replace_fixed (vs := [.ref (.any (.struct a))])
  · intro ins out hi
    cases hi with | plain hi => cases hi; rfl
  · intro ins out hinstr hvs
    cases hinstr with | plain hinstr =>
      cases hinstr with | structGet hx' hc' hi' hsx =>
        have he := hf.typeEq hx hx'
        subst he
        rw [hc] at hc'
        cases hc'
        rw [hi] at hi'
        cases hi'
        cases hvs with | cons hr _ =>
          obtain ⟨si', fts₁, hsi', hc₁, hfs, hsub⟩ := struct_inst hok hc hr
          rw [hsi] at hsi'
          cases hsi'
          obtain ⟨ft₁, hft₁, hfsub⟩ := field_sub hsub hi
          obtain ⟨fv', hfv', hfvt⟩ := forall₂_lookup_right hfs hft₁
          rw [hfv] at hfv'
          cases hfv'
          exact AInstrT.value (unpackAs_typed hfvt hfsub.2.1 hv)

/-- `struct.set x i` through a typed reference: the value packed at `x`'s field type, which the
instance's mutable field type equals; the store extends and stays valid. -/
theorem ASeqT.structSet {s : Store} {f : Frame} {C : Context} {x i a : Nat} {dt : DefType}
    {fts : List FieldType} {ft : FieldType} {si : StructInst} {fv : FieldVal} {v : Val}
    {a' b : List OpType} (hok : StoreOK s) (hf : FrameCtx s f C)
    (h : ASeqT s C [.refAnyAddr (.struct a), v.instr, .plain (.structSet x i)] ⟨a', b⟩)
    (hx : f.inst.types[x]? = some dt) (hc : dt.comp = some (.struct fts))
    (hi : fts[i]? = some ft) (hsi : s.heap.structs[a]? = some si)
    (hpk : ft.storage.packVal v = some fv) :
    (s.Extends (s.setStruct a { si with fields := si.fields.set i fv }) ∧
      StoreOK (s.setStruct a { si with fields := si.fields.set i fv })) ∧ Matches a' b := by
  obtain ⟨p, ins, out, hp, hout, hinstr, hvs⟩ :=
    h.fixed_arity_inv (vs := [.ref (.any (.struct a)), v]) (by
      intro ins out hi
      cases hi with | plain hi => cases hi; rfl)
  cases hinstr with | plain hinstr =>
    cases hinstr with | structSet hx' hc' hi' hm =>
      have he := hf.typeEq hx hx'
      subst he
      rw [hc] at hc'
      cases hc'
      rw [hi] at hi'
      cases hi'
      cases hvs with | cons hr hrest =>
        cases hrest with | cons hv _ =>
          obtain ⟨si', fts₁, hsi', hc₁, hfs, hsub⟩ := struct_inst hok hc hr
          rw [hsi] at hsi'
          cases hsi'
          obtain ⟨ft₁, hft₁, hfsub⟩ := field_sub hsub hi
          have hm₁ : ft₁.mutable = true := hfsub.1.trans hm
          have hfv : FieldVal.HasType s fv ft₁.storage :=
            fieldVal_sub (packVal_typed hv hpk) (hfsub.2.2 hm₁)
          refine ⟨hok.setStruct hsi ⟨rfl, by simp, ?_⟩ ?_, hp.trans (by simpa using hout)⟩
          · intro fs hfs' j fj hj hmut
            rw [hc₁] at hfs'
            cases hfs'
            by_cases hji : j = i
            · subst hji
              rw [hft₁] at hj
              cases hj
              rw [hm₁] at hmut
              cases hmut
            · simp only [List.getElem?_set, Ne.symm hji, ↓reduceIte]
          · intro fs hfs'
            rw [hc₁] at hfs'
            cases hfs'
            exact forall₂_set_left hfs hft₁ hfv

theorem forall₂_replicate {α β : Type} {R : α → β → Prop} {x : α} {y : β} (h : R x y) :
    ∀ n, List.Forall₂ R (List.replicate n x) (List.replicate n y)
  | 0 => .nil
  | n + 1 => .cons h (forall₂_replicate h n)

theorem forall₂_replicate_of {α β : Type} {R : α → β → Prop} {y : β} :
    ∀ {xs : List α}, (∀ x ∈ xs, R x y) → List.Forall₂ R xs (List.replicate xs.length y)
  | [], _ => .nil
  | x :: xs, h => .cons (h x (by simp)) (forall₂_replicate_of fun x' hx' => h x' (by simp [hx']))

theorem ops_replicate (n : Nat) (t : ValType) :
    ops (List.replicate n t) = List.replicate n (.val t) := by
  simp [ops, List.map_replicate]

/-- Values typed at `t`, then `array.new_fixed x n` of `n` of them: typed at `x`'s reference. -/
theorem ASeqT.newFixed {s : Store} {C : Context} {x : Nat} {dt : DefType} {ft : FieldType}
    {vs : List Val} (hx : C.types[x]? = some dt) (hc : dt.comp = some (.array ft))
    (hvs : ∀ v ∈ vs, v.HasType s ft.storage.unpacked) (hn : vs.length < 2 ^ 32) :
    ASeqT s C (vals vs ++ [.plain (.arrayNewFixed x vs.length)]) ⟨[], [refTo dt]⟩ :=
  ASeqT.snoc (t₀ := []) (ASeqT.values (forall₂_replicate_of hvs))
    (by rw [ops_replicate]; exact Matches.refl _) (.plain (.arrayNewFixed hx hc hn))

/-- `array.new x`: `n` copies, then `array.new_fixed x n`. -/
theorem ASeqT.arrayNew {s : Store} {C : Context} {x : Nat} {v : Val} {n : BitVec 32}
    {a b : List OpType}
    (h : ASeqT s C [v.instr, (Val.i32 n).instr, .plain (.arrayNew x)] ⟨a, b⟩) :
    ASeqT s C (vals (List.replicate n.toNat v) ++ [.plain (.arrayNewFixed x n.toNat)])
      ⟨a, b⟩ := by
  apply h.replace_fixed (vs := [v, .i32 n])
  · intro ins out hi
    cases hi with | plain hi => cases hi; rfl
  · intro ins out hi hvs
    cases hi with | plain hi =>
      cases hi with | arrayNew hx hc =>
        cases hvs with | cons hv _ =>
          have hr := ASeqT.newFixed (s := s) (vs := List.replicate n.toNat v) hx hc
            (fun w hw => (List.mem_replicate.mp hw).2 ▸ hv) (by simpa using n.isLt)
          simpa using hr

/-- `array.new_default x`: `n` defaults, then `array.new_fixed x n`. -/
theorem ASeqT.arrayNewDefault {s : Store} {f : Frame} {C : Context} {x : Nat} {dt : DefType}
    {ft : FieldType} {v : Val} {n : BitVec 32} {a b : List OpType} (hf : FrameCtx s f C)
    (h : ASeqT s C [(Val.i32 n).instr, .plain (.arrayNewDefault x)] ⟨a, b⟩)
    (hx : f.inst.types[x]? = some dt) (hc : dt.comp = some (.array ft))
    (hd : ft.storage.unpacked.default = some v) :
    ASeqT s C (vals (List.replicate n.toNat v) ++ [.plain (.arrayNewFixed x n.toNat)])
      ⟨a, b⟩ := by
  apply h.replace_fixed (vs := [.i32 n])
  · intro ins out hi
    cases hi with | plain hi => cases hi; rfl
  · intro ins out hi _
    cases hi with | plain hi =>
      cases hi with | arrayNewDefault hx' hc' =>
        have he := hf.typeEq hx hx'
        subst he
        rw [hc] at hc'
        cases hc'
        have hr := ASeqT.newFixed (s := s) (vs := List.replicate n.toNat v) hx' hc
          (fun w hw => (List.mem_replicate.mp hw).2 ▸ default_typed hd) (by simpa using n.isLt)
        simpa using hr

theorem mapM_packVal_typed {s : Store} {t : StorageType} :
    ∀ {vs : List Val} {fvs : List FieldVal}, (∀ v ∈ vs, v.HasType s t.unpacked) →
      vs.mapM t.packVal = some fvs → ∀ fv ∈ fvs, FieldVal.HasType s fv t
  | [], fvs, _, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    simp
  | v :: vs, fvs, hvs, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨fv, hfv, fvs', hfvs, rfl⟩ := h
    intro fv' hfv'
    rcases List.mem_cons.mp hfv' with rfl | hfv'
    · exact packVal_typed (hvs v (by simp)) hfv
    · exact mapM_packVal_typed (fun w hw => hvs w (by simp [hw])) hfvs fv' hfv'

/-- `array.new_fixed x n`: its operands packed at `x`'s element type make a valid instance. -/
theorem ASeqT.arrayNewFixed_store {s : Store} {f : Frame} {C : Context} {x n : Nat}
    {dt : DefType} {ft : FieldType} {vs : List Val} {fvs : List FieldVal} {a b : List OpType}
    (hok : StoreOK s) (hf : FrameCtx s f C)
    (h : ASeqT s C (vals vs ++ [.plain (.arrayNewFixed x n)]) ⟨a, b⟩)
    (hx : f.inst.types[x]? = some dt) (hc : dt.comp = some (.array ft)) (hlen : vs.length = n)
    (hm : vs.mapM ft.storage.packVal = some fvs) :
    s.Extends (s.addArray ⟨dt, fvs⟩) ∧ StoreOK (s.addArray ⟨dt, fvs⟩) := by
  obtain ⟨p, ins, out, -, -, hi, hvs⟩ := h.fixed_arity_inv (by
    intro ins out hi
    cases hi with | plain hi => cases hi; simp [hlen])
  cases hi with | plain hi =>
    cases hi with | arrayNewFixed hx' hc' =>
      have he := hf.typeEq hx hx'
      subst he
      rw [hc] at hc'
      cases hc'
      have hall : ∀ v ∈ vs, v.HasType s ft.storage.unpacked := by
        intro v hv
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hv
        obtain ⟨t, ht, hvt⟩ := forall₂_lookup_left hvs hk
        rw [List.getElem?_replicate] at ht
        split at ht
        · cases ht
          exact hvt
        · cases ht
      exact hok.addArray (hf.typeOk hx) hc (mapM_packVal_typed hall hm)

/-- `array.new_fixed x n`'s result: the new instance's reference at `x`'s type. -/
theorem ASeqT.arrayNewFixed {s s' : Store} {f : Frame} {C D : Context} {x n k : Nat}
    {dt : DefType} {vs : List Val} {a b : List OpType} (hf : FrameCtx s f C)
    (h : ASeqT s C (vals vs ++ [.plain (.arrayNewFixed x n)]) ⟨a, b⟩)
    (hx : f.inst.types[x]? = some dt) (hlen : vs.length = n)
    (hk : (AnyVal.array k).heapType s' = some (.def_ dt)) :
    ASeqT s' D [.refAnyAddr (.array k)] ⟨a, b⟩ := by
  apply h.replace_fixed_to
  · intro ins out hi
    cases hi with | plain hi => cases hi; simp [hlen]
  · intro ins out hi _
    cases hi with | plain hi =>
      cases hi with | arrayNewFixed hx' hc' =>
        rw [hf.typeEq hx hx']
        exact .single (.refAnyAddr hk)

/-- `array.new_elem x y`: the segment's references, then `array.new_fixed x n`. -/
theorem ASeqT.arrayNewElem {s : Store} {f : Frame} {C : Context} {x y ea : Nat} {e : ElemInst}
    {i n : BitVec 32} {a b : List OpType} (hok : StoreOK s) (hf : FrameCtx s f C)
    (h : ASeqT s C [(Val.i32 i).instr, (Val.i32 n).instr, .plain (.arrayNewElem x y)] ⟨a, b⟩)
    (hea : f.inst.elems[y]? = some ea) (he : s.elems[ea]? = some e)
    (hle : i.toNat + n.toNat ≤ e.elem.length) :
    ASeqT s C (vals (((e.elem.drop i.toNat).take n.toNat).map .ref) ++
      [.plain (.arrayNewFixed x n.toNat)]) ⟨a, b⟩ := by
  apply h.replace_fixed (vs := [.i32 i, .i32 n])
  · intro ins out hi
    cases hi with | plain hi => cases hi; rfl
  · intro ins out hi _
    cases hi with | plain hi =>
      cases hi with | arrayNewElem hx hc hy hs =>
        have hty := hf.elemType hy hea he
        have hlen : (((e.elem.drop i.toNat).take n.toNat).map Val.ref).length = n.toNat := by
          simp only [List.length_map, List.length_take, List.length_drop]
          omega
        have hr := ASeqT.newFixed (s := s) (vs := ((e.elem.drop i.toNat).take n.toNat).map .ref)
          hx hc (fun w hw => by
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
            have hr' := (hok.elems e (List.mem_of_getElem? he)).2 r
              (List.mem_of_mem_drop (List.mem_of_mem_take hr))
            rw [hty] at hr'
            exact hr'.sub (StorageType.Sub.unpacked hs))
          (by rw [hlen]; exact n.isLt)
        rw [hlen] at hr
        exact hr

theorem ofBytes_typed {s : Store} {t : StorageType} {bs : List UInt8} {v : Val}
    (h : t.ofBytes bs = some v) : v.HasType s t.unpacked := by
  cases t with
  | val t =>
    cases t with
    | num t =>
      simp only [StorageType.ofBytes, Option.some.injEq] at h
      subst h
      cases t <;> trivial
    | ref r => simp [StorageType.ofBytes] at h
  | pack p =>
    simp only [StorageType.ofBytes, Option.some.injEq] at h
    subst h
    trivial

theorem mapM_ofBytes {s : Store} {t : StorageType} {g : Nat → List UInt8} :
    ∀ {ks : List Nat} {vs : List Val}, ks.mapM (fun k => t.ofBytes (g k)) = some vs →
      vs.length = ks.length ∧ ∀ v ∈ vs, v.HasType s t.unpacked
  | [], vs, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    simp
  | k :: ks, vs, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨v, hv, vs', hvs, rfl⟩ := h
    obtain ⟨hl, hall⟩ := mapM_ofBytes hvs
    refine ⟨by simp [hl], fun w hw => ?_⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ofBytes_typed hv
    · exact hall w hw

/-- `array.new_data x y`: the segment's values, then `array.new_fixed x n`. -/
theorem ASeqT.arrayNewData {s : Store} {f : Frame} {C : Context} {x y : Nat} {dt : DefType}
    {ft : FieldType} {w : Nat} {di : DataInst} {vs : List Val} {i n : BitVec 32}
    {a b : List OpType} (hf : FrameCtx s f C)
    (h : ASeqT s C [(Val.i32 i).instr, (Val.i32 n).instr, .plain (.arrayNewData x y)] ⟨a, b⟩)
    (hx : f.inst.types[x]? = some dt) (hc : dt.comp = some (.array ft))
    (hvs : (List.range n.toNat).mapM (fun k =>
      ft.storage.ofBytes ((di.data.drop (i.toNat + k * w)).take w)) = some vs) :
    ASeqT s C (vals vs ++ [.plain (.arrayNewFixed x n.toNat)]) ⟨a, b⟩ := by
  apply h.replace_fixed (vs := [.i32 i, .i32 n])
  · intro ins out hi
    cases hi with | plain hi => cases hi; rfl
  · intro ins out hi _
    cases hi with | plain hi =>
      cases hi with | arrayNewData hx' hc' =>
        have he := hf.typeEq hx hx'
        subst he
        rw [hc] at hc'
        cases hc'
        obtain ⟨hl, hall⟩ := mapM_ofBytes (s := s) hvs
        rw [List.length_range] at hl
        have hr := ASeqT.newFixed (s := s) (vs := vs) hx' hc hall (by rw [hl]; exact n.isLt)
        rw [hl] at hr
        exact hr

/-- `array.get sx x` through a typed reference: the element of a subtype, read at `x`'s element
type. -/
theorem ASeqT.arrayGet {s : Store} {f : Frame} {C : Context} {sx : Option Sx} {x a : Nat}
    {dt : DefType} {ft : FieldType} {ai : ArrayInst} {fv : FieldVal} {v : Val} {i : BitVec 32}
    {a' b : List OpType} (hok : StoreOK s) (hf : FrameCtx s f C)
    (h : ASeqT s C [.refAnyAddr (.array a), (Val.i32 i).instr, .plain (.arrayGet sx x)] ⟨a', b⟩)
    (hx : f.inst.types[x]? = some dt) (hc : dt.comp = some (.array ft))
    (hai : s.heap.arrays[a]? = some ai) (hfv : ai.elems[i.toNat]? = some fv)
    (hv : fv.unpackAs ft.storage sx = some v) : ASeqT s C [v.instr] ⟨a', b⟩ := by
  apply h.replace_fixed (vs := [.ref (.any (.array a)), .i32 i])
  · intro ins out hi
    cases hi with | plain hi => cases hi; rfl
  · intro ins out hinstr hvs
    cases hinstr with | plain hinstr =>
      cases hinstr with | arrayGet hx' hc' hsx =>
        have he := hf.typeEq hx hx'
        subst he
        rw [hc] at hc'
        cases hc'
        cases hvs with | cons hr _ =>
          obtain ⟨ai', ft₁, hai', hc₁, hfs, hsub⟩ := array_inst hok hc hr
          rw [hai] at hai'
          cases hai'
          exact AInstrT.value (unpackAs_typed (hfs fv (List.mem_of_getElem? hfv)) hsub.2.1 hv)

/-- `array.set x` through a typed reference: the value packed at `x`'s element type, which the
instance's mutable element type equals; the store extends and stays valid. -/
theorem ASeqT.arraySet {s : Store} {f : Frame} {C : Context} {x a : Nat} {dt : DefType}
    {ft : FieldType} {ai : ArrayInst} {fv : FieldVal} {v : Val} {i : BitVec 32}
    {a' b : List OpType} (hok : StoreOK s) (hf : FrameCtx s f C)
    (h : ASeqT s C [.refAnyAddr (.array a), (Val.i32 i).instr, v.instr, .plain (.arraySet x)]
      ⟨a', b⟩)
    (hx : f.inst.types[x]? = some dt) (hc : dt.comp = some (.array ft))
    (hai : s.heap.arrays[a]? = some ai) (hpk : ft.storage.packVal v = some fv) :
    (s.Extends (s.setArray a { ai with elems := ai.elems.set i.toNat fv }) ∧
      StoreOK (s.setArray a { ai with elems := ai.elems.set i.toNat fv })) ∧ Matches a' b := by
  obtain ⟨p, ins, out, hp, hout, hinstr, hvs⟩ :=
    h.fixed_arity_inv (vs := [.ref (.any (.array a)), .i32 i, v]) (by
      intro ins out hi
      cases hi with | plain hi => cases hi; rfl)
  cases hinstr with | plain hinstr =>
    cases hinstr with | arraySet hx' hc' hm =>
      have he := hf.typeEq hx hx'
      subst he
      rw [hc] at hc'
      cases hc'
      cases hvs with | cons hr hrest =>
        cases hrest with | cons _ hrest =>
          cases hrest with | cons hv _ =>
            obtain ⟨ai', ft₁, hai', hc₁, hfs, hsub⟩ := array_inst hok hc hr
            rw [hai] at hai'
            cases hai'
            have hm₁ : ft₁.mutable = true := hsub.1.trans hm
            have hfv : FieldVal.HasType s fv ft₁.storage :=
              fieldVal_sub (packVal_typed hv hpk) (hsub.2.2 hm₁)
            refine ⟨hok.setArray hai ⟨rfl, by simp, ?_⟩ ?_, hp.trans (by simpa using hout)⟩
            · intro f' hf' hmut
              rw [hc₁] at hf'
              cases hf'
              rw [hm₁] at hmut
              cases hmut
            · intro f' hf'
              rw [hc₁] at hf'
              cases hf'
              exact forall_set hfs hfv

/-- `array.len`: an `i32`. -/
theorem ASeqT.arrayLen {s : Store} {C : Context} {a : Nat} {a' b : List OpType}
    (h : ASeqT s C [.refAnyAddr (.array a), .plain .arrayLen] ⟨a', b⟩) (n : Nat) :
    ASeqT s C [vi32 n] ⟨a', b⟩ := by
  apply h.replace_fixed (vs := [.ref (.any (.array a))])
  · intro ins out hi
    cases hi with | plain hi => cases hi; rfl
  · intro ins out hi _
    cases hi with | plain hi => cases hi; exact AInstrT.value trivial

/-! ## Bulk array instructions -/

/-- A bulk instruction's zero-length case: nothing left. -/
theorem ASeqT.bulkZero {s : Store} {C : Context} {vs : List Val} {i : Instr}
    {a b : List OpType} (h : ASeqT s C (vals vs ++ [.plain i]) ⟨a, b⟩)
    (harity : ∀ {x y}, InstrT C i ⟨x, y⟩ → vs.length = x.length ∧ y = []) :
    ASeqT s C [] ⟨a, b⟩ := by
  apply h.replace_fixed
  · intro ins out hi
    cases hi with | plain hi => exact (harity hi).1
  · intro ins out hi _
    cases hi with | plain hi =>
      rw [(harity hi).2]
      exact .nil

theorem StorageType.sx_isSome (t : StorageType) : t.sx.isSome = t.isPacked := by
  cases t <;> rfl

/-- `array.fill x`, one element: `array.set x` there, then the rest. -/
theorem ASeqT.arrayFill {s : Store} {C : Context} {x a : Nat} {i n : BitVec 32} {v : Val}
    {a' b : List OpType}
    (h : ASeqT s C [.refAnyAddr (.array a), (Val.i32 i).instr, v.instr, (Val.i32 n).instr,
      .plain (.arrayFill x)] ⟨a', b⟩) :
    ASeqT s C [.refAnyAddr (.array a), (Val.i32 i).instr, v.instr, .plain (.arraySet x),
      .refAnyAddr (.array a), vi32 (i.toNat + 1), v.instr, vi32 (n.toNat - 1),
      .plain (.arrayFill x)] ⟨a', b⟩ := by
  apply h.replace_fixed (vs := [.ref (.any (.array a)), .i32 i, v, .i32 n])
  · intro x y hi
    cases hi with | plain hi => cases hi; rfl
  · intro ins out hi hvs
    cases hi with | plain hi =>
      cases hi with | @arrayFill _ _ dt ft hx hc hm =>
        cases hvs with | cons hr hs =>
          cases hs with | cons _ hs =>
            cases hs with | cons hv _ =>
              have h₁ := ASeqT.snoc (s := s) (C := C) (t₀ := [])
                (ASeqT.values (vs := [.ref (.any (.array a)), .i32 i, v])
                  (ts := [.ref ⟨true, .def_ dt⟩, .num .i32, ft.storage.unpacked])
                  (.cons hr (.cons trivial (.cons hv .nil))))
                (Matches.refl _) (.plain (.arraySet hx hc hm))
              have h₂ := ASeqT.snoc (s := s) (C := C) (t₀ := [])
                (ASeqT.values (vs := [.ref (.any (.array a)), .i32 (BitVec.ofNat 32 (i.toNat + 1)),
                  v, .i32 (BitVec.ofNat 32 (n.toNat - 1))])
                  (ts := [.ref ⟨true, .def_ dt⟩, .num .i32, ft.storage.unpacked, .num .i32])
                  (.cons hr (.cons trivial (.cons hv (.cons trivial .nil)))))
                (Matches.refl _) (.plain (.arrayFill hx hc hm))
              exact h₁.append_pure h₂

/-- One element copied by `array.get` + `array.set`, then the rest (`array.copy x₁ x₂`); `ft`
is `x₂`'s element type. -/
private theorem copy_step {s : Store} {C : Context} {x₁ x₂ : Nat} {dt₁ dt₂ : DefType}
    {ft₁ ft₂ : FieldType} (hx₁ : C.types[x₁]? = some dt₁) (hc₁ : dt₁.comp = some (.array ft₁))
    (hm : ft₁.mutable = true) (hx₂ : C.types[x₂]? = some dt₂)
    (hc₂ : dt₂.comp = some (.array ft₂)) (hs : StorageType.Sub ft₂.storage ft₁.storage)
    {r₁ r₂ : Ref} (hr₁ : Val.HasType s (.ref r₁) (.ref ⟨true, .def_ dt₁⟩))
    (hr₂ : Val.HasType s (.ref r₂) (.ref ⟨true, .def_ dt₂⟩)) (j₁ j₂ k₁ k₂ m : BitVec 32) :
    ASeqT s C [(Val.ref r₁).instr, (Val.i32 j₁).instr, (Val.ref r₂).instr, (Val.i32 j₂).instr,
      .plain (.arrayGet ft₂.storage.sx x₂), .plain (.arraySet x₁), (Val.ref r₁).instr,
      (Val.i32 k₁).instr, (Val.ref r₂).instr, (Val.i32 k₂).instr, (Val.i32 m).instr,
      .plain (.arrayCopy x₁ x₂)] ⟨[], []⟩ := by
  have hget := ASeqT.snoc (s := s) (C := C) (t₀ := [refNullTo dt₁, int .w32])
    (ASeqT.values (vs := [.ref r₁, .i32 j₁, .ref r₂, .i32 j₂])
      (ts := [.ref ⟨true, .def_ dt₁⟩, .num .i32, .ref ⟨true, .def_ dt₂⟩, .num .i32])
      (.cons hr₁ (.cons trivial (.cons hr₂ (.cons trivial .nil)))))
    (Matches.refl _) (.plain (.arrayGet hx₂ hc₂ (StorageType.sx_isSome _)))
  have hset := ASeqT.snoc (s := s) (C := C) (t₀ := []) hget
    (.cons (OpType.Matches.refl _) (.cons (OpType.Matches.refl _)
      (.cons (show OpType.Matches (.val ft₂.storage.unpacked) (.val ft₁.storage.unpacked) from
        StorageType.Sub.unpacked hs) .nil)))
    (.plain (.arraySet hx₁ hc₁ hm))
  have hrest := ASeqT.snoc (s := s) (C := C) (t₀ := [])
    (ASeqT.values (vs := [.ref r₁, .i32 k₁, .ref r₂, .i32 k₂, .i32 m])
      (ts := [.ref ⟨true, .def_ dt₁⟩, .num .i32, .ref ⟨true, .def_ dt₂⟩, .num .i32, .num .i32])
      (.cons hr₁ (.cons trivial (.cons hr₂ (.cons trivial (.cons trivial .nil))))))
    (Matches.refl _) (.plain (.arrayCopy hx₁ hc₁ hm hx₂ hc₂ hs))
  exact hset.append_pure hrest

/-- `array.copy x₁ x₂`, one element from the front (`i₁ ≤ i₂`). -/
theorem ASeqT.arrayCopyLe {s : Store} {f : Frame} {C : Context} {x₁ x₂ a₁ a₂ : Nat}
    {dt : DefType} {ft : FieldType} {i₁ i₂ n : BitVec 32} {a' b : List OpType}
    (hf : FrameCtx s f C)
    (h : ASeqT s C [.refAnyAddr (.array a₁), (Val.i32 i₁).instr, .refAnyAddr (.array a₂),
      (Val.i32 i₂).instr, (Val.i32 n).instr, .plain (.arrayCopy x₁ x₂)] ⟨a', b⟩)
    (hx : f.inst.types[x₂]? = some dt) (hc : dt.comp = some (.array ft)) :
    ASeqT s C [.refAnyAddr (.array a₁), (Val.i32 i₁).instr, .refAnyAddr (.array a₂),
      (Val.i32 i₂).instr, .plain (.arrayGet ft.storage.sx x₂), .plain (.arraySet x₁),
      .refAnyAddr (.array a₁), vi32 (i₁.toNat + 1), .refAnyAddr (.array a₂),
      vi32 (i₂.toNat + 1), vi32 (n.toNat - 1), .plain (.arrayCopy x₁ x₂)] ⟨a', b⟩ := by
  apply h.replace_fixed (vs := [.ref (.any (.array a₁)), .i32 i₁, .ref (.any (.array a₂)),
    .i32 i₂, .i32 n])
  · intro x y hi
    cases hi with | plain hi => cases hi; rfl
  · intro ins out hi hvs
    cases hi with | plain hi =>
      cases hi with | arrayCopy hx₁ hc₁ hm hx₂ hc₂ hs =>
        have he := hf.typeEq hx hx₂
        subst he
        rw [hc] at hc₂
        cases hc₂
        cases hvs with | cons hr₁ hvs =>
          cases hvs with | cons _ hvs =>
            cases hvs with | cons hr₂ _ =>
              exact copy_step (r₁ := .any (.array a₁)) (r₂ := .any (.array a₂)) hx₁ hc₁ hm hx₂
                hc hs hr₁ hr₂ i₁ i₂ _ _ _

/-- `array.copy x₁ x₂`, one element from the back (`i₂ < i₁`). -/
theorem ASeqT.arrayCopyGt {s : Store} {f : Frame} {C : Context} {x₁ x₂ a₁ a₂ : Nat}
    {dt : DefType} {ft : FieldType} {i₁ i₂ n : BitVec 32} {a' b : List OpType}
    (hf : FrameCtx s f C)
    (h : ASeqT s C [.refAnyAddr (.array a₁), (Val.i32 i₁).instr, .refAnyAddr (.array a₂),
      (Val.i32 i₂).instr, (Val.i32 n).instr, .plain (.arrayCopy x₁ x₂)] ⟨a', b⟩)
    (hx : f.inst.types[x₂]? = some dt) (hc : dt.comp = some (.array ft)) :
    ASeqT s C [.refAnyAddr (.array a₁), vi32 (i₁.toNat + n.toNat - 1), .refAnyAddr (.array a₂),
      vi32 (i₂.toNat + n.toNat - 1), .plain (.arrayGet ft.storage.sx x₂),
      .plain (.arraySet x₁), .refAnyAddr (.array a₁), (Val.i32 i₁).instr,
      .refAnyAddr (.array a₂), (Val.i32 i₂).instr, vi32 (n.toNat - 1),
      .plain (.arrayCopy x₁ x₂)] ⟨a', b⟩ := by
  apply h.replace_fixed (vs := [.ref (.any (.array a₁)), .i32 i₁, .ref (.any (.array a₂)),
    .i32 i₂, .i32 n])
  · intro x y hi
    cases hi with | plain hi => cases hi; rfl
  · intro ins out hi hvs
    cases hi with | plain hi =>
      cases hi with | arrayCopy hx₁ hc₁ hm hx₂ hc₂ hs =>
        have he := hf.typeEq hx hx₂
        subst he
        rw [hc] at hc₂
        cases hc₂
        cases hvs with | cons hr₁ hvs =>
          cases hvs with | cons _ hvs =>
            cases hvs with | cons hr₂ _ =>
              exact copy_step (r₁ := .any (.array a₁)) (r₂ := .any (.array a₂)) hx₁ hc₁ hm hx₂
                hc hs hr₁ hr₂ _ _ i₁ i₂ _

/-- `array.init_elem x y`, one element: the segment's reference stored by `array.set x`, then
the rest. -/
theorem ASeqT.arrayInitElem {s : Store} {f : Frame} {C : Context} {x y a ea : Nat}
    {e : ElemInst} {i j n : BitVec 32} {r : Ref} {a' b : List OpType} (hok : StoreOK s)
    (hf : FrameCtx s f C)
    (h : ASeqT s C [.refAnyAddr (.array a), (Val.i32 i).instr, (Val.i32 j).instr,
      (Val.i32 n).instr, .plain (.arrayInitElem x y)] ⟨a', b⟩)
    (hea : f.inst.elems[y]? = some ea) (he : s.elems[ea]? = some e)
    (hr : e.elem[j.toNat]? = some r) :
    ASeqT s C [.refAnyAddr (.array a), (Val.i32 i).instr, (Val.ref r).instr,
      .plain (.arraySet x), .refAnyAddr (.array a), vi32 (i.toNat + 1), vi32 (j.toNat + 1),
      vi32 (n.toNat - 1), .plain (.arrayInitElem x y)] ⟨a', b⟩ := by
  apply h.replace_fixed (vs := [.ref (.any (.array a)), .i32 i, .i32 j, .i32 n])
  · intro x y hi
    cases hi with | plain hi => cases hi; rfl
  · intro ins out hi hvs
    cases hi with | plain hi =>
      cases hi with | @arrayInitElem _ _ _ dt ft rt hx hc hm hy hs =>
        cases hvs with | cons ha _ =>
          have hty := hf.elemType hy hea he
          have hrv := (hok.elems e (List.mem_of_getElem? he)).2 r (List.mem_of_getElem? hr)
          rw [hty] at hrv
          have hv := hrv.sub (StorageType.Sub.unpacked hs)
          have h₁ := ASeqT.snoc (s := s) (C := C) (t₀ := [])
            (ASeqT.values (vs := [.ref (.any (.array a)), .i32 i, .ref r])
              (ts := [.ref ⟨true, .def_ dt⟩, .num .i32, ft.storage.unpacked])
              (.cons ha (.cons trivial (.cons hv .nil))))
            (Matches.refl _) (.plain (.arraySet hx hc hm))
          have h₂ := ASeqT.snoc (s := s) (C := C) (t₀ := [])
            (ASeqT.values (vs := [.ref (.any (.array a)), .i32 (BitVec.ofNat 32 (i.toNat + 1)),
              .i32 (BitVec.ofNat 32 (j.toNat + 1)), .i32 (BitVec.ofNat 32 (n.toNat - 1))])
              (ts := [.ref ⟨true, .def_ dt⟩, .num .i32, .num .i32, .num .i32])
              (.cons ha (.cons trivial (.cons trivial (.cons trivial .nil)))))
            (Matches.refl _) (.plain (.arrayInitElem hx hc hm hy hs))
          exact h₁.append_pure h₂

/-- `array.init_data x y`, one element: the segment's value stored by `array.set x`, then the
rest. -/
theorem ASeqT.arrayInitData {s : Store} {C : Context} {x y a w : Nat} {ft : FieldType}
    {f : Frame} {dt : DefType} {i j n : BitVec 32} {v : Val} {bs : List UInt8}
    {a' b : List OpType} (hf : FrameCtx s f C)
    (h : ASeqT s C [.refAnyAddr (.array a), (Val.i32 i).instr, (Val.i32 j).instr,
      (Val.i32 n).instr, .plain (.arrayInitData x y)] ⟨a', b⟩)
    (hx : f.inst.types[x]? = some dt) (hc : dt.comp = some (.array ft))
    (hv : ft.storage.ofBytes bs = some v) :
    ASeqT s C [.refAnyAddr (.array a), (Val.i32 i).instr, v.instr, .plain (.arraySet x),
      .refAnyAddr (.array a), vi32 (i.toNat + 1), vi32 (j.toNat + w), vi32 (n.toNat - 1),
      .plain (.arrayInitData x y)] ⟨a', b⟩ := by
  apply h.replace_fixed (vs := [.ref (.any (.array a)), .i32 i, .i32 j, .i32 n])
  · intro x y hi
    cases hi with | plain hi => cases hi; rfl
  · intro ins out hi hvs
    cases hi with | plain hi =>
      cases hi with | @arrayInitData _ _ _ dt' ft' t' hx' hc' hm hu hy =>
        have he := hf.typeEq hx hx'
        subst he
        rw [hc] at hc'
        cases hc'
        cases hvs with | cons ha _ =>
          have h₁ := ASeqT.snoc (s := s) (C := C) (t₀ := [])
            (ASeqT.values (vs := [.ref (.any (.array a)), .i32 i, v])
              (ts := [.ref ⟨true, .def_ dt'⟩, .num .i32, ft.storage.unpacked])
              (.cons ha (.cons trivial (.cons (ofBytes_typed hv) .nil))))
            (Matches.refl _) (.plain (.arraySet hx' hc hm))
          have h₂ := ASeqT.snoc (s := s) (C := C) (t₀ := [])
            (ASeqT.values (vs := [.ref (.any (.array a)), .i32 (BitVec.ofNat 32 (i.toNat + 1)),
              .i32 (BitVec.ofNat 32 (j.toNat + w)), .i32 (BitVec.ofNat 32 (n.toNat - 1))])
              (ts := [.ref ⟨true, .def_ dt'⟩, .num .i32, .num .i32, .num .i32])
              (.cons ha (.cons trivial (.cons trivial (.cons trivial .nil)))))
            (Matches.refl _) (.plain (.arrayInitData hx' hc hm hu hy))
          exact h₁.append_pure h₂

/-! ## Scalar, cast + external references -/

/-- An `any`-hierarchy payload's heap type is below `any`. -/
theorem heapType_sub_any {s : Store} (hok : StoreOK s) {v : AnyVal} {ht : HeapType}
    (h : v.heapType s = some ht) : HeapType.Sub ht (.abs .any) := by
  cases v with
  | struct a =>
    cases hsi : s.heap.structs[a]? with
    | none => simp [AnyVal.heapType, hsi] at h
    | some si =>
      simp only [AnyVal.heapType, hsi, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨-, fts, hc, -⟩ := hok.structs si (List.mem_of_getElem? hsi)
      exact .trans (.trans (.struct hc) .struct_eq) .eq_any
  | array a =>
    cases hai : s.heap.arrays[a]? with
    | none => simp [AnyVal.heapType, hai] at h
    | some ai =>
      simp only [AnyVal.heapType, hai, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨-, ft, hc, -⟩ := hok.arrays ai (List.mem_of_getElem? hai)
      exact .trans (.trans (.array hc) .array_eq) .eq_any
  | i31 _ =>
    simp only [AnyVal.heapType, Option.some.injEq] at h
    subst h
    exact .trans .i31_eq .eq_any
  | host _ =>
    simp only [AnyVal.heapType, Option.some.injEq] at h
    subst h
    exact .refl _

theorem ASeqT.refI31 {s : Store} {C : Context} {i : BitVec 32} {a b : List OpType}
    (h : ASeqT s C [(Val.i32 i).instr, .plain .refI31] ⟨a, b⟩) :
    ASeqT s C [.refAnyAddr (.i31 (i.setWidth 31))] ⟨a, b⟩ := by
  apply h.replace_fixed (vs := [.i32 i])
  · intro x y hi
    cases hi with | plain hi => cases hi; rfl
  · intro x y hi _
    cases hi with | plain hi => cases hi; exact .single (.refAnyAddr rfl)

theorem ASeqT.i31Get {s : Store} {C : Context} {sx : Sx} {i : BitVec 31} {a b : List OpType}
    (h : ASeqT s C [.refAnyAddr (.i31 i), .plain (.i31Get sx)] ⟨a, b⟩) (v : BitVec 32) :
    ASeqT s C [(Val.i32 v).instr] ⟨a, b⟩ := by
  apply h.replace_fixed (vs := [.ref (.any (.i31 i))])
  · intro x y hi
    cases hi with | plain hi => cases hi; rfl
  · intro x y hi _
    cases hi with | plain hi => cases hi; exact AInstrT.value trivial

theorem ASeqT.refEq {s : Store} {C : Context} {r₁ r₂ : Ref} {a b : List OpType}
    (h : ASeqT s C [(Val.ref r₁).instr, (Val.ref r₂).instr, .plain .refEq] ⟨a, b⟩) (n : Nat) :
    ASeqT s C [vi32 n] ⟨a, b⟩ := by
  apply h.replace_fixed (vs := [.ref r₁, .ref r₂])
  · intro x y hi
    cases hi with | plain hi => cases hi; rfl
  · intro x y hi _
    cases hi with | plain hi => cases hi; exact AInstrT.value trivial

theorem ASeqT.refTest {s : Store} {C : Context} {rt : RefType} {r : Ref} {a b : List OpType}
    (h : ASeqT s C [(Val.ref r).instr, .plain (.refTest rt)] ⟨a, b⟩) (n : Nat) :
    ASeqT s C [vi32 n] ⟨a, b⟩ := by
  apply h.replace_fixed (vs := [.ref r])
  · intro x y hi
    cases hi with | plain hi => cases hi; rfl
  · intro x y hi _
    cases hi with | plain hi => cases hi; exact AInstrT.value trivial

/-- `ref.cast rt` that succeeds: the reference at the cast's (closed) type. -/
theorem ASeqT.refCast {s : Store} {f : Frame} {C : Context} {rt : RefType} {r : Ref}
    {a b : List OpType} (hf : FrameCtx s f C)
    (h : ASeqT s C [(Val.ref r).instr, .plain (.refCast rt)] ⟨a, b⟩)
    (hv : Val.HasType s (.ref r) (.ref (rt.close f.inst.types))) :
    ASeqT s C [(Val.ref r).instr] ⟨a, b⟩ := by
  apply h.replace_fixed (vs := [.ref r])
  · intro x y hi
    cases hi with | plain hi => cases hi; rfl
  · intro x y hi _
    cases hi with | plain hi =>
      cases hi
      rw [hf.types]
      exact AInstrT.value hv

/-- A failed cast to `t₂` of a reference of type `t₁` leaves it at `t₁.diff t₂`. -/
theorem diff_typed {s : Store} {r : Ref} {t₁ t₂ : RefType}
    (h₁ : Val.HasType s (.ref r) (.ref t₁)) (h₂ : ¬ Val.HasType s (.ref r) (.ref t₂)) :
    Val.HasType s (.ref r) (.ref (t₁.diff t₂)) := by
  unfold RefType.diff
  split
  · rename_i hn
    have hr : r ≠ .null := by
      rintro rfl
      exact h₂ hn
    obtain ⟨n, ht⟩ := t₁
    cases n with
    | false => exact h₁
    | true => exact h₁.nonNull hr
  · exact h₁

/-- `br_on_cast l rt₁ rt₂` that succeeds: the reference, then `br l`. -/
theorem ASeqT.brOnCast {s : Store} {f : Frame} {C : Context} {l : Nat} {rt₁ rt₂ : RefType}
    {r : Ref} {a b : List OpType} (hf : FrameCtx s f C)
    (h : ASeqT s C [(Val.ref r).instr, .plain (.brOnCast l rt₁ rt₂)] ⟨a, b⟩)
    (hv : Val.HasType s (.ref r) (.ref (rt₂.close f.inst.types))) :
    ASeqT s C [(Val.ref r).instr, .plain (.br l)] ⟨a, b⟩ := by
  refine ASeqT.drop_top_to h fun hi => ?_
  cases hi with | plain hi =>
    cases hi with | @brOnCast _ _ ts rt _ _ hl _ _ _ h₂ =>
      refine ⟨ops ts, _, rfl, fun _ => ?_⟩
      rw [← hf.types] at hv
      have h1 := (AInstrT.value (s := s) (C := C)
        (hv.sub (show ValType.Sub (.ref _) (.ref _) from h₂))).frame (ops ts)
      simp only [List.append_nil] at h1
      have hm : Matches (ops ts ++ [.val (.ref rt)]) (ops (ts ++ [.ref rt])) := by
        simpa [ops] using Matches.refl (ops ts ++ [.val (.ref rt)])
      have h2 := ASeqT.snoc (t₀ := []) h1 hm (by
        rw [ASeqT.after_pure C (by simp [↓Val.instr_sets']) (by simp [↓Val.instr_dead'])]
        exact .plain (.br (t₁ := [])
          (t₂ := ops ts ++ [.val (.ref ((rt₁.close C.types).diff (rt₂.close C.types)))]) hl))
      simpa using h2

/-- `br_on_cast l rt₁ rt₂` that fails: the reference stays, at `rt₁.diff rt₂`. -/
theorem ASeqT.brOnCastFall {s : Store} {f : Frame} {C : Context} {l : Nat} {rt₁ rt₂ : RefType}
    {r : Ref} {a b : List OpType} (hf : FrameCtx s f C)
    (h : ASeqT s C [(Val.ref r).instr, .plain (.brOnCast l rt₁ rt₂)] ⟨a, b⟩)
    (hv : ¬ Val.HasType s (.ref r) (.ref (rt₂.close f.inst.types))) :
    ASeqT s C [(Val.ref r).instr] ⟨a, b⟩ := by
  refine ASeqT.retype_top h fun hi => ?_
  cases hi with | plain hi =>
    cases hi with | @brOnCast _ _ ts rt _ _ hl _ _ _ h₂ =>
      refine ⟨ops ts, _, _, rfl, rfl, fun h₁ => ?_⟩
      rw [← hf.types] at hv
      exact diff_typed h₁ hv

/-- `br_on_cast_fail l rt₁ rt₂` that fails: the reference at `rt₁.diff rt₂`, then `br l`. -/
theorem ASeqT.brOnCastFail {s : Store} {f : Frame} {C : Context} {l : Nat} {rt₁ rt₂ : RefType}
    {r : Ref} {a b : List OpType} (hf : FrameCtx s f C)
    (h : ASeqT s C [(Val.ref r).instr, .plain (.brOnCastFail l rt₁ rt₂)] ⟨a, b⟩)
    (hv : ¬ Val.HasType s (.ref r) (.ref (rt₂.close f.inst.types))) :
    ASeqT s C [(Val.ref r).instr, .plain (.br l)] ⟨a, b⟩ := by
  refine ASeqT.drop_top_to h fun hi => ?_
  cases hi with | plain hi =>
    cases hi with | @brOnCastFail _ _ ts rt _ _ hl _ _ _ h₂ =>
      refine ⟨ops ts, _, rfl, fun h₁ => ?_⟩
      rw [← hf.types] at hv
      have h1 := (AInstrT.value (s := s) (C := C)
        ((diff_typed h₁ hv).sub (show ValType.Sub (.ref _) (.ref _) from h₂))).frame (ops ts)
      simp only [List.append_nil] at h1
      have hm : Matches (ops ts ++ [.val (.ref rt)]) (ops (ts ++ [.ref rt])) := by
        simpa [ops] using Matches.refl (ops ts ++ [.val (.ref rt)])
      have h2 := ASeqT.snoc (t₀ := []) h1 hm (by
        rw [ASeqT.after_pure C (by simp [↓Val.instr_sets']) (by simp [↓Val.instr_dead'])]
        exact .plain (.br (t₁ := []) (t₂ := ops ts ++ [.val (.ref (rt₂.close C.types))]) hl))
      simpa using h2

/-- `br_on_cast_fail l rt₁ rt₂` that succeeds: the reference stays, at `rt₂`. -/
theorem ASeqT.brOnCastFailFall {s : Store} {f : Frame} {C : Context} {l : Nat}
    {rt₁ rt₂ : RefType} {r : Ref} {a b : List OpType} (hf : FrameCtx s f C)
    (h : ASeqT s C [(Val.ref r).instr, .plain (.brOnCastFail l rt₁ rt₂)] ⟨a, b⟩)
    (hv : Val.HasType s (.ref r) (.ref (rt₂.close f.inst.types))) :
    ASeqT s C [(Val.ref r).instr] ⟨a, b⟩ := by
  refine ASeqT.retype_top h fun hi => ?_
  cases hi with | plain hi =>
    cases hi with | @brOnCastFail _ _ ts rt _ _ hl _ _ _ _ =>
      refine ⟨ops ts, _, _, rfl, rfl, fun _ => ?_⟩
      rw [← hf.types] at hv
      exact hv

theorem ASeqT.externConvertAnyNull {s : Store} {C : Context} {a b : List OpType}
    (h : ASeqT s C [.refNullAddr, .plain .externConvertAny] ⟨a, b⟩) :
    ASeqT s C [.refNullAddr] ⟨a, b⟩ := by
  apply h.replace_fixed (vs := [.ref .null])
  · intro x y hi
    cases hi with | plain hi => cases hi; rfl
  · intro x y hi hvs
    cases hi with | plain hi =>
      cases hi with | @externConvertAny _ n =>
      cases hvs with | cons hv _ =>
        exact AInstrT.value (v := .ref .null) (t := .ref ⟨n, .abs .extern⟩) (show n = true from hv)

theorem ASeqT.externConvertAny {s : Store} {C : Context} {v : AnyVal} {a b : List OpType}
    (h : ASeqT s C [.refAnyAddr v, .plain .externConvertAny] ⟨a, b⟩) :
    ASeqT s C [.refExternAddr v] ⟨a, b⟩ := by
  apply h.replace_fixed (vs := [.ref (.any v)])
  · intro x y hi
    cases hi with | plain hi => cases hi; rfl
  · intro x y hi hvs
    cases hi with | plain hi =>
      cases hi with | @externConvertAny _ n =>
      cases hvs with | cons hv _ =>
        obtain ⟨ht, hht, -⟩ := hv
        exact ASeqT.single_sub (.refExternAddr (by simp [hht])) (Matches.refl [])
          (.cons (show OpType.Matches (.val (.ref ⟨false, .abs .extern⟩))
            (.val (.ref ⟨n, .abs .extern⟩)) from ⟨(fun h => nomatch h), .refl _⟩) .nil)

theorem ASeqT.anyConvertExternNull {s : Store} {C : Context} {a b : List OpType}
    (h : ASeqT s C [.refNullAddr, .plain .anyConvertExtern] ⟨a, b⟩) :
    ASeqT s C [.refNullAddr] ⟨a, b⟩ := by
  apply h.replace_fixed (vs := [.ref .null])
  · intro x y hi
    cases hi with | plain hi => cases hi; rfl
  · intro x y hi hvs
    cases hi with | plain hi =>
      cases hi with | @anyConvertExtern _ n =>
      cases hvs with | cons hv _ =>
        exact AInstrT.value (v := .ref .null) (t := .ref ⟨n, .abs .any⟩) (show n = true from hv)

theorem ASeqT.anyConvertExtern {s : Store} {C : Context} {v : AnyVal} {a b : List OpType}
    (hok : StoreOK s) (h : ASeqT s C [.refExternAddr v, .plain .anyConvertExtern] ⟨a, b⟩) :
    ASeqT s C [.refAnyAddr v] ⟨a, b⟩ := by
  apply h.replace_fixed (vs := [.ref (.extern v)])
  · intro x y hi
    cases hi with | plain hi => cases hi; rfl
  · intro x y hi hvs
    cases hi with | plain hi =>
      cases hi with | @anyConvertExtern _ n =>
      cases hvs with | cons hv _ =>
        obtain ⟨hs, -⟩ := hv
        obtain ⟨ht, hht⟩ := Option.isSome_iff_exists.mp hs
        exact ASeqT.single_sub (.refAnyAddr hht) (Matches.refl [])
          (.cons (show OpType.Matches (.val (.ref ⟨false, ht⟩)) (.val (.ref ⟨n, .abs .any⟩)) from
            ⟨(fun h => nomatch h), heapType_sub_any hok hht⟩) .nil)

/-! ## Progress: what a typed reference is, and the steps' premises -/

theorem abs_not_sub_def {a : AbsHeapType} {e : DefType} (ha : a ≠ .none) (hb : a ≠ .nofunc)
    (h : HeapType.Sub (.abs a) (.def_ e)) : False := by
  have h' := Valid.Check.heapSub_absDef.mp (Valid.Check.heapSub_iff.mpr h)
  rcases h'.1 with rfl | rfl <;> contradiction

/-- A defined type below an abstract one: its composite's kind is below it. -/
theorem def_sub_abs {d : DefType} {b : AbsHeapType} (h : HeapType.Sub (.def_ d) (.abs b)) :
    ∃ c, d.comp = some c ∧ Valid.Check.absSub c.kind b = true :=
  Valid.Check.heapSub_defAbs.mp (Valid.Check.heapSub_iff.mpr h)

/-- A function instance's type is a function type. -/
theorem funcInst_comp {s : Store} (hok : StoreOK s) {a : Nat} {fi : FuncInst}
    (hfi : s.funcs[a]? = some fi) : ∃ ft, fi.type.comp = some (.func ft) := by
  have hf := hok.funcs fi (List.mem_of_getElem? hfi)
  have he : ∃ ft, fi.type.expand = some ft := by
    cases fi with
    | wasm dt inst code => obtain ⟨-, C, -, -, ft, he, -⟩ := hf; exact ⟨ft, he⟩
    | host dt id => exact hf.2
  obtain ⟨ft, he⟩ := he
  simp only [DefType.expand] at he
  split at he
  · rename_i f hc
    cases he
    exact ⟨_, hc⟩
  · cases he

/-- A reference typed at a concrete type: null, a function, a struct or an array instance, each
of a type below it. -/
theorem ref_def_cases {s : Store} {r : Ref} {n : Bool} {dt : DefType}
    (hv : Val.HasType s (.ref r) (.ref ⟨n, .def_ dt⟩)) :
    r = .null ∨ (∃ a fi, r = .func a ∧ s.funcs[a]? = some fi ∧ DefType.Sub fi.type dt) ∨
      (∃ a si, r = .any (.struct a) ∧ s.heap.structs[a]? = some si ∧ DefType.Sub si.type dt) ∨
      (∃ a ai, r = .any (.array a) ∧ s.heap.arrays[a]? = some ai ∧ DefType.Sub ai.type dt) := by
  cases r with
  | null => exact .inl rfl
  | func a =>
    obtain ⟨fi, hfi, -, hs⟩ := hv
    exact .inr (.inl ⟨a, fi, rfl, hfi, hs.def_inv⟩)
  | any v =>
    obtain ⟨h, hh, -, hs⟩ := hv
    cases v with
    | struct a =>
      cases hsi : s.heap.structs[a]? with
      | none => simp [AnyVal.heapType, hsi] at hh
      | some si =>
        simp only [AnyVal.heapType, hsi, Option.map_some, Option.some.injEq] at hh
        subst hh
        exact .inr (.inr (.inl ⟨a, si, rfl, hsi, hs.def_inv⟩))
    | array a =>
      cases hai : s.heap.arrays[a]? with
      | none => simp [AnyVal.heapType, hai] at hh
      | some ai =>
        simp only [AnyVal.heapType, hai, Option.map_some, Option.some.injEq] at hh
        subst hh
        exact .inr (.inr (.inr ⟨a, ai, rfl, hai, hs.def_inv⟩))
    | i31 i =>
      simp only [AnyVal.heapType, Option.some.injEq] at hh
      subst hh
      exact (abs_not_sub_def (by decide) (by decide) hs).elim
    | host t =>
      simp only [AnyVal.heapType, Option.some.injEq] at hh
      subst hh
      exact (abs_not_sub_def (by decide) (by decide) hs).elim
  | extern v =>
    obtain ⟨-, hh⟩ := hv
    cases hh
  | exn a =>
    obtain ⟨-, hh⟩ := hv
    cases hh

/-- A reference typed at a concrete struct type: null or a struct. -/
theorem ref_struct_cases {s : Store} (hok : StoreOK s) {r : Ref} {n : Bool} {dt : DefType}
    {fts : List FieldType} (hc : dt.comp = some (.struct fts))
    (hv : Val.HasType s (.ref r) (.ref ⟨n, .def_ dt⟩)) :
    r = .null ∨ ∃ a, r = .any (.struct a) := by
  rcases ref_def_cases hv with h | ⟨a, fi, rfl, hfi, hs⟩ | ⟨a, si, rfl, -, -⟩ |
      ⟨a, ai, rfl, hai, hs⟩
  · exact .inl h
  · obtain ⟨ft, hft⟩ := funcInst_comp hok hfi
    have hk := hs.kind
    rw [hft, hc] at hk
    cases hk
  · exact .inr ⟨a, rfl⟩
  · obtain ⟨-, ft, hft, -⟩ := hok.arrays ai (List.mem_of_getElem? hai)
    have hk := hs.kind
    rw [hft, hc] at hk
    cases hk

/-- A reference typed at a concrete array type: null or an array. -/
theorem ref_array_cases {s : Store} (hok : StoreOK s) {r : Ref} {n : Bool} {dt : DefType}
    {ft : FieldType} (hc : dt.comp = some (.array ft))
    (hv : Val.HasType s (.ref r) (.ref ⟨n, .def_ dt⟩)) :
    r = .null ∨ ∃ a, r = .any (.array a) := by
  rcases ref_def_cases hv with h | ⟨a, fi, rfl, hfi, hs⟩ | ⟨a, si, rfl, hsi, hs⟩ |
      ⟨a, ai, rfl, -, -⟩
  · exact .inl h
  · obtain ⟨ft', hft⟩ := funcInst_comp hok hfi
    have hk := hs.kind
    rw [hft, hc] at hk
    cases hk
  · obtain ⟨-, fts, hft, -⟩ := hok.structs si (List.mem_of_getElem? hsi)
    have hk := hs.kind
    rw [hft, hc] at hk
    cases hk
  · exact .inr ⟨a, rfl⟩

/-- A reference typed at a concrete function type: null or a function. -/
theorem ref_func_cases {s : Store} (hok : StoreOK s) {r : Ref} {n : Bool} {dt : DefType}
    {ft : FuncType} (he : dt.expand = some ft)
    (hv : Val.HasType s (.ref r) (.ref ⟨n, .def_ dt⟩)) :
    r = .null ∨ ∃ a, r = .func a := by
  have hc : dt.comp = some (.func ft) := by
    simp only [DefType.expand] at he
    split at he
    · rename_i f hc
      cases he
      exact hc
    · cases he
  rcases ref_def_cases hv with h | ⟨a, fi, rfl, -, -⟩ | ⟨a, si, rfl, hsi, hs⟩ |
      ⟨a, ai, rfl, hai, hs⟩
  · exact .inl h
  · exact .inr ⟨a, rfl⟩
  · obtain ⟨-, fts, hft, -⟩ := hok.structs si (List.mem_of_getElem? hsi)
    have hk := hs.kind
    rw [hft, hc] at hk
    cases hk
  · obtain ⟨-, ft', hft, -⟩ := hok.arrays ai (List.mem_of_getElem? hai)
    have hk := hs.kind
    rw [hft, hc] at hk
    cases hk

/-- A reference typed at an abstract heap type `b`: null, a function or `any` payload whose heap
type is below `b`, or an `extern`/`exn` reference exactly at `extern`/`exn`. -/
theorem ref_abs_cases {s : Store} (hok : StoreOK s) {r : Ref} {n : Bool} {b : AbsHeapType}
    (hv : Val.HasType s (.ref r) (.ref ⟨n, .abs b⟩)) :
    r = .null ∨ (∃ a, r = .func a ∧ Valid.Check.absSub .func b = true) ∨
      (∃ a, r = .any (.struct a) ∧ Valid.Check.absSub .struct b = true) ∨
      (∃ a, r = .any (.array a) ∧ Valid.Check.absSub .array b = true) ∨
      (∃ i, r = .any (.i31 i) ∧ Valid.Check.absSub .i31 b = true) ∨
      (∃ t, r = .any (.host t) ∧ Valid.Check.absSub .any b = true) ∨
      (∃ v, r = .extern v ∧ b = .extern) ∨ (∃ a, r = .exn a ∧ b = .exn) := by
  cases r with
  | null => exact .inl rfl
  | func a =>
    obtain ⟨fi, hfi, -, hs⟩ := hv
    obtain ⟨c, hc, hk⟩ := def_sub_abs hs
    obtain ⟨ft, hft⟩ := funcInst_comp hok hfi
    rw [hft] at hc
    cases hc
    exact .inr (.inl ⟨a, rfl, hk⟩)
  | any v =>
    obtain ⟨h, hh, -, hs⟩ := hv
    cases v with
    | struct a =>
      cases hsi : s.heap.structs[a]? with
      | none => simp [AnyVal.heapType, hsi] at hh
      | some si =>
        simp only [AnyVal.heapType, hsi, Option.map_some, Option.some.injEq] at hh
        subst hh
        obtain ⟨c, hc, hk⟩ := def_sub_abs hs
        obtain ⟨-, fts, hft, -⟩ := hok.structs si (List.mem_of_getElem? hsi)
        rw [hft] at hc
        cases hc
        exact .inr (.inr (.inl ⟨a, rfl, hk⟩))
    | array a =>
      cases hai : s.heap.arrays[a]? with
      | none => simp [AnyVal.heapType, hai] at hh
      | some ai =>
        simp only [AnyVal.heapType, hai, Option.map_some, Option.some.injEq] at hh
        subst hh
        obtain ⟨c, hc, hk⟩ := def_sub_abs hs
        obtain ⟨-, ft, hft, -⟩ := hok.arrays ai (List.mem_of_getElem? hai)
        rw [hft] at hc
        cases hc
        exact .inr (.inr (.inr (.inl ⟨a, rfl, hk⟩)))
    | i31 i =>
      simp only [AnyVal.heapType, Option.some.injEq] at hh
      subst hh
      exact .inr (.inr (.inr (.inr (.inl ⟨i, rfl, Valid.Check.heapSub_abs.mp
        (Valid.Check.heapSub_iff.mpr hs)⟩))))
    | host t =>
      simp only [AnyVal.heapType, Option.some.injEq] at hh
      subst hh
      exact .inr (.inr (.inr (.inr (.inr (.inl ⟨t, rfl, Valid.Check.heapSub_abs.mp
        (Valid.Check.heapSub_iff.mpr hs)⟩)))))
  | extern v =>
    obtain ⟨-, hh⟩ := hv
    cases hh
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨v, rfl, rfl⟩))))))
  | exn a =>
    obtain ⟨-, hh⟩ := hv
    cases hh
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨a, rfl, rfl⟩))))))

theorem default_some {t : ValType} (h : t.defaultable = true) : ∃ v, t.default = some v := by
  cases t with
  | num n => cases n <;> exact ⟨_, rfl⟩
  | ref r =>
    simp only [ValType.defaultable] at h
    exact ⟨.ref .null, by simp [ValType.default, h]⟩

theorem defaults_some : ∀ {fts : List FieldType},
    (∀ ft ∈ fts, ft.storage.unpacked.defaultable = true) →
      ∃ vs, fts.mapM (·.storage.unpacked.default) = some vs
  | [], _ => ⟨[], rfl⟩
  | ft :: fts, h => by
    obtain ⟨v, hv⟩ := default_some (h ft (by simp))
    obtain ⟨vs, hvs⟩ := defaults_some (fts := fts) fun ft' hft' => h ft' (by simp [hft'])
    exact ⟨v :: vs, by simp [hv, hvs]⟩

theorem packFields_some {s : Store} : ∀ {fts : List FieldType} {vs : List Val},
    List.Forall₂ (Val.HasType s) vs (fts.map (·.storage.unpacked)) →
      ∃ fvs, packFields fts vs = some fvs
  | [], [], _ => ⟨[], rfl⟩
  | ft :: fts, v :: vs, .cons hv hvs => by
    obtain ⟨fv, hfv⟩ := packVal_some hv
    obtain ⟨fvs, hfvs⟩ := packFields_some hvs
    exact ⟨fv :: fvs, by simp [packFields, hfv, hfvs]⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem mapM_packVal_some {s : Store} {t : StorageType} : ∀ {vs : List Val},
    (∀ v ∈ vs, v.HasType s t.unpacked) → ∃ fvs, vs.mapM t.packVal = some fvs
  | [], _ => ⟨[], rfl⟩
  | v :: vs, h => by
    obtain ⟨fv, hfv⟩ := packVal_some (h v (by simp))
    obtain ⟨fvs, hfvs⟩ := mapM_packVal_some (vs := vs) fun w hw => h w (by simp [hw])
    exact ⟨fv :: fvs, by simp [hfv, hfvs]⟩

theorem ofBytes_some {t : StorageType} {nt : NumType} (hu : t.unpacked = .num nt)
    (bs : List UInt8) : ∃ v, t.ofBytes bs = some v := by
  cases t with
  | val t =>
    simp only [StorageType.unpacked] at hu
    subst hu
    exact ⟨_, rfl⟩
  | pack p => exact ⟨_, rfl⟩

theorem byteWidth_some {t : StorageType} {nt : NumType} (hu : t.unpacked = .num nt) :
    ∃ w, t.byteWidth = some w := by
  cases t with
  | val t =>
    simp only [StorageType.unpacked] at hu
    subst hu
    exact ⟨_, rfl⟩
  | pack p => exact ⟨_, rfl⟩

theorem mapM_ofBytes_some {t : StorageType} {nt : NumType} (hu : t.unpacked = .num nt)
    (g : Nat → List UInt8) : ∀ ks : List Nat, ∃ vs, ks.mapM (fun k => t.ofBytes (g k)) = some vs
  | [] => ⟨[], rfl⟩
  | k :: ks => by
    obtain ⟨v, hv⟩ := ofBytes_some hu (g k)
    obtain ⟨vs, hvs⟩ := mapM_ofBytes_some hu g ks
    exact ⟨v :: vs, by simp [hv, hvs]⟩

end FVA.Wasm.Valid
