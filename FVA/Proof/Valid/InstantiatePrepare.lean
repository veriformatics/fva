import FVA.Proof.Valid.InstantiateCode
import FVA.Proof.Exec.Instantiate

/-!
# Instantiation over the prepared trace is well typed (contract U31 C4, C6)

The preparation evaluates each initializer in a store that lacks the module's functions (their
addresses are reserved). Its runs are typed in that store with host placeholders of the reserved
functions' types after its own functions (`Ref.withFuncs`; constant instructions read no function
instance, `Ref.evalExpr_const`), where every intermediate store is valid, so preservation types
each initializer's value and allocation; the final allocation then agrees with the placeholder
store on every function's type, the heap and the exceptions, so the typing transfers.
-/

namespace FVA.Wasm.Valid.InitProof

open FVA.Wasm FVA.Wasm.Exec

/-! ## Constant code reads the types, functions, references and globals alone -/

theorem InstrT.restrict {C C' : Context} {i : Instr} {st : StackType} (h : InstrT C i st)
    (hi : Ref.isConstInstr i = true) (hty : C'.types = C.types) (hf : C'.funcs = C.funcs)
    (hr : ∀ x ∈ C.refs, x ∈ C'.refs)
    (hg : ∀ (x : Nat) (gt : GlobalType), C.globals[x]? = some gt → C'.globals[x]? = some gt) :
    InstrT C' i st := by
  cases h with
  | iconst hn => exact .iconst hn
  | fconst hn => exact .fconst hn
  | refNull hs =>
    have h' := InstrT.refNull (C := C') (by rw [hty]; exact hs)
    rwa [hty] at h'
  | refFunc hx hm => exact .refFunc (hf ▸ hx) (hr _ hm)
  | globalGet hx => exact .globalGet (hg _ _ hx)
  | refI31 => exact .refI31
  | externConvertAny => exact .externConvertAny
  | anyConvertExtern => exact .anyConvertExtern
  | structNew hx hc => exact .structNew (hty ▸ hx) hc
  | structNewDefault hx hc hd => exact .structNewDefault (hty ▸ hx) hc hd
  | arrayNew hx hc => exact .arrayNew (hty ▸ hx) hc
  | arrayNewDefault hx hc hd => exact .arrayNewDefault (hty ▸ hx) hc hd
  | arrayNewFixed hx hc hn => exact .arrayNewFixed (hty ▸ hx) hc hn
  | _ => simp [Ref.isConstInstr] at hi

theorem SeqT.restrict {C C' : Context} {es : List Instr} {st : StackType} (h : SeqT C es st)
    (he : ∀ i ∈ es, Ref.isConstInstr i = true) (hty : C'.types = C.types)
    (hf : C'.funcs = C.funcs) (hr : ∀ x ∈ C.refs, x ∈ C'.refs)
    (hg : ∀ (x : Nat) (gt : GlobalType), C.globals[x]? = some gt → C'.globals[x]? = some gt) :
    SeqT C' es st := by
  induction h using SeqT.rec (motive_1 := fun _ _ _ _ => True) generalizing C' <;> try trivial
  case nil => exact .nil
  case snoc hs hm hi ih _ =>
    refine .snoc (ih (fun i h => he i (List.mem_append_left _ h)) hty hf hr hg) hm ?_
    exact InstrT.restrict hi (he _ (List.mem_append_right _ (List.mem_singleton_self _))) hty hf
      hr hg
  case sub hs hm ih => exact .sub (ih he hty hf hr hg) hm

theorem ExprT.restrict {C C' : Context} {e : Expr} {ts : List ValType} (h : ExprT C e ts)
    (he : ∀ i ∈ e, Ref.isConstInstr i = true) (hty : C'.types = C.types)
    (hf : C'.funcs = C.funcs) (hr : ∀ x ∈ C.refs, x ∈ C'.refs)
    (hg : ∀ (x : Nat) (gt : GlobalType), C.globals[x]? = some gt → C'.globals[x]? = some gt) :
    ExprT C' e ts := by
  obtain ⟨t', hs, hm⟩ := h
  exact ⟨t', SeqT.restrict hs he hty hf hr hg, hm⟩

/-- A validated constant instruction is one the preparation evaluates. -/
theorem constInstr_eval {C : Context} {i : Instr} (h : ConstInstr C i) :
    Ref.isConstInstr i = true := by
  cases i <;> simp only [ConstInstr] at h <;> rfl

/-! ## Store extension along a run -/

theorem listExtends_trans {α : Type} {R : α → α → Prop} {xs ys zs : List α}
    (h₁ : ListExtends R xs ys) (h₂ : ListExtends R ys zs)
    (ht : ∀ a b c, R a b → R b c → R a c) : ListExtends R xs zs := by
  intro i a ha
  obtain ⟨b, hb, hab⟩ := h₁ i a ha
  obtain ⟨c, hc, hbc⟩ := h₂ i b hb
  exact ⟨c, hc, ht a b c hab hbc⟩

theorem extends_trans {s₀ s₁ s₂ : Store} (h₁ : s₀.Extends s₁) (h₂ : s₁.Extends s₂) :
    s₀.Extends s₂ := by
  refine ⟨listExtends_trans h₁.1 h₂.1 (fun _ _ _ => Eq.trans),
    listExtends_trans h₁.2.1 h₂.2.1 ?_,
    listExtends_trans h₁.2.2.1 h₂.2.2.1 ?_,
    listExtends_trans h₁.2.2.2.1 h₂.2.2.2.1 ?_,
    listExtends_trans h₁.2.2.2.2.1 h₂.2.2.2.2.1 ?_,
    listExtends_trans h₁.2.2.2.2.2.1 h₂.2.2.2.2.2.1 ?_,
    listExtends_trans h₁.2.2.2.2.2.2.1 h₂.2.2.2.2.2.2.1 (fun _ _ _ => Eq.trans),
    listExtends_trans h₁.2.2.2.2.2.2.2.1 h₂.2.2.2.2.2.2.2.1 (fun _ _ _ => Eq.trans),
    listExtends_trans h₁.2.2.2.2.2.2.2.2.1 h₂.2.2.2.2.2.2.2.2.1 ?_,
    listExtends_trans h₁.2.2.2.2.2.2.2.2.2 h₂.2.2.2.2.2.2.2.2.2 ?_⟩
  · intro a b c hab hbc
    exact ⟨hbc.1.trans hab.1, hbc.2.1.trans hab.2.1, Nat.le_trans hab.2.2 hbc.2.2⟩
  · intro a b c hab hbc
    exact ⟨hbc.1.trans hab.1, Nat.le_trans hab.2 hbc.2⟩
  · intro a b c hab hbc
    refine ⟨hbc.1.trans hab.1, ?_⟩
    rcases hab.2 with hv | he
    · exact .inl hv
    · rcases hbc.2 with hv | he'
      · exact .inl (by simpa only [hab.1] using hv)
      · exact .inr (he'.trans he)
  · intro a b c hab hbc
    refine ⟨hbc.1.trans hab.1, ?_⟩
    rcases hbc.2 with he' | he'
    · rcases hab.2 with he | he
      · exact .inl (he'.trans he)
      · exact .inr (he'.trans he)
    · exact .inr he'
  · intro a b c hab hbc
    rcases hbc with he' | he'
    · rcases hab with he | he
      · exact .inl (he'.trans he)
      · exact .inr (he'.trans he)
    · exact .inr he'
  · intro a b c hab hbc
    refine ⟨hbc.1.trans hab.1, hbc.2.1.trans hab.2.1, fun fs hfs i f hf hm => ?_⟩
    rw [hbc.2.2 fs (by rw [hab.1]; exact hfs) i f hf hm, hab.2.2 fs hfs i f hf hm]
  · intro a b c hab hbc
    refine ⟨hbc.1.trans hab.1, hbc.2.1.trans hab.2.1, fun f hf hm => ?_⟩
    rw [hbc.2.2 f (by rw [hab.1]; exact hf) hm, hab.2.2 f hf hm]

theorem preservation_path (pres : Preservation) {H : HostSem} (hh : TypeSoundHost H)
    {c c' : Config} {ts : List ValType} (hc : ConfigOK c ts) (steps : Steps H c c') :
    c.store.Extends c'.store ∧ ConfigOK c' ts := by
  induction steps with
  | refl => exact ⟨Store.Extends.refl _, hc⟩
  | tail h step ih =>
    obtain ⟨hext, htyped⟩ := pres H _ _ ts hh ih.2 step
    exact ⟨extends_trans ih.1 hext, htyped⟩

/-! ## The evaluation's typing store -/

/-- A host whose every call diverges: type sound (preservation needs one; constant code calls
no host). -/
def divergeHost : HostSem := fun _ _ _ o => o = .diverged

theorem divergeHost_sound : TypeSoundHost divergeHost := by
  refine ⟨fun s a dt ft id args _ _ _ => ⟨⟨.diverged, rfl⟩, fun o ho => ?_⟩,
    fun s a dt ft id args o _ _ _ _ ho => ?_⟩
  · cases ho
    trivial
  · cases ho
    trivial

/-- Host placeholders of a module's functions at their defined types (the addresses preparation
reserves). -/
def holders (m : Module) : List FuncInst :=
  m.funcs.map fun fn => .host (m.defTypes[fn.type]?.getD ⟨[], 0⟩) 0

theorem holders_ok {m : Module} (hv : ModuleValid m) (s : Store) :
    ∀ fi ∈ holders m, FuncInstOK s fi := by
  intro fi hfi
  obtain ⟨fn, hfn, rfl⟩ := List.mem_map.mp hfi
  obtain ⟨dt, hft⟩ := hv.funcs fn hfn
  have hdt : m.defTypes[fn.type]? = some dt := hft.1
  obtain ⟨ft, he, -⟩ := hft.2
  rw [defTypes_getD hdt]
  exact ⟨defTypes_ok hv.types hv.groups dt (List.mem_of_getElem? hdt), ft, he⟩

theorem extends_withFuncs (s : Store) (P : List FuncInst) : s.Extends (Ref.withFuncs s P) := by
  have hr := Store.Extends.refl s
  exact ⟨fun _ x hx => ⟨x, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1 ▸ hx,
    rfl⟩, hr.2⟩

theorem StoreOK.withFuncs {s : Store} (h : StoreOK s) {P : List FuncInst}
    (hP : ∀ fi ∈ P, FuncInstOK (Ref.withFuncs s P) fi) : StoreOK (Ref.withFuncs s P) := by
  have he := extends_withFuncs s P
  refine ⟨h.tags, fun fi hfi => ?_, ?_, h.mems,
    fun gi hgi => ⟨(h.globals gi hgi).1, he.value (h.globals gi hgi).2⟩,
    fun ei hei => ⟨(h.elems ei hei).1, fun r hr => he.value ((h.elems ei hei).2 r hr)⟩, ?_,
    (h.heap_extends he rfl).1, (h.heap_extends he rfl).2⟩
  · rcases List.mem_append.mp hfi with hfi | hfi
    · exact (h.funcs fi hfi).extends he
    · exact hP fi hfi
  · intro ti hti
    obtain ⟨hok, hcl, hlen, href⟩ := h.tables ti hti
    exact ⟨hok, hcl, hlen, fun r hr => he.value (href r hr)⟩
  · intro e hx
    obtain ⟨ti, ts, hti, hts, hfs⟩ := h.exns e hx
    exact ⟨ti, ts, hti, hts, he.values hfs⟩

/-- The context typing an evaluation instance: the module's types and function types, the given
globals, every function index a reference; nothing else. -/
def prepCtx (m : Module) (nf : Nat) (gts : List GlobalType) : Context :=
  { types := m.defTypes, funcs := (moduleContext m).funcs, globals := gts, refs := List.range nf }

/-- The placeholder store and the allocation agree on every function's type. -/
theorem holders_types {s x : Store} {m : Module} {imports : List ExternVal} (hx : x.funcs = s.funcs)
    (gvals : List Val) (trefs : List Ref) (erefs : List (List Ref)) {a : Nat} {fi : FuncInst}
    (h : (allocModule s m imports gvals trefs erefs).1.funcs[a]? = some fi) :
    ∃ fi', (Ref.withFuncs x (holders m)).funcs[a]? = some fi' ∧ fi'.type = fi.type := by
  have hmap : (allocModule s m imports gvals trefs erefs).1.funcs.map (·.type) =
      (Ref.withFuncs x (holders m)).funcs.map (·.type) := by
    simp [allocModule, holders, hx, FuncInst.type]
  have h₁ : ((allocModule s m imports gvals trefs erefs).1.funcs.map (·.type))[a]? =
      some fi.type := by simp [h]
  rw [hmap, List.getElem?_map] at h₁
  obtain ⟨fi', hfi', heq⟩ := Option.map_eq_some_iff.mp h₁
  exact ⟨fi', hfi', heq⟩

/-- An evaluation instance (`instZero` with globals `gas`) is typed by `prepCtx` in a store with
the module's functions as placeholders and the globals `gas` names at their types. -/
theorem prep_instance {s x : Store} {m : Module} {imports : List ExternVal}
    (hv : ModuleValid m) (hm : ImportsMatch s m imports) (hx : x.funcs = s.funcs)
    {gas : List Nat} {gts : List GlobalType}
    (hg : List.Forall₂ (fun a gt => ∃ gi, x.globals[a]? = some gi ∧ gi.type.Sub gt) gas gts) :
    ModuleInstT (Ref.withFuncs x (holders m)) { instZero s m imports with globals := gas }
      (prepCtx m (instZero s m imports).funcs.length gts) := by
  have hf := alloc_funcs hv hm [] [] []
  refine ⟨rfl, defTypes_ok hv.types hv.groups, .nil, ?_, .nil, .nil, hg, .nil,
    ⟨rfl, by simp [instZero]⟩, by simp [instZero], by simp [instZero], rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact hf.imp fun a dt ⟨fi, hfi, hsub⟩ => by
    obtain ⟨fi', hfi', heq⟩ := holders_types hx [] [] [] hfi
    exact ⟨fi', hfi', heq ▸ hsub⟩

/-- One initializer, typed under an evaluation instance's context: in the placeholder store its
evaluation keeps the store valid, extends it, and yields a value of the initializer's type. -/
theorem evalExpr_typed (pres : Preservation) {x x' : Store} {inst : ModuleInst} {C : Context}
    {e : Expr} {t : ValType} {v : Val} (P : List FuncInst)
    (hok : StoreOK (Ref.withFuncs x P)) (hinst : ModuleInstT (Ref.withFuncs x P) inst C)
    (he : ExprT C e [t]) (hc : ∀ i ∈ e, Ref.isConstInstr i = true) (h : EvalExpr x inst e x' v) :
    Ref.HeapOnly x x' ∧ (Ref.withFuncs x P).Extends (Ref.withFuncs x' P) ∧
      StoreOK (Ref.withFuncs x' P) ∧ v.HasType (Ref.withFuncs x' P) t := by
  obtain ⟨hshape, hsteps⟩ := Ref.evalExpr_const hc h divergeHost P
  obtain ⟨t', hs, hm⟩ := he
  have hcfg : ConfigOK ⟨Ref.withFuncs x P, ⟨[], inst⟩, e.map .plain⟩ [t] :=
    ⟨hok, C, empty_frame hinst, .sub (ASeqT.plain hs) hm⟩
  obtain ⟨hext, hok', D, -, hv⟩ := preservation_path pres divergeHost_sound hcfg hsteps
  obtain ⟨ts, hmt, hvs⟩ := ASeqT.values_inv (vs := [v]) hv
  cases hvs with | cons hvt hnil =>
    cases hnil
    simp only [List.nil_append, ops, List.map_cons, List.map_nil] at hmt
    cases hmt with | cons hsub _ =>
      exact ⟨hshape, hext, hok', hvt.sub hsub⟩

/-! ## Typing reads the functions' types, the heap and the exception count -/

/-- Two stores agree on everything value typing reads. -/
structure TypingAgree (s₁ s₂ : Store) : Prop where
  funcs : s₁.funcs.map (·.type) = s₂.funcs.map (·.type)
  heap : s₁.heap = s₂.heap
  exns : s₁.exns.length = s₂.exns.length

theorem TypingAgree.value {s₁ s₂ : Store} (h : TypingAgree s₁ s₂) {v : Val} {t : ValType}
    (hv : v.HasType s₁ t) : v.HasType s₂ t := by
  have hany : ∀ w : AnyVal, w.heapType s₁ = w.heapType s₂ := by
    intro w
    cases w <;> simp only [AnyVal.heapType, h.heap]
  cases v <;> cases t <;> try (cases ‹NumType› <;> exact hv)
  all_goals try exact hv
  case ref.num r n => cases r <;> cases hv
  case ref.ref r rt =>
    cases r with
    | null => exact hv
    | func a =>
      obtain ⟨fi, hf, hs⟩ := hv
      have h₁ : (s₁.funcs.map (·.type))[a]? = some fi.type := by simp [hf]
      rw [h.funcs, List.getElem?_map] at h₁
      obtain ⟨fi', hf', heq⟩ := Option.map_eq_some_iff.mp h₁
      exact ⟨fi', hf', heq ▸ hs⟩
    | any w =>
      obtain ⟨ht, hh, hs⟩ := hv
      exact ⟨ht, hany w ▸ hh, hs⟩
    | extern w => exact ⟨hany w ▸ hv.1, hv.2⟩
    | exn a => exact ⟨h.exns ▸ hv.1, hv.2⟩

theorem TypingAgree.fieldVal {s₁ s₂ : Store} (h : TypingAgree s₁ s₂) {fv : FieldVal}
    {t : StorageType} (hv : FieldVal.HasType s₁ fv t) : FieldVal.HasType s₂ fv t := by
  cases fv <;> cases t <;> simp only [FieldVal.HasType] at hv ⊢
  · exact h.value hv
  · exact hv

/-! ## Instance and store typing along the preparation -/

/-- Instance typing reads no heap. -/
theorem moduleInstT_heap {s : Store} {inst : ModuleInst} {C : Context} (h : ModuleInstT s inst C)
    (hp : Heap) : ModuleInstT { s with heap := hp } inst C :=
  ⟨h.types, h.typesOk, h.tags, h.funcs, h.tables, h.mems, h.globals, h.elems, h.datas,
    h.exports, h.exportNames, h.refs, h.noLocals, h.noSets, h.noDead, h.noLabels, h.noReturn⟩

theorem moduleInstT_heapOnly {x x' : Store} (hx : Ref.HeapOnly x x') {P : List FuncInst}
    {inst : ModuleInst} {C : Context} (h : ModuleInstT (Ref.withFuncs x P) inst C) :
    ModuleInstT (Ref.withFuncs x' P) inst C := by
  rw [hx]
  exact moduleInstT_heap h x'.heap

/-- A global appended to the store and the instance, typed at a supertype of its own. -/
theorem moduleInstT_addGlobal {S : Store} {inst : ModuleInst} {C : Context}
    (h : ModuleInstT S inst C) (gi : GlobalInst) {gt : GlobalType} (hsub : gi.type.Sub gt) :
    ModuleInstT { S with globals := S.globals ++ [gi] }
      { inst with globals := inst.globals ++ [S.globals.length] }
      { C with globals := C.globals ++ [gt] } := by
  refine ⟨h.types, h.typesOk, h.tags, h.funcs, h.tables, h.mems, ?_, h.elems, h.datas, ?_,
    h.exportNames, h.refs, h.noLocals, h.noSets, h.noDead, h.noLabels, h.noReturn⟩
  · refine List.rel_append
      (h.globals.imp fun a gt ⟨gi', hgi, hs⟩ => ⟨gi', lookup_append hgi, hs⟩) ?_
    exact .cons ⟨gi, by simp, hsub⟩ .nil
  · intro ex hex
    have hx := h.exports ex hex
    rcases ex with ⟨_, v⟩
    cases v <;> simp_all [ExternValT]
    omega

theorem extends_addGlobal (s : Store) (gi : GlobalInst) :
    s.Extends { s with globals := s.globals ++ [gi] } := by
  have hr := Store.Extends.refl s
  exact ⟨hr.1, hr.2.1, hr.2.2.1, extends_append _ _ (fun _ => ⟨rfl, .inr rfl⟩), hr.2.2.2.2⟩

/-- A global of a closed type holding a value of it keeps the store valid. -/
theorem storeOK_addGlobal {s : Store} (h : StoreOK s) {gi : GlobalInst}
    (hc : gi.type.val.Closed 0) (hv : gi.value.HasType s gi.type.val) :
    s.Extends { s with globals := s.globals ++ [gi] } ∧
      StoreOK { s with globals := s.globals ++ [gi] } := by
  have he := extends_addGlobal s gi
  refine ⟨he, h.tags, fun fi hfi => (h.funcs fi hfi).extends he, ?_, h.mems, ?_,
    fun ei hei => ⟨(h.elems ei hei).1, fun r hr => he.value ((h.elems ei hei).2 r hr)⟩, ?_,
    (h.heap_extends he rfl).1, (h.heap_extends he rfl).2⟩
  · intro ti hti
    obtain ⟨hok, hcl, hlen, href⟩ := h.tables ti hti
    exact ⟨hok, hcl, hlen, fun r hr => he.value (href r hr)⟩
  · intro gi' hgi'
    rcases List.mem_append.mp hgi' with hgi' | hgi'
    · exact ⟨(h.globals gi' hgi').1, he.value (h.globals gi' hgi').2⟩
    · rw [List.mem_singleton.mp hgi']
      exact ⟨hc, he.value hv⟩
  · intro e hx
    obtain ⟨ti, ts, hti, hts, hfs⟩ := h.exns e hx
    exact ⟨ti, ts, hti, hts, he.values hfs⟩

/-! ## The initializers, evaluated in order -/

theorem globalContext_succ {m : Module} {k : Nat} {g : Global} (hg : m.globals[k]? = some g) :
    (globalContext m (k + 1)).globals =
      (globalContext m k).globals ++ [g.type.close m.defTypes] := by
  simp [globalContext, List.take_add_one, hg]

theorem globalContext_all {m : Module} {k : Nat} (hk : m.globals.length ≤ k) :
    (globalContext m k).globals = (moduleContext m).globals := by
  simp [globalContext, moduleContext, List.take_of_length_le hk]

/-- A constant initializer typed under a module-level context is typed under an evaluation
instance's context holding its globals' types, every function index a reference. -/
theorem init_restrict {m : Module} (hv : ModuleValid m) {C : Context} {nf : Nat}
    (hnf : nf = (moduleContext m).funcs.length) (hty : C.types = m.defTypes)
    (hf : C.funcs = (moduleContext m).funcs) (hr : C.refs = declaredRefs m)
    {gts : List GlobalType}
    (hg : ∀ (x : Nat) (gt : GlobalType), C.globals[x]? = some gt → gts[x]? = some gt)
    {e : Expr} {t : ValType} (he : ExprT C e [t]) (hc : ConstExpr C e) :
    ExprT (prepCtx m nf gts) e [t] ∧ ∀ i ∈ e, Ref.isConstInstr i = true := by
  have hc' : ∀ i ∈ e, Ref.isConstInstr i = true := fun i hi => constInstr_eval (hc i hi)
  refine ⟨ExprT.restrict he hc' hty.symm hf.symm ?_ hg, hc'⟩
  intro x hx
  rw [hr] at hx
  exact List.mem_range.mpr (hnf ▸ declaredRefs_bound hv hx)

/-- The globals, in order: each value typed at its global's type in the placeholder store, which
stays valid; the instance's context gains the global's type. -/
theorem evalGlobals_typed (pres : Preservation) {m : Module} (hv : ModuleValid m) {nf : Nat}
    (hnf : nf = (moduleContext m).funcs.length) {s x x' : Store} {inst inst' : ModuleInst}
    {gs : List Global} {vs : List Val} (h : EvalGlobals m.defTypes x inst gs x' inst' vs) :
    ∀ (k : Nat) (vals : List Val), m.globals.drop k = gs →
      StoreOK (Ref.withFuncs x (holders m)) →
      ModuleInstT (Ref.withFuncs x (holders m)) inst (prepCtx m nf (globalContext m k).globals) →
      (Ref.withFuncs s (holders m)).Extends (Ref.withFuncs x (holders m)) →
      (∃ hp G, x = { s with heap := hp, globals := G }) →
      List.Forall₂ (fun g v => v.HasType (Ref.withFuncs x (holders m))
        (g.type.close m.defTypes).val) (m.globals.take k) vals →
      StoreOK (Ref.withFuncs x' (holders m)) ∧
      ModuleInstT (Ref.withFuncs x' (holders m)) inst' (prepCtx m nf (moduleContext m).globals) ∧
      (Ref.withFuncs s (holders m)).Extends (Ref.withFuncs x' (holders m)) ∧
      (∃ hp G, x' = { s with heap := hp, globals := G }) ∧
      List.Forall₂ (fun g v => v.HasType (Ref.withFuncs x' (holders m))
        (g.type.close m.defTypes).val) m.globals (vals ++ vs) := by
  induction h with
  | nil =>
    intro k vals hk hok hinst hext hshape hvals
    have hle : m.globals.length ≤ k := List.drop_eq_nil_iff.mp hk
    rw [globalContext_all hle] at hinst
    rw [List.take_of_length_le hle] at hvals
    exact ⟨hok, hinst, hext, hshape, by simpa using hvals⟩
  | @cons x x₁ x' inst inst' g gs v vs hev _ ih =>
    intro k vals hk hok hinst hext hshape hvals
    have hgk : m.globals[k]? = some g := by
      have h0 := congrArg (·[0]?) hk
      simpa using h0
    have hk1 : m.globals.drop (k + 1) = gs := by
      have h1 := congrArg List.tail hk
      simpa [List.tail_drop] using h1
    obtain ⟨hsrc, hexpr, hconst⟩ := hv.globals k g hgk
    obtain ⟨hexpr', hc'⟩ := init_restrict (C := globalContext m k)
      (gts := (globalContext m k).globals) hv hnf rfl rfl rfl (fun _ _ h => h) hexpr hconst
    obtain ⟨hsh₁, hext₁, hok₁, hv₁⟩ := evalExpr_typed pres (holders m) hok hinst hexpr' hc' hev
    have hcl : (g.type.close m.defTypes).val.Closed 0 :=
      ValType.closed_close (defTypes_closed hv.types) hsrc
    obtain ⟨hext₂, hok₂⟩ :=
      storeOK_addGlobal hok₁ (gi := ⟨g.type.close m.defTypes, v⟩) hcl hv₁
    have hinst₂ : ModuleInstT (Ref.withFuncs { x₁ with globals := x₁.globals ++
        [⟨g.type.close m.defTypes, v⟩] } (holders m))
        { inst with globals := inst.globals ++ [x₁.globals.length] }
        (prepCtx m nf (globalContext m (k + 1)).globals) := by
      rw [globalContext_succ hgk]
      exact moduleInstT_addGlobal (moduleInstT_heapOnly hsh₁ hinst) _ (GlobalType.Sub.refl _)
    have hshape₂ : ∃ hp G, { x₁ with globals := x₁.globals ++ [⟨g.type.close m.defTypes, v⟩] } =
        { s with heap := hp, globals := G } := by
      obtain ⟨hp, G, rfl⟩ := hshape
      obtain ⟨hp₁, rfl⟩ : ∃ hp₁, x₁ = { { s with heap := hp, globals := G } with heap := hp₁ } :=
        ⟨_, hsh₁⟩
      exact ⟨hp₁, G ++ [⟨g.type.close m.defTypes, v⟩], rfl⟩
    have hvals₂ : List.Forall₂ (fun g v => v.HasType (Ref.withFuncs { x₁ with globals :=
        x₁.globals ++ [⟨g.type.close m.defTypes, v⟩] } (holders m)) (g.type.close m.defTypes).val)
        (m.globals.take (k + 1)) (vals ++ [v]) := by
      rw [show m.globals.take (k + 1) = m.globals.take k ++ [g] by simp [List.take_add_one, hgk]]
      exact List.rel_append (hvals.imp fun _ _ h => hext₂.value (hext₁.value h))
        (.cons (hext₂.value hv₁) .nil)
    have := ih (k + 1) (vals ++ [v]) hk1 hok₂ hinst₂
      (extends_trans hext (extends_trans hext₁ hext₂)) hshape₂ hvals₂
    simpa only [List.append_assoc, List.singleton_append] using this

/-- Reference-valued initializers, in order, each typed at its own type. -/
theorem evalExprs_typed (pres : Preservation) {inst : ModuleInst} {C : Context}
    {P : List FuncInst} {x x' : Store} {es : List Expr} {rs : List Ref}
    (h : EvalExprs inst x es x' rs) :
    ∀ {ts : List RefType}, List.Forall₂ (fun e t => ExprT C e [.ref t] ∧
        ∀ i ∈ e, Ref.isConstInstr i = true) es ts →
      StoreOK (Ref.withFuncs x P) → ModuleInstT (Ref.withFuncs x P) inst C →
      Ref.HeapOnly x x' ∧ (Ref.withFuncs x P).Extends (Ref.withFuncs x' P) ∧
        StoreOK (Ref.withFuncs x' P) ∧
        List.Forall₂ (fun t r => Val.HasType (Ref.withFuncs x' P) (.ref r) (.ref t)) ts rs := by
  induction h with
  | nil =>
    intro ts hts hok _
    cases hts
    exact ⟨rfl, Store.Extends.refl _, hok, .nil⟩
  | cons hev _ ih =>
    intro ts hts hok hinst
    cases hts with
    | cons ht hts =>
      obtain ⟨hsh₁, hext₁, hok₁, hv₁⟩ := evalExpr_typed pres P hok hinst ht.1 ht.2 hev
      obtain ⟨hsh₂, hext₂, hok₂, hvs⟩ := ih hts hok₁ (moduleInstT_heapOnly hsh₁ hinst)
      exact ⟨Ref.heapOnly_trans hsh₁ hsh₂, extends_trans hext₁ hext₂, hok₂,
        .cons (hext₂.value hv₁) hvs⟩

theorem forall₂_replicate {α β : Type} {R : α → β → Prop} {b : β} :
    ∀ {xs : List α}, (∀ x ∈ xs, R x b) → List.Forall₂ R xs (List.replicate xs.length b)
  | [], _ => .nil
  | _ :: _, h => .cons (h _ (List.mem_cons_self ..))
      (forall₂_replicate fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem forall₂_replicate_inv {α β : Type} {R : β → α → Prop} {b : β} :
    ∀ {n : Nat} {xs : List α}, List.Forall₂ R (List.replicate n b) xs → ∀ x ∈ xs, R b x
  | 0, [], .nil => fun _ hx => nomatch hx
  | _ + 1, _ :: _, .cons h t => fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h
    · exact forall₂_replicate_inv t x hx

/-- Element segments, in order, every expression of a segment typed at the segment's type. -/
theorem evalExprss_typed (pres : Preservation) {inst : ModuleInst} {C : Context}
    {P : List FuncInst} {x x' : Store} {ess : List (List Expr)} {rss : List (List Ref)}
    (h : EvalExprss inst x ess x' rss) :
    ∀ {ts : List RefType}, List.Forall₂ (fun es t => ∀ e ∈ es, ExprT C e [.ref t] ∧
        ∀ i ∈ e, Ref.isConstInstr i = true) ess ts →
      StoreOK (Ref.withFuncs x P) → ModuleInstT (Ref.withFuncs x P) inst C →
      Ref.HeapOnly x x' ∧ (Ref.withFuncs x P).Extends (Ref.withFuncs x' P) ∧
        StoreOK (Ref.withFuncs x' P) ∧ List.Forall₂ (fun t rs => ∀ r ∈ rs,
          Val.HasType (Ref.withFuncs x' P) (.ref r) (.ref t)) ts rss := by
  induction h with
  | nil =>
    intro ts hts hok _
    cases hts
    exact ⟨rfl, Store.Extends.refl _, hok, .nil⟩
  | cons hev _ ih =>
    intro ts hts hok hinst
    cases hts with
    | cons ht hts =>
      obtain ⟨hsh₁, hext₁, hok₁, hv₁⟩ :=
        evalExprs_typed pres hev (forall₂_replicate ht) hok hinst
      obtain ⟨hsh₂, hext₂, hok₂, hvs⟩ := ih hts hok₁ (moduleInstT_heapOnly hsh₁ hinst)
      exact ⟨Ref.heapOnly_trans hsh₁ hsh₂, extends_trans hext₁ hext₂, hok₂,
        .cons (fun r hr => hext₂.value (forall₂_replicate_inv hv₁ r hr)) hvs⟩

/-! ## The prepared instance is well typed -/

/-- Contract U31 C4 + C5: preparing a valid module from a valid store with matching imports
yields a valid store extending it and a typed instance. -/
theorem prepared_ok (pres : Preservation) {m : Module} {s s' : Store} {imports : List ExternVal}
    {inst : ModuleInst} (hv : ModuleValid m) (hs : StoreOK s) (hm : ImportsMatch s m imports)
    (hp : m.Prepared s imports s' inst) :
    StoreOK s' ∧ s.Extends s' ∧ ∃ C, ModuleInstT s' inst C ∧ (moduleContext m).Entails C := by
  obtain ⟨x₁, inst₁, gvals, x₂, trefs, x₃, erefs, hg, ht, he, -, halloc⟩ := hp
  have hnf : (instZero s m imports).funcs.length = (moduleContext m).funcs.length :=
    (alloc_funcs hv hm [] [] []).length_eq
  have h0 : (globalContext m 0).globals = importGlobals m.defTypes m.imports := by
    simp [globalContext]
  have hinst₀ := prep_instance hv hm (x := s) rfl (gas := ExternVal.globals imports)
    (gts := (globalContext m 0).globals) (by rw [h0]; exact import_globals hm)
  obtain ⟨hok₁, hinst₁, hext₁, hshape₁, hgv⟩ := evalGlobals_typed (s := s) pres hv hnf hg 0 []
    (by simp) (StoreOK.withFuncs hs (holders_ok hv _)) hinst₀ (Store.Extends.refl _)
    ⟨s.heap, s.globals, rfl⟩ (by rw [List.take_zero]; exact .nil)
  have htab : List.Forall₂ (fun e t => ExprT (prepCtx m (instZero s m imports).funcs.length
      (moduleContext m).globals) e [.ref t] ∧ ∀ i ∈ e, Ref.isConstInstr i = true)
      (m.tables.map (·.init)) (m.tables.map (·.type.elem.close m.defTypes)) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro t htm
    obtain ⟨-, -, hte, htc⟩ := hv.tables t htm
    refine init_restrict (C := globalContext m 0) hv hnf rfl rfl rfl ?_ hte htc
    intro x gt hx
    rw [h0] at hx
    exact lookup_append hx
  obtain ⟨hsh₂, hext₂, hok₂, htv⟩ := evalExprs_typed pres ht htab hok₁ hinst₁
  have hel : List.Forall₂ (fun es t => ∀ e ∈ es, ExprT (prepCtx m
      (instZero s m imports).funcs.length (moduleContext m).globals) e [.ref t] ∧
      ∀ i ∈ e, Ref.isConstInstr i = true)
      (m.elems.map (·.init)) (m.elems.map (·.type.close m.defTypes)) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro e hem ex hex
    obtain ⟨hexpr, hconst⟩ := (hv.elems e hem).2.1 ex hex
    exact init_restrict (C := moduleContext m) hv hnf rfl rfl rfl (fun _ _ h => h) hexpr hconst
  obtain ⟨hsh₃, hext₃, hok₃, hev⟩ :=
    evalExprss_typed pres he hel hok₂ (moduleInstT_heapOnly hsh₂ hinst₁)
  obtain ⟨hp₁, G, rfl⟩ := hshape₁
  obtain ⟨hp₃, rfl⟩ : ∃ hp₃, x₃ = { { s with heap := hp₁, globals := G } with heap := hp₃ } :=
    ⟨_, Ref.heapOnly_trans hsh₂ hsh₃⟩
  change allocModule { s with heap := hp₃ } m imports gvals trefs erefs = (s', inst) at halloc
  have hs' := congrArg Prod.fst halloc
  have hinst' := congrArg Prod.snd halloc
  dsimp only at hs' hinst'
  subst s' inst
  have hagree : TypingAgree
      (Ref.withFuncs { { s with heap := hp₁, globals := G } with heap := hp₃ } (holders m))
      (allocModule { s with heap := hp₃ } m imports gvals trefs erefs).1 :=
    ⟨by simp [allocModule, holders, FuncInst.type], rfl, rfl⟩
  have htot := extends_trans hext₁ (extends_trans hext₂ hext₃)
  have hsh : s.Extends { s with heap := hp₃ } := by
    have hr := Store.Extends.refl s
    exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1,
      hr.2.2.2.2.2.2.2.1, htot.2.2.2.2.2.2.2.2.1, htot.2.2.2.2.2.2.2.2.2⟩
  have hext := extends_trans hsh (alloc_extends { s with heap := hp₃ } m imports gvals trefs erefs)
  have hg' := hgv.imp fun _ _ h => hagree.value (hext₃.value (hext₂.value h))
  have ht' := (List.forall₂_map_left_iff.mp htv).imp fun _ _ h => hagree.value (hext₃.value h)
  have he' := (List.forall₂_map_left_iff.mp hev).imp fun _ _ h r hr => hagree.value (h r hr)
  refine ⟨alloc_store hv hm hs gvals trefs erefs hext hg' ht' he' ?_ ?_, hext, ?_⟩
  · intro si hsi
    obtain ⟨hok, fts, hc, hfs⟩ := hok₃.structs si hsi
    exact ⟨hok, fts, hc, hfs.imp fun _ _ h => hagree.fieldVal h⟩
  · intro ai hai
    obtain ⟨hok, ft, hc, hfs⟩ := hok₃.arrays ai hai
    exact ⟨hok, ft, hc, fun fv hfv => hagree.fieldVal (hfs fv hfv)⟩
  · exact alloc_instance (s := { s with heap := hp₃ }) hv hm gvals trefs erefs hg'.length_eq
      ht'.length_eq he'.length_eq

end FVA.Wasm.Valid.InitProof
