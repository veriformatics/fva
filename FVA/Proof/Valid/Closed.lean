import FVA.Spec.Exec.Instantiate

/-!
# Closed types (contract U28b T6, U28a A2)

The well-formedness domains of closed types: a closed type names no source index; inside a rolled
group, `rec_ i` names a member (`i` below the group's size, the binder `n`); a nested defined type
is closed in its own scope (its group under its own binder, its projection in bounds). Closure
(`Module.defTypes`) establishes them from sequentially valid source groups (each index names an
earlier type or a member of its own group), unrolling (`DefType.expand`) keeps them, and
instantiation enters only closed types into the store and the instance (`allocModule_closed`)
when the source annotations name existing types. The identities consumers use: closure is the
identity on closed terms, and a singleton group whose member names no group member expands to that
member. Module validity supplies the source premises (`ModuleValid.sourceOK`).
-/

namespace FVA.Wasm

open Exec

theorem ValType.closedAll_iff {n : Nat} : ∀ {ts : List ValType},
    ValType.ClosedAll n ts ↔ ∀ t ∈ ts, t.Closed n
  | [] => by simp [ValType.ClosedAll]
  | t :: ts => by simp [ValType.ClosedAll, ValType.closedAll_iff]

theorem TypeUse.closedAll_iff {n : Nat} : ∀ {us : List TypeUse},
    TypeUse.ClosedAll n us ↔ ∀ u ∈ us, u.Closed n
  | [] => by simp [TypeUse.ClosedAll]
  | u :: us => by simp [TypeUse.ClosedAll, TypeUse.closedAll_iff]

theorem FieldType.closedAll_iff {n : Nat} : ∀ {fs : List FieldType},
    FieldType.ClosedAll n fs ↔ ∀ f ∈ fs, f.Closed n
  | [] => by simp [FieldType.ClosedAll]
  | f :: fs => by simp [FieldType.ClosedAll, FieldType.closedAll_iff]

theorem SubType.closedAll_iff {n : Nat} : ∀ {sts : List SubType},
    SubType.ClosedAll n sts ↔ ∀ st ∈ sts, st.Closed n
  | [] => by simp [SubType.ClosedAll]
  | st :: sts => by simp [SubType.ClosedAll, SubType.closedAll_iff]

theorem FuncType.closed_iff {n : Nat} {f : FuncType} :
    f.Closed n ↔ (∀ t ∈ f.params, t.Closed n) ∧ ∀ t ∈ f.results, t.Closed n := by
  rcases f with ⟨ps, rs⟩
  simp only [FuncType.Closed, ValType.closedAll_iff]

theorem SubType.closed_iff {n : Nat} {st : SubType} :
    st.Closed n ↔ (∀ u ∈ st.supers, u.Closed n) ∧ st.comp.Closed n := by
  rcases st with ⟨_, us, c⟩
  simp only [SubType.Closed, TypeUse.closedAll_iff]

theorem DefType.closed_iff {d : DefType} :
    d.Closed ↔ (∀ st ∈ d.group, st.Closed d.group.length) ∧ d.idx < d.group.length := by
  rcases d with ⟨g, i⟩
  simp only [DefType.Closed, SubType.closedAll_iff]

/-! ## Substitution on type uses -/

theorem map_eq_self' {α : Type} {f : α → α} : ∀ {l : List α}, (∀ x ∈ l, f x = x) → l.map f = l
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.map_cons, h x (by simp), map_eq_self' fun y hy => h y (by simp [hy])]

/-- `σ` maps every heap type closed under `n` to one closed under `m`. -/
def HeapMap (n m : Nat) (σ : HeapType → HeapType) : Prop :=
  ∀ h, HeapType.Closed n h → HeapType.Closed m (σ h)

/-- `τ` maps every type use closed under `n` to one closed under `m`. -/
def UseMap (n m : Nat) (τ : TypeUse → TypeUse) : Prop :=
  ∀ u, TypeUse.Closed n u → TypeUse.Closed m (τ u)

theorem UseMap.heap {n m : Nat} {τ : TypeUse → TypeUse} (hτ : UseMap n m τ) :
    HeapMap n m (HeapType.mapUse τ) := by
  intro h hh
  cases h with
  | abs _ => trivial
  | use u => exact hτ u hh

theorem ValType.closed_mapHeap {n m : Nat} {σ : HeapType → HeapType} (hσ : HeapMap n m σ)
    {t : ValType} (ht : t.Closed n) : (t.mapHeap σ).Closed m := by
  cases t with
  | num _ => trivial
  | ref r =>
    rcases r with ⟨b, h⟩
    exact hσ h ht

theorem StorageType.closed_mapHeap {n m : Nat} {σ : HeapType → HeapType} (hσ : HeapMap n m σ)
    {t : StorageType} (ht : t.Closed n) : (t.mapHeap σ).Closed m := by
  cases t with
  | val t => exact ValType.closed_mapHeap hσ ht
  | pack _ => trivial

theorem FieldType.closed_mapHeap {n m : Nat} {σ : HeapType → HeapType} (hσ : HeapMap n m σ)
    {f : FieldType} (hf : f.Closed n) : (f.mapHeap σ).Closed m := by
  rcases f with ⟨_, st⟩
  exact StorageType.closed_mapHeap hσ hf

theorem FuncType.closed_mapHeap {n m : Nat} {σ : HeapType → HeapType} (hσ : HeapMap n m σ)
    {f : FuncType} (hf : f.Closed n) : (f.mapHeap σ).Closed m := by
  rw [FuncType.closed_iff] at hf ⊢
  simp only [FuncType.mapHeap, List.mem_map]
  exact ⟨by rintro _ ⟨t, ht, rfl⟩; exact ValType.closed_mapHeap hσ (hf.1 t ht),
    by rintro _ ⟨t, ht, rfl⟩; exact ValType.closed_mapHeap hσ (hf.2 t ht)⟩

theorem CompType.closed_mapHeap {n m : Nat} {σ : HeapType → HeapType} (hσ : HeapMap n m σ)
    {c : CompType} (hc : c.Closed n) : (c.mapHeap σ).Closed m := by
  cases c with
  | func f => exact FuncType.closed_mapHeap hσ hc
  | struct fs =>
    show FieldType.ClosedAll m (fs.map (·.mapHeap σ))
    change FieldType.ClosedAll n fs at hc
    rw [FieldType.closedAll_iff] at hc ⊢
    simp only [List.mem_map]
    rintro _ ⟨f, hf, rfl⟩
    exact FieldType.closed_mapHeap hσ (hc f hf)
  | array f => exact FieldType.closed_mapHeap hσ hc

theorem SubType.closed_subst {n m : Nat} {τ : TypeUse → TypeUse} (hτ : UseMap n m τ)
    {st : SubType} (hst : st.Closed n) : (st.subst τ).Closed m := by
  rw [SubType.closed_iff] at hst ⊢
  simp only [SubType.subst, List.mem_map]
  exact ⟨by rintro _ ⟨u, hu, rfl⟩; exact hτ u (hst.1 u hu),
    CompType.closed_mapHeap hτ.heap hst.2⟩

/-- A substitution acting on `rec_` alone fixes every heap type closed under no binder. -/
theorem ValType.mapHeap_closed_zero {σ : HeapType → HeapType}
    (hσ : ∀ h, (∀ i, h ≠ .rec_ i) → σ h = h) {t : ValType} (ht : t.Closed 0) : t.mapHeap σ = t := by
  cases t with
  | num _ => rfl
  | ref r =>
    rcases r with ⟨b, h⟩
    have hh : ∀ i, h ≠ .rec_ i := by
      rintro i rfl
      exact absurd ht (by simp [ValType.Closed, RefType.Closed, HeapType.Closed,
        TypeUse.Closed])
    simp only [ValType.mapHeap, hσ h hh]

theorem FuncType.mapHeap_closed_zero {σ : HeapType → HeapType}
    (hσ : ∀ h, (∀ i, h ≠ .rec_ i) → σ h = h) {f : FuncType} (hf : f.Closed 0) :
    f.mapHeap σ = f := by
  rcases f with ⟨ps, rs⟩
  rw [FuncType.closed_iff] at hf
  simp only [FuncType.mapHeap, FuncType.mk.injEq]
  exact ⟨map_eq_self' fun t ht => ValType.mapHeap_closed_zero hσ (hf.1 t ht),
    map_eq_self' fun t ht => ValType.mapHeap_closed_zero hσ (hf.2 t ht)⟩

/-! ## Unrolling -/

/-- `$unrolldt`'s substitution for group `g`: `rec_ j` ↦ the group's `j`-th defined type. -/
def unrollUse (g : List SubType) : TypeUse → TypeUse
  | .rec_ j => .def_ ⟨g, j⟩
  | u => u

theorem unroll_eq (d : DefType) :
    d.unroll = d.group[d.idx]?.map (·.subst (unrollUse d.group)) := by
  unfold DefType.unroll unrollUse
  rfl

/-- Unrolling a closed well-formed defined type's group keeps every type use closed. -/
theorem unrollUse_closed {g : List SubType} (hg : ∀ st ∈ g, st.Closed g.length) :
    UseMap g.length 0 (unrollUse g) := by
  intro u hu
  cases u with
  | idx _ => exact hu
  | def_ e => exact hu
  | rec_ j =>
    show DefType.Closed ⟨g, j⟩
    exact DefType.closed_iff.mpr ⟨hg, hu⟩

/-- Unrolling keeps closed well-formed types: a closed defined type unrolls, to a sub type closed
under no binder. -/
theorem DefType.unroll_closed {d : DefType} (hd : d.Closed) :
    ∃ st, d.unroll = some st ∧ st.Closed 0 := by
  rw [DefType.closed_iff] at hd
  obtain ⟨hg, hi⟩ := hd
  refine ⟨(d.group[d.idx]'hi).subst (unrollUse d.group), ?_, ?_⟩
  · rw [unroll_eq, List.getElem?_eq_getElem hi]
    rfl
  · exact SubType.closed_subst (unrollUse_closed hg) (hg _ (List.getElem_mem hi))

/-- A closed defined type's composite type exists and is closed under no binder. -/
theorem DefType.comp_closed {d : DefType} (hd : d.Closed) :
    ∃ c, d.comp = some c ∧ c.Closed 0 := by
  obtain ⟨st, hst, hc⟩ := DefType.unroll_closed hd
  exact ⟨st.comp, by simp [DefType.comp, hst], (SubType.closed_iff.mp hc).2⟩

/-- A closed defined type's function type, where it has one, is closed under no binder. -/
theorem DefType.expand_closed {d : DefType} {f : FuncType} (hd : d.Closed)
    (he : d.expand = some f) : f.Closed 0 := by
  obtain ⟨c, hc, hcl⟩ := DefType.comp_closed hd
  unfold DefType.expand at he
  rw [hc] at he
  cases c with
  | func g =>
    simp only [Option.some.injEq] at he
    subst he
    exact hcl
  | struct _ => exact absurd he (by simp)
  | array _ => exact absurd he (by simp)

/-- A singleton group whose function member names no group member expands to that member. -/
theorem DefType.expand_singleton {f : FuncType} (hf : f.Closed 0) :
    DefType.expand ⟨[.ofFunc f], 0⟩ = some f := by
  have hσ : FuncType.mapHeap (HeapType.mapUse (unrollUse [.ofFunc f])) f = f :=
    FuncType.mapHeap_closed_zero (fun h hh => by
      cases h with
      | abs _ => rfl
      | use u =>
        cases u with
        | rec_ i => exact absurd rfl (hh i)
        | _ => rfl) hf
  simp only [DefType.expand, DefType.comp, unroll_eq, List.getElem?_cons_zero, Option.map_some,
    SubType.subst, CompType.mapHeap, hσ]

/-- The negative API case of A2: a singleton group naming member 1 is no closed type. -/
theorem not_closed_rec_out_of_group :
    ¬ DefType.Closed ⟨[.ofFunc ⟨[.ref ⟨true, .rec_ 1⟩], []⟩], 0⟩ := by
  simp [DefType.Closed, SubType.ClosedAll, SubType.Closed, TypeUse.ClosedAll, CompType.Closed,
    FuncType.Closed, ValType.ClosedAll, ValType.Closed, RefType.Closed, HeapType.Closed,
    TypeUse.Closed]

/-! ## Closure -/

/-- `σ` maps every source heap type naming one of the first `k` types to one closed under `n`. -/
def SrcMap (k n : Nat) (σ : HeapType → HeapType) : Prop := ∀ h, h.Src k → (σ h).Closed n

theorem ValType.closed_mapHeap_src {k n : Nat} {σ : HeapType → HeapType}
    (hσ : SrcMap k n σ) {t : ValType} (ht : t.Src k) : (t.mapHeap σ).Closed n := by
  cases t with
  | num _ => trivial
  | ref r =>
    rcases r with ⟨b, h⟩
    exact hσ h ht

theorem StorageType.closed_mapHeap_src {k n : Nat} {σ : HeapType → HeapType}
    (hσ : SrcMap k n σ) {t : StorageType} (ht : t.Src k) : (t.mapHeap σ).Closed n := by
  cases t with
  | val t => exact ValType.closed_mapHeap_src hσ ht
  | pack _ => trivial

theorem FuncType.closed_mapHeap_src {k n : Nat} {σ : HeapType → HeapType}
    (hσ : SrcMap k n σ) {f : FuncType} (hf : f.Src k) : (f.mapHeap σ).Closed n := by
  rw [FuncType.closed_iff]
  simp only [FuncType.mapHeap, List.mem_map]
  exact ⟨by rintro _ ⟨t, ht, rfl⟩; exact ValType.closed_mapHeap_src hσ (hf.1 t ht),
    by rintro _ ⟨t, ht, rfl⟩; exact ValType.closed_mapHeap_src hσ (hf.2 t ht)⟩

theorem CompType.closed_mapHeap_src {k n : Nat} {σ : HeapType → HeapType}
    (hσ : SrcMap k n σ) {c : CompType} (hc : c.Src k) : (c.mapHeap σ).Closed n := by
  cases c with
  | func f => exact FuncType.closed_mapHeap_src hσ hc
  | struct fs =>
    show FieldType.ClosedAll n (fs.map (·.mapHeap σ))
    change ∀ f ∈ fs, f.Src k at hc
    rw [FieldType.closedAll_iff]
    simp only [List.mem_map]
    rintro _ ⟨f, hf, rfl⟩
    exact StorageType.closed_mapHeap_src hσ (hc f hf)
  | array f => exact StorageType.closed_mapHeap_src hσ hc

/-- A substitution of type uses closing every source use naming one of the first `k` types
closes a source sub type (its supertypes + its composite). -/
theorem SubType.closed_subst_src {k n : Nat} {τ : TypeUse → TypeUse}
    (hτ : ∀ u, u.Src k → (τ u).Closed n) {st : SubType} (hst : st.Src k) :
    (st.subst τ).Closed n := by
  rw [SubType.closed_iff]
  simp only [SubType.subst, List.mem_map]
  refine ⟨by rintro _ ⟨u, hu, rfl⟩; exact hτ u (hst.1 u hu), ?_⟩
  refine CompType.closed_mapHeap_src (fun h hh => ?_) hst.2
  cases h with
  | abs _ => trivial
  | use u =>
    cases u with
    | idx y => exact hτ (.idx y) hh
    | _ => exact absurd hh (by simp [HeapType.Src])

/-- Closure is the identity on every closed heap type (it replaces source indices alone). -/
theorem closeHeap_closed {dts : List DefType} {n : Nat} {h : HeapType} (hh : h.Closed n) :
    closeHeap dts h = h := by
  cases h with
  | abs _ => rfl
  | use u =>
    cases u with
    | idx _ => exact absurd hh (by simp [HeapType.Closed, TypeUse.Closed])
    | _ => rfl

/-- Closure of type uses is the identity on every closed use. -/
theorem closeUse_closed {dts : List DefType} {n : Nat} {u : TypeUse} (hu : u.Closed n) :
    closeUse dts u = u := by
  cases u with
  | idx _ => exact absurd hu (by simp [TypeUse.Closed])
  | _ => rfl

/-- Closure under closed defined types closes every source type use naming one of them. -/
theorem closed_closeUse {dts : List DefType} (hd : ∀ d ∈ dts, d.Closed) {n : Nat}
    {u : TypeUse} (hu : u.Src dts.length) : (closeUse dts u).Closed n := by
  cases u with
  | idx y =>
    simp only [TypeUse.Src] at hu
    simp only [closeUse, List.getElem?_eq_getElem hu, Option.map_some, Option.getD_some,
      TypeUse.Closed]
    exact hd _ (List.getElem_mem hu)
  | _ => exact absurd hu (by simp [TypeUse.Src])

/-- Closure under closed defined types closes every source heap type naming one of them. -/
theorem closed_closeHeap {dts : List DefType} (hd : ∀ d ∈ dts, d.Closed) {n : Nat}
    {h : HeapType} (hh : h.Src dts.length) : (closeHeap dts h).Closed n := by
  cases h with
  | abs _ => trivial
  | use u =>
    cases u with
    | idx y =>
      simp only [HeapType.Src] at hh
      simp only [closeHeap, List.getElem?_eq_getElem hh, Option.map_some, Option.getD_some,
        HeapType.Closed, TypeUse.Closed]
      exact hd _ (List.getElem_mem hh)
    | _ => exact absurd hh (by simp [HeapType.Src])

theorem ValType.closed_close {dts : List DefType} (hd : ∀ d ∈ dts, d.Closed) {n : Nat}
    {t : ValType} (ht : t.Src dts.length) : (t.mapHeap (closeHeap dts)).Closed n :=
  ValType.closed_mapHeap_src (fun _ hh => closed_closeHeap hd hh) ht

/-- The roll of group `g` at offset `|dts|` (`Module.defTypes`' substitution). -/
def rollUse (dts : List DefType) (n : Nat) : TypeUse → TypeUse
  | .idx y => if dts.length ≤ y ∧ y < dts.length + n then .rec_ (y - dts.length)
    else closeUse dts (.idx y)
  | u => u

/-- Rolling a group of `n` members at offset `|dts|` closes each source type use naming an
earlier type or a member under the group's binder. -/
theorem closed_rollUse {dts : List DefType} (hd : ∀ d ∈ dts, d.Closed) {n : Nat}
    {u : TypeUse} (hu : u.Src (dts.length + n)) : (rollUse dts n u).Closed n := by
  cases u with
  | idx y =>
    simp only [TypeUse.Src] at hu
    simp only [rollUse]
    split
    · rename_i hy
      simp only [TypeUse.Closed]
      omega
    · rename_i hy
      exact closed_closeUse hd (by simp only [TypeUse.Src]; omega)
  | _ => exact absurd hu (by simp [TypeUse.Src])

theorem defTypes_step_eq (dts : List DefType) (g : RecType) :
    (let roll : TypeUse → TypeUse
      | .idx y => if dts.length ≤ y ∧ y < dts.length + g.length then .rec_ (y - dts.length)
        else closeUse dts (.idx y)
      | u => u
     dts ++ (List.range g.length).map fun i => (⟨g.map (·.subst roll), i⟩ : DefType)) =
    dts ++ (List.range g.length).map fun i => ⟨g.map (·.subst (rollUse dts g.length)), i⟩ := by
  rfl

/-- `Module.defTypes`' fold step (`defTypes_step_eq`). -/
def defTypesStep (dts : List DefType) (g : RecType) : List DefType :=
  dts ++ (List.range g.length).map fun i => ⟨g.map (·.subst (rollUse dts g.length)), i⟩

theorem defTypes_eq_foldl (m : Module) : m.defTypes = m.types.foldl defTypesStep [] := rfl

theorem foldl_defTypesStep_members (gs : List RecType) : ∀ dts : List DefType,
    (∀ d ∈ dts, ∀ i < d.group.length, (⟨d.group, i⟩ : DefType) ∈ dts) →
    ∀ d ∈ gs.foldl defTypesStep dts, ∀ i < d.group.length,
      (⟨d.group, i⟩ : DefType) ∈ gs.foldl defTypesStep dts := by
  induction gs with
  | nil => intro dts h; exact h
  | cons g gs ih =>
    intro dts h
    apply ih
    intro d hd i hi
    simp only [defTypesStep, List.mem_append, List.mem_map, List.mem_range] at hd ⊢
    rcases hd with hd | ⟨j, _, rfl⟩
    · exact .inl (h d hd i hi)
    · exact .inr ⟨i, by simpa using hi, rfl⟩

/-- Every member of a defined type's group is a defined type of the module. -/
theorem defTypes_members {m : Module} {d : DefType} (hd : d ∈ m.defTypes) {i : Nat}
    (hi : i < d.group.length) : (⟨d.group, i⟩ : DefType) ∈ m.defTypes := by
  rw [defTypes_eq_foldl] at hd ⊢
  exact foldl_defTypesStep_members m.types [] (by simp) d hd i hi

/-- Closure establishes the domains: from sequentially valid groups, every defined type of the
module is closed and well-formed. -/
theorem defTypes_closed {m : Module} (hm : TypesSeq m.types 0) : ∀ d ∈ m.defTypes, d.Closed := by
  unfold Module.defTypes
  suffices ∀ (gs : List RecType) (dts : List DefType), (∀ d ∈ dts, d.Closed) →
      TypesSeq gs dts.length → ∀ d ∈ gs.foldl (fun dts g =>
        let roll : TypeUse → TypeUse
          | .idx y => if dts.length ≤ y ∧ y < dts.length + g.length then .rec_ (y - dts.length)
            else closeUse dts (.idx y)
          | u => u
        dts ++ (List.range g.length).map fun i => ⟨g.map (·.subst roll), i⟩) dts, d.Closed from
    this m.types [] (by simp) hm
  intro gs
  induction gs with
  | nil => intro dts hd _; simpa using hd
  | cons g gs ih =>
    intro dts hd hs
    obtain ⟨hg, hgs⟩ := hs
    rw [List.foldl_cons, defTypes_step_eq]
    refine ih _ ?_ (by simpa using hgs)
    intro d hd'
    rcases List.mem_append.mp hd' with hd' | hd'
    · exact hd d hd'
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd'
      rw [List.mem_range] at hi
      refine DefType.closed_iff.mpr ⟨?_, by simpa using hi⟩
      simp only [List.length_map, List.mem_map]
      rintro _ ⟨st, hst, rfl⟩
      exact SubType.closed_subst_src (fun _ hu => closed_rollUse hd hu) (hg st hst)

theorem mem_foldl_defTypesStep {d : DefType} :
    ∀ (gs : List RecType) {dts : List DefType}, d ∈ dts → d ∈ gs.foldl defTypesStep dts
  | [], _, h => h
  | _ :: gs, _, h => mem_foldl_defTypesStep gs (List.mem_append_left _ h)

/-- A rolled member's parent: an earlier member of its group or an earlier defined type (source
supertypes are indices below the group's end, `TypesSeq`). -/
theorem parent_rolled {dts : List DefType} {g : RecType}
    (hsrc : ∀ st ∈ g, st.Src (dts.length + g.length)) {i : Nat} (hi : i < g.length)
    {p : DefType}
    (hp : (⟨g.map (·.subst (rollUse dts g.length)), i⟩ : DefType).parent = some p) :
    (∃ j < i, p = ⟨g.map (·.subst (rollUse dts g.length)), j⟩) ∨ p ∈ dts := by
  have hgi : (g.map (·.subst (rollUse dts g.length)))[i]? =
      some (g[i].subst (rollUse dts g.length)) := by
    simp [hi]
  have hs := hsrc g[i] (List.getElem_mem hi)
  simp only [DefType.parent] at hp
  rw [hgi] at hp
  split at hp
  · rename_i heq
    split at hp
    · rename_i hj
      cases hp
      exact .inl ⟨_, hj, rfl⟩
    · cases hp
  · rename_i fin p' comp heq
    have hpp : p' = p := Option.some.inj hp
    rw [← hpp]
    right
    simp only [Option.some.injEq, SubType.subst, SubType.mk.injEq] at heq
    obtain ⟨-, hsup, -⟩ := heq
    obtain ⟨u, hu, hru⟩ : ∃ u, g[i].supers = [u] ∧ rollUse dts g.length u = .def_ p' := by
      rcases hsu : g[i].supers with _ | ⟨u, _ | ⟨_, _⟩⟩ <;> simp_all
    have husrc := hs.1 u (by simp [hu])
    cases u with
    | idx y =>
      simp only [rollUse] at hru
      split at hru
      · cases hru
      · simp only [closeUse] at hru
        cases hdy : dts[y]? with
        | none => simp [hdy] at hru
        | some q =>
          simp only [hdy, Option.map_some, Option.getD_some, TypeUse.def_.injEq] at hru
          subst hru
          exact List.mem_of_getElem? hdy
    | _ => exact absurd husrc (by simp [TypeUse.Src])
  · cases hp

/-- Every defined type of a module whose groups are sequentially scoped (`TypesSeq`) and each
meet `RecGroup.Ok` is valid (`DefType.Ok`): its parent is an earlier member of its group or an
earlier defined type. -/
theorem defTypes_ok {m : Module} (hm : TypesSeq m.types 0)
    (hg : ∀ d ∈ m.defTypes, RecGroup.Ok d.group) : ∀ d ∈ m.defTypes, d.Ok := by
  have hcl := defTypes_closed hm
  rw [defTypes_eq_foldl] at hcl hg ⊢
  suffices H : ∀ (gs : List RecType) (dts : List DefType), (∀ d ∈ dts, d.Ok) →
      TypesSeq gs dts.length →
      (∀ d ∈ gs.foldl defTypesStep dts, d.Closed ∧ RecGroup.Ok d.group) →
      ∀ d ∈ gs.foldl defTypesStep dts, d.Ok from
    H m.types [] (by simp) hm (fun d hd => ⟨hcl d hd, hg d hd⟩)
  intro gs
  induction gs with
  | nil => intro dts hd _ _; exact hd
  | cons g gs ih =>
    intro dts hd hs hall
    obtain ⟨hsrc, hgs⟩ := hs
    rw [List.foldl_cons] at hall ⊢
    refine ih (defTypesStep dts g) ?_ (by simpa [defTypesStep] using hgs) hall
    have hnew : ∀ i, i < g.length →
        DefType.Ok ⟨g.map (·.subst (rollUse dts g.length)), i⟩ := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih' =>
        intro hi
        have hmem : (⟨g.map (·.subst (rollUse dts g.length)), i⟩ : DefType) ∈
            defTypesStep dts g := by
          simp only [defTypesStep, List.mem_append, List.mem_map, List.mem_range]
          exact .inr ⟨i, hi, rfl⟩
        obtain ⟨hc, hok⟩ := hall _ (mem_foldl_defTypesStep gs hmem)
        refine .intro hc hok fun p hp => ?_
        rcases parent_rolled hsrc hi hp with ⟨j, hj, rfl⟩ | hpd
        · exact ih' j hj (by omega)
        · exact hd p hpd
    intro d hd'
    simp only [defTypesStep, List.mem_append, List.mem_map, List.mem_range] at hd'
    rcases hd' with hd' | ⟨i, hi, rfl⟩
    · exact hd d hd'
    · exact hnew i hi

/-! ## Entry points -/

/-- The source premises of closed instantiation (U28c's validator supplies them): sequentially
valid groups; every tag and function names an existing type; every table, global and element
annotation names existing types. -/
structure Module.SourceOK (m : Module) : Prop where
  types : TypesSeq m.types 0
  tags : ∀ t ∈ m.tags, t.type < m.defTypes.length
  funcs : ∀ f ∈ m.funcs, f.type < m.defTypes.length
  tables : ∀ t ∈ m.tables, t.type.elem.heap.Src m.defTypes.length
  globals : ∀ g ∈ m.globals, g.type.val.Src m.defTypes.length
  elems : ∀ e ∈ m.elems, e.type.heap.Src m.defTypes.length

/-- Every type a store holds is closed: tag + function types closed well-formed defined types,
table, global and element types closed under no binder. -/
structure Exec.Store.TypesClosed (s : Store) : Prop where
  tags : ∀ t ∈ s.tags, t.type.Closed
  funcs : ∀ fi ∈ s.funcs, fi.type.Closed
  tables : ∀ ti ∈ s.tables, ti.type.elem.heap.Closed 0
  globals : ∀ gi ∈ s.globals, gi.type.val.Closed 0
  elems : ∀ ei ∈ s.elems, ei.type.heap.Closed 0

theorem getD_closed {dts : List DefType} (hd : ∀ d ∈ dts, d.Closed) {x : Nat}
    (hx : x < dts.length) : (dts[x]?.getD ⟨[], 0⟩).Closed := by
  rw [List.getElem?_eq_getElem hx, Option.getD_some]
  exact hd _ (List.getElem_mem hx)

/-- Instantiation enters closed types alone: from a store whose types are closed and a module
meeting the source premises, the store after `allocModule` holds closed types and the instance's
defined types are closed. -/
theorem allocModule_closed {s : Store} {m : Module} {imports : List ExternVal}
    {gvals : List Val} {trefs : List Ref} {erefs : List (List Ref)} (hs : s.TypesClosed)
    (hm : m.SourceOK) :
    (allocModule s m imports gvals trefs erefs).1.TypesClosed ∧
      ∀ d ∈ (allocModule s m imports gvals trefs erefs).2.types, d.Closed := by
  have hd := defTypes_closed hm.types
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hd⟩
  · intro t ht
    simp only [allocModule, List.mem_append, List.mem_map] at ht
    rcases ht with ht | ⟨tg, htg, rfl⟩
    · exact hs.tags t ht
    · exact getD_closed hd (hm.tags tg htg)
  · intro fi hfi
    simp only [allocModule, List.mem_append, List.mem_map] at hfi
    rcases hfi with hfi | ⟨fn, hfn, rfl⟩
    · exact hs.funcs fi hfi
    · exact getD_closed hd (hm.funcs fn hfn)
  · intro ti hti
    simp only [allocModule, List.mem_append, List.mem_map] at hti
    rcases hti with hti | ⟨⟨t, r⟩, htr, rfl⟩
    · exact hs.tables ti hti
    · exact closed_closeHeap hd (hm.tables t (List.of_mem_zip htr).1)
  · intro gi hgi
    simp only [allocModule, List.mem_append, List.mem_map] at hgi
    rcases hgi with hgi | ⟨⟨g, v⟩, hgv, rfl⟩
    · exact hs.globals gi hgi
    · exact ValType.closed_close hd (hm.globals g (List.of_mem_zip hgv).1)
  · intro ei hei
    simp only [allocModule, List.mem_append, List.mem_map] at hei
    rcases hei with hei | ⟨⟨e, rs⟩, hers, rfl⟩
    · exact hs.elems ei hei
    · exact closed_closeHeap hd (hm.elems e (List.of_mem_zip hers).1)

end FVA.Wasm
