import FVA.Impl.Sub

/-!
# Subtyping decisions (proofs)

Each Boolean decision of `FVA.Impl.Sub` decides its relation on every input: `defSub` follows
`DefType.Sub` member by member (`defSub_iff`); `heapSub` the heap order (`heapSub_iff`: every
derivation stays inside the decision's closed form, since `DefType.Sub` keeps the composite
kind); then value, storage, field and composite subtyping and `RecGroup.Ok`'s member conditions.
-/

namespace FVA.Wasm.Valid.Check

open FVA.Wasm

/-! ## Composite kinds -/

theorem kind_mapHeap (σ : HeapType → HeapType) (c : CompType) : (c.mapHeap σ).kind = c.kind := by
  cases c <;> rfl

theorem comp_kind (g : List SubType) (i : Nat) :
    (DefType.mk g i).comp.map CompType.kind = g[i]?.map (·.comp.kind) := by
  simp only [DefType.comp, DefType.unroll]
  rcases g[i]? with _ | st
  · rfl
  · simp [SubType.subst, kind_mapHeap]

theorem _root_.FVA.Wasm.DefType.Sub.kind {d e : DefType} (h : DefType.Sub d e) :
    d.comp.map CompType.kind = e.comp.map CompType.kind := by
  induction h with
  | refl => rfl
  | super _ hk _ ih => exact hk.trans ih

theorem _root_.FVA.Wasm.DefType.Sub.trans {a b c : DefType} (h₁ : DefType.Sub a b)
    (h₂ : DefType.Sub b c) : DefType.Sub a c := by
  induction h₁ with
  | refl => exact h₂
  | super hp hk _ ih => exact .super hp hk (ih h₂)

theorem _root_.FVA.Wasm.DefType.sub_iff {d e : DefType} : DefType.Sub d e ↔ d = e ∨
    ∃ p, d.parent = some p ∧ d.comp.map CompType.kind = p.comp.map CompType.kind ∧
      DefType.Sub p e := by
  constructor
  · intro h
    cases h with
    | refl => exact .inl rfl
    | super hp hk h => exact .inr ⟨_, hp, hk, h⟩
  · rintro (rfl | ⟨p, hp, hk, h⟩)
    · exact .refl _
    · exact .super hp hk h

/-! ## Defined types -/

/-- The parent a declared supertype names for member `k` of the group `g` (`DefType.parent`). -/
def useParent (g : List SubType) (k : Nat) : TypeUse → Option DefType
  | .rec_ j => if j < k then some ⟨g, j⟩ else none
  | .def_ p => some p
  | .idx _ => none

/-- The parent of member `k` read off its declared supertypes. -/
def supersParent (g : List SubType) (k : Nat) : List TypeUse → Option DefType
  | [u] => useParent g k u
  | _ => none

theorem parent_mk {g : List SubType} {k : Nat} {fin : Bool} {us : List TypeUse} {c : CompType}
    (h : g[k]? = some ⟨fin, us, c⟩) : (DefType.mk g k).parent = supersParent g k us := by
  simp only [DefType.parent, h]
  rcases us with _ | ⟨u, _ | ⟨u', us⟩⟩
  · rfl
  · cases u <;> rfl
  · cases u <;> rfl

/-- `prior` holds the answers of the members before `k`. -/
def Inv (goal : DefType) (g : List SubType) (k : Nat) (prior : List Bool) : Prop :=
  prior.length = k ∧ ∀ j, j < k → (prior[j]?.getD false = true ↔ DefType.Sub ⟨g, j⟩ goal)

theorem kindIs_iff {k : AbsHeapType} {o : Option AbsHeapType} : kindIs k o = true ↔ some k = o := by
  cases o <;> simp [kindIs]

theorem Inv.snoc {goal : DefType} {g : List SubType} {k : Nat} {prior : List Bool} {b : Bool}
    (hinv : Inv goal g k prior) (hb : b = true ↔ DefType.Sub ⟨g, k⟩ goal) :
    Inv goal g (k + 1) (prior ++ [b]) := by
  obtain ⟨hl, hp⟩ := hinv
  refine ⟨by simp [hl], fun j hj => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
  · rw [List.getElem?_append_left (by omega)]; exact hp j hj
  · simp [hl, hb]

mutual
theorem defSub_iff (goal : DefType) : ∀ d : DefType, defSub goal d = true ↔ DefType.Sub d goal
  | ⟨g, i⟩ => by
    have hm := members_iff goal g i g 0 [] rfl ⟨rfl, fun _ h => absurd h (by omega)⟩
    rw [defSub, Bool.or_eq_true, hm]
    constructor
    · rintro (h | ⟨_, _, h⟩)
      · rw [DefType.eq_of_beq h]; exact .refl _
      · exact h
    · intro h
      by_cases hi : i < g.length
      · exact .inr ⟨Nat.zero_le _, hi, h⟩
      · left
        rcases DefType.sub_iff.1 h with he | ⟨p, hp, _, _⟩
        · rw [he]; exact DefType.beq_refl _
        · simp [DefType.parent, List.getElem?_eq_none (by omega : g.length ≤ i)] at hp
  termination_by structural d => d

theorem members_iff (goal : DefType) (g : List SubType) (wanted : Nat) :
    ∀ (sts : List SubType) (k : Nat) (prior : List Bool), g.drop k = sts → Inv goal g k prior →
      (defSubMembers goal g wanted k prior sts = true ↔
        k ≤ wanted ∧ wanted < g.length ∧ DefType.Sub ⟨g, wanted⟩ goal)
  | [], k, _, hd, _ => by
    have := List.drop_eq_nil_iff.1 hd
    simp only [defSubMembers, Bool.false_eq_true, false_iff]
    omega
  | ⟨fin, us, c⟩ :: sts, k, prior, hd, hinv => by
    have hk : g[k]? = some ⟨fin, us, c⟩ := by
      rw [← List.head?_drop, hd]; rfl
    have hlen : k < g.length := by
      rcases Nat.lt_or_ge k g.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hk; cases hk
    have hnext : g.drop (k + 1) = sts := by
      rw [← List.tail_drop, hd]; rfl
    have hhere : (DefType.beq ⟨g, k⟩ goal || defSubSupers goal g c.kind prior us) = true ↔
        DefType.Sub ⟨g, k⟩ goal := by
      rw [Bool.or_eq_true, supers_iff goal g c.kind k prior hinv us, DefType.sub_iff,
        parent_mk hk, comp_kind, hk]
      constructor
      · rintro (h | ⟨p, hp, hkp, hs⟩)
        · exact .inl (DefType.eq_of_beq h)
        · exact .inr ⟨p, hp, by simpa using hkp, hs⟩
      · rintro (h | ⟨p, hp, hkp, hs⟩)
        · rw [h]; exact .inl (DefType.beq_refl _)
        · exact .inr ⟨p, hp, by simpa using hkp, hs⟩
    simp only [defSubMembers, Bool.cond_eq_ite, Nat.beq_eq]
    by_cases hw : k = wanted
    · subst hw
      simp only [↓reduceIte, hhere]
      exact ⟨fun h => ⟨Nat.le_refl _, hlen, h⟩, fun h => h.2.2⟩
    · simp only [hw, ↓reduceIte]
      rw [members_iff goal g wanted sts (k + 1) _ hnext (hinv.snoc hhere)]
      constructor
      · rintro ⟨h₁, h₂, h₃⟩; exact ⟨by omega, h₂, h₃⟩
      · rintro ⟨h₁, h₂, h₃⟩; exact ⟨by omega, h₂, h₃⟩
  termination_by structural sts => sts

theorem supers_iff (goal : DefType) (g : List SubType) (kind : AbsHeapType) (k : Nat)
    (prior : List Bool) (hinv : Inv goal g k prior) :
    ∀ us : List TypeUse, defSubSupers goal g kind prior us = true ↔
      ∃ p, supersParent g k us = some p ∧ some kind = p.comp.map CompType.kind ∧
        DefType.Sub p goal
  | [] => by simp [defSubSupers, supersParent]
  | [u] => by
    simp only [defSubSupers, supersParent]
    exact use_iff goal g kind k prior hinv u
  | _ :: _ :: _ => by simp [defSubSupers, supersParent]
  termination_by structural us => us

theorem use_iff (goal : DefType) (g : List SubType) (kind : AbsHeapType) (k : Nat)
    (prior : List Bool) (hinv : Inv goal g k prior) :
    ∀ u : TypeUse, defSubUse goal g kind prior u = true ↔
      ∃ p, useParent g k u = some p ∧ some kind = p.comp.map CompType.kind ∧ DefType.Sub p goal
  | .idx _ => by simp [defSubUse, useParent]
  | .rec_ j => by
    simp only [defSubUse, useParent, Bool.and_eq_true, kindIs_iff]
    by_cases hj : j < k
    · simp only [hj, ↓reduceIte, Option.some.injEq, exists_eq_left', comp_kind, hinv.2 j hj]
      exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    · have : prior[j]? = none := List.getElem?_eq_none (by rw [hinv.1]; omega)
      simp [hj, this]
  | .def_ p => by
    simp only [defSubUse, useParent, Bool.and_eq_true, kindIs_iff, defSub_iff goal p,
      Option.some.injEq, exists_eq_left']
  termination_by structural u => u
end

/-- A defined type is below itself: the equal-type fast path an indirect call's check takes. -/
theorem defSub_self (d : DefType) : defSub d d = true := by
  rcases d with ⟨g, i⟩
  simp [defSub, DefType.beq_refl]

/-! ## Heap types -/

theorem absSub_trans {a b c : AbsHeapType} (h₁ : absSub a b = true) (h₂ : absSub b c = true) :
    absSub a c = true := by
  cases a <;> cases b <;> simp [absSub] at h₁ <;> cases c <;> simp [absSub] at h₂ ⊢

theorem absSub_sound {a b : AbsHeapType} (h : absSub a b = true) :
    HeapType.Sub (.abs a) (.abs b) := by
  have any_ : ∀ {x}, absSub x .any = true → x ≠ .none → HeapType.Sub (.abs x) (.abs .any) := by
    intro x hx hn
    cases x <;> simp [absSub] at hx hn
    all_goals first
      | exact .refl _
      | exact .eq_any
      | exact .trans .i31_eq .eq_any
      | exact .trans .struct_eq .eq_any
      | exact .trans .array_eq .eq_any
  cases a <;> cases b <;> simp [absSub] at h
  all_goals first
    | exact .refl _
    | exact .eq_any | exact .i31_eq | exact .struct_eq | exact .array_eq
    | exact .trans .i31_eq .eq_any | exact .trans .struct_eq .eq_any
    | exact .trans .array_eq .eq_any
    | exact .none (any_ (by simp [absSub]) (by simp))
    | exact .none (.refl _)
    | exact .nofunc (.refl _) | exact .noextern (.refl _) | exact .noexn (.refl _)

theorem heapSub_abs {a b : AbsHeapType} : heapSub (.abs a) (.abs b) = true ↔ absSub a b = true := by
  simp only [heapSub, Bool.or_eq_true]
  constructor
  · rintro (h | h)
    · cases HeapType.eq_of_beq h; simp [absSub]
    · exact h
  · exact .inr

theorem heapSub_def {d e : DefType} : heapSub (.def_ d) (.def_ e) = true ↔ DefType.Sub d e := by
  simp only [heapSub, Bool.or_eq_true, defSub_iff]
  constructor
  · rintro (h | h)
    · cases HeapType.eq_of_beq h; exact .refl _
    · exact h
  · exact .inr

theorem heapSub_defAbs {d : DefType} {b : AbsHeapType} :
    heapSub (.def_ d) (.abs b) = true ↔ ∃ c, d.comp = some c ∧ absSub c.kind b = true := by
  simp only [heapSub, Bool.or_eq_true]
  constructor
  · rintro (h | h)
    · cases HeapType.eq_of_beq h
    · revert h; rcases d.comp with _ | c <;> simp
  · rintro ⟨c, hc, h⟩; simp [hc, h]

theorem heapSub_absDef {a : AbsHeapType} {e : DefType} :
    heapSub (.abs a) (.def_ e) = true ↔
      (a = .none ∨ a = .nofunc) ∧ ∃ c, e.comp = some c ∧ absSub a c.kind = true := by
  simp only [heapSub, Bool.or_eq_true]
  constructor
  · rintro (h | h)
    · cases HeapType.eq_of_beq h
    · revert h
      cases a <;> simp <;> rcases e.comp with _ | (_ | _ | _) <;> simp [CompType.kind, absSub]
  · rintro ⟨ha | ha, c, hc, h⟩ <;> subst ha <;> right <;> simp only [hc] <;>
      cases c <;> simp_all [CompType.kind, absSub]

/-- A heap type outside the abstract + defined forms (`idx`, `rec_`): related only to itself. -/
theorem heapSub_left {u : TypeUse} {h₂ : HeapType} (hu : ∀ d, u ≠ .def_ d)
    (h : heapSub (.use u) h₂ = true) : HeapType.use u = h₂ := by
  simp only [heapSub, Bool.or_eq_true] at h
  rcases h with h | h
  · exact HeapType.eq_of_beq h
  · cases u with
    | def_ d => exact absurd rfl (hu d)
    | _ => cases h₂ <;> simp at h

theorem heapSub_right {u : TypeUse} {h₁ : HeapType} (hu : ∀ d, u ≠ .def_ d)
    (h : heapSub h₁ (.use u) = true) : h₁ = HeapType.use u := by
  simp only [heapSub, Bool.or_eq_true] at h
  rcases h with h | h
  · exact HeapType.eq_of_beq h
  · cases u with
    | def_ d => exact absurd rfl (hu d)
    | _ => rcases h₁ with _ | (_ | _ | _) <;> simp at h

theorem heapSub_refl (h : HeapType) : heapSub h h = true := by
  simp [heapSub, HeapType.beq_refl]

theorem comp_of_kind {d : DefType} {c : CompType} (h : d.comp.map CompType.kind = some c.kind) :
    ∃ c', d.comp = some c' ∧ c'.kind = c.kind := by
  rcases hd : d.comp with _ | c' <;> rw [hd] at h <;> simp at h
  exact ⟨c', rfl, h⟩

theorem heapSub_trans {a b c : HeapType} (h₁ : heapSub a b = true) (h₂ : heapSub b c = true) :
    heapSub a c = true := by
  rcases a with a | (y | j | d)
  · rcases b with b | (y | j | e)
    · rcases c with c | (y | j | f)
      · exact heapSub_abs.2 (absSub_trans (heapSub_abs.1 h₁) (heapSub_abs.1 h₂))
      · cases heapSub_right (by simp) h₂
      · cases heapSub_right (by simp) h₂
      · obtain ⟨hb, cf, hf, hbf⟩ := heapSub_absDef.1 h₂
        have := heapSub_abs.1 h₁
        have hab : a = b := by rcases hb with rfl | rfl <;> cases a <;> simp_all [absSub]
        subst hab; exact h₂
    · cases heapSub_right (by simp) h₁ <;> exact h₂
    · cases heapSub_right (by simp) h₁ <;> exact h₂
    · obtain ⟨ha, ce, he, hae⟩ := heapSub_absDef.1 h₁
      rcases c with c | (y | j | f)
      · obtain ⟨ce', he', hec⟩ := heapSub_defAbs.1 h₂
        rw [he] at he'; cases he'
        exact heapSub_abs.2 (absSub_trans hae hec)
      · cases heapSub_right (by simp) h₂ <;> exact h₁
      · cases heapSub_right (by simp) h₂ <;> exact h₁
      · have hk := (heapSub_def.1 h₂).kind
        rw [he] at hk
        obtain ⟨cf, hf, hkf⟩ := comp_of_kind hk.symm
        exact heapSub_absDef.2 ⟨ha, cf, hf, hkf ▸ hae⟩
  · cases heapSub_left (by simp) h₁ <;> exact h₂
  · cases heapSub_left (by simp) h₁ <;> exact h₂
  · rcases b with b | (y | j | e)
    · obtain ⟨cd, hd, hdb⟩ := heapSub_defAbs.1 h₁
      rcases c with c | (y | j | f)
      · exact heapSub_defAbs.2 ⟨cd, hd, absSub_trans hdb (heapSub_abs.1 h₂)⟩
      · cases heapSub_right (by simp) h₂ <;> exact h₁
      · cases heapSub_right (by simp) h₂ <;> exact h₁
      · obtain ⟨hb, _⟩ := heapSub_absDef.1 h₂
        exfalso
        rcases hb with rfl | rfl <;> cases cd <;> simp [CompType.kind, absSub] at hdb
    · cases heapSub_right (by simp) h₁ <;> exact h₂
    · cases heapSub_right (by simp) h₁ <;> exact h₂
    · have hde := heapSub_def.1 h₁
      rcases c with c | (y | j | f)
      · obtain ⟨ce, he, hec⟩ := heapSub_defAbs.1 h₂
        have hk := hde.kind
        rw [he] at hk
        obtain ⟨cd, hd, hkd⟩ := comp_of_kind hk
        exact heapSub_defAbs.2 ⟨cd, hd, hkd ▸ hec⟩
      · cases heapSub_right (by simp) h₂ <;> exact h₁
      · cases heapSub_right (by simp) h₂ <;> exact h₁
      · exact heapSub_def.2 (hde.trans (heapSub_def.1 h₂))

theorem heapSub_sound {h₁ h₂ : HeapType} (h : heapSub h₁ h₂ = true) : HeapType.Sub h₁ h₂ := by
  rcases h₁ with a | (y | j | d)
  · rcases h₂ with b | (y | j | e)
    · exact absSub_sound (heapSub_abs.1 h)
    · cases heapSub_right (by simp) h <;> exact .refl _
    · cases heapSub_right (by simp) h <;> exact .refl _
    · obtain ⟨ha, c, hc, hac⟩ := heapSub_absDef.1 h
      rcases ha with rfl | rfl <;> cases c <;> simp [CompType.kind, absSub] at hac
      · exact .none (.trans (.struct hc) (.trans .struct_eq .eq_any))
      · exact .none (.trans (.array hc) (.trans .array_eq .eq_any))
      · exact .nofunc (.func hc)
  · cases heapSub_left (by simp) h <;> exact .refl _
  · cases heapSub_left (by simp) h <;> exact .refl _
  · rcases h₂ with b | (y | j | e)
    · obtain ⟨c, hc, hcb⟩ := heapSub_defAbs.1 h
      have hk : HeapType.Sub (.def_ d) (.abs c.kind) := by
        cases c with
        | func => exact .func hc
        | struct => exact .struct hc
        | array => exact .array hc
      exact .trans hk (absSub_sound hcb)
    · cases heapSub_right (by simp) h <;> exact .refl _
    · cases heapSub_right (by simp) h <;> exact .refl _
    · exact .def_ (heapSub_def.1 h)

/-- The heap of a bottom's premise below its hierarchy's top: the bottom is below it too. -/
theorem heapSub_bottom {bot top : AbsHeapType} {h : HeapType}
    (hb : ∀ a, absSub a top = true → absSub bot a = true)
    (hd : ∀ c : CompType, absSub c.kind top = true → absSub bot c.kind = true)
    (hbot : bot = .none ∨ bot = .nofunc ∨ (∀ c : CompType, absSub c.kind top = false))
    (h' : heapSub h (.abs top) = true) : heapSub (.abs bot) h = true := by
  rcases h with a | (y | j | e)
  · exact heapSub_abs.2 (hb a (heapSub_abs.1 h'))
  · cases heapSub_left (by simp) h'
  · cases heapSub_left (by simp) h'
  · obtain ⟨c, hc, hct⟩ := heapSub_defAbs.1 h'
    rcases hbot with hn | hn | hn
    · exact heapSub_absDef.2 ⟨.inl hn, c, hc, hd c hct⟩
    · exact heapSub_absDef.2 ⟨.inr hn, c, hc, hd c hct⟩
    · rw [hn c] at hct; cases hct

theorem heapSub_complete {h₁ h₂ : HeapType} (h : HeapType.Sub h₁ h₂) : heapSub h₁ h₂ = true := by
  induction h with
  | refl h => exact heapSub_refl h
  | trans _ _ ih₁ ih₂ => exact heapSub_trans ih₁ ih₂
  | eq_any | i31_eq | struct_eq | array_eq => exact heapSub_abs.2 (by simp [absSub])
  | struct hd => exact heapSub_defAbs.2 ⟨_, hd, by simp [CompType.kind, absSub]⟩
  | array hd => exact heapSub_defAbs.2 ⟨_, hd, by simp [CompType.kind, absSub]⟩
  | func hd => exact heapSub_defAbs.2 ⟨_, hd, by simp [CompType.kind, absSub]⟩
  | def_ hs => exact heapSub_def.2 hs
  | none _ ih =>
    exact heapSub_bottom (fun a => by cases a <;> simp [absSub])
      (fun c => by cases c <;> simp [CompType.kind, absSub]) (.inl rfl) ih
  | nofunc _ ih =>
    exact heapSub_bottom (fun a => by cases a <;> simp [absSub])
      (fun c => by cases c <;> simp [CompType.kind, absSub]) (.inr (.inl rfl)) ih
  | noextern _ ih =>
    exact heapSub_bottom (fun a => by cases a <;> simp [absSub])
      (fun c => by cases c <;> simp [CompType.kind, absSub])
      (.inr (.inr fun c => by cases c <;> simp [CompType.kind, absSub])) ih
  | noexn _ ih =>
    exact heapSub_bottom (fun a => by cases a <;> simp [absSub])
      (fun c => by cases c <;> simp [CompType.kind, absSub])
      (.inr (.inr fun c => by cases c <;> simp [CompType.kind, absSub])) ih

theorem heapSub_iff {h₁ h₂ : HeapType} : heapSub h₁ h₂ = true ↔ HeapType.Sub h₁ h₂ :=
  ⟨heapSub_sound, heapSub_complete⟩

/-- An abstract heap type `a` with no other abstract type above it (`extern`, `exn`, `any`,
`func`) is below only itself. -/
theorem _root_.FVA.Wasm.HeapType.Sub.top_eq {a : AbsHeapType} {h : HeapType}
    (ha : ∀ b, absSub a b = true → b = a) (hs : HeapType.Sub (.abs a) h) : h = .abs a := by
  have hd := heapSub_complete hs
  rcases h with b | (y | j | e)
  · rw [ha b (heapSub_abs.1 hd)]
  · cases heapSub_right (by simp) hd
  · cases heapSub_right (by simp) hd
  · obtain ⟨hb, c, _, hc⟩ := heapSub_absDef.1 hd
    rcases hb with rfl | rfl
    · cases c <;> have := ha _ hc <;> simp [CompType.kind] at this
    · cases c <;> have := ha _ hc <;> simp [CompType.kind] at this

/-- Below `exn` lie `exn` and `noexn` alone (no defined type, no other hierarchy). -/
theorem _root_.FVA.Wasm.HeapType.Sub.exn_cases {h : HeapType} (hs : HeapType.Sub h (.abs .exn)) :
    h = .abs .exn ∨ h = .abs .noexn := by
  have hd := heapSub_complete hs
  rcases h with a | (y | j | d)
  · cases a <;> simp [heapSub_abs, absSub] at hd ⊢
  · cases heapSub_left (by simp) hd
  · cases heapSub_left (by simp) hd
  · obtain ⟨c, _, hc⟩ := heapSub_defAbs.1 hd
    cases c <;> simp [CompType.kind, absSub] at hc

theorem _root_.FVA.Wasm.DefType.comp_isSome_of_parent {d p : DefType} (h : d.parent = some p) :
    d.comp.isSome := by
  unfold DefType.parent at h
  unfold DefType.comp DefType.unroll
  rcases hg : d.group[d.idx]? with _ | st
  · simp [hg] at h
  · simp

theorem heapSub_top (h : HeapType) : heapSub h (heapTop h) = true := by
  rcases h with a | (y | j | d)
  · cases a <;> simp [heapTop, heapSub_abs, absSub]
  · exact heapSub_refl _
  · exact heapSub_refl _
  · rcases hc : d.comp with _ | c
    · simp only [heapTop, hc]; exact heapSub_refl _
    · cases c <;> simp only [heapTop, hc] <;>
        exact heapSub_defAbs.2 ⟨_, hc, by simp [CompType.kind, absSub]⟩

/-- Subtyping keeps the hierarchy: a heap type and every type above it share their top. -/
theorem heapTop_of_sub {a b : HeapType} (h : heapSub a b = true) : heapTop b = heapTop a := by
  rcases a with a | (y | j | d)
  · rcases b with b | (y' | j' | e)
    · have := heapSub_abs.1 h
      cases a <;> cases b <;> simp_all [absSub, heapTop]
    · cases heapSub_right (by simp) h
    · cases heapSub_right (by simp) h
    · obtain ⟨ha, c, hc, hac⟩ := heapSub_absDef.1 h
      rcases ha with rfl | rfl <;> cases c <;> simp_all [heapTop, CompType.kind, absSub]
  · cases heapSub_left (by simp) h; rfl
  · cases heapSub_left (by simp) h; rfl
  · rcases b with b | (y' | j' | e)
    · obtain ⟨c, hc, hcb⟩ := heapSub_defAbs.1 h
      cases c <;> cases b <;> simp_all [heapTop, CompType.kind, absSub]
    · cases heapSub_right (by simp) h
    · cases heapSub_right (by simp) h
    · have hs := heapSub_def.1 h
      have hk := hs.kind
      rcases hd : d.comp with _ | c
      · have hde : d = e := by
          rcases DefType.sub_iff.1 hs with rfl | ⟨p, hp, _, _⟩
          · rfl
          · have := DefType.comp_isSome_of_parent hp
            rw [hd] at this; cases this
        subst hde; rfl
      · rcases he : e.comp with _ | c'
        · rw [hd, he] at hk; cases hk
        · rw [hd, he] at hk
          simp only [Option.map_some, Option.some.injEq] at hk
          simp only [heapTop, hd, he]
          cases c <;> cases c' <;> simp_all [CompType.kind]

/-- Every heap type above `h` lies below `h`'s top: a test's or cast's principal operand covers
every operand the typing rule admits. -/
theorem top_above {h h' : HeapType} (hs : HeapType.Sub h h') : HeapType.Sub h' (heapTop h) := by
  rw [← heapTop_of_sub (heapSub_complete hs)]
  exact heapSub_sound (heapSub_top h')

/-! ## Value, storage, field and composite types -/

theorem subType_iff {t u : ValType} : subType t u = true ↔ t.Sub u := by
  cases t with
  | num a => cases u <;> simp [subType, ValType.Sub]
  | ref r =>
    cases u with
    | num _ => simp [subType, ValType.Sub]
    | ref r' =>
      rcases r with ⟨n₁, h₁⟩
      rcases r' with ⟨n₂, h₂⟩
      simp only [subType, ValType.Sub, RefType.Sub, Bool.and_eq_true, heapSub_iff]
      cases n₁ <;> cases n₂ <;> simp

theorem storageSub_iff {s t : StorageType} : storageSub s t = true ↔ s.Sub t := by
  cases s <;> cases t <;> simp [storageSub, StorageType.Sub, subType_iff]

theorem fieldSub_iff {f g : FieldType} : fieldSub f g = true ↔ f.Sub g := by
  rcases f with ⟨m₁, s₁⟩
  rcases g with ⟨m₂, s₂⟩
  simp only [fieldSub, FieldType.Sub, Bool.and_eq_true, storageSub_iff, Bool.or_eq_true,
    Bool.not_eq_true']
  cases m₁ <;> cases m₂ <;> simp

theorem all₂_iff {α β : Type} {R : α → β → Bool} {P : α → β → Prop}
    (h : ∀ a b, R a b = true ↔ P a b) :
    ∀ {as : List α} {bs : List β}, all₂ R as bs = true ↔ List.Forall₂ P as bs
  | [], [] => by simp [all₂]
  | [], _ :: _ => by simp only [all₂, Bool.false_eq_true, false_iff]; intro h; cases h
  | _ :: _, [] => by simp only [all₂, Bool.false_eq_true, false_iff]; intro h; cases h
  | a :: as, b :: bs => by
    simp only [all₂, Bool.and_eq_true, h, all₂_iff h, List.forall₂_cons]

theorem compSub_iff {c d : CompType} : compSub c d = true ↔ c.Sub d := by
  cases c <;> cases d <;>
    simp [compSub, CompType.Sub, all₂_iff (fun _ _ => subType_iff),
      all₂_iff (fun _ _ => fieldSub_iff), fieldSub_iff]

/-! ## Recursive groups -/

theorem before_iff {i : Nat} {u : TypeUse} : before i u = true ↔ u.Before i := by
  cases u <;> simp [before, TypeUse.Before, Nat.blt_eq]

theorem memberOk_iff {g : List SubType} {i : Nat} : memberOk g i = true ↔
    ∀ st : SubType, g[i]? = some st → st.supers.length ≤ 1 ∧
      ∀ u ∈ st.supers, u.Before i ∧ ∃ sp, u.unrollIn g = some sp ∧ sp.final = false ∧
        ∃ c, (DefType.mk g i).comp = some c ∧ CompType.Sub c sp.comp := by
  unfold memberOk
  rcases g[i]? with _ | st
  · simp
  · simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, before_iff, Option.some.injEq,
      forall_eq']
    refine and_congr_right fun _ => forall₂_congr fun u _ => and_congr_right fun _ => ?_
    rcases u.unrollIn g with _ | sp <;> rcases (DefType.mk g i).comp with _ | c <;>
      simp [compSub_iff]

theorem recGroupOk_iff {g : List SubType} : RecGroup.Ok g ↔ ∀ i, memberOk g i = true := by
  simp only [RecGroup.Ok, memberOk_iff]

/-! ## Pinned negative (X12) -/

/-- An invalid struct type naming a final function type as its supertype puts no bottom below the
function type: `none` stays in the `any` hierarchy. -/
theorem none_not_below_func :
    ¬ HeapType.Sub (.abs .none) (.def_ ⟨[⟨true, [], .func ⟨[], []⟩⟩], 0⟩) := fun h => by
  have := heapSub_complete h
  revert this; decide

end FVA.Wasm.Valid.Check
