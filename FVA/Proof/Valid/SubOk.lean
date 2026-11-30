import FVA.Proof.Valid.Seq
import FVA.Proof.Valid.Sub

/-!
# Valid defined types: every declared edge relates composite types

A valid defined type's edges (`DefType.Sub`) relate composite types (`CompType.Sub`): its group's
`RecGroup.Ok` gives the edge to its parent, and composite subtyping composes (contract U31 C2 +
C6). A call through a supertype therefore runs a callee whose parameters accept the caller's
arguments and whose results meet the caller's expected types; a field read through a supertype
reads a field of a subtype.
-/

namespace FVA.Wasm

theorem StorageType.Sub.refl (t : StorageType) : t.Sub t := by
  cases t with
  | val t => exact ValType.Sub.refl t
  | pack _ => rfl

theorem StorageType.Sub.trans {a b c : StorageType} (h₁ : a.Sub b) (h₂ : b.Sub c) : a.Sub c := by
  cases a <;> cases b <;> cases c <;> simp only [StorageType.Sub] at h₁ h₂ ⊢
  case val.val.val => exact ValType.Sub.trans h₁ h₂
  case pack.pack.pack => exact h₁.trans h₂

theorem FieldType.Sub.refl (f : FieldType) : f.Sub f :=
  ⟨rfl, StorageType.Sub.refl _, fun _ => StorageType.Sub.refl _⟩

theorem FieldType.Sub.trans {a b c : FieldType} (h₁ : a.Sub b) (h₂ : b.Sub c) : a.Sub c :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1,
    fun hm => (h₂.2.2 (h₁.1 ▸ hm)).trans (h₁.2.2 hm)⟩

theorem forall₂_trans {α : Type} {R : α → α → Prop} (ht : ∀ a b c, R a b → R b c → R a c) :
    ∀ {xs ys zs : List α}, List.Forall₂ R xs ys → List.Forall₂ R ys zs → List.Forall₂ R xs zs
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h₁ t₁, .cons h₂ t₂ =>
    .cons (ht _ _ _ h₁ h₂) (forall₂_trans ht t₁ t₂)

theorem forall₂_refl {α : Type} {R : α → α → Prop} (hr : ∀ a, R a a) :
    ∀ xs : List α, List.Forall₂ R xs xs
  | [] => .nil
  | x :: xs => .cons (hr x) (forall₂_refl hr xs)

theorem forall₂_take {α β : Type} {R : α → β → Prop} :
    ∀ (n : Nat) {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
      List.Forall₂ R (xs.take n) (ys.take n)
  | 0, _, _, _ => by simp
  | _ + 1, [], [], .nil => .nil
  | n + 1, _ :: _, _ :: _, .cons h t => .cons h (forall₂_take n t)

theorem CompType.Sub.refl (c : CompType) : c.Sub c := by
  cases c with
  | func f => exact ⟨forall₂_refl ValType.Sub.refl _, forall₂_refl ValType.Sub.refl _⟩
  | struct fs =>
    show List.Forall₂ FieldType.Sub (fs.take fs.length) fs
    rw [List.take_length]
    exact forall₂_refl FieldType.Sub.refl _
  | array f => exact FieldType.Sub.refl f

theorem CompType.Sub.trans {a b c : CompType} (h₁ : a.Sub b) (h₂ : b.Sub c) : a.Sub c := by
  cases a <;> cases b <;> cases c <;> simp only [CompType.Sub] at h₁ h₂ ⊢
  case func.func.func =>
    exact ⟨forall₂_trans (R := ValType.Sub) (fun _ _ _ h h' => ValType.Sub.trans h h') h₂.1 h₁.1,
      forall₂_trans (R := ValType.Sub) (fun _ _ _ h h' => ValType.Sub.trans h h') h₁.2 h₂.2⟩
  case struct.struct.struct fs gs hs =>
    have hl₂ := h₂.length_eq
    have hl₁ := h₁.length_eq
    simp only [List.length_take] at hl₁ hl₂
    have hle : hs.length ≤ gs.length := by omega
    have h₁' := forall₂_take hs.length h₁
    rw [List.take_take, Nat.min_eq_left hle] at h₁'
    exact forall₂_trans (R := FieldType.Sub) (fun _ _ _ h h' => FieldType.Sub.trans h h') h₁' h₂
  case array.array.array => exact FieldType.Sub.trans h₁ h₂

namespace DefType

theorem Ok.closed {d : DefType} (h : d.Ok) : d.Closed := by
  cases h with | intro hc _ _ => exact hc

theorem Ok.group_ok {d : DefType} (h : d.Ok) : RecGroup.Ok d.group := by
  cases h with | intro _ hg _ => exact hg

theorem Ok.parent_ok {d p : DefType} (h : d.Ok) (hp : d.parent = some p) : p.Ok := by
  cases h with | intro _ _ hpar => exact hpar p hp

theorem Closed.idx_lt {d : DefType} (h : d.Closed) : d.idx < d.group.length := by
  obtain ⟨g, i⟩ := d
  simp only [DefType.Closed] at h
  exact h.2

theorem comp_some_of_lt {d : DefType} (h : d.idx < d.group.length) : ∃ c, d.comp = some c := by
  simp only [DefType.comp, DefType.unroll, List.getElem?_eq_getElem h, Option.map_some]
  exact ⟨_, rfl⟩

/-- A valid type's edge to its parent relates their composite types (`RecGroup.Ok`). -/
theorem Ok.parent_sub {d p : DefType} (h : d.Ok) (hp : d.parent = some p) :
    ∃ c c', d.comp = some c ∧ p.comp = some c' ∧ CompType.Sub c c' := by
  have hg := h.group_ok
  have hlt := h.closed.idx_lt
  obtain ⟨g, i⟩ := d
  simp only at hlt
  have hst : g[i]? = some g[i] := List.getElem?_eq_getElem hlt
  obtain ⟨hlen, hsup⟩ := hg i g[i] hst
  simp only [DefType.parent, hst] at hp
  split at hp
  · rename_i fin j comp heq
    split at hp
    · rename_i hj
      cases hp
      have hu := hsup (.rec_ j) (by rw [Option.some.inj heq]; simp)
      obtain ⟨-, sp, hsp, -, c, hc, hsub⟩ := hu
      refine ⟨c, sp.comp, hc, ?_, hsub⟩
      simp only [TypeUse.unrollIn] at hsp
      simp only [DefType.comp, hsp, Option.map_some]
    · cases hp
  · rename_i fin p' comp heq
    cases hp
    have hu := hsup (.def_ p) (by rw [Option.some.inj heq]; simp)
    obtain ⟨-, sp, hsp, -, c, hc, hsub⟩ := hu
    refine ⟨c, sp.comp, hc, ?_, hsub⟩
    simp only [TypeUse.unrollIn] at hsp
    simp only [DefType.comp, hsp, Option.map_some]
  · cases hp

/-- Contract U31 C6: every edge of a valid defined type relates composite types. -/
theorem Ok.comp_sub {d e : DefType} (h : d.Ok) (hs : DefType.Sub d e) :
    ∃ c c', d.comp = some c ∧ e.comp = some c' ∧ CompType.Sub c c' := by
  induction hs with
  | refl d =>
    obtain ⟨c, hc⟩ := comp_some_of_lt h.closed.idx_lt
    exact ⟨c, c, hc, hc, CompType.Sub.refl c⟩
  | super hp _ _ ih =>
    obtain ⟨c, c₁, hc, hc₁, hsub₁⟩ := h.parent_sub hp
    obtain ⟨c₂, c', hc₂, hc', hsub₂⟩ := ih (h.parent_ok hp)
    rw [hc₁] at hc₂
    cases hc₂
    exact ⟨c, c', hc, hc', hsub₁.trans hsub₂⟩

/-- A call through a supertype: the callee's parameters accept the declared ones (contravariance),
its results meet the declared ones (covariance). -/
theorem Ok.expand_sub {d e : DefType} {ft : FuncType} (h : d.Ok) (hs : DefType.Sub d e)
    (he : e.expand = some ft) :
    ∃ ft', d.expand = some ft' ∧ List.Forall₂ ValType.Sub ft.params ft'.params ∧
      List.Forall₂ ValType.Sub ft'.results ft.results := by
  obtain ⟨c, c', hc, hc', hsub⟩ := h.comp_sub hs
  simp only [DefType.expand, hc'] at he
  split at he
  · rename_i f hf
    cases hf
    cases he
    cases c with
    | func ft' =>
      exact ⟨ft', by simp [DefType.expand, hc], hsub.1, hsub.2⟩
    | _ => exact hsub.elim
  · cases he

end DefType

/-- Concrete heap subtyping is nominal: a defined type below another by `DefType.Sub` alone. -/
theorem HeapType.Sub.def_inv {d e : DefType} (h : HeapType.Sub (.def_ d) (.def_ e)) :
    DefType.Sub d e :=
  Valid.Check.heapSub_def.mp (Valid.Check.heapSub_iff.mpr h)

end FVA.Wasm
