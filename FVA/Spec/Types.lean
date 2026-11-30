import Batteries.Data.List.Basic
import FVA.Spec.Syntax

/-!
# Closed types (reviewed spec)

Wasm 3.0 SpecTec `859d3232` `1.2` (rolling, unrolling, substitution), `2.1`–`2.2` (type
validity, subtyping) and `4.4` `$alloctypes` for profile P″: recursive groups of struct, array
and function sub types with declared supertypes. A source type names a defined type by type index
(`idx`); closure replaces each index by its defined type (`def_`), and inside a recursive group
the group's own members by their position (`rec_`, `$rollrt`). A closed defined type is its
rolled group + a projection, so two defined types are the same type exactly when they are equal
terms. A substitution never enters a `def_`: its contents are closed already (SpecTec drops `REC`
substitutions under a rectype), so every substitution acts on the type uses of a type alone.
Source annotations are validated by their own domain (`*.Src`: abstract or a type index in range,
never a closed form); closed types by their scope domains (`*.Closed`: binder scope and
projection bounds, recursively through embedded defined types — a closed type names no source
index, `rec_ i` names a member of the enclosing group; not full `Deftype_ok`). Subtyping is
defined on closed types; a group under validation names its own members `def_ ⟨g, j⟩`
(unrolling), so its declared edges are in scope while it is checked (3.0 validates under
`C, RECS subtype^n`). `RecGroup.Ok` checks the declared-edge obligations on the rolled group;
source-group validity combines `TypesSeq`, validity of the earlier context and `RecGroup.Ok` for
every current projection; an independently supplied closed type needs the declared edges of every
embedded prior group validated as well.
-/

namespace FVA.Wasm

/-- `τ` on a heap type's use. -/
def HeapType.mapUse (τ : TypeUse → TypeUse) : HeapType → HeapType
  | .abs a => .abs a
  | .use u => .use (τ u)

/-- `σ` on the heap type of a value type's reference. -/
def ValType.mapHeap (σ : HeapType → HeapType) : ValType → ValType
  | .num t => .num t
  | .ref t => .ref ⟨t.null, σ t.heap⟩

/-- `σ` on a storage type's reference. -/
def StorageType.mapHeap (σ : HeapType → HeapType) : StorageType → StorageType
  | .val t => .val (t.mapHeap σ)
  | .pack p => .pack p

/-- `σ` on a field type's reference. -/
def FieldType.mapHeap (σ : HeapType → HeapType) (f : FieldType) : FieldType :=
  ⟨f.mutable, f.storage.mapHeap σ⟩

/-- `σ` on the heap type of every reference in a function type. -/
def FuncType.mapHeap (σ : HeapType → HeapType) (f : FuncType) : FuncType :=
  ⟨f.params.map (·.mapHeap σ), f.results.map (·.mapHeap σ)⟩

/-- `σ` on every reference of a composite type. -/
def CompType.mapHeap (σ : HeapType → HeapType) : CompType → CompType
  | .func f => .func (f.mapHeap σ)
  | .struct fs => .struct (fs.map (·.mapHeap σ))
  | .array f => .array (f.mapHeap σ)

/-- `τ` on every type use of a sub type: its declared supertypes and its composite's references. -/
def SubType.subst (τ : TypeUse → TypeUse) (st : SubType) : SubType :=
  ⟨st.final, st.supers.map τ, st.comp.mapHeap (HeapType.mapUse τ)⟩

/-- Closure of a type use under the defined types `dts` (`$subst_all_*`): `idx y` ↦
`def_ dts[y]`; an index past `dts` stays (only an invalid module has one). -/
def closeUse (dts : List DefType) : TypeUse → TypeUse
  | .idx y => (dts[y]?.map .def_).getD (.idx y)
  | u => u

/-- Closure of a heap type under `dts`: `idx y` ↦ `def_ dts[y]`. -/
def closeHeap (dts : List DefType) : HeapType → HeapType
  | .idx y => (dts[y]?.map .def_).getD (.idx y)
  | ht => ht

/-- `idx y` ↦ the closed reference type `def_ dts[y]` under `dts`. -/
def RefType.close (dts : List DefType) (t : RefType) : RefType := ⟨t.null, closeHeap dts t.heap⟩

/-- A table type with its element type closed under `dts`. -/
def TableType.close (dts : List DefType) (tt : TableType) : TableType :=
  { tt with elem := tt.elem.close dts }

/-- A global type with its value type closed under `dts`. -/
def GlobalType.close (dts : List DefType) (gt : GlobalType) : GlobalType :=
  ⟨gt.mutability, gt.val.mapHeap (closeHeap dts)⟩

/-- A source heap type naming one of the first `k` defined types (3.0 `Heaptype_ok`,
`Typeuse_ok/typeidx`): abstract, or a type index below `k`; source positions hold no closed form. -/
def HeapType.Src (k : Nat) : HeapType → Prop
  | .abs _ => True
  | .idx y => y < k
  | _ => False

/-- A source type use naming one of the first `k` defined types. -/
def TypeUse.Src (k : Nat) : TypeUse → Prop
  | .idx y => y < k
  | _ => False

/-- A source value type naming one of the first `k` defined types (`Valtype_ok`). -/
def ValType.Src (k : Nat) : ValType → Prop
  | .num _ => True
  | .ref t => t.heap.Src k

/-- A source storage type (`Storagetype_ok`). -/
def StorageType.Src (k : Nat) : StorageType → Prop
  | .val t => t.Src k
  | .pack _ => True

/-- A source field type (`Fieldtype_ok`). -/
def FieldType.Src (k : Nat) (f : FieldType) : Prop := f.storage.Src k

/-- A source function type naming one of the first `k` defined types (`Comptype_ok/func`). -/
def FuncType.Src (k : Nat) (f : FuncType) : Prop :=
  (∀ t ∈ f.params, t.Src k) ∧ ∀ t ∈ f.results, t.Src k

/-- A source composite type (`Comptype_ok`). -/
def CompType.Src (k : Nat) : CompType → Prop
  | .func f => f.Src k
  | .struct fs => ∀ f ∈ fs, f.Src k
  | .array f => f.Src k

/-- A source sub type: its declared supertypes + its composite name the first `k` types (the
supertypes' order, finality and kind = `RecGroup.Ok`). -/
def SubType.Src (k : Nat) (st : SubType) : Prop := (∀ u ∈ st.supers, u.Src k) ∧ st.comp.Src k

instance HeapType.decSrc (k : Nat) : (h : HeapType) → Decidable (h.Src k)
  | .abs _ => isTrue trivial
  | .idx y => inferInstanceAs (Decidable (y < k))
  | .def_ _ => isFalse id
  | .rec_ _ => isFalse id

instance TypeUse.decSrc (k : Nat) : (u : TypeUse) → Decidable (u.Src k)
  | .idx y => inferInstanceAs (Decidable (y < k))
  | .def_ _ => isFalse id
  | .rec_ _ => isFalse id

instance ValType.decSrc (k : Nat) : (t : ValType) → Decidable (t.Src k)
  | .num _ => isTrue trivial
  | .ref t => HeapType.decSrc k t.heap

instance StorageType.decSrc (k : Nat) : (t : StorageType) → Decidable (t.Src k)
  | .val t => ValType.decSrc k t
  | .pack _ => isTrue trivial

instance FieldType.decSrc (k : Nat) (f : FieldType) : Decidable (f.Src k) :=
  StorageType.decSrc k f.storage

instance FuncType.decSrc (k : Nat) (f : FuncType) : Decidable (f.Src k) :=
  inferInstanceAs (Decidable ((∀ t ∈ f.params, t.Src k) ∧ ∀ t ∈ f.results, t.Src k))

instance CompType.decSrc (k : Nat) : (c : CompType) → Decidable (c.Src k)
  | .func f => FuncType.decSrc k f
  | .struct fs => inferInstanceAs (Decidable (∀ f ∈ fs, f.Src k))
  | .array f => FieldType.decSrc k f

instance SubType.decSrc (k : Nat) (st : SubType) : Decidable (st.Src k) :=
  inferInstanceAs (Decidable ((∀ u ∈ st.supers, u.Src k) ∧ st.comp.Src k))

/-- Sequentially valid recursive groups (3.0 `Types_ok`, `Type_ok`, `Rectype_ok`, source part):
the group at offset `x` names earlier types or members of its own group. -/
def TypesSeq : List RecType → Nat → Prop
  | [], _ => True
  | g :: gs, x => (∀ st ∈ g, st.Src (x + g.length)) ∧ TypesSeq gs (x + g.length)

mutual
/-- A type use closed under a binder of `n` group members. -/
def TypeUse.Closed (n : Nat) : TypeUse → Prop
  | .idx _ => False
  | .rec_ i => i < n
  | .def_ d => DefType.Closed d
  termination_by structural u => u
/-- Type uses closed under `n` group members. -/
def TypeUse.ClosedAll (n : Nat) : List TypeUse → Prop
  | [] => True
  | u :: us => TypeUse.Closed n u ∧ TypeUse.ClosedAll n us
  termination_by structural us => us
/-- A heap type closed under `n` group members. -/
def HeapType.Closed (n : Nat) : HeapType → Prop
  | .abs _ => True
  | .use u => TypeUse.Closed n u
  termination_by structural h => h
/-- A reference type closed under `n` group members. -/
def RefType.Closed (n : Nat) : RefType → Prop
  | ⟨_, h⟩ => HeapType.Closed n h
  termination_by structural t => t
/-- A value type closed under `n` group members. -/
def ValType.Closed (n : Nat) : ValType → Prop
  | .num _ => True
  | .ref t => RefType.Closed n t
  termination_by structural t => t
/-- Value types closed under `n` group members. -/
def ValType.ClosedAll (n : Nat) : List ValType → Prop
  | [] => True
  | t :: ts => ValType.Closed n t ∧ ValType.ClosedAll n ts
  termination_by structural ts => ts
/-- A storage type closed under `n` group members. -/
def StorageType.Closed (n : Nat) : StorageType → Prop
  | .val t => ValType.Closed n t
  | .pack _ => True
  termination_by structural t => t
/-- A field type closed under `n` group members. -/
def FieldType.Closed (n : Nat) : FieldType → Prop
  | ⟨_, s⟩ => StorageType.Closed n s
  termination_by structural f => f
/-- Field types closed under `n` group members. -/
def FieldType.ClosedAll (n : Nat) : List FieldType → Prop
  | [] => True
  | f :: fs => FieldType.Closed n f ∧ FieldType.ClosedAll n fs
  termination_by structural fs => fs
/-- A function type closed under `n` group members. -/
def FuncType.Closed (n : Nat) : FuncType → Prop
  | ⟨ps, rs⟩ => ValType.ClosedAll n ps ∧ ValType.ClosedAll n rs
  termination_by structural f => f
/-- A composite type closed under `n` group members. -/
def CompType.Closed (n : Nat) : CompType → Prop
  | .func f => FuncType.Closed n f
  | .struct fs => FieldType.ClosedAll n fs
  | .array f => FieldType.Closed n f
  termination_by structural c => c
/-- A sub type closed under `n` group members: its supertypes + its composite. -/
def SubType.Closed (n : Nat) : SubType → Prop
  | ⟨_, us, c⟩ => TypeUse.ClosedAll n us ∧ CompType.Closed n c
  termination_by structural st => st
/-- Sub types closed under `n` group members. -/
def SubType.ClosedAll (n : Nat) : List SubType → Prop
  | [] => True
  | st :: sts => SubType.Closed n st ∧ SubType.ClosedAll n sts
  termination_by structural sts => sts
/-- A closed defined type: its group closed under its own binder (recursively through embedded
defined types), its projection in bounds — scope alone, not full `Deftype_ok`. -/
def DefType.Closed : DefType → Prop
  | ⟨g, i⟩ => SubType.ClosedAll g.length g ∧ i < g.length
  termination_by structural d => d
end

/-- A module's defined types (`$alloctypes`): the group `g` at type index `x` (the number of
earlier types) rolled — its own indices `x … x+|g|-1` ↦ `rec_ 0 … rec_ (|g|-1)` (`$rollrt`, in
supertypes + composites alike) — and closed under the earlier ones; one defined type per member
(`$rolldt`). -/
def Module.defTypes (m : Module) : List DefType :=
  m.types.foldl (fun dts g =>
    let roll : TypeUse → TypeUse
      | .idx y => if dts.length ≤ y ∧ y < dts.length + g.length then .rec_ (y - dts.length)
        else closeUse dts (.idx y)
      | u => u
    dts ++ (List.range g.length).map fun i => ⟨g.map (·.subst roll), i⟩) []

/-- Unrolling (`$unrolldt`): the projected member, each `rec_ j` of its own group ↦ the group's
`j`-th defined type (supertypes + composite; a nested `def_` is closed already and stays);
`none` for a projection outside the group. -/
def DefType.unroll (d : DefType) : Option SubType :=
  d.group[d.idx]?.map (·.subst fun | .rec_ j => .def_ ⟨d.group, j⟩ | u => u)

/-- A defined type's composite type (`$expanddt`). -/
def DefType.comp (d : DefType) : Option CompType := d.unroll.map (·.comp)

/-- A defined type's function type (`Expand` to a function type): `none` for a struct or array
type and for a projection outside the group — a non-function kind never reads as a signature. -/
def DefType.expand (d : DefType) : Option FuncType :=
  match d.comp with
  | some (.func f) => some f
  | _ => none

/-- The abstract heap type a composite type's kind sits below (`Expand`). -/
def CompType.kind : CompType → AbsHeapType
  | .func _ => .func
  | .struct _ => .struct
  | .array _ => .array

/-- A defined type's parent: its member's sole declared supertype, when that names an earlier
member of the group (`rec_ j`, `j` below the member's index) or a prior defined type (`def_ p`);
`none` without a supertype, with several, or naming a later member. -/
def DefType.parent (d : DefType) : Option DefType :=
  match d.group[d.idx]? with
  | some ⟨_, [.rec_ j], _⟩ => if j < d.idx then some ⟨d.group, j⟩ else none
  | some ⟨_, [.def_ p], _⟩ => some p
  | _ => none

/-- Nominal subtyping of closed defined types (3.0 `Deftype_sub`): the same type, or a parent of
the same composite kind below the target — declared edges alone, never structural similarity (a
structural match adds no edge). Deviation X12: SpecTec follows every declared supertype and
admits the intermediate of `Heaptype_sub/trans` only when it is valid (`Heaptype_ok`); this
closed form follows the sole, earlier, same-kind parent instead, which every edge of a valid type
is, so an invalid intermediate cannot join two hierarchies (`none` below a function type). Its
transitivity is by construction. -/
inductive DefType.Sub : DefType → DefType → Prop
  | refl (d : DefType) : DefType.Sub d d
  | super {d p e : DefType} :
      d.parent = some p → d.comp.map CompType.kind = p.comp.map CompType.kind →
      DefType.Sub p e → DefType.Sub d e

/-- Heap subtyping of closed heap types (3.0 `Heaptype_sub`, the BOT rule aside): per hierarchy
`any ⊒ eq ⊒ {i31, struct, array}`, a concrete struct / array / function type below its abstract
kind (`Expand`), concrete types by `DefType.Sub`, each bottom (`none`, `nofunc`, `noextern`,
`noexn`) below every type of its hierarchy; no edge across hierarchies. -/
inductive HeapType.Sub : HeapType → HeapType → Prop
  | refl (h : HeapType) : HeapType.Sub h h
  | trans {a b c : HeapType} : HeapType.Sub a b → HeapType.Sub b c → HeapType.Sub a c
  | eq_any : HeapType.Sub (.abs .eq) (.abs .any)
  | i31_eq : HeapType.Sub (.abs .i31) (.abs .eq)
  | struct_eq : HeapType.Sub (.abs .struct) (.abs .eq)
  | array_eq : HeapType.Sub (.abs .array) (.abs .eq)
  | struct {d : DefType} {fs : List FieldType} :
      d.comp = some (.struct fs) → HeapType.Sub (.def_ d) (.abs .struct)
  | array {d : DefType} {f : FieldType} :
      d.comp = some (.array f) → HeapType.Sub (.def_ d) (.abs .array)
  | func {d : DefType} {f : FuncType} :
      d.comp = some (.func f) → HeapType.Sub (.def_ d) (.abs .func)
  | def_ {d e : DefType} : DefType.Sub d e → HeapType.Sub (.def_ d) (.def_ e)
  | none {h : HeapType} : HeapType.Sub h (.abs .any) → HeapType.Sub (.abs .none) h
  | nofunc {h : HeapType} : HeapType.Sub h (.abs .func) → HeapType.Sub (.abs .nofunc) h
  | noextern {h : HeapType} : HeapType.Sub h (.abs .extern) → HeapType.Sub (.abs .noextern) h
  | noexn {h : HeapType} : HeapType.Sub h (.abs .exn) → HeapType.Sub (.abs .noexn) h

/-- Reference subtyping (3.0 `Reftype_sub`): nullability may increase but not decrease from actual
to expected, the heap type is below. -/
def RefType.Sub (t₁ t₂ : RefType) : Prop :=
  (t₁.null = true → t₂.null = true) ∧ HeapType.Sub t₁.heap t₂.heap

/-- Subtyping of closed value types (3.0 `Valtype_sub`): a number type is below itself, a
reference type by `RefType.Sub`. -/
def ValType.Sub : ValType → ValType → Prop
  | .num a, .num b => a = b
  | .ref t₁, .ref t₂ => RefType.Sub t₁ t₂
  | _, _ => False

/-- Storage subtyping (3.0 `Storagetype_sub`): value types by `ValType.Sub`, a packed width only
below itself. -/
def StorageType.Sub : StorageType → StorageType → Prop
  | .val a, .val b => ValType.Sub a b
  | .pack p, .pack q => p = q
  | _, _ => False

/-- Field subtyping (3.0 `Fieldtype_sub`): the same mutability; an immutable field covariant, a
mutable one both ways. -/
def FieldType.Sub (f₁ f₂ : FieldType) : Prop :=
  f₁.mutable = f₂.mutable ∧ f₁.storage.Sub f₂.storage ∧
    (f₁.mutable = true → f₂.storage.Sub f₁.storage)

/-- Composite subtyping (3.0 `Comptype_sub`): functions — parameters contravariant, results
covariant, equal arities; structs — width (the supertype's fields a prefix) + depth, fieldwise;
arrays — the element field; kinds never mix. -/
def CompType.Sub : CompType → CompType → Prop
  | .func f, .func g =>
    List.Forall₂ ValType.Sub g.params f.params ∧ List.Forall₂ ValType.Sub f.results g.results
  | .struct fs, .struct gs => List.Forall₂ FieldType.Sub (fs.take gs.length) gs
  | .array f, .array g => FieldType.Sub f g
  | _, _ => False

/-- A declared supertype's position is earlier (3.0 `$before`): a prior defined type, or an
earlier member of the group. -/
def TypeUse.Before (i : Nat) : TypeUse → Prop
  | .def_ _ => True
  | .rec_ j => j < i
  | .idx _ => False

/-- The sub type a type use names inside the rolled group `g` (3.0 `$unrollht`). -/
def TypeUse.unrollIn (g : List SubType) : TypeUse → Option SubType
  | .def_ p => p.unroll
  | .rec_ j => (DefType.mk g j).unroll
  | .idx _ => none

/-- The declared-edge obligations of a recursive group (3.0 `Rectype_ok` + `Subtype_ok2`, closed
form): each member `i` of the rolled group `g` declares at most one supertype; that supertype is
earlier (`Before i`), non-final, and the member's composite is below the supertype's. Both sides
are unrolled, so the group's members appear as `def_ ⟨g, j⟩` and every subtyping question sees the
group's own declared edges — a covariant recursive declaration meets its own edge. Scope and the
earlier context's validity are separate (`TypesSeq`, `ModuleValid`). -/
def RecGroup.Ok (g : List SubType) : Prop :=
  ∀ i (st : SubType), g[i]? = some st → st.supers.length ≤ 1 ∧
    ∀ u ∈ st.supers, u.Before i ∧ ∃ sp, u.unrollIn g = some sp ∧ sp.final = false ∧
      ∃ c, (DefType.mk g i).comp = some c ∧ CompType.Sub c sp.comp

/-- A valid closed defined type (3.0 `Deftype_ok`, closed form): closed, its group meets
`RecGroup.Ok`, and its parent is valid too — so each declared edge it reaches relates composite
types (`CompType.Sub`). -/
inductive DefType.Ok : DefType → Prop
  | intro {d : DefType} : d.Closed → RecGroup.Ok d.group → (∀ p, d.parent = some p → p.Ok) →
      DefType.Ok d

/-- Global type matching (3.0 `Globaltype_sub`): the same mutability; an immutable global's value
type below the expected one, a mutable global's both ways. -/
def GlobalType.Sub (g₁ g₂ : GlobalType) : Prop :=
  g₁.mutability = g₂.mutability ∧ match g₂.mutability with
    | .var => g₁.val.Sub g₂.val ∧ g₂.val.Sub g₁.val
    | .const => g₁.val.Sub g₂.val

end FVA.Wasm
