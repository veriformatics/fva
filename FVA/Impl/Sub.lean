import FVA.Spec.Types
import FVA.Impl.TypeEq

/-!
# Subtyping decisions (verified implementation)

Boolean readings of the closed-type subtyping relations (`FVA/Spec/Types.lean`): `DefType.Sub` by a
structural prefix traversal (no fuel: concrete answers reduce in the kernel), the heap lattice,
value, storage, field and composite subtyping, and each recursive-group member's `RecGroup.Ok`
conditions. The validator and the import matcher share them. Each decides its relation on every
input (`FVA.Proof.Valid.Sub`).
-/

namespace FVA.Wasm.Valid.Check

open FVA.Wasm

/-- Whether a parent's composite kind (`none`: no composite) is `k`. -/
def kindIs (k : AbsHeapType) : Option AbsHeapType → Bool
  | some k' => decide (k = k')
  | none => false

mutual
/-- Boolean `DefType.Sub d goal` by a structural prefix traversal: the members of `d`'s group up
to its projection answer in order, a `rec_ j` parent reads member `j`'s answer (`j` earlier, else
no edge), a `def_` parent recurses into a strictly smaller term; each edge needs the member's
composite kind at its parent. A member with several declared supertypes answers by equality alone
(`DefType.parent`). No fuel, so concrete answers reduce in the kernel. -/
def defSub (goal : DefType) : DefType → Bool
  | ⟨g, i⟩ => DefType.beq ⟨g, i⟩ goal || defSubMembers goal g i 0 [] g
  termination_by structural d => d
/-- `defSub` over the members `k, k+1, …` of `whole`, `prior` = the earlier members' answers. -/
def defSubMembers (goal : DefType) (whole : List SubType) (wanted k : Nat) (prior : List Bool) :
    List SubType → Bool
  | [] => false
  | ⟨_, us, c⟩ :: sts =>
    let here := DefType.beq ⟨whole, k⟩ goal || defSubSupers goal whole c.kind prior us
    bif Nat.beq k wanted then here
    else defSubMembers goal whole wanted (k + 1) (prior ++ [here]) sts
  termination_by structural sts => sts
/-- The answer through a member's declared supertypes (one at most is followed), `kind` = the
member's composite kind. -/
def defSubSupers (goal : DefType) (whole : List SubType) (kind : AbsHeapType) (prior : List Bool) :
    List TypeUse → Bool
  | [u] => defSubUse goal whole kind prior u
  | _ => false
  termination_by structural us => us
/-- The answer through one declared supertype. -/
def defSubUse (goal : DefType) (whole : List SubType) (kind : AbsHeapType) (prior : List Bool) :
    TypeUse → Bool
  | .idx _ => false
  | .rec_ j => prior[j]?.getD false && kindIs kind (whole[j]?.map (·.comp.kind))
  | .def_ p => kindIs kind (p.comp.map CompType.kind) && defSub goal p
  termination_by structural u => u
end

/-- Boolean abstract heap subtyping: per hierarchy `any ⊒ eq ⊒ {i31, struct, array} ⊒ none`,
`func ⊒ nofunc`, `extern ⊒ noextern`, `exn ⊒ noexn`. -/
def absSub (a b : AbsHeapType) : Bool :=
  a == b || match a, b with
  | .eq, .any | .i31, .eq | .i31, .any | .struct, .eq | .struct, .any | .array, .eq
  | .array, .any => true
  | .none, .any | .none, .eq | .none, .i31 | .none, .struct | .none, .array => true
  | .nofunc, .func | .noextern, .extern | .noexn, .exn => true
  | _, _ => false

/-- Boolean `HeapType.Sub` on closed heap types; any equal pair holds (reflexivity). -/
def heapSub (h₁ h₂ : HeapType) : Bool :=
  HeapType.beq h₁ h₂ || match h₁, h₂ with
  | .abs a, .abs b => absSub a b
  | .def_ d, .def_ e => defSub e d
  | .def_ d, .abs b => match d.comp with
    | some c => absSub c.kind b
    | none => false
  | .abs .none, .def_ e => match e.comp with
    | some (.struct _) | some (.array _) => true
    | _ => false
  | .abs .nofunc, .def_ e => match e.comp with
    | some (.func _) => true
    | _ => false
  | _, _ => false

/-- The top of a closed heap type's hierarchy (`any`, `func`, `extern`, `exn`): the principal
operand of a test or cast. A defined type without a composite (outside every valid context) and an
unclosed type use are their own tops. -/
def heapTop : HeapType → HeapType
  | .abs a => .abs (match a with
    | .func | .nofunc => .func
    | .extern | .noextern => .extern
    | .exn | .noexn => .exn
    | _ => .any)
  | .def_ d => match d.comp with
    | some (.func _) => .abs .func
    | some _ => .abs .any
    | none => .def_ d
  | h => h

/-- Boolean `ValType.Sub`. -/
def subType : ValType → ValType → Bool
  | .num a, .num b => a == b
  | .ref ⟨n₁, h₁⟩, .ref ⟨n₂, h₂⟩ => (!n₁ || n₂) && heapSub h₁ h₂
  | _, _ => false

/-- Boolean `StorageType.Sub`. -/
def storageSub : StorageType → StorageType → Bool
  | .val a, .val b => subType a b
  | .pack p, .pack q => p == q
  | _, _ => false

/-- Boolean `FieldType.Sub`. -/
def fieldSub (f₁ f₂ : FieldType) : Bool :=
  f₁.mutable == f₂.mutable && storageSub f₁.storage f₂.storage &&
    (!f₁.mutable || storageSub f₂.storage f₁.storage)

/-- Pointwise `R` over two lists of equal length. -/
def all₂ {α β : Type} (R : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => R a b && all₂ R as bs
  | _, _ => false

/-- Boolean `CompType.Sub`. -/
def compSub : CompType → CompType → Bool
  | .func f, .func g => all₂ subType g.params f.params && all₂ subType f.results g.results
  | .struct fs, .struct gs => all₂ fieldSub (fs.take gs.length) gs
  | .array f, .array g => fieldSub f g
  | _, _ => false

/-- Boolean `TypeUse.Before`. -/
def before (i : Nat) : TypeUse → Bool
  | .def_ _ => true
  | .rec_ j => Nat.blt j i
  | .idx _ => false

/-- Member `i` of the rolled group `g` meets `RecGroup.Ok`'s conditions. -/
def memberOk (g : List SubType) (i : Nat) : Bool :=
  match g[i]? with
  | none => true
  | some st => Nat.ble st.supers.length 1 && st.supers.all fun u => before i u &&
      match u.unrollIn g, (DefType.mk g i).comp with
      | some sp, some c => !sp.final && compSub c sp.comp
      | _, _ => false

end FVA.Wasm.Valid.Check
