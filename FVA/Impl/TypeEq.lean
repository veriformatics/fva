import FVA.Spec.Syntax

/-!
# Equality of the type family (verified implementation)

Lean derives no `DecidableEq` for the mutual nested family `TypeUse`/`HeapType`/`RefType`/
`ValType`/`StorageType`/`FieldType`/`FuncType`/`CompType`/`SubType`/`DefType` (A2,
`docs/contracts/U28b-runtime.md` R1; U31: neither `deriving` nor a derived lawful `BEq`). Bool
equality by structural recursion (the kernel evaluates it, e.g. a `call_indirect` type check
inside a proof) + its two
lemmas give the instances; their types are their correctness. The spec types embedding the family
derive theirs here, so `FVA/Spec` carries no equality instance for them.
-/

namespace FVA.Wasm

mutual
/-- Structural equality of type uses; defined types compare by group content + projection. -/
def TypeUse.beq : TypeUse → TypeUse → Bool
  | .idx x, .idx y => x == y
  | .rec_ i, .rec_ j => i == j
  | .def_ d, .def_ e => DefType.beq d e
  | _, _ => false
  termination_by structural a _ => a
/-- Pointwise `TypeUse.beq`. -/
def TypeUse.beqs : List TypeUse → List TypeUse → Bool
  | [], [] => true
  | a :: as, b :: bs => TypeUse.beq a b && TypeUse.beqs as bs
  | _, _ => false
  termination_by structural a _ => a
/-- Structural equality of heap types. -/
def HeapType.beq : HeapType → HeapType → Bool
  | .abs a, .abs b => a == b
  | .use u, .use v => TypeUse.beq u v
  | _, _ => false
  termination_by structural a _ => a
/-- Structural equality of reference types. -/
def RefType.beq : RefType → RefType → Bool
  | ⟨n, h⟩, ⟨m, k⟩ => n == m && HeapType.beq h k
  termination_by structural a _ => a
/-- Structural equality of value types. -/
def ValType.beq : ValType → ValType → Bool
  | .num a, .num b => a == b
  | .ref a, .ref b => RefType.beq a b
  | _, _ => false
  termination_by structural a _ => a
/-- Pointwise `ValType.beq`. -/
def ValType.beqs : List ValType → List ValType → Bool
  | [], [] => true
  | a :: as, b :: bs => ValType.beq a b && ValType.beqs as bs
  | _, _ => false
  termination_by structural a _ => a
/-- Structural equality of storage types. -/
def StorageType.beq : StorageType → StorageType → Bool
  | .val a, .val b => ValType.beq a b
  | .pack p, .pack q => p == q
  | _, _ => false
  termination_by structural a _ => a
/-- Structural equality of field types. -/
def FieldType.beq : FieldType → FieldType → Bool
  | ⟨m, a⟩, ⟨n, b⟩ => m == n && StorageType.beq a b
  termination_by structural a _ => a
/-- Pointwise `FieldType.beq`. -/
def FieldType.beqs : List FieldType → List FieldType → Bool
  | [], [] => true
  | a :: as, b :: bs => FieldType.beq a b && FieldType.beqs as bs
  | _, _ => false
  termination_by structural a _ => a
/-- Structural equality of function types. -/
def FuncType.beq : FuncType → FuncType → Bool
  | ⟨p, r⟩, ⟨q, s⟩ => ValType.beqs p q && ValType.beqs r s
  termination_by structural a _ => a
/-- Structural equality of composite types. -/
def CompType.beq : CompType → CompType → Bool
  | .func f, .func g => FuncType.beq f g
  | .struct fs, .struct gs => FieldType.beqs fs gs
  | .array f, .array g => FieldType.beq f g
  | _, _ => false
  termination_by structural a _ => a
/-- Structural equality of sub types. -/
def SubType.beq : SubType → SubType → Bool
  | ⟨f, us, c⟩, ⟨g, vs, d⟩ => f == g && TypeUse.beqs us vs && CompType.beq c d
  termination_by structural a _ => a
/-- Pointwise `SubType.beq`. -/
def SubType.beqs : List SubType → List SubType → Bool
  | [], [] => true
  | a :: as, b :: bs => SubType.beq a b && SubType.beqs as bs
  | _, _ => false
  termination_by structural a _ => a
/-- Structural equality of defined types: same group, same projection. -/
def DefType.beq : DefType → DefType → Bool
  | ⟨g, i⟩, ⟨h, j⟩ => SubType.beqs g h && i == j
  termination_by structural a _ => a
end

mutual
theorem TypeUse.eq_of_beq : ∀ {a b : TypeUse}, TypeUse.beq a b = true → a = b
  | .idx x, .idx y, h => by simp_all [TypeUse.beq]
  | .rec_ i, .rec_ j, h => by simp_all [TypeUse.beq]
  | .def_ d, .def_ e, h => by rw [@DefType.eq_of_beq d e (by simpa [TypeUse.beq] using h)]
  | .idx _, .rec_ _, h | .idx _, .def_ _, h | .rec_ _, .idx _, h | .rec_ _, .def_ _, h
  | .def_ _, .idx _, h | .def_ _, .rec_ _, h => by simp [TypeUse.beq] at h
theorem TypeUse.eq_of_beqs : ∀ {a b : List TypeUse}, TypeUse.beqs a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [TypeUse.beqs, Bool.and_eq_true] at h
    rw [TypeUse.eq_of_beq h.1, TypeUse.eq_of_beqs h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [TypeUse.beqs] at h
theorem HeapType.eq_of_beq : ∀ {a b : HeapType}, HeapType.beq a b = true → a = b
  | .abs a, .abs b, h => by simp_all [HeapType.beq]
  | .use u, .use v, h => by rw [@TypeUse.eq_of_beq u v (by simpa [HeapType.beq] using h)]
  | .abs _, .use _, h | .use _, .abs _, h => by simp [HeapType.beq] at h
theorem RefType.eq_of_beq : ∀ {a b : RefType}, RefType.beq a b = true → a = b
  | ⟨n, h₁⟩, ⟨m, k⟩, h => by
    simp only [RefType.beq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, HeapType.eq_of_beq h.2]
theorem ValType.eq_of_beq : ∀ {a b : ValType}, ValType.beq a b = true → a = b
  | .num a, .num b, h => by simp_all [ValType.beq]
  | .ref a, .ref b, h => by rw [@RefType.eq_of_beq a b (by simpa [ValType.beq] using h)]
  | .num _, .ref _, h | .ref _, .num _, h => by simp [ValType.beq] at h
theorem ValType.eq_of_beqs : ∀ {a b : List ValType}, ValType.beqs a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [ValType.beqs, Bool.and_eq_true] at h
    rw [ValType.eq_of_beq h.1, ValType.eq_of_beqs h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [ValType.beqs] at h
theorem StorageType.eq_of_beq : ∀ {a b : StorageType}, StorageType.beq a b = true → a = b
  | .val a, .val b, h => by rw [@ValType.eq_of_beq a b (by simpa [StorageType.beq] using h)]
  | .pack p, .pack q, h => by simp_all [StorageType.beq]
  | .val _, .pack _, h | .pack _, .val _, h => by simp [StorageType.beq] at h
theorem FieldType.eq_of_beq : ∀ {a b : FieldType}, FieldType.beq a b = true → a = b
  | ⟨m, a⟩, ⟨n, b⟩, h => by
    simp only [FieldType.beq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, StorageType.eq_of_beq h.2]
theorem FieldType.eq_of_beqs : ∀ {a b : List FieldType}, FieldType.beqs a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [FieldType.beqs, Bool.and_eq_true] at h
    rw [FieldType.eq_of_beq h.1, FieldType.eq_of_beqs h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [FieldType.beqs] at h
theorem FuncType.eq_of_beq : ∀ {a b : FuncType}, FuncType.beq a b = true → a = b
  | ⟨p, r⟩, ⟨q, s⟩, h => by
    simp only [FuncType.beq, Bool.and_eq_true] at h
    rw [ValType.eq_of_beqs h.1, ValType.eq_of_beqs h.2]
theorem CompType.eq_of_beq : ∀ {a b : CompType}, CompType.beq a b = true → a = b
  | .func f, .func g, h => by rw [@FuncType.eq_of_beq f g (by simpa [CompType.beq] using h)]
  | .struct fs, .struct gs, h => by
    rw [@FieldType.eq_of_beqs fs gs (by simpa [CompType.beq] using h)]
  | .array f, .array g, h => by rw [@FieldType.eq_of_beq f g (by simpa [CompType.beq] using h)]
  | .func _, .struct _, h | .func _, .array _, h | .struct _, .func _, h
  | .struct _, .array _, h | .array _, .func _, h | .array _, .struct _, h => by
    simp [CompType.beq] at h
theorem SubType.eq_of_beq : ∀ {a b : SubType}, SubType.beq a b = true → a = b
  | ⟨f, us, c⟩, ⟨g, vs, d⟩, h => by
    simp only [SubType.beq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, TypeUse.eq_of_beqs h.1.2, CompType.eq_of_beq h.2]
theorem SubType.eq_of_beqs : ∀ {a b : List SubType}, SubType.beqs a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [SubType.beqs, Bool.and_eq_true] at h
    rw [SubType.eq_of_beq h.1, SubType.eq_of_beqs h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [SubType.beqs] at h
theorem DefType.eq_of_beq : ∀ {a b : DefType}, DefType.beq a b = true → a = b
  | ⟨g, i⟩, ⟨h, j⟩, e => by
    simp only [DefType.beq, Bool.and_eq_true, beq_iff_eq] at e
    rw [SubType.eq_of_beqs e.1, e.2]
end

mutual
theorem TypeUse.beq_refl : ∀ a : TypeUse, TypeUse.beq a a = true
  | .idx _ | .rec_ _ => by simp [TypeUse.beq]
  | .def_ d => by simpa [TypeUse.beq] using DefType.beq_refl d
theorem TypeUse.beqs_refl : ∀ a : List TypeUse, TypeUse.beqs a a = true
  | [] => rfl
  | a :: as => by simp [TypeUse.beqs, TypeUse.beq_refl a, TypeUse.beqs_refl as]
theorem HeapType.beq_refl : ∀ a : HeapType, HeapType.beq a a = true
  | .abs _ => by simp [HeapType.beq]
  | .use u => by simpa [HeapType.beq] using TypeUse.beq_refl u
theorem RefType.beq_refl : ∀ a : RefType, RefType.beq a a = true
  | ⟨_, h⟩ => by simpa [RefType.beq] using HeapType.beq_refl h
theorem ValType.beq_refl : ∀ a : ValType, ValType.beq a a = true
  | .num _ => by simp [ValType.beq]
  | .ref r => by simpa [ValType.beq] using RefType.beq_refl r
theorem ValType.beqs_refl : ∀ a : List ValType, ValType.beqs a a = true
  | [] => rfl
  | a :: as => by simp [ValType.beqs, ValType.beq_refl a, ValType.beqs_refl as]
theorem StorageType.beq_refl : ∀ a : StorageType, StorageType.beq a a = true
  | .val t => by simpa [StorageType.beq] using ValType.beq_refl t
  | .pack _ => by simp [StorageType.beq]
theorem FieldType.beq_refl : ∀ a : FieldType, FieldType.beq a a = true
  | ⟨_, st⟩ => by simp [FieldType.beq, StorageType.beq_refl st]
theorem FieldType.beqs_refl : ∀ a : List FieldType, FieldType.beqs a a = true
  | [] => rfl
  | a :: as => by simp [FieldType.beqs, FieldType.beq_refl a, FieldType.beqs_refl as]
theorem FuncType.beq_refl : ∀ a : FuncType, FuncType.beq a a = true
  | ⟨p, r⟩ => by simp [FuncType.beq, ValType.beqs_refl p, ValType.beqs_refl r]
theorem CompType.beq_refl : ∀ a : CompType, CompType.beq a a = true
  | .func f => by simpa [CompType.beq] using FuncType.beq_refl f
  | .struct fs => by simpa [CompType.beq] using FieldType.beqs_refl fs
  | .array f => by simpa [CompType.beq] using FieldType.beq_refl f
theorem SubType.beq_refl : ∀ a : SubType, SubType.beq a a = true
  | ⟨_, us, c⟩ => by simp [SubType.beq, TypeUse.beqs_refl us, CompType.beq_refl c]
theorem SubType.beqs_refl : ∀ a : List SubType, SubType.beqs a a = true
  | [] => rfl
  | a :: as => by simp [SubType.beqs, SubType.beq_refl a, SubType.beqs_refl as]
theorem DefType.beq_refl : ∀ a : DefType, DefType.beq a a = true
  | ⟨g, _⟩ => by simp [DefType.beq, SubType.beqs_refl g]
end

/-- `DecidableEq` from a structural Bool equality and its two lemmas. -/
private abbrev decEqOf {α : Type} (beq : α → α → Bool) (eq_of : ∀ {a b}, beq a b = true → a = b)
    (refl : ∀ a, beq a a = true) : DecidableEq α := fun a b =>
  if h : beq a b then isTrue (eq_of h) else isFalse fun e => h (e ▸ refl a)

instance : DecidableEq TypeUse := decEqOf TypeUse.beq TypeUse.eq_of_beq TypeUse.beq_refl
instance : DecidableEq HeapType := decEqOf HeapType.beq HeapType.eq_of_beq HeapType.beq_refl
instance : DecidableEq RefType := decEqOf RefType.beq RefType.eq_of_beq RefType.beq_refl
instance : DecidableEq ValType := decEqOf ValType.beq ValType.eq_of_beq ValType.beq_refl
instance : DecidableEq StorageType :=
  decEqOf StorageType.beq StorageType.eq_of_beq StorageType.beq_refl
instance : DecidableEq FieldType := decEqOf FieldType.beq FieldType.eq_of_beq FieldType.beq_refl
instance : DecidableEq FuncType := decEqOf FuncType.beq FuncType.eq_of_beq FuncType.beq_refl
instance : DecidableEq CompType := decEqOf CompType.beq CompType.eq_of_beq CompType.beq_refl
instance : DecidableEq SubType := decEqOf SubType.beq SubType.eq_of_beq SubType.beq_refl
instance : DecidableEq DefType := decEqOf DefType.beq DefType.eq_of_beq DefType.beq_refl

deriving instance DecidableEq for TableType, GlobalType, BlockType, ImportDesc, Import

end FVA.Wasm
