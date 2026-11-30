;; @case struct-prefix-depth C1 immutable field covariance, width-prefix matching
(module
  (type $p (sub (struct (field i32 eqref))))
  (type $c (sub final $p (struct (field i32 i31ref i64))))
  (func (param (ref $c)) (result (ref $p)) local.get 0))
;; @case struct-empty-prefix C1 empty prefix admits a nonempty struct
(module (type $p (sub (struct))) (type (sub $p (struct (field i32)))))
;; @case struct-width-reverse C1 cannot remove a parent field
(assert_invalid (module (type $p (sub (struct (field i32 i64)))) (type (sub $p (struct (field i32))))) "type mismatch")
;; @case struct-prefix-order C1 fields match positions, not an unordered subset
(assert_invalid (module (type $p (sub (struct (field i32 i64)))) (type (sub $p (struct (field i64 i32 i32))))) "type mismatch")
;; @case struct-depth-reverse C1 immutable child must not widen a field
(assert_invalid (module (type $p (sub (struct (field i31ref)))) (type (sub $p (struct (field eqref))))) "type mismatch")
;; @case struct-mutable-exact C1 same mutable type is permitted
(module (type $p (sub (struct (field (mut eqref))))) (type (sub $p (struct (field (mut eqref) i32)))))
;; @case struct-mutable-narrow C1 mutable storage invariant, narrowed direction
(assert_invalid (module (type $p (sub (struct (field (mut eqref))))) (type (sub $p (struct (field (mut i31ref)))))) "type mismatch")
;; @case struct-mutable-wide C1 mutable storage invariant, widened direction
(assert_invalid (module (type $p (sub (struct (field (mut i31ref))))) (type (sub $p (struct (field (mut eqref)))))) "type mismatch")
;; @case struct-mutability-lost C1 mutable parent field must remain mutable
(assert_invalid (module (type $p (sub (struct (field (mut i32))))) (type (sub $p (struct (field i32))))) "type mismatch")
;; @case struct-mutability-added C1 immutable parent field must stay immutable
(assert_invalid (module (type $p (sub (struct (field i32)))) (type (sub $p (struct (field (mut i32)))))) "type mismatch")
;; @case struct-pack-exact C1 same packed width and mutability match
(module (type $p (sub (struct (field i8 (mut i16))))) (type (sub $p (struct (field i8 (mut i16))))))
;; @case struct-pack-width C1 packed widths differ even if both unpack to i32
(assert_invalid (module (type $p (sub (struct (field i8)))) (type (sub $p (struct (field i16))))) "type mismatch")
;; @case struct-pack-val C1 packed storage not interchangeable with unpacked i32
(assert_invalid (module (type $p (sub (struct (field i8)))) (type (sub $p (struct (field i32))))) "type mismatch")
;; @case array-depth C1 immutable arrays covariant in storage
(module (type $p (sub (array eqref))) (type (sub $p (array i31ref))))
;; @case array-depth-reverse C1 immutable array cannot widen parent storage
(assert_invalid (module (type $p (sub (array i31ref))) (type (sub $p (array eqref)))) "type mismatch")
;; @case array-mutable-exact C1 invariant mutable element type matches itself
(module (type $p (sub (array (mut eqref)))) (type (sub $p (array (mut eqref)))))
;; @case array-mutable-narrow C1 mutable arrays are not covariant
(assert_invalid (module (type $p (sub (array (mut eqref)))) (type (sub $p (array (mut i31ref))))) "type mismatch")
;; @case array-mutable-wide C1 mutable arrays are not contravariant
(assert_invalid (module (type $p (sub (array (mut i31ref)))) (type (sub $p (array (mut eqref))))) "type mismatch")
;; @case array-mutability C1 mutable and immutable elements differ
(assert_invalid (module (type $p (sub (array i32))) (type (sub $p (array (mut i32))))) "type mismatch")
;; @case array-pack C1 array packed storage needs exact width
(assert_invalid (module (type $p (sub (array i16))) (type (sub $p (array i8)))) "type mismatch")
;; @case func-variance C1 function parameters contravary, results covary, equal lengths
(module
  (type $p (sub (func (param i32 i31ref) (result eqref i64))))
  (type (sub $p (func (param i32 eqref) (result i31ref i64)))))
;; @case func-param-covariance C1 parameters may not narrow
(assert_invalid (module (type $p (sub (func (param eqref)))) (type (sub $p (func (param i31ref))))) "type mismatch")
;; @case func-result-contravariance C1 results may not widen
(assert_invalid (module (type $p (sub (func (result i31ref)))) (type (sub $p (func (result eqref))))) "type mismatch")
;; @case func-param-arity C1 parameters cannot be dropped
(assert_invalid (module (type $p (sub (func (param i32 eqref)))) (type (sub $p (func (param i32))))) "type mismatch")
;; @case func-result-arity C1 results cannot be added
(assert_invalid (module (type $p (sub (func (result i32)))) (type (sub $p (func (result i32 i64))))) "type mismatch")
;; @case func-param-order C1 two parameters compare in operand order
(assert_invalid (module (type $p (sub (func (param i32 i64)))) (type (sub $p (func (param i64 i32))))) "type mismatch")
;; @case different-kind C1 structurally similar storage cannot cross kind
(assert_invalid (module (type $p (sub (struct (field i32)))) (type (sub $p (array i32)))) "type mismatch")
;; @case func-not-empty-struct C1 empty struct cannot be used as a function-kind super
(assert_invalid (module (type $p (sub (struct))) (type (sub $p (func)))) "type mismatch")
;; @case super-final-explicit C1 even structurally identical explicit-final parent is sealed
(assert_invalid (module (type $p (sub final (array i32))) (type (sub $p (array i32)))) "type mismatch")
;; @case super-final-bare C1 bare type spelling is final too
(assert_invalid (module (type $p (struct)) (type (sub $p (struct)))) "type mismatch")
;; @case super-sibling-two C1 binary keeps two declared supers, validation rejects count > 1
(assert_invalid (module (type $p (sub (struct))) (type $q (sub (struct (field i32)))) (type (sub $p $q (struct (field i32))))) "type mismatch")
;; @case super-self C1 strictly earlier excludes self
(assert_invalid (module (rec (type $s (sub $s (array i32))))) "type mismatch")
;; @case super-forward-same-rec C1 sibling in scope still cannot be a forward super
(assert_invalid (module (rec (type (sub $p (array i32))) (type $p (sub (array i32))))) "type mismatch")
;; @case super-forward-other-rec C1 later group cannot supply a parent
(assert_invalid (module (type (sub $p (struct))) (type $p (sub (struct)))) "type mismatch")
;; @case super-index-out C1 out-of-range typeidx has no fallback
(assert_invalid (module (type $p (sub (struct))) (type (sub 4294967295 (struct)))) "type mismatch")
;; @case rec-provisional C1 covariant recursive field requires its own declared edge
(module
  (rec (type $p (sub (struct (field (ref null $p)))))
       (type $c (sub final $p (struct (field (ref null $c))))))
  (func (param (ref $c)) (result (ref $p)) local.get 0))
;; @case rec-provisional-array C1 variance uses the same provisional graph in arrays
(module
  (rec (type $p (sub (array (ref null $p))))
       (type (sub final $p (array (ref null $c))))
       (type $c (sub final $p (array (ref null $p))))))
;; @case rec-provisional-mutable C1 reverse raw nominal edge still absent for mutable fields
(assert_invalid
  (module (rec (type $p (sub (struct (field (mut (ref null $p))))))
               (type $c (sub final $p (struct (field (mut (ref null $c))))))))
  "type mismatch")
;; @case rec-forward-layout C1 later reference in a composite is legal within its group
(module (rec (type $s (struct (field (ref null $a)))) (type $a (array (ref null $s)))))
;; @case rec-no-forward-layout C1 that later reference is not in scope in a different group
(assert_invalid (module (type $s (struct (field (ref null $a)))) (type $a (array (ref null $s)))) "type mismatch")
;; @case rec-empty C1 empty rec group occupies no flattened index
(module (rec) (type (struct)) (func (param (ref 0)) (result structref) local.get 0))
;; @case rec-canonical C1 group closes equally at distinct offsets (including fields)
(module
  (rec (type $s (struct (field (ref null $a)))) (type $a (array (ref null $s))))
  (type (func))
  (rec (type $u (struct (field (ref null $v)))) (type $v (array (ref null $u))))
  (func (param (ref $s)) (result (ref $u)) local.get 0))
;; @case rec-projection C1 distinct projections of equal-shaped members are not equal
(assert_invalid
  (module (rec (type $s (struct)) (type $t (struct)))
    (func (param (ref $s)) (result (ref $t)) local.get 0)) "type mismatch")
;; @case rec-group-context C1 group members and mutabilities contribute to identity
(assert_invalid
  (module
    (rec (type $s (struct)) (type (array i32)))
    (rec (type $t (struct)) (type (array (mut i32))))
    (func (param (ref $s)) (result (ref $t)) local.get 0)) "type mismatch")
;; @case bare-explicit-final C1 two final spellings roll to equal types
(module (type $s (struct)) (type $t (sub final (struct))) (func (param (ref $s)) (result (ref $t)) local.get 0))
;; @case no-structural-edge C1 equal expansion without a nominal relation does not entail subtyping
(assert_invalid
  (module (type $p (sub (struct (field i32))) ) (type $s (struct (field i32)))
    (func (param (ref $s)) (result (ref $p)) local.get 0)) "type mismatch")
