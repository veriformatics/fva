;; @case calls-module B8 actual function subtype chain with distinct signatures; independent final sibling
(module
  (type $p (sub (func (param (ref i31)) (result eqref))))
  (type $m (sub $p (func (param eqref) (result i31ref))))
  (type $s (sub final $m (func (param anyref) (result (ref i31)))))
  (type $sib (func (param anyref) (result (ref i31))))
  (func $leaf (type $s) (param anyref) (result (ref i31))
    local.get 0 ref.cast (ref i31) i31.get_u i32.const 23 i32.add ref.i31)
  (func $sibling (type $sib) (param anyref) (result (ref i31)) i32.const 59 ref.i31)
  (func $parent (type $p) (param (ref i31)) (result eqref) local.get 0)
  (table $t 4 funcref)
  (elem (i32.const 0) func $leaf $sibling $parent)
  (func (export "indirect") (param i32) (result i32)
    i32.const 7 ref.i31 local.get 0 call_indirect $t (type $p) ref.cast (ref i31) i31.get_u)
  (func (export "indirect-leaf") (param i32) (result i32)
    i32.const 13 ref.i31 local.get 0 call_indirect $t (type $s) i31.get_u)
  (func $tail (param i32) (result eqref)
    i32.const 41 ref.i31 local.get 0 return_call_indirect $t (type $p) unreachable)
  (func (export "tail-indirect") (param i32) (result i32)
    local.get 0 call $tail ref.cast (ref i31) i31.get_u)
  (func (export "typed") (param i32) (result i32)
    local.get 0 ref.i31 ref.func $leaf call_ref $p ref.cast (ref i31) i31.get_u)
  (func (export "typed-null") (result eqref)
    i32.const 3 ref.i31 ref.null nofunc call_ref $p)
  (func $tail-ref (param i32) (result eqref)
    local.get 0 ref.i31 ref.func $leaf return_call_ref $p unreachable)
  (func (export "tail-typed") (param i32) (result i32)
    local.get 0 call $tail-ref ref.cast (ref i31) i31.get_u))

;; @case call-indirect-subtype B8 indirect call accepts a strict two-edge subtype
(assert_return (invoke "indirect" (i32.const 0)) (i32.const 30))
;; @case call-indirect-equal B8 exact parent also accepted
(assert_return (invoke "indirect" (i32.const 2)) (i32.const 7))
;; @case call-indirect-sibling B8 equal function expansion without a declared edge is not equal identity
(assert_trap (invoke "indirect-leaf" (i32.const 1)) "indirect call type mismatch")
;; @case call-indirect-reversed B8 supertype at child call site traps
(assert_trap (invoke "indirect-leaf" (i32.const 2)) "indirect call type mismatch")
;; @case call-indirect-null B8 uninitialized table entry traps
(assert_trap (invoke "indirect" (i32.const 3)) "uninitialized element")
;; @case call-indirect-oob B8 index at table size traps
(assert_trap (invoke "indirect" (i32.const 4)) "out of bounds table access")
;; @case call-tail-indirect-subtype B8 tail indirect call preserves compatible result
(assert_return (invoke "tail-indirect" (i32.const 0)) (i32.const 64))
;; @case call-tail-indirect-sibling B8 tail indirect call also checks nominal subtype
(assert_trap (invoke "tail-indirect" (i32.const 1)) "indirect call type mismatch")
;; @case call-tail-indirect-null B8 null indirect tail target traps
(assert_trap (invoke "tail-indirect" (i32.const 3)) "uninitialized element")
;; @case call-typed-subtype B8 call_ref runs actual function signature
(assert_return (invoke "typed" (i32.const 17)) (i32.const 40))
;; @case call-typed-null B8 null proper bottom target traps
(assert_trap (invoke "typed-null") "null function reference")
;; @case call-tail-typed B8 actual typed tail call returns to the caller of its frame
(assert_return (invoke "tail-typed" (i32.const 31)) (i32.const 54))
