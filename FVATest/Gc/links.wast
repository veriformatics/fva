;; @case link-provider B9,C6 canonical type graph plus externs with distinct variance/limits
(module $provider
  (type (struct)) ;; importing modules put equivalent types at other indices
  (type $p (sub (func (param (ref i31)) (result eqref))))
  (type $s (sub final $p (func (param anyref) (result (ref i31)))))
  (type $sib (func (param anyref) (result (ref i31))))
  (type $tp (sub (func (param i32))))
  (type $ts (sub final $tp (func (param i32))))
  (func (export "sub") (type $s) (param anyref) (result (ref i31))
    local.get 0 ref.cast (ref i31) i31.get_u i32.const 31 i32.add ref.i31)
  (func (export "parent") (type $p) (param (ref i31)) (result eqref) local.get 0)
  (func (export "sibling") (type $sib) (param anyref) (result (ref i31)) i32.const 97 ref.i31)
  (tag (export "tag-parent") (type $tp))
  (tag (export "tag-sub") (type $ts))
  (global (export "narrow") (ref i31) (ref.i31 (i32.const 13)))
  (global (export "wide") eqref (ref.i31 (i32.const 17)))
  (global (export "mutable") (mut i31ref) (ref.i31 (i32.const 19)))
  (table (export "table") 3 4 i31ref)
  (memory (export "memory") 2 3)
  (func (export "grow") (result i32) i32.const 1 memory.grow))
;; @case link-register B9,C6 register the provider's declared exports
(register "provider" $provider)

;; @case link-fn-forward B9,C6 actual subtype offered at a parent import
(module $consumer
  (type $p (sub (func (param (ref i31)) (result eqref))))
  (import "provider" "sub" (func $f (type $p)))
  (func (export "call") (result i32)
    i32.const 37 ref.i31 call $f ref.cast (ref i31) i31.get_u))
;; @case link-fn-call B9,C6 imported actual function executes with compatible signature
(assert_return (invoke $consumer "call") (i32.const 68))
;; @case link-fn-reversed B9,C6 actual parent cannot satisfy its subtype
(assert_unlinkable
  (module
    (type $p (sub (func (param (ref i31)) (result eqref))))
    (type $s (sub final $p (func (param anyref) (result (ref i31)))))
    (import "provider" "parent" (func (type $s))))
  "incompatible import type")
;; @case link-fn-sibling B9,C6 erased signature would admit an unrelated final sibling
(assert_unlinkable
  (module
    (type $p (sub (func (param (ref i31)) (result eqref))))
    (type $s (sub final $p (func (param anyref) (result (ref i31)))))
    (import "provider" "sibling" (func (type $s))))
  "incompatible import type")
;; @case link-tag-exact B9,C6 tag can match exact rolled type at a different offset
(module
  (type $tp (sub (func (param i32))))
  (type $ts (sub final $tp (func (param i32))))
  (import "provider" "tag-sub" (tag (type $ts))))
;; @case link-tag-not-covariant B9,C6 child tag at a parent import must fail
(assert_unlinkable
  (module
    (type $tp (sub (func (param i32))))
    (import "provider" "tag-sub" (tag (type $tp))))
  "incompatible import type")
;; @case link-tag-not-contravariant B9,C6 parent tag at a child import must fail
(assert_unlinkable
  (module
    (type $tp (sub (func (param i32))))
    (type $ts (sub final $tp (func (param i32))))
    (import "provider" "tag-parent" (tag (type $ts))))
  "incompatible import type")
;; @case link-global-covariant B9,C6 immutable actual may be narrower than its import
(module (import "provider" "narrow" (global eqref)))
;; @case link-global-reversed B9,C6 match declared type, not the current narrow value
(assert_unlinkable (module (import "provider" "wide" (global (ref i31)))) "incompatible import type")
;; @case link-global-mut-exact B9,C6 mutable invariant positive control
(module (import "provider" "mutable" (global (mut i31ref))))
;; @case link-global-mut-widen B9,C6 mutable element covariance is insufficient
(assert_unlinkable (module (import "provider" "mutable" (global (mut eqref)))) "incompatible import type")
;; @case link-global-mut-narrow B9,C6 mutable element contravariance is insufficient
(assert_unlinkable (module (import "provider" "mutable" (global (mut (ref i31))))) "incompatible import type")
;; @case link-global-mutability B9,C6 same reference type, different mutability
(assert_unlinkable (module (import "provider" "mutable" (global i31ref))) "incompatible import type")
;; @case link-table-limits B9,C6 equal element type; limits compare instead of equate
(module (import "provider" "table" (table 2 5 i31ref)))
;; @case link-table-widen B9,C6 known min/max fit but element covariance does not suffice
(assert_unlinkable (module (import "provider" "table" (table 2 5 eqref))) "incompatible import type")
;; @case link-table-narrow B9,C6 known min/max fit but element contravariance does not suffice
(assert_unlinkable (module (import "provider" "table" (table 2 5 nullref))) "incompatible import type")
;; @case link-table-min B9,C6 strict minimum too large
(assert_unlinkable (module (import "provider" "table" (table 4 5 i31ref))) "incompatible import type")
;; @case link-table-max B9,C6 bounded import cannot accept larger maximum
(assert_unlinkable (module (import "provider" "table" (table 2 3 i31ref))) "incompatible import type")
;; @case link-memory-limits B9,C6 ordinary memory limits subtype holds
(module (import "provider" "memory" (memory 1 4)))
;; @case link-memory-min B9,C6 memory minimum failure independent of GC
(assert_unlinkable (module (import "provider" "memory" (memory 3 4))) "incompatible import type")
;; @case link-memory-max B9,C6 memory maximum failure independent of GC
(assert_unlinkable (module (import "provider" "memory" (memory 1 2))) "incompatible import type")
;; @case link-wrong-kind B9,C6 expected table but found an exported global
(assert_unlinkable (module (import "provider" "narrow" (table 0 i31ref))) "incompatible import type")
;; @case link-memory-grow B9,C6 the successful grow changes the current size
(assert_return (invoke $provider "grow") (i32.const 2))
;; @case link-memory-current-min B9,C6 the prior too-large minimum now links at current size
(module (import "provider" "memory" (memory 3 4)))
