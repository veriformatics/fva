;; @case casts-module B7 dynamic identity, closed transitive subtyping, cast-arm nullability
(module
  (type $p (sub (struct (field i32))))
  (type $m (sub $p (struct (field i32 eqref))))
  (type $leaf (sub final $m (struct (field i32 i31ref i64))))
  (type $sib (struct (field i32 i31ref i64)))
  (type $a (array i32))
  (func $value (param i32) (result anyref)
    local.get 0 i32.eqz if ref.null none return end
    local.get 0 i32.const 1 i32.eq if struct.new_default $leaf return end
    local.get 0 i32.const 2 i32.eq if struct.new_default $sib return end
    local.get 0 i32.const 3 i32.eq if i32.const 0 array.new_default $a return end
    local.get 0 i32.const 4 i32.eq if struct.new_default $p return end
    i32.const 23 ref.i31)
  (func (export "tests") (param i32) (result i32 i32 i32 i32 i32 i32 i32)
    (local $v anyref)
    local.get 0 call $value local.set $v
    local.get $v ref.test (ref $p)
    local.get $v ref.test (ref null $p)
    local.get $v ref.test (ref $leaf)
    local.get $v ref.test (ref struct)
    local.get $v ref.test (ref array)
    local.get $v ref.test (ref i31)
    local.get $v ref.test nullref)
  (func (export "cast") (param i32) (result i32)
    (local $v anyref)
    local.get 0 call $value local.tee $v ref.cast (ref $p)
    local.get $v ref.cast (ref eq) ref.eq)
  (func (export "cast-nullable") (param i32) (result i32)
    local.get 0 call $value ref.cast (ref null $p) ref.is_null)
  (func $nonnull (param (ref any)) (result i32) i32.const 17)
  (func (export "branch") (param i32) (result i32 i32)
    (local $v anyref)
    local.get 0 call $value local.set $v
    block $hit (result i32 (ref $p))
      i32.const 71 local.get $v br_on_cast $hit anyref (ref $p)
      ref.is_null i32.const 10 i32.add return
    end
    local.get $v ref.cast (ref eq) ref.eq)
  (func (export "branch-nullable") (param i32) (result i32)
    block $hit (result (ref null $p))
      local.get 0 call $value br_on_cast $hit anyref (ref null $p)
      call $nonnull return
    end
    ref.is_null)
  (func (export "branch-fail") (param i32) (result i32)
    block $miss (result (ref any))
      local.get 0 call $value br_on_cast_fail $miss anyref (ref null $p)
      ref.is_null i32.const 13 i32.add return
    end
    call $nonnull)
  (func (export "branch-fail-nonnull") (param i32) (result i32)
    block $miss (result anyref)
      local.get 0 call $value br_on_cast_fail $miss anyref (ref $p)
      ref.is_null i32.const 29 i32.add return
    end
    ref.is_null))

;; @case tests-null B7 payload-free null matches nullable/bottom, not non-null
(assert_return (invoke "tests" (i32.const 0)) (i32.const 0) (i32.const 1) (i32.const 0) (i32.const 0) (i32.const 0) (i32.const 0) (i32.const 1))
;; @case tests-leaf B7 multi-hop nominal subtype and abstract struct match
(assert_return (invoke "tests" (i32.const 1)) (i32.const 1) (i32.const 1) (i32.const 1) (i32.const 1) (i32.const 0) (i32.const 0) (i32.const 0))
;; @case tests-sibling B7 erased structural signature never suffices
(assert_return (invoke "tests" (i32.const 2)) (i32.const 0) (i32.const 0) (i32.const 0) (i32.const 1) (i32.const 0) (i32.const 0) (i32.const 0))
;; @case tests-array B7 abstract array distinct from abstract struct and proper bottom
(assert_return (invoke "tests" (i32.const 3)) (i32.const 0) (i32.const 0) (i32.const 0) (i32.const 0) (i32.const 1) (i32.const 0) (i32.const 0))
;; @case tests-parent B7 nominal direction, a parent is not its child
(assert_return (invoke "tests" (i32.const 4)) (i32.const 1) (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 0) (i32.const 0) (i32.const 0))
;; @case tests-i31 B7 scalar category, not an aggregate
(assert_return (invoke "tests" (i32.const 5)) (i32.const 0) (i32.const 0) (i32.const 0) (i32.const 0) (i32.const 0) (i32.const 1) (i32.const 0))
;; @case cast-id B7 subtype cast retains reference identity
(assert_return (invoke "cast" (i32.const 1)) (i32.const 1))
;; @case cast-null-fail B7 non-null target traps on null
(assert_trap (invoke "cast" (i32.const 0)) "cast failure")
;; @case cast-sibling-fail B7 different final type traps despite equal expansion
(assert_trap (invoke "cast" (i32.const 2)) "cast failure")
;; @case cast-nullable-null B7 nullable target accepts the null
(assert_return (invoke "cast-nullable" (i32.const 0)) (i32.const 1))
;; @case cast-nullable-array B7 nullable target still rejects wrong non-null kind
(assert_trap (invoke "cast-nullable" (i32.const 3)) "cast failure")
;; @case branch-yes B7 retain prefix and the branched reference
(assert_return (invoke "branch" (i32.const 1)) (i32.const 71) (i32.const 1))
;; @case branch-no-null B7 null falls through with original prefix and reference
(assert_return (invoke "branch" (i32.const 0)) (i32.const 71) (i32.const 11))
;; @case branch-no-sibling B7 non-null sibling falls through without a trap
(assert_return (invoke "branch" (i32.const 2)) (i32.const 71) (i32.const 10))
;; @case branch-null-hit B7 null branches with a nullable target
(assert_return (invoke "branch-nullable" (i32.const 0)) (i32.const 1))
;; @case branch-null-miss B7 nullable target narrows failed arm to non-null
(assert_return (invoke "branch-nullable" (i32.const 3)) (i32.const 17))
;; @case fail-null-hit B7 branch-on-fail falls through with matching null
(assert_return (invoke "branch-fail" (i32.const 0)) (i32.const 14))
;; @case fail-leaf-hit B7 strict descendant also falls through
(assert_return (invoke "branch-fail" (i32.const 1)) (i32.const 13))
;; @case fail-array-miss B7 wrong reference branches, still non-null
(assert_return (invoke "branch-fail" (i32.const 3)) (i32.const 17))
;; @case fail-nonnull-null B7 null branches if target excludes null
(assert_return (invoke "branch-fail-nonnull" (i32.const 0)) (i32.const 1))
;; @case fail-nonnull-leaf B7 matching cast falls through with non-null result
(assert_return (invoke "branch-fail-nonnull" (i32.const 1)) (i32.const 29))
