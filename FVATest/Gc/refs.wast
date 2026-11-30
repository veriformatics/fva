;; @case refs-module B1,B2 scalar, identity, host-token and wrapper probes
(module
  (type $node (struct (field (mut eqref))))
  (type $array (array i32))
  (func (export "identity") (result i32 i32 i32 i32 i32 i32)
    (local $a (ref $node)) (local $b (ref $node))
    struct.new_default $node local.set $a
    struct.new_default $node local.set $b
    local.get $a local.get $a struct.set $node 0
    local.get $b local.get $b struct.set $node 0
    ;; First struct and first array still have different tagged identities.
    local.get $a array.new_fixed $array 0 ref.eq
    local.get $a local.get $a struct.get $node 0 ref.eq
    local.get $a local.get $b ref.eq
    ref.null $node ref.null $array ref.eq
    ref.null none local.get $a ref.eq
    i32.const 17 ref.i31 i32.const 18 ref.i31 ref.eq)
  (func (export "null-s") (result i32) ref.null none i31.get_s)
  (func (export "null-u") (result i32) ref.null i31 i31.get_u)
  (func (export "internalize") (param externref) (result anyref)
    local.get 0 any.convert_extern)
  (func (export "externalize") (param (ref any)) (result (ref extern))
    local.get 0 extern.convert_any)
  (func (export "host-kind") (param (ref any)) (result i32 i32)
    local.get 0 ref.test (ref any)
    local.get 0 ref.test (ref eq))
  (func (export "roundtrip-null") (result anyref externref)
    ref.null none extern.convert_any any.convert_extern
    ref.null noextern any.convert_extern extern.convert_any)
  (func (export "roundtrip-i31") (result (ref i31) i32)
    i32.const -1 ref.i31 extern.convert_any any.convert_extern ref.cast (ref i31)
    i32.const 0x40000005 ref.i31 extern.convert_any any.convert_extern
    ref.cast (ref i31) i31.get_s)
  (func (export "roundtrip-struct") (result (ref $node) i32)
    (local $a (ref $node))
    struct.new_default $node local.tee $a extern.convert_any any.convert_extern
    ref.cast (ref $node)
    local.get $a extern.convert_any any.convert_extern ref.cast (ref eq)
    local.get $a ref.eq)
  (func (export "roundtrip-array") (result (ref $array) i32)
    (local $a (ref $array))
    i32.const 19 i32.const 2 array.new $array local.tee $a
    extern.convert_any any.convert_extern ref.cast (ref $array)
    local.get $a extern.convert_any any.convert_extern ref.cast (ref eq)
    local.get $a ref.eq))

;; @case reference-identity B1 tags differ, cycle aliases equal, distinct cycles unequal, one null
(assert_return (invoke "identity") (i32.const 0) (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 0) (i32.const 0))
;; @case i31-null-s B1 signed get on proper bottom null traps
(assert_trap (invoke "null-s") "null i31 reference")
;; @case i31-null-u B1 unsigned get on nullable i31 null traps
(assert_trap (invoke "null-u") "null i31 reference")
;; @case host-in-0 B2 exact interned token zero
(assert_return (invoke "internalize" (ref.extern 0)) (ref.host 0))
;; @case host-in-23 B2 nonzero token identity retained
(assert_return (invoke "internalize" (ref.extern 23)) (ref.host 23))
;; @case host-out-3 B2 exact host token argument and extern result
(assert_return (invoke "externalize" (ref.host 3)) (ref.extern 3))
;; @case host-out-19 B2 distinct external id, not hardcoded token
(assert_return (invoke "externalize" (ref.host 19)) (ref.extern 19))
;; @case host-is-not-eq B2 host token is non-null any but not eq
(assert_return (invoke "host-kind" (ref.host 3)) (i32.const 1) (i32.const 0))
;; @case conversion-null B2 null remains null in both hierarchies
(assert_return (invoke "roundtrip-null") (ref.null any) (ref.null extern))
;; @case conversion-i31 B2 preserves category and signed payload
(assert_return (invoke "roundtrip-i31") (ref.i31) (i32.const -1073741819))
;; @case conversion-struct B2 preserves type and identity of same object
(assert_return (invoke "roundtrip-struct") (ref.struct) (i32.const 1))
;; @case conversion-array B2 preserves type and identity of same object
(assert_return (invoke "roundtrip-array") (ref.array) (i32.const 1))
