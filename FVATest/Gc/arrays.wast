;; @case arrays-module B4 all basic constructors and accessors
(module
  (type $a (array (mut i32)))
  (type $p8 (array (mut i8)))
  (type $p16 (array (mut i16)))
  (type $r (array eqref))
  (global $g (ref $a) (array.new_fixed $a 3 (i32.const 17) (i32.const 29) (i32.const 41)))
  (func (export "new") (result i32 i32 i32)
    (local $a (ref $a))
    i32.const 37 i32.const 3 array.new $a local.tee $a array.len
    local.get $a i32.const 0 array.get $a
    local.get $a i32.const 2 array.get $a)
  (func (export "fixed") (result i32 i32 i32 i32)
    (local $a (ref $a))
    i32.const 31 i32.const 17 i32.const 59 array.new_fixed $a 3 local.tee $a array.len
    local.get $a i32.const 0 array.get $a
    local.get $a i32.const 1 array.get $a
    local.get $a i32.const 2 array.get $a)
  (func (export "empty") (result i32 i32 i32)
    (local $a (ref $a))
    i32.const 99 i32.const 0 array.new $a array.len
    i32.const 0 array.new_default $a array.len
    array.new_fixed $a 0 local.tee $a array.new_fixed $a 0 ref.eq)
  (func (export "defaults") (result i32 i32 i32)
    i32.const 1 array.new_default $r i32.const 0 array.get $r ref.is_null
    i32.const 1 array.new_default $p16 i32.const 0 array.get_u $p16
    i32.const 1 array.new_default $a i32.const 0 array.get $a)
  (func (export "packed") (result i32 i32 i32 i32 i32 i32)
    (local $x (ref $p8)) (local $y (ref $p16))
    i32.const 0xf81 i32.const 1 array.new $p8 local.set $x
    i32.const 0x18001 i32.const 31 array.new_fixed $p16 2 local.set $y
    local.get $x i32.const 0 array.get_s $p8
    local.get $x i32.const 0 array.get_u $p8
    local.get $y i32.const 0 array.get_s $p16
    local.get $y i32.const 0 array.get_u $p16
    local.get $y i32.const 1 i32.const -2 array.set $p16
    local.get $y i32.const 1 array.get_s $p16
    local.get $y i32.const 1 array.get_u $p16)
  (func (export "get") (param i32) (result i32)
    global.get $g local.get 0 array.get $a)
  (func (export "set") (param i32 i32)
    global.get $g local.get 0 local.get 1 array.set $a)
  (func (export "len") (result i32) global.get $g array.len)
  (func (export "empty-get") (result i32)
    array.new_fixed $a 0 i32.const 0 array.get $a)
  (func (export "get-null") (result i32) ref.null $a i32.const 0 array.get $a)
  (func (export "get-s-null") (result i32) ref.null none i32.const 0 array.get_s $p8)
  (func (export "get-u-null") (result i32) ref.null none i32.const 0 array.get_u $p16)
  (func (export "len-null") (result i32) ref.null array array.len)
  (func (export "set-null") ref.null $a i32.const 0 i32.const 7 array.set $a))

;; @case array-new-repeat B4 repeats value through last element
(assert_return (invoke "new") (i32.const 3) (i32.const 37) (i32.const 37))
;; @case array-fixed-order B4 immediate consumes exactly three operands in order
(assert_return (invoke "fixed") (i32.const 3) (i32.const 31) (i32.const 17) (i32.const 59))
;; @case array-empty-fresh B4 zero lengths; distinct empty allocation identities
(assert_return (invoke "empty") (i32.const 0) (i32.const 0) (i32.const 0))
;; @case array-defaults B4 nullable null, packed zero, unpacked zero
(assert_return (invoke "defaults") (i32.const 1) (i32.const 0) (i32.const 0))
;; @case array-packed B4 both packed widths, both extensions, truncating set
(assert_return (invoke "packed") (i32.const -127) (i32.const 129) (i32.const -32767) (i32.const 32769) (i32.const -2) (i32.const 65534))
;; @case array-set-last B4 writes the last slot and returns no values
(assert_return (invoke "set" (i32.const 2) (i32.const 43)))
;; @case array-get-last B4 last slot after set
(assert_return (invoke "get" (i32.const 2)) (i32.const 43))
;; @case array-get-length B4 index exactly length traps
(assert_trap (invoke "get" (i32.const 3)) "out of bounds array access")
;; @case array-get-unsigned B4 i32 -1 is unsigned maximum
(assert_trap (invoke "get" (i32.const -1)) "out of bounds array access")
;; @case array-set-length B4 index exactly length traps
(assert_trap (invoke "set" (i32.const 3) (i32.const 83)) "out of bounds array access")
;; @case array-set-unsigned B4 maximum i32 index traps
(assert_trap (invoke "set" (i32.const -1) (i32.const 89)) "out of bounds array access")
;; @case array-neighbor B4 successful and trapping set leave first element intact
(assert_return (invoke "get" (i32.const 0)) (i32.const 17))
;; @case array-mut-length B4 writes cannot change length
(assert_return (invoke "len") (i32.const 3))
;; @case array-empty-oob B4 empty array index zero traps
(assert_trap (invoke "empty-get") "out of bounds array access")
;; @case array-get-null B4 null unpacked read
(assert_trap (invoke "get-null") "null array reference")
;; @case array-get-s-null B4 null signed read
(assert_trap (invoke "get-s-null") "null array reference")
;; @case array-get-u-null B4 null unsigned read
(assert_trap (invoke "get-u-null") "null array reference")
;; @case array-len-null B4 null length is not zero
(assert_trap (invoke "len-null") "null array reference")
;; @case array-set-null B4 null write
(assert_trap (invoke "set-null") "null array reference")
