;; @case bulk-module B5 state survives traps and can be read again
(module
  (type $a (array (mut i16)))
  (type $r (array (mut eqref)))
  (global $a0 (ref $a) (array.new_fixed $a 4 (i32.const 1) (i32.const 2) (i32.const 3) (i32.const 4)))
  (global $wide (ref $a) (array.new $a (i32.const 73) (i32.const 6)))
  (global $r0 (ref $r) (array.new $r (ref.i31 (i32.const 1)) (i32.const 4)))
  (data $d "\ff\12\80\ff\05")
  (elem $e (ref i31) (ref.i31 (i32.const 5)) (ref.i31 (i32.const 7)) (ref.i31 (i32.const 9)))
  (func (export "numbers") (result i32 i32 i32 i32)
    global.get $a0 i32.const 0 array.get_u $a
    global.get $a0 i32.const 1 array.get_u $a
    global.get $a0 i32.const 2 array.get_u $a
    global.get $a0 i32.const 3 array.get_u $a)
  (func $ref-int (param i32) (result i32)
    global.get $r0 local.get 0 array.get $r ref.cast (ref i31) i31.get_u)
  (func (export "refs") (result i32 i32 i32 i32)
    i32.const 0 call $ref-int i32.const 1 call $ref-int
    i32.const 2 call $ref-int i32.const 3 call $ref-int)
  (func (export "fill") (param i32 i32 i32)
    global.get $a0 local.get 0 local.get 1 local.get 2 array.fill $a)
  (func (export "fill-null")
    ref.null $a i32.const 0 i32.const 5 i32.const 0 array.fill $a)
  (func (export "copy") (param i32 i32 i32)
    global.get $a0 local.get 0 global.get $a0 local.get 1 local.get 2 array.copy $a $a)
  (func (export "copy-wide") (param i32 i32 i32)
    global.get $a0 local.get 0 global.get $wide local.get 1 local.get 2 array.copy $a $a)
  (func (export "copy-null-dst")
    ref.null $a i32.const 0 global.get $a0 i32.const 0 i32.const 0 array.copy $a $a)
  (func (export "copy-null-src")
    global.get $a0 i32.const 0 ref.null $a i32.const 0 i32.const 0 array.copy $a $a)
  (func (export "init-data") (param i32 i32 i32)
    global.get $a0 local.get 0 local.get 1 local.get 2 array.init_data $a $d)
  (func (export "init-data-null")
    ref.null $a i32.const 0 i32.const 0 i32.const 0 array.init_data $a $d)
  (func (export "drop-data") data.drop $d)
  (func (export "init-elem") (param i32 i32 i32)
    global.get $r0 local.get 0 local.get 1 local.get 2 array.init_elem $r $e)
  (func (export "init-elem-null")
    ref.null $r i32.const 0 i32.const 0 i32.const 0 array.init_elem $r $e)
  (func (export "drop-elem") elem.drop $e))

;; @case fill-packed B5 interior fill truncates value while retaining endpoints
(assert_return (invoke "fill" (i32.const 1) (i32.const 0x12ffff) (i32.const 2)))
;; @case fill-state B5 exact update of both cells and no other
(assert_return (invoke "numbers") (i32.const 1) (i32.const 65535) (i32.const 65535) (i32.const 4))
;; @case fill-oob B5 first cell fits, complete range does not
(assert_trap (invoke "fill" (i32.const 3) (i32.const 97) (i32.const 2)) "out of bounds array access")
;; @case fill-atomic B5 failed fill retained every old cell
(assert_return (invoke "numbers") (i32.const 1) (i32.const 65535) (i32.const 65535) (i32.const 4))
;; @case fill-empty-edge B5 zero cells at length succeeds
(assert_return (invoke "fill" (i32.const 4) (i32.const 83) (i32.const 0)))
;; @case fill-empty-oob B5 zero cells past length still traps
(assert_trap (invoke "fill" (i32.const 5) (i32.const 83) (i32.const 0)) "out of bounds array access")
;; @case fill-unsigned B5 offset plus count must not wrap through zero
(assert_trap (invoke "fill" (i32.const -1) (i32.const 83) (i32.const 1)) "out of bounds array access")
;; @case fill-null-zero B5 null traps even when zero count
(assert_trap (invoke "fill-null") "null array reference")

;; @case copy-valid-packed B5 packed copy with high bit set preserves its bits
(assert_return (invoke "copy" (i32.const 0) (i32.const 1) (i32.const 2)))
;; @case copy-state B5 mutation and both untouched cells
(assert_return (invoke "numbers") (i32.const 65535) (i32.const 65535) (i32.const 65535) (i32.const 4))
;; @case copy-oob-src B5 first source cell fits; full source range fails
(assert_trap (invoke "copy" (i32.const 1) (i32.const 3) (i32.const 2)) "out of bounds array access")
;; @case copy-atomic-src B5 rejected source range must not write fitting prefix
(assert_return (invoke "numbers") (i32.const 65535) (i32.const 65535) (i32.const 65535) (i32.const 4))
;; @case copy-oob-dst B5 longer separate source fits; first destination fits; full destination does not
(assert_trap (invoke "copy-wide" (i32.const 3) (i32.const 3) (i32.const 2)) "out of bounds array access")
;; @case copy-atomic-dst B5 independently observable prefix still unchanged
(assert_return (invoke "numbers") (i32.const 65535) (i32.const 65535) (i32.const 65535) (i32.const 4))
;; @case copy-empty-edge B5 zero at both lengths
(assert_return (invoke "copy-wide" (i32.const 4) (i32.const 6) (i32.const 0)))
;; @case copy-empty-oob B5 zero at length+1 on source
(assert_trap (invoke "copy-wide" (i32.const 4) (i32.const 7) (i32.const 0)) "out of bounds array access")
;; @case copy-unsigned B5 unsigned length -1 cannot be a no-op
(assert_trap (invoke "copy" (i32.const 1) (i32.const 1) (i32.const -1)) "out of bounds array access")
;; @case copy-null-dst-zero B5 null destination before zero
(assert_trap (invoke "copy-null-dst") "null array reference")
;; @case copy-null-src-zero B5 null source before zero
(assert_trap (invoke "copy-null-src") "null array reference")

;; @case init-data-unaligned B5 offset in bytes, width two, count in fields
(assert_return (invoke "init-data" (i32.const 1) (i32.const 1) (i32.const 2)))
;; @case init-data-state B5 two unaligned little-endian loads in order
(assert_return (invoke "numbers") (i32.const 65535) (i32.const 32786) (i32.const 1535) (i32.const 4))
;; @case init-data-oob-src B5 first width fits; full source span exceeds byte count
(assert_trap (invoke "init-data" (i32.const 0) (i32.const 3) (i32.const 2)) "out of bounds memory access")
;; @case init-data-atomic-src B5 failed span leaves first destination cell intact
(assert_return (invoke "numbers") (i32.const 65535) (i32.const 32786) (i32.const 1535) (i32.const 4))
;; @case init-data-oob-dst B5 first destination fits; full range fails
(assert_trap (invoke "init-data" (i32.const 3) (i32.const 0) (i32.const 2)) "out of bounds array access")
;; @case init-data-atomic-dst B5 never writes fitting destination prefix
(assert_return (invoke "numbers") (i32.const 65535) (i32.const 32786) (i32.const 1535) (i32.const 4))
;; @case init-data-empty-edge B5 byte and field endpoints with zero count are valid
(assert_return (invoke "init-data" (i32.const 4) (i32.const 5) (i32.const 0)))
;; @case init-data-empty-oob B5 byte endpoint plus one is invalid even for zero
(assert_trap (invoke "init-data" (i32.const 4) (i32.const 6) (i32.const 0)) "out of bounds memory access")
;; @case init-data-unsigned B5 adding width to unsigned maximum must not wrap
(assert_trap (invoke "init-data" (i32.const 0) (i32.const -1) (i32.const 1)) "out of bounds memory access")
;; @case init-data-null-zero B5 null before zero count
(assert_trap (invoke "init-data-null") "null array reference")
;; @case init-data-drop B5 explicit passive data drop succeeds
(assert_return (invoke "drop-data"))
;; @case init-data-dropped-empty B5 empty dropped source still accepts offset zero/count zero
(assert_return (invoke "init-data" (i32.const 4) (i32.const 0) (i32.const 0)))
;; @case init-data-dropped-nonempty B5 dropped source now traps, even on a previously good range
(assert_trap (invoke "init-data" (i32.const 1) (i32.const 0) (i32.const 1)) "out of bounds memory access")

;; @case init-elem-covariant B5 (ref i31) segment values initialize eqref array
(assert_return (invoke "init-elem" (i32.const 1) (i32.const 1) (i32.const 2)))
;; @case init-elem-state B5 source offset counts elements; both neighbors unchanged
(assert_return (invoke "refs") (i32.const 1) (i32.const 7) (i32.const 9) (i32.const 1))
;; @case init-elem-oob-src B5 first source fits; full range fails
(assert_trap (invoke "init-elem" (i32.const 0) (i32.const 2) (i32.const 2)) "out of bounds table access")
;; @case init-elem-atomic-src B5 no prefix write on rejected source bounds
(assert_return (invoke "refs") (i32.const 1) (i32.const 7) (i32.const 9) (i32.const 1))
;; @case init-elem-oob-dst B5 first destination fits; full range fails
(assert_trap (invoke "init-elem" (i32.const 3) (i32.const 0) (i32.const 2)) "out of bounds array access")
;; @case init-elem-atomic-dst B5 no prefix write on rejected destination bounds
(assert_return (invoke "refs") (i32.const 1) (i32.const 7) (i32.const 9) (i32.const 1))
;; @case init-elem-empty-edge B5 zero at both endpoints succeeds
(assert_return (invoke "init-elem" (i32.const 4) (i32.const 3) (i32.const 0)))
;; @case init-elem-empty-oob B5 zero one past source length fails
(assert_trap (invoke "init-elem" (i32.const 4) (i32.const 4) (i32.const 0)) "out of bounds table access")
;; @case init-elem-unsigned B5 max source index plus one cannot wrap
(assert_trap (invoke "init-elem" (i32.const 0) (i32.const -1) (i32.const 1)) "out of bounds table access")
;; @case init-elem-null-zero B5 null before count zero
(assert_trap (invoke "init-elem-null") "null array reference")
;; @case init-elem-drop B5 explicit passive element drop succeeds
(assert_return (invoke "drop-elem"))
;; @case init-elem-dropped-empty B5 empty dropped source accepts offset zero/count zero
(assert_return (invoke "init-elem" (i32.const 4) (i32.const 0) (i32.const 0)))
;; @case init-elem-dropped-nonempty B5 dropped source still has a type but no values
(assert_trap (invoke "init-elem" (i32.const 1) (i32.const 0) (i32.const 1)) "out of bounds table access")
