;; c29/drop-order.wast; retain the table entry even though instantiation traps.
;; @case drop-holder B10,B11 c29: keep a function address across the failed instantiation
(module $holder
  (type $sig (func (result i32)))
  (table (export "t") 1 funcref)
  (func (export "probe") (result i32)
    i32.const 0 call_indirect (type $sig)))
;; @case drop-register B10,B11 expose the shared table
(register "holder" $holder)
;; @case drop-instantiate B10,B11 later out-of-range segment traps after the earlier drop
(assert_trap
  (module
    (import "holder" "t" (table 1 funcref))
    (memory 1)
    (func $read (result i32)
      i32.const 0 i32.const 0 i32.const 1 memory.init $early
      i32.const 9)
    (elem (i32.const 0) $read)
    (data $early (i32.const 0) "a")
    (data (i32.const 65536) "b"))
  "out of bounds memory access")
;; @case drop-earlier B10,B11 deferring drops would return 9 instead of a dropped-source trap
(assert_trap (invoke $holder "probe") "out of bounds memory access")

;; @case drop-declared-instantiate B10 earlier declarative drop exists even if later active elem traps
(assert_trap
  (module
    (type $r (array funcref))
    (import "holder" "t" (table 1 funcref))
    (func $read (result i32)
      i32.const 0 i32.const 1 array.new_elem $r $early drop
      i32.const 9)
    (elem (i32.const 0) func $read)
    (elem $early declare func $read)
    (elem (i32.const 1) func $read))
  "out of bounds table access")
;; @case drop-declared-earlier B10 an earlier declarative drop cannot be batched after the failure
(assert_trap (invoke $holder "probe") "out of bounds table access")
