;; @case init-origin B10 import an immutable reference allocated during preparation
(module $origin
  (type $s (struct (field (mut i32))))
  (global (export "g") (ref $s) (struct.new $s (i32.const 7)))
  (func (export "read") (result i32) global.get 0 struct.get $s 0))
;; @case init-register B10 prepare the second module with a live imported alias
(register "origin" $origin)
;; @case init-consumer B10 earlier globals, explicit table initializer, elements, memory and start
(module $consumer
  (type $s (struct (field (mut i32))))
  (type $a (array (ref $s)))
  (import "origin" "g" (global $import (ref $s)))
  (global $own (ref $s) (struct.new $s (i32.const 11)))
  (global $alias (ref $s) (global.get $own))
  (global $separate (ref $s) (struct.new $s (i32.const 11)))
  (global $status (mut i32) (i32.const 0))
  (table $t 2 (ref $s) (struct.new $s (i32.const 13)))
  (table $imported 1 (ref $s) (global.get $import))
  (table $active 1 structref)
  (table 0 (ref $s) (struct.new $s (i32.const 17)))
  (memory 1)
  (elem $pass (ref $s) (global.get $alias) (struct.new $s (i32.const 19)))
  (elem (table $active) (i32.const 0) structref (global.get $separate))
  (data (i32.const 0) "\2b")
  (func $start
    i32.const 0 table.get $t i32.const 23 struct.set $s 0
    i32.const 0 table.get $imported i32.const 29 struct.set $s 0
    i32.const 0 table.get $active ref.cast (ref $s) struct.get $s 0
    i32.const 0 i32.load8_u i32.add global.set $status)
  (start $start)
  (func (export "observe") (result i32 i32 i32 i32 i32 i32 i32)
    (local $arr (ref $a))
    i32.const 0 i32.const 2 array.new_elem $a $pass local.set $arr
    global.get $own global.get $alias ref.eq
    global.get $own global.get $separate ref.eq
    i32.const 1 table.get $t struct.get $s 0
    i32.const 0 table.get $imported struct.get $s 0
    local.get $arr i32.const 0 array.get $a global.get $own ref.eq
    local.get $arr i32.const 1 array.get $a struct.get $s 0
    global.get $status))
;; @case init-alias-order B10 exact cross-phase observations and passive element values after start
(assert_return (invoke $consumer "observe") (i32.const 1) (i32.const 0) (i32.const 23) (i32.const 29) (i32.const 1) (i32.const 19) (i32.const 54))
;; @case init-import-alias B10 table initializer retains original module's object, not a copy
(assert_return (invoke $origin "read") (i32.const 29))
