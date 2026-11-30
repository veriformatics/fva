;; @case seam-future B11 c29/future-ref.wat: future function nested in new struct and extern wrapper
(module
  (type $f (func)) (type $s (struct (field (ref $f))))
  (global (ref extern) (extern.convert_any (struct.new $s (ref.func $live))))
  (func $live (type $f)))
;; @case seam-future-observe-module B11 same reserved address, reached through the alias at run time
(module
  (type $f (func (result i32))) (type $s (struct (field (ref $f))))
  (global $wrapped (ref extern) (extern.convert_any (struct.new $s (ref.func $live))))
  (func $noise (type $f) (result i32) i32.const 31)
  (func $live (type $f) (result i32) i32.const 47)
  (func (export "future") (result i32)
    global.get $wrapped any.convert_extern ref.cast (ref $s) struct.get $s 0 call_ref $f))
;; @case seam-future-observe B11 correct offset and type even though the function was not allocated yet
(assert_return (invoke "future") (i32.const 47))

;; @case seam-heap B11 c29/heap-checkpoint.wat: a WASI-shaped command retains heap alias at launch
(module
  (type $s (struct (field (mut i32))))
  (global $g (ref $s) (struct.new $s (i32.const 7)))
  (global $wrapped (ref extern) (extern.convert_any (global.get $g)))
  (memory (export "memory") 1)
  (func (export "_start")
    global.get $g i32.const 9 struct.set $s 0
    global.get $wrapped any.convert_extern ref.cast (ref $s) struct.get $s 0
    i32.const 9 i32.ne if unreachable end))
;; @case seam-heap-alias B11 runtime witness only: checkpoint equations and digest need a separate check
(assert_return (invoke "_start"))

;; @case seam-host-provider B11 WAST provides wasm functions, not a host relation
(module $callbacks
  (global $count (mut i32) (i32.const 0))
  (func (export "init") global.get $count i32.const 1 i32.add global.set $count)
  (func (export "trap") unreachable)
  (func (export "count") (result i32) global.get $count))
;; @case seam-host-register B11 link the callback namespace before instantiating the start
(register "callbacks" $callbacks)
;; @case seam-host-start B11 c29/host-start.wat: a start may be an import
(module (import "callbacks" "init" (func $init)) (start $init))
;; @case seam-host-effect B11 observed exactly one import invocation during start
(assert_return (invoke $callbacks "count") (i32.const 1))
;; @case seam-host-trap B11 another imported start can trap
(assert_trap (module (import "callbacks" "trap" (func $init)) (start $init)) "unreachable")

;; @case seam-growth-start B11 c29/growth-start.wat: start with fitting growth and conditional allocation
(module
  (type $s (struct)) (memory 0 1)
  (func $start i32.const 1 memory.grow i32.eqz if struct.new $s drop end)
  (start $start))
