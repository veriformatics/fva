;; @case segments-module B6 passive data and elem survive, active and declarative are dropped
(module
  (type $p (array i16)) (type $b (array i8))
  (type $w (array i32)) (type $l (array i64)) (type $f (array f32)) (type $d (array f64))
  (type $r (array eqref))
  (type $s (struct (field i32)))
  (global $s0 (ref $s) (struct.new $s (i32.const 17)))
  (memory 1)
  (table 1 eqref)
  (data $data "\aa\12\80\ff\05\78\56\34\12\00\00\80\3f\00\00\00\00\00\00\f0\3f")
  (data $active-data (i32.const 4) "\7e")
  (elem $elems structref (global.get $s0) (struct.new $s (i32.const 19)))
  (elem $active-elem (i32.const 0) structref (global.get $s0))
  (elem $decl-elem declare structref (struct.new $s (i32.const 23)))
  (func (export "data-widths") (result i32 i32 i32 i32 i64 i32 i64)
    i32.const 2 i32.const 1 array.new_data $b $data i32.const 0 array.get_u $b
    i32.const 1 i32.const 1 array.new_data $p $data i32.const 0 array.get_s $p
    i32.const 3 i32.const 1 array.new_data $p $data i32.const 0 array.get_u $p
    i32.const 5 i32.const 1 array.new_data $w $data i32.const 0 array.get $w
    i32.const 13 i32.const 1 array.new_data $l $data i32.const 0 array.get $l
    i32.const 9 i32.const 1 array.new_data $f $data i32.const 0 array.get $f i32.reinterpret_f32
    i32.const 13 i32.const 1 array.new_data $d $data i32.const 0 array.get $d i64.reinterpret_f64)
  (func (export "data-new") (param i32 i32) (result i32)
    local.get 0 local.get 1 array.new_data $p $data array.len)
  (func (export "active-data-new") (param i32 i32) (result i32)
    local.get 0 local.get 1 array.new_data $b $active-data array.len)
  (func (export "active-data-byte") (result i32) i32.const 4 i32.load8_u)
  (func (export "drop-data") data.drop $data)
  (func (export "elem-new") (param i32 i32) (result i32)
    local.get 0 local.get 1 array.new_elem $r $elems array.len)
  (func (export "elem-alias") (result i32 i32 i32 i32)
    (local $a (ref $r)) (local $b (ref $r))
    i32.const 0 i32.const 2 array.new_elem $r $elems local.set $a
    i32.const 0 i32.const 2 array.new_elem $r $elems local.set $b
    local.get $a local.get $b ref.eq
    local.get $a i32.const 0 array.get $r global.get $s0 ref.eq
    local.get $a i32.const 1 array.get $r local.get $b i32.const 1 array.get $r ref.eq
    local.get $b i32.const 1 array.get $r ref.cast (ref $s) struct.get $s 0)
  (func (export "active-elem-new") (param i32 i32) (result i32)
    local.get 0 local.get 1 array.new_elem $r $active-elem array.len)
  (func (export "decl-elem-new") (param i32 i32) (result i32)
    local.get 0 local.get 1 array.new_elem $r $decl-elem array.len)
  (func (export "active-elem-at") (result i32) i32.const 0 table.get 0 global.get $s0 ref.eq)
  (func (export "drop-elem") elem.drop $elems))

;; @case new-data-widths B6 unaligned read: 8/16/32/64-bit integers, exact float bits
(assert_return (invoke "data-widths") (i32.const 128) (i32.const -32750) (i32.const 1535) (i32.const 0x12345678) (i64.const 0x3ff0000000000000) (i32.const 0x3f800000) (i64.const 0x3ff0000000000000))
;; @case new-data-passive B6 full nonempty range starting at byte 1
(assert_return (invoke "data-new" (i32.const 1) (i32.const 10)) (i32.const 10))
;; @case new-data-empty-edge B6 exact byte endpoint with zero elements
(assert_return (invoke "data-new" (i32.const 21) (i32.const 0)) (i32.const 0))
;; @case new-data-empty-oob B6 byte endpoint plus one traps with zero
(assert_trap (invoke "data-new" (i32.const 22) (i32.const 0)) "out of bounds memory access")
;; @case new-data-width-oob B6 one remaining byte cannot provide one i16
(assert_trap (invoke "data-new" (i32.const 20) (i32.const 1)) "out of bounds memory access")
;; @case new-data-count-overflow B6 unsigned count times width must not wrap
(assert_trap (invoke "data-new" (i32.const 0) (i32.const 0x80000000)) "out of bounds memory access")
;; @case new-data-active-init B6,B10 bytes reached the active linear-memory destination
(assert_return (invoke "active-data-byte") (i32.const 126))
;; @case new-data-active-dropped B6,B10 active segment is now empty
(assert_trap (invoke "active-data-new" (i32.const 0) (i32.const 1)) "out of bounds memory access")
;; @case new-data-active-empty B6 empty range at zero in active dropped segment
(assert_return (invoke "active-data-new" (i32.const 0) (i32.const 0)) (i32.const 0))
;; @case new-data-explicit-drop B6 explicit passive drop
(assert_return (invoke "drop-data"))
;; @case new-data-dropped-zero B6 dropped source accepts zero at zero
(assert_return (invoke "data-new" (i32.const 0) (i32.const 0)) (i32.const 0))
;; @case new-data-dropped-offset B6 dropped source rejects offset one with zero
(assert_trap (invoke "data-new" (i32.const 1) (i32.const 0)) "out of bounds memory access")
;; @case new-data-dropped-count B6 dropped source rejects one object at offset zero
(assert_trap (invoke "data-new" (i32.const 0) (i32.const 1)) "out of bounds memory access")

;; @case new-elem-passive B6 nonempty typed array from a passive segment
(assert_return (invoke "elem-new" (i32.const 1) (i32.const 1)) (i32.const 1))
;; @case new-elem-alias B6,B10 arrays fresh but segment objects shared, including global alias
(assert_return (invoke "elem-alias") (i32.const 0) (i32.const 1) (i32.const 1) (i32.const 19))
;; @case new-elem-empty-edge B6 allow zero at exact element count
(assert_return (invoke "elem-new" (i32.const 2) (i32.const 0)) (i32.const 0))
;; @case new-elem-empty-oob B6 forbid zero past element count
(assert_trap (invoke "elem-new" (i32.const 3) (i32.const 0)) "out of bounds table access")
;; @case new-elem-count-overflow B6 offset and count checked as unsigned sum
(assert_trap (invoke "elem-new" (i32.const 1) (i32.const -1)) "out of bounds table access")
;; @case new-elem-active-init B6,B10 table holds the reference from the former active segment
(assert_return (invoke "active-elem-at") (i32.const 1))
;; @case new-elem-active-dropped B6,B10 active segment emptied after table initialization
(assert_trap (invoke "active-elem-new" (i32.const 0) (i32.const 1)) "out of bounds table access")
;; @case new-elem-declarative-dropped B6,B10 declarative segment is also empty
(assert_trap (invoke "decl-elem-new" (i32.const 0) (i32.const 1)) "out of bounds table access")
;; @case new-elem-declarative-empty B6 declarative segment still admits zero offset/count
(assert_return (invoke "decl-elem-new" (i32.const 0) (i32.const 0)) (i32.const 0))
;; @case new-elem-explicit-drop B6 explicit drop, after passive positive control
(assert_return (invoke "drop-elem"))
;; @case new-elem-dropped-offset B6 zero length at nonzero offset traps
(assert_trap (invoke "elem-new" (i32.const 1) (i32.const 0)) "out of bounds table access")
;; @case new-elem-dropped-count B6 nonempty read after drop traps
(assert_trap (invoke "elem-new" (i32.const 0) (i32.const 1)) "out of bounds table access")
