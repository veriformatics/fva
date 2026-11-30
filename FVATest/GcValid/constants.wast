;; @case const-i31 C4 ref.i31 is constant (even with preceding operand)
(module (global (ref i31) (ref.i31 (i32.const 7))))
;; @case const-struct-new C4 explicit field values including nested GC constructor
(module (type $s (struct (field (ref i31)) (field i8)))
  (global (ref $s) (struct.new $s (ref.i31 (i32.const 7)) (i32.const 9))))
;; @case const-struct-default C4 struct.new_default is constant
(module (type $s (struct (field i32))) (global (ref $s) (struct.new_default $s)))
;; @case const-array-new C4 repeated array allocation is constant
(module (type $a (array (ref i31))) (global (ref $a) (array.new $a (ref.i31 (i32.const 7)) (i32.const 3))))
;; @case const-array-default C4 typed default array allocation is constant
(module (type $a (array i31ref)) (global (ref $a) (array.new_default $a (i32.const 2))))
;; @case const-array-fixed C4 fixed array allocation is constant
(module (type $a (array i16)) (global (ref $a) (array.new_fixed $a 2 (i32.const 7) (i32.const 8))))
;; @case const-extern-convert C4 extern.convert_any is constant with a non-null result
(module (global (ref extern) (extern.convert_any (ref.i31 (i32.const 7)))))
;; @case const-any-convert C4 any.convert_extern is constant with a non-null result
(module (import "env" "ext" (global $g (ref extern))) (global (ref any) (any.convert_extern (global.get $g))))

;; @case const-prefix C4 global initializers see imported and strictly earlier immutable globals
(module (type $s (struct (field i32)))
  (import "env" "x" (global $x i32))
  (global $a (ref $s) (struct.new $s (global.get $x)))
  (global $b (ref extern) (extern.convert_any (global.get $a)))
  (global (ref any) (any.convert_extern (global.get $b))))
;; @case const-self C4 own global not in prefix
(assert_invalid (module (global $g anyref (global.get $g))) "unknown global")
;; @case const-later C4 later global not in prefix
(assert_invalid (module (global anyref (global.get 1)) (global anyref (ref.null none))) "unknown global")
;; @case const-var-defined C4 mutable earlier global is not constant
(assert_invalid (module (global (mut i32) (i32.const 7)) (global (ref i31) (ref.i31 (global.get 0)))) "constant expression required")
;; @case const-var-imported C4 mutable imported global is not constant either
(assert_invalid (module (import "env" "x" (global (mut i32))) (global i32 (global.get 0))) "constant expression required")
;; @case const-table-import C4 table initializer sees imported immutable global
(module (import "env" "x" (global (ref i31))) (table 1 (ref i31) (global.get 0)))
;; @case const-table-defined C4 table context still excludes its module's own globals
(assert_invalid (module (global (ref i31) (ref.i31 (i32.const 7))) (table 1 (ref i31) (global.get 0))) "unknown global")
;; @case const-table-own-alloc C4 table initializer can allocate, even at length zero
(module (type $s (struct)) (table 0 (ref $s) (struct.new $s)))
;; @case const-table-wrong-result C4 constant does not exempt element type checking
(assert_invalid (module (table 1 (ref i31) (ref.null i31))) "type mismatch")
;; @case const-elem-prefix C4 element expressions and active offsets see full global context
(module (type $s (struct)) (global $g (ref $s) (struct.new $s)) (global $n i32 (i32.const 0))
  (table 1 structref) (memory 1)
  (elem (global.get $n) (ref $s) (global.get $g))
  (elem (ref $s) (struct.new $s)) (data (global.get $n) "x"))
;; @case const-elem-type C4 constant is well formed but incompatible with segment type
(assert_invalid (module (elem (ref i31) (ref.null i31))) "type mismatch")
;; @case const-data-offset C4 reference-typed constant is not a memory32 offset
(assert_invalid (module (memory 1) (data (ref.i31 (i32.const 0)) "x")) "type mismatch")
;; @case const-stack-extra C4 initializer must produce exactly one result
(assert_invalid (module (global (ref i31) (i32.const 0) (ref.i31 (i32.const 7)))) "type mismatch")
;; @case const-arithmetic C4 extended-const arithmetic stays out of this profile
(assert_invalid (module (global (ref i31) (ref.i31 (i32.add (i32.const 1) (i32.const 2))))) "constant expression required")

;; @case const-no-struct-get C4 unpacked get is not a constant operator
(assert_invalid (module (type $s (struct (field i32))) (global i32 (struct.get $s 0 (struct.new_default $s)))) "constant expression required")
;; @case const-no-struct-get-s C4 signed get is not a constant operator
(assert_invalid (module (type $s (struct (field i8))) (global i32 (struct.get_s $s 0 (struct.new_default $s)))) "constant expression required")
;; @case const-no-struct-get-u C4 unsigned get is not a constant operator
(assert_invalid (module (type $s (struct (field i16))) (global i32 (struct.get_u $s 0 (struct.new_default $s)))) "constant expression required")
;; @case const-no-struct-set C4 valid layout does not permit constant mutation
(assert_invalid (module (type $s (struct (field (mut i32))))
  (global i32 (struct.set $s 0 (struct.new_default $s) (i32.const 7)) (i32.const 0))) "constant expression required")
;; @case const-no-array-new-data C4 segment-backed allocation is not constant
(assert_invalid (module (type $a (array i8)) (data $d "x")
  (global (ref $a) (array.new_data $a $d (i32.const 0) (i32.const 1)))) "constant expression required")
;; @case const-no-array-new-elem C4 a typed segment-backed allocation is also not constant
(assert_invalid (module (type $a (array eqref)) (elem $e i31ref (ref.null i31))
  (global (ref $a) (array.new_elem $a $e (i32.const 0) (i32.const 1)))) "constant expression required")
;; @case const-no-array-get C4 array.get not constant
(assert_invalid (module (type $a (array i32))
  (global i32 (array.get $a (array.new_default $a (i32.const 1)) (i32.const 0)))) "constant expression required")
;; @case const-no-array-get-s C4 packed signed array load not constant
(assert_invalid (module (type $a (array i8))
  (global i32 (array.get_s $a (array.new_default $a (i32.const 1)) (i32.const 0)))) "constant expression required")
;; @case const-no-array-get-u C4 packed unsigned array load not constant
(assert_invalid (module (type $a (array i16))
  (global i32 (array.get_u $a (array.new_default $a (i32.const 1)) (i32.const 0)))) "constant expression required")
;; @case const-no-array-set C4 array mutation not constant
(assert_invalid (module (type $a (array (mut i32)))
  (global i32 (array.set $a (array.new_default $a (i32.const 1)) (i32.const 0) (i32.const 7)) (i32.const 0))) "constant expression required")
;; @case const-no-array-len C4 even pure array.len not constant
(assert_invalid (module (type $a (array i32))
  (global i32 (array.len (array.new_fixed $a 0)))) "constant expression required")
;; @case const-no-array-fill C4 bulk array fill not constant
(assert_invalid (module (type $a (array (mut i32)))
  (global i32 (array.fill $a (array.new_default $a (i32.const 1)) (i32.const 0) (i32.const 7) (i32.const 1)) (i32.const 0))) "constant expression required")
;; @case const-no-array-copy C4 array copy not constant
(assert_invalid (module (type $a (array (mut i32)))
  (global i32 (array.copy $a $a (array.new_default $a (i32.const 1)) (i32.const 0)
    (array.new_default $a (i32.const 1)) (i32.const 0) (i32.const 1)) (i32.const 0))) "constant expression required")
;; @case const-no-array-init-data C4 data-backed mutation not constant
(assert_invalid (module (type $a (array (mut i8))) (data $d "x")
  (global i32 (array.init_data $a $d (array.new_default $a (i32.const 1)) (i32.const 0) (i32.const 0) (i32.const 1))
    (i32.const 0))) "constant expression required")
;; @case const-no-array-init-elem C4 element-backed mutation not constant
(assert_invalid (module (type $a (array (mut eqref))) (elem $e (ref i31) (ref.i31 (i32.const 7)))
  (global i32 (array.init_elem $a $e (array.new_default $a (i32.const 1)) (i32.const 0) (i32.const 0) (i32.const 1))
    (i32.const 0))) "constant expression required")
;; @case const-no-i31-get-s C4 signed get is not constant despite a constant operand
(assert_invalid (module (global i32 (i31.get_s (ref.i31 (i32.const 7))))) "constant expression required")
;; @case const-no-i31-get-u C4 unsigned get likewise
(assert_invalid (module (global i32 (i31.get_u (ref.i31 (i32.const 7))))) "constant expression required")
;; @case const-no-eq C4 equality is not constant
(assert_invalid (module (global i32 (ref.eq (ref.null none) (ref.null i31)))) "constant expression required")
;; @case const-no-test C4 ref.test non-null form is not constant
(assert_invalid (module (global i32 (ref.test (ref i31) (ref.i31 (i32.const 7))))) "constant expression required")
;; @case const-no-test-null C4 ref.test nullable form is not constant
(assert_invalid (module (global i32 (ref.test i31ref (ref.null none)))) "constant expression required")
;; @case const-no-cast C4 ref.cast non-null form is not constant
(assert_invalid (module (global (ref i31) (ref.cast (ref i31) (ref.i31 (i32.const 7))))) "constant expression required")
;; @case const-no-cast-null C4 ref.cast nullable form is not constant
(assert_invalid (module (global i31ref (ref.cast i31ref (ref.null none)))) "constant expression required")
;; @case const-no-branch C4 cast branch not constant; initializer has no labels
(assert_invalid (module (global anyref (ref.null none) (br_on_cast 0 anyref i31ref))) "constant expression required")
;; @case const-no-branch-fail C4 cast failure branch also not constant
(assert_invalid (module (global i31ref (ref.null none) (br_on_cast_fail 0 anyref i31ref))) "constant expression required")
