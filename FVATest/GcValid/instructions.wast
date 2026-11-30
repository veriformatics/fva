;; @case ins-struct-valid C3 correct kind, field index, storage and operand order
(module (type $s (struct (field i32 (mut i8) (mut i16))))
  (func (param (ref $s))
    local.get 0 struct.get $s 0 drop
    local.get 0 struct.get_s $s 1 drop
    local.get 0 struct.get_u $s 2 drop
    local.get 0 i32.const 8 struct.set $s 2))
;; @case ins-struct-wrong-kind C3 array kind does not project as struct in unreachable code
(assert_invalid (module (type $a (array i32)) (func unreachable struct.new $a drop)) "type mismatch")
;; @case ins-struct-type-index C3 bounds even in unreachable code
(assert_invalid (module (func unreachable struct.new 0 drop)) "unknown type")
;; @case ins-struct-field-index C3 index exactly layout size is invalid under BOT
(assert_invalid (module (type $s (struct (field i32))) (func unreachable struct.get $s 1 drop)) "unknown field")
;; @case ins-struct-parent-prefix C3 a child field cannot be accessed via the parent layout
(assert_invalid (module (type $p (sub (struct))) (type $s (sub $p (struct (field i32))))
  (func (param (ref $s)) local.get 0 struct.get $p 0 drop)) "unknown field")
;; @case ins-struct-arity C3 constructor needs all fields
(assert_invalid (module (type $s (struct (field i32 i64))) (func i64.const 9 struct.new $s drop)) "type mismatch")
;; @case ins-struct-pack-operand C3 packed field takes i32, not i64
(assert_invalid (module (type $s (struct (field i8))) (func i64.const 9 struct.new $s drop)) "type mismatch")
;; @case ins-struct-default-null C3 nullable storage, including proper bottom, is defaultable
(module (type $s (struct (field (ref null none) i8))) (func struct.new_default $s drop))
;; @case ins-struct-default-nonnull C3 non-null field has no default, even when unreachable
(assert_invalid (module (type $s (struct (field (ref eq)))) (func unreachable struct.new_default $s drop)) "defaultable")
;; @case ins-struct-get-packed C3 plain get cannot read packed storage
(assert_invalid (module (type $s (struct (field i8))) (func unreachable struct.get $s 0 drop)) "packed")
;; @case ins-struct-gets-unpacked C3 signed getter requires packed type
(assert_invalid (module (type $s (struct (field i32))) (func unreachable struct.get_s $s 0 drop)) "packed")
;; @case ins-struct-getu-unpacked C3 unsigned getter requires packed type
(assert_invalid (module (type $s (struct (field i32))) (func unreachable struct.get_u $s 0 drop)) "packed")
;; @case ins-struct-set-constant C3 mutability required, despite polymorphic operands
(assert_invalid (module (type $s (struct (field i32))) (func unreachable struct.set $s 0)) "immutable")
;; @case ins-struct-set-value C3 stored value must match storage subtype
(assert_invalid (module (type $s (struct (field (mut i32)))) (func (param (ref $s)) local.get 0 i64.const 0 struct.set $s 0)) "type mismatch")
;; @case ins-struct-set-order C3 reference below value, not above
(assert_invalid (module (type $s (struct (field (mut i32)))) (func (param (ref $s)) i32.const 0 local.get 0 struct.set $s 0)) "type mismatch")
;; @case ins-function-kind C3 no empty function signature from a struct projection
(assert_invalid (module (type $s (struct)) (func unreachable call_ref $s)) "type mismatch")

;; @case ins-array-valid C3 basic array typing with index, null and typed values
(module (type $a (array (mut i32))) (func (param (ref null $a))
  i32.const 7 i32.const 1 array.new $a array.len drop
  local.get 0 i32.const 0 array.get $a drop
  local.get 0 i32.const 0 i32.const 7 array.set $a))
;; @case ins-array-wrong-kind C3 function kind cannot give an array layout
(assert_invalid (module (type $f (func)) (func unreachable array.new $f drop)) "type mismatch")
;; @case ins-array-index C3 non-i32 array.get index fails
(assert_invalid (module (type $a (array i32)) (func (param (ref $a)) local.get 0 i64.const 0 array.get $a drop)) "type mismatch")
;; @case ins-array-packed-gets C3 both packed read forms valid on packed storage
(module (type $a (array i8)) (type $b (array i16)) (func (param (ref $a) (ref $b))
  local.get 0 i32.const 0 array.get_s $a drop local.get 1 i32.const 0 array.get_u $b drop))
;; @case ins-array-get-packed C3 plain get cannot read packed storage
(assert_invalid (module (type $a (array i8)) (func unreachable array.get $a drop)) "packed")
;; @case ins-array-gets-unpacked C3 signed getter not valid on i32 storage
(assert_invalid (module (type $a (array i32)) (func unreachable array.get_s $a drop)) "packed")
;; @case ins-array-getu-unpacked C3 unsigned getter not valid on i32 storage
(assert_invalid (module (type $a (array i32)) (func unreachable array.get_u $a drop)) "packed")
;; @case ins-array-set-constant C3 typing requires mutable storage
(assert_invalid (module (type $a (array i32)) (func unreachable array.set $a)) "immutable")
;; @case ins-array-len-struct C3 len accepts the nullable abstract array, never struct
(assert_invalid (module (type $s (struct)) (func (param (ref $s)) local.get 0 array.len drop)) "type mismatch")
;; @case ins-array-default C3 defaultable nullable array reference storage
(module (type $a (array i31ref)) (func i32.const 1 array.new_default $a drop))
;; @case ins-array-default-nonnull C3 non-null array storage has no default
(assert_invalid (module (type $a (array (ref i31))) (func unreachable array.new_default $a drop)) "defaultable")
;; @case ins-array-fixed-typed C3 zero length pushes a non-null object; exactly two typed refs for two
(module (type $a (array eqref)) (func (result (ref $a) (ref $a))
  array.new_fixed $a 0 ref.null none i32.const 3 ref.i31 array.new_fixed $a 2))
;; @case ins-array-fixed-underflow C3 immediate count consumes operands, not a dynamic length
(assert_invalid (module (type $a (array i32)) (func i32.const 2 array.new_fixed $a 2 drop)) "type mismatch")
;; @case ins-array-fixed-extra C3 count zero leaves explicit stack operands untouched
(assert_invalid (module (type $a (array i32)) (func i32.const 0 array.new_fixed $a 0 drop)) "type mismatch")
;; @case ins-array-fixed-kind C3 fixed elements use the actual unpacked type
(assert_invalid (module (type $a (array i8)) (func i64.const 0 array.new_fixed $a 1 drop)) "type mismatch")
;; @case ins-array-fixed-bot-max C3 maximal u32 count under unreachable is valid without concrete operands
(module (type $a (array i32)) (func unreachable array.new_fixed $a 4294967295 drop))
;; @case ins-array-fixed-bot-typed C3 one explicit wrong operand still fails under max u32 count
(assert_invalid (module (type $a (array i32)) (func unreachable i64.const 0 array.new_fixed $a 4294967295 drop)) "type mismatch")
;; @case ins-array-fill-valid C3 fill uses mutable packed storage with i32 value
(module (type $a (array (mut i16))) (func (param (ref $a)) local.get 0 i32.const 0 i32.const 8 i32.const 2 array.fill $a))
;; @case ins-array-fill-constant C3 unreachable does not excuse invalid mutability
(assert_invalid (module (type $a (array i16)) (func unreachable array.fill $a)) "immutable")
;; @case ins-array-copy-valid C3 immutable narrow source fits mutable wide destination
(module (type $d (array (mut eqref))) (type $s (array (ref i31))) (func (param (ref $d) (ref $s))
  local.get 0 i32.const 0 local.get 1 i32.const 0 i32.const 0 array.copy $d $s))
;; @case ins-array-copy-reversed C3 wide source not assignable to narrow destination
(assert_invalid (module (type $d (array (mut (ref i31)))) (type $s (array eqref))
  (func unreachable array.copy $d $s)) "type mismatch")
;; @case ins-array-copy-constant C3 destination, not source, needs mutability
(assert_invalid (module (type $d (array i32)) (type $s (array (mut i32))) (func unreachable array.copy $d $s)) "immutable")
;; @case ins-array-copy-pack C3 packed widths cannot mix
(assert_invalid (module (type $d (array (mut i16))) (type $s (array i8)) (func unreachable array.copy $d $s)) "type mismatch")

;; @case ins-array-data-passive C3 numeric/packed storage plus an in-range passive segment
(module (type $a (array (mut i8))) (data $d "x")
  (func (param (ref $a))
    i32.const 0 i32.const 1 array.new_data $a $d drop
    local.get 0 i32.const 0 i32.const 0 i32.const 1 array.init_data $a $d))
;; @case ins-array-data-active C3 active data index types exactly like passive
(module (type $a (array (mut f32))) (memory 1) (data $d (i32.const 0) "1234")
  (func (param (ref $a))
    i32.const 0 i32.const 0 array.new_data $a $d drop
    local.get 0 i32.const 0 i32.const 0 i32.const 0 array.init_data $a $d))
;; @case ins-array-data-ref C3 new_data cannot initialize reference storage
(assert_invalid (module (type $a (array eqref)) (data "x") (func unreachable array.new_data $a 0 drop)) "type mismatch")
;; @case ins-array-data-index C3 segment index equal to segment count fails on new_data
(assert_invalid (module (type $a (array i32)) (data "x") (func unreachable array.new_data $a 1 drop)) "unknown data")
;; @case ins-array-init-data-index C3 segment index equal to segment count fails on init_data
(assert_invalid (module (type $a (array (mut i32))) (data "x") (func unreachable array.init_data $a 1)) "unknown data")
;; @case ins-array-init-data-constant C3 mutable required even on empty data
(assert_invalid (module (type $a (array i32)) (data "") (func unreachable array.init_data $a 0)) "immutable")
;; @case ins-array-init-data-ref C3 numeric/packed storage required despite mutability
(assert_invalid (module (type $a (array (mut eqref))) (data "") (func unreachable array.init_data $a 0)) "type mismatch")
;; @case ins-array-elem-passive C3 passive typed segment can supply compatible subtype
(module (type $a (array (mut eqref))) (elem $e (ref i31) (ref.i31 (i32.const 1)))
  (func (param (ref $a)) i32.const 0 i32.const 1 array.new_elem $a $e drop
    local.get 0 i32.const 0 i32.const 0 i32.const 1 array.init_elem $a $e))
;; @case ins-array-elem-active C3 type checking does not demand a passive element segment
(module (type $a (array (mut eqref))) (table 1 eqref) (elem $e (i32.const 0) i31ref (ref.null i31))
  (func (param (ref $a)) i32.const 0 i32.const 0 array.new_elem $a $e drop
    local.get 0 i32.const 0 i32.const 0 i32.const 0 array.init_elem $a $e))
;; @case ins-array-elem-declare C3 declarative status does not affect the stored segment type
(module (type $a (array (mut eqref))) (elem $e declare i31ref (ref.null i31))
  (func (param (ref $a)) i32.const 0 i32.const 0 array.new_elem $a $e drop
    local.get 0 i32.const 0 i32.const 0 i32.const 0 array.init_elem $a $e))
;; @case ins-array-elem-type C3 segment declared type, not actual empty contents
(assert_invalid (module (type $a (array i31ref)) (elem $e eqref) (func unreachable array.new_elem $a $e drop)) "type mismatch")
;; @case ins-array-init-elem-type C3 source cannot widen destination, no inspection of element values
(assert_invalid (module (type $a (array (mut i31ref))) (elem $e eqref (ref.null i31)) (func unreachable array.init_elem $a $e)) "type mismatch")
;; @case ins-array-elem-count C3 index equal to element count fails on new_elem
(assert_invalid (module (type $a (array eqref)) (elem eqref) (func unreachable array.new_elem $a 1 drop)) "unknown elem")
;; @case ins-array-init-elem-count C3 index equal to element count fails on init_elem
(assert_invalid (module (type $a (array (mut eqref))) (elem eqref) (func unreachable array.init_elem $a 1)) "unknown elem")
;; @case ins-array-init-elem-constant C3 destination must be mutable even without contents
(assert_invalid (module (type $a (array eqref)) (elem eqref) (func unreachable array.init_elem $a 0)) "immutable")
;; @case ins-array-elem-numeric C3 segment constructor cannot target a number
(assert_invalid (module (type $a (array i32)) (elem eqref) (func unreachable array.new_elem $a 0 drop)) "type mismatch")

;; @case ins-i31-type C3 i31 constructor consumes i32, result is already non-null
(module (func (param i32) (result (ref i31)) local.get 0 ref.i31))
;; @case ins-i31-not-i64 C3 i64 cannot form an i31
(assert_invalid (module (func (param i64) local.get 0 ref.i31 drop)) "type mismatch")
;; @case ins-i31-get-ref C3 ref getter needs i31 subtype, not anyref
(assert_invalid (module (func (param anyref) (result i32) local.get 0 i31.get_s)) "type mismatch")
;; @case ins-eq-null C3 nullable eq operands permit proper null bottom
(module (func (param eqref i31ref) (result i32 i32) local.get 0 local.get 1 ref.eq local.get 1 ref.null none ref.eq))
;; @case ins-eq-not-any C3 arbitrary anyref is not known to be eqref
(assert_invalid (module (func (param anyref) (result i32) local.get 0 ref.null none ref.eq)) "type mismatch")
;; @case ins-eq-not-func C3 a null function type is still outside eq hierarchy
(assert_invalid (module (func (result i32) ref.null nofunc ref.null none ref.eq)) "type mismatch")
;; @case ins-conv-nonnull C3 both conversions preserve known non-null operands
(module (func (param (ref any) (ref extern)) (result (ref extern) (ref any))
  local.get 0 extern.convert_any local.get 1 any.convert_extern))
;; @case ins-conv-nullable-extern C3 conversion cannot refine a nullable anyref to non-null extern
(assert_invalid (module (func (param anyref) (result (ref extern)) local.get 0 extern.convert_any)) "type mismatch")
;; @case ins-conv-nullable-any C3 conversion cannot refine a nullable externref to non-null any
(assert_invalid (module (func (param externref) (result (ref any)) local.get 0 any.convert_extern)) "type mismatch")
;; @case ins-conv-func C3 functions cannot be wrapped by extern.convert_any
(assert_invalid (module (func (param funcref) (result externref) local.get 0 extern.convert_any)) "type mismatch")
;; @case ins-conv-exn C3 exceptions cannot be wrapped by extern.convert_any
(assert_invalid (module (func (param exnref) (result externref) local.get 0 extern.convert_any)) "type mismatch")
;; @case ins-conv-other C3 any.convert_extern takes extern hierarchy alone
(assert_invalid (module (func (param eqref) (result anyref) local.get 0 any.convert_extern)) "type mismatch")
;; @case ins-conv-bot C3 polymorphic input can use non-null bottom, so result can be non-null
(module (func (result (ref extern)) unreachable extern.convert_any)
  (func (result (ref any)) unreachable ref.as_non_null any.convert_extern))

;; @case ins-cast-anytop C3 disjoint siblings of one hierarchy still type-check
(module (func (param arrayref) (result i32 structref) local.get 0 ref.test (ref i31) local.get 0 ref.cast structref))
;; @case ins-cast-functop C3 defined type target uses function hierarchy
(module (type $f (func)) (func (param funcref) (result i32 (ref null $f)) local.get 0 ref.test (ref $f) local.get 0 ref.cast (ref null $f)))
;; @case ins-cast-exntop C3 exception hierarchy and its proper bottom
(module (func (param exnref) (result i32 nullexnref) local.get 0 ref.test (ref exn) local.get 0 ref.cast nullexnref))
;; @case ins-cast-externtop C3 extern hierarchy and its proper bottom
(module (func (param externref) (result i32 nullexternref) local.get 0 ref.test (ref extern) local.get 0 ref.cast nullexternref))
;; @case ins-test-cross C3 ref.test expected source is top of target hierarchy, not any reference
(assert_invalid (module (func (param anyref) (result i32) local.get 0 ref.test (ref func))) "type mismatch")
;; @case ins-cast-cross C3 no cast across hierarchies
(assert_invalid (module (func (param externref) (result i31ref) local.get 0 ref.cast i31ref)) "type mismatch")
;; @case ins-test-missing-type C3 even unreachable ref.test validates the target index
(assert_invalid (module (func unreachable ref.test (ref 42) drop)) "unknown type")
;; @case ins-cast-missing-type C3 even unreachable ref.cast validates the target index
(assert_invalid (module (func unreachable ref.cast (ref 42) drop)) "unknown type")
;; @case ins-branch-diff C3 nullable target means non-null failure/fallthrough
(module (func (param anyref) (result (ref any))
  block (result i31ref) local.get 0 br_on_cast 0 anyref i31ref return end drop i32.const 0 ref.i31))
;; @case ins-branch-no-diff C3 non-null target cannot remove null from failure arm
(assert_invalid (module (func (param anyref) (result (ref any))
  block (result i31ref) local.get 0 br_on_cast 0 anyref (ref i31) return end drop i32.const 0 ref.i31)) "type mismatch")
;; @case ins-branch-fail-diff C3 nullable target also refines branch value of br_on_cast_fail
(module (func (param anyref) (result (ref any))
  block (result (ref any)) local.get 0 br_on_cast_fail 0 anyref i31ref drop i32.const 0 ref.i31 end))
;; @case ins-branch-fail-no-diff C3 non-null target leaves nullable branch value
(assert_invalid (module (func (param anyref) (result (ref any))
  block (result (ref any)) local.get 0 br_on_cast_fail 0 anyref (ref i31) drop i32.const 0 ref.i31 end)) "type mismatch")
;; @case ins-branch-fail-fallthrough C3 fallthrough receives exactly the non-null target type
(module (func (param anyref) (result (ref i31))
  block (result anyref) local.get 0 br_on_cast_fail 0 anyref (ref i31) return end drop i32.const 0 ref.i31))
;; @case ins-branch-fail-fallthrough-null C3 nullable target leaves nullable fallthrough
(assert_invalid (module (func (param anyref) (result (ref i31))
  block (result anyref) local.get 0 br_on_cast_fail 0 anyref i31ref return end drop i32.const 0 ref.i31)) "type mismatch")
;; @case ins-branch-annotations-wide C3 destination heap need not match actual value, but must subtype declared source
(assert_invalid (module (func (param i31ref) (result anyref) local.get 0 br_on_cast 0 i31ref anyref)) "type mismatch")
;; @case ins-branch-annotations-null C3 source non-null does not permit nullable target annotation
(assert_invalid (module (func (param (ref any)) (result (ref any)) local.get 0 br_on_cast 0 (ref any) i31ref)) "type mismatch")
;; @case ins-branch-annotations-nonnull C3 both non-null annotations valid with narrowed target
(module (func (param (ref any)) (result (ref any)) local.get 0 br_on_cast 0 (ref any) (ref i31)))
;; @case ins-branch-label-type C3 last label slot must accept casted target
(assert_invalid (module (func (param anyref) (result structref) local.get 0 br_on_cast 0 anyref i31ref drop ref.null struct)) "type mismatch")
;; @case ins-branch-label-empty C3 no trailing reftype slot in empty label
(assert_invalid (module (func unreachable br_on_cast_fail 0 anyref i31ref drop)) "type mismatch")
;; @case ins-branch-label-depth C3 raw branch depth in unreachable still checked
(assert_invalid (module (func (result anyref) unreachable br_on_cast 1 anyref i31ref)) "unknown label")
;; @case ins-branch-prefix C3 target prefix retains preceding numeric operands
(module (func (param anyref) (result i64 anyref) i64.const 17 local.get 0 br_on_cast 0 anyref (ref i31)))
;; @case ins-branch-prefix-wrong C3 prefix also checked, not only reference slot
(assert_invalid (module (func (param anyref) (result i64 anyref)
  i32.const 17 local.get 0 br_on_cast 0 anyref (ref i31) drop drop i64.const 17 ref.null none)) "type mismatch")
;; @case ins-branch-source-missing C3 raw out-of-bounds source annotation under unreachable
(assert_invalid (module (func (result anyref) unreachable br_on_cast 0 (ref null 42) i31ref)) "unknown type")
;; @case ins-branch-target-missing C3 raw out-of-bounds target annotation under unreachable
(assert_invalid (module (func (result anyref) unreachable br_on_cast_fail 0 anyref (ref null 42))) "unknown type")
