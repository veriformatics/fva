;; @case structs-module B3 packed and unpacked layouts, typed subtype prefix
(module
  (type $p (sub (struct (field i32) (field (mut i8)) (field (mut i16)) (field eqref))))
  (type $s (sub final $p (struct (field i32) (field (mut i8)) (field (mut i16)) (field i31ref) (field i64))))
  (func (export "fields") (result i32 i32 i32 i32 i32 i32 i64)
    (local $r (ref $s))
    i32.const 37 i32.const 0xdeada581 i32.const 0x18003 ref.null none i64.const 1099511627779
    struct.new $s local.set $r
    local.get $r struct.get $p 0
    local.get $r struct.get_s $p 1
    local.get $r struct.get_u $p 1
    local.get $r struct.get_s $s 2
    local.get $r struct.get_u $p 2
    local.get $r struct.get $p 3 ref.is_null
    local.get $r struct.get $s 4)
  (func (export "set-alias") (result i32 i32 i32 i32 i32 i32 i64)
    (local $r (ref $s)) (local $alias (ref $p))
    i32.const 41 i32.const 7 i32.const 13 i32.const 21 ref.i31 i64.const 23
    struct.new $s local.tee $r local.set $alias
    local.get $r i32.const 0x2ff struct.set $s 1
    local.get $alias i32.const 0x1234fedc struct.set $p 2
    local.get $alias struct.get $p 0
    local.get $alias struct.get_s $p 1
    local.get $r struct.get_u $s 1
    local.get $r struct.get_s $s 2
    local.get $alias struct.get_u $p 2
    local.get $r struct.get $s 3 i31.get_u
    local.get $r struct.get $s 4)
  (func (export "defaults") (result i32 i32 i32 i32 i64)
    (local $r (ref $s))
    struct.new_default $s local.set $r
    local.get $r struct.get $p 0
    local.get $r struct.get_s $p 1
    local.get $r struct.get_u $p 2
    local.get $r struct.get $p 3 ref.is_null
    local.get $r struct.get $s 4)
  (func (export "get-null") (result i32) ref.null $p struct.get $p 0)
  (func (export "get-s-null") (result i32) ref.null none struct.get_s $p 1)
  (func (export "get-u-null") (result i32) ref.null none struct.get_u $s 2)
  (func (export "set-null") ref.null $s i32.const 9 struct.set $p 1))

;; @case struct-new-order B3 field order, 8/16-bit truncation, signed/unsigned read, prefix get
(assert_return (invoke "fields") (i32.const 37) (i32.const -127) (i32.const 129) (i32.const -32765) (i32.const 32771) (i32.const 1) (i64.const 1099511627779))
;; @case struct-set-alias B3 exact mutation through subtype/parent alias, neighbor fields unchanged
(assert_return (invoke "set-alias") (i32.const 41) (i32.const -1) (i32.const 255) (i32.const -292) (i32.const 65244) (i32.const 21) (i64.const 23))
;; @case struct-defaults B3 unpacked zero, packed zero, nullable default
(assert_return (invoke "defaults") (i32.const 0) (i32.const 0) (i32.const 0) (i32.const 1) (i64.const 0))
;; @case struct-get-null B3 unpacked get traps on null
(assert_trap (invoke "get-null") "null structure reference")
;; @case struct-get-s-null B3 signed get traps on null
(assert_trap (invoke "get-s-null") "null structure reference")
;; @case struct-get-u-null B3 unsigned get traps on null
(assert_trap (invoke "get-u-null") "null structure reference")
;; @case struct-set-null B3 set traps on null
(assert_trap (invoke "set-null") "null structure reference")
