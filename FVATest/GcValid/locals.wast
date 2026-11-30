;; @case local-gc-nonnull-set C5 set/tee initialize non-defaultable refs
(module (type $s (struct)) (type $a (array i32))
  (func (result (ref $s) (ref $a)) (local $x (ref $s)) (local $y (ref $a))
    struct.new $s local.set $x
    array.new_fixed $a 0 local.tee $y drop
    local.get $x local.get $y))
;; @case local-gc-unset C5 without an initializer a declared non-null local cannot be read
(assert_invalid (module (type $s (struct)) (func (local $x (ref $s)) local.get $x drop)) "uninitialized local")
;; @case local-gc-unset-unreachable C5 raw local-init check survives stack polymorphism
(assert_invalid (module (type $s (struct)) (func (local $x (ref $s)) unreachable local.get $x drop)) "uninitialized local")
;; @case local-gc-block-set C5 set only within a block does not initialize outer continuation
(assert_invalid
  (module (type $s (struct)) (func (local $x (ref $s))
    block struct.new $s local.set $x end local.get $x drop)) "uninitialized local")
;; @case local-gc-arm-scope C5 one arm cannot initialize the other arm
(assert_invalid
  (module (type $s (struct)) (func (param i32) (local $x (ref $s))
    local.get 0 if struct.new $s local.set $x else local.get $x drop end)) "uninitialized local")
;; @case local-gc-defaults C5 nullable default and already-initialized parameter
(module (type $s (struct)) (func (param (ref $s)) (result structref structref) (local $y structref)
  local.get $y local.get 0))
;; @case local-gc-bottom C5 semantic ref bottom can fill another hierarchy
(module (func (result (ref func)) unreachable ref.as_non_null))
;; @case local-gc-bottom-number C5 semantic ref bottom is not value bottom after a reference operation
(assert_invalid (module (func (result i32) unreachable ref.as_non_null)) "type mismatch")
;; @case local-gc-none C5 proper none remains in its hierarchy
(assert_invalid (module (func (result funcref) unreachable ref.null none ref.as_non_null)) "type mismatch")
;; @case local-gc-none-i31 C5 the same proper none fits i31
(module (func (result i32) unreachable ref.null none i31.get_u))
;; @case local-gc-ref-bottom-i31 C5 implicit polymorphic reference can feed a scaled i31 load
(module (func (result i32) unreachable ref.as_non_null i31.get_s))
;; @case local-gc-real-operands C5 explicit i64 still fails i31.get after unreachable
(assert_invalid (module (func (result i32) unreachable i64.const 0 i31.get_u)) "type mismatch")
;; @case local-gc-br-bot C5 semantic bottom ref can branch to a concrete GC ref label
(module (type $s (struct)) (func (result (ref $s)) block (result (ref $s))
  unreachable ref.as_non_null i32.const 0 br_table 0 1 end))
;; @case local-gc-br-none C5 explicit proper none cannot stand in for a funcref label value
(assert_invalid (module (func (result (ref func)) block (result (ref func))
  unreachable ref.null none ref.as_non_null i32.const 0 br_table 0 1 end)) "type mismatch")
