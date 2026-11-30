import FVATest.Subjects.JavaReverse.Spec
import FVA.Proof.Lib.Instance
import FVA.Proof.Lib.Witness
import FVA.Proof.Lib.Arith
import Mathlib.Tactic.IntervalCases

/-! Proof of `r1`: the fresh instance (unique), the call evaluated for every `x` by the reference
stepper (`runDet`, symbolic), the result's bit identity. -/

namespace Subjects.JavaReverse

open FVA.Wasm FVA.Wasm.Num FVA.Wasm.Exec FVA.Wasm.Exec.Ref

/-- The globals' initial values: the table holder null, the initialized flag 0. -/
abbrev gvals₀ : List Val := [.ref .null, .i32 0]

/-- The fresh instance's allocation in the empty store. -/
noncomputable abbrev alloc₀ : Store × ModuleInst := allocModule {} Lifted.module [] gvals₀ [] []

theorem initCode_nil : initCode Lifted.module = [] := by
  simp [initCode, Lifted.module, runData]

/-- The rolled group: the nibble table (`array (mut i32)`), its holder (`struct (ref 0)`), the
initializer's type (`func`). -/
def g₀ : List SubType :=
  [⟨true, [], .array ⟨true, .val (.num .i32)⟩⟩,
    ⟨true, [], .struct [⟨false, .val (.ref ⟨false, .rec_ 0⟩)⟩]⟩, .ofFunc ⟨[], []⟩]

/-- The module's defined types. -/
def dts₀ : List DefType :=
  [⟨g₀, 0⟩, ⟨g₀, 1⟩, ⟨g₀, 2⟩, ⟨[.ofFunc ⟨[.num .i32], [.num .i32]⟩], 0⟩]

theorem defTypes_eq : Lifted.module.defTypes = dts₀ := rfl

/-- The table's 64 bytes (16 little-endian `i32`s). -/
def bytes₀ : List UInt8 :=
  [0, 0, 0, 0, 8, 0, 0, 0, 4, 0, 0, 0, 12, 0, 0, 0, 2, 0, 0, 0, 10, 0, 0, 0, 6, 0, 0, 0, 14, 0,
    0, 0, 1, 0, 0, 0, 9, 0, 0, 0, 5, 0, 0, 0, 13, 0, 0, 0, 3, 0, 0, 0, 11, 0, 0, 0, 7, 0, 0, 0, 15,
    0, 0, 0]

/-- The fresh instance. -/
def inst₀ : ModuleInst :=
  { types := dts₀, funcs := [0, 1], globals := [0, 1], datas := [0],
    exports := [⟨"reverse", .func 0⟩] }

/-- The fresh store. -/
noncomputable def s₀ : Store :=
  { funcs := [.wasm ⟨[.ofFunc ⟨[.num .i32], [.num .i32]⟩], 0⟩ inst₀ Lifted.func0,
      .wasm ⟨g₀, 2⟩ inst₀ Lifted.func1],
    globals := [⟨⟨.var, .ref ⟨true, .def_ ⟨g₀, 1⟩⟩⟩, .ref .null⟩, ⟨⟨.var, .num .i32⟩, .i32 0⟩],
    datas := [⟨bytes₀⟩] }

theorem alloc_eq : alloc₀ = (s₀, inst₀) := rfl

/-- The preparation: both global initializers evaluate at once, allocating nothing. -/
theorem prepareVals_eq : prepareVals 4 {} Lifted.module [] =
    some ({ globals := [⟨⟨.var, .ref ⟨true, .def_ ⟨g₀, 1⟩⟩⟩, .ref .null⟩,
      ⟨⟨.var, .num .i32⟩, .i32 0⟩] }, gvals₀, [], []) := by
  rfl

theorem instance_self (H : HostSem) : Instance Lifted.module H alloc₀.1 alloc₀.2 :=
  instance_of_prepared rfl prepareVals_eq (by rw [initCode_nil, List.map_nil])

theorem instance_eq {H : HostSem} {s : Store} {inst : ModuleInst}
    (h : Instance Lifted.module H s inst) : (s, inst) = alloc₀ := by
  obtain ⟨rfl, hrun⟩ := instance_prepared prepareVals_eq h
  rw [initCode_nil, List.map_nil] at hrun
  have := steps_nil hrun
  simp only [Config.mk.injEq] at this
  rw [this.1]

/-- The 4-bit reversal of a value's low nibble. -/
def rev4 (n : BitVec 32) : BitVec 32 :=
  ((n &&& 1#32) <<< 3) ||| ((n &&& 2#32) <<< 1) ||| ((n &&& 4#32) >>> 1) ||| ((n &&& 8#32) >>> 3)

/-- The table the initializer builds, as the stepper holds it. -/
def tbl₀ : List FieldVal :=
  [.val (.i32 0#32), .val (.i32 8#32), .val (.i32 4#32), .val (.i32 12#32), .val (.i32 2#32),
    .val (.i32 10#32), .val (.i32 6#32), .val (.i32 14#32), .val (.i32 1#32), .val (.i32 9#32),
    .val (.i32 5#32), .val (.i32 13#32), .val (.i32 3#32), .val (.i32 11#32), .val (.i32 7#32),
    .val (.i32 15#32)]

theorem nibble_lt (y : BitVec 32) : (iand y 15#32).toNat < 16 := by
  simp only [iand, BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem top_lt (x : BitVec 32) : (ishrU x 28#32).toNat < 16 := by
  simp only [ishrU, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow]
  have := x.isLt
  omega

theorem ble16 {n : Nat} (h : n < 16) : Nat.ble 16 n = false := by
  cases hb : Nat.ble 16 n
  · rfl
  · rw [Nat.ble_eq] at hb; omega

/-- Reading the table (as the walk computes it) at an index below 16 gives its reversal. -/
theorem tbl_get {n : BitVec 32} (h : n.toNat < 16) :
    [FieldVal.val (.i32 0#32), .val (.i32 8#32), .val (.i32 4#32), .val (.i32 12#32),
      .val (.i32 2#32), .val (.i32 10#32), .val (.i32 6#32), .val (.i32 14#32), .val (.i32 1#32),
      .val (.i32 9#32), .val (.i32 5#32), .val (.i32 13#32), .val (.i32 3#32), .val (.i32 11#32),
      .val (.i32 7#32), .val (.i32 15#32)][n.toNat]? = some (.val (.i32 (rev4 n))) := by
  have htab : ∀ k, k < 16 → tbl₀[k]? = some (.val (.i32 (rev4 (BitVec.ofNat 32 k)))) := by
    decide
  have hk := htab _ h
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hk

/-- What `reverse` computes: the eight nibbles' reversals, each moved to its mirrored place. -/
def compose (x : BitVec 32) : BitVec 32 :=
  ior (ior (ior (ior (ior (ior (ior (ishl (rev4 (iand (ishrS x 24#32) 15#32)) 4#32)
    (rev4 (ishrU x 28#32))) (ishl (rev4 (iand (ishrS x 20#32) 15#32)) 8#32))
    (ishl (rev4 (iand (ishrS x 16#32) 15#32)) 12#32))
    (ishl (rev4 (iand (ishrS x 12#32) 15#32)) 16#32))
    (ishl (rev4 (iand (ishrS x 8#32) 15#32)) 20#32))
    (ishl (rev4 (iand (ishrS x 4#32) 15#32)) 24#32))
    (ishl (rev4 (iand x 15#32)) 28#32)

set_option maxHeartbeats 4000000 in
/-- The composition is the bit reversal (bit by bit, no decision procedure). -/
theorem compose_eq (x : BitVec 32) : compose x = x.reverse := by
  simp only [compose, rev4, ior, iand,
    ishl_eq _ _ (by decide : (4#32 : BitVec 32).toNat < 32),
    ishl_eq _ _ (by decide : (8#32 : BitVec 32).toNat < 32),
    ishl_eq _ _ (by decide : (12#32 : BitVec 32).toNat < 32),
    ishl_eq _ _ (by decide : (16#32 : BitVec 32).toNat < 32),
    ishl_eq _ _ (by decide : (20#32 : BitVec 32).toNat < 32),
    ishl_eq _ _ (by decide : (24#32 : BitVec 32).toNat < 32),
    ishl_eq _ _ (by decide : (28#32 : BitVec 32).toNat < 32),
    ishrU_eq _ _ (by decide : (28#32 : BitVec 32).toNat < 32),
    ishrS_eq _ _ (by decide : (24#32 : BitVec 32).toNat < 32),
    ishrS_eq _ _ (by decide : (20#32 : BitVec 32).toNat < 32),
    ishrS_eq _ _ (by decide : (16#32 : BitVec 32).toNat < 32),
    ishrS_eq _ _ (by decide : (12#32 : BitVec 32).toNat < 32),
    ishrS_eq _ _ (by decide : (8#32 : BitVec 32).toNat < 32),
    ishrS_eq _ _ (by decide : (4#32 : BitVec 32).toNat < 32)]
  ext i hi
  interval_cases i <;> simp [BitVec.getMsbD, BitVec.getElem_reverse, BitVec.getElem_sshiftRight,
    BitVec.getElem_ushiftRight, BitVec.getElem_shiftLeft, BitVec.getElem_or, BitVec.getElem_and]

set_option maxRecDepth 20000 in
/-- The call on a fresh instance, for every `x`: the initializer builds the table on the heap
(the `if` takes the uninitialized branch), the eight lookups follow, `reverse` returns. -/
theorem run_eq (x : BitVec 32) :
    ∃ s', runDet 300 (invokeConfig s₀ 0 [.i32 x]) =
      some ⟨s', ⟨[], {}⟩, vals [.i32 (compose x)]⟩ := by
  simp (config := { bitVecOfNat := true, maxSteps := 4000000, decide := true }) only [wasm_step,
    invokeConfig,
    s₀, inst₀, dts₀, g₀,
    Lifted.func0, Lifted.func1, compose, bytes₀, Num.ieqz, Num.bool, decide_true,
    decide_false, ite_true, ite_false, BitVec.toNat_ofNat, List.range, List.range.loop,
    List.mapM_cons, List.mapM_nil, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
    List.take_zero, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
    ble16, tbl_get, nibble_lt, top_lt, UInt8.reduceToNat, Nat.reduceMul, Nat.reduceAdd,
    Option.some.injEq, Config.mk.injEq, exists_eq', and_true]

theorem r1_holds : r1 := by
  intro x
  refine ⟨fun H => ⟨_, _, instance_self H⟩, ?_⟩
  intro H s inst h
  have ha := instance_eq h
  rw [alloc_eq] at ha
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha
  obtain ⟨s', hr⟩ := run_eq x
  refine ⟨0, rfl, ⟨_, ⟨[.num .i32], [.num .i32]⟩, rfl, rfl, .cons trivial .nil⟩, ?_⟩
  exact must_returned_of_runDet hr (show [Val.i32 (compose x)] = [Val.i32 x.reverse] by
    rw [compose_eq])

/-- Every 32-bit input is in the claim's domain (`0` witnesses it). -/
@[fva_witness r1] theorem r1_domain : fva_obligation% r1 := ⟨0, trivial⟩

end Subjects.JavaReverse
