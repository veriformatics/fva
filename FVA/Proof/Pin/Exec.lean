import FVA.Impl.Exec.Machine

/-!
# Execution and numeric helpers, pinned

Concrete cases of behavior the U3/U4 contracts specify that no other proof or official test
fixes (U12 survivors: reviewer-8 F2–F7).
-/

namespace FVA.Wasm.Exec.Pin

open FVA.Wasm.Num

/-- U3 I2: with no NaN input, the result is the positive canonical NaN. -/
theorem nanOf_default : Impl.nanOf f32fmt [] = .nan false f32fmt.canon := rfl

private def tt : TableType := { limits := { min := 0, max := none }, elem := .funcref }

/-- U4 S5 (Wasm 2.0 §4.5.3): imported table addresses precede the module's own tables. -/
theorem allocModule_tables_imports_first :
    (allocModule { tables := [{ type := tt, elem := [] }] }
      { imports := [{ module := "env", name := "t", desc := .table tt }],
        tables := [{ type := tt, init := [] }] }
      [.table 0] [] [.null] []).2.tables = [0, 1] := rfl

/-- U4 S5: active and declarative element segments initialize before data segments. -/
theorem initCode_elems_first :
    (initCode
      { mems := [{ min := 1, max := none }]
        elems := [{ type := .funcref, init := [], mode := .declarative }]
        datas := [{ init := [7], mode := .active 0 [.iconst .w32 0] }] }).head? =
      some (.elemDrop 0) := rfl

/-- U4: a nullable reference-typed local starts as the null reference; a non-null one unset
(3.0 `$default_`). -/
theorem default_ref : (ValType.ref .funcref).default = some (.ref .null) := rfl

theorem default_ref_nonNull : (ValType.ref ⟨false, .abs .func⟩).default = none := rfl

/-- Wasm 2.0 `growmem`: growing to exactly `2^16` pages succeeds. -/
theorem grow_to_limit :
    (MemInst.grow { pages := 65535, max := none, byte := fun _ => 0 } 1).map MemInst.pages =
      some 65536 := rfl

/-- Wasm 2.0 `ref.is_null`: a null reference is null. -/
theorem isNull_null : Ref.isNull .null = true := rfl

/-- Wasm 2.0 `ictz`: an odd number has no trailing zero bits. -/
theorem ictz_one : ictz (1 : BitVec 32) = 0 := rfl

/-- Wasm 2.0 `growtable`: growing a table to `2^32` elements fails. -/
theorem tableGrow_limit :
    TableInst.grow { type := tt, elem := [] } (2 ^ 32) .null = none := rfl

private def throwNull : Machine.MState :=
  { store := { base := {}, mems := [] }, frame := ⟨[], {}⟩, stack := [.ref .null],
    code := [.plain .throwRef], ctl := [] }

private def tailCall : Machine.MState :=
  { store := { base := {}, mems := [] }, frame := ⟨[], {}⟩, stack := [],
    code := [.returnInvoke 0], ctl := [] }

/-- U28d I6 (`uniq` = the reference stepper's uniqueness on a stepping redex): `throw_ref` on null
is one trap step, no choice point (consultant-24 on review row M1). -/
theorem uniq_throwRef_null : Machine.MState.uniq true throwNull = true := rfl

/-- U28d I6 + I4: a tail call (`returnInvoke`) is one step, no choice point (consultant-24 on
review row M1). -/
theorem uniq_returnInvoke : Machine.MState.uniq true tailCall = true := rfl

end FVA.Wasm.Exec.Pin
