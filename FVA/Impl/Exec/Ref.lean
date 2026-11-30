import FVA.Spec.Exec.Step
import FVA.Spec.Exec.Instantiate
import FVA.Impl.Numerics.Float
import FVA.Impl.TypeEq
import FVA.Impl.Sub

/-!
# Reference stepper (verified implementation)

A deterministic, executable reading of `Step` on spec configurations: `seq` finds the first
non-value of an instruction sequence (descending into labels, frames and handlers) and applies
the rule the spec gives there. Where the spec allows a choice, the stepper picks one allowed
result: the verified float operators (`FVA.Impl.Numerics`), growth when it fits, no host call (a
host call is `stuck`), and a thrown exception unwound one enclosing layer per step. Signals
`br`/`ret`/`retInvoke`/`thrown` carry a pending branch, return, tail call or exception up to the
label, frame or handler that resolves it. Structural recursion keeps it kernel-evaluable.
`FVA.Proof.Exec` proves every `step` it returns is a `Step`.
-/

namespace FVA.Wasm.Exec.Ref

open FVA.Wasm FVA.Wasm.Num

/-- `Val.instr⁻¹`: the value a canonical constant denotes. -/
def toVal : AInstr → Option Val
  | .plain (.iconst .w32 n) => bif Nat.blt n (2 ^ 32) then some (.i32 (BitVec.ofNat 32 n)) else none
  | .plain (.iconst .w64 n) => bif Nat.blt n (2 ^ 64) then some (.i64 (BitVec.ofNat 64 n)) else none
  | .plain (.fconst .w32 n) => bif Nat.blt n (2 ^ 32) then some (.f32 (BitVec.ofNat 32 n)) else none
  | .plain (.fconst .w64 n) => bif Nat.blt n (2 ^ 64) then some (.f64 (BitVec.ofNat 64 n)) else none
  | .refNullAddr => some (.ref .null)
  | .refFuncAddr a => some (.ref (.func a))
  | .refExternAddr v => some (.ref (.extern v))
  | .refAnyAddr v => some (.ref (.any v))
  | .refExnAddr a => some (.ref (.exn a))
  | _ => none

/-- The impl's float unary operator. -/
def implUn (F : FloatFormat) : FUnOp → FVal → FVal
  | .abs, z => fabs z
  | .neg, z => fneg z
  | .sqrt, z => Impl.fsqrt F z
  | .ceil, z => Impl.fceil F z
  | .floor, z => Impl.ffloor F z
  | .trunc, z => Impl.ftrunc F z
  | .nearest, z => Impl.fnearest F z

/-- The impl's float binary operator. -/
def implBin (F : FloatFormat) : FBinOp → FVal → FVal → FVal
  | .add, a, b => Impl.fadd F a b
  | .sub, a, b => Impl.fsub F a b
  | .mul, a, b => Impl.fmul F a b
  | .div, a, b => Impl.fdiv F a b
  | .min, a, b => Impl.fmin F a b
  | .max, a, b => Impl.fmax F a b
  | .copysign, a, b => fcopysign a b

/-- The impl's float comparison. -/
def implRel (F : FloatFormat) : FRelOp → FVal → FVal → BitVec 32
  | .eq, a, b => Impl.feq a b
  | .ne, a, b => Impl.fne a b
  | .lt, a, b => Impl.flt F a b
  | .gt, a, b => Impl.fgt F a b
  | .le, a, b => Impl.fle F a b
  | .ge, a, b => Impl.fge F a b

/-- `trunc_sx` by the impl. -/
def implTrunc (F : FloatFormat) (N : Nat) : Sx → FVal → Option Val
  | .u, z => (Impl.ftruncU F N z).bind (intVal N)
  | .s, z => (Impl.ftruncS F N z).bind (intVal N)

/-- `trunc_sat_sx` by the impl. -/
def implTruncSat (F : FloatFormat) (N : Nat) : Sx → FVal → Option Val
  | .u, z => intVal N (Impl.ftruncSatU F N z)
  | .s, z => intVal N (Impl.ftruncSatS F N z)

/-- `convert_sx` by the impl. -/
def implConvert (F : FloatFormat) {M : Nat} : Sx → BitVec M → FVal
  | .u, i => Impl.fconvertU F i
  | .s, i => Impl.fconvertS F i

/-- The numeric result the stepper picks (an element of `numResults`); `none` when the instruction
does not apply to the operands (bottom of the stack first). -/
def numStep : Instr → List Val → Option (Option Val)
  | .iunop .w32 op, [.i32 a] => some (some (.i32 (iunop op a)))
  | .iunop .w64 op, [.i64 a] => some (some (.i64 (iunop op a)))
  | .ibinop .w32 op, [.i32 a, .i32 b] => some ((ibinop op a b).map .i32)
  | .ibinop .w64 op, [.i64 a, .i64 b] => some ((ibinop op a b).map .i64)
  | .itestEqz .w32, [.i32 a] => some (some (.i32 (ieqz a)))
  | .itestEqz .w64, [.i64 a] => some (some (.i32 (ieqz a)))
  | .irelop .w32 op, [.i32 a, .i32 b] => some (some (.i32 (irelop op a b)))
  | .irelop .w64 op, [.i64 a, .i64 b] => some (some (.i32 (irelop op a b)))
  | .funop .w32 op, [.f32 a] => some (r32 (implUn f32fmt op (ofBits f32fmt a)))
  | .funop .w64 op, [.f64 a] => some (r64 (implUn f64fmt op (ofBits f64fmt a)))
  | .fbinop .w32 op, [.f32 a, .f32 b] =>
    some (r32 (implBin f32fmt op (ofBits f32fmt a) (ofBits f32fmt b)))
  | .fbinop .w64 op, [.f64 a, .f64 b] =>
    some (r64 (implBin f64fmt op (ofBits f64fmt a) (ofBits f64fmt b)))
  | .frelop .w32 op, [.f32 a, .f32 b] =>
    some (some (.i32 (implRel f32fmt op (ofBits f32fmt a) (ofBits f32fmt b))))
  | .frelop .w64 op, [.f64 a, .f64 b] =>
    some (some (.i32 (implRel f64fmt op (ofBits f64fmt a) (ofBits f64fmt b))))
  | .cvtop .wrap, [.i64 a] => some (some (.i32 (wrap a)))
  | .cvtop (.extend .u), [.i32 a] => some (some (.i64 (extendU a)))
  | .cvtop (.extend .s), [.i32 a] => some (some (.i64 (extendS a)))
  | .cvtop (.trunc .w32 .w32 sx), [.f32 a] => some (implTrunc f32fmt 32 sx (ofBits f32fmt a))
  | .cvtop (.trunc .w32 .w64 sx), [.f64 a] => some (implTrunc f64fmt 32 sx (ofBits f64fmt a))
  | .cvtop (.trunc .w64 .w32 sx), [.f32 a] => some (implTrunc f32fmt 64 sx (ofBits f32fmt a))
  | .cvtop (.trunc .w64 .w64 sx), [.f64 a] => some (implTrunc f64fmt 64 sx (ofBits f64fmt a))
  | .cvtop (.truncSat .w32 .w32 sx), [.f32 a] =>
    some (implTruncSat f32fmt 32 sx (ofBits f32fmt a))
  | .cvtop (.truncSat .w32 .w64 sx), [.f64 a] =>
    some (implTruncSat f64fmt 32 sx (ofBits f64fmt a))
  | .cvtop (.truncSat .w64 .w32 sx), [.f32 a] =>
    some (implTruncSat f32fmt 64 sx (ofBits f32fmt a))
  | .cvtop (.truncSat .w64 .w64 sx), [.f64 a] =>
    some (implTruncSat f64fmt 64 sx (ofBits f64fmt a))
  | .cvtop (.convert .w32 .w32 sx), [.i32 a] => some (r32 (implConvert f32fmt sx a))
  | .cvtop (.convert .w32 .w64 sx), [.i64 a] => some (r32 (implConvert f32fmt sx a))
  | .cvtop (.convert .w64 .w32 sx), [.i32 a] => some (r64 (implConvert f64fmt sx a))
  | .cvtop (.convert .w64 .w64 sx), [.i64 a] => some (r64 (implConvert f64fmt sx a))
  | .cvtop .demote, [.f64 a] => some (r32 (Impl.fdemote (ofBits f64fmt a)))
  | .cvtop .promote, [.f32 a] => some (r64 (Impl.fpromote (ofBits f32fmt a)))
  | .cvtop (.reinterpret .w32 true), [.f32 a] => some (some (.i32 a))
  | .cvtop (.reinterpret .w64 true), [.f64 a] => some (some (.i64 a))
  | .cvtop (.reinterpret .w32 false), [.i32 a] => some (some (.f32 a))
  | .cvtop (.reinterpret .w64 false), [.i64 a] => some (some (.f64 a))
  | _, _ => none

/-- The memory of the frame's instance. -/
def mem0 (s : Store) (f : Frame) : Option (Nat × MemInst) :=
  match f.inst.mems[0]? with
  | some a => (s.mems[a]?).map (a, ·)
  | none => none

/-- The table `x` of the frame's instance. -/
def tableAt (s : Store) (f : Frame) (x : Nat) : Option (Nat × TableInst) :=
  match f.inst.tables[x]? with
  | some a => (s.tables[a]?).map (a, ·)
  | none => none

/-- `call_indirect x y` on index `i`: the callee address, if the spec's checks pass. -/
def callTarget (s : Store) (f : Frame) (x y : Nat) (i : BitVec 32) : Option Nat :=
  match tableAt s f x, f.inst.types[y]? with
  | some (_, t), some dt => match t.elem[i.toNat]? with
    | some (.func a) => match s.funcs[a]? with
      | some fi => bif Valid.Check.defSub dt fi.type then some a else none
      | none => none
    | _ => none
  | _, _ => none

/-- `Val.HasType s (.ref r) (.ref t)` decided (3.0 `Ref_ok` + subsumption): a test's or cast's
runtime check. -/
def refHasType (s : Store) (r : Ref) (t : RefType) : Bool :=
  match r with
  | .null => t.null
  | .func a => match s.funcs[a]? with
    | some fi => Valid.Check.subType (.ref ⟨false, .def_ fi.type⟩) (.ref t)
    | none => false
  | .any v => match v.heapType s with
    | some h => Valid.Check.subType (.ref ⟨false, h⟩) (.ref t)
    | none => false
  | .extern v => (v.heapType s).isSome && HeapType.beq t.heap (.abs .extern)
  | .exn a => Nat.blt a s.exns.length && HeapType.beq t.heap (.abs .exn)

/-- The stepper's result: store, frame, remaining stack, produced instructions. -/
abbrev StepRes := Option (Store × Frame × List Val × List AInstr)

/-- `array.fill x` on array address `a` (3.0 `4.3`): the bounds before any write, then one
element per step; a dangling address has no rule. -/
def arrayFillStep (s : Store) (f : Frame) (x a : Nat) (i : BitVec 32) (v : Val) (n : BitVec 32)
    (stk : List Val) : StepRes :=
  (s.heap.arrays[a]?).map fun ai =>
    bif Nat.blt ai.elems.length (i.toNat + n.toNat) then (s, f, stk, [.trap])
    else bif Nat.beq n.toNat 0 then (s, f, stk, [])
    else (s, f, stk, [.refAnyAddr (.array a), (Val.i32 i).instr, v.instr, .plain (.arraySet x),
      .refAnyAddr (.array a), vi32 (i.toNat + 1), v.instr, vi32 (n.toNat - 1),
      .plain (.arrayFill x)])

/-- Whether an existing array lacks `n` elements from `i` (`false` for a dangling address). -/
def lacks (o : Option ArrayInst) (i n : BitVec 32) : Bool := match o with
  | some ai => Nat.blt ai.elems.length (i.toNat + n.toNat)
  | none => false

/-- `array.copy x₁ x₂` from array `a₂` at `i₂` to array `a₁` at `i₁` (3.0 `4.3`): either bound
traps before any write; then one element per step, forward when the destination is not after
the source, else backward. -/
def arrayCopyStep (s : Store) (f : Frame) (x₁ x₂ a₁ : Nat) (i₁ : BitVec 32) (a₂ : Nat)
    (i₂ n : BitVec 32) (stk : List Val) : StepRes :=
  bif lacks s.heap.arrays[a₁]? i₁ n || lacks s.heap.arrays[a₂]? i₂ n then some (s, f, stk, [.trap])
  else match s.heap.arrays[a₁]?, s.heap.arrays[a₂]? with
    | some _, some _ => bif Nat.beq n.toNat 0 then some (s, f, stk, []) else
      match (f.inst.types[x₂]?).bind (·.comp) with
      | some (.array ft) => some (s, f, stk, bif Nat.ble i₁.toNat i₂.toNat then
          [.refAnyAddr (.array a₁), (Val.i32 i₁).instr, .refAnyAddr (.array a₂),
            (Val.i32 i₂).instr, .plain (.arrayGet ft.storage.sx x₂), .plain (.arraySet x₁),
            .refAnyAddr (.array a₁), vi32 (i₁.toNat + 1), .refAnyAddr (.array a₂),
            vi32 (i₂.toNat + 1), vi32 (n.toNat - 1), .plain (.arrayCopy x₁ x₂)]
        else
          [.refAnyAddr (.array a₁), vi32 (i₁.toNat + n.toNat - 1), .refAnyAddr (.array a₂),
            vi32 (i₂.toNat + n.toNat - 1), .plain (.arrayGet ft.storage.sx x₂),
            .plain (.arraySet x₁), .refAnyAddr (.array a₁), (Val.i32 i₁).instr,
            .refAnyAddr (.array a₂), (Val.i32 i₂).instr, vi32 (n.toNat - 1),
            .plain (.arrayCopy x₁ x₂)])
      | _ => none
    | _, _ => none

/-- `array.init_elem x y` into array `a` at `i` from element segment `y` at `j` (3.0 `4.3`). -/
def arrayInitElemStep (s : Store) (f : Frame) (x y a : Nat) (i j n : BitVec 32)
    (stk : List Val) : StepRes :=
  let e? := (f.inst.elems[y]?).bind fun ea => s.elems[ea]?
  let short := match e? with
    | some e => Nat.blt e.elem.length (j.toNat + n.toNat)
    | none => false
  bif lacks s.heap.arrays[a]? i n || short then some (s, f, stk, [.trap])
  else match s.heap.arrays[a]?, e? with
    | some _, some e => bif Nat.beq n.toNat 0 then some (s, f, stk, [])
      else (e.elem[j.toNat]?).map fun r =>
        (s, f, stk, [.refAnyAddr (.array a), (Val.i32 i).instr, (Val.ref r).instr,
          .plain (.arraySet x), .refAnyAddr (.array a), vi32 (i.toNat + 1), vi32 (j.toNat + 1),
          vi32 (n.toNat - 1), .plain (.arrayInitElem x y)])
    | _, _ => none

/-- The element field, byte width and data instance `array.init_data x y` reads. -/
def initDataSrc (s : Store) (f : Frame) (x y : Nat) : Option (FieldType × Nat × DataInst) :=
  match f.inst.types[x]? with
  | some dt => match dt.comp with
    | some (.array ft) => match ft.storage.byteWidth, f.inst.datas[y]? with
      | some w, some da => (s.datas[da]?).map fun di => (ft, w, di)
      | _, _ => none
    | _ => none
  | none => none

/-- `array.init_data x y` into array `a` at `i` from data segment `y` at byte `j` (3.0 `4.3`). -/
def arrayInitDataStep (s : Store) (f : Frame) (x y a : Nat) (i j n : BitVec 32)
    (stk : List Val) : StepRes :=
  let short := match initDataSrc s f x y with
    | some (_, w, di) => Nat.blt di.data.length (j.toNat + n.toNat * w)
    | none => false
  bif lacks s.heap.arrays[a]? i n || short then some (s, f, stk, [.trap])
  else match s.heap.arrays[a]?, initDataSrc s f x y with
    | some _, some (ft, w, di) => bif Nat.beq n.toNat 0 then some (s, f, stk, [])
      else (ft.storage.ofBytes ((di.data.drop j.toNat).take w)).map fun v =>
        (s, f, stk, [.refAnyAddr (.array a), (Val.i32 i).instr, v.instr, .plain (.arraySet x),
          .refAnyAddr (.array a), vi32 (i.toNat + 1), vi32 (j.toNat + w), vi32 (n.toNat - 1),
          .plain (.arrayInitData x y)])
    | _, _ => none

/-- One step of a P″ (GC) plain instruction: aggregates, bulk arrays, scalar, cast and
external references (3.0 `4.3`); `none` off those instructions. -/
def gcStep (s : Store) (f : Frame) (i : Instr) (stk : List Val) : StepRes :=
  match i, stk with
  -- P″: aggregates (3.0 `4.3` structure + array instructions; `x` names the frame's closed
  -- defined type, `Expand` = `DefType.comp`)
  | .structNew x, stk => match f.inst.types[x]? with
    | some dt => match dt.comp with
      | some (.struct fts) =>
        bif Nat.blt stk.length fts.length then none
        else (packFields fts (stk.take fts.length).reverse).map fun fvs =>
          (s.addStruct ⟨dt, fvs⟩, f, stk.drop fts.length,
            [.refAnyAddr (.struct s.heap.structs.length)])
      | _ => none
    | none => none
  | .structNewDefault x, stk => match f.inst.types[x]? with
    | some dt => match dt.comp with
      | some (.struct fts) =>
        (fts.mapM fun (ft : FieldType) => ft.storage.unpacked.default).map fun vs =>
          (s, f, stk, vals vs ++ [.plain (.structNew x)])
      | _ => none
    | none => none
  | .structGet _ _ _, .ref .null :: stk => some (s, f, stk, [.trap])
  | .structGet sx x i, .ref (.any (.struct a)) :: stk => match f.inst.types[x]? with
    | some dt => match dt.comp with
      | some (.struct fts) => match fts[i]?, s.heap.structs[a]? with
        | some ft, some si => (si.fields[i]?.bind (·.unpackAs ft.storage sx)).map fun v =>
          (s, f, stk, [v.instr])
        | _, _ => none
      | _ => none
    | none => none
  | .structSet _ _, _ :: .ref .null :: stk => some (s, f, stk, [.trap])
  | .structSet x i, v :: .ref (.any (.struct a)) :: stk => match f.inst.types[x]? with
    | some dt => match dt.comp with
      | some (.struct fts) => match fts[i]?, s.heap.structs[a]? with
        | some ft, some si =>
          bif Nat.blt i si.fields.length then (ft.storage.packVal v).map fun fv =>
            (s.setStruct a { si with fields := si.fields.set i fv }, f, stk, [])
          else none
        | _, _ => none
      | _ => none
    | none => none
  | .arrayNew x, .i32 n :: v :: stk =>
    some (s, f, stk, vals (List.replicate n.toNat v) ++ [.plain (.arrayNewFixed x n.toNat)])
  | .arrayNewDefault x, .i32 n :: stk => match f.inst.types[x]? with
    | some dt => match dt.comp with
      | some (.array ft) => (ft.storage.unpacked.default).map fun v =>
        (s, f, stk, vals (List.replicate n.toNat v) ++ [.plain (.arrayNewFixed x n.toNat)])
      | _ => none
    | none => none
  | .arrayNewFixed x n, stk => match f.inst.types[x]? with
    | some dt => match dt.comp with
      | some (.array ft) =>
        bif Nat.blt stk.length n then none
        else ((stk.take n).reverse.mapM ft.storage.packVal).map fun fvs =>
          (s.addArray ⟨dt, fvs⟩, f, stk.drop n, [.refAnyAddr (.array s.heap.arrays.length)])
      | _ => none
    | none => none
  | .arrayNewElem x y, .i32 n :: .i32 i :: stk => match f.inst.elems[y]? with
    | some ea => (s.elems[ea]?).map fun e =>
      bif Nat.blt e.elem.length (i.toNat + n.toNat) then (s, f, stk, [.trap])
      else (s, f, stk, vals (((e.elem.drop i.toNat).take n.toNat).map .ref) ++
        [.plain (.arrayNewFixed x n.toNat)])
    | none => none
  | .arrayNewData x y, .i32 n :: .i32 i :: stk => match f.inst.types[x]? with
    | some dt => match dt.comp with
      | some (.array ft) => match ft.storage.byteWidth, f.inst.datas[y]? with
        | some w, some da => (s.datas[da]?).bind fun di =>
          bif Nat.blt di.data.length (i.toNat + n.toNat * w) then some (s, f, stk, [.trap])
          else ((List.range n.toNat).mapM fun k =>
            ft.storage.ofBytes ((di.data.drop (i.toNat + k * w)).take w)).map fun vs =>
              (s, f, stk, vals vs ++ [.plain (.arrayNewFixed x n.toNat)])
        | _, _ => none
      | _ => none
    | none => none
  | .arrayGet _ _, .i32 _ :: .ref .null :: stk => some (s, f, stk, [.trap])
  | .arrayGet sx x, .i32 i :: .ref (.any (.array a)) :: stk => match s.heap.arrays[a]? with
    | some ai =>
      bif Nat.ble ai.elems.length i.toNat then some (s, f, stk, [.trap])
      else match f.inst.types[x]? with
        | some dt => match dt.comp with
          | some (.array ft) => (ai.elems[i.toNat]?.bind (·.unpackAs ft.storage sx)).map fun v =>
            (s, f, stk, [v.instr])
          | _ => none
        | none => none
    | none => none
  | .arraySet _, _ :: .i32 _ :: .ref .null :: stk => some (s, f, stk, [.trap])
  | .arraySet x, v :: .i32 i :: .ref (.any (.array a)) :: stk => match s.heap.arrays[a]? with
    | some ai =>
      bif Nat.ble ai.elems.length i.toNat then some (s, f, stk, [.trap])
      else match f.inst.types[x]? with
        | some dt => match dt.comp with
          | some (.array ft) => (ft.storage.packVal v).map fun fv =>
            (s.setArray a { ai with elems := ai.elems.set i.toNat fv }, f, stk, [])
          | _ => none
        | none => none
    | none => none
  | .arrayLen, .ref .null :: stk => some (s, f, stk, [.trap])
  | .arrayLen, .ref (.any (.array a)) :: stk =>
    (s.heap.arrays[a]?).map fun ai => (s, f, stk, [vi32 ai.elems.length])
  -- bulk arrays (3.0 `4.3`; a null traps first, then every bound, before any write)
  | .arrayFill _, .i32 _ :: _ :: .i32 _ :: .ref .null :: stk => some (s, f, stk, [.trap])
  | .arrayFill x, .i32 n :: v :: .i32 i :: .ref (.any (.array a)) :: stk =>
    arrayFillStep s f x a i v n stk
  | .arrayCopy _ _, .i32 _ :: .i32 _ :: .ref _ :: .i32 _ :: .ref .null :: stk =>
    some (s, f, stk, [.trap])
  | .arrayCopy _ _, .i32 _ :: .i32 _ :: .ref .null :: .i32 _ :: .ref _ :: stk =>
    some (s, f, stk, [.trap])
  | .arrayCopy x₁ x₂,
      .i32 n :: .i32 i₂ :: .ref (.any (.array a₂)) :: .i32 i₁ :: .ref (.any (.array a₁)) :: stk =>
    arrayCopyStep s f x₁ x₂ a₁ i₁ a₂ i₂ n stk
  | .arrayInitElem _ _, .i32 _ :: .i32 _ :: .i32 _ :: .ref .null :: stk =>
    some (s, f, stk, [.trap])
  | .arrayInitElem x y, .i32 n :: .i32 j :: .i32 i :: .ref (.any (.array a)) :: stk =>
    arrayInitElemStep s f x y a i j n stk
  | .arrayInitData _ _, .i32 _ :: .i32 _ :: .i32 _ :: .ref .null :: stk =>
    some (s, f, stk, [.trap])
  | .arrayInitData x y, .i32 n :: .i32 j :: .i32 i :: .ref (.any (.array a)) :: stk =>
    arrayInitDataStep s f x y a i j n stk
  -- scalar, cast + external references (3.0 `4.3`)
  | .refI31, .i32 i :: stk => some (s, f, stk, [.refAnyAddr (.i31 (i.setWidth 31))])
  | .i31Get _, .ref .null :: stk => some (s, f, stk, [.trap])
  | .i31Get sx, .ref (.any (.i31 i)) :: stk =>
    some (s, f, stk,
      [(Val.i32 (match sx with | .s => i.signExtend 32 | .u => i.setWidth 32)).instr])
  | .refEq, .ref r₂ :: .ref r₁ :: stk =>
    some (s, f, stk, [vi32 (bif decide (r₁ = r₂) then 1 else 0)])
  | .refTest rt, .ref r :: stk =>
    some (s, f, stk, [vi32 (bif refHasType s r (rt.close f.inst.types) then 1 else 0)])
  | .refCast rt, .ref r :: stk =>
    some (s, f, stk, bif refHasType s r (rt.close f.inst.types) then [(Val.ref r).instr]
      else [.trap])
  | .brOnCast l _ rt₂, .ref r :: stk =>
    some (s, f, stk, bif refHasType s r (rt₂.close f.inst.types)
      then [(Val.ref r).instr, .plain (.br l)] else [(Val.ref r).instr])
  | .brOnCastFail l _ rt₂, .ref r :: stk =>
    some (s, f, stk, bif refHasType s r (rt₂.close f.inst.types)
      then [(Val.ref r).instr] else [(Val.ref r).instr, .plain (.br l)])
  | .externConvertAny, .ref .null :: stk => some (s, f, stk, [.refNullAddr])
  | .externConvertAny, .ref (.any v) :: stk => some (s, f, stk, [.refExternAddr v])
  | .anyConvertExtern, .ref .null :: stk => some (s, f, stk, [.refNullAddr])
  | .anyConvertExtern, .ref (.extern v) :: stk => some (s, f, stk, [.refAnyAddr v])
  | _, _ => none

/-- One step of a plain instruction other than `br`/`return`, the operand stack `stk` top
first: the store, frame, remaining stack and produced instructions; `none` = no rule. -/
def instrStep (s : Store) (f : Frame) (i : Instr) (stk : List Val) :
    Option (Store × Frame × List Val × List AInstr) :=
  match i, stk with
  -- numeric
  | .iunop .., a :: stk | .itestEqz _, a :: stk | .funop .., a :: stk | .cvtop _, a :: stk =>
    (numStep i [a]).map fun r => (s, f, stk, numOut r)
  | .ibinop .., b :: a :: stk | .irelop .., b :: a :: stk | .fbinop .., b :: a :: stk
  | .frelop .., b :: a :: stk =>
    (numStep i [a, b]).map fun r => (s, f, stk, numOut r)
  -- reference
  | .refIsNull, .ref r :: stk => some (s, f, stk, [vi32 (bif r.isNull then 1 else 0)])
  | .refFunc x, stk => (f.inst.funcs[x]?).map fun a => (s, f, stk, [.refFuncAddr a])
  -- parametric
  | .drop, _ :: stk => some (s, f, stk, [])
  | .select _, .i32 c :: v₂ :: v₁ :: stk =>
    some (s, f, stk, [(bif c == 0 then v₂ else v₁).instr])
  -- variable
  | .localGet x, stk => (f.locals[x]?.join).map fun v => (s, f, stk, [v.instr])
  | .localSet x, v :: stk =>
    bif Nat.blt x f.locals.length then
      some (s, { f with locals := f.locals.set x (some v) }, stk, [])
    else none
  | .localTee x, v :: stk => some (s, f, stk, [v.instr, v.instr, .plain (.localSet x)])
  | .globalGet x, stk => match f.inst.globals[x]? with
    | some a => (s.globals[a]?).map fun g => (s, f, stk, [g.value.instr])
    | none => none
  | .globalSet x, v :: stk => match f.inst.globals[x]? with
    | some a => (s.globals[a]?).map fun g =>
      ({ s with globals := s.globals.set a { g with value := v } }, f, stk, [])
    | none => none
  -- table
  | .tableGet x, .i32 i :: stk => (tableAt s f x).map fun (_, t) =>
    match t.elem[i.toNat]? with
    | some r => (s, f, stk, [(Val.ref r).instr])
    | none => (s, f, stk, [.trap])
  | .tableSet x, .ref r :: .i32 i :: stk => (tableAt s f x).map fun (ta, t) =>
    bif Nat.blt i.toNat t.elem.length then
      (s.setTable ta { t with elem := t.elem.set i.toNat r }, f, stk, [])
    else (s, f, stk, [.trap])
  | .tableSize x, stk => (tableAt s f x).map fun (_, t) => (s, f, stk, [vi32 t.elem.length])
  | .tableGrow x, .i32 n :: .ref r :: stk => (tableAt s f x).map fun (ta, t) =>
    match t.grow n.toNat r with
    | some t' => (s.setTable ta t', f, stk, [vi32 t.elem.length])
    | none => (s, f, stk, [(Val.i32 (BitVec.ofInt 32 (-1))).instr])
  | .tableFill x, .i32 n :: .ref r :: .i32 i :: stk => (tableAt s f x).map fun (_, t) =>
    bif Nat.blt t.elem.length (i.toNat + n.toNat) then (s, f, stk, [.trap])
    else bif Nat.beq n.toNat 0 then (s, f, stk, [])
    else (s, f, stk, [(Val.i32 i).instr, (Val.ref r).instr, .plain (.tableSet x),
      vi32 (i.toNat + 1), (Val.ref r).instr, vi32 (n.toNat - 1), .plain (.tableFill x)])
  | .tableCopy x y, .i32 n :: .i32 s' :: .i32 d :: stk =>
    match tableAt s f x, tableAt s f y with
    | some (_, tx), some (_, ty) =>
      bif Nat.blt ty.elem.length (s'.toNat + n.toNat) || Nat.blt tx.elem.length (d.toNat + n.toNat)
      then some (s, f, stk, [.trap])
      else bif Nat.beq n.toNat 0 then some (s, f, stk, [])
      else bif Nat.ble d.toNat s'.toNat then
        some (s, f, stk, [(Val.i32 d).instr, (Val.i32 s').instr, .plain (.tableGet y),
          .plain (.tableSet x), vi32 (d.toNat + 1), vi32 (s'.toNat + 1), vi32 (n.toNat - 1),
          .plain (.tableCopy x y)])
      else some (s, f, stk, [vi32 (d.toNat + n.toNat - 1), vi32 (s'.toNat + n.toNat - 1),
          .plain (.tableGet y), .plain (.tableSet x), (Val.i32 d).instr, (Val.i32 s').instr,
          vi32 (n.toNat - 1), .plain (.tableCopy x y)])
    | _, _ => none
  | .tableInit x y, .i32 n :: .i32 s' :: .i32 d :: stk =>
    match tableAt s f x, f.inst.elems[y]? with
    | some (_, t), some ea => (s.elems[ea]?).map fun e =>
      bif Nat.blt e.elem.length (s'.toNat + n.toNat) || Nat.blt t.elem.length (d.toNat + n.toNat)
      then (s, f, stk, [.trap])
      else bif Nat.beq n.toNat 0 then (s, f, stk, [])
      else match e.elem[s'.toNat]? with
        | some r => (s, f, stk, [(Val.i32 d).instr, (Val.ref r).instr, .plain (.tableSet x),
            vi32 (d.toNat + 1), vi32 (s'.toNat + 1), vi32 (n.toNat - 1), .plain (.tableInit x y)])
        | none => (s, f, stk, [.trap])
    | _, _ => none
  | .elemDrop x, stk => match f.inst.elems[x]? with
    | some a => (s.elems[a]?).map fun e =>
      ({ s with elems := s.elems.set a { e with elem := [] } }, f, stk, [])
    | none => none
  -- memory
  | .load t m, .i32 i :: stk => (mem0 s f).map fun (_, mem) =>
    let ea := i.toNat + m.offset
    bif Nat.blt mem.size (ea + t.bytes) then (s, f, stk, [.trap])
    else (s, f, stk, [(t.val (mem.read ea t.bytes)).instr])
  | .loadPacked w p sx m, .i32 i :: stk => (mem0 s f).map fun (_, mem) =>
    let ea := i.toNat + m.offset
    bif Nat.blt mem.size (ea + p.bits / 8) then (s, f, stk, [.trap])
    else (s, f, stk, [(packedVal w p.bits sx (mem.read ea (p.bits / 8))).instr])
  | .store t m, v :: .i32 i :: stk => match mem0 s f, v.numBits t with
    | some (a, mem), some c =>
      let ea := i.toNat + m.offset
      bif Nat.blt mem.size (ea + t.bytes) then some (s, f, stk, [.trap])
      else some (s.setMem a (mem.write ea t.bytes c), f, stk, [])
    | _, _ => none
  | .storePacked w p m, v :: .i32 i :: stk => match mem0 s f, v.intBits w with
    | some (a, mem), some c =>
      let ea := i.toNat + m.offset
      bif Nat.blt mem.size (ea + p.bits / 8) then some (s, f, stk, [.trap])
      else some (s.setMem a (mem.write ea (p.bits / 8) c), f, stk, [])
    | _, _ => none
  | .memorySize, stk => (mem0 s f).map fun (_, mem) => (s, f, stk, [vi32 mem.pages])
  | .memoryGrow, .i32 n :: stk => (mem0 s f).map fun (a, mem) =>
    match mem.grow n.toNat with
    | some mem' => (s.setMem a mem', f, stk, [vi32 mem.pages])
    | none => (s, f, stk, [(Val.i32 (BitVec.ofInt 32 (-1))).instr])
  | .memoryFill, .i32 n :: v :: .i32 d :: stk => (mem0 s f).map fun (_, mem) =>
    bif Nat.blt mem.size (d.toNat + n.toNat) then (s, f, stk, [.trap])
    else bif Nat.beq n.toNat 0 then (s, f, stk, [])
    else (s, f, stk, [(Val.i32 d).instr, v.instr, .plain (.storePacked .w32 .p8 ⟨0, 0⟩),
      vi32 (d.toNat + 1), v.instr, vi32 (n.toNat - 1), .plain .memoryFill])
  | .memoryCopy, .i32 n :: .i32 s' :: .i32 d :: stk => (mem0 s f).map fun (_, mem) =>
    bif Nat.blt mem.size (s'.toNat + n.toNat) || Nat.blt mem.size (d.toNat + n.toNat) then
      (s, f, stk, [.trap])
    else bif Nat.beq n.toNat 0 then (s, f, stk, [])
    else bif Nat.ble d.toNat s'.toNat then
      (s, f, stk, [(Val.i32 d).instr, (Val.i32 s').instr,
        .plain (.loadPacked .w32 .p8 .u ⟨0, 0⟩), .plain (.storePacked .w32 .p8 ⟨0, 0⟩),
        vi32 (d.toNat + 1), vi32 (s'.toNat + 1), vi32 (n.toNat - 1), .plain .memoryCopy])
    else (s, f, stk, [vi32 (d.toNat + n.toNat - 1), vi32 (s'.toNat + n.toNat - 1),
        .plain (.loadPacked .w32 .p8 .u ⟨0, 0⟩), .plain (.storePacked .w32 .p8 ⟨0, 0⟩),
        (Val.i32 d).instr, (Val.i32 s').instr, vi32 (n.toNat - 1), .plain .memoryCopy])
  | .memoryInit x, .i32 n :: .i32 s' :: .i32 d :: stk =>
    match mem0 s f, f.inst.datas[x]? with
    | some (_, mem), some da => (s.datas[da]?).map fun di =>
      bif Nat.blt di.data.length (s'.toNat + n.toNat) || Nat.blt mem.size (d.toNat + n.toNat)
      then (s, f, stk, [.trap])
      else bif Nat.beq n.toNat 0 then (s, f, stk, [])
      else match di.data[s'.toNat]? with
        | some b => (s, f, stk, [(Val.i32 d).instr, vi32 b.toNat,
            .plain (.storePacked .w32 .p8 ⟨0, 0⟩), vi32 (d.toNat + 1), vi32 (s'.toNat + 1),
            vi32 (n.toNat - 1), .plain (.memoryInit x)])
        | none => (s, f, stk, [.trap])
    | _, _ => none
  | .dataDrop x, stk => match f.inst.datas[x]? with
    | some a => (s.datas[a]?).map fun _ =>
      ({ s with datas := s.datas.set a { data := [] } }, f, stk, [])
    | none => none
  -- control
  | .nop, stk => some (s, f, stk, [])
  | .unreachable, stk => some (s, f, stk, [.trap])
  | .block bt body, stk => (bt.expand f).bind fun ft =>
    let m := ft.params.length
    bif Nat.blt stk.length m then none
    else some (s, f, stk.drop m,
      [.label ft.results.length [] (vals (stk.take m).reverse ++ body.map .plain)])
  | .loop bt body, stk => (bt.expand f).bind fun ft =>
    let m := ft.params.length
    bif Nat.blt stk.length m then none
    else some (s, f, stk.drop m,
      [.label m [.loop bt body] (vals (stk.take m).reverse ++ body.map .plain)])
  | .if_ bt thn els, .i32 c :: stk =>
    some (s, f, stk, [.plain (.block bt (bif c == 0 then els else thn))])
  | .brIf l, .i32 c :: stk => some (s, f, stk, bif c == 0 then [] else [.plain (.br l)])
  | .brTable ls l, .i32 i :: stk => some (s, f, stk, [.plain (.br (ls[i.toNat]?.getD l))])
  | .call x, stk => (f.inst.funcs[x]?).map fun a => (s, f, stk, [.invoke a])
  | .callIndirect x y, .i32 i :: stk => some (s, f, stk, match callTarget s f x y i with
    | some a => [.invoke a]
    | none => [.trap])
  -- last, keeping the earlier alternatives' case numbers (`fun_cases` proofs)
  | .refNull _, stk => some (s, f, stk, [.refNullAddr])
  -- P′: exceptions, tail calls, typed function references (3.0 `4.3`)
  | .tryTable bt cs body, stk => (bt.expand f).bind fun ft =>
    let m := ft.params.length
    bif Nat.blt stk.length m then none
    else some (s, f, stk.drop m, [.handler ft.results.length cs
      [.label ft.results.length [] (vals (stk.take m).reverse ++ body.map .plain)]])
  | .throw x, stk => match f.inst.tags[x]? with
    | some ta => match s.tags[ta]? with
      | some ti => (ti.type.expand).bind fun ft =>
        let m := ft.params.length
        bif !ft.results.isEmpty || Nat.blt stk.length m then none
        else some ({ s with exns := s.exns ++ [⟨ta, (stk.take m).reverse⟩] }, f, stk.drop m,
          throwing s.exns.length)
      | none => none
    | none => none
  | .returnCall x, stk => (f.inst.funcs[x]?).map fun a => (s, f, stk, [.returnInvoke a])
  | .returnCallRef _, .ref (.func a) :: stk => some (s, f, stk, [.returnInvoke a])
  | .returnCallRef _, .ref .null :: stk => some (s, f, stk, [.trap])
  | .returnCallIndirect x y, .i32 i :: stk => some (s, f, stk, match callTarget s f x y i with
    | some a => [.returnInvoke a]
    | none => [.trap])
  | .callRef _, .ref (.func a) :: stk => some (s, f, stk, [.invoke a])
  | .callRef _, .ref .null :: stk => some (s, f, stk, [.trap])
  | .refAsNonNull, .ref r :: stk =>
    some (s, f, stk, bif r.isNull then [.trap] else [(Val.ref r).instr])
  | .brOnNull l, .ref r :: stk =>
    some (s, f, stk, bif r.isNull then [.plain (.br l)] else [(Val.ref r).instr])
  | .brOnNonNull l, .ref r :: stk =>
    some (s, f, stk, bif r.isNull then [] else [(Val.ref r).instr, .plain (.br l)])
  -- P″ instructions: `gcStep` (a separate match keeps `instrStep.fun_cases` inside the
  -- default heartbeat budget, which its generation always uses)
  | i, stk => gcStep s f i stk

/-- Handler clause `c` on exception `a` (3.0 `throw_ref-handler-catch*`): the sequence replacing
the handler, or `none` when a tagged clause does not take `a` (`throw_ref-handler-next`). -/
def catchStep (s : Store) (f : Frame) (a : Nat) : Catch → Option (List AInstr)
  | .tag x l => match s.exns[a]?, f.inst.tags[x]? with
    | some e, some ta => bif ta == e.tag then some (vals e.fields ++ [.plain (.br l)]) else none
    | _, _ => none
  | .tagRef x l => match s.exns[a]?, f.inst.tags[x]? with
    | some e, some ta =>
      bif ta == e.tag then some (vals e.fields ++ [.refExnAddr a, .plain (.br l)]) else none
    | _, _ => none
  | .all l => some [.plain (.br l)]
  | .allRef l => some [.refExnAddr a, .plain (.br l)]

/-- The context of a host call: the values + code around it, the labels and frames it sits in
(`fill` puts a sequence in its place). -/
inductive HCtx where
  | hole
  | seq (vs : List Val) (k : HCtx) (rest : List AInstr)
  | label (n : Nat) (cont : List Instr) (k : HCtx)
  | frame (n : Nat) (fi : Frame) (k : HCtx)
  | handler (n : Nat) (cs : List Catch) (k : HCtx)

/-- The sequence with `es` in the context's hole. -/
def HCtx.fill : HCtx → List AInstr → List AInstr
  | .hole, es => es
  | .seq vs k rest, es => vals vs ++ k.fill es ++ rest
  | .label n cont k, es => [.label n cont (k.fill es)]
  | .frame n fi k, es => [.frame n fi (k.fill es)]
  | .handler n cs k, es => [.handler n cs (k.fill es)]

/-- The store after a host call on `s` with outcome `o` (a divergent call keeps `s`). -/
def hostStore (s : Store) : HostOutcome → Store
  | .returned s' _ | .trapped s' => s'
  | .diverged => s

/-- The sequence after host call `invoke a` on `args` in context `k` has outcome `o` (a
divergent call stays in place). -/
def HCtx.result (k : HCtx) (a : Nat) (args : List Val) : HostOutcome → List AInstr
  | .returned _ vs => k.fill (vals vs)
  | .trapped _ => k.fill [.trap]
  | .diverged => k.fill (vals args ++ [.invoke a])

/-- What one attempted step yields. -/
inductive Out where
  /-- A step to this store, frame and sequence. -/
  | step (s : Store) (f : Frame) (es : List AInstr)
  /-- `br k` is next after the values `vs` (top first): resolved by the `k`-th enclosing label. -/
  | br (k : Nat) (vs : List Val)
  /-- `return` is next after the values `vs` (top first): resolved by the enclosing frame. -/
  | ret (vs : List Val)
  /-- A tail call of `a` on arguments `vs` (in order) is next: resolved by the enclosing frame. -/
  | retInvoke (a : Nat) (vs : List Val)
  /-- The sequence is exactly `throwing a`: resolved by the enclosing label or frame (one step
  each) or handler (its first clause); final at the top. -/
  | thrown (a : Nat)
  /-- Only values remain, or only `trap`. -/
  | final
  /-- `invoke a` of a host function is next, on arguments `vs` (in order), in context `k`. -/
  | host (a : Nat) (vs : List Val) (k : HCtx)
  /-- No rule applies (invalid code). -/
  | stuck

/-- `[trap]`. -/
def isTrapOnly : List AInstr → Bool
  | [.trap] => true
  | _ => false

mutual
/-- Step the first non-value of `es`; `vs` = the values before it (top first). -/
def seq (s : Store) (f : Frame) (vs : List Val) : List AInstr → Out
  | [] => .final
  | e :: rest => match toVal e with
    | some v => seq s f (v :: vs) rest
    | none => atInstr s f vs e rest

/-- Step at the non-value `e`, with values `vs` (top first) before it and `rest` after. -/
def atInstr (s : Store) (f : Frame) (vs : List Val) (e : AInstr) (rest : List AInstr) : Out :=
  match e with
  | .trap => bif vs.isEmpty && rest.isEmpty then .final else .step s f [.trap]
  | .label n cont body =>
    match seq s f [] body with
    | .final =>
      .step s f (vals vs.reverse ++ (bif isTrapOnly body then [.trap] else body) ++ rest)
    | .step s' f' body' => .step s' f' (vals vs.reverse ++ [.label n cont body'] ++ rest)
    | .br 0 bvs => bif Nat.blt bvs.length n then .stuck
      else .step s f (vals vs.reverse ++ vals (bvs.take n).reverse ++ cont.map .plain ++ rest)
    | .br (k + 1) bvs => .br k bvs
    | .ret bvs => .ret bvs
    | .retInvoke a args => .retInvoke a args
    | .thrown a => .step s f (vals vs.reverse ++ throwing a ++ rest)
    | .host a args k => .host a args (.seq vs.reverse (.label n cont k) rest)
    | .stuck => .stuck
  | .frame n fi body =>
    match seq s fi [] body with
    | .final => bif isTrapOnly body then .step s f (vals vs.reverse ++ [.trap] ++ rest)
      else bif Nat.beq body.length n then .step s f (vals vs.reverse ++ body ++ rest)
      else .stuck
    | .step s' fi' body' => .step s' f (vals vs.reverse ++ [.frame n fi' body'] ++ rest)
    | .ret bvs => bif Nat.blt bvs.length n then .stuck
      else .step s f (vals vs.reverse ++ vals (bvs.take n).reverse ++ rest)
    | .retInvoke a args => .step s f (vals vs.reverse ++ vals args ++ [.invoke a] ++ rest)
    | .thrown a => .step s f (vals vs.reverse ++ throwing a ++ rest)
    | .br _ _ => .stuck
    | .host a args k => .host a args (.seq vs.reverse (.frame n fi k) rest)
    | .stuck => .stuck
  | .handler n cs body =>
    match seq s f [] body with
    | .final =>
      .step s f (vals vs.reverse ++ (bif isTrapOnly body then [.trap] else body) ++ rest)
    | .step s' f' body' => .step s' f' (vals vs.reverse ++ [.handler n cs body'] ++ rest)
    | .br k bvs => .br k bvs
    | .ret bvs => .ret bvs
    | .retInvoke a args => .retInvoke a args
    | .thrown a => match cs with
      | [] => .step s f (vals vs.reverse ++ throwing a ++ rest)
      | c :: cs' => match catchStep s f a c with
        | some out => .step s f (vals vs.reverse ++ out ++ rest)
        | none => .step s f (vals vs.reverse ++ [.handler n cs' (throwing a)] ++ rest)
    | .host a args k => .host a args (.seq vs.reverse (.handler n cs k) rest)
    | .stuck => .stuck
  | .returnInvoke a => match s.funcs[a]? with
    | some fn => match fn.type.expand with
      | some ft =>
        let m := ft.params.length
        bif Nat.blt vs.length m then .stuck else .retInvoke a (vs.take m).reverse
      | none => .stuck
    | none => .stuck
  | .invoke a =>
    match s.funcs[a]? with
    | some (.wasm dt inst code) => match dt.expand with
      | some ft =>
        let m := ft.params.length
        bif Nat.blt vs.length m then .stuck
        else .step s f (vals (vs.drop m).reverse ++
          [.frame ft.results.length ⟨(vs.take m).reverse.map some ++ code.localDefaults, inst⟩
            [.label ft.results.length [] (code.body.map .plain)]] ++ rest)
      | none => .stuck
    | some (.host dt _) => match dt.expand with
      | some ft =>
        let m := ft.params.length
        bif Nat.blt vs.length m then .stuck
        else .host a (vs.take m).reverse (.seq (vs.drop m).reverse .hole rest)
      | none => .stuck
    | none => .stuck
  | .plain (.br k) => .br k vs
  | .plain .return_ => .ret vs
  | .plain .throwRef => match vs with
    | .ref (.exn a) :: vs' =>
      bif vs'.isEmpty && rest.isEmpty then .thrown a else .step s f (throwing a)
    | .ref .null :: vs' => .step s f (vals vs'.reverse ++ [.trap] ++ rest)
    | _ => .stuck
  | .plain i => match instrStep s f i vs with
    | some (s', f', stk, out) => .step s' f' (vals stk.reverse ++ out ++ rest)
    | none => .stuck
  | _ => .stuck
end

/-- One step of a configuration (`none` when it is final or stuck). -/
def step (c : Config) : Option Config :=
  match seq c.store c.frame [] c.instrs with
  | .step s f es => some ⟨s, f, es⟩
  | _ => none

/-- Run up to `fuel` steps; `some c'` when a final configuration `c'` is reached (values, `trap`,
or an uncaught exception). -/
def run : Nat → Config → Option Config
  | 0, _ => none
  | n + 1, c => match seq c.store c.frame [] c.instrs with
    | .step s f es => run n ⟨s, f, es⟩
    | .final | .thrown _ => some c
    | _ => none

end FVA.Wasm.Exec.Ref

namespace FVA.Wasm.Exec.Ref

open FVA.Wasm

/-- Every table's initializer is a `ref.null` (every table of the 2.0 profile): instantiating a
module without globals, segments or start function then runs nothing else. -/
def _root_.FVA.Wasm.Module.nullTables (m : Module) : Bool :=
  m.tables.all fun t => match t.init with
    | [.refNull _] => true
    | _ => false

end FVA.Wasm.Exec.Ref
