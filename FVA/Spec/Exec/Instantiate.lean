import FVA.Spec.Exec.Step
import FVA.Spec.Claims

/-!
# Allocation and instantiation (reviewed spec)

Transcribes WebAssembly 3.0 `4.4` (`$allocmodule`, `$instantiate`) for FVA's profile.
`Instantiated` relates a module, a store and its imports to the store and instance of a
successful instantiation: the imports match the module's import types; the module is prepared —
its global, table and element initializers evaluated in order with one store threaded through
them (each fresh object allocated once and kept), then `allocModule` over that store; then the
initialization code (active element and data segments, declarative drops, the start function)
runs to completion. A trap or divergence in that code is no successful instantiation. Claims add
module validity where they need it.
-/

namespace FVA.Wasm.Exec

open FVA.Wasm

/-- Limits subtyping (§4.5.2): `l₁` matches `l₂`. -/
def Limits.Matches (l₁ l₂ : Limits) : Prop :=
  l₂.min ≤ l₁.min ∧ ∀ m₂, l₂.max = some m₂ → ∃ m₁, l₁.max = some m₁ ∧ m₁ ≤ m₂

/-- An external value matches an import description (§4.5.2; 3.0 `2.2`), under the importing
module's defined types `dts`, which close the description: a function by nominal subtyping (its
defined type below the declared one, 3.0 `Externaddr_ok/sub`), a tag by defined type, tables and
mutable globals by their type, immutable globals by subtyping; a table or memory by its current
size. -/
def ExternVal.Matches (s : Store) (dts : List DefType) : ExternVal → ImportDesc → Prop
  | .func a, .func x => ∃ fi dt, s.funcs[a]? = some fi ∧ dts[x]? = some dt ∧ DefType.Sub fi.type dt
  | .table a, .table tt => ∃ t, s.tables[a]? = some t ∧
      Limits.Matches ⟨t.elem.length, t.type.limits.max⟩ tt.limits ∧
      t.type.elem = ⟨tt.elem.null, closeHeap dts tt.elem.heap⟩
  | .mem a, .mem lim => ∃ mi, s.mems[a]? = some mi ∧ Limits.Matches ⟨mi.pages, mi.max⟩ lim
  | .global a, .global gt => ∃ g, s.globals[a]? = some g ∧
      g.type.Sub ⟨gt.mutability, gt.val.mapHeap (closeHeap dts)⟩
  | .tag a, .tag x => ∃ ti, s.tags[a]? = some ti ∧ dts[x]? = some ti.type
  | _, _ => False

/-- Every import is supplied by a matching external value, in order. -/
def ImportsMatch (s : Store) (m : Module) (imports : List ExternVal) : Prop :=
  List.Forall₂ (fun ev im => ev.Matches s m.defTypes im.desc) imports m.imports

/-- The addresses of one kind among external values (`funcs(externval*)` etc.). -/
def ExternVal.funcs (evs : List ExternVal) : List Nat :=
  evs.filterMap fun | .func a => some a | _ => none
/-- See `ExternVal.funcs`. -/
def ExternVal.tables (evs : List ExternVal) : List Nat :=
  evs.filterMap fun | .table a => some a | _ => none
/-- See `ExternVal.funcs`. -/
def ExternVal.mems (evs : List ExternVal) : List Nat :=
  evs.filterMap fun | .mem a => some a | _ => none
/-- See `ExternVal.funcs`. -/
def ExternVal.globals (evs : List ExternVal) : List Nat :=
  evs.filterMap fun | .global a => some a | _ => none
/-- See `ExternVal.funcs`. -/
def ExternVal.tags (evs : List ExternVal) : List Nat :=
  evs.filterMap fun | .tag a => some a | _ => none

/-- `allocmodule(S, module, externval_im*, val_G*, ref_T*, (ref_E*)*)` (§4.5.3.10, 3.0 `4.4`):
fresh addresses after the store's current ones; the instance's index spaces start with the
imports; every stored type closed under the module's defined types; a table's elements = its
initializer's reference. -/
def allocModule (s : Store) (m : Module) (imports : List ExternVal) (gvals : List Val)
    (trefs : List Ref) (erefs : List (List Ref)) : Store × ModuleInst :=
  let dts := m.defTypes
  let closeRef (t : RefType) : RefType := ⟨t.null, closeHeap dts t.heap⟩
  let fresh (base n : Nat) := (List.range n).map (base + ·)
  let funcs := ExternVal.funcs imports ++ fresh s.funcs.length m.funcs.length
  let tables := ExternVal.tables imports ++ fresh s.tables.length m.tables.length
  let mems := ExternVal.mems imports ++ fresh s.mems.length m.mems.length
  let globals := ExternVal.globals imports ++ fresh s.globals.length m.globals.length
  let tags := ExternVal.tags imports ++ fresh s.tags.length m.tags.length
  let exportValue : ExportDesc → ExternVal
    | .func x => .func (funcs[x]?.getD 0)
    | .table x => .table (tables[x]?.getD 0)
    | .mem x => .mem (mems[x]?.getD 0)
    | .global x => .global (globals[x]?.getD 0)
    | .tag x => .tag (tags[x]?.getD 0)
  let inst : ModuleInst :=
    { types := dts, tags, funcs, tables, mems, globals,
      elems := fresh s.elems.length m.elems.length,
      datas := fresh s.datas.length m.datas.length,
      exports := m.exports.map fun e => { name := e.name, value := exportValue e.desc } }
  let s' : Store :=
    { tags := s.tags ++ m.tags.map fun t => { type := dts[t.type]?.getD ⟨[], 0⟩ },
      funcs := s.funcs ++ m.funcs.map fun fn => .wasm (dts[fn.type]?.getD ⟨[], 0⟩) inst fn,
      tables := s.tables ++ (m.tables.zip trefs).map fun (t, r) =>
        { type := { t.type with elem := closeRef t.type.elem },
          elem := List.replicate t.type.limits.min r },
      mems := s.mems ++ m.mems.map fun lim =>
        { pages := lim.min, max := lim.max, byte := fun _ => 0 },
      globals := s.globals ++ (m.globals.zip gvals).map fun (g, v) =>
        { type := ⟨g.type.mutability, g.type.val.mapHeap (closeHeap dts)⟩, value := v },
      elems := s.elems ++ (m.elems.zip erefs).map fun (e, rs) =>
        { type := closeRef e.type, elem := rs },
      datas := s.datas ++ m.datas.map fun d => { data := d.init },
      exns := s.exns, heap := s.heap }
  (s', inst)

/-- `runelem_i` (§4.5.4). -/
def runElem (i : Nat) (e : Elem) : List Instr :=
  match e.mode with
  | .passive => []
  | .active x off =>
    off ++ [.iconst .w32 0, .iconst .w32 e.init.length, .tableInit x i, .elemDrop i]
  | .declarative => [.elemDrop i]

/-- `rundata_i` (§4.5.4); data segments name memory 0. -/
def runData (i : Nat) (d : Data) : List Instr :=
  match d.mode with
  | .passive => []
  | .active _ off =>
    off ++ [.iconst .w32 0, .iconst .w32 d.init.length, .memoryInit i, .dataDrop i]

/-- The initialization code: element segments, then data segments, then the start call. -/
def initCode (m : Module) : List Instr :=
  (m.elems.zipIdx.flatMap fun (e, i) => runElem i e) ++
  (m.datas.zipIdx.flatMap fun (d, i) => runData i d) ++
  (match m.start with
   | some x => [.call x]
   | none => [])

/-! ## Preparation (3.0 `4.4` `$instantiate`) -/

/-- No host function: constant expressions call none, so the trace is host-free. -/
def noHost : HostSem := fun _ _ _ _ => False

/-- `moduleinst_0`: the defined types, the imported globals, the imported functions + the
module's at the addresses allocation reserves after `s`'s. -/
def instZero (s : Store) (m : Module) (imports : List ExternVal) : ModuleInst :=
  { types := m.defTypes, globals := ExternVal.globals imports,
    funcs := ExternVal.funcs imports ++ (List.range m.funcs.length).map (s.funcs.length + ·) }

/-- `Eval_expr`: an initializer reduces to one value, its allocations kept. -/
def EvalExpr (s : Store) (inst : ModuleInst) (e : Expr) (s' : Store) (v : Val) : Prop :=
  Steps noHost ⟨s, ⟨[], inst⟩, e.map .plain⟩ ⟨s', ⟨[], inst⟩, [v.instr]⟩

/-- `$evalglobals`: each initializer under the imports + the earlier globals, the global then
allocated at the next address (FVA keeps this one allocation, X7). -/
inductive EvalGlobals (dts : List DefType) :
    Store → ModuleInst → List Global → Store → ModuleInst → List Val → Prop
  | nil {s : Store} {inst : ModuleInst} : EvalGlobals dts s inst [] s inst []
  | cons {s s₁ s' : Store} {inst inst' : ModuleInst} {g : Global} {gs : List Global} {v : Val}
      {vs : List Val} :
      EvalExpr s inst g.init s₁ v →
      EvalGlobals dts { s₁ with globals := s₁.globals ++ [⟨g.type.close dts, v⟩] }
        { inst with globals := inst.globals ++ [s₁.globals.length] } gs s' inst' vs →
      EvalGlobals dts s inst (g :: gs) s' inst' (v :: vs)

/-- `$evalexprs`: reference-valued expressions in order, the store threaded. -/
inductive EvalExprs (inst : ModuleInst) : Store → List Expr → Store → List Ref → Prop
  | nil {s : Store} : EvalExprs inst s [] s []
  | cons {s s₁ s' : Store} {e : Expr} {es : List Expr} {r : Ref} {rs : List Ref} :
      EvalExpr s inst e s₁ (.ref r) → EvalExprs inst s₁ es s' rs →
      EvalExprs inst s (e :: es) s' (r :: rs)

/-- `$evalexprss`: lists of expressions in order, the store threaded. -/
inductive EvalExprss (inst : ModuleInst) : Store → List (List Expr) → Store → List (List Ref) →
    Prop
  | nil {s : Store} : EvalExprss inst s [] s []
  | cons {s s₁ s' : Store} {es : List Expr} {ess : List (List Expr)} {rs : List Ref}
      {rss : List (List Ref)} :
      EvalExprs inst s es s₁ rs → EvalExprss inst s₁ ess s' rss →
      EvalExprss inst s (es :: ess) s' (rs :: rss)

/-- The host-free preparation of `m` in `s` with `imports` (3.0 `$instantiate` up to its
initialization code): the globals in order, then the table initializers, then the element
expressions, the store threaded through every evaluation (each fresh object allocated once and
kept); then `allocmodule` over the evaluated heap. The evaluated globals are allocated once, at
the addresses `allocmodule` gives them (X7: the evaluation copies give way to the allocation, with
the same values), and the functions take the addresses `instZero` reserved — no initializer
allocates a function. -/
def _root_.FVA.Wasm.Module.Prepared (m : Module) (s : Store) (imports : List ExternVal)
    (s' : Store) (inst : ModuleInst) : Prop :=
  ∃ s₁ inst₁ gvals s₂ trefs s₃ erefs,
    EvalGlobals m.defTypes s (instZero s m imports) m.globals s₁ inst₁ gvals ∧
    EvalExprs inst₁ s₁ (m.tables.map (·.init)) s₂ trefs ∧
    EvalExprss inst₁ s₂ (m.elems.map (·.init)) s₃ erefs ∧
    s₃.funcs.length = s.funcs.length ∧
    allocModule { s₃ with globals := s.globals } m imports gvals trefs erefs = (s', inst)

/-- Successful instantiation of `m` in `s` with `imports` (3.0 `$instantiate`), giving store `s'`
and instance `inst`: the imports match, the module is prepared, then its initialization code runs
to completion under the host. -/
def Instantiated (H : HostSem) (m : Module) (s : Store) (imports : List ExternVal)
    (s' : Store) (inst : ModuleInst) : Prop :=
  ImportsMatch s m imports ∧ ∃ s₁, m.Prepared s imports s₁ inst ∧
    Steps H ⟨s₁, ⟨[], inst⟩, (initCode m).map .plain⟩ ⟨s', ⟨[], inst⟩, []⟩

end FVA.Wasm.Exec

namespace FVA.Wasm.Exec

open FVA.Wasm

/-- Calling export `name` (if the instance exports it) with no arguments runs to completion
with no results, from `s` to `s'`; an absent export leaves the store unchanged. -/
def RunsExport (H : HostSem) (inst : ModuleInst) (name : String) (s s' : Store) : Prop :=
  match inst.exportFunc name with
  | some a => Steps H (invokeConfig s a []) ⟨s', ⟨[], {}⟩, []⟩
  | none => s' = s

/-- A dylink.0 module is ready (tool-conventions DynamicLinking.md): instantiated, then its
exported `__wasm_apply_data_relocs` and `__wasm_call_ctors` have run, in that order, before any
other export is called. The loader's import choices (`env.memory`, `env.__memory_base`,
`env.__table_base`, `env.__stack_pointer`, `GOT.*`) are whatever `imports` supplies; claims
quantify over them under their own preconditions. -/
def LoaderReady (H : HostSem) (m : Module) (s : Store) (imports : List ExternVal) (s' : Store)
    (inst : ModuleInst) : Prop :=
  ∃ s₁ s₂, Instantiated H m s imports s₁ inst ∧
    RunsExport H inst "__wasm_apply_data_relocs" s₁ s₂ ∧
    RunsExport H inst "__wasm_call_ctors" s₂ s'

end FVA.Wasm.Exec
