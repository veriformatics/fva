import FVA.Tool.Run
import FVA.Tool.Lift
import FVA.Trust.Canary

/-!
# `fva checkpoint`: a WASI command's run as kernel-checked segments (U29d; untrusted generator)

`docs/contracts/U29d-checkpoints.md`. Runs a WASI command as `fva run` does (the same world;
stdin from `--stdin`), natively on the verified machine with the WASI host, and writes Lean
modules stating that run: the instantiation (`inst_eq`), the module's validity in chunks
(`valid`), the launch (`launches`), the states cut every `--leaf` transitions and around each host
call, one theorem per segment (`sysRun` from a printed state = the next printed state, checked by
the kernel alone), their composition `run_eq`, and `checkpoints.tsv` (the recipe, the segments,
the sha256 of each generated file). Nothing here is trusted: a wrong printed state fails the
build. The machine never reads `base.mems`, and its reference fallback overwrites it with the
current memories; the generator runs with `base.mems := []` and reads a refresh off the
successor (`track`), printing the memories of the last refresh.
-/

namespace FVA.Tool.Checkpoint

open FVA.Wasm FVA.Wasm.Exec FVA.Wasm.Exec.Machine FVA.Wasi
open FVA.Tool.Lift (list app instr instrs defType globalType tableType refType catch_ dataBytes
  packType)

/-! ## Printing -/

/-- Rendered elements as a Lean list. -/
abbrev ls {α : Type} (f : α → String) (xs : List α) : String := list (xs.map f)

/-- An option. -/
def opt {α : Type} (f : α → String) : Option α → String
  | none => "none"
  | some a => app "some" [f a]

/-- A pair. -/
def pair (a b : String) : String := s!"({a}, {b})"

/-- A byte string as the `leBytes` numeral the decoder produces. -/
def bytes (b : Bytes) : String := dataBytes b

/-- An `any`-hierarchy payload. -/
def anyVal : AnyVal → String
  | .struct a => app "AnyVal.struct" [toString a]
  | .array a => app "AnyVal.array" [toString a]
  | .i31 v => app "AnyVal.i31" [s!"(BitVec.ofNat 31 {v.toNat})"]
  | .host a => app "AnyVal.host" [toString a]

/-- A reference. -/
def ref : Ref → String
  | .null => "Ref.null"
  | .func a => app "Ref.func" [toString a]
  | .exn a => app "Ref.exn" [toString a]
  | .any v => app "Ref.any" [anyVal v]
  | .extern v => app "Ref.extern" [anyVal v]

/-- A value; numbers as `BitVec.ofNat` of their bits. -/
def val : Val → String
  | .i32 v => app "Val.i32" [s!"(BitVec.ofNat 32 {v.toNat})"]
  | .i64 v => app "Val.i64" [s!"(BitVec.ofNat 64 {v.toNat})"]
  | .f32 v => app "Val.f32" [s!"(BitVec.ofNat 32 {v.toNat})"]
  | .f64 v => app "Val.f64" [s!"(BitVec.ofNat 64 {v.toNat})"]
  | .ref r => app "Val.ref" [ref r]

/-- An external value. -/
def extern : ExternVal → String
  | .func a => app "ExternVal.func" [toString a]
  | .table a => app "ExternVal.table" [toString a]
  | .mem a => app "ExternVal.mem" [toString a]
  | .global a => app "ExternVal.global" [toString a]
  | .tag a => app "ExternVal.tag" [toString a]

/-- A module instance. -/
def moduleInst (i : ModuleInst) : String :=
  s!"\{ types := {ls defType i.types}, tags := {ls toString i.tags}, " ++
  s!"funcs := {ls toString i.funcs}, tables := {ls toString i.tables}, " ++
  s!"mems := {ls toString i.mems}, globals := {ls toString i.globals}, " ++
  s!"elems := {ls toString i.elems}, datas := {ls toString i.datas}, " ++
  s!"exports := {ls (fun e => app "ExportInst.mk" [e.name.quote, extern e.value]) i.exports} }"

/-- The empty instance of a frame entered from outside (`MState.ofInvoke`). -/
def instEmpty (i : ModuleInst) : Bool :=
  i.types.isEmpty && i.tags.isEmpty && i.funcs.isEmpty && i.tables.isEmpty && i.mems.isEmpty &&
    i.globals.isEmpty && i.elems.isEmpty && i.datas.isEmpty && i.exports.isEmpty

/-- A frame: the instance is the module's (`inst`), or empty. -/
def frame (f : Frame) : String :=
  app "Frame.mk" [ls (opt val) f.locals, if instEmpty f.inst then "{}" else "inst"]

/-- An administrative instruction. -/
partial def ai : AInstr → String
  | .plain i => app "AInstr.plain" [instr i]
  | .refFuncAddr a => app "AInstr.refFuncAddr" [toString a]
  | .refExternAddr v => app "AInstr.refExternAddr" [anyVal v]
  | .refAnyAddr v => app "AInstr.refAnyAddr" [anyVal v]
  | .refNullAddr => "AInstr.refNullAddr"
  | .refExnAddr a => app "AInstr.refExnAddr" [toString a]
  | .trap => "AInstr.trap"
  | .invoke a => app "AInstr.invoke" [toString a]
  | .returnInvoke a => app "AInstr.returnInvoke" [toString a]
  | .label n c b => app "AInstr.label" [toString n, instrs c, ls ai b]
  | .frame n f b => app "AInstr.frame" [toString n, frame f, ls ai b]
  | .handler n cs b => app "AInstr.handler" [toString n, ls catch_ cs, ls ai b]

/-- A global instance. -/
def glob (g : GlobalInst) : String := app "GlobalInst.mk" [globalType g.type, val g.value]
/-- A stored field value; packed bits at their width. -/
def fieldVal : FieldVal → String
  | .val v => app "FieldVal.val" [val v]
  | .pack p b => app "FieldVal.pack" [packType p, s!"(BitVec.ofNat {p.width} {b.toNat})"]
/-- A struct instance. -/
def structInst (si : StructInst) : String :=
  app "StructInst.mk" [defType si.type, ls fieldVal si.fields]
/-- An array instance. -/
def arrayInst (ai : ArrayInst) : String :=
  app "ArrayInst.mk" [defType ai.type, ls fieldVal ai.elems]
/-- A table instance. -/
def tab (t : TableInst) : String := app "TableInst.mk" [tableType t.type, ls ref t.elem]
/-- An element instance. -/
def elem (e : ElemInst) : String := app "ElemInst.mk" [refType e.type, ls ref e.elem]
/-- A data instance. -/
def data (d : DataInst) : String := app "DataInst.mk" [bytes d.data]
/-- An exception instance. -/
def exn (e : ExnInst) : String := app "ExnInst.mk" [toString e.tag, ls val e.fields]

/-- The store parts no step changes (tags, functions), the functions' code named in the lifted
module `lifted`. -/
def fixedBase (lifted : String) (s : Store) (imports : Nat) : String := Id.run do
  let mut fs := #[]
  for (f, i) in s.funcs.zipIdx do
    fs := fs.push (match f with
      | .host dt id => app "FuncInst.host" [defType dt, toString id]
      | .wasm dt _ _ => app "FuncInst.wasm" [defType dt, "inst", s!"{lifted}.func{i - imports}"])
  return s!"\{ tags := {ls (fun t => app "TagInst.mk" [defType t.type]) s.tags}, " ++
    s!"funcs := {list fs.toList} }"

/-- A file descriptor's object. -/
def kind : Kind → String
  | .stream k t => app "Kind.stream" [toString k, toString t]
  | .file n p => app "Kind.file" [toString n, toString p]
  | .dir n pre => app "Kind.dir" [toString n, opt bytes pre]

/-- A file descriptor. -/
def desc (d : Desc) : String :=
  app "Desc.mk" [kind d.kind, toString d.flags, toString d.base, toString d.inh]

/-- A node's body. -/
def body : Body → String
  | .file bs => app "Body.file" [bytes bs]
  | .dir es => app "Body.dir" [ls (fun (n, i) => pair (bytes n) (toString i)) es]

/-- A file system node. -/
def node (n : Node) : String := app "Node.mk" [toString n.ino, body n.body]

/-- A world. -/
def world (s : State) : String :=
  s!"\{ args := {ls bytes s.args}, env := {ls bytes s.env}, stdin := {bytes s.stdin}, " ++
  s!"stdout := {bytes s.stdout}, stderr := {bytes s.stderr}, " ++
  s!"fds := {ls (fun (n, d) => pair (toString n) (desc d)) s.fds}, " ++
  s!"free := {ls toString s.free}, " ++
  s!"nodes := {ls node s.nodes}, " ++
  s!"roots := {ls (fun (b, n) => pair (bytes b) (toString n)) s.roots}, " ++
  s!"clocks := {ls toString s.clocks}, dev := {s.dev}, exited := {opt toString s.exited} }"

/-- A directory tree given at start. -/
partial def tree : Tree → String
  | .file d => app "Tree.file" [bytes d]
  | .dir es => app "Tree.dir" [ls (fun (n, t) => pair (bytes n) (tree t)) es]

/-! ## Shared definitions -/

/-- The definitions printed so far, by type + expression; the lines not yet written. -/
structure Pool where
  /-- Name of each interned `type:expression`. -/
  names : Std.HashMap String String := {}
  /-- Definitions for the module being written. -/
  lines : Array String := #[]
  /-- The next fresh name's number. -/
  next : Nat := 0
  /-- The fresh names' prefix (a window's pool beside `Start`'s: `w`). -/
  pre : String := "v"

/-- Printing with shared definitions. -/
abbrev PM := StateM Pool

/-- A name for `expr` of type `ty`: short expressions stay inline unless `force`. -/
def intern (ty expr : String) (force : Bool := false) : PM String := do
  if !force && expr.length < 96 then return expr
  let key := ty ++ ":" ++ expr
  let p ← get
  if let some n := p.names[key]? then return n
  let n := s!"{p.pre}{p.next}"
  set { p with
    names := p.names.insert key n
    next := p.next + 1
    lines := p.lines.push s!"noncomputable def {n} : {ty} := {expr}\n" }
  return n

/-- A memory trie with the name of each subtree. -/
inductive NT where
  | z
  | leaf (c : Nat) (n : String)
  | node (l r : NT) (n : String)
  deriving Inhabited

/-- The name of a named trie. -/
def NT.name : NT → String
  | .z => "Chunks.z"
  | .leaf _ n | .node _ _ n => n

/-- Name trie `t`, reusing the names of `o` (an earlier version of it) where they agree: only
changed paths are printed again. -/
partial def nameTrie : Chunks → NT → PM NT
  | .z, _ => pure .z
  | .leaf c, o => match o with
    | .leaf c' _ => if c == c' then pure o else fresh c
    | _ => fresh c
  | .node l r, o => do
    let (ol, or_) := match o with
      | .node ol or_ _ => (ol, or_)
      | _ => (NT.z, NT.z)
    let l' ← nameTrie l ol
    let r' ← nameTrie r or_
    match o with
    | .node _ _ n =>
      if l'.name == ol.name && r'.name == or_.name then pure (.node l' r' n) else node l' r'
    | _ => node l' r'
where
  /-- A new leaf. -/
  fresh (c : Nat) : PM NT := do
    pure (.leaf c (← intern "Chunks" (app "Chunks.leaf" [toString c]) true))
  /-- A new node. -/
  node (l r : NT) : PM NT := do
    pure (.node l r (← intern "Chunks" (app "Chunks.node" [l.name, r.name]) true))

/-- Memories, named against their earlier versions `old`: the names + the new named tries. -/
def memories (ms : List MMem) (old : Array NT) : PM (List String × Array NT) := do
  let mut names := #[]
  let mut nts := #[]
  for (mm, i) in ms.zipIdx do
    let nt ← nameTrie mm.data (old[i]?.getD .z)
    nts := nts.push nt
    names := names.push (← intern "MMem"
      (app "MMem.mk" [toString mm.pages, opt toString mm.max, toString mm.depth, nt.name]) true)
  return (names.toList, nts)

/-- A code list, each tail shared. -/
def codeList (es : List AInstr) : PM String :=
  es.reverse.foldlM (fun t e => do
    let h ← match e with
      | .plain i => pure (app "AInstr.plain" [← intern "Instr" (instr i)])
      | e => intern "AInstr" (ai e)
    intern "List AInstr" s!"({h} :: {t})" true) "[]"

/-- A control entry. -/
def control : Ctl → PM String
  | .label n c s r => do
    let c ← intern "List Instr" (instrs c)
    pure (app "Ctl.label" [toString n, c, ls val s, ← codeList r])
  | .frame n f s r => do
    let f ← intern "Frame" (frame f)
    pure (app "Ctl.frame" [toString n, f, ls val s, ← codeList r])
  | .handler n cs s r => do
    pure (app "Ctl.handler" [toString n, ls catch_ cs, ls val s, ← codeList r])

/-! ## Running with `base.mems` tracked -/

/-- `m` with `base.mems` emptied (nothing reads it; a refresh shows up as a nonempty list). -/
def blank (m : MState) : MState :=
  { m with store := { m.store with base := { m.store.base with mems := [] } } }

/-- `s` with `base.mems` emptied. -/
def blankStore (s : MStore) : MStore := { s with base := { s.base with mems := [] } }

/-- After a step from blank `m` to `m'`: `m'` blank again, with the memories a refresh copied
(the fallback copies the memories it read: `m`'s), else the earlier ones `bm`. -/
def track (m m' : MState) (bm : Option (List MMem)) : MState × Option (List MMem) :=
  if m'.store.base.mems.isEmpty then (m', bm) else (blank m', some m.store.mems)

/-- An instantiation stepped here, `base.mems` tracked: the prepared + allocated store (blank) +
instance, the initialization run cut every `L` steps (each cut's machine + last refresh), each
segment's fuel (the last ends where the run stops: its steps + 1). -/
structure Inst where
  /-- The allocated store, blank. -/
  s₁ : MStore
  /-- The instance. -/
  inst : ModuleInst
  /-- The cuts I1 … In (In = where the run stops). -/
  cuts : Array (MState × Option (List MMem))
  /-- Each segment's fuel. -/
  fuels : Array Nat

/-- `instantiateU fuel (hostMStore md) md (hostImports md)` stepped here, cut every `L` steps. -/
def instTracked (fuel L : Nat) (md : Module) : Option Inst := do
  let s := hostMStore md
  let imports := hostImports md
  let (s₃, gvals, trefs, erefs) ← Ref.prepareVals fuel s.abs md imports
  let (s₁, inst) := s.alloc s₃ md imports gvals trefs erefs
  let m₀ : MState :=
    { store := s₁, frame := ⟨[], inst⟩, stack := [], code := (initCode md).map .plain, ctl := [] }
  let (cuts, fuels) ← go L fuel (blank m₀) none 0 #[] #[]
  let some (mf, _) := cuts.back? | none
  match mf.ending with
  | .returned [] => some { s₁ := blankStore s₁, inst, cuts, fuels }
  | _ => none
where
  /-- `runU false` with tracking, cutting every `L` steps; `none` when fuel runs out. -/
  go (L : Nat) : Nat → MState → Option (List MMem) → Nat → Array (MState × Option (List MMem)) →
      Array Nat → Option (Array (MState × Option (List MMem)) × Array Nat)
    | 0, _, _, _, _, _ => none
    | n + 1, m, bm, seg, cuts, fuels =>
      if m.uniq false || m.admin then
        match m.step with
        | some m' =>
          let (m'', bm') := track m m' bm
          if seg + 1 == L then go L n m'' bm' 0 (cuts.push (m'', bm')) (fuels.push L)
          else go L n m'' bm' (seg + 1) cuts fuels
        | none => some (cuts.push (m, bm), fuels.push (seg + 1))
      else some (cuts.push (m, bm), fuels.push (seg + 1))

/-- The instantiated store (blank) and the memories of its last refresh. -/
def Inst.store (i : Inst) : MStore × Option (List MMem) :=
  match i.cuts.back? with
  | some (m, bm) => (m.store, bm)
  | none => (i.s₁, none)

/-- The executable host of a run. -/
abbrev Host := State → Nat → MStore → List Val → Option (State × MStore × MHostOut)

/-- A process: world, blank machine, the memories of the last `base.mems` refresh. -/
structure Snap where
  /-- World. -/
  σ : State
  /-- Machine, `base.mems` emptied. -/
  m : MState
  /-- The last refresh's memories. -/
  bm : Option (List MMem)

/-- One `sysRun` transition and whether it refreshed `base.mems`, or `none` where `sysRun`
stops. -/
def step1 (host : Host) (x : Snap) : Option (Snap × Bool) :=
  let (σ, m, ex, rem) := sysRunRem State.exited host 1 (x.σ, x.m)
  if ex && rem == 0 then
    let refreshed := !m.store.base.mems.isEmpty
    let (m, bm) := track x.m m x.bm
    some (⟨σ, m, bm⟩, refreshed)
  else none

/-- One `sysRun` transition, or `none` where `sysRun` stops. -/
def next (host : Host) (x : Snap) : Option Snap := (step1 host x).map (·.1)

/-- A cut: transitions from the start, and the process there. -/
structure Cut where
  /-- Transitions from the start. -/
  pos : Nat
  /-- The process. -/
  s : Snap

/-- Run until `sysRun` stops, cutting every `L` transitions and before + after each host call:
the cuts (the start first), the stop and the transitions from the last cut to it; `none` when
`fuel` transitions pass first. -/
def runCuts (host : Host) (L : Nat) :
    Nat → Nat → Nat → Snap → Array Cut → Option (Array Cut × Snap × Nat)
  | 0, _, _, _, _ => none
  | fuel + 1, pos, seg, x, acc =>
    let isHost := x.σ.exited.isNone && x.m.hostCall.isSome
    let (acc, seg) := if isHost && seg > 0 then (acc.push ⟨pos, x⟩, 0) else (acc, seg)
    match next host x with
    | none => some (acc, x, seg)
    | some x' =>
      if isHost || seg + 1 == L then runCuts host L fuel (pos + 1) 0 x' (acc.push ⟨pos + 1, x'⟩)
      else runCuts host L fuel (pos + 1) (seg + 1) x' acc

/-! ## Census: what each segment does (untimed; picks measurement windows) -/

/-- Features of one segment's transitions. -/
structure Feat where
  /-- Most call frames on the control stack. -/
  frames : Nat := 0
  /-- Highest address + 1 a successful load, store or bulk operation touched. -/
  maxAddr : Nat := 0
  /-- `memory.copy` steps whose ranges properly overlap (0 < |dst − src| < n). -/
  overlaps : Nat := 0
  /-- Bytes written by `memory.fill`, `memory.copy` and `memory.init`. -/
  bulk : Nat := 0
  /-- Steps through the reference fallback (a `base.mems` refresh). -/
  fallbacks : Nat := 0
  /-- Host calls answered. -/
  hosts : Nat := 0
  /-- The last host call's id (`none`: no host call). -/
  call : Option Nat := none
  /-- A host call changed the file system (any node). -/
  fsChange : Bool := false

/-- Call frames on `m`'s control stack. -/
def frameCount (m : MState) : Nat := m.ctl.countP fun
  | .frame .. => true
  | _ => false

/-- The in-bounds byte range `[lo, hi)` the next step of `m` accesses (memory 0), its bulk byte
count and whether it is a properly overlapping copy. -/
def access (m : MState) : Option Nat × Nat × Bool :=
  let size := (m.store.mems.head?.map (·.size)).getD 0
  let hi (ea w : Nat) : Option Nat := if 0 < w && ea + w ≤ size then some (ea + w) else none
  match m.code, m.stack with
  | .plain (.load t ma) :: _, .i32 i :: _ => (hi (i.toNat + ma.offset) t.bytes, 0, false)
  | .plain (.loadPacked _ p _ ma) :: _, .i32 i :: _ =>
    (hi (i.toNat + ma.offset) (p.bits / 8), 0, false)
  | .plain (.store t ma) :: _, _ :: .i32 i :: _ => (hi (i.toNat + ma.offset) t.bytes, 0, false)
  | .plain (.storePacked _ p ma) :: _, _ :: .i32 i :: _ =>
    (hi (i.toNat + ma.offset) (p.bits / 8), 0, false)
  | .plain .memoryFill :: _, .i32 n :: _ :: .i32 d :: _ =>
    let h := hi d.toNat n.toNat
    (h, if h.isSome then n.toNat else 0, false)
  | .plain .memoryCopy :: _, .i32 n :: .i32 s :: .i32 d :: _ =>
    let (a, b, k) := (d.toNat, s.toNat, n.toNat)
    match hi a k, hi b k with
    | some x, some y => (some (max x y), k, a != b && (if a < b then b - a else a - b) < k)
    | _, _ => (none, 0, false)
  | .plain (.memoryInit _) :: _, .i32 n :: _ :: .i32 d :: _ =>
    let h := hi d.toNat n.toNat
    (h, if h.isSome then n.toNat else 0, false)
  | _, _ => (none, 0, false)

/-- The features of the transition from `x` to `x'` (refreshed or not). -/
def Feat.add (f : Feat) (x x' : Snap) (refreshed : Bool) : Feat :=
  let (h, b, o) := access x.m
  let hc := if x.σ.exited.isNone then x.m.hostCall else none
  { f with
    frames := max f.frames (frameCount x.m)
    maxAddr := max f.maxAddr (h.getD 0)
    overlaps := f.overlaps + (if o then 1 else 0)
    bulk := f.bulk + b
    fallbacks := f.fallbacks + (if refreshed then 1 else 0)
    hosts := f.hosts + (if hc.isSome then 1 else 0)
    call := (hc.map (·.1)).orElse fun _ => f.call
    fsChange := f.fsChange || (hc.isSome && ls node x.σ.nodes != ls node x'.σ.nodes) }

/-- The run's segments (the cut rule of `runCuts`) with their features: per segment the
transitions, the memory bytes at its end and its features. -/
def census (host : Host) (L : Nat) :
    Nat → Nat → Snap → Feat → Array (Nat × Nat × Feat) → Option (Array (Nat × Nat × Feat))
  | 0, _, _, _, _ => none
  | fuel + 1, seg, x, f, acc =>
    let memBytes (y : Snap) := y.m.store.mems.foldl (fun a mm => a + mm.size) 0
    let isHost := x.σ.exited.isNone && x.m.hostCall.isSome
    let (acc, seg, f) := if isHost && seg > 0 then (acc.push (seg, memBytes x, f), 0, {})
      else (acc, seg, f)
    match step1 host x with
    | none => some (acc.push (seg, memBytes x, f))
    | some (x', refreshed) =>
      let f := f.add x x' refreshed
      if isHost || seg + 1 == L then census host L fuel 0 x' {} (acc.push (seg + 1, memBytes x', f))
      else census host L fuel (seg + 1) x' f acc

/-- A width-free digest of a memory's bytes: every nonzero byte with its address (trie shape
and leaf width never enter). -/
partial def memDigest (mm : MMem) : UInt64 :=
  go mm.depth mm.data 0 7
where
  go : Nat → Chunks → Nat → UInt64 → UInt64
    | _, .z, _, h => h
    | _, .leaf c, base, h => Id.run do
      let mut h := h
      for i in [0:2 ^ W] do
        let b := c / 256 ^ i % 256
        if b != 0 then h := mixHash h (hash (base + i, b))
      return h
    | 0, .node _ _, _, h => h
    | d + 1, .node l r, base, h => go d r (base + 2 ^ (d + W)) (go d l base h)

/-- A control entry, printed whole (no shared definitions). -/
def ctlFlat : Ctl → String
  | .label n c s r => app "Ctl.label" [toString n, instrs c, ls val s, ls ai r]
  | .frame n f s r => app "Ctl.frame" [toString n, frame f, ls val s, ls ai r]
  | .handler n cs s r => app "Ctl.handler" [toString n, ls catch_ cs, ls val s, ls ai r]

/-- A width-free digest of a process state: the world, operands, code, control stack, frame,
the store's non-memory parts printed, and every memory (and the last refresh's) by its pages,
maximum and `memDigest`. Equal digests across leaf widths = the same logical state (a workload
check). -/
def stateDigest (x : Snap) : UInt64 :=
  let b := x.m.store.base
  let parts : List UInt64 := [hash (world x.σ), hash (ls val x.m.stack), hash (ls ai x.m.code),
    hash (list (x.m.ctl.map ctlFlat)), hash (frame x.m.frame), hash (ls tab b.tables),
    hash (ls glob b.globals), hash (ls elem b.elems), hash (ls data b.datas),
    hash (ls exn b.exns)] ++
    x.m.store.mems.map (fun mm => mixHash (hash (mm.pages, mm.max)) (memDigest mm)) ++
    (match x.bm with
      | some ts => ts.map fun mm => mixHash (hash (mm.pages, mm.max)) (memDigest mm)
      | none => [0])
  parts.foldl mixHash 0

/-! ## Printing states -/

/-- The printer's memory of the last state: the named tries of the memories and of the last
refresh's memories. -/
structure Named where
  /-- Current memories. -/
  cur : Array NT := #[]
  /-- The last refresh's memories. -/
  base : Array NT := #[]

/-- The store `{ fixedBase with … }` of blank `s` whose `base.mems` = `bm`'s abstraction (else
`baseMems0`, the allocation's). -/
def storeExpr (s : MStore) (bm : Option (List MMem)) (nm : Named) : PM (String × Named) := do
  let (mems, cur) ← memories s.mems nm.cur
  let (baseMems, baseNt) ← match bm with
    | none => pure ("baseMems0", nm.base)
    | some ts => do
      let (names, nts) ← memories ts nm.base
      pure (← intern "List MemInst" s!"List.map MMem.abs {list names}" true, nts)
  let b := s.base
  let tables ← intern "List TableInst" (ls tab b.tables)
  let globals ← intern "List GlobalInst" (ls glob b.globals)
  let elems ← intern "List ElemInst" (ls elem b.elems)
  let datas ← intern "List DataInst" (ls data b.datas)
  let exns ← intern "List ExnInst" (ls exn b.exns)
  -- the heap only grows: an empty one is `fixedBase`'s (also empty), a non-empty one prints whole
  let heap := if b.heap.structs.isEmpty && b.heap.arrays.isEmpty then ""
    else s!", heap := \{ structs := {ls structInst b.heap.structs}, " ++
      s!"arrays := {ls arrayInst b.heap.arrays} }"
  let baseE ← intern "Store" (s!"\{ fixedBase with tables := {tables}, globals := {globals}, " ++
    s!"elems := {elems}, datas := {datas}, exns := {exns}, mems := {baseMems}{heap} }") true
  return (s!"\{ base := {baseE}, mems := {list mems} }", ⟨cur, baseNt⟩)

/-- A machine state (blank `m`, `base.mems` = `bm`'s abstraction). -/
def machineExpr (m : MState) (bm : Option (List MMem)) (nm : Named) : PM (String × Named) := do
  let (store, nm) ← storeExpr m.store bm nm
  let f ← intern "Frame" (frame m.frame)
  let c ← codeList m.code
  let k ← m.ctl.mapM control
  return (s!"\{ store := {store}, frame := {f}, stack := {ls val m.stack}, " ++
    s!"code := {c}, ctl := {list k} }", nm)

/-- A process state `(world, machine)`. -/
def stateExpr (x : Snap) (nm : Named) : PM (String × Named) := do
  let (m, nm) ← machineExpr x.m x.bm nm
  let σ ← intern "State" (world x.σ) true
  return (s!"({σ}, {m})", nm)

/-! ## Validation chunks -/

mutual
/-- Instructions in `i`, nested bodies included. -/
partial def isz : Instr → Nat
  | .block _ b | .loop _ b | .tryTable _ _ b => 1 + bsz b
  | .if_ _ t e => 1 + bsz t + bsz e
  | _ => 1
/-- Instructions in `is`, nested bodies included. -/
partial def bsz : List Instr → Nat
  | [] => 0
  | i :: is => isz i + bsz is
end

/-- Consecutive functions in chunks of at most `target` instructions (a larger function alone):
each chunk's first index and length. The kernel's memory for one validation declaration grows
with the instructions it checks (≈ 0.1 MB each, 1.2–1.4 ms each). -/
def validChunks (target : Nat) (fs : List Func) : Array (Nat × Nat) := Id.run do
  let mut out := #[]
  let mut start := 0
  let mut count := 0
  let mut size := 0
  for (f, i) in fs.zipIdx do
    let s := bsz f.body
    if count > 0 && size + s > target then
      out := out.push (start, count)
      start := i
      count := 0
      size := 0
    count := count + 1
    size := size + s
  if count > 0 then out := out.push (start, count)
  return out

/-! ## Modules -/

/-- What every generated module names. -/
structure Ctx where
  /-- Module prefix (from the output directory). -/
  mods : String
  /-- Namespace of the generated declarations. -/
  ns : String
  /-- The lifted module (import) and its namespace. -/
  lifted : String
  /-- The lifted module's namespace. -/
  liftedNs : String

/-- A generated module's text. -/
def leanFile (c : Ctx) (imports : List String) (body : String) : String :=
  "\n".intercalate (imports.map ("import " ++ ·)) ++ "\n\n" ++
  "/-! Generated by `fva checkpoint`: every equation below is checked by the kernel. -/\n\n" ++
  "open FVA.Wasm FVA.Wasm.Exec FVA.Wasm.Exec.Machine FVA.Wasi\n\n" ++
  "set_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option linter.all false\n\n" ++
  s!"namespace {c.ns}\n\n" ++ body ++ s!"\nend {c.ns}\n"

/-- The pool lines written so far, cleared. -/
def flush : PM String := do
  let p ← get
  set { p with lines := #[] }
  return "".intercalate p.lines.toList

/-- The balanced composition of the segments from endpoint `lo` to `hi` (each unit `stride`
segments, named by `name` at its last endpoint): nested `sysRun_join`s over endpoint names. -/
partial def join (thm : String) (fuel : Nat → Nat → Nat) (ep : Nat → String)
    (name : Nat → String) (stride lo hi : Nat) (depth : Nat := 1) : String :=
  let n := (hi - lo + stride - 1) / stride
  if n ≤ 1 then name hi else
  let mid := lo + (n / 2) * stride
  let pad := String.ofList (List.replicate (2 * depth) ' ')
  s!"({thm} (a := {fuel lo mid}) (b := {fuel mid hi}) (c := {fuel lo hi}) " ++
    s!"{ep lo} {ep mid} {ep hi} rfl\n{pad}" ++
    join thm fuel ep name stride lo mid (depth + 1) ++ s!"\n{pad}" ++
    join thm fuel ep name stride mid hi (depth + 1) ++ ")"

/-- The run's facts the modules state. -/
structure RunFacts where
  /-- The instantiation fuel. -/
  fuel : Nat
  /-- `_start`'s address and the WASI memory. -/
  addr : Nat
  /-- The WASI memory's address. -/
  mem : Nat
  /-- The start world, printed. -/
  start : String
  /-- Function count, for the validation chunks. -/
  funcs : Nat
  /-- Validation chunks. -/
  chunks : Array (Nat × Nat)
  /-- Each segment's fuel (the last ends where `sysRun` stops: its transitions + 1). -/
  segs : Array Nat
  /-- Endpoint states 1…S (the last = the stop; `none` = the last cut itself). -/
  eps : Array (Option Snap)
  /-- The host's `random_get` bytes, printed (`none` = it answers no `random_get`). -/
  rand : String := "none"

/-- Every generated module (file name, text) for instantiation `ms`/`inst`/`bm₀` + the run. -/
def modules (c : Ctx) (r : RunFacts) (md : Module) (ii : Inst) (batch : Nat) :
    Array (String × String) := Id.run do
  let L := c.liftedNs
  let mut files : Array (String × String) := #[]
  let mut pool : Pool := {}
  let allocMems := ls (fun (lim : Limits) =>
    s!"\{ pages := {lim.min}, max := {opt toString lim.max}, byte := fun _ => 0 }") md.mems
  -- Launch: instance, fixed store parts, the instantiation in segments, the start
  let inst := ii.inst
  let ((s1, nm), p) := (storeExpr ii.s₁ none {}).run pool
  let s1Pool := "".intercalate p.lines.toList
  pool := { p with lines := #[] }
  let mut nm := nm
  let mut idefs := ""
  for ((m, bm), k) in ii.cuts.toList.zipIdx do
    let ((e, nm'), p) := (machineExpr m bm nm).run pool
    pool := p
    nm := nm'
    idefs := idefs ++ s!"noncomputable def I{k + 1} : MState := {e}\n\n"
  let ((ipl, _), p) := (do let l ← flush; pure (l, ())).run pool
  pool := p
  let n := ii.fuels.size
  let ipre := ii.fuels.foldl (fun (acc : Array Nat) f => acc.push (acc.back!.add f)) #[0]
  let ifuel (lo hi : Nat) : Nat := ipre[hi]! - ipre[lo]!
  let total := ifuel 0 n
  let ileaves := "".intercalate ((List.range n).map fun i =>
    let rk := if i + 1 == n then "false" else "true"
    s!"theorem IL{i + 1} : MState.runU false {ii.fuels[i]!} I{i} = (I{i + 1}, {rk}) := by\n" ++
      "  kernel_rfl\n\n")
  let ijoin := join "runU_join false" ifuel (s!"I{·}") (fun k => s!"IL{k}") 1 0 n
  -- Start: the printed instantiation + start (definitions alone: every segment imports it)
  files := files.push ("Start.lean",
    leanFile c ["FVA.Lifted", "FVA.Impl.Exec.WasiHost", c.lifted] <|
    s!"/-- The module instance. -/\nnoncomputable def inst : ModuleInst := {moduleInst inst}\n\n" ++
    s!"/-- The store parts no step changes. -/\nnoncomputable def fixedBase : Store := " ++
    s!"{fixedBase L ii.s₁.base md.imports.length}\n\n" ++
    s!"/-- The memories as allocated. -/\n" ++
    s!"noncomputable def baseMems0 : List MemInst := {allocMems}\n\n" ++
    s1Pool ++
    s!"\n/-- The store as allocated. -/\nnoncomputable def S1 : MStore := {s1}\n\n" ++
    "/-- The initialization run's start. -/\nnoncomputable def I0 : MState :=\n" ++
    "  { store := S1, frame := ⟨[], inst⟩, stack := [], " ++
    s!"code := (initCode {L}.module).map .plain, ctl := [] }\n\n" ++
    ipl ++ "\n" ++ idefs ++
    s!"/-- The store after instantiation. -/\nnoncomputable def ms : MStore := (I{n}).store\n\n" ++
    s!"/-- The world at start. -/\nnoncomputable def start : State := {r.start}\n\n" ++
    s!"/-- The WASI host of the run. -/\n" ++
    s!"noncomputable def host := wasiHost {L}.module {r.mem} {r.rand}\n\n" ++
    s!"/-- The process at start. -/\nnoncomputable def C0 : State × MState := " ++
    s!"(start, MState.ofInvoke ms {r.addr} [])\n")
  -- Launch: the instantiation, proved in segments, and the exports
  files := files.push ("Launch.lean", leanFile c [s!"{c.mods}.Start", "FVA.Proof.Exec.Compose"] <|
    s!"theorem alloc_eq : (Ref.prepareVals {r.fuel} (hostMStore {L}.module).abs {L}.module " ++
    s!"(hostImports {L}.module)).map (fun p => (hostMStore {L}.module).alloc p.1 {L}.module " ++
    s!"(hostImports {L}.module) p.2.1 p.2.2.1 p.2.2.2) = some (S1, inst) := by\n" ++
    "  kernel_rfl\n\n" ++
    ileaves ++
    s!"theorem init_run : MState.runU false {total} I0 = (I{n}, false) :=\n  {ijoin}\n\n" ++
    s!"theorem init_ending : (I{n}).ending = .returned [] := by\n  kernel_rfl\n\n" ++
    s!"theorem inst_eq : instantiateU {r.fuel} (hostMStore {L}.module) {L}.module " ++
    s!"(hostImports {L}.module) = some (ms, inst) :=\n" ++
    (if r.fuel == total then "  instantiateU_of_run alloc_eq init_run init_ending\n\n"
      else s!"  instantiateU_of_run alloc_eq " ++
        s!"(runU_stop false {total} {r.fuel - total} init_run) init_ending\n\n") ++
    s!"theorem start_export : inst.exportFunc \"_start\" = some {r.addr} := " ++
    s!"by decide +kernel\n\n" ++
    s!"theorem memory_export : inst.exportMem \"memory\" = some {r.mem} := by decide +kernel\n")
  -- Valid: the module's validity in chunks, the launch
  let p := s!"(Valid.Check.func (Valid.moduleContext {L}.module))"
  let chunkThms := "".intercalate (r.chunks.toList.zipIdx.map fun ((a, n), j) =>
    s!"theorem V{j} : (({L}.module.funcs.drop {a}).take {n}).all {p} = true := by\n" ++
    "  decide +kernel\n\n")
  let chain := r.chunks.toList.zipIdx.foldr (fun ((a, n), j) acc =>
    s!"(Valid.all_drop_of {a} {n} V{j} {acc})") "funcs_end"
  files := files.push ("Valid.lean", leanFile c [s!"{c.mods}.Launch", "FVA.Proof.Valid.Chunks",
    "FVA.Proof.Wasi.Canonical"] <|
    s!"theorem shell : Valid.validateShell {L}.module = true := by decide +kernel\n\n" ++
    chunkThms ++
    s!"theorem funcs_end : ({L}.module.funcs.drop {r.funcs}).all {p} = true := " ++
    s!"by decide +kernel\n\n" ++
    s!"theorem valid : Valid.ModuleValid {L}.module := Valid.valid_of_chunks shell {chain}\n\n" ++
    s!"theorem start_ok : startOK ms.abs {r.addr} = true := by decide +kernel\n\n" ++
    s!"theorem launches : ∃ c mem, Launch {L}.module \"_start\" [] c mem :=\n" ++
    "  launch_exists inst_eq valid (by decide +kernel) start_export memory_export start_ok\n")
  -- checkpoints + leaves, `batch` segments per module
  let S := r.segs.size
  let last := r.eps[S - 1]?.join.isNone
  let epName (k : Nat) : String := if k == S && last then s!"C{S - 1}" else s!"C{k}"
  let pre := r.segs.foldl (fun (acc : Array Nat) f => acc.push (acc.back!.add f)) #[0]
  let fuel (lo hi : Nat) : Nat := pre[hi]! - pre[lo]!
  let batches := (S + batch - 1) / batch
  for j in [1:batches + 1] do
    let lo := (j - 1) * batch
    let hi := min (j * batch) S
    let mut defs := ""
    for k in [lo + 1:hi + 1] do
      if let some (some x) := r.eps[k - 1]? then
        let ((e, nm'), p) := (stateExpr x nm).run pool
        pool := p
        nm := nm'
        defs := defs ++ s!"noncomputable def C{k} : State × MState := {e}\n\n"
    let ((pl, _), p) := (do let l ← flush; pure (l, ())).run pool
    pool := p
    files := files.push (s!"CP{j}.lean", leanFile c [if j == 1 then s!"{c.mods}.Start"
      else s!"{c.mods}.CP{j - 1}"] (pl ++ "\n" ++ defs))
    let leaves := "".intercalate ((List.range (hi - lo)).map fun i =>
      let k := lo + i + 1
      let rk := if k == S then "false" else "true"
      s!"theorem L{k} : sysRun State.exited host {r.segs[k - 1]!} {epName (k - 1)} = " ++
        s!"({epName k}.1, {epName k}.2, {rk}) := by\n  kernel_rfl\n\n")
    let rB := if hi == S then "false" else "true"
    files := files.push (s!"Leaves{j}.lean", leanFile c [s!"{c.mods}.CP{j}",
      "FVA.Proof.Exec.Compose"] <|
      leaves ++ s!"theorem B{j} : sysRun State.exited host {fuel lo hi} {epName lo} = " ++
        s!"({epName hi}.1, {epName hi}.2, {rB}) :=\n  " ++
        join "sysRun_join" fuel epName (fun k => s!"L{k}") 1 lo hi ++ "\n")
  let top := join "sysRun_join" fuel epName (fun k => s!"B{(k + batch - 1) / batch}") batch 0 S
  files := files.push ("Run.lean", leanFile c
    ((List.range batches).map (fun j => s!"{c.mods}.Leaves{j + 1}")) <|
    s!"/-- The process where the run stops. -/\nnoncomputable def final : State × MState := " ++
    s!"{epName S}\n\n" ++
    s!"theorem run_eq : sysRun State.exited (wasiHost {L}.module {r.mem} {r.rand}) {fuel 0 S} " ++
    s!"(start, MState.ofInvoke ms {r.addr} []) = (final.1, final.2, false) :=\n  {top}\n")
  return files

/-- A self-contained window: segments `k₀ … k₀ + n - 1` of the run (`r.segs`, `r.eps`), its
start state printed from scratch with its own definitions (`w…`; `Start` still supplies the
instance and the fixed store parts), each segment a leaf `WL<k>`, their composition
`window_eq`. Independent of every other checkpoint module: an anchor or a measurement unit. -/
def windowModule (c : Ctx) (r : RunFacts) (k₀ n : Nat) (startSnap : Snap) : String := Id.run do
  let S := r.segs.size
  let last := r.eps[S - 1]?.join.isNone
  let mut pool : Pool := { pre := "w" }
  let mut nm : Named := {}
  let mut defs := ""
  let name (k : Nat) : String := if k == S && last then s!"WC{S - 1}" else s!"WC{k}"
  let states := (startSnap, k₀ - 1) :: ((List.range n).filterMap fun i =>
    let k := k₀ + i
    match r.eps[k - 1]? with
    | some (some x) => some (x, k)
    | _ => none)
  for (x, k) in states do
    let ((e, nm'), p) := (stateExpr x nm).run pool
    pool := p
    nm := nm'
    defs := defs ++ s!"noncomputable def WC{k} : State × MState := {e}\n\n"
  let leaves := "".intercalate ((List.range n).map fun i =>
    let k := k₀ + i
    let rk := if k == S then "false" else "true"
    s!"theorem WL{k} : sysRun State.exited host {r.segs[k - 1]!} {name (k - 1)} = " ++
      s!"({name k}.1, {name k}.2, {rk}) := by\n  kernel_rfl\n\n")
  let pre := r.segs.foldl (fun (acc : Array Nat) f => acc.push (acc.back!.add f)) #[0]
  let fuel (lo hi : Nat) : Nat := pre[hi]! - pre[lo]!
  let lo := k₀ - 1
  let hi := k₀ - 1 + n
  let rB := if hi == S then "false" else "true"
  leanFile c [s!"{c.mods}.Start", "FVA.Proof.Exec.Compose"] <|
    "".intercalate pool.lines.toList ++ "\n" ++ defs ++ leaves ++
    s!"theorem window_eq : sysRun State.exited host {fuel lo hi} {name lo} = " ++
    s!"({name hi}.1, {name hi}.2, {rB}) :=\n  " ++
    join "sysRun_join" fuel name (fun k => s!"WL{k}") 1 lo hi ++ "\n"

/-! ## The command -/

/-- The command line. -/
structure Opts where
  /-- The module's path. -/
  wasm : Option String := none
  /-- The output directory (= the generated modules' prefix, relative to the project root). -/
  out : Option String := none
  /-- Namespace of the generated declarations. -/
  ns : Option String := none
  /-- The lifted module's name. -/
  lifted : Option String := none
  /-- The lifted module's namespace (default: its name). -/
  liftedNs : Option String := none
  /-- Preopens: host directory + guest name, in order. -/
  dirs : Array (String × String) := #[]
  /-- Environment entries `K=V`, in order. -/
  env : Array String := #[]
  /-- The file standard input reads (default: empty). -/
  stdin : Option String := none
  /-- Transitions per segment. -/
  leaf : Nat := 1000
  /-- Segments per module. -/
  batch : Nat := 10
  /-- The most transitions the run may take. -/
  fuel : Nat := 1000000000
  /-- Compare with the committed manifest; write nothing. -/
  check : Bool := false
  /-- Write the per-segment features here. -/
  census : Option String := none
  /-- Bytes for every `random_get` (a measurement run: a claim must cover every value). -/
  random : Option ByteArray := none
  /-- Write only a self-contained window: first segment, segment count. -/
  window : Option (Nat × Nat) := none
  /-- The guest's arguments after argv[0]. -/
  args : Array String := #[]

/-- The options that take a value. -/
def valued : List String :=
  ["--ns", "--lifted", "--lifted-ns", "--dir", "--env", "--stdin", "--leaf", "--batch", "--fuel",
    "--census", "--window", "--random"]

/-- A positive whole number. -/
def posNat (opt v : String) : Except String Nat :=
  match v.toNat? with
  | some n => if n > 0 then .ok n else .error s!"{opt} {v}: give a positive whole number"
  | none => .error s!"{opt} {v}: give a positive whole number"

/-- Parse `fva checkpoint`'s arguments (options before `--` in any order). -/
def parse : List String → Opts → Except String Opts
  | [], o => done o
  | "--" :: rest, o => done { o with args := rest.toArray }
  | "--check" :: rest, o => parse rest { o with check := true }
  | "--census" :: v :: rest, o => parse rest { o with census := some v }
  | "--random" :: v :: rest, o => match Run.unhex v with
    | some b => parse rest { o with random := some b }
    | none => .error s!"--random {v}: give the bytes as hex digits, two per byte"
  | "--window" :: k :: n :: rest, o => do
    parse rest { o with window := some (← posNat "--window" k, ← posNat "--window" n) }
  | "--ns" :: v :: rest, o => parse rest { o with ns := some v }
  | "--lifted" :: v :: rest, o => parse rest { o with lifted := some v }
  | "--lifted-ns" :: v :: rest, o => parse rest { o with liftedNs := some v }
  | "--stdin" :: v :: rest, o => parse rest { o with stdin := some v }
  | "--dir" :: v :: rest, o =>
    let (h, g) := match v.splitOn "::" with
      | [h] => (h, h)
      | h :: g => (h, "::".intercalate g)
      | [] => (v, v)
    if h.isEmpty then .error "--dir needs a host directory" else
    parse rest { o with dirs := o.dirs.push (h, g) }
  | "--env" :: v :: rest, o =>
    if v.contains '=' then parse rest { o with env := o.env.push v }
    else .error s!"--env {v}: write NAME=VALUE"
  | "--leaf" :: v :: rest, o => do parse rest { o with leaf := ← posNat "--leaf" v }
  | "--batch" :: v :: rest, o => do parse rest { o with batch := ← posNat "--batch" v }
  | "--fuel" :: v :: rest, o => do parse rest { o with fuel := ← posNat "--fuel" v }
  | a :: rest, o =>
    if valued.contains a then .error s!"{a} needs a value"
    else if a.startsWith "-" then .error s!"unknown option {a}"
    else if o.wasm.isNone then parse rest { o with wasm := some a }
    else if o.out.isNone then parse rest { o with out := some a }
    else .error s!"{a}: give the program's arguments after --"
where
  /-- Every required argument given. -/
  done (o : Opts) : Except String Opts :=
    if o.wasm.isNone || o.out.isNone then
      .error "give the module and the output directory: fva checkpoint <file.wasm> <dir> …"
    else if o.ns.isNone then .error "give the namespace: --ns Name"
    else if o.lifted.isNone then .error "give the lifted module: --lifted Module"
    else .ok o

/-- `fva checkpoint: ` + a message on stderr. -/
def note (msg : String) : IO Unit := IO.eprintln s!"fva checkpoint: {msg}"

/-- Hex of a byte string. -/
def hex (b : Bytes) : String := FVA.Tool.toHex ⟨b.toArray⟩

/-- The tree's files + directories as manifest rows (guest path, then sha256 of the bytes via
`files`, collected for one `sha256sum`). -/
partial def treeRows (pre : String) : Tree → List (String × Option Bytes)
  | .file d => [(pre, some d)]
  | .dir es => (pre, none) :: es.flatMap fun (n, t) =>
    treeRows (pre ++ "/" ++ String.fromUTF8! ⟨n.toArray⟩) t

/-- `fva checkpoint`, unguarded. -/
def run (args : List String) : IO UInt32 := do
  match parse args {} with
  | .error e => note e; return 2
  | .ok o =>
  let (some wasm, some out, some ns, some lifted) := (o.wasm, o.out, o.ns, o.lifted)
    | note "give the module, the directory, --ns and --lifted"; return 2
  let outP : System.FilePath := out
  if outP.isAbsolute || outP.components.contains ".." then
    note "give the output directory relative to the project root, without `..`"; return 2
  let mods := ".".intercalate (outP.components.filter (· ≠ "."))
  let c : Ctx := { mods, ns, lifted, liftedNs := o.liftedNs.getD lifted }
  -- the world, as `fva run` builds it
  let mut dirs : Array (Bytes × Tree) := #[]
  let mut canon : Array System.FilePath := #[]
  for (h, g) in o.dirs do
    unless ← System.FilePath.isDir h do
      note s!"--dir {h}: not a directory"; return 2
    let cp ← IO.FS.realPath h
    if canon.any fun d => d == cp || (cp.toString.startsWith (d.toString ++ "/")) ||
        (d.toString.startsWith (cp.toString ++ "/")) then
      note s!"--dir {h}: overlaps another --dir"; return 2
    canon := canon.push cp
    match ← (Run.readTree h).toBaseIO with
    | .ok t => dirs := dirs.push (g.toUTF8.data.toList, t)
    | .error e => note s!"--dir {h}: {Run.oneLine e}"; return 2
  let bs ← match ← (IO.FS.readBinFile wasm).toBaseIO with
    | .ok bs => pure bs
    | .error e => do note s!"{wasm}: {Run.oneLine e}"; return 2
  let stdin ← match o.stdin with
    | none => pure ByteArray.empty
    | some f => match ← (IO.FS.readBinFile f).toBaseIO with
      | .ok b => pure b
      | .error e => do note s!"--stdin {f}: {Run.oneLine e}"; return 2
  let md ← match Decode.decode (FVA.Tool.packBytes bs) bs.size with
    | .ok m => pure m
    | .error e => do note s!"{wasm}: FVA cannot decode it ({repr e})"; return 2
  if let some e := Run.loadError md then note s!"{wasm}: {e}"; return 2
  let some (ms₀, inst₀) := instantiateU (2 ^ 40) (hostMStore md) md (hostImports md)
    | note s!"{wasm}: instantiation failed (an initializer or segment traps)"; return 2
  let some addr := Run.startOf ms₀ inst₀
    | note s!"{wasm}: no _start function of type [] → []"; return 2
  let some mem := inst₀.exportMem "memory" | note s!"{wasm}: the module exports no memory"; return 2
  -- the smallest power of ten that instantiates: the fuel the statement names
  let some fuel := (List.range 13).findSome? fun k =>
      let f := 10 ^ (k + 1)
      if (instantiateU f (hostMStore md) md (hostImports md)).isSome then some f else none
    | note s!"{wasm}: instantiation needs more than 10^13 steps"; return 2
  let some ii := instTracked fuel o.leaf md
    | note s!"{wasm}: the tracked instantiation disagrees with instantiateU"; return 2
  -- the statement names the exact fuel the initialization run spends (its steps + 1): then the
  -- composed segments state it with no arithmetic left for the elaborator to unfold
  let total := ii.fuels.foldl (· + ·) 0
  -- the preparation runs each initializer on that fuel too: a GC constant expression can take more
  -- steps than the whole initialization run (an empty one takes 1), so the statement's fuel = the
  -- least one from `total` up that prepares (`Launch` extends `init_run` by `runU_stop`)
  let some fuel := Id.run do
      for k in [0:fuel + 1] do
        if (Ref.prepareVals (total + k) (hostMStore md).abs md (hostImports md)).isSome then
          return some (total + k)
      return none
    | note s!"{wasm}: the preparation fails at every fuel up to {fuel}"; return 2
  let some ii := instTracked fuel o.leaf md
    | note s!"{wasm}: instantiation with the run's exact fuel {fuel} fails"; return 2
  unless (instantiateU fuel (hostMStore md) md (hostImports md)).isSome do
    note s!"{wasm}: instantiateU with the run's exact fuel {fuel} fails"; return 2
  let (ms, bm₀) := ii.store
  let argv := (System.FilePath.mk wasm).fileName.getD wasm :: o.args.toList
  let argvB := argv.map (·.toUTF8.data.toList)
  let envB := o.env.toList.map (·.toUTF8.data.toList)
  let σ₀ := State.init argvB envB stdin.data.toList dirs.toList [0, 0, 0, 0]
  let start := app "State.init" [ls bytes argvB, ls bytes envB, bytes stdin.data.toList,
    ls (fun (g, t) => pair (bytes g) (tree t)) dirs.toList, "[0, 0, 0, 0]"]
  let randB : Option Bytes := o.random.map (·.data.toList)
  let host := wasiHost md mem randB
  let x₀ : Snap := ⟨σ₀, blank (MState.ofInvoke ms addr []), bm₀⟩
  let some (cuts, stop, tail) := runCuts host o.leaf o.fuel 0 0 x₀ #[⟨0, x₀⟩]
    | note s!"step limit {o.fuel} reached"; return 2
  match Run.stopOf md mem stop.σ stop.m false with
  | .exited _ | .returned | .trapped | .thrown => pure ()
  | .unanswered "random_get" _ =>
    note ("host call random_get stopped the run: a claim must cover every random value, which " ++
      "fva checkpoint does not prove yet; --random HEX fixes the bytes for a measurement run")
    return 2
  | .unanswered call why => note s!"host call {call} stopped the run: {why}"; return 2
  | .choice => note "the next step has more than one allowed result (a NaN payload)"; return 2
  | _ => note "the machine is stuck"; return 2
  let poss := cuts.map (·.pos)
  let segs := (List.range (poss.size - 1)).map (fun k => poss[k + 1]! - poss[k]!)
  let segs := (segs ++ [tail + 1]).toArray
  let eps := ((cuts.toList.drop 1).map (some ·.s) ++
    [if tail == 0 then none else some stop]).toArray
  let chunks := validChunks 16384 md.funcs
  let rand := match randB with
    | some b => app "some" [bytes b]
    | none => "none"
  let r : RunFacts := { fuel, addr, mem, start, funcs := md.funcs.length, chunks, segs, eps, rand }
  if let some f := o.census then
    let some rows := census host o.leaf o.fuel 0 x₀ {} #[]
      | note "the census run disagrees with the cut run"; return 2
    let mut pos := 0
    let mut lines := #[s!"# functions defined {md.funcs.length} imported {md.imports.length}",
      "segment\tstart\ttransitions\tmem_bytes\tframes\tmax_addr\toverlaps\tbulk\t" ++
        "fallbacks\thosts\tcall\tfs_change"]
    for ((t, mb, ft), k) in rows.toList.zipIdx do
      lines := lines.push (s!"{k + 1}\t{pos}\t{t}\t{mb}\t{ft.frames}\t{ft.maxAddr}\t" ++
        s!"{ft.overlaps}\t{ft.bulk}\t{ft.fallbacks}\t{ft.hosts}\t" ++
        s!"{(ft.call.bind fun id => (bind md id).map (·.info.1)).getD "-"}\t" ++
        s!"{if ft.fsChange then 1 else 0}")
      pos := pos + t
    IO.FS.writeFile f ("\n".intercalate lines.toList ++ "\n")
  let all := modules c r md ii o.batch
  let files := match o.window with
    | none => all
    | some (k₀, n) => all.filter (·.1 == "Start.lean")
  let files ← match o.window with
    | none => pure files
    | some (k₀, n) =>
      if k₀ + n - 1 > segs.size then
        note s!"--window {k₀} {n}: the run has {segs.size} segments"; return 2
      let snapAt (k : Nat) : Snap := if h : k < cuts.size then cuts[k].s else stop
      pure (files.push ("Window.lean", windowModule c r k₀ n (snapAt (k₀ - 1))))
  -- hash every input + output, then the manifest
  IO.FS.withTempDir fun tmp => do
    for (n, t) in files do IO.FS.writeFile (tmp / n) t
    let mut blobs : Array (String × Bytes) := #[("stdin", stdin.data.toList),
      ("stdout", stop.σ.stdout), ("stderr", stop.σ.stderr)]
    let mut rows : Array String := #[]
    for (g, t) in dirs do
      for (p, d) in treeRows (String.fromUTF8! ⟨g.toArray⟩) t do
        match d with
        | some d =>
          blobs := blobs.push (s!"file{blobs.size}", d)
          rows := rows.push s!"file\t{p}\t@{blobs.size - 1}\t{d.length}"
        | none => rows := rows.push s!"dir\t{p}"
    for (n, b) in blobs do IO.FS.writeBinFile (tmp / s!"{n}.bin") ⟨b.toArray⟩
    let paths := (files.map (tmp / ·.1)) ++ (blobs.map fun (n, _) => tmp / s!"{n}.bin") ++
      #[System.FilePath.mk wasm]
    let h ← FVA.Trust.sha256Of paths
    let sha (p : System.FilePath) : String := h[p.toString]?.getD "?"
    let blobSha (i : Nat) : String := sha (tmp / s!"{blobs[i]!.1}.bin")
    let rows' := rows.map fun row => match row.splitOn "\t@" with
      | [a, b] => match b.splitOn "\t" with
        | [i, n] => s!"{a}\t{blobSha (i.toNat?.getD 0)}\t{n}"
        | _ => row
      | _ => row
    let stopRow := match Run.stopOf md mem stop.σ stop.m false with
      | .exited k => s!"exited {k}"
      | .returned => "returned"
      | .trapped => "trapped"
      | _ => "thrown"
    let manifest := "\n".intercalate (
      ["fva-checkpoint\t1", s!"W\t{W}", s!"wasm\t{sha wasm}\t{bs.size}",
        s!"lifted\t{c.lifted}\t{c.liftedNs}", s!"modules\t{c.mods}\t{c.ns}"] ++
      argvB.map (s!"argv\t{hex ·}") ++ envB.map (s!"env\t{hex ·}") ++
      [s!"stdin\t{blobSha 0}\t{stdin.size}"] ++ rows'.toList ++
      ["clocks\t0 0 0 0", s!"leaf\t{o.leaf}", s!"batch\t{o.batch}", s!"inst-fuel\t{fuel}",
        s!"start\t{addr}\tmemory\t{mem}", s!"transitions\t{segs.foldl (· + ·) 0 - 1}",
        s!"stop\t{stopRow}", s!"stdout\t{blobSha 1}\t{stop.σ.stdout.length}",
        s!"stderr\t{blobSha 2}\t{stop.σ.stderr.length}"] ++
      (match o.window with
        | none => (List.range segs.size).map (fun k =>
            s!"segment\t{k + 1}\t{poss[k]?.getD poss.back!}\t{segs[k]!}\tL{k + 1}")
        | some (k₀, n) =>
          let snapAt (k : Nat) : Snap := if h : k < cuts.size then cuts[k].s else stop
          (List.range n).map (fun i => let k := k₀ + i
            s!"segment\t{k}\t{poss[k - 1]?.getD poss.back!}\t{segs[k - 1]!}\tWL{k}") ++
          (List.range (n + 1)).map (fun i => let k := k₀ - 1 + i
            s!"digest\t{k}\t{(stateDigest (snapAt k)).toNat}")) ++
      files.toList.map (fun (n, _) => s!"source\t{n}\t{sha (tmp / n)}")) ++ "\n"
    let old := outP / "checkpoints.tsv"
    if o.check then
      let prev ← match ← (IO.FS.readFile old).toBaseIO with
        | .ok t => pure t
        | .error _ => do note s!"{old}: no manifest to compare with"; return 2
      if prev == manifest then
        IO.println s!"fva checkpoint: {old} matches the regenerated run ({segs.size} segments)"
        return 0
      let a := prev.splitOn "\n"
      let b := manifest.splitOn "\n"
      let i := ((List.range (max a.length b.length)).find? fun i => a[i]? != b[i]?).getD 0
      note (s!"{old} differs at line {i + 1}: committed `{a[i]?.getD ""}`, " ++
        s!"regenerated `{b[i]?.getD ""}`")
      return 1
    IO.FS.createDirAll outP
    -- the earlier run's files go first (their names are in its manifest)
    if let .ok t := ← (IO.FS.readFile old).toBaseIO then
      for l in t.splitOn "\n" do
        if let ["source", n, _] := l.splitOn "\t" then
          if !(n.contains '/') && (← (outP / n).pathExists) then IO.FS.removeFile (outP / n)
    for (n, t) in files do IO.FS.writeFile (outP / n) t
    IO.FS.writeFile old manifest
    IO.println (s!"fva checkpoint: {files.size} modules + {old}: {segs.size} segments, " ++
      s!"{segs.foldl (· + ·) 0 - 1} transitions, {stopRow}")
    return 0

/-- `fva checkpoint` (2 on an unexpected IO error). -/
def main (args : List String) : IO UInt32 := do
  match ← (run args).toBaseIO with
  | .ok rc => return rc
  | .error e => note (Run.oneLine e); return 2

end FVA.Tool.Checkpoint
