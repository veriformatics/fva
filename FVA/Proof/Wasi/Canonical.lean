import FVA.Proof.Wasi.Host
import FVA.Proof.Exec.Process
import FVA.Proof.Exec.Imports

/-!
# Launch canonicalization + the run bridge (contract U29b T3, public API)

`launch_canonical` (T3): where `instantiateU` succeeds on `hostMStore m`, every `Launch` of `m` at
an export starts from its store and uses its exported memory. `launch_of_instantiateU` (T3(iii))
builds a `Launch` from that run. `launch_sysMust` = the endpoint → `SysMust` bridge consumers
use: a machine run of the launched export under `wasiHost m mem none` (`sysRun`) transfers
`SysMust` under `E` from the state it stops in to every launch of `m`.
-/

namespace FVA.Wasi

open FVA.Wasm FVA.Wasm.Exec FVA.Wasm.Exec.Machine

theorem hostMStore_inv (m : Module) : (hostMStore m).Inv := fun _ h => by
  simp [hostMStore] at h

theorem hostMStore_abs (m : Module) : (hostMStore m).abs = hostStore m := rfl

/-- T3: where `instantiateU` succeeds, every launch of `m` at `name` is its configuration, with its
exported memory. -/
theorem launch_canonical {m : Module} {fuel : Nat} {ms : MStore} {inst : ModuleInst}
    (h : instantiateU fuel (hostMStore m) m (hostImports m) = some (ms, inst)) {name : String}
    {a : Nat} (ha : inst.exportFunc name = some a) {args : List Val} {c : Config} {mem : Nat}
    (hl : Launch m name args c mem) :
    c = invokeConfig ms.abs a args ∧ inst.exportMem "memory" = some mem := by
  obtain ⟨hv, -, -, -, -, s, inst', a', hI, hmem, ha', -, rfl⟩ := hl
  obtain ⟨rfl, rfl⟩ := instantiateU_unique (hostMStore_inv m) hv h hI
  obtain rfl : a' = a := Option.some.inj (ha'.symm.trans ha)
  exact ⟨rfl, hmem⟩

/-- T3(iii): `instantiateU`'s result launches `m` at `name` once `Launch`'s static conditions and
the call's argument conditions hold. -/
theorem launch_of_instantiateU {m : Module} {fuel : Nat} {ms : MStore} {inst : ModuleInst}
    (h : instantiateU fuel (hostMStore m) m (hostImports m) = some (ms, inst))
    (hv : Valid.ModuleValid m) (hs : m.start = none)
    (hinit : ∀ ex ∈ m.exports, ex.name ≠ "_initialize")
    (hfun : ∀ im ∈ m.imports, ∃ x, im.desc = .func x)
    (hbind : ∀ id im, m.imports[id]? = some im → im.module = "wasi_snapshot_preview1" →
      (Call.ofName im.name).isSome → (bind m id).isSome)
    (hm : ImportsMatch (hostStore m) m (hostImports m)) {name : String} {a : Nat}
    (ha : inst.exportFunc name = some a) {mem : Nat} (hmem : inst.exportMem "memory" = some mem)
    {args : List Val} (hok : InvokeOK ms.abs a args) :
    Launch m name args (invokeConfig ms.abs a args) mem :=
  ⟨hv, hs, hinit, hfun, hbind, ms.abs, inst, a,
    instantiate_sound (H := NoHost) (hostMStore_inv m) (mems_fit hv) hm
      (instantiateU_instantiate h),
    hmem, ha, hok, rfl⟩

/-- The run bridge: a machine run of the export `instantiateU` launches, under the WASI host
without random bytes, transfers `SysMust` under `E` from where it stops to every launch. -/
theorem launch_sysMust {m : Module} {fuel : Nat} {ms : MStore} {inst : ModuleInst}
    (h : instantiateU fuel (hostMStore m) m (hostImports m) = some (ms, inst)) {name : String}
    {a : Nat} (ha : inst.exportFunc name = some a) {mem : Nat}
    (hmem : inst.exportMem "memory" = some mem) {args : List Val}
    {Q : SysOutcome State → Prop} {n : Nat} {σ σ' : State} {m' : MState} {b : Bool}
    (hrun : sysRun State.exited (wasiHost m mem none) n (σ, MState.ofInvoke ms a args) =
      (σ', m', b))
    (hend : SysMust ((world m mem).restrict (E m mem)) true Q (σ', m'.abs)) :
    ∀ c mem', Launch m name args c mem' →
      SysMust ((world m mem').restrict (E m mem')) true Q (σ, c) := by
  intro c mem' hl
  obtain ⟨rfl, hmem'⟩ := launch_canonical h ha hl
  obtain rfl : mem = mem' := Option.some.inj (hmem.symm.trans hmem')
  have hi : (MState.ofInvoke ms a args).Inv :=
    instantiateU_inv (hostMStore_inv m) (mems_fit hl.1) h
  rw [← abs_ofInvoke]
  exact machineRun_sysMust (wasiHost_ok m mem) n hi hrun hend

/-- `Launch`'s static conditions beyond validity, decided: no start function, no `_initialize`
export, function imports alone, each bound to a WASI call, and the imports matching
`hostStore m`. -/
def launchChecks (m : Module) : Bool :=
  m.start.isNone && m.exports.all (fun ex => ex.name != "_initialize") &&
  m.imports.all (fun im => match im.desc with
    | .func _ => true
    | _ => false) &&
  (List.range m.imports.length).all (fun id => (bind m id).isSome) &&
  Ref.importsMatch (hostStore m) m (hostImports m)

/-- Function `a` of `s` takes no parameters and returns no results (`FuncInst` has no decidable
equality: this decides the match instead). -/
def startOK (s : Store) (a : Nat) : Bool :=
  match s.funcs[a]? with
  | some fi => match fi.type.expand with
    | some ⟨[], []⟩ => true
    | _ => false
  | none => false

theorem invokeOK_of_startOK {s : Store} {a : Nat} (h : startOK s a = true) :
    InvokeOK s a [] := by
  unfold startOK at h
  split at h
  · rename_i fi hfi
    split at h
    · rename_i hexp
      exact ⟨fi, ⟨[], []⟩, hfi, hexp, List.Forall₂.nil⟩
    · simp at h
  · simp at h

/-- A WASI command `m` launches at `_start` once `instantiateU` succeeds, `m` is valid, its static
checks pass and `_start` is an export taking and returning nothing. -/
theorem launch_exists {m : Module} {fuel : Nat} {ms : MStore} {inst : ModuleInst}
    (h : instantiateU fuel (hostMStore m) m (hostImports m) = some (ms, inst))
    (hv : Valid.ModuleValid m) (hc : launchChecks m = true) {a mem : Nat}
    (ha : inst.exportFunc "_start" = some a) (hmem : inst.exportMem "memory" = some mem)
    (hs : startOK ms.abs a = true) : ∃ c mem, Launch m "_start" [] c mem := by
  simp only [launchChecks, Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none,
    bne_iff_ne, ne_eq, List.mem_range] at hc
  obtain ⟨⟨⟨⟨hst, hinit⟩, hfun⟩, hbind⟩, hm⟩ := hc
  refine ⟨_, _, launch_of_instantiateU h hv hst hinit ?_ ?_ ((Ref.importsMatch_iff _ _ _).mp hm)
    ha hmem (invokeOK_of_startOK hs)⟩
  · intro im him
    have hf := hfun im him
    split at hf
    · rename_i x hx
      exact ⟨x, hx⟩
    · simp at hf
  · intro id im hid _ _
    exact hbind id (List.getElem?_eq_some_iff.mp hid).1

end FVA.Wasi
