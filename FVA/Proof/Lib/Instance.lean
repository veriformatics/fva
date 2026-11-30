import FVA.Proof.Lib.Walk
import FVA.Spec.CAbi
import FVA.Proof.Exec.Instantiate

/-!
# Fresh instances of lifted modules (U8 L2)

A module without imports, globals, element/data segments or start function, whose tables start
null, has one fresh instance: its allocation in the empty store with null table elements, since
nothing but `ref.null` runs during instantiation. Claims
quantify over every instance (`Instance`), so a proof first fixes it with `instance_alloc`, then
evaluates the allocation (`rfl`/`decide`) to find each export's function.
-/

namespace FVA.Wasm.Exec

open FVA.Wasm FVA.Wasm.Exec.Ref

/-- No step starts from an empty instruction sequence. -/
theorem no_step_nil {H : HostSem} {s : Store} {f : Frame} {c : Config} :
    ¬ Step H ⟨s, f, []⟩ c := by
  intro h
  have := seq_complete h [] [] (by simp [seqUnique])
  simp [seq] at this

/-- Executions from an empty instruction sequence go nowhere. -/
theorem steps_nil {H : HostSem} {s : Store} {f : Frame} {c : Config}
    (h : Steps H ⟨s, f, []⟩ c) : c = ⟨s, f, []⟩ := by
  cases h.cases_head with
  | inl he => exact he.symm
  | inr hs => obtain ⟨_, hs, _⟩ := hs; exact absurd hs no_step_nil

theorem nullTables_init {m : Module} (h : m.nullTables = true) {t : Table} (ht : t ∈ m.tables) :
    ∃ h, t.init = [.refNull h] := by
  have hi := List.all_eq_true.mp h t ht
  split at hi
  · exact ⟨_, ‹_›⟩
  · cases hi

/-- `ref.null` evaluates to the null reference: its only step reaches the value, the store and
frame kept. -/
theorem steps_refNull {H : HostSem} {s s' : Store} {f f' : Frame} {h : HeapType} {r : Ref}
    (hs : Steps H ⟨s, f, [.plain (.refNull h)]⟩ ⟨s', f', [(Val.ref r).instr]⟩) :
    s' = s ∧ f' = f ∧ r = .null := by
  rcases hs.cases_head with hc | ⟨mid, h₀, hrest⟩
  · cases r <;> simp [Val.instr] at hc
  · have hst : step ⟨s, f, [.plain (.refNull h)]⟩ = some ⟨s, f, [(Val.ref .null).instr]⟩ := by
      simp [step, seq, toVal, atInstr, instrStep, Val.instr]
    have hmid := step_complete h₀ hst
      (by simp [uniqueStep, seqUnique, toVal, atUnique, instrUnique])
    subst hmid
    have he := steps_values (vs := [.ref .null]) hrest
    simp only [vals, List.map_cons, List.map_nil, Config.mk.injEq, List.cons.injEq,
      and_true] at he
    obtain ⟨rfl, rfl, he⟩ := he
    refine ⟨rfl, rfl, ?_⟩
    have hv := congrArg toVal he
    simpa [toVal_instr] using hv

/-- `ref.null` evaluates to the null reference value alone, the store and frame kept. -/
theorem steps_refNull_val {H : HostSem} {s s' : Store} {f f' : Frame} {h : HeapType} {v : Val}
    (hs : Steps H ⟨s, f, [.plain (.refNull h)]⟩ ⟨s', f', [v.instr]⟩) :
    s' = s ∧ f' = f ∧ v = .ref .null := by
  cases v with
  | ref r =>
    obtain ⟨h₁, h₂, rfl⟩ := steps_refNull hs
    exact ⟨h₁, h₂, rfl⟩
  | _ =>
    rcases hs.cases_head with hc | ⟨mid, h₀, hrest⟩
    · simp [Val.instr] at hc
    · have hst : step ⟨s, f, [.plain (.refNull h)]⟩ = some ⟨s, f, [(Val.ref .null).instr]⟩ := by
        simp [step, seq, toVal, atInstr, instrStep, Val.instr]
      have hmid := step_complete h₀ hst
        (by simp [uniqueStep, seqUnique, toVal, atUnique, instrUnique])
      subst hmid
      have he := steps_values (vs := [.ref .null]) hrest
      simp only [vals, List.map_cons, List.map_nil, Config.mk.injEq, List.cons.injEq,
        and_true] at he
      have hv := congrArg toVal he.2.2
      simp [toVal_instr] at hv

/-- A value takes no step: an execution from it that reaches a value reaches the same one, the
store and frame kept. -/
theorem steps_val {H : HostSem} {s s' : Store} {f f' : Frame} {w v : Val}
    (hs : Steps H ⟨s, f, [w.instr]⟩ ⟨s', f', [v.instr]⟩) : s' = s ∧ f' = f ∧ v = w := by
  have he := steps_values (vs := [w]) hs
  simp only [vals, List.map_cons, List.map_nil, Config.mk.injEq, List.cons.injEq,
    and_true] at he
  obtain ⟨rfl, rfl, he⟩ := he
  refine ⟨rfl, rfl, ?_⟩
  have hv := congrArg toVal he
  simpa [toVal_instr] using hv

/-- Each table initializer a `ref.null` (`Module.nullTables`). -/
abbrev NullInits (ts : List Table) : Prop :=
  (ts.all fun t => match t.init with | [.refNull _] => true | _ => false) = true

/-- Null table initializers evaluate to null, the store kept. -/
theorem nullInits_eval {inst : ModuleInst} :
    ∀ {ts : List Table} {s s' : Store} {rs : List Ref}, NullInits ts →
      EvalExprs inst s (ts.map (·.init)) s' rs → s' = s ∧ rs = ts.map fun _ => .null
  | [], s, s', rs, _, h => by
    cases h
    exact ⟨rfl, rfl⟩
  | t :: ts, s, s', rs, hn, h => by
    simp only [NullInits, List.all_cons, Bool.and_eq_true] at hn
    obtain ⟨h1, h2⟩ := hn
    simp only [List.map_cons] at h
    cases h with
    | cons he hes =>
      split at h1
      · rename_i ht h0
        simp only [EvalExpr, h0, List.map_cons, List.map_nil] at he
        obtain ⟨rfl, -, rfl⟩ := steps_refNull he
        obtain ⟨rfl, rfl⟩ := nullInits_eval h2 hes
        exact ⟨rfl, rfl⟩
      · cases h1

/-- Null table initializers evaluate to null. -/
theorem nullInits_exprs (inst : ModuleInst) (s : Store) :
    ∀ {ts : List Table}, NullInits ts → EvalExprs inst s (ts.map (·.init)) s
      (ts.map fun _ => .null)
  | [], _ => .nil
  | t :: ts, hn => by
    simp only [NullInits, List.all_cons, Bool.and_eq_true] at hn
    obtain ⟨h1, h2⟩ := hn
    simp only [List.map_cons]
    refine .cons ?_ (nullInits_exprs inst s h2)
    split at h1
    · rename_i ht h0
      simp only [EvalExpr, h0, List.map_cons, List.map_nil]
      exact .single StepP.refNull
    · cases h1

/-- A fresh instance of a module without globals, segments or start function, whose tables start
null, is its allocation in the empty store (a fresh instance has no imports by definition). -/
theorem instance_alloc {m : Module} {H : HostSem} {s : Store} {inst : ModuleInst}
    (hg : m.globals = []) (ht : m.nullTables = true) (he : m.elems = []) (hd : m.datas = [])
    (hs : m.start = none) (h : Instance m H s inst) :
    (s, inst) = allocModule {} m [] [] (m.tables.map fun _ => .null) [] := by
  obtain ⟨_, s₁, ⟨s₁', inst₁, gvals, s₂, trefs, s₃, erefs, hg', ht', he', -, ha⟩, hrun⟩ := h
  rw [hg] at hg'
  cases hg'
  obtain ⟨rfl, rfl⟩ := nullInits_eval ht ht'
  simp only [he, List.map_nil] at he'
  cases he'
  have hc : initCode m = [] := by simp [initCode, he, hd, hs]
  rw [hc, List.map_nil] at hrun
  have := steps_nil hrun
  simp only [Config.mk.injEq] at this
  rw [this.1, ← ha]

/-- The canonical fresh instance of a module without imports, globals, segments or start
function, whose tables start null: its allocation in the empty store. Exposes the witness
`instantiable_alloc` hides, so a `Prepared` existence clause can name it. -/
theorem instance_alloc_self {m : Module} (H : HostSem) (hi : m.imports = [])
    (hg : m.globals = []) (ht : m.nullTables = true) (he : m.elems = []) (hd : m.datas = [])
    (hs : m.start = none) :
    Instance m H (allocModule {} m [] [] (m.tables.map fun _ => .null) []).1
      (allocModule {} m [] [] (m.tables.map fun _ => .null) []).2 := by
  have hc : initCode m = [] := by simp [initCode, he, hd, hs]
  refine ⟨by simp [ImportsMatch, hi], (allocModule {} m [] [] (m.tables.map fun _ => .null) []).1,
    ⟨{}, instZero {} m [], [], {}, m.tables.map fun _ => .null, {}, [], ?_,
      nullInits_exprs _ {} ht, ?_, rfl, rfl⟩, ?_⟩
  · rw [hg]; exact .nil
  · rw [he]; exact .nil
  · rw [hc, List.map_nil]

/-- A module without imports, globals, segments or start function, whose tables start null, is
instantiable: its allocation in the empty store is a fresh instance. -/
theorem instantiable_alloc {m : Module} (hi : m.imports = []) (hg : m.globals = [])
    (ht : m.nullTables = true) (he : m.elems = []) (hd : m.datas = []) (hs : m.start = none) :
    Instantiable m :=
  fun H => ⟨_, _, instance_alloc_self H hi hg ht he hd hs⟩

/-- A module whose preparation in the empty store computes (`prepareVals`; any fuel) has its
fresh instances there: each is that allocation's instance, reached by the initialization code from
that allocation's store (a module with globals or segments, where `instance_alloc` stops). -/
theorem instance_prepared {m : Module} {H : HostSem} {s : Store} {inst : ModuleInst} {fuel : Nat}
    {s₃ : Store} {gvals : List Val} {trefs : List Ref} {erefs : List (List Ref)}
    (hp : prepareVals fuel {} m [] = some (s₃, gvals, trefs, erefs))
    (h : Instance m H s inst) :
    inst = (allocModule { s₃ with globals := [] } m [] gvals trefs erefs).2 ∧
      Steps H ⟨(allocModule { s₃ with globals := [] } m [] gvals trefs erefs).1, ⟨[], inst⟩,
        (initCode m).map .plain⟩ ⟨s, ⟨[], inst⟩, []⟩ := by
  obtain ⟨_, s₁, hprep, hrun⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (prepareVals_unique hp hprep)
  exact ⟨rfl, hrun⟩

/-- The converse: that allocation, initialized, is a fresh instance. -/
theorem instance_of_prepared {m : Module} {H : HostSem} {s : Store} {fuel : Nat} {s₃ : Store}
    {gvals : List Val} {trefs : List Ref} {erefs : List (List Ref)} (hi : m.imports = [])
    (hp : prepareVals fuel {} m [] = some (s₃, gvals, trefs, erefs))
    (hrun : Steps H ⟨(allocModule { s₃ with globals := [] } m [] gvals trefs erefs).1,
      ⟨[], (allocModule { s₃ with globals := [] } m [] gvals trefs erefs).2⟩,
        (initCode m).map .plain⟩
      ⟨s, ⟨[], (allocModule { s₃ with globals := [] } m [] gvals trefs erefs).2⟩, []⟩) :
    Instance m H s (allocModule { s₃ with globals := [] } m [] gvals trefs erefs).2 :=
  ⟨by simp [ImportsMatch, hi], _, prepareVals_sound hp, hrun⟩

/-- `Must` is monotone in its postcondition. -/
theorem Must.mono {H : HostSem} {Q Q' : Outcome → Prop} {c : Config} (h : Must H Q c)
    (hq : ∀ o, Q o → Q' o) : Must H Q' c := by
  induction h with
  | done hf hq' => exact .done hf (hq _ hq')
  | next hs _ ih => exact .next hs ih

/-- A deterministic run that ends returning `vs` in store `s'` proves the call returns: the shape
`CallReturns` asks of the invoke configuration. -/
theorem must_returned_of_runDet {H : HostSem} {P : Store → List Val → Prop} {n : Nat}
    {c : Config} {s' : Store} {f' : Frame} {vs : List Val}
    (hr : runDet n c = some ⟨s', f', vals vs⟩) (hp : P s' vs) :
    Must H (fun | .returned s vs => P s vs | _ => False) c := by
  refine runDet_must hr ?_
  rintro (⟨s'', ws⟩ | s'' | ⟨s'', a⟩) ⟨hs, hv⟩
  · simp only at hs hv
    obtain rfl := vals_inj.mp hv.symm
    subst hs
    exact hp
  · exact absurd hv (vals_ne_trap vs)
  · exact absurd hv (vals_ne_throwing vs a)

/-- A deterministic run whose final configuration (reached by `runDet`, kept as `Option.get` so
the kernel can evaluate it) returns `vs` with a final store satisfying `P` proves the call
returns. Lets a long run close by `decide +kernel` on the concrete final configuration, without
writing the store out. -/
theorem must_returned_of_runDet_get {H : HostSem} {P : Store → List Val → Prop} {n : Nat}
    {c : Config} {vs : List Val} (hsome : (runDet n c).isSome)
    (hi : ((runDet n c).get hsome).instrs = vals vs)
    (hp : P ((runDet n c).get hsome).store vs) :
    Must H (fun | .returned s vs' => vs' = vs ∧ P s vs' | _ => False) c := by
  refine runDet_must (Option.some_get hsome).symm ?_
  rintro (⟨s'', ws⟩ | s'' | ⟨s'', a⟩) ⟨hs, hv⟩
  · obtain rfl := vals_inj.mp (hv.symm.trans hi)
    subst hs
    exact ⟨rfl, hp⟩
  · exact absurd (hi.symm.trans hv) (vals_ne_trap vs)
  · exact absurd (hi.symm.trans hv) (vals_ne_throwing vs a)

/-- The trap analogue of `must_returned_of_runDet_get`: a deterministic run that ends in a trap,
with a final store satisfying `P`, proves the call traps. -/
theorem must_trapped_of_runDet_get {H : HostSem} {P : Store → Prop} {n : Nat}
    {c : Config} (hsome : (runDet n c).isSome)
    (hi : ((runDet n c).get hsome).instrs = [.trap])
    (hp : P ((runDet n c).get hsome).store) :
    Must H (fun | .trapped s => P s | _ => False) c := by
  refine runDet_must (Option.some_get hsome).symm ?_
  rintro (⟨s'', ws⟩ | s'' | ⟨s'', a⟩) ⟨hs, hv⟩
  · exact absurd (hv.symm.trans hi) (vals_ne_trap ws)
  · subst hs
    exact hp
  · exact absurd (hv.symm.trans hi) (by simp [throwing])

end FVA.Wasm.Exec
