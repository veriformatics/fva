import FVA.Proof.Exec.ConstNumeric
import FVA.Proof.Exec.Det
import FVA.Proof.Exec.Sound

/-!
# The executable preparation + instantiation are sound and unique

`Ref.prepare` yields the spec's `Module.Prepared`: each initializer's `runDet` run is a reduction
(`runDet_steps`) that keeps the frame. Every `Prepared` witness from the same store and imports
ends where it does (`prepareVals_unique`): each run is every execution's (`runDet_must`).
`Ref.instantiate` with matching imports yields `Instantiated`. Constant expressions change the
store's heap alone (`prepareVals_store`), which the machine's allocation needs: its memories stay
the evaluated store's.
-/

namespace FVA.Wasm.Exec.Ref

open FVA.Wasm FVA.Wasm.Exec

theorem step_frame_shape {H : HostSem} {c c' : Config} (h : Step H c c') :
    c'.frame.inst = c.frame.inst ∧ c'.frame.locals.length = c.frame.locals.length := by
  induction h <;> simp_all

theorem steps_frame_shape {H : HostSem} {c c' : Config} (h : Steps H c c') :
    c'.frame.inst = c.frame.inst ∧ c'.frame.locals.length = c.frame.locals.length := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | tail h hs ih =>
    rcases step_frame_shape hs with ⟨hi, hl⟩
    exact ⟨hi.trans ih.1, hl.trans ih.2⟩

/-- A frame without locals stays one. -/
theorem steps_empty_frame {H : HostSem} {s : Store} {inst : ModuleInst} {es : List AInstr}
    {c : Config} (h : Steps H ⟨s, ⟨[], inst⟩, es⟩ c) : c.frame = ⟨[], inst⟩ := by
  obtain ⟨hi, hl⟩ := steps_frame_shape h
  obtain ⟨cs, ⟨locals, inst'⟩, ci⟩ := c
  simp_all

/-! ## Soundness -/

theorem evalExpr_sound {fuel : Nat} {s s₁ : Store} {inst : ModuleInst} {e : Expr} {v : Val}
    (h : evalExpr fuel s inst e = some (s₁, v)) : EvalExpr s inst e s₁ v := by
  cases he : e.all isConstInstr <;>
    simp only [evalExpr, he, Bool.not_true, Bool.not_false, Bool.cond_false, Bool.cond_true,
      reduceCtorEq] at h
  cases hr : runDet fuel ⟨s, ⟨[], inst⟩, e.map .plain⟩ <;> simp only [hr, reduceCtorEq] at h
  rename_i c
  split at h
  · rename_i a ha
    cases hv : toVal a with
    | none => simp only [hv, Option.map_none, reduceCtorEq] at h
    | some v' =>
      simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hs₁, hvv⟩ := h
      have hs := runDet_steps (H := noHost) hr
      have hf := steps_empty_frame hs
      have hc : c = ⟨s₁, ⟨[], inst⟩, [v.instr]⟩ := by
        obtain ⟨cs, cf, ci⟩ := c
        simp only at ha hf hs₁
        rw [ha, hf, hs₁, eq_instr_of_toVal hv, hvv]
      rw [hc] at hs
      exact hs
  · contradiction

theorem evalGlobals_sound {fuel : Nat} {dts : List DefType} :
    ∀ {s : Store} {inst : ModuleInst} {gs : List Global} {s' : Store} {inst' : ModuleInst}
      {vs : List Val}, evalGlobals fuel dts s inst gs = some (s', inst', vs) →
      EvalGlobals dts s inst gs s' inst' vs
  | s, inst, [], s', inst', vs, h => by
    simp only [evalGlobals, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .nil
  | s, inst, g :: gs, s', inst', vs, h => by
    simp only [evalGlobals, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨⟨s₁, v⟩, h₁, ⟨s₂, inst₂, vs₂⟩, h₂, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact .cons (evalExpr_sound h₁) (evalGlobals_sound h₂)

theorem evalRefs_sound {fuel : Nat} {inst : ModuleInst} :
    ∀ {s : Store} {es : List Expr} {s' : Store} {rs : List Ref},
      evalRefs fuel inst s es = some (s', rs) → EvalExprs inst s es s' rs
  | s, [], s', rs, h => by
    simp only [evalRefs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .nil
  | s, e :: es, s', rs, h => by
    simp only [evalRefs, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨⟨s₁, v⟩, h₁, r, hr, ⟨s₂, rs₂⟩, h₂, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    cases v <;> simp only [asRef, reduceCtorEq, Option.some.injEq] at hr
    subst hr
    exact .cons (evalExpr_sound h₁) (evalRefs_sound h₂)

theorem evalRefss_sound {fuel : Nat} {inst : ModuleInst} :
    ∀ {s : Store} {ess : List (List Expr)} {s' : Store} {rss : List (List Ref)},
      evalRefss fuel inst s ess = some (s', rss) → EvalExprss inst s ess s' rss
  | s, [], s', rss, h => by
    simp only [evalRefss, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .nil
  | s, es :: ess, s', rss, h => by
    simp only [evalRefss, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨⟨s₁, rs⟩, h₁, ⟨s₂, rss₂⟩, h₂, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact .cons (evalRefs_sound h₁) (evalRefss_sound h₂)

/-- The pieces of a successful `prepareVals`. -/
theorem prepareVals_some {fuel : Nat} {s s₃ : Store} {m : Module} {imports : List ExternVal}
    {gvals : List Val} {trefs : List Ref} {erefs : List (List Ref)}
    (h : prepareVals fuel s m imports = some (s₃, gvals, trefs, erefs)) :
    ∃ s₁ inst₁ s₂,
      evalGlobals fuel m.defTypes s (instZero s m imports) m.globals = some (s₁, inst₁, gvals) ∧
      evalRefs fuel inst₁ s₁ (m.tables.map (·.init)) = some (s₂, trefs) ∧
      evalRefss fuel inst₁ s₂ (m.elems.map (·.init)) = some (s₃, erefs) ∧
      s₃.funcs.length = s.funcs.length := by
  simp only [prepareVals, bind, Option.bind_eq_some_iff, pure] at h
  obtain ⟨⟨s₁, inst₁, g⟩, h₁, ⟨s₂, t⟩, h₂, ⟨s₃', e⟩, h₃, u, hu, he⟩ := h
  cases u
  simp only [guard] at hu
  split at hu
  · rename_i hlen
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    exact ⟨s₁, inst₁, s₂, h₁, h₂, h₃, Nat.eq_of_beq_eq_true hlen⟩
  · contradiction

theorem prepareVals_sound {fuel : Nat} {s s₃ : Store} {m : Module} {imports : List ExternVal}
    {gvals : List Val} {trefs : List Ref} {erefs : List (List Ref)}
    (h : prepareVals fuel s m imports = some (s₃, gvals, trefs, erefs)) :
    m.Prepared s imports (allocModule { s₃ with globals := s.globals } m imports gvals trefs
      erefs).1 (allocModule { s₃ with globals := s.globals } m imports gvals trefs erefs).2 := by
  obtain ⟨s₁, inst₁, s₂, h₁, h₂, h₃, hlen⟩ := prepareVals_some h
  exact ⟨s₁, inst₁, gvals, s₂, trefs, s₃, erefs, evalGlobals_sound h₁, evalRefs_sound h₂,
    evalRefss_sound h₃, hlen, rfl⟩

theorem prepare_sound {fuel : Nat} {s s' : Store} {m : Module} {imports : List ExternVal}
    {inst : ModuleInst} (h : prepare fuel s m imports = some (s', inst)) :
    m.Prepared s imports s' inst := by
  simp only [prepare, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨⟨s₃, g, t, e⟩, hp, he⟩ := h
  have hs := prepareVals_sound hp
  rw [he] at hs
  exact hs

theorem instantiate_sound {H : HostSem} {fuel : Nat} {s s' : Store} {m : Module}
    {imports : List ExternVal} {inst : ModuleInst} (hm : ImportsMatch s m imports)
    (h : instantiate fuel s m imports = some (s', inst)) :
    Instantiated H m s imports s' inst := by
  simp only [instantiate, bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨s₁, inst₁⟩, hp, c, hr, hc⟩ := h
  rcases c with ⟨sf, ff, es⟩
  cases es with
  | nil =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    have hs := (run_sound (H := H) hr).1
    have hf := steps_empty_frame hs
    simp only at hf
    subst hf
    exact ⟨hm, s₁, prepare_sound hp, hs⟩
  | cons e es => contradiction

/-! ## Uniqueness: every execution of an initializer is the `runDet` run -/

theorem evalExpr_unique {fuel : Nat} {s s₁ s₂ : Store} {inst : ModuleInst} {e : Expr}
    {v w : Val} (h : evalExpr fuel s inst e = some (s₁, v)) (h₂ : EvalExpr s inst e s₂ w) :
    s₂ = s₁ ∧ w = v := by
  cases he : e.all isConstInstr <;>
    simp only [evalExpr, he, Bool.not_true, Bool.not_false, Bool.cond_false, Bool.cond_true,
      reduceCtorEq] at h
  cases hr : runDet fuel ⟨s, ⟨[], inst⟩, e.map .plain⟩ <;> simp only [hr, reduceCtorEq] at h
  rename_i c
  split at h
  · rename_i a ha
    cases hv : toVal a with
    | none => simp only [hv, Option.map_none, reduceCtorEq] at h
    | some v' =>
      simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hs₁, hvv⟩ := h
      have hfin : Final c (.returned s₁ [v]) :=
        ⟨hs₁, by simp [ha, vals, eq_instr_of_toVal hv, hvv]⟩
      have hm := runDet_must (H := noHost) (Q := (· = .returned s₁ [v])) hr
        (fun o ho => final_unique ho hfin)
      have hq := hm.outcome h₂ (o := .returned s₂ [w]) ⟨rfl, rfl⟩
      simp only [Outcome.returned.injEq, List.cons.injEq, and_true] at hq
      exact hq
  · contradiction

theorem evalGlobals_unique {fuel : Nat} {dts : List DefType} :
    ∀ {s : Store} {inst : ModuleInst} {gs : List Global} {s' s'' : Store}
      {inst' inst'' : ModuleInst} {vs vs' : List Val},
      evalGlobals fuel dts s inst gs = some (s', inst', vs) →
      EvalGlobals dts s inst gs s'' inst'' vs' → s'' = s' ∧ inst'' = inst' ∧ vs' = vs
  | s, inst, [], s', s'', inst', inst'', vs, vs', h, h₂ => by
    simp only [evalGlobals, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    cases h₂
    exact ⟨rfl, rfl, rfl⟩
  | s, inst, g :: gs, s', s'', inst', inst'', vs, vs', h, h₂ => by
    simp only [evalGlobals, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨⟨s₁, v⟩, h₁, ⟨s₂, inst₂, vs₂⟩, hrest, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    cases h₂ with
    | cons hv hgs =>
      obtain ⟨rfl, rfl⟩ := evalExpr_unique h₁ hv
      obtain ⟨rfl, rfl, rfl⟩ := evalGlobals_unique hrest hgs
      exact ⟨rfl, rfl, rfl⟩

theorem evalRefs_unique {fuel : Nat} {inst : ModuleInst} :
    ∀ {s : Store} {es : List Expr} {s' s'' : Store} {rs rs' : List Ref},
      evalRefs fuel inst s es = some (s', rs) → EvalExprs inst s es s'' rs' → s'' = s' ∧ rs' = rs
  | s, [], s', s'', rs, rs', h, h₂ => by
    simp only [evalRefs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases h₂
    exact ⟨rfl, rfl⟩
  | s, e :: es, s', s'', rs, rs', h, h₂ => by
    simp only [evalRefs, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨⟨s₁, v⟩, h₁, r, hr, ⟨s₂, rs₂⟩, hrest, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    cases v <;> simp only [asRef, reduceCtorEq, Option.some.injEq] at hr
    subst hr
    cases h₂ with
    | cons hv hes =>
      obtain ⟨rfl, hrv⟩ := evalExpr_unique h₁ hv
      cases hrv
      obtain ⟨rfl, rfl⟩ := evalRefs_unique hrest hes
      exact ⟨rfl, rfl⟩

theorem evalRefss_unique {fuel : Nat} {inst : ModuleInst} :
    ∀ {s : Store} {ess : List (List Expr)} {s' s'' : Store} {rss rss' : List (List Ref)},
      evalRefss fuel inst s ess = some (s', rss) → EvalExprss inst s ess s'' rss' →
      s'' = s' ∧ rss' = rss
  | s, [], s', s'', rss, rss', h, h₂ => by
    simp only [evalRefss, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases h₂
    exact ⟨rfl, rfl⟩
  | s, es :: ess, s', s'', rss, rss', h, h₂ => by
    simp only [evalRefss, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨⟨s₁, rs⟩, h₁, ⟨s₂, rss₂⟩, hrest, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    cases h₂ with
    | cons hrs hess =>
      obtain ⟨rfl, rfl⟩ := evalRefs_unique h₁ hrs
      obtain ⟨rfl, rfl⟩ := evalRefss_unique hrest hess
      exact ⟨rfl, rfl⟩

/-- Contract U31 C4: a successful preparation is every `Prepared` witness's. -/
theorem prepareVals_unique {fuel : Nat} {s s₃ s' : Store} {m : Module}
    {imports : List ExternVal} {gvals : List Val} {trefs : List Ref} {erefs : List (List Ref)}
    {inst : ModuleInst} (h : prepareVals fuel s m imports = some (s₃, gvals, trefs, erefs))
    (hp : m.Prepared s imports s' inst) :
    (s', inst) = allocModule { s₃ with globals := s.globals } m imports gvals trefs erefs := by
  obtain ⟨s₁, inst₁, s₂, h₁, h₂, h₃, -⟩ := prepareVals_some h
  obtain ⟨s₁', inst₁', g', s₂', t', s₃', e', hg, ht, he, -, halloc⟩ := hp
  obtain ⟨rfl, rfl, rfl⟩ := evalGlobals_unique h₁ hg
  obtain ⟨rfl, rfl⟩ := evalRefs_unique h₂ ht
  obtain ⟨rfl, rfl⟩ := evalRefss_unique h₃ he
  exact halloc.symm

/-! ## Constant expressions change the heap alone -/

/-- An administrative value or a constant instruction. -/
def ConstA : AInstr → Prop
  | .plain i => isConstInstr i = true
  | .refFuncAddr _ | .refExternAddr _ | .refAnyAddr _ | .refNullAddr | .refExnAddr _ => True
  | _ => False

theorem constA_val (v : Val) : ConstA v.instr := by
  cases v with
  | ref r => cases r <;> trivial
  | _ => rfl

theorem constA_vals (vs : List Val) : ∀ a ∈ vals vs, ConstA a := by
  intro a ha
  rcases List.mem_map.mp ha with ⟨v, _, rfl⟩
  exact constA_val v

/-- `s'` = `s` but for its heap. -/
abbrev HeapOnly (s s' : Store) : Prop := s' = { s with heap := s'.heap }

theorem heapOnly_trans {s₁ s₂ s₃ : Store} (h₁ : HeapOnly s₁ s₂) (h₂ : HeapOnly s₂ s₃) :
    HeapOnly s₁ s₃ := by
  rw [h₂, h₁]

set_option maxHeartbeats 1000000 in
theorem instrStep_const {s s' : Store} {f f' : Frame} {i : Instr} {stk stk' : List Val}
    {out : List AInstr} (hi : isConstInstr i = true)
    (h : instrStep s f i stk = some (s', f', stk', out)) :
    HeapOnly s s' ∧ f' = f ∧ ∀ a ∈ out, ConstA a := by
  have one : ∀ (b : AInstr), ConstA b → ∀ a ∈ [b], ConstA a := fun b hb a ha => by
    rw [List.mem_singleton.mp ha]; exact hb
  have vs_then : ∀ (l : List Val) (j : Instr), isConstInstr j = true →
      ∀ a ∈ vals l ++ [AInstr.plain j], ConstA a := fun l j hj a ha => by
    rcases List.mem_append.mp ha with ha | ha
    · exact constA_vals l a ha
    · rw [List.mem_singleton.mp ha]; exact hj
  have rep_then : ∀ (n : Nat) (v : Val) (j : Instr), isConstInstr j = true →
      ∀ a ∈ vals (List.replicate n v) ++ [AInstr.plain j], ConstA a := fun n v j hj =>
    vs_then _ j hj
  cases i <;> simp only [isConstInstr, Bool.false_eq_true] at hi
  case iconst | fconst => simp [instrStep, gcStep] at h
  case refNull =>
    simp only [instrStep, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, one _ trivial⟩
  case refFunc x =>
    simp only [instrStep, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨a, _, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, one _ trivial⟩
  case globalGet x =>
    simp only [instrStep] at h
    split at h
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨g, _, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨rfl, rfl, one _ (constA_val _)⟩
    · contradiction
  case refI31 =>
    simp only [instrStep, gcStep] at h
    split at h <;> try contradiction
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, one _ trivial⟩
  case externConvertAny | anyConvertExtern =>
    simp only [instrStep, gcStep] at h
    split at h <;> try contradiction
    all_goals
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨rfl, rfl, one _ trivial⟩
  case structNew x =>
    simp only [instrStep, gcStep] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    simp only [Bool.cond_eq_ite] at h
    split at h <;> try contradiction
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨fvs, _, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, one _ trivial⟩
  case arrayNewFixed x n =>
    simp only [instrStep, gcStep] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    simp only [Bool.cond_eq_ite] at h
    split at h <;> try contradiction
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨fvs, _, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, one _ trivial⟩
  case structNewDefault x =>
    simp only [instrStep, gcStep] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨vs, _, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, vs_then _ _ rfl⟩
  case arrayNew x =>
    simp only [instrStep, gcStep] at h
    split at h <;> try contradiction
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rep_then _ _ _ rfl⟩
  case arrayNewDefault x =>
    simp only [instrStep, gcStep] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨v, _, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rep_then _ _ _ rfl⟩

theorem atInstr_const {s s' : Store} {f f' : Frame} {vs : List Val} {i : Instr}
    {rest es' : List AInstr} (hi : isConstInstr i = true)
    (hc : ∀ a ∈ rest, ConstA a) (h : atInstr s f vs (.plain i) rest = .step s' f' es') :
    HeapOnly s s' ∧ f' = f ∧ ∀ a ∈ es', ConstA a := by
  have hrest : ∀ (out : List AInstr) (stk : List Val), (∀ a ∈ out, ConstA a) →
      ∀ a ∈ vals stk.reverse ++ out ++ rest, ConstA a := by
    intro out stk ho a ha
    simp only [List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · exact constA_vals _ _ ha
    · exact ho a ha
    · exact hc a ha
  have hplain : atInstr s f vs (.plain i) rest = match instrStep s f i vs with
      | some (s', f', stk, out) => .step s' f' (vals stk.reverse ++ out ++ rest)
      | none => .stuck := by
    cases i <;> simp only [isConstInstr, Bool.false_eq_true] at hi <;> rfl
  rw [hplain] at h
  cases hs : instrStep s f i vs with
  | none => simp only [hs, reduceCtorEq] at h
  | some r =>
    obtain ⟨s₁, f₁, stk, out⟩ := r
    simp only [hs, Out.step.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨h₁, h₂, h₃⟩ := instrStep_const hi hs
    exact ⟨h₁, h₂, hrest out stk h₃⟩

theorem seq_const {s s' : Store} {f f' : Frame} {vs : List Val} {es es' : List AInstr}
    (hc : ∀ a ∈ es, ConstA a) (h : seq s f vs es = .step s' f' es') :
    HeapOnly s s' ∧ f' = f ∧ ∀ a ∈ es', ConstA a := by
  induction es generalizing vs with
  | nil => simp only [seq, reduceCtorEq] at h
  | cons e es ih =>
    have he := hc e (by simp)
    have hrest : ∀ a ∈ es, ConstA a := fun a ha => hc a (by simp [ha])
    cases hv : toVal e with
    | some v =>
      simp only [seq, hv] at h
      exact ih hrest h
    | none =>
      simp only [seq, hv] at h
      cases e with
      | plain i => exact atInstr_const he hrest h
      | refFuncAddr a => simp only [toVal, reduceCtorEq] at hv
      | refExternAddr a => simp only [toVal, reduceCtorEq] at hv
      | refAnyAddr a => simp only [toVal, reduceCtorEq] at hv
      | refNullAddr => simp only [toVal, reduceCtorEq] at hv
      | refExnAddr a => simp only [toVal, reduceCtorEq] at hv
      | _ => exact he.elim

theorem seqTraps_const : ∀ {es : List AInstr}, (∀ a ∈ es, ConstA a) → seqTraps es = false
  | [], _ => rfl
  | e :: es, hc => by
    have he := hc e (by simp)
    cases hv : toVal e with
    | some v =>
      simp only [seqTraps, hv]
      exact seqTraps_const fun a ha => hc a (by simp [ha])
    | none =>
      simp only [seqTraps, hv]
      cases e with
      | plain i => rfl
      | _ => first | exact he.elim | simp [toVal] at hv

theorem seqThrow_const : ∀ {vs : List Val} {es : List AInstr}, (∀ a ∈ es, ConstA a) →
    seqThrow vs es = none
  | _, [], _ => rfl
  | vs, e :: es, hc => by
    have he := hc e (by simp)
    cases hv : toVal e with
    | some v =>
      simp only [seqThrow, hv]
      exact seqThrow_const fun a ha => hc a (by simp [ha])
    | none =>
      simp only [seqThrow, hv]
      cases e with
      | plain i =>
        simp only [ConstA] at he
        cases i <;> simp only [isConstInstr, Bool.false_eq_true] at he <;> rfl
      | _ => first | exact he.elim | simp [toVal] at hv

/-- A `runDet` run of constant code changes the heap alone and keeps the frame. -/
theorem runDet_const {fuel : Nat} {c c' : Config} (hc : ∀ a ∈ c.instrs, ConstA a)
    (h : runDet fuel c = some c') : HeapOnly c.store c'.store ∧ c'.frame = c.frame := by
  induction fuel generalizing c with
  | zero => simp only [runDet, reduceCtorEq] at h
  | succ n ih =>
    simp only [runDet, seqTraps_const hc, Bool.cond_false, seqThrow_const hc] at h
    cases hu : uniqueStep false c <;>
      simp only [hu, Bool.cond_false, Bool.cond_true, reduceCtorEq] at h
    split at h
    · rename_i s f es hs
      obtain ⟨h₁, h₂, h₃⟩ := seq_const hc hs
      obtain ⟨ih₁, ih₂⟩ := ih (c := ⟨s, f, es⟩) h₃ h
      exact ⟨heapOnly_trans h₁ ih₁, ih₂.trans h₂⟩
    · cases h
      exact ⟨rfl, rfl⟩
    · contradiction

theorem evalExpr_store {fuel : Nat} {s s₁ : Store} {inst : ModuleInst} {e : Expr} {v : Val}
    (h : evalExpr fuel s inst e = some (s₁, v)) : HeapOnly s s₁ := by
  cases he : e.all isConstInstr <;>
    simp only [evalExpr, he, Bool.not_true, Bool.not_false, Bool.cond_false, Bool.cond_true,
      reduceCtorEq] at h
  cases hr : runDet fuel ⟨s, ⟨[], inst⟩, e.map .plain⟩ <;> simp only [hr, reduceCtorEq] at h
  rename_i c
  have hc : ∀ a ∈ (⟨s, ⟨[], inst⟩, e.map .plain⟩ : Config).instrs, ConstA a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    exact List.all_eq_true.mp he i hi
  obtain ⟨h₁, -⟩ := runDet_const hc hr
  split at h
  · rename_i a ha
    cases hv : toVal a with
    | none => simp only [hv, Option.map_none, reduceCtorEq] at h
    | some v' =>
      simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact h₁
  · contradiction

theorem evalGlobals_mems {fuel : Nat} {dts : List DefType} :
    ∀ {s : Store} {inst : ModuleInst} {gs : List Global} {s' : Store} {inst' : ModuleInst}
      {vs : List Val}, evalGlobals fuel dts s inst gs = some (s', inst', vs) → s'.mems = s.mems
  | s, inst, [], s', inst', vs, h => by
    simp only [evalGlobals, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1]
  | s, inst, g :: gs, s', inst', vs, h => by
    simp only [evalGlobals, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨⟨s₁, v⟩, h₁, ⟨s₂, inst₂, vs₂⟩, h₂, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rw [evalGlobals_mems h₂, evalExpr_store h₁]

theorem evalRefs_mems {fuel : Nat} {inst : ModuleInst} :
    ∀ {s : Store} {es : List Expr} {s' : Store} {rs : List Ref},
      evalRefs fuel inst s es = some (s', rs) → s'.mems = s.mems
  | s, [], s', rs, h => by
    simp only [evalRefs, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1]
  | s, e :: es, s', rs, h => by
    simp only [evalRefs, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨⟨s₁, v⟩, h₁, r, -, ⟨s₂, rs₂⟩, h₂, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [evalRefs_mems h₂, evalExpr_store h₁]

theorem evalRefss_mems {fuel : Nat} {inst : ModuleInst} :
    ∀ {s : Store} {ess : List (List Expr)} {s' : Store} {rss : List (List Ref)},
      evalRefss fuel inst s ess = some (s', rss) → s'.mems = s.mems
  | s, [], s', rss, h => by
    simp only [evalRefss, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1]
  | s, es :: ess, s', rss, h => by
    simp only [evalRefss, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨⟨s₁, rs⟩, h₁, ⟨s₂, rss₂⟩, h₂, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [evalRefss_mems h₂, evalRefs_mems h₁]

/-- The prepared store keeps the memories (constant expressions touch none). -/
theorem prepareVals_mems {fuel : Nat} {s s₃ : Store} {m : Module} {imports : List ExternVal}
    {gvals : List Val} {trefs : List Ref} {erefs : List (List Ref)}
    (h : prepareVals fuel s m imports = some (s₃, gvals, trefs, erefs)) : s₃.mems = s.mems := by
  obtain ⟨s₁, inst₁, s₂, h₁, h₂, h₃, -⟩ := prepareVals_some h
  rw [evalRefss_mems h₃, evalRefs_mems h₂, evalGlobals_mems h₁]

/-! ## The spec's steps of constant code -/

theorem constA_one {a : AInstr} (h : ConstA a) : ∀ x ∈ [a], ConstA x := by
  intro x hx
  rw [List.mem_singleton.mp hx]
  exact h

theorem constA_append {xs ys : List AInstr} (hx : ∀ a ∈ xs, ConstA a)
    (hy : ∀ a ∈ ys, ConstA a) : ∀ a ∈ xs ++ ys, ConstA a := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact hx a ha
  · exact hy a ha

/-- A trap in an evaluation context is no constant code. -/
theorem fill_trap_notConst : ∀ (E : EvalCtx), ¬ ∀ a ∈ E.fill [.trap], ConstA a
  | .hole, h => h .trap (by simp [EvalCtx.fill])
  | .seq vs inner rest, h => fill_trap_notConst inner fun a ha =>
    h a (by simp only [EvalCtx.fill, List.mem_append]; exact .inl (.inr ha))
  | .label n cont inner, h => h (.label n cont (inner.fill [.trap])) (by simp [EvalCtx.fill])
  | .handler n cs inner, h => h (.handler n cs (inner.fill [.trap])) (by simp [EvalCtx.fill])

/-- The store `s` with function instances `P` after its own (the module's functions at the
addresses preparation reserves). -/
abbrev withFuncs (s : Store) (P : List FuncInst) : Store := { s with funcs := s.funcs ++ P }

/-- A spec step of constant code: the reduct is constant code, the frame and every store part but
the heap stay, and the same step runs under any host with any function instances after the
store's own (constant instructions call no host and read no function instance). -/
theorem const_step {H : HostSem} {fits : Bool} {c d : Config} (h : StepP H fits c d)
    (hc : ∀ a ∈ c.instrs, ConstA a) (H' : HostSem) (P : List FuncInst) :
    HeapOnly c.store d.store ∧ d.frame = c.frame ∧ (∀ a ∈ d.instrs, ConstA a) ∧
      StepP H' fits ⟨withFuncs c.store P, c.frame, c.instrs⟩
        ⟨withFuncs d.store P, d.frame, d.instrs⟩ := by
  induction h
  all_goals
    try (exfalso; simp only [List.forall_mem_append, List.forall_mem_cons, ConstA, isConstInstr,
      true_and, and_false, false_and, Bool.false_eq_true, throwing] at hc; done)
  case seq vs rest _ ih =>
    simp only [List.forall_mem_append] at hc
    obtain ⟨⟨hv, hes⟩, hrest⟩ := hc
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih hes
    refine ⟨h₁, h₂, ?_, .seq h₄⟩
    simp only [List.forall_mem_append]
    exact ⟨⟨hv, h₃⟩, hrest⟩
  case trap E _ => exact absurd hc (fill_trap_notConst E)
  case num hr =>
    simp only [List.forall_mem_append, List.forall_mem_cons] at hc
    have h := hc.2.1
    simp only [ConstA, numResults_notConst hr, Bool.false_eq_true] at h
  case refNull => exact ⟨rfl, rfl, by simp [ConstA], .refNull⟩
  case refFunc ha => exact ⟨rfl, rfl, by simp [ConstA], .refFunc ha⟩
  case globalGet ha hg =>
    exact ⟨rfl, rfl, constA_one (constA_val _), .globalGet ha hg⟩
  case structNew hx hc' hp => exact ⟨rfl, rfl, by simp [ConstA], .structNew hx hc' hp⟩
  case structNewDefault hx hc' hd =>
    refine ⟨rfl, rfl, ?_, .structNewDefault hx hc' hd⟩
    exact constA_append (constA_vals _) (constA_one rfl)
  case arrayNew =>
    refine ⟨rfl, rfl, ?_, .arrayNew⟩
    exact constA_append (constA_vals _) (constA_one rfl)
  case arrayNewDefault hx hc' hd =>
    refine ⟨rfl, rfl, ?_, .arrayNewDefault hx hc' hd⟩
    exact constA_append (constA_vals _) (constA_one rfl)
  case arrayNewFixed hx hc' hlen hm =>
    exact ⟨rfl, rfl, by simp [ConstA], .arrayNewFixed hx hc' hlen hm⟩
  case refI31 => exact ⟨rfl, rfl, by simp [ConstA], .refI31⟩
  case externConvertAnyNull => exact ⟨rfl, rfl, by simp [ConstA], .externConvertAnyNull⟩
  case externConvertAny => exact ⟨rfl, rfl, by simp [ConstA], .externConvertAny⟩
  case anyConvertExternNull => exact ⟨rfl, rfl, by simp [ConstA], .anyConvertExternNull⟩
  case anyConvertExtern => exact ⟨rfl, rfl, by simp [ConstA], .anyConvertExtern⟩

/-- Steps of constant code: constant code throughout, the frame and every store part but the heap
kept, and the same run under any host with function instances after the store's own. -/
theorem const_steps {H : HostSem} {c d : Config} (h : Steps H c d)
    (hc : ∀ a ∈ c.instrs, ConstA a) (H' : HostSem) (P : List FuncInst) :
    HeapOnly c.store d.store ∧ d.frame = c.frame ∧ (∀ a ∈ d.instrs, ConstA a) ∧
      Steps H' ⟨withFuncs c.store P, c.frame, c.instrs⟩
        ⟨withFuncs d.store P, d.frame, d.instrs⟩ := by
  induction h with
  | refl => exact ⟨rfl, rfl, hc, .refl⟩
  | tail _ hs ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih
    obtain ⟨g₁, g₂, g₃, g₄⟩ := const_step hs h₃ H' P
    exact ⟨heapOnly_trans h₁ g₁, g₂.trans h₂, g₃, h₄.tail g₄⟩

/-- An initializer of constant instructions: its evaluation changes the heap alone and runs the
same under any host with function instances after the store's own. -/
theorem evalExpr_const {s s' : Store} {inst : ModuleInst} {e : Expr} {v : Val}
    (he : ∀ i ∈ e, isConstInstr i = true) (h : EvalExpr s inst e s' v) (H' : HostSem)
    (P : List FuncInst) :
    HeapOnly s s' ∧ Steps H' ⟨withFuncs s P, ⟨[], inst⟩, e.map .plain⟩
      ⟨withFuncs s' P, ⟨[], inst⟩, [v.instr]⟩ := by
  have hc : ∀ a ∈ (⟨s, ⟨[], inst⟩, e.map .plain⟩ : Config).instrs, ConstA a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    exact he i hi
  obtain ⟨h₁, -, -, h₄⟩ := const_steps h hc H' P
  exact ⟨h₁, h₄⟩

end FVA.Wasm.Exec.Ref
