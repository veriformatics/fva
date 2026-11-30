import FVA.Impl.Exec.Process

/-!
# Composing machine runs (proof tooling)

`sysRun` segments proved apart (each a kernel-checked equation between printed states, as
`fva checkpoint` writes them) compose into one run: a segment that spends all its fuel continues
as the longer run (`sysRun_add`), and `sysRun_join` chains two equations over states given as
terms, so composing never unfolds a concrete run. The initialization run of `instantiateU`
(`MState.runU false`) composes the same way (`runU_join`, `runU_stop`), and
`instantiateU_of_run` assembles an instantiation from its parts, so a large module's launch is
checked in segments too.
-/

namespace FVA.Wasm.Exec.Machine

variable {St : Type} {exited : St → Option Nat}
  {X : St → Nat → MStore → List Val → Option (St × MStore × MHostOut)}

/-- One `sysRun` transition: `none` where `sysRun` stops. -/
def sysNext (exited : St → Option Nat)
    (X : St → Nat → MStore → List Val → Option (St × MStore × MHostOut)) :
    St × MState → Option (St × MState)
  | (σ, m) => match exited σ with
    | some _ => none
    | none => match m.hostCall with
      | some (id, k, rest) => match X σ id m.store (m.stack.take k).reverse with
        | some (τ, ms, r) => some (τ, m.hostResume ms r.out rest k)
        | none => none
      | none => bif m.uniq true || m.admin then m.step.map (σ, ·) else none

theorem sysRun_succ (n : Nat) (s : St × MState) :
    sysRun exited X (n + 1) s = match sysNext exited X s with
      | some s' => sysRun exited X n s'
      | none => (s.1, s.2, false) := by
  obtain ⟨σ, m⟩ := s
  simp only [sysRun, sysNext]
  cases exited σ with
  | some _ => rfl
  | none =>
    simp only
    cases hh : m.hostCall with
    | some p =>
      obtain ⟨id, k, rest⟩ := p
      simp only
      cases X σ id m.store (m.stack.take k).reverse with
      | some r => obtain ⟨τ, ms, r⟩ := r; rfl
      | none => rfl
    | none =>
      simp only
      cases m.uniq true || m.admin
      · rfl
      · simp only [Bool.cond_true]
        cases m.step <;> rfl

/-- Runs compose: a run that spends all its fuel continues as the longer run. -/
theorem sysRun_add : ∀ (a b : Nat) {s : St × MState} {σ : St} {m : MState},
    sysRun exited X a s = (σ, m, true) → sysRun exited X (a + b) s = sysRun exited X b (σ, m)
  | 0, b, s, σ, m, h => by
    obtain ⟨σ₀, m₀⟩ := s
    simp only [sysRun, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, -⟩ := h
    simp
  | a + 1, b, s, σ, m, h => by
    rw [sysRun_succ] at h
    rw [show a + 1 + b = (a + b) + 1 by omega, sysRun_succ]
    cases hn : sysNext exited X s with
    | none => simp [hn] at h
    | some s' =>
      simp only [hn] at h ⊢
      exact sysRun_add a b h

/-- Two run equations over states given as terms chain into one: the first spends all its fuel
`a`, the second ends where it ends (`r`). -/
theorem sysRun_join {a b c : Nat} (s t u : St × MState) {r : Bool} (e : a + b = c)
    (h : sysRun exited X a s = (t.1, t.2, true)) (k : sysRun exited X b t = (u.1, u.2, r)) :
    sysRun exited X c s = (u.1, u.2, r) := by
  subst e
  exact (sysRun_add a b h).trans k

/-- Initialization runs compose: a run that spends all its fuel continues as the longer one. -/
theorem runU_add (fits : Bool) : ∀ (a b : Nat) {s t : MState},
    MState.runU fits a s = (t, true) → MState.runU fits (a + b) s = MState.runU fits b t
  | 0, b, s, t, h => by
    simp only [MState.runU, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp
  | a + 1, b, s, t, h => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [MState.runU] at h ⊢
    cases hu : (s.uniq fits || s.admin) <;> simp only [hu, Bool.cond_false, Bool.cond_true] at h ⊢
    · simp at h
    · cases hs : s.step with
      | none => simp [hs] at h
      | some s' =>
        simp only [hs] at h ⊢
        exact runU_add fits a b h

/-- A run that stopped before its fuel ran out stops the same with more fuel. -/
theorem runU_stop (fits : Bool) : ∀ (a b : Nat) {s t : MState},
    MState.runU fits a s = (t, false) → MState.runU fits (a + b) s = (t, false)
  | 0, b, s, t, h => by simp [MState.runU] at h
  | a + 1, b, s, t, h => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [MState.runU] at h ⊢
    cases hu : (s.uniq fits || s.admin) <;> simp only [hu, Bool.cond_false, Bool.cond_true] at h ⊢
    · exact h
    · cases hs : s.step with
      | none => simpa [hs] using h
      | some s' =>
        simp only [hs] at h ⊢
        exact runU_stop fits a b h

/-- Two initialization-run equations over states given as terms chain into one. -/
theorem runU_join (fits : Bool) {a b c : Nat} (s t u : MState) {r : Bool} (e : a + b = c)
    (h : MState.runU fits a s = (t, true)) (k : MState.runU fits b t = (u, r)) :
    MState.runU fits c s = (u, r) := by
  subst e
  exact (runU_add fits a b h).trans k

/-- `instantiateU` from its parts: the preparation + allocation, the initialization run stopping
in a state that returned nothing. -/
theorem instantiateU_of_run {fuel : Nat} {s : MStore} {m : Module} {imports : List ExternVal}
    {s₁ : MStore} {inst : ModuleInst} {mf : MState}
    (hal : (Ref.prepareVals fuel s.abs m imports).map
      (fun p => s.alloc p.1 m imports p.2.1 p.2.2.1 p.2.2.2) = some (s₁, inst))
    (hr : MState.runU false fuel
      { store := s₁, frame := ⟨[], inst⟩, stack := [], code := (initCode m).map .plain,
        ctl := [] } = (mf, false))
    (he : mf.ending = .returned []) :
    instantiateU fuel s m imports = some (mf.store, mf.frame.inst) := by
  cases hp : Ref.prepareVals fuel s.abs m imports with
  | none => simp [hp] at hal
  | some p =>
    obtain ⟨s₃, g, t, e⟩ := p
    simp only [hp, Option.map_some, Option.some.injEq] at hal
    simp [instantiateU, hp, hal, hr, he]

end FVA.Wasm.Exec.Machine
