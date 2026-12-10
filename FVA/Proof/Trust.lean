import FVA.Trust.Verdict
import FvaRecheck.Proof.Policy
import FvaRecheck.Proof.Bridge

/-!
# The verdict function decides the verdict spec

One emptiness lemma per rule, then `issues_nil_iff` (no issue ⇔ `Pass`) and `verdict_pass_iff`;
`Legacy` relates the replay + checker rules to their pre-U38 form.
-/

namespace FVA.Trust

theorem Link.ok_iff (l : Link) : l.ok = true ↔
    l.present = true ∧ l.bytesMatch = true ∧ l.lenMatch = true ∧
      (l.kind = .wasm → l.decodeEq = true) ∧ l.regenerates = true := by
  cases h : l.kind <;> simp [Link.ok, Bool.and_eq_true, and_assoc, h]

theorem ruleBuild_nil (r : Report) : ruleBuild r = [] ↔ r.built = true := by
  unfold ruleBuild; split <;> simp_all

theorem ruleClaims_nil (r : Report) : ruleClaims r = [] ↔ r.claims ≠ [] := by
  unfold ruleClaims; split <;> simp_all [List.isEmpty_iff]

theorem ruleUnproven_nil (r : Report) : ruleUnproven r = [] ↔ ∀ c ∈ r.claims, c.proofs ≠ [] := by
  simp only [ruleUnproven, List.flatMap_eq_nil_iff]
  refine forall₂_congr fun c _ => ?_
  split <;> simp_all [List.isEmpty_iff]

theorem ruleAxiom_nil (r : Report) : ruleAxiom r = [] ↔
    ∀ c ∈ r.claims, ∀ p ∈ c.proofs ++ c.witnesses, ∀ a ∈ p.axioms, a ∈ standardAxioms := by
  simp only [ruleAxiom, List.flatMap_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff,
    Bool.not_eq_true', List.contains_iff_mem, Bool.not_eq_false]

theorem ruleVacuous_nil (r : Report) : ruleVacuous r = [] ↔ ∀ c ∈ r.claims, c.subjects ≠ [] := by
  simp only [ruleVacuous, List.flatMap_eq_nil_iff]
  refine forall₂_congr fun c _ => ?_
  split <;> simp_all [List.isEmpty_iff]

theorem ruleLayout_nil (r : Report) :
    ruleLayout r = [] ↔ ∀ c ∈ r.claims, c.provenInSpec = false := by
  simp only [ruleLayout, List.flatMap_eq_nil_iff]
  refine forall₂_congr fun c _ => ?_
  split <;> simp_all

theorem ruleUnwitnessed_nil (r : Report) : ruleUnwitnessed r = [] ↔ ∀ c ∈ r.claims,
    c.domain = .notRequired ∨ ((∃ s, c.domain = .required s) ∧ c.witnesses ≠ []) := by
  simp only [ruleUnwitnessed, List.flatMap_eq_nil_iff]
  refine forall₂_congr fun c _ => ?_
  cases c.domain <;> simp [List.isEmpty_iff]

theorem ruleOverride_nil (r : Report) : ruleOverride r = [] ↔ r.flags = [] := by
  simp [ruleOverride]

theorem ruleSyntax_nil (r : Report) : ruleSyntax r = [] ↔
    (∀ m ∈ r.reviewModules, m.syntaxExts = [] ∧ m.commands = []) ∧ r.subjectSyntax = [] := by
  simp only [ruleSyntax, List.append_eq_nil_iff, List.flatMap_eq_nil_iff, List.map_eq_nil_iff]
  refine and_congr (forall₂_congr fun m _ => ?_) ?_
  · refine and_congr ?_ Iff.rfl
    split <;> simp_all [List.isEmpty_iff]
  · split <;> simp_all [List.isEmpty_iff]

theorem ruleSubject_nil (r : Report) : ruleSubject r = [] ↔ r.subjectMeaning = [] := by
  simp [ruleSubject]

theorem rulePrelude_nil (r : Report) : rulePrelude r = [] ↔ r.prelude = [] := by
  simp [rulePrelude]

theorem ruleOlean_nil (r : Report) : ruleOlean r = [] ↔ r.tampered = [] := by
  simp [ruleOlean]

theorem ruleLink_nil (r : Report) : ruleLink r = [] ↔ (r.needsLink = true → r.links ≠ []) ∧
    ∀ l ∈ r.links, l.present = true ∧ l.bytesMatch = true ∧ l.lenMatch = true ∧
      (l.kind = .wasm → l.decodeEq = true) ∧ l.regenerates = true := by
  simp only [ruleLink, List.append_eq_nil_iff, List.flatMap_eq_nil_iff]
  refine and_congr ?_ (forall₂_congr fun l _ => ?_)
  · split <;> simp_all [List.isEmpty_iff]
  · rw [← Link.ok_iff]; split <;> simp_all

theorem replayRuns_nil (r : Report) :
    replayRuns r = [] ↔ FvaRecheck.complete r.selected r.replay = true := by
  simp only [replayRuns, FvaRecheck.complete, List.append_eq_nil_iff, List.flatMap_eq_nil_iff,
    Bool.and_eq_true, List.all_eq_true, and_assoc]
  refine and_congr ?_ (and_congr ?_ (and_congr (forall₂_congr fun k _ => ?_)
    (forall₂_congr fun x _ => ?_)))
  · split <;> simp_all
  · split <;> simp_all
  · by_cases h1 : (r.replay.map (·.kernel)).count k = 1 <;>
      by_cases h0 : (r.replay.map (·.kernel)).count k = 0 <;> simp_all
  · split <;> simp_all

theorem ruleReplay_nil (r : Report) :
    ruleReplay r = [] ↔ r.exportOk = true ∧ FvaRecheck.Pass .fva r.selected r.replay := by
  rw [← FvaRecheck.Policy.eval_iff]
  by_cases he : r.exportOk = true
  · simp only [ruleReplay, he, ite_true, true_and, List.append_eq_nil_iff, replayRuns_nil,
      List.flatMap_eq_nil_iff, FvaRecheck.Policy.eval, FvaRecheck.Policy.fva, Bool.and_eq_true,
      List.all_eq_true, List.all_nil, Option.map_some, Option.getD_some, and_true, and_assoc]
    refine and_congr Iff.rfl (and_congr (forall₂_congr fun k _ => ?_) ?_)
    · split <;> simp_all
    · split <;> simp_all
  · simp [ruleReplay, he]

theorem pairIssues_nil (r : Report) :
    pairIssues r = [] ↔ FvaRecheck.oncePerPair r.selected r.canarySet r.canaries = true := by
  rw [FvaRecheck.oncePerPair_iff]
  simp only [pairIssues, List.flatMap_eq_nil_iff, List.append_eq_nil_iff]
  refine forall₂_congr fun k _ => ?_
  constructor
  · rintro ⟨h1, h2⟩ n hn
    have hz : pairCount r k n ≠ 0 := by
      intro h0
      have hm : n ∈ unrun r k := by simp [unrun, List.mem_filter, hn, h0]
      split at h1
      · rename_i he
        simp only [List.isEmpty_iff] at he
        simp [he] at hm
      · simp at h1
    have hg : ¬ 1 < pairCount r k n := by
      intro hlt
      have := (List.filterMap_eq_nil_iff.1 h2) n hn
      simp [hlt] at this
    show pairCount r k n = 1
    omega
  · intro h
    have hu : unrun r k = [] := by
      simp only [unrun, List.filter_eq_nil_iff]
      intro n hn
      simp [show pairCount r k n = 1 from h n hn]
    refine ⟨by simp [hu], ?_⟩
    rw [List.filterMap_eq_nil_iff]
    intro n hn
    simp [show pairCount r k n = 1 from h n hn]

theorem ruleChecker_nil (r : Report) :
    ruleChecker r = [] ↔ FvaRecheck.Covered r.selected r.canarySet r.known r.canaries := by
  rw [← FvaRecheck.covered_iff]
  simp only [ruleChecker, FvaRecheck.covered, List.append_eq_nil_iff, Bool.and_eq_true, and_assoc,
    pairIssues_nil, List.flatMap_eq_nil_iff, List.all_eq_true]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr Iff.rfl
    (and_congr (forall₂_congr fun c _ => ?_) (and_congr (forall₂_congr fun c _ => ?_)
      (forall₂_congr fun c _ => ?_)))))))
  all_goals split <;> simp_all

theorem ruleSources_nil (r : Report) :
    ruleSources r = [] ↔ ∀ m ∈ r.reviewModules, m.found = true := by
  simp only [ruleSources, List.flatMap_eq_nil_iff]
  refine forall₂_congr fun m _ => ?_
  split <;> simp_all

theorem ruleBudget_nil (r : Report) :
    ruleBudget r = [] ↔ ∀ b, r.budget = some b → r.surfaceLines ≤ b := by
  unfold ruleBudget
  split
  · rename_i b hb
    simp only [hb, Option.some.injEq, forall_eq']
    split <;> simp_all
  · rename_i hb
    simp [hb]

theorem ruleSurface_nil (r : Report) : ruleSurface r = [] ↔
    (∀ m ∈ r.reviewModules, m.found = true) ∧ ∀ b, r.budget = some b → r.surfaceLines ≤ b := by
  rw [ruleSurface, List.append_eq_nil_iff, ruleSources_nil, ruleBudget_nil]

theorem issues_nil_iff (r : Report) : issues r = [] ↔ Pass r := by
  simp only [issues, List.flatten_eq_nil_iff, List.forall_mem_cons, List.mem_nil_iff,
    false_implies, implies_true, and_true, ruleBuild_nil, ruleClaims_nil, ruleUnproven_nil,
    ruleAxiom_nil, ruleVacuous_nil, ruleLayout_nil, ruleUnwitnessed_nil, ruleOverride_nil,
    ruleSyntax_nil, ruleSubject_nil, rulePrelude_nil, ruleOlean_nil, ruleLink_nil, ruleReplay_nil,
    ruleChecker_nil, ruleSurface_nil]
  constructor
  · rintro ⟨hb, hc, hu, ha, hv, hl, hw, hf, hs, hj, hp, ho, hk, hr, hch, hsu⟩
    exact ⟨hb, hc, hu, ha, hv, hl, hw, hf, hs, hj, hp, ho, hk, hr, hch, hsu⟩
  · rintro ⟨hb, hc, hu, ha, hv, hl, hw, hf, hs, hj, hp, ho, hk, hr, hch, hsu⟩
    exact ⟨hb, hc, hu, ha, hv, hl, hw, hf, hs, hj, hp, ho, hk, hr, hch, hsu⟩

theorem verdict_pass_iff (r : Report) : verdict r = .pass ↔ Pass r := by
  rw [← issues_nil_iff]
  unfold verdict
  cases issues r <;> simp

/-! ## Bridges to the pre-U38 rules (contract U38 C11)

78ac9174's replay + checker rules, transcribed: an old status carries no decline detail, and an old
canary run carries a `knownAccept` flag, which the shared re-check reads from `Report.known`. -/

namespace Legacy

/-- 78ac9174 `Status`. -/
inductive Status where
  | accept | reject | decline | crash | timeout

/-- 78ac9174 `KernelRun`. -/
structure KernelRun where
  /-- The kernel's report name. -/
  kernel : String
  /-- Its implementation lineage. -/
  lineage : String
  /-- Its replay status. -/
  status : Status

/-- 78ac9174 `CanaryRun`. -/
structure CanaryRun where
  /-- The kernel's report name. -/
  kernel : String
  /-- The canary's pinned name. -/
  canary : String
  /-- The kernel's status on it. -/
  status : Status
  /-- A documented acceptance of this pair (`trust/canaries/known.tsv`). -/
  knownAccept : Bool

/-- 78ac9174 `Status.Bad`. -/
def Status.Bad (s : Status) : Prop := s = .reject ∨ s = .crash ∨ s = .timeout

/-- 78ac9174 `Pass.replay`. -/
def Replay (exportOk : Bool) (replay : List KernelRun) : Prop :=
  exportOk = true ∧ (∀ k ∈ replay, ¬ k.status.Bad) ∧
    ∃ k ∈ replay, k.status = .accept ∧ k.lineage ≠ "lean"

/-- 78ac9174 `Pass.checker`. -/
def Checker (canarySet : List String) (replay : List KernelRun) (canaries : List CanaryRun) :
    Prop :=
  canarySet ≠ [] ∧
    (∀ k ∈ replay, ∀ n ∈ canarySet,
      ∃ c ∈ canaries, c.kernel = k.kernel ∧ c.canary = n ∧ c.status ≠ .timeout) ∧
    ∀ c ∈ canaries, c.status = .accept →
      c.knownAccept = true ∧ ∃ d ∈ canaries, d.canary = c.canary ∧ d.status = .reject

/-- A status without its decline detail. -/
def ofStatus : FvaRecheck.Status → Status
  | .accept => .accept
  | .reject => .reject
  | .decline _ => .decline
  | .crash => .crash
  | .timeout => .timeout

/-- A replay run in the old form. -/
def ofRun (k : FvaRecheck.Run) : KernelRun :=
  { kernel := k.kernel, lineage := k.lineage, status := ofStatus k.status }

/-- A canary run in the old form, its `knownAccept` read from the known table. -/
def ofCanary (known : List (String × String)) (c : FvaRecheck.CanaryRun) : CanaryRun :=
  { kernel := c.kernel, canary := c.canary, status := ofStatus c.status,
    knownAccept := decide ((c.kernel, c.canary) ∈ known) }

/-- What fva's producer guarantees of the canary runs, which the old checker left implicit: a
selection and a pinned set without repeats, one run per (selected kernel, canary) pair, no run
outside them, no timeout. -/
def Produced (selected bad : List String) (runs : List FvaRecheck.CanaryRun) : Prop :=
  selected ≠ [] ∧ selected.Nodup ∧ bad.Nodup ∧
    (∀ k ∈ selected, ∀ n ∈ bad, (runs.filter fun c => c.kernel = k ∧ c.canary = n).length = 1) ∧
    (∀ c ∈ runs, c.kernel ∈ selected ∧ c.canary ∈ bad) ∧
    ∀ c ∈ runs, c.status ≠ .timeout

theorem ofStatus_eq_accept (s : FvaRecheck.Status) : ofStatus s = .accept ↔ s = .accept := by
  cases s <;> simp [ofStatus]

theorem ofStatus_eq_reject (s : FvaRecheck.Status) : ofStatus s = .reject ↔ s = .reject := by
  cases s <;> simp [ofStatus]

theorem ofStatus_eq_timeout (s : FvaRecheck.Status) : ofStatus s = .timeout ↔ s = .timeout := by
  cases s <;> simp [ofStatus]

theorem not_bad_ofStatus (s : FvaRecheck.Status) :
    ¬ (ofStatus s).Bad ↔ s ≠ .reject ∧ s ≠ .crash ∧ s ≠ .timeout := by
  cases s <;> simp [ofStatus, Status.Bad]

/-- The replay rule = the old rule over the runs without their decline detail, plus completeness:
one run per selected kernel and no other (the old rule took the run list as given). -/
theorem replay_iff (r : Report) :
    (r.exportOk = true ∧ FvaRecheck.Pass .fva r.selected r.replay) ↔
      Replay r.exportOk (r.replay.map ofRun) ∧ FvaRecheck.Complete r.selected r.replay := by
  rw [FvaRecheck.Bridge.fva_iff]
  constructor
  · rintro ⟨he, hc, ha, k, hk, hs, hl⟩
    refine ⟨⟨he, fun x hx => ?_, ofRun k, List.mem_map_of_mem hk,
      (ofStatus_eq_accept k.status).2 hs, hl⟩, hc⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact (not_bad_ofStatus y.status).2 (ha y hy)
  · rintro ⟨⟨he, ha, x, hx, hs, hl⟩, hc⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    refine ⟨he, hc, fun y hy => ?_, k, hk, (ofStatus_eq_accept k.status).1 hs, hl⟩
    exact (not_bad_ofStatus y.status).1 (ha (ofRun y) (List.mem_map_of_mem hy))

/-- Coverage implies the old checker over a replay whose kernels are all selected. -/
theorem checker_of_covered {sel bad : List String} {known : List (String × String)}
    {replay : List FvaRecheck.Run} {runs : List FvaRecheck.CanaryRun}
    (hrep : ∀ k ∈ replay, k.kernel ∈ sel) (h : FvaRecheck.Covered sel bad known runs) :
    Checker bad (replay.map ofRun) (runs.map (ofCanary known)) := by
  obtain ⟨-, -, hbad, -, hpair, -, hto, hacc⟩ := h
  refine ⟨hbad, fun x hx n hn => ?_, fun x hx ha => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    have h1 := hpair k.kernel (hrep k hk) n hn
    have h0 : 0 < (runs.filter fun c => c.kernel = k.kernel ∧ c.canary = n).length := by omega
    obtain ⟨c, hc⟩ := List.exists_mem_of_length_pos h0
    obtain ⟨hcm, hkn⟩ := List.mem_filter.1 hc
    have hkn' : c.kernel = k.kernel ∧ c.canary = n := of_decide_eq_true hkn
    exact ⟨ofCanary known c, List.mem_map_of_mem hcm, hkn'.1, hkn'.2,
      fun ht => hto c hcm ((ofStatus_eq_timeout c.status).1 ht)⟩
  · obtain ⟨c, hcm, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hk, d, hd, hdc, hds⟩ := hacc c hcm ((ofStatus_eq_accept c.status).1 ha)
    exact ⟨decide_eq_true hk, ofCanary known d, List.mem_map_of_mem hd, hdc,
      (ofStatus_eq_reject d.status).2 hds⟩

/-- Conversely, the old checker + the producer's guarantees give coverage. -/
theorem covered_of_checker {sel bad : List String} {known : List (String × String)}
    {replay : List FvaRecheck.Run} {runs : List FvaRecheck.CanaryRun}
    (hp : Produced sel bad runs) (h : Checker bad (replay.map ofRun) (runs.map (ofCanary known))) :
    FvaRecheck.Covered sel bad known runs := by
  obtain ⟨hsne, hsnd, hbnd, hpair, hin, hto⟩ := hp
  obtain ⟨hbad, -, hacc⟩ := h
  refine ⟨hsne, hsnd, hbad, hbnd, hpair, hin, hto, fun c hc ha => ?_⟩
  obtain ⟨hk, x, hx, hxc, hxs⟩ :=
    hacc (ofCanary known c) (List.mem_map_of_mem hc) ((ofStatus_eq_accept c.status).2 ha)
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
  have hk' : decide ((c.kernel, c.canary) ∈ known) = true := hk
  exact ⟨of_decide_eq_true hk', d, hd, hxc, (ofStatus_eq_reject d.status).1 hxs⟩

/-- Coverage = the old checker + the producer's guarantees, over a replay whose kernels are all
selected. -/
theorem covered_iff {sel bad : List String} {known : List (String × String)}
    {replay : List FvaRecheck.Run} {runs : List FvaRecheck.CanaryRun}
    (hrep : ∀ k ∈ replay, k.kernel ∈ sel) :
    FvaRecheck.Covered sel bad known runs ↔
      Checker bad (replay.map ofRun) (runs.map (ofCanary known)) ∧ Produced sel bad runs := by
  constructor
  · intro h
    refine ⟨checker_of_covered hrep h, ?_⟩
    obtain ⟨hsne, hsnd, -, hbnd, hpair, hin, hto, -⟩ := h
    exact ⟨hsne, hsnd, hbnd, hpair, hin, hto⟩
  · rintro ⟨h, hp⟩
    exact covered_of_checker hp h

/-- For a report whose replay passes, the checker rule = the old checker over the projected runs +
the producer's guarantees. -/
theorem checker_iff (r : Report)
    (h : r.exportOk = true ∧ FvaRecheck.Pass .fva r.selected r.replay) :
    FvaRecheck.Covered r.selected r.canarySet r.known r.canaries ↔
      Checker r.canarySet (r.replay.map ofRun) (r.canaries.map (ofCanary r.known)) ∧
        Produced r.selected r.canarySet r.canaries :=
  covered_iff h.2.1.2.2.2

end Legacy

end FVA.Trust
