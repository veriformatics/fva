import FVA.Spec.Trust
import FvaRecheck.Policy

/-!
# Trust verdict (verified implementation)

`issues r` lists every violated rule of `FVA.Trust.Pass` with its tag; `verdict r` passes iff
there is none. `FVA.Proof.Trust` proves `verdict r = .pass ↔ Pass r`, so the verdict is exactly
the reviewed spec over the collected facts.
-/

namespace FVA.Trust

/-- One violated rule: its tag and what violates it. -/
structure Issue where
  /-- Rule tag (contract V2). -/
  tag : String
  /-- The violating fact. -/
  detail : String
deriving Repr, Inhabited

/-- The verdict. -/
inductive Verdict where
  | pass | fail
deriving Repr, DecidableEq, Inhabited

/-- Status name for reports. -/
def statusName : Status → String
  | .accept => "accepted"
  | .reject => "rejected"
  | .decline _ => "declined"
  | .crash => "crashed"
  | .timeout => "timed out"

/-- Status word (`--json`, failure bundles). -/
def statusWord : Status → String
  | .accept => "accept"
  | .reject => "reject"
  | .decline _ => "decline"
  | .crash => "crash"
  | .timeout => "timeout"

/-- The failed parts of a link check, for the report. -/
def Link.problems (l : Link) : List String :=
  (if l.present then [] else ["the file is missing or outside the project"]) ++
  (if l.bytesMatch then [] else ["`bytes` is not the file's bytes"]) ++
  (if l.lenMatch then [] else ["`len` is not the file's size"]) ++
  (if l.kind != .wasm || l.decodeEq then [] else ["`decode_eq` is missing or mistyped"]) ++
  (if l.regenerates then [] else ["the module is not its generator's output for the file"])

/-- A link check passes. -/
def Link.ok (l : Link) : Bool :=
  l.present && l.bytesMatch && l.lenMatch && (l.kind != .wasm || l.decodeEq) && l.regenerates

/-! ## One function per rule of `Pass` (contract V2), each listing its violations -/

/-- `[build]`. -/
def ruleBuild (r : Report) : List Issue :=
  if r.built then [] else [⟨"build", "the project does not build"⟩]

/-- No claim at all. -/
def ruleClaims (r : Report) : List Issue :=
  if r.claims.isEmpty then [⟨"claims", "the spec module marks no claim (`@[fva_claim]`)"⟩]
  else []

/-- `[unproven]`. -/
def ruleUnproven (r : Report) : List Issue :=
  r.claims.flatMap fun c =>
    if c.proofs.isEmpty then [⟨"unproven", s!"{c.name} has no proof"⟩] else []

/-- `[axiom]`: proofs and witnesses. -/
def ruleAxiom (r : Report) : List Issue :=
  r.claims.flatMap fun c => (c.proofs ++ c.witnesses).flatMap fun p =>
    (p.axioms.filter (!standardAxioms.contains ·)).map fun a =>
      let role := if c.proofs.any (·.name == p.name) then "proof" else "witness"
      ⟨"axiom", s!"{p.name} ({role} of {c.name}) depends on {a}"⟩

/-- `[vacuous]`. -/
def ruleVacuous (r : Report) : List Issue :=
  r.claims.flatMap fun c =>
    if c.subjects.isEmpty then [⟨"vacuous", s!"{c.name} never mentions a subject"⟩] else []

/-- `[layout]`. -/
def ruleLayout (r : Report) : List Issue :=
  r.claims.flatMap fun c =>
    if c.provenInSpec then [⟨"layout", s!"{c.name} is proven inside the spec module"⟩] else []

/-- `[unwitnessed]`: a claim whose input domain has no witness, then each rejected candidate. -/
def ruleUnwitnessed (r : Report) : List Issue :=
  r.claims.flatMap fun c => match c.domain with
    | .notRequired => []
    | .required s =>
      if c.witnesses.isEmpty then
        [⟨"unwitnessed", s!"{c.name}: input domain without a witness (prove it in a theorem " ++
          s!"marked @[fva_witness {c.name}] typed fva_obligation% {c.name}): {s}" ++
          String.join (c.rejected.map fun x => s!"; rejected {x}")⟩]
      else []
    | .unavailable why => [⟨"unwitnessed", s!"{c.name}: domain unavailable: {why}"⟩]

/-- `[override]`. -/
def ruleOverride (r : Report) : List Issue :=
  r.flags.map fun f => ⟨"override", s!"{f.decl} ({f.module}) is {f.kind}"⟩

/-- `[syntax]`: one issue per module declaring extensions, one per listed command. -/
def ruleSyntax (r : Report) : List Issue :=
  r.reviewModules.flatMap (fun m =>
    (if m.syntaxExts.isEmpty then []
     else [⟨"syntax", s!"{m.module} declares syntax, elaborators or initializers: " ++
       ", ".intercalate m.syntaxExts⟩]) ++
    m.commands.map fun c => ⟨"syntax", s!"{m.module}: {c} (runs code or changes elaboration)"⟩) ++
  if r.subjectSyntax.isEmpty then []
  else [⟨"syntax", "subject modules declare syntax, elaborators or initializers: " ++
    ", ".intercalate r.subjectSyntax⟩]

/-- `[subject]`. -/
def ruleSubject (r : Report) : List Issue :=
  r.subjectMeaning.map fun s => ⟨"subject", s⟩

/-- `[prelude]`. -/
def rulePrelude (r : Report) : List Issue :=
  r.prelude.map fun p => ⟨"prelude", p⟩

/-- `[olean]`. -/
def ruleOlean (r : Report) : List Issue :=
  r.tampered.map fun t => ⟨"olean", t⟩

/-- `[link]`. -/
def ruleLink (r : Report) : List Issue :=
  (if r.needsLink && r.links.isEmpty then [⟨"link", "no generated module in the project"⟩]
   else []) ++
  r.links.flatMap fun l =>
    if l.ok then [] else [⟨"link", s!"{l.file}: {"; ".intercalate l.problems}"⟩]

/-- `[replay]` with an export: the selection itself (empty, a kernel twice), each selected kernel
without exactly one run, each run of a kernel outside the selection (`FvaRecheck.complete`). -/
def replayRuns (r : Report) : List Issue :=
  (if r.selected.isEmpty then [⟨"replay", "no kernel is selected"⟩] else []) ++
  (if decide r.selected.Nodup then [] else [⟨"replay", "a kernel is selected twice"⟩]) ++
  r.selected.flatMap (fun k =>
    let n := (r.replay.map (·.kernel)).count k
    if n == 1 then [] else if n == 0 then [⟨"replay", s!"{k} did not run on the export"⟩]
    else [⟨"replay", s!"{k} ran {n} times on the export"⟩]) ++
  r.replay.flatMap fun x =>
    if r.selected.contains x.kernel then []
    else [⟨"replay", s!"{x.kernel} ran but is not selected"⟩]

/-- `[replay]`: the export failed (its runs are then absent by construction), else the runs
against the selection; each reject, crash or timeout; no accept outside Lean's lineage
(`FvaRecheck.Policy.eval .fva`). -/
def ruleReplay (r : Report) : List Issue :=
  (if r.exportOk then replayRuns r else [⟨"replay", "the export failed"⟩]) ++
  r.replay.flatMap (fun k =>
    if k.status.admissible .allow then []
    else [⟨"replay", s!"{k.kernel} {statusName k.status} the export"⟩]) ++
  if FvaRecheck.acceptedOutside "lean" r.replay then []
  else [⟨"replay", "no kernel outside Lean's own lineage accepted the export"⟩]

/-- Runs of kernel `k` on canary `n`. -/
def pairCount (r : Report) (k n : String) : Nat :=
  (r.canaries.filter fun c => decide (c.kernel = k ∧ c.canary = n)).length

/-- Pinned canaries selected kernel `k` has no run on (a missing or altered file is never run). -/
def unrun (r : Report) (k : String) : List String :=
  r.canarySet.filter fun n => pairCount r k n == 0

/-- `[checker]`, per selected kernel: canaries it has no run on, canaries it ran on twice
(`FvaRecheck.oncePerPair`). -/
def pairIssues (r : Report) : List Issue :=
  r.selected.flatMap fun k =>
    (if (unrun r k).isEmpty then []
     else [⟨"checker", s!"{k} did not decide {(unrun r k).length} pinned canaries " ++
       s!"(first: {(unrun r k).headD ""}; missing file: scripts/fetch-canaries; " ++
       "timeout: --canary-limit)"⟩]) ++
    r.canarySet.filterMap fun n =>
      if 1 < pairCount r k n then some ⟨"checker", s!"{k} ran {pairCount r k n} times on {n}"⟩
      else none

/-- `[checker]` (`FvaRecheck.covered`): the selection (empty, a kernel twice), no canary set or a
canary twice, each (selected kernel, canary) pair without exactly one run, runs outside them, each
timeout (it decides nothing), each accept that is no documented defect a reject catches. -/
def ruleChecker (r : Report) : List Issue :=
  (if r.selected.isEmpty then [⟨"checker", "no kernel is selected"⟩] else []) ++
  (if decide r.selected.Nodup then [] else [⟨"checker", "a kernel is selected twice"⟩]) ++
  (if r.canarySet.isEmpty then [⟨"checker", "no pinned canary set: the kernels are untested"⟩]
   else []) ++
  (if decide r.canarySet.Nodup then [] else [⟨"checker", "the canary set names a canary twice"⟩]) ++
  pairIssues r ++
  r.canaries.flatMap (fun c =>
    if r.selected.contains c.kernel && r.canarySet.contains c.canary then []
    else [⟨"checker", s!"{c.kernel} ran on {c.canary}: no selected kernel on a pinned canary"⟩]) ++
  r.canaries.flatMap (fun c =>
    if c.status != .timeout then []
    else [⟨"checker", s!"{c.kernel} timed out on the canary {c.canary} (--canary-limit)"⟩]) ++
  r.canaries.flatMap fun c =>
    if FvaRecheck.acceptCaught r.known r.canaries c then []
    else [⟨"checker", s!"{c.kernel} accepted the known-false canary {c.canary}"⟩]

/-- `[surface]`: a review module whose source was not read. -/
def ruleSources (r : Report) : List Issue :=
  r.reviewModules.flatMap fun m =>
    if m.found then [] else [⟨"surface", s!"{m.module}: source file not found"⟩]

/-- `[surface]`: the budget. -/
def ruleBudget (r : Report) : List Issue :=
  match r.budget with
  | some b =>
    if r.surfaceLines ≤ b then []
    else [⟨"surface", s!"{r.surfaceLines} code lines to review, budget {b}"⟩]
  | none => []

/-- `[surface]`. -/
def ruleSurface (r : Report) : List Issue := ruleSources r ++ ruleBudget r

/-- Every violated rule, in tag order. -/
def issues (r : Report) : List Issue :=
  [ruleBuild r, ruleClaims r, ruleUnproven r, ruleAxiom r, ruleVacuous r, ruleLayout r,
   ruleUnwitnessed r, ruleOverride r, ruleSyntax r, ruleSubject r, rulePrelude r, ruleOlean r,
   ruleLink r, ruleReplay r, ruleChecker r, ruleSurface r].flatten

/-- PASS iff no rule is violated. -/
def verdict (r : Report) : Verdict := if (issues r).isEmpty then .pass else .fail

end FVA.Trust
