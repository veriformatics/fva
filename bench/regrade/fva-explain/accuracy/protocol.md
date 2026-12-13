# D102 protocol (frozen before the arm's replies are read)

Contract = `.agent/deferred.md` D102: per-verdict precision + recall with intervals for the shipped
model + prompts (`fva explain` requirement mode: `gpt-6-luna`, effort medium, the prompts shipped at the
arm's commit).
Design = scientist-7 (Q1–Q8), MAIN rulings below.

- Unit = one requirement × the package's full claim set; 124 rows in 50 packages
  (`packages.tsv`). Strata, reported apart + as a fixed total: `bench` = D56's 30 archived fva-arm
  specs × their task requirements (75 rows; D56's claim marks + `ports/` where today's FVA API rejects the closure, today's FVA), `subject` = FVA's own
  subject specs × the same task requirements (9), `plant` = requirement files written for this
  measurement over FVA's example + cheat specs (`plants/`, 36), `fixture` = the committed Toy +
  Mislabeled requirements (4; familiar to FVA's prompts, counted apart).
- Arm = one fresh `fva explain --force --json` per package (`run`), seeded order (seed 102), the
  spec module as root module (no prompt carries a proof status), every prompt + schema + reply
  dumped, provenance per attempt; first attempt counts, no retry. A failure (prep, trust build,
  Codex, schema, injection, incomplete) = a nonanswer by cause, never `missing`; a requirement
  the reply leaves out = nonanswer (`incomplete`).
- Gold = two independent blind labelers (`labeling.md`; packets from a stub run = the claims +
  source bytes the model reads, no reply exists yet), then a blind referee on every disagreement
  + every `determinate = no`; pre-adjudication raw agreement, Cohen's κ + confusion reported;
  indeterminate rows kept with their admissible labels (ambiguity extremes reported, not sampling
  intervals). The gold freezes (committed) before any prediction is read. Labelers = astra, each
  reading one isolated dir (its packets, the rubric, the vocabulary, a calibration packet scored
  first) — the session context every teammate inherits (`CLAUDE.md`, `spec.md`, bare rules) holds no
  label or verdict count of this set; a read outside its dir (transcript scan at harvest) voids that
  deck. `packets OUT --check` = the arm read the packets' bytes (claims
  + source blocks, `cmp` per package); a mismatch voids that packet's gold.
- Metrics per class c (6 classes): precision = TP / predicted c; recall = TP / gold c, failed
  attempts in the denominator; zero denominator = undefined (n = 0). Binary: false `matches` /
  gold objections; false `matches` / predicted `matches`; missed `matches` / gold `matches`.
  Coverage per stratum + overall.
- Intervals = scientist-7 Q2: invocation = independence block (b[j] = rows of the class in
  package j), `(B/m)·KL(x‖u) ≤ ln(1/δ)`, recall δ = .025 per tail, precision = T and F bounds at
  δ = .0125 each, `[Tlo/(Tlo+Fhi), Thi/(Thi+Flo)]`; pointwise, conditional on these inputs.
  Per-task counts + leave-one-task-out ranges beside them.
- User audit (owed to the user): 12 rows uniform without replacement, 2 per gold class (seed
  2102), + 3 labeler disputes, + 3 model–gold disagreements (false `matches` first). The gold
  freezes (committed) before the arm is read, so the audit may follow the arm: a contradiction →
  the affected rule re-audited, gold v2, both scores kept (v1 = the score frozen before reading).
- Not claimed: a deployment or population error rate, another model's accuracy, prompt-order
  effects, explanation-prose or example correctness, human-equivalent review.
- Rubric amendment before labeling (no label existed): rule 1 counts a subject-free claim that
  restates the requirement (a stand-in) as attempting it, rule 3 names model- or library-only facts
  empty, rule 4's proxy clause keeps claims tying the export to a forbidden model; grounds = the
  shipped pass-2 prompt ("list the claims that state it"; vacuous = "say nothing about the function")
  + `fva trust`'s `[vacuous]` (a claim naming no subject, `FVA/Spec/Trust.lean`). Sequence: D138's
  docstring-mode regenerations printed model verdicts for the Relational + Planted specs (plants
  rel-*, planted-*) 3 min before the amendment; no arm reply existed.
- Prep ports before labeling (no label existed): D56's archived `fva lift` modules predate today's
  `Module` type → `prep` lifts each again from the artifact its `source` names (line 3 = `fva
  lift`'s header), its `wasm_bytes%` literals unchanged; 15 of the 30 archived spec closures no
  longer elaborate under today's FVA API (`allocModule`'s table initializers, `RecType`/`DefType`
  function types, `Option` locals, nullary `Ref.null`, the `thrown` outcome + `tag` import arms) →
  `ports/<run>.diff` = type-directed rewrites keeping each meaning (a function type → its
  one-member `SubType.ofFunc` group; a tableless module's table initializers = `[]`; outcome +
  import matches gain arms for constructors these modules never reach), applied after the marks;
  a bench package's default target = a library rooted at its spec module alone (`fva trust`
  builds the default target; the archived proofs predate today's FVA; the root module = the spec
  already), the agent's library kept.
  Gold + arm read the ported text (`packets --check`); D56's archived replies are not same-input
  for ported packages; a package needing judgment beyond a rewrite = excluded by name before
  labeling, counted apart from model nonanswers; scores reported untouched vs ported (`ports/`).
  The 4 tree subjects' Lifted modules = test-subjects' lift loop; `bench/tasks/make-packages`
  builds the store under `.partial`, renamed at the end (a grep no-match under `pipefail` had
  stopped it half-built).
- Labeling record (before any arm reply): round 1 (classifier-5–8, both passes at once) voided —
  the harness's file-change reminders carried each deck's edits into other labelers' contexts
  (deck files written by MAIN's tools were tracked by every teammate; 3 labelers reported rows of
  other decks, none read outside its dir). Rerun: decks seeded by shell alone, two waves per half
  (classifier-9 K01–K25 + 10 K26–K50; decks moved out; then 11 + 12), each calibrated 7/7 first;
  transcript scan: 0 paths outside each deck, 0 file-change notices. Agreement on rows both passes
  called determinate: 35/35 + 37/37, κ 1.000 each (one model lane ⇒ correlated passes: a ceiling,
  no validation); referee consultant-40 on the 52 rows either pass left indeterminate or split
  (one primary-label split, K07 R1–R2): 10 determinate, 42 indeterminate (40 external
  specification, 2 unbound function addresses). Gold (`gold.tsv`, decks `labels/`) = 124 rows,
  42 indeterminate: different 42, weaker 26, missing 21, stronger 18, matches 10, vacuous 7.
  Labelers flagged `FVA.Cert.Accepted` absent from the vocabulary the model + packets show
  (certificate claims) and the bare-`True` boundary (K50 R1: missing vs vacuous).
- Committed arm archive = `arm-<n>.tar.xz` (run 1: `arm-1.tar.xz`) = `stub/` (the packets' source
  bytes), `attempts/`, `packets/`, `packet-map.tsv` (public once the gold freezes), `prep.tsv`,
  redacted (each `sha256.txt` over the redacted bytes, the run's own = `sha256.orig.txt`); a rerun
  unpacks `stub/` (`.claude/rules/fva-explain.md`). `packets --check` compares the claims, source
  and vocabulary blocks.
- Post-run note (2026-12-13, after the arm): the Arm bullet counts an `incomplete` reply as a
  nonanswer, but the frozen scorer counted the pass-2 verdicts of the 3 packages whose pass 1 left
  every claim `incomplete` (9 rows). The report keeps the scorer's reading as primary, with the
  protocol's rule (those rows nonanswers, denominators kept) + an intact-only line beside it
  (`accuracy.md` run 1, finding 1).
- Run 2 addendum (frozen before any run-2 reply; design = scientist-9 D1–D6, MAIN adopted every
  row): run 2 = the revision of D140–D143 (one unit, user ruling) on the same 124 rows, fresh
  invocations, same model + effort; in-sample (the revision follows run 1's errors) and confounded
  (four changes at once): no per-change effect, no deployment rate. Moved set = packages whose
  pass-1 claims, source or vocabulary block differs between run 1's stub and run 2's (`packets`
  per-packet vocabulary), frozen with its ids before the arm; every row of a moved package is
  relabeled blind (two calibrated isolated passes + a referee, transcript scan) into
  `gold-2.tsv` (other rows verbatim), committed before any run-2 verdict is read; run 1 keeps
  `gold.tsv`. Reported: run 2's full tables (issued verdicts, the protocol's degraded rule,
  intact-only) + a paired ledger on unmoved packages (wrong→right, right→wrong, both, by gold
  class + package + family; no McNemar test). Targets (descriptive, no new threshold): gold
  `stronger` recall (run 1: 3/10) up; gold `missing` → `weaker` (7/21) down with gold
  `missing` recall (13/21) not down; guards = false `matches` per gold class (7 + 2 + 1, the
  non-`stronger` subtotal 3/62), `matches` recall (9/10), exact (49/82), coverage; D143 = 0
  degraded packages + each package's required keys = its claims. Stability: one fresh 10-round
  GPT cohort (D15's predicates + D140's Rust `clamp` R2 `matches` ≥ 9/10, raw counts, no
  top-up); D64's Claude half = not run. Voids: a packet differing from its frozen stub, a stale
  or reused output, a deck leak (that deck relabeled), a run-2 verdict read before `gold-2.tsv`
  freezes; a first-attempt failure = a named nonanswer, a degraded review = a D143 miss.
- Run 2 labeling record (before any run-2 reply): moved set (`moved-2.txt`) = tmm-1…5 (K01, K07,
  K11, K34, K40; 15 rows): their pass-1 vocabulary block gained `Cert.lean` (D141), claims + source
  unchanged; the other 45 packets byte-identical to run 1's. Relabeled blind (decks seeded by shell,
  waves: classifier-13, then classifier-14, each calibrated 7/7; referee consultant-41 on the 6 rows
  both called indeterminate; transcript scan: 0 paths outside each deck, 0 notices): both passes
  identical on 15/15 (9 both determinate, all `different`: raw agreement 9/9, κ undefined with one
  class; 6 both indeterminate); the referee kept the 6 indeterminate (`stronger|different`). `gold-2.tsv` =
  `gold.tsv` byte for byte (0 rows changed).
