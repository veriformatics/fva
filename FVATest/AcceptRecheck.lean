import FvaRecheckTest.AcceptRun
import FVA.Tool.Trust

/-! tester-11's U41 acceptance vectors (`FVATest/Accept/Recheck/*.jsonl`, grammar `schema.txt`)
through fva's production code, run by `lake test`:
- `adapter-fva`: each kernel's rules in fva's rendered profile → `classifyWhy` (the runner's);
- `profile-fva`: the profile + kernel selection a run's options render;
- `reports`: a report passing every rule but replay + checker, the row's re-check fields set →
  the issues, the verdict, the `--json` + plain reports; an outcome without a verdict →
  `refusal` + `writeBundle` (stdout + stderr captured, a private bundle directory);
- `plumbing`: fixture operations the gate runs: each row's id names its grading case in exactly
  one of `plumbingScripts` (the gate step runs that case).
Fail closed like the package's drivers: a row that does not decode, a repeated id or a file off
its pinned row count is a failure. -/

namespace FVA.Test.AcceptRecheck

open FvaRecheck FvaRecheckTest.Accept

/-- fva's profile at a run's limits (no pins: the rows read rules, limits + settings). -/
def fvaProfile (kernelLimit canaryLimit : Nat) : Profile :=
  FVA.Trust.profile (FVA.Trust.fvaSettings kernelLimit canaryLimit) []

def gradeAdapter (input expected : Json) : D (Option String) := do
  let g ← obj input ["tool", "kernel", "obs"]
  let tool ← str (← g "tool")
  unless tool == "fva" do throw s!"tool {tool}, expected fva"
  let k ← str (← g "kernel")
  let some kd := (fvaProfile 1200 60).kernels.find? (·.id == k) | throw s!"no kernel {k}"
  let got := (classifyWhy Regex.searchBytes kd.rules (← obs (← g "obs"))).1
  let want ← status expected
  return if got == some want then none else some s!"status {repr got}, expected {repr want}"

/-- Each kernel's proof + canary limits. -/
def limitsOf (p : Profile) : List Limits := p.kernels.flatMap fun k => [k.proof, k.canary]

/-- One expected setting of a rendered profile (`sel` = the run's kernel selection). -/
def setting (p : Profile) (sel : List String) (key : String) (v : Json) : D Bool := do
  match key with
  | "selected" => return sel == (← list str v)
  | "selectedSet" =>
    let want ← list str v
    return sel.length == want.length && want.all sel.contains && sel.all want.contains
  | "kernelIds" => return p.kernels.map (·.id) == (← list str v)
  | "proofJobs" => return p.proofJobs == (← nat v)
  | "canaryJobs" => return p.canaryJobs == (← nat v)
  | "capture" =>
    let c ← match ← str v with
      | "merged" => pure Capture.merged
      | "split" => pure Capture.split
      | s => throw s!"capture {s}"
    return p.kernels.all (·.capture == c)
  | "proofDeadlineMs" =>
    let n ← FvaRecheckTest.AcceptRun.natStr v
    return p.kernels.all (·.proof.deadlineMs == n)
  | "canaryDeadlineMs" =>
    let n ← FvaRecheckTest.AcceptRun.natStr v
    return p.kernels.all (·.canary.deadlineMs == n)
  | "graceMs" =>
    let n ← FvaRecheckTest.AcceptRun.natStr v
    return (limitsOf p).all (·.graceMs == some n)
  | "nanodaStack" =>
    let s ← match ← str v with
      | "unlimited" => pure Stack.unlimited
      | "default" => pure Stack.default
      | s => throw s!"stack {s}"
    let some k := p.kernels.find? (·.id == "nanoda") | return false
    return k.proof.stack == s && k.canary.stack == s
  | "envAbsent" =>
    let keys ← list str v
    return p.kernels.all fun k => keys.all fun e => !(k.env.any (·.1 == e))
  | "keepEqualsOutput" =>
    return (limitsOf p).all (fun l => l.keepBytes == l.outputBytes) == (← bool v)
  | k => throw s!"unknown expected key {k}"

def gradeProfile (input expected : Json) : D (Option String) := do
  let g ← obj input ["tool", "options"]
  let tool ← str (← g "tool")
  unless tool == "fva" do throw s!"tool {tool}, expected fva"
  let o ← obj (← g "options") ["paranoid", "kernelLimit", "canaryLimit"]
  let sel := FVA.Trust.selection (← bool (← o "paranoid"))
  let p := fvaProfile (← nat (← o "kernelLimit")) (← nat (← o "canaryLimit"))
  let .obj kvs := expected | throw "object expected"
  let mut bad : List String := []
  for (key, v) in kvs do
    unless ← setting p sel key v do bad := bad ++ [key]
  return if bad.isEmpty then none else some s!"differs on {bad}"

/-- One proven claim about a subject on a standard axiom. -/
def baseClaim : FVA.Trust.Claim where
  name := "Fixture.claim"
  provenInSpec := false
  proofs := [{ name := "Fixture.claim_holds", axioms := ["propext"] }]
  subjects := ["Fixture.Lifted"]
  domain := .notRequired
  witnesses := []
  rejected := []

/-- A report that passes every rule but replay + checker: built, `baseClaim`, nothing else to
read. -/
def baseReport : FVA.Trust.Report :=
  { (default : FVA.Trust.Report) with built := true, kernelMode := "full", claims := [baseClaim] }

def reportOf (j : Json) : D FVA.Trust.Report := do
  let g ← obj j ["exportOk", "selected", "replay", "canarySet", "known", "canaries", "kernelMode"]
  return { baseReport with
    exportOk := ← bool (← g "exportOk"), selected := ← list str (← g "selected"),
    replay := ← list kernelRun (← g "replay"), canarySet := ← list str (← g "canarySet"),
    known := ← list pair (← g "known"), canaries := ← list canaryRun (← g "canaries"),
    kernelMode := ← str (← g "kernelMode") }

/-- The members of array `k` of `j` (`[]` when absent). -/
def members (j : Json) (k : String) : List Json := ((j.get? k).bind Json.arr?).getD []

def word (j : Json) (k : String) : Option String := (j.get? k).bind Json.str?

/-- A replay entry as (kernel, status, detail). -/
def replayKey (j : Json) : String × Option String × Option String :=
  ((word j "kernel").getD "", word j "status", word j "detail")

/-- A canary entry as (kernel, canary, status, knownAccept). -/
def canaryKey (j : Json) : String × String × Option String × Option Bool :=
  ((word j "kernel").getD "", (word j "canary").getD "", word j "status",
    (j.get? "knownAccept").bind Json.bool?)

/-- One expected projection of a report: its issues' tags, verdict, `--json` + plain text. -/
def projection (v : FVA.Trust.Verdict) (tags : List String) (j rep : Json) (text : String)
    (key : String) (w : Json) : D Bool := do
  let verdictWord := if v == .pass then "pass" else "fail"
  match key with
  | "replayPass" => return (!tags.contains "replay") == (← bool w)
  | "checkerPass" => return (!tags.contains "checker") == (← bool w)
  | "verdict" =>
    let want ← str w
    return verdictWord == want && word j "verdict" == some want
  | "rc" => return (if v == .pass then 0 else 1) == (← nat w)
  | "tags" =>
    let want ← list str w
    return tags.length == want.length && want.all tags.contains
  | "selected" =>
    let want ← list str w
    return (members rep "selected").map Json.str? == want.map some
  | "replayProjection" =>
    let want ← list (fun e => do
      let some k := word e "kernel" | throw "kernel expected"
      let some s := word e "status" | throw "status expected"
      return (k, some s, word e "detail")) w
    return (members rep "replay").map replayKey == want
  | "canaryProjection" =>
    let want ← list (fun e => do
      let g ← obj e ["kernel", "canary", "status", "knownAccept"]
      return (← str (← g "kernel"), ← str (← g "canary"), some (← str (← g "status")),
        some (← bool (← g "knownAccept")))) w
    return (members rep "canaries").map canaryKey == want
  | "canaryCounts" =>
    let g ← obj w ["accept", "reject", "decline", "crash", "timeout"]
    let words := (members rep "canaries").map (word · "status")
    let mut ok := true
    for s in ["accept", "reject", "decline", "crash", "timeout"] do
      ok := ok && (words.filter (· == some s)).length == (← nat (← g s))
    return ok
  | "kernelMode" => return word rep "kernelMode" == some (← str w)
  | "plainModeNote" =>
    return (text.splitOn "\n").any (·.startsWith "  kernel sandbox:") == (← bool w)
  | k => throw s!"unknown expected key {k}"

def gradeReport (input expected : Json) : D (Option String) := do
  let g ← obj input ["report", "otherPassClauses"]
  unless ← bool (← g "otherPassClauses") do throw "otherPassClauses false: no such fixture"
  let r ← reportOf (← g "report")
  let is := FVA.Trust.issues r
  let v := FVA.Trust.verdict r
  let tags := (is.map (·.tag)).eraseDups
  let j ← Json.parse (FVA.Tool.Trust.json r v is [] "set.tsv" "known.tsv").compress
  let some rep := j.get? "report" | throw "the --json document has no report"
  let text := FVA.Tool.Trust.render r v is [] "set.tsv" #[]
  let .obj kvs := expected | throw "object expected"
  let mut bad : List String := []
  for (key, w) in kvs do
    unless ← projection v tags j rep text key w do bad := bad ++ [key]
  return if bad.isEmpty then none else some s!"differs on {bad} (tags {tags})"

def causeKind : String → D CauseKind
  | "pin" => pure .pin
  | "staging" => pure .staging
  | "setup" => pure .setup
  | "protocol" => pure .protocol
  | "launch" => pure .launch
  | k => throw s!"cause kind {k}"

def outcomeOf (j : Json) : D Outcome := do
  match ← kind j with
  | "infra" =>
    let g ← obj j ["kind", "causes", "attempts"]
    let cause (c : Json) : D Cause := do
      let h ← obj c ["kind"]
      return { kind := ← causeKind (← str (← h "kind")), msg := "fixture" }
    let causes ← list cause (← g "causes")
    let attempts ← list (fun _ => (throw "attempts: only [] has a fixture" : D Attempt))
      (← g "attempts")
    return .infra causes attempts []
  | "invalid" =>
    let g ← obj j ["kind", "problems"]
    let ps ← list (fun p => do
      return ({ scope := "request", code := ← str p, subject := "" } : Problem)) (← g "problems")
    return .invalid ps
  | k => throw s!"outcome kind {k}"

/-- An outcome without a verdict through `refusal` + `writeBundle` into a private directory. -/
def gradeOutcome (input expected : Json) : IO (Option String) := do
  let parsed : D (Outcome × Bool × List (String × Json)) := do
    let .obj kvs := expected | throw "object expected"
    if (input.get? "bundleRequested").isSome then
      let g ← obj input ["outcome", "bundleRequested"]
      return (← outcomeOf (← g "outcome"), ← bool (← g "bundleRequested"), kvs)
    let g ← obj input ["outcome"]
    return (← outcomeOf (← g "outcome"), false, kvs)
  let (o, wantBundle, kvs) ← match parsed with
    | .ok x => pure x
    | .error e => return some s!"undecodable: {e}"
  IO.FS.withTempDir fun tmp => do
    let dir := tmp / "bundle"
    let (out, rc) ← IO.FS.withIsolatedStreams (FVA.Tool.Trust.refusal o .full
      (FVA.Tool.Trust.writeBundle (if wantBundle then some dir.toString else none) tmp tmp [] none))
    let written := (← (dir / "infra.txt").pathExists) && (← (dir / "manifest.tsv").pathExists)
    let check (key : String) (w : Json) : D Bool := do
      match key with
      | "rc" => return rc.map (·.toNat) == some (← nat w)
      | "jsonVerdictAbsent" =>
        return ((out.splitOn "\"verdict\"").length == 1 && !(out.splitOn "\n").any fun l =>
          l.startsWith "fva trust: PASS" || l.startsWith "fva trust: FAIL") == (← bool w)
      | "stderrPrefix" => return out.startsWith (← str w)
      | "bundleWritten" => return written == (← bool w)
      | k => throw s!"unknown expected key {k}"
    let mut bad : List String := []
    for (key, w) in kvs do
      match check key w with
      | .ok true => pure ()
      | .ok false => bad := bad ++ [key]
      | .error e => return some s!"undecodable: {e}"
    return if bad.isEmpty then none else some s!"differs on {bad} (rc {rc}, output {repr out})"

/-- The gate scripts whose cases grade the plumbing rows. -/
def plumbingScripts : List System.FilePath :=
  ["scripts/test-init", "scripts/test-checks", "scripts/test-mutation-fixture",
   "scripts/test-trust", "bench/tests/check-prep"]

/-- `t` names `id` as a whole token (the next character ends it). -/
def names (t id : String) : Bool :=
  match t.splitOn id with
  | _ :: rest => rest.any fun s => match s.toList.head? with
    | some c => !(c.isAlphanum || c == '-' || c == '.')
    | none => true
  | [] => false

def gradePlumbing (texts : List (System.FilePath × String)) (id : String) : Option String :=
  match texts.filter (names ·.2 id) with
  | [_] => none
  | [] => some "no gate case names this row"
  | hs => some s!"named in {hs.map (·.1)}: one grading script expected"

/-- One row's verdict: `none` = pass, else what differs (a decode error included). -/
def gradeRow (texts : List (System.FilePath × String)) (file id : String) (input expected : Json) :
    IO (Option String) := do
  let pure' (x : D (Option String)) : Option String := match x with
    | .ok v => v
    | .error e => some s!"undecodable: {e}"
  match file with
  | "adapter-fva" => return pure' (gradeAdapter input expected)
  | "profile-fva" => return pure' (gradeProfile input expected)
  | "reports" =>
    if (input.get? "report").isSome then return pure' (gradeReport input expected)
    gradeOutcome input expected
  | "plumbing" => return gradePlumbing texts id
  | f => return some s!"no grader for {f}"

/-- The vector files + their pinned row counts. -/
def vectorFiles : List (String × Nat) :=
  [("adapter-fva", 47), ("profile-fva", 2), ("reports", 31), ("plumbing", 20)]

/-- Every row of every file; the count of failures (setup errors included). -/
def run : IO Nat := do
  let d : System.FilePath := "FVATest/Accept/Recheck"
  let mut failed := 0
  let mut texts : List (System.FilePath × String) := []
  for p in plumbingScripts do
    if ← p.pathExists then texts := texts ++ [(p, ← IO.FS.readFile p)]
    else
      IO.println s!"FAIL {p}: missing"
      failed := failed + 1
  let mut ids : List String := []
  let mut total := 0
  for (f, pin) in vectorFiles do
    let path := d / (f ++ ".jsonl")
    unless ← path.pathExists do
      IO.println s!"FAIL {path}: missing"
      failed := failed + 1
      continue
    let ls := (← IO.FS.readFile path).splitOn "\n"
    let ls := if ls.getLast? == some "" then ls.dropLast else ls
    if ls.length != pin then
      IO.println s!"FAIL {f}.jsonl: {ls.length} rows, pinned {pin}"
      failed := failed + 1
    for (l, n) in ls.zipIdx 1 do
      total := total + 1
      let head : D (String × Json × Json) := do
        let g ← obj (← Json.parse l) ["id", "unit", "clause", "input", "expected"]
        let unit ← str (← g "unit")
        unless unit == "U41" do throw s!"unit {unit}, expected U41"
        let _ ← str (← g "clause")
        return (← str (← g "id"), ← g "input", ← g "expected")
      match head with
      | .error e =>
        IO.println s!"FAIL {f}.jsonl:{n}: {e}"
        failed := failed + 1
      | .ok (id, input, expected) =>
        if ids.contains id then
          IO.println s!"FAIL {id}: repeated id"
          failed := failed + 1
        ids := id :: ids
        if let some why ← gradeRow texts f id input expected then
          IO.println s!"FAIL {id}: {why}"
          failed := failed + 1
  IO.println s!"AcceptRecheck: {total} U41 vectors, {failed} failed"
  return failed

end FVA.Test.AcceptRecheck
