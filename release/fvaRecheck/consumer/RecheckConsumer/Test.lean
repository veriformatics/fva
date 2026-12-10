import RecheckConsumer

/-!
# tester-11's U42 vectors through the harness (`lake test`)

`FVATest/Accept/Recheck/` of the fva tree (`FVA_ACCEPT_RECHECK_DIR`, default three levels up):
`adapter-consumers` = a kernel's rules in its tool's profile → `classifyWhy`;
`profile-consumers` = the rendered profile's settings; `consumer-cases` = this lakefile's require
(git, tag, subDir), the policy, selection + kernel ids (the producer flags = the A3 comparator's);
`consumer-policy` = `Policy.eval` + the preset. Fail closed: a row that does not decode, a repeated
id or a file off its pinned row count = a failure.
-/

namespace RecheckConsumer.Test

open FvaRecheck FvaRecheckTest.Accept RecheckConsumer

def natStr (j : Json) : D Nat := do
  match (← str j).toNat? with
  | some n => pure n
  | none => throw "decimal string expected"

def toolD (name : String) : D Tool :=
  match toolOf name with
  | some t => pure t
  | none => throw s!"unknown tool {name}"

def kernelOf (t : Tool) (k : String) : D Kernel :=
  match t.profile.kernels.find? (·.id == k) with
  | some kd => pure kd
  | none => throw s!"{t.name} has no kernel {k}"

def gradeAdapter (input expected : Json) : D (Option String) := do
  let g ← obj input ["tool", "kernel", "obs"]
  let kd ← kernelOf (← toolD (← str (← g "tool"))) (← str (← g "kernel"))
  let got := (classifyWhy Regex.searchBytes kd.rules (← obs (← g "obs"))).1
  let want ← status expected
  return if got == some want then none else some s!"status {repr got}, expected {repr want}"

/-- `k`'s literal arguments. -/
def literals (k : Kernel) : List String :=
  k.argv.filterMap fun
    | [.lit s] => some s
    | _ => none

/-- `k`'s configuration rendered (export path `X`) and parsed. -/
def configJson (k : Kernel) : D Json := do
  let some ps := k.config | throw s!"{k.id} has no configuration"
  Json.parse (String.join (ps.map fun
    | .lit s => s
    | .exportPath => "X"
    | .configPath => "C"))

/-- One expected setting of `t`'s profile. -/
def setting (t : Tool) (key : String) (v : Json) : D Bool := do
  let p := t.profile
  let all (f : Limits → Bool) : Bool := p.kernels.all fun k => f k.proof && f k.canary
  match key with
  | "selectedSet" =>
    let want ← list str v
    return t.selected.length == want.length && want.all t.selected.contains &&
      t.selected.all want.contains
  | "kernelIds" => return p.kernels.map (·.id) == (← list str v)
  | "capture" =>
    let c ← match ← str v with
      | "split" => pure Capture.split
      | "merged" => pure Capture.merged
      | s => throw s!"capture {s}"
    return p.kernels.all (·.capture == c)
  | "proofJobs" => return p.proofJobs == (← nat v)
  | "env" =>
    let want ← list pair v
    return p.kernels.all (·.env == want)
  | "deadlineMsByKernel" =>
    let .obj kvs := v | throw "object expected"
    let mut ok := kvs.length == p.kernels.length
    for (k, n) in kvs do
      let n ← natStr n
      ok := ok && (← kernelOf t k).proof.deadlineMs == n
    return ok
  | "deadlineMs" => let n ← natStr v; return p.kernels.all (·.proof.deadlineMs == n)
  | "graceMs" => let g ← opt natStr v; return all (·.graceMs == g)
  | "keepBytes" => let n ← natStr v; return all (·.keepBytes == n)
  | "outputBytes" => let n ← natStr v; return all (·.outputBytes == n)
  | "tmpBytes" => let n ← natStr v; return all (·.tmpBytes == n)
  | "asBytes" => let n ← natStr v; return all (·.asBytes == n)
  | "arguments" =>
    let .obj kvs := v | throw "object expected"
    let mut ok := true
    for (k, spec) in kvs do
      let lits := literals (← kernelOf t k)
      let .obj ws := spec | throw "object expected"
      for (w, xs) in ws do
        let xs ← list str xs
        match w with
        | "absent" => ok := ok && xs.all (!lits.contains ·)
        | "present" => ok := ok && xs.all lits.contains
        | _ => throw s!"arguments: {w}"
    return ok
  | "nanodaConfig" =>
    let c ← configJson (← kernelOf t "nanoda")
    let .obj ws := v | throw "object expected"
    let mut ok := true
    for (w, n) in ws do
      let n ← nat n
      match w with
      | "workers" | "num_threads" => ok := ok && (c.get? "num_threads").bind Json.nat? == some n
      | "axiomCount" =>
        ok := ok && ((c.get? "permitted_axioms").bind Json.arr?).map (·.length) == some n
      | _ => throw s!"nanodaConfig: {w}"
    return ok
  | "exitMap" =>
    let .obj ws := v | throw "object expected"
    let mut ok := true
    for (code, w) in ws do
      let some n := code.toNat? | throw s!"exit code {code}"
      let want ← status (.obj [("kind", w)])
      let o : Obs := { «end» := .exited n, out := ⟨[], true⟩, err := ⟨[], true⟩ }
      ok := ok && p.kernels.all fun k => (classifyWhy Regex.searchBytes k.rules o).1 == some want
    return ok
  | k => throw s!"unknown expected key {k}"

def gradeProfile (input expected : Json) : D (Option String) := do
  let g ← obj input ["tool", "producerRevision"]
  let t ← toolD (← str (← g "tool"))
  unless (← str (← g "producerRevision")) == t.pin do throw s!"producer revision, want {t.pin}"
  let .obj kvs := expected | throw "object expected"
  let mut bad : List String := []
  for (key, v) in kvs do
    unless ← setting t key v do bad := bad ++ [key]
  return if bad.isEmpty then none else some s!"differs on {bad}"

/-- `key = "value"` on line `l`. -/
def field (l key : String) : Option String :=
  let p := (key ++ " = \"").toList
  let cs := l.toList
  if p.isPrefixOf cs && cs.getLast? == some '"' then
    some (String.ofList (cs.drop p.length).dropLast)
  else none

/-- The lakefile's `fvaRecheck` require: (git, rev, subDir). -/
def requireOf (lakefile : String) : Option (String × String × String) :=
  ((lakefile.splitOn "[[require]]").drop 1).findSome? fun b =>
    let ls := (b.splitOn "\n").drop 1 |>.takeWhile fun l => !l.startsWith "["
    let get (k : String) := ls.findSome? (field · k)
    if get "name" == some "fvaRecheck" then
      match get "git", get "rev", get "subDir" with
      | some g, some r, some s => some (g, r, s)
      | _, _, _ => none
    else none

def gradeCase (lakefile : String) (input expected : Json) : D (Option String) := do
  let t ← toolD (← str (← (match input.get? "tool" with
    | some j => pure j
    | none => throw "tool expected")))
  let sets := if t.name == "fvdep" then "selectedSet" else "allowedKernelIds"
  let g ← obj input ["tool", "producerRevision", "artifact", "digestAuthority", "package", "policy",
    sets, "oracleFields"]
  let e ← obj expected ["sameExportDigestAsProducer", "actualVectorEqualsProducer",
    "actualKernelPassEqualsProducer", "tagLockCommitEqual", "negativeControlRequired"]
  for k in ["sameExportDigestAsProducer", "actualVectorEqualsProducer",
      "actualKernelPassEqualsProducer", "tagLockCommitEqual", "negativeControlRequired"] do
    let _ ← bool (← e k)
  let _ ← str (← g "artifact")
  let _ ← str (← g "digestAuthority")
  let _ ← list str (← g "oracleFields")
  let pk ← obj (← g "package") ["git", "rev", "subDir"]
  let want := (← str (← pk "git"), ← str (← pk "rev"), ← str (← pk "subDir"))
  let ids ← list str (← g sets)
  let mut bad : List String := []
  unless (← str (← g "producerRevision")) == t.pin do bad := bad ++ ["producerRevision"]
  unless (← str (← g "policy")) == t.name do bad := bad ++ ["policy"]
  unless requireOf lakefile == some want do bad := bad ++ ["package"]
  if t.name == "fvdep" then
    unless ids.length == t.selected.length && ids.all t.selected.contains &&
        t.selected.all ids.contains do bad := bad ++ [sets]
  else
    unless t.profile.kernels.all (ids.contains ·.id) do bad := bad ++ [sets]
  return if bad.isEmpty then none else some s!"differs on {bad}"

def gradePolicy (input expected : Json) : D (Option String) := do
  let i ← obj input ["policy", "selected", "runs"]
  let t ← toolD (← str (← i "policy"))
  let got := Policy.eval t.policy (← list str (← i "selected")) (← list kernelRun (← i "runs"))
  let want ← bool expected
  return if got == want then none else some s!"pass {got}, expected {want}"

def gradeRow (lakefile file : String) (input expected : Json) : D (Option String) :=
  match file with
  | "adapter-consumers" => gradeAdapter input expected
  | "profile-consumers" => gradeProfile input expected
  | "consumer-cases" => gradeCase lakefile input expected
  | "consumer-policy" => gradePolicy input expected
  | f => throw s!"no grader for {f}"

/-- The vector files + their pinned row counts. -/
def vectorFiles : List (String × Nat) :=
  [("adapter-consumers", 59), ("profile-consumers", 2), ("consumer-cases", 2),
   ("consumer-policy", 11)]

end RecheckConsumer.Test

open RecheckConsumer.Test FvaRecheck FvaRecheckTest.Accept in
def main : IO UInt32 := do
  let d : System.FilePath :=
    (← IO.getEnv "FVA_ACCEPT_RECHECK_DIR").getD "../../../FVATest/Accept/Recheck"
  let lakefile ← IO.FS.readFile "lakefile.toml"
  let mut failed := 0
  let mut total := 0
  let mut ids : List String := []
  for (f, pin) in vectorFiles do
    let path := d / (f ++ ".jsonl")
    unless ← path.pathExists do
      IO.println s!"FAIL {path}: missing"
      failed := failed + 1
      continue
    let ls := ((← IO.FS.readFile path).splitOn "\n").filter (· != "")
    if ls.length != pin then
      IO.println s!"FAIL {f}.jsonl: {ls.length} rows, pinned {pin}"
      failed := failed + 1
    for (l, n) in ls.zipIdx 1 do
      total := total + 1
      let head : D (String × Json × Json) := do
        let g ← obj (← Json.parse l) ["id", "unit", "clause", "input", "expected"]
        let unit ← str (← g "unit")
        unless unit == "U42" do throw s!"unit {unit}, expected U42"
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
        match gradeRow lakefile f input expected with
        | .ok none => pure ()
        | .ok (some why) =>
          IO.println s!"FAIL {id}: {why}"
          failed := failed + 1
        | .error e =>
          IO.println s!"FAIL {id}: undecodable: {e}"
          failed := failed + 1
  IO.println s!"RecheckConsumer: {total} U42 vectors, {failed} failed"
  return if failed == 0 then 0 else 1
