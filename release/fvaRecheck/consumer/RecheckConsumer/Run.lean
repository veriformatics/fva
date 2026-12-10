import RecheckConsumer.Fvdep
import RecheckConsumer.Fvapi
import FvaRecheckTest.Accept

/-!
# One tool's export through the package → its A3 receipt

`recheck` (proof attempts alone: each tool's canary cadence is its own) → `<tool>.actual.json` =
{tool, exportSha256, pass, runs [{kernel, status, detail, rc}], controls [{id, pass}]}: `rc` = the
exit code of an `exited` end, else null; `controls` = tester-11's policy controls for the tool
(`consumer-policy.jsonl`) through `Policy.eval` + its preset.
-/

namespace RecheckConsumer

open FvaRecheck FvaRecheckTest.Accept

def toolOf : String → Option Tool
  | "fvdep" => some Fvdep.tool
  | "fvapi" => some Fvapi.tool
  | _ => none

/-- `n` as 4 lowercase hex digits. -/
def hex4 (n : Nat) : String :=
  let ds := Nat.toDigits 16 n
  String.ofList (List.replicate (4 - ds.length) '0' ++ ds)

/-- `s` as a JSON string. -/
def jstr (s : String) : String :=
  let body := s.foldl (init := "") fun acc c =>
    match c with
    | '"' => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | c => if c.toNat < 32 then acc ++ "\\u" ++ hex4 c.toNat else acc.push c
  "\"" ++ body ++ "\""

/-- A status as its word + detail (a decline's text, else empty). -/
def statusParts : Status → String × String
  | .accept => ("accept", "")
  | .reject => ("reject", "")
  | .decline d => ("decline", d)
  | .crash => ("crash", "")
  | .timeout => ("timeout", "")

/-- The exit code an attempt observed. -/
def rcOf (a : Attempt) : Option Nat :=
  match a.origin with
  | .run o => match o.end with
    | .exited n => some n
    | _ => none
  | _ => none

/-- tester-11's policy controls for `t`: the rows of `consumer-policy.jsonl` whose
`input.policy` names it, through `Policy.eval` + `t`'s preset. -/
def controls (t : Tool) (text : String) : D (List (String × Bool)) := do
  let mut out := []
  for l in (text.splitOn "\n").filter (· != "") do
    let g ← obj (← Json.parse l) ["id", "unit", "clause", "input", "expected"]
    let i ← obj (← g "input") ["policy", "selected", "runs"]
    if (← str (← i "policy")) == t.name then
      let sel ← list str (← i "selected")
      out := out ++ [(← str (← g "id"), Policy.eval t.policy sel (← list kernelRun (← i "runs")))]
  return out

/-- The receipt's text. -/
def render (t : Tool) (sha : String) (attempts : List Attempt) (pass : Bool)
    (cs : List (String × Bool)) : String :=
  let run (a : Attempt) : String :=
    let (w, d) := match a.status with
      | some s => statusParts s
      | none => ("none", "")
    let rc := match rcOf a with
      | some n => toString n
      | none => "null"
    s!"    \{\"kernel\": {jstr a.kernel}, \"status\": {jstr w}, \"detail\": {jstr d}, " ++
      s!"\"rc\": {rc}}"
  let ctl (c : String × Bool) : String := s!"    \{\"id\": {jstr c.1}, \"pass\": {c.2}}"
  let proof := attempts.filter (·.phase == .proof)
  "{\n" ++ s!"  \"tool\": {jstr t.name},\n  \"exportSha256\": {jstr sha},\n" ++
    s!"  \"pass\": {pass},\n  \"runs\": [\n" ++ ",\n".intercalate (proof.map run) ++
    "\n  ],\n  \"controls\": [\n" ++ ",\n".intercalate (cs.map ctl) ++ "\n  ]\n}\n"

/-- `recheckConsumer run`: the tool's export (its sha256 checked by the package's staging) under
the tool's profile in `full` mode → OUT; `invalid` + `infra` → rc 2, no file. -/
def runTool (name exp sha sysroot controlsPath out : String) : IO UInt32 := do
  let some t := toolOf name | do IO.eprintln s!"recheckConsumer: unknown tool {name}"; return 2
  let cs ← match controls t (← IO.FS.readFile controlsPath) with
    | .ok cs => pure cs
    | .error e => do IO.eprintln s!"recheckConsumer: {controlsPath}: {e}"; return 2
  let tools ← match ← Tools.resolve .full with
    | .ok x => pure x
    | .error e => do IO.eprintln s!"recheckConsumer: {e}"; return 2
  IO.FS.withTempDir fun work => do
    let req : Request :=
      { sysroot, profile := t.profile, selected := t.selected,
        exportFile := some { path := exp, sha256 := sha }, policy := t.policy, canaries := none,
        mode := .full, work := work.toString }
    match ← recheck req tools (Effects.real tools) with
    | .invalid ps =>
      for p in ps do IO.eprintln s!"recheckConsumer: invalid: {p.scope} {p.code} {p.subject}"
      return 2
    | .infra causes _ _ =>
      for c in causes do IO.eprintln s!"recheckConsumer: infrastructure: {c.kind.name}: {c.msg}"
      return 2
    | .checked attempts pass _ _ =>
      IO.FS.writeFile out (render t sha attempts pass cs)
      IO.println s!"recheckConsumer: {name} pass {pass}"
      return 0

end RecheckConsumer
