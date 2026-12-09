import FvaRecheck.Json
import FvaRecheck.Policy
import FvaRecheck.Rules
import FvaRecheck.Regex
import Std.Data.HashSet

/-! tester-11's blind acceptance vectors (`FvaRecheckTest/Accept/*.jsonl`, grammar `schema.txt`)
through `Policy.eval`, `covered` + `classify`. Fail closed: a row that does not decode (a missing,
repeated or unknown key, an unknown tag, a bad hex byte list), a repeated id or a file whose row
count differs from its pin counts as a failure. -/

namespace FvaRecheckTest.Accept

open FvaRecheck

abbrev D := Except String

/-- The member `k` of an object whose member names are exactly `ks` (each once). -/
def obj (j : Json) (ks : List String) : D (String → D Json) := do
  let .obj kvs := j | throw "object expected"
  let names := kvs.map (·.1)
  unless names.length == ks.length && ks.all names.contains do
    throw s!"keys {names}, expected {ks}"
  return fun k => match j.get? k with
    | some v => pure v
    | none => throw s!"key {k} missing or repeated"

def str (j : Json) : D String := match j.str? with
  | some s => pure s
  | none => throw "string expected"

def nat (j : Json) : D Nat := match j.nat? with
  | some n => pure n
  | none => throw "natural number expected"

def bool (j : Json) : D Bool := match j.bool? with
  | some b => pure b
  | none => throw "boolean expected"

def list {α : Type} (f : Json → D α) (j : Json) : D (List α) := match j.arr? with
  | some xs => xs.mapM f
  | none => throw "array expected"

def opt {α : Type} (f : Json → D α) : Json → D (Option α)
  | .null => pure none
  | j => some <$> f j

def hexDigit (c : Char) : D UInt8 :=
  if '0' ≤ c && c ≤ '9' then pure (c.toNat - '0'.toNat).toUInt8
  else if 'a' ≤ c && c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10).toUInt8
  else throw s!"hex digit expected, got {repr c}"

/-- A lowercase hex string as its bytes. -/
def hex (j : Json) : D (List UInt8) := do
  let rec go : List Char → D (List UInt8)
    | [] => pure []
    | [_] => throw "odd-length hex"
    | a :: b :: t => do return ((← hexDigit a) * 16 + (← hexDigit b)) :: (← go t)
  go (← str j).toList

/-- An object's `kind` tag, when it is an object with one. -/
def kind (j : Json) : D String := match j.get? "kind" with
  | some k => str k
  | none => throw "kind expected"

def status (j : Json) : D Status := do
  match ← kind j with
  | "decline" => let g ← obj j ["kind", "detail"]; return .decline (← str (← g "detail"))
  | k => do
    let _ ← obj j ["kind"]
    match k with
    | "accept" => pure .accept
    | "reject" => pure .reject
    | "crash" => pure .crash
    | "timeout" => pure .timeout
    | _ => throw s!"unknown status {k}"

def policy : Json → D Policy
  | .str "fva" => pure .fva
  | .str "fvdep" => pure .fvdep
  | .str "fvapi" => pure .fvapi
  | j => do
    let g ← obj j ["required", "independentOf", "declines"]
    let declines ← match ← str (← g "declines") with
      | "allow" => pure Declines.allow
      | "named" => pure .named
      | "forbid" => pure .forbid
      | d => throw s!"unknown declines {d}"
    return { required := ← list str (← g "required"),
             independentOf := ← opt str (← g "independentOf"), declines }

def kernelRun (j : Json) : D Run := do
  let g ← obj j ["kernel", "lineage", "status"]
  return { kernel := ← str (← g "kernel"), lineage := ← str (← g "lineage"),
           status := ← status (← g "status") }

def canaryRun (j : Json) : D CanaryRun := do
  let g ← obj j ["kernel", "canary", "status"]
  return { kernel := ← str (← g "kernel"), canary := ← str (← g "canary"),
           status := ← status (← g "status") }

def pair (j : Json) : D (String × String) := do
  match ← list str j with
  | [a, b] => pure (a, b)
  | _ => throw "pair expected"

def «end» (j : Json) : D End := do
  match ← kind j with
  | "exited" => let g ← obj j ["kind", "code"]; return .exited (← nat (← g "code"))
  | "timedOut" => let _ ← obj j ["kind"]; pure .timedOut
  | "setup" => let g ← obj j ["kind", "message"]; return .setup (← str (← g "message"))
  | "protocol" => let g ← obj j ["kind", "message"]; return .protocol (← str (← g "message"))
  | k => throw s!"unknown end {k}"

def stream (j : Json) : D Stream := do
  let g ← obj j ["bytes", "complete"]
  return { bytes := ← hex (← g "bytes"), complete := ← bool (← g "complete") }

def obs (j : Json) : D Obs := do
  let g ← obj j ["end", "out", "err"]
  return { «end» := ← «end» (← g "end"), out := ← stream (← g "out"), err := ← stream (← g "err") }

def which (j : Json) : D Which := do
  match ← str j with
  | "out" => pure .out
  | "err" => pure .err
  | w => throw s!"unknown stream {w}"

def select (j : Json) : D Select := do
  match ← kind j with
  | "whole" => let _ ← obj j ["kind"]; pure .whole
  | "firstLine" => let _ ← obj j ["kind"]; pure .firstLine
  | "lastWith" =>
    let g ← obj j ["kind", "prefix", "marker"]
    return .lastWith (← hex (← g "prefix")) (← opt hex (← g "marker"))
  | k => throw s!"unknown select {k}"

def test (j : Json) : D Test := do
  match ← kind j with
  | "eq" =>
    let g ← obj j ["kind", "stream", "select", "literal"]
    return .eq (← which (← g "stream")) (← select (← g "select")) (← hex (← g "literal"))
  | "prefixAny" =>
    let g ← obj j ["kind", "stream", "select", "literals"]
    return .prefixAny (← which (← g "stream")) (← select (← g "select"))
      (← list hex (← g "literals"))
  | "digitsBetween" =>
    let g ← obj j ["kind", "stream", "select", "pre", "suf"]
    return .digitsBetween (← which (← g "stream")) (← select (← g "select")) (← hex (← g "pre"))
      (← hex (← g "suf"))
  | "complete" => let g ← obj j ["kind", "stream"]; return .complete (← which (← g "stream"))
  | "regex" =>
    let g ← obj j ["kind", "stream", "pattern"]
    return .regex (← which (← g "stream")) (← str (← g "pattern"))
  | k => throw s!"unknown test {k}"

def source (j : Json) : D Source := do
  match ← kind j with
  | "none" => let _ ← obj j ["kind"]; pure .none
  | "select" =>
    let g ← obj j ["kind", "stream", "select"]
    return .select (← which (← g "stream")) (← select (← g "select"))
  | "capture" =>
    let g ← obj j ["kind", "stream", "pattern"]
    return .capture (← which (← g "stream")) (← str (← g "pattern"))
  | k => throw s!"unknown source {k}"

def detail (j : Json) : D Detail := do
  let g ← obj j ["source", "cutLast", "cap"]
  return { source := ← source (← g "source"), cutLast := some (← str (← g "cutLast")),
           cap := ← opt nat (← g "cap") }

def yields (j : Json) : D Yield := do
  match ← kind j with
  | "decline" => let g ← obj j ["kind", "detail"]; return .decline (← detail (← g "detail"))
  | k => do
    let _ ← obj j ["kind"]
    match k with
    | "accept" => pure .accept
    | "reject" => pure .reject
    | "crash" => pure .crash
    | _ => throw s!"unknown yield {k}"

def rule (j : Json) : D Rule := do
  let g ← obj j ["exits", "tests", "yields"]
  return { exits := ← list nat (← g "exits"), tests := ← list test (← g "tests"),
           yields := ← yields (← g "yields") }

/-- A finite search: the first entry for the pattern + the whole stream's bytes. -/
def table (j : Json) : D Search := do
  let es ← list (fun e => do
    let g ← obj e ["pattern", "bytes", "capture"]
    return (← str (← g "pattern"), ← hex (← g "bytes"), ← str (← g "capture"))) j
  return fun pat b => (es.find? fun e => e.1 == pat && e.2.1 == b).map (·.2.2)

/-- One row's verdict: `none` = pass, else what differs. -/
def grade (file : String) (input expected : Json) : D (Option String) := do
  match file with
  | "policy" =>
    let g ← obj input ["policy", "selected", "runs"]
    let got := Policy.eval (← policy (← g "policy")) (← list str (← g "selected"))
      (← list kernelRun (← g "runs"))
    let want ← bool expected
    return if got == want then none else some s!"Policy.eval = {got}, expected {want}"
  | "coverage" =>
    let g ← obj input ["selected", "bad", "known", "runs"]
    let got := covered (← list str (← g "selected")) (← list str (← g "bad"))
      (← list pair (← g "known")) (← list canaryRun (← g "runs"))
    let want ← bool expected
    return if got == want then none else some s!"covered = {got}, expected {want}"
  | _ =>
    let (o, rs, re) ← match input with
      | .obj kvs =>
        if kvs.any (·.1 == "search") then do
          let g ← obj input ["obs", "rules", "search"]
          pure (← obs (← g "obs"), ← list rule (← g "rules"), ← table (← g "search"))
        else do
          let g ← obj input ["obs", "rules"]
          pure (← obs (← g "obs"), ← list rule (← g "rules"), Regex.searchBytes)
      | _ => throw "object expected"
    let got := classify re rs o
    let want ← opt status expected
    return if got == want then none else some s!"classify = {repr got}, expected {repr want}"

/-- The vector files + their pinned row counts. -/
def files : List (String × Nat) := [("policy", 90), ("coverage", 40), ("rules", 139)]

/-- The vectors' directory: below the working directory (`lake test` at the package root), else
beside the test driver's build. -/
def dir : IO System.FilePath := do
  let here : System.FilePath := "FvaRecheckTest" / "Accept"
  if ← here.isDir then return here
  return (← IO.appDir) / ".." / ".." / ".." / "FvaRecheckTest" / "Accept"

/-- Every row of every file; the count of failures (setup errors included). -/
def run : IO Nat := do
  let d ← dir
  let mut failed := 0
  let mut ids : Std.HashSet String := {}
  let mut total := 0
  for (f, pin) in files do
    let path := d / (f ++ ".jsonl")
    unless ← path.pathExists do
      IO.println s!"FAIL {path}: missing"
      failed := failed + 1
      continue
    let text ← IO.FS.readFile path
    let ls := text.splitOn "\n"
    let ls := if ls.getLast? == some "" then ls.dropLast else ls
    if ls.length != pin then
      IO.println s!"FAIL {f}.jsonl: {ls.length} rows, pinned {pin}"
      failed := failed + 1
    for (l, n) in ls.zipIdx 1 do
      total := total + 1
      let r : D (String × Option String) := do
        let j ← Json.parse l
        let g ← obj j ["id", "unit", "clause", "input", "expected"]
        let id ← str (← g "id")
        let _ ← str (← g "unit")
        let _ ← str (← g "clause")
        return (id, ← grade f (← g "input") (← g "expected"))
      match r with
      | .error e =>
        IO.println s!"FAIL {f}.jsonl:{n}: {e}"
        failed := failed + 1
      | .ok (id, verdict) =>
        if ids.contains id then
          IO.println s!"FAIL {id}: repeated id"
          failed := failed + 1
        ids := ids.insert id
        if let some why := verdict then
          IO.println s!"FAIL {id}: {why}"
          failed := failed + 1
  IO.println s!"Accept: {total} vectors, {failed} failed"
  return failed

end FvaRecheckTest.Accept
