import FvaRecheckTest.Tables
import FvaRecheckTest.Oracle.SelfCheck

/-! Spike S (contract `docs/contracts/U38-recheck.md`): C13's rule tables through `classify`
against tester-9's ports of each tool's classifier (written blind to the tables), over its named
and generated vectors. The oracle answer is first adjusted by the recorded departures (each
counted); any other disagreement is a table or DSL defect. -/

namespace FvaRecheckTest.Spike

open FvaRecheck (classify Status)

def toEnd : Oracle.End → FvaRecheck.End
  | .exited n => .exited n
  | .timedOut => .timedOut
  | .setup m => .setup m
  | .protocol m => .protocol m

def toObs (o : Oracle.Obs) : FvaRecheck.Obs :=
  { «end» := toEnd o.«end», out := ⟨o.out.data.toList, o.outComplete⟩,
    err := ⟨o.err.data.toList, o.errComplete⟩ }

def asExpect : Option Status → Oracle.Expect
  | none => .infra
  | some .accept => .status "accept" ""
  | some .reject => .status "reject" ""
  | some (.decline d) => .status "decline" d
  | some .crash => .status "crash" ""
  | some .timeout => .status "timeout" ""

def word : Oracle.Expect → String
  | .infra => "infra"
  | .ioError => "ioError"
  | .status w _ => w

/-- The package's answer under `rules`. -/
def mine (rules : List FvaRecheck.Rule) (o : Oracle.Obs) : Oracle.Expect :=
  asExpect (classify FvaRecheck.Regex.searchBytes rules (toObs o))

/-- Bytes re-encoded as the package's text (UTF-8 when valid, else byte → code point). -/
def asText (b : ByteArray) : ByteArray := (FvaRecheck.text b.data.toList).toUTF8

def invalid (b : ByteArray) : Bool := (String.fromUTF8? b).isNone

/-- The oracle's answer under the recorded departures, with the departures that applied. -/
def adjusted (oracle : Oracle.Obs → Oracle.Expect) (tool kernel : String) (o0 : Oracle.Obs) :
    Oracle.Expect × List String := Id.run do
  let mut ds : List String := []
  let mut o := o0
  -- lean4lean output that is not UTF-8: the package reads its bytes (fva: an IO error)
  if tool == "fva" && kernel == "lean4lean" && invalid o.out then
    o := { o with out := asText o.out }
    ds := ds ++ ["fva-utf8"]
  let mut e := oracle o
  match tool, o.«end» with
  | "fva", .exited n =>
    -- the deadline is the supervisor's record: a kernel's own exit 124 or 137 is a crash
    if n == 124 || n == 137 then
      e := .status "crash" ""
      ds := ds ++ ["fva-rc124/137"]
    -- a decline read from the final line needs the whole output
    else if kernel == "lean4lean" && n == 1 && !o.outComplete && word e == "decline" then
      e := .status "reject" ""
      ds := ds ++ ["fva-incomplete"]
  | "fvapi", .exited _ =>
    if !o.errComplete && word e == "decline" then
      e := .status "crash" ""
      ds := ds ++ ["fvapi-incomplete"]
  | _, _ => pure ()
  return (e, ds)

/-- fva's old status has no detail: compare its words alone. -/
def agree (tool : String) (want got : Oracle.Expect) : Bool :=
  if tool == "fva" then word want == word got else want == got

def clip (b : ByteArray) : String :=
  let cs := (FvaRecheck.text b.data.toList).toList
  if cs.length ≤ 160 then String.ofList cs else String.ofList (cs.take 160) ++ "…"

def showObs (o : Oracle.Obs) : String :=
  let e := match o.«end» with
    | .exited n => s!"exit {n}"
    | .timedOut => "timedOut"
    | .setup m => s!"setup {m}"
    | .protocol m => s!"protocol {m}"
  let cutOut := if o.outComplete then "" else "(cut)"
  let cutErr := if o.errComplete then "" else "(cut)"
  s!"[{e}; out{cutOut} {repr (clip o.out)}; err{cutErr} {repr (clip o.err)}]"

def bump (xs : List (String × Nat)) (k : String) : List (String × Nat) :=
  if xs.any (·.1 == k) then xs.map fun (a, c) => if a == k then (a, c + 1) else (a, c)
  else xs ++ [(k, 1)]

/-- One comparison group: returns its disagreements. -/
def check (label : String) (cases : List Oracle.Vector)
    (rulesFor : String → String → List FvaRecheck.Rule)
    (oracleFor : String → String → Oracle.Obs → Oracle.Expect) : IO Nat := do
  let mut n := 0
  let mut ok := 0
  let mut deps : List (String × Nat) := []
  let mut words : List (String × Nat) := []
  let mut bad : Array String := #[]
  for v in cases do
    let (want, ds) := adjusted (oracleFor v.tool v.kernel) v.tool v.kernel v.obs
    let got := mine (rulesFor v.tool v.kernel) v.obs
    n := n + 1
    deps := ds.foldl bump deps
    words := bump words (word got)
    let raw := oracleFor v.tool v.kernel v.obs
    let msg := (s!"{v.tool}/{v.kernel} {v.name} {showObs v.obs}: oracle {repr want} (raw " ++
        s!"{repr raw}), package {repr got}")
    if agree v.tool want got then ok := ok + 1 else bad := bad.push msg
  IO.println (s!"SPIKE| {label}: {n} vectors, {ok} agree, {bad.size} disagree; package statuses " ++
      s!"{words}; departures {deps}")
  for b in bad.toList.take 12 do IO.println s!"SPIKE|   {b}"
  (← IO.getStdout).flush
  return bad.size

def toMapped : Tables.Mapped → Oracle.Fvapi.Mapped
  | .accept => .accept
  | .reject => .reject
  | .decline => .decline

/-- fvapi status maps with decline entries (none ships today), through `fvapiOf` and the oracle's
`adaptStatus`: duplicate codes, a code above 128, a blank capture, absent patterns. -/
def customSpecs : List (String × List (Nat × Tables.Mapped) × Option String × Option String) :=
  [("decline-2", [(0, .accept), (1, .reject), (2, .decline)],
      some "unknown constant '?([A-Za-z0-9_.']+)", some "deep recursion detected"),
   ("dup-first", [(0, .accept), (1, .decline), (3, .reject), (1, .accept)],
      some "constant (.*)", none),
   ("high-code", [(2, .decline), (0, .accept), (200, .accept)], none, some "recursion"),
   ("decline-1", [(1, .decline), (0, .accept)], some "(unknown) constant",
      some "deep recursion detected"),
   ("blank-capture", [(1, .decline)], some "constant( *)", none)]

/-- Every pattern the tables and custom maps use. -/
def patterns : List String :=
  (Tables.fvapiProfile.flatMap fun (_, _, d, c) => d.toList ++ c.toList) ++
    customSpecs.flatMap fun (_, _, d, c) => d.toList ++ c.toList

def vectors : List Oracle.Vector :=
  Oracle.named ++ Oracle.generated Oracle.vectorSeed Oracle.vectorsPerTool

def run : IO Nat := do
  let mut bad := 0
  for p in patterns do
    if let .error e := FvaRecheck.Regex.compile p then
      IO.println s!"SPIKE| pattern {repr p} does not compile: {e}"
      bad := bad + 1
  for tool in ["fva", "fvdep", "fvapi"] do
    bad := bad + (← check s!"{tool} (named + generated)" (vectors.filter (·.tool == tool))
      Tables.rules fun t k o => Oracle.expected ⟨t, k, "", o⟩)
  let api := vectors.filter (·.tool == "fvapi")
  for (label, m, d, c) in customSpecs do
    let spec : Oracle.Fvapi.KernelSpec := ⟨m.map fun (code, x) => (code, toMapped x), d, c⟩
    bad := bad + (← check s!"fvapi map {label}" api (fun _ _ => Tables.fvapiOf m d c)
      fun _ _ => Oracle.Fvapi.runStatus spec)
  return bad

end FvaRecheckTest.Spike
