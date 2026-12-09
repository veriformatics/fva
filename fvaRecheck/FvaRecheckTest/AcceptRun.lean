import FvaRecheck
import FvaRecheckTest.Accept

/-! tester-11's U40 vectors (grammar `Accept/schema.txt`, U40 section): validation, records,
streams, provenance, identity, the runner + canary cache (real fixture files under a private root,
real hashing + copying, a scripted launcher that counts), matrix, bundle. Fail closed like
`Accept`: a row that does not decode, a repeated id or a file off its pinned row count = a
failure. -/

namespace FvaRecheckTest.AcceptRun

open FvaRecheck FvaRecheckTest.Accept

/-- `@root` at the start of a path → the row's private root. -/
def subst (root s : String) : String :=
  if s.startsWith "@root" then root ++ String.ofList (s.toList.drop 5) else s

def natStr (j : Json) : D Nat := do
  match (← str j).toNat? with
  | some n => pure n
  | none => throw "decimal natural number expected"

def bytes (j : Json) : D ByteArray := return ⟨(← hex j).toArray⟩

def loc (root : String) (j : Json) : D Loc := do
  let g ← obj j ["kind", "path"]
  let p ← str (← g "path")
  match ← str (← g "kind") with
  | "sysrootRelative" => pure (.sysroot p)
  | "absolute" => pure (.absolute (subst root p))
  | k => throw s!"unknown path kind {k}"

def piece (j : Json) : D Piece := do
  match ← kind j with
  | "lit" => let g ← obj j ["kind", "value"]; return .lit (← str (← g "value"))
  | "exportPath" => let _ ← obj j ["kind"]; return .exportPath
  | "configPath" => let _ ← obj j ["kind"]; return .configPath
  | k => throw s!"unknown piece {k}"

def limits (j : Json) : D Limits := do
  let g ← obj j ["deadlineMs", "graceMs", "asBytes", "stack", "outputBytes", "keepBytes",
    "tmpBytes"]
  let stack ← match ← str (← g "stack") with
    | "default" => pure Stack.default
    | "unlimited" => pure Stack.unlimited
    | s => throw s!"unknown stack {s}"
  pure
    { deadlineMs := ← natStr (← g "deadlineMs"), graceMs := ← opt natStr (← g "graceMs"),
      asBytes := ← natStr (← g "asBytes"), stack, outputBytes := ← natStr (← g "outputBytes"),
      keepBytes := ← natStr (← g "keepBytes"), tmpBytes := ← natStr (← g "tmpBytes") }

/-- A detail whose `cutLast` is a string or null (U40) — U39's grammar always gives a string. -/
def detail' (j : Json) : D Detail := do
  let g ← obj j ["source", "cutLast", "cap"]
  pure
    { source := ← source (← g "source"), cutLast := ← opt str (← g "cutLast"),
      cap := ← opt nat (← g "cap") }

def rule' (j : Json) : D Rule := do
  let g ← obj j ["exits", "tests", "yields"]
  let y ← g "yields"
  let yields ← match ← kind y with
    | "decline" => do
      let h ← obj y ["kind", "detail"]
      pure (Yield.decline (← detail' (← h "detail")))
    | _ => yields y
  return { exits := ← list nat (← g "exits"), tests := ← list test (← g "tests"), yields }

def capture (j : Json) : D Capture := do
  match ← str j with
  | "split" => pure .split
  | "merged" => pure .merged
  | c => throw s!"unknown capture {c}"

def mode (j : Json) : D Mode := do
  match ← str j with
  | "full" => pure .full
  | "nested" => pure .nested
  | "noNet" => pure .noNet
  | "off" => pure .off
  | m => throw s!"unknown mode {m}"

def kernel (root : String) (j : Json) : D Kernel := do
  let g ← obj j ["id", "lineage", "exe", "pins", "argv", "config", "env", "capture", "proof",
    "canary", "rules"]
  let pins ← list (fun p => do
    let h ← obj p ["path", "sha256"]
    return (← loc root (← h "path"), ← str (← h "sha256"))) (← g "pins")
  pure
    { id := ← str (← g "id"), lineage := ← str (← g "lineage"), exe := ← loc root (← g "exe"), pins,
      argv := ← list (list piece) (← g "argv"), config := ← opt (list piece) (← g "config"),
      env := ← list pair (← g "env"), capture := ← capture (← g "capture"),
      proof := ← limits (← g "proof"), canary := ← limits (← g "canary"),
      rules := ← list rule' (← g "rules") }

def request (root : String) (j : Json) : D Request := do
  let g ← obj j ["sysroot", "profile", "selected", "export", "policy", "canaries", "mode", "work"]
  let p ← obj (← g "profile") ["kernels", "proofJobs", "canaryJobs"]
  let exportFile ← opt (fun e => do
    let h ← obj e ["path", "sha256"]
    return ({ path := subst root (← str (← h "path")), sha256 := ← str (← h "sha256") } : Given))
    (← g "export")
  let canaries ← opt (fun c => do
    let h ← obj c ["files", "known", "cache"]
    let files ← list (fun f => do
      let i ← obj f ["name", "sha256", "path"]
      return (
        { name := ← str (← i "name"), sha256 := ← str (← i "sha256"),
          path := subst root (← str (← i "path")) } : CanaryFile)) (← h "files")
    return (
      { files, known := ← list pair (← h "known"),
        cache := (← opt str (← h "cache")).map (subst root) } : Canaries)) (← g "canaries")
  pure
    { sysroot := subst root (← str (← g "sysroot")),
      profile := { kernels := ← list (kernel root) (← p "kernels"),
                   proofJobs := ← nat (← p "proofJobs"), canaryJobs := ← nat (← p "canaryJobs") },
      selected := ← list str (← g "selected"), exportFile, policy := ← policy (← g "policy"),
      canaries, mode := ← mode (← g "mode"), work := subst root (← str (← g "work")) }

/-- An end, with or without its message. -/
def end' (j : Json) : D End := do
  match ← kind j with
  | "exited" => return .exited (← nat ((j.get? "code").getD .null))
  | "timedOut" => return .timedOut
  | "setup" => return .setup ((((j.get? "message").bind Json.str?)).getD "")
  | "protocol" => return .protocol ((((j.get? "message").bind Json.str?)).getD "")
  | k => throw s!"unknown end {k}"

def endKind : End → String
  | .exited _ => "exited"
  | .timedOut => "timedOut"
  | .setup _ => "setup"
  | .protocol _ => "protocol"

def phase (j : Json) : D Phase := do
  match ← kind j with
  | "proof" => let _ ← obj j ["kind"]; return .proof
  | "canary" => let g ← obj j ["kind", "name"]; return .canary (← str (← g "name"))
  | k => throw s!"unknown phase {k}"

def kept (j : Json) : D Kept := do
  let g ← obj j ["bytes", "total", "complete"]
  pure
    { bytes := ← bytes (← g "bytes"), total := ← nat (← g "total"),
      complete := ← bool (← g "complete") }

def provenance (j : Json) : D Provenance := do
  match ← kind j with
  | "rule" => let g ← obj j ["kind", "index"]; return .rule (← nat (← g "index"))
  | "noRule" => return .noRule
  | "above128" => return .above128
  | "end" => let g ← obj j ["kind", "end"]; return .ended (← str (← g "end"))
  | k => throw s!"unknown provenance {k}"

def prepared (j : Json) : D (Prepared × String) := do
  let g ← obj j ["runnerVersion", "sourceKey", "kernel", "lineage", "exe", "pins", "argv",
    "configBytes", "env", "limits", "capture", "mode", "launcher", "rules", "canarySha256"]
  let pins ← list (fun p => do
    let h ← obj p ["path", "sha256"]
    return (← str (← h "path"), ← str (← h "sha256"))) (← g "pins")
  let launcher ← list (fun t => do
    let h ← obj t ["name", "path", "version", "sha256"]
    return (
      { name := ← str (← h "name"), path := ← str (← h "path"), version := ← str (← h "version"),
        sha256 := ← str (← h "sha256") } : ToolInfo)) (← g "launcher")
  let p : Prepared :=
    { runnerVersion := ← str (← g "runnerVersion"), sourceKey := ← str (← g "sourceKey"),
      kernel := ← str (← g "kernel"), lineage := ← str (← g "lineage"), exe := ← str (← g "exe"),
      pins, argv := ← list str (← g "argv"), configBytes := ← opt bytes (← g "configBytes"),
      env := ← list pair (← g "env"), limits := ← limits (← g "limits"),
      capture := ← capture (← g "capture"), mode := ← mode (← g "mode"), launcher,
      rules := ← list rule' (← g "rules") }
  return (p, ← str (← g "canarySha256"))

/-- The rules the records + stream vectors grade by: 0 → accept, 1 → reject, 2 → decline "". -/
def plainRules : List Rule :=
  [ { exits := [0], tests := [],
      yields := .accept }, { exits := [1], tests := [], yields := .reject },
   { exits := [2], tests := [], yields := .decline { source := .none } }]

def eqOr (what : String) {α : Type} [BEq α] [Repr α] (got want : α) : Option String :=
  if got == want then none else some s!"{what} = {repr got}, expected {repr want}"

/-- The first difference. -/
def firstOf : List (Option String) → Option String
  | [] => none
  | some w :: _ => some w
  | none :: rest => firstOf rest

def gradeRecords (input expected : Json) : D (Option String) := do
  let g ← obj input ["supervisorRc", "STATUS", "SUP", "ERR"]
  let e := endOf (← nat (← g "supervisorRc")) (← bytes (← g "STATUS")) (← bytes (← g "SUP"))
    (← bytes (← g "ERR"))
  let st := classify Regex.searchBytes plainRules { «end» := e, out := ⟨[], true⟩, err := ⟨[],
                                                    true⟩ }
  let x ← g "supervisorRc" -- keep the decoder strict above; expected below
  let _ := x
  let wantEnd ← expected.get? "end" |>.elim (throw "end expected") pure
  let wantKind ← kind wantEnd
  let wantStatus ← opt status ((expected.get? "status").getD .null)
  let msg := match e with
    | .setup m | .protocol m => m
    | _ => ""
  let codeOk := match e, wantEnd.get? "code" with
    | .exited n, some c => c.nat? == some n
    | _, none => true
    | _, _ => false
  return firstOf [eqOr "end" (endKind e) wantKind, if codeOk then none else some s!"end {repr e}",
    eqOr "status" st wantStatus,
    match (expected.get? "messageEquals").bind Json.str? with
    | some m => eqOr "message" msg m
    | none => none,
    match (expected.get? "messageContains").bind Json.str? with
    | some m => if (msg.splitOn m).length > 1 then none else some s!"message {msg} lacks {m}"
    | none => none]

def keptJson (k : Kept) (j : Json) : D (Option String) := do
  let w ← kept j
  return firstOf [eqOr "bytes" k.bytes.toList w.bytes.toList, eqOr "total" k.total w.total,
    eqOr "complete" k.complete w.complete]

def gradeStream (input expected : Json) : D (Option String) := do
  let g ← obj input ["out", "err", "keepBytes", "outputBytes", "capture"]
  let keep ← nat (← g "keepBytes")
  let cap ← nat (← g "outputBytes")
  let ob ← bytes (← g "out")
  let eb ← bytes (← g "err")
  let out := Kept.of ob ob.size keep cap
  let err := match ← capture (← g "capture") with
    | .merged => Kept.none
    | .split => Kept.of eb eb.size keep cap
  let x ← obj expected ["out", "err"]
  return firstOf [← keptJson out (← x "out"), ← keptJson err (← x "err")]

def gradeProvenance (input expected : Json) : D (Option String) := do
  let g ← obj input ["obs", "rules"]
  let (st, pv) := classifyWhy Regex.searchBytes (← list rule' (← g "rules")) (← obs (← g "obs"))
  let x ← obj expected ["status", "provenance"]
  return firstOf [eqOr "status" st (← opt status (← x "status")),
    eqOr "provenance" pv (← provenance (← x "provenance")),
    eqOr "classify" st
      (classify Regex.searchBytes (← list rule' (← g "rules")) (← obs (← g "obs")))]

def gradeIdentity (input expected : Json) : D (Option String) := do
  let g ← obj input ["left", "right"]
  let (l, lc) ← prepared (← g "left")
  let (r, rc) ← prepared (← g "right")
  let x ← obj expected ["sameIdentity", "sameCacheKey"]
  return firstOf [eqOr "sameIdentity" (l.identity == r.identity) (← bool (← x "sameIdentity")),
    eqOr "sameCacheKey" (cacheKey l.identity lc == cacheKey r.identity rc)
      (← bool (← x "sameCacheKey"))]

def problemOf (j : Json) : D Problem := do
  let g ← obj j ["scope", "code", "subject"]
  pure
    { scope := ← str (← g "scope"), code := ← str (← g "code"), subject := ← str (← g "subject") }

/-- A problem's place in the required order: its group, then a kernel problem's kernel. -/
def rank (r : Request) (p : Problem) : Nat × Nat :=
  let g := match p.scope with
    | "profile" => 0
    | "kernel" => 1
    | "selection" => 2
    | "policy" => 3
    | "export" => 4
    | "canaries" => 5
    | _ => 6
  let kid := if p.code == "kernel-id" || p.code == "kernel-id-duplicate" then p.subject
    else String.ofList (p.subject.toList.takeWhile (· != ':'))
  (g, if g == 1 then (r.profile.kernels.findIdx? (·.id == kid)).getD 0 else 0)

def sorted (r : Request) : List Problem → Bool
  | a :: b :: t =>
    let (x, y) := (rank r a, rank r b)
    (x.1 < y.1 || (x.1 == y.1 && x.2 ≤ y.2)) && sorted r (b :: t)
  | _ => true

def key (p : Problem) : String := s!"{p.scope}|{p.code}|{p.subject}"

/-- A tool set for scripted runs (never launched). -/
def fixtureTools : Tools :=
  let t (n : String) : ToolInfo :=
    { name := n, path := s!"/fixture/tools/{n}", version := s!"{n} fixture",
      sha256 := String.ofList (List.replicate 64 '0') }
 { bash := t "bash", env := t "env", timeout := t "timeout", prlimit := t "prlimit",
   hash := t "sha256sum", bwrap := some (t "bwrap") }

/-- The scripted launcher's counters + record. -/
structure Spy where
  launches : IO.Ref Nat
  cacheReads : IO.Ref Nat
  cacheWrites : IO.Ref Nat
  lastWrite : IO.Ref (Option System.FilePath)
  hashes : IO.Ref (List String)
  proofCopies : IO.Ref Nat
  canaryCopies : IO.Ref Nat
  unexpected : IO.Ref (List String)
  launched : IO.Ref (List Invocation)

def Spy.new : IO Spy := do
  pure
    { launches := ← IO.mkRef 0, cacheReads := ← IO.mkRef 0, cacheWrites := ← IO.mkRef 0,
      lastWrite := ← IO.mkRef none, hashes := ← IO.mkRef [], proofCopies := ← IO.mkRef 0,
      canaryCopies := ← IO.mkRef 0, unexpected := ← IO.mkRef [], launched := ← IO.mkRef [] }

/-- A reply: the observation (or a launch failure) for a (phase, kernel). -/
abbrev Reply := Phase × String × Except String Observation

def reply (j : Json) : D Reply := do
  match j.get? "error" with
  | some e =>
    let g ← obj j ["phase", "kernel", "error"]
    return (← phase (← g "phase"), ← str (← g "kernel"), .error (← str e))
  | none =>
    let g ← obj j ["phase", "kernel", "observation"]
    let o ← obj (← g "observation") ["kernel", "lineage", "end", "out", "err", "wallMs"]
    return (← phase (← g "phase"), ← str (← g "kernel"),
      .ok { «end» := ← end' (← o "end"), out := ← kept (← o "out"), err := ← kept (← o "err"),
            wallMs := ← nat (← o "wallMs") })

/-- The scripted effects: real hashing, copying + cache IO (faults injected at a path), a launch
answered from `replies` alone. -/
def spyEffects (s : Spy) (replies : List Reply) (exportPath : Option String)
    (fault : Option (String × String)) (stage : String := "") (shas : List String := []) :
    Effects where
  hash p := do
    s.hashes.modify (p.toString :: ·)
    if fault == some ("hash-error", p.toString) then return .error "planted hash failure"
    hashWith "sha256sum" p
  copy src dst := do
    if some src.toString == exportPath then s.proofCopies.modify (· + 1)
    else s.canaryCopies.modify (· + 1)
    if fault == some ("stage-copy-error", src.toString) then return .error "planted copy failure"
    copyFile src dst
  cacheRead p := do
    s.cacheReads.modify (· + 1)
    (Effects.real fixtureTools).cacheRead p
  cacheWrite p b := do
    s.cacheWrites.modify (· + 1)
    s.lastWrite.set (some p)
    (Effects.real fixtureTools).cacheWrite p b
  launch inv := do
    s.launches.modify (· + 1)
    s.launched.modify (inv :: ·)
    -- the kernel reads the staged copy (under the run's stage, a requested digest), never the
    -- caller's file
    let staged := (← hashWith "sha256sum" inv.input).toOption.any shas.contains
    unless inv.input.toString.startsWith (stage ++ "/") && staged do
      s.unexpected.modify (s!"{inv.kernel.id}: input {inv.input} is no staged copy" :: ·)
    match replies.find? (fun (ph, k, _) => ph == inv.phase && k == inv.kernel.id) with
    | some (_, _, r) => return r
    | none =>
      s.unexpected.modify (s!"{inv.kernel.id}@{repr inv.phase}" :: ·)
      return .error "unexpected launch"

/-- Under a row's root: write a step's fixture files, delete the earlier ones it omits. -/
def placeFiles (root : String) (prev : List String) (files : Json) : IO (List String) := do
  let fs ← IO.ofExcept (list (fun f => do
    let g ← obj f ["path", "bytes", "executable"]
    return (subst root (← str (← g "path")), ← bytes (← g "bytes"),
      ← bool (← g "executable"))) files)
  for p in prev do
    unless fs.any (·.1 == p) do
      if ← (p : System.FilePath).pathExists then IO.FS.removeFile p
  for (p, b, x) in fs do
    let fp : System.FilePath := p
    if let some d := fp.parent then IO.FS.createDirAll d
    IO.FS.writeBinFile fp b
    IO.setAccessRights fp { user := { read := true, write := true, execution := x } }
  return fs.map (·.1)

def statusJson (s : Option Status) : String := match s with
  | none => "null"
  | some .accept => "accept"
  | some .reject => "reject"
  | some (.decline d) => s!"decline {repr d}"
  | some .crash => "crash"
  | some .timeout => "timeout"

/-- An attempt as the vectors project it. -/
def attemptKey (ph : Phase) (k source : String) (s : Option Status) : String :=
  s!"{repr ph}/{k}/{source}/{statusJson s}"

def projAttempts (as : List Attempt) : List String :=
  as.map fun a =>
    attemptKey a.phase a.kernel (match a.origin with | .cached => "cached" | _ => "run") a.status

def wantAttempts (j : Json) : D (List String) := list (fun a => do
  let g ← obj a ["phase", "kernel", "source", "status"]
  return attemptKey (← phase (← g "phase")) (← str (← g "kernel")) (← str (← g "source"))
    (← opt status (← g "status"))) j

def causeKey (root : String) (j : Json) : D String := do
  let kind' ← str ((j.get? "kind").getD .null)
  let k := ((j.get? "kernel").bind Json.str?).getD "-"
  let ph ← match j.get? "phase" with
    | some p => do pure (repr (← phase p)).pretty
    | none => pure "-"
  let path := (((j.get? "path").bind Json.str?).map (subst root)).getD "-"
  return s!"{kind'}/{k}/{ph}/{path}"

def actualCauseKey (c : Cause) (withPhase withPath : Bool) : String :=
  let ph := if withPhase then (c.phase.map fun p => (repr p).pretty).getD "-" else "-"
  s!"{c.kind.name}/{c.kernel.getD "-"}/{ph}/{if withPath then c.path.getD "-" else "-"}"

/-- The rendering check: the launched invocation of `k` against its relations; the staged config
file's sha256 (on disk after the run) = the attempt's recorded config digest. -/
def checkRendering (invs : List Invocation) (attempts : List Attempt) (j : Json) :
    IO (Option String) := do
  let g ← IO.ofExcept (obj j ["kernel", "argCount", "argvRelations", "configRelation",
    "configDigestMatchesRenderedBytes", "pathsStageRelative"])
  let k ← IO.ofExcept (str (← IO.ofExcept (g "kernel")))
  let some inv := invs.find? (·.kernel.id == k) | return some s!"no launch of {k}"
  let (ep, cp) := paths k (some inv.mode)
  let rel (s : String) : String := (s.replace cp "<config>").replace ep "<export>"
  let cfg := (inv.configBytes.bind fun b => String.fromUTF8? b).getD ""
  let onDisk ← match inv.config with
    | some p => do pure (← hashWith "sha256sum" p).toOption
    | none => pure none
  let recorded := (attempts.find? fun a => a.kernel == k && a.phase == .proof).bind (·.configSha)
  let argCount ← IO.ofExcept (nat (← IO.ofExcept (g "argCount")))
  return firstOf [eqOr "argCount" inv.argv.length argCount,
    eqOr "argv" (inv.argv.map rel) (← IO.ofExcept (list str (← IO.ofExcept (g "argvRelations")))),
    eqOr "config" (rel cfg) (← IO.ofExcept (str (← IO.ofExcept (g "configRelation")))),
    eqOr "configDigest" (onDisk.isSome && onDisk == recorded)
      (← IO.ofExcept (bool (← IO.ofExcept (g "configDigestMatchesRenderedBytes")))),
    eqOr "stageRelative" (!ep.startsWith "/" && !cp.startsWith "/")
      (← IO.ofExcept (bool (← IO.ofExcept (g "pathsStageRelative"))))]

/-- Mutate the cache record the previous step wrote. -/
def mutateCache (s : Spy) (how : String) : IO Unit := do
  let some p ← s.lastWrite.get | throw (IO.userError "no cache record to mutate")
  let key := p.fileName.getD ""
  let b ← IO.FS.readBinFile p
  let st := (Cache.decode key b).getD .reject
  let nb := match how with
    | "malformed" => "not a cache record\n".toUTF8
    | "partial" => b.extract 0 (b.size / 2)
    | "otherVersion" => Cache.encodeWith (Cache.version + 1) key st
    | _ => Cache.encode (key ++ "-other") st
  IO.FS.writeBinFile p nb

/-- One runner/cache row: its steps in order, each graded against its expected projection. -/
def gradeSteps (root : String) (input expected : Json) : IO (Option String) := do
  let steps ← IO.ofExcept (obj input ["steps"] >>= (· "steps") >>= list pure)
  let wants ← IO.ofExcept (list pure expected)
  unless steps.length == wants.length do return some "step count differs from expected"
  let mut prev : List String := []
  let mut spyPrev : Option Spy := none
  for (step, n) in steps.zipIdx do
    let want := wants[n]!
    let s ← Spy.new
    if let some m := step.get? "cacheMutation" then
      let some ps := spyPrev | return some "a mutation with no earlier step"
      mutateCache ps (← IO.ofExcept (str m))
    prev ← placeFiles root prev (← IO.ofExcept (match step.get? "files" with
      | some f => pure f
      | none => throw "files expected"))
    let req ← IO.ofExcept (request root ((step.get? "request").getD .null))
    let replies ← IO.ofExcept (list reply ((step.get? "replies").getD (.arr [])))
    let fault ← IO.ofExcept (opt (fun f => do
      let g ← obj f ["kind", "path"]; return (← str (← g "kind"), subst root (← str (← g "path"))))
      ((step.get? "fault").getD .null))
    let shas := req.exportFile.toList.map (·.sha256) ++
      ((req.canaries.map (·.files)).getD []).map (·.sha256)
    let stage := (((req.work : System.FilePath) / "fvaRecheck" / "stage").toString)
    let o ← recheck req fixtureTools
      (spyEffects s replies (req.exportFile.map (·.path)) fault stage shas)
    spyPrev := some s
    if !(← s.unexpected.get).isEmpty then
      return some s!"step {n}: unexpected launches {← s.unexpected.get}"
    let (kindW, attempts, causes, pass, covered) := match o with
      | .invalid _ => ("invalid", [], [], none, none)
      | .infra cs as _ => ("infra", as, cs, none, none)
      | .checked as p c _ => ("checked", as, [], some p, some c)
    let wk ← IO.ofExcept (str ((want.get? "outcome").getD .null))
    let mut diffs : List (Option String) := [eqOr "outcome" kindW wk]
    if let some wa := want.get? "attempts" then
      diffs := diffs ++ [eqOr "attempts" (projAttempts attempts) (← IO.ofExcept (wantAttempts wa))]
    if let some wc := want.get? "causes" then
      let wcs ← IO.ofExcept (list pure wc)
      let wkeys ← IO.ofExcept (wcs.mapM (causeKey root))
      let akeys := causes.zip wcs |>.map fun (c, w) =>
        actualCauseKey c (w.get? "phase" |>.isSome) (w.get? "path" |>.isSome)
      let got := if causes.length == wcs.length then akeys
        else causes.map (actualCauseKey · true true)
      diffs := diffs ++ [eqOr "causes" got wkeys]
    if let some wp := want.get? "pass" then
      diffs := diffs ++ [eqOr "pass" pass (some (← IO.ofExcept (bool wp)))]
    if let some wc := want.get? "covered" then
      diffs := diffs ++ [eqOr "covered" covered (some (← IO.ofExcept (opt bool wc)))]
    let count (name : String) (r : IO.Ref Nat) : IO (Option String) := do
      match want.get? name with
      | some w => return eqOr name (← r.get) (← IO.ofExcept (nat w))
      | none => return none
    diffs := diffs ++ [← count "launches" s.launches, ← count "cacheReads" s.cacheReads,
      ← count "cacheWrites" s.cacheWrites, ← count "proofStageCopies" s.proofCopies,
      ← count "canaryStageCopies" s.canaryCopies]
    if let some wh := want.get? "pinHashes" then
      let hs ← s.hashes.get
      let wants ← IO.ofExcept (match wh with
        | .obj kvs => kvs.mapM fun (k, v) => do return (subst root k, ← nat v)
        | _ => throw "pinHashes object expected")
      let ks := req.selected.filterMap fun id => req.profile.kernels.find? (·.id == id)
      let pinPaths := ks.flatMap
        fun k => k.pins.map fun (l, _) => (l.host req.sysroot).toString
      for p in pinPaths.eraseDups do
        diffs := diffs ++ [eqOr s!"hashes of {p}" (hs.count p) ((wants.lookup p).getD 0)]
    if let some wr := want.get? "rendering" then
      diffs := diffs ++ [← checkRendering (← s.launched.get) attempts wr]
    if let some d := firstOf diffs then return some s!"step {n}: {d}"
  return none

/-- One matrix row. -/
def gradeMatrix (root : String) (input expected : Json) : IO (Option String) := do
  let g ← IO.ofExcept (obj input ["request", "files", "replies", "specimens"])
  let _ ← placeFiles root [] (← IO.ofExcept (g "files"))
  let req ← IO.ofExcept (request root (← IO.ofExcept (g "request")))
  let replies ← IO.ofExcept (list reply (← IO.ofExcept (g "replies")))
  let specimens ← IO.ofExcept (list (fun sj => do
    let h ← obj sj ["name", "kind", "sha256", "path"]
    let k ← match ← str (← h "kind") with
      | "bad" => pure Kind.bad
      | "good" => pure Kind.good
      | k => throw s!"unknown kind {k}"
    return (
      { name := ← str (← h "name"), kind := k, sha256 := ← str (← h "sha256"),
        path := subst root (← str (← h "path")) } : Specimen)) (← IO.ofExcept (g "specimens")))
  let s ← Spy.new
  let stage := (((req.work : System.FilePath) / "fvaRecheck" / "stage").toString)
  let o ← matrix req specimens fixtureTools
    (spyEffects s replies none none stage (specimens.map (·.sha256)))
  let want := expected
  let launchesOk :=
    eqOr "launches" (← s.launches.get) (← IO.ofExcept (nat ((want.get? "launches").getD .null)))
  match o, ← IO.ofExcept (str ((want.get? "outcome").getD .null)) with
  | .rows rs, "rows" =>
    let cell (c : Cell) : String := match c with
      | .status st => statusJson (some st)
      | .missing => "missing"
      | .failed _ => "failed"
    let got :=
      (rs.map fun r => s!"{r.kernel}/{r.canary}/{repr r.kind}/{cell r.cell}").toArray.qsort (· < ·)
    let ws ← IO.ofExcept (list (fun r => do
      let h ← obj r ["kernel", "canary", "kind", "status"]
      let k := if (← str (← h "kind")) == "bad" then Kind.bad else Kind.good
      let st ← match ← h "status" with
        | .str "missing" => pure "missing"
        | j => do pure (statusJson (some (← status j)))
      return s!"{← str (← h "kernel")}/{← str (← h "canary")}/{repr k}/{st}")
      ((want.get? "rows").getD .null))
    return firstOf [eqOr "rows" got.toList (ws.toArray.qsort (· < ·)).toList, launchesOk]
  | .infra cs, "infra" =>
    let wcs ← IO.ofExcept (list pure ((want.get? "causes").getD .null))
    let wkeys ← IO.ofExcept (wcs.mapM (causeKey root))
    return firstOf [eqOr "causes" (cs.map (actualCauseKey · false true)) wkeys, launchesOk,
      eqOr "cacheReads" (← s.cacheReads.get) 0]
  | _, w => return some s!"matrix outcome differs from {w}"

/-- The members of an object whose names are `ks`, plus any of `opts` (an absent one reads as
null). -/
def objOpt (j : Json) (ks opts : List String) : D (String → D Json) := do
  let .obj kvs := j | throw "object expected"
  let names := kvs.map (·.1)
  unless ks.all names.contains && names.all (fun n => ks.contains n || opts.contains n) &&
      names.eraseDups.length == names.length do
    throw s!"keys {names}, expected {ks} + optional {opts}"
  return fun k => pure ((j.get? k).getD .null)

/-- A bundle attempt: a launched one (with its prepared context) or a cached one. -/
def bundleAttempt (j : Json) : D Attempt := do
  match j.get? "prepared" with
  | none =>
    let g ← obj j ["kernel", "phase", "source", "status"]
    pure
      { phase := ← phase (← g "phase"), kernel := ← str (← g "kernel"), lineage := "",
        origin := .cached, status := ← opt status (← g "status"), provenance := none,
        prepared := default, identity := "", configSha := none, inputSha := "", pins := [] }
  | some pj =>
    let g ← obj j ["capture", "end", "err", "exportSha256", "identity", "kernel", "limitMs",
      "lineage",
      "mode", "out", "phase", "prepared", "provenance", "source", "status", "wallMs"]
    let (p, _) ← prepared pj
    let p := { p with mode := ← mode (← g "mode"), capture := ← capture (← g "capture") }
    let o : Observation :=
      { «end» := ← end' (← g "end"), out := ← kept (← g "out"), err := ← kept (← g "err"),
        wallMs := ← nat (← g "wallMs") }
    pure
      { phase := ← phase (← g "phase"), kernel := ← str (← g "kernel"),
        lineage := ← str (← g "lineage"),
        origin := if (← str (← g "source")) == "cached" then .cached else .run o,
        status := ← opt status (← g "status"), provenance := some (← provenance (← g "provenance")),
        prepared := p, identity := ← str (← g "identity"), configSha := none,
        inputSha := ← str (← g "exportSha256"), pins := p.pins.map fun (a, d) => (a, d, d) }

/-- A TSV file's rows as fields (header first). -/
def tsv (p : System.FilePath) : IO (List (List String)) := do
  let t ← IO.FS.readFile p
  return ((t.splitOn "\n").filter (!·.isEmpty)).map (·.splitOn "\t")

def gradeBundle (root : String) (input expected : Json) : IO (Option String) := do
  let g ← IO.ofExcept (objOpt input ["requested", "outcome", "verdict", "roots", "attempts",
    "missingCanaries", "callerFiles"] ["causes"])
  let rs ← IO.ofExcept (obj (← IO.ofExcept (g "roots")) ["temp", "root", "home"])
  let root' (k : String) : IO String := do IO.ofExcept (str (← IO.ofExcept (rs k)))
  let roots := [← root' "temp", ← root' "root",
    (← IO.ofExcept (str (← IO.ofExcept (rs "home"))))].zip ["<temp>", "<root>", "<home>"]
  let attempts ← IO.ofExcept (list bundleAttempt (← IO.ofExcept (g "attempts")))
  let causes ← IO.ofExcept (opt (list fun c => do
    let kind' ← match ← str ((c.get? "kind").getD .null) with
      | "pin" => pure CauseKind.pin
      | "staging" => pure .staging
      | "setup" => pure .setup
      | "protocol" => pure .protocol
      | _ => pure .launch
    return (
      { kind := kind', kernel := (c.get? "kernel").bind Json.str?,
        path := (c.get? "path").bind Json.str?,
        msg := ((c.get? "message").bind Json.str?).getD "" } : Cause)) (← IO.ofExcept (g "causes")))
  let missing ← IO.ofExcept (list (fun m => do
    let h ← obj m ["kernel", "canary"]
    return (← str (← h "kernel"), ← str (← h "canary"))) (← IO.ofExcept (g "missingCanaries")))
  let callerFiles ← IO.ofExcept (match ← IO.ofExcept (g "callerFiles") with
    | .obj kvs => kvs.mapM fun (k, v) => do return (k, (← str v).toUTF8)
    | _ => throw "callerFiles object expected")
  let dir : System.FilePath := root ++ "/bundle"
  let wantedNow := Bundle.wanted (← IO.ofExcept (bool (← IO.ofExcept (g "requested"))))
    ((← IO.ofExcept (opt str (← IO.ofExcept (g "verdict")))) == some "pass")
    ((← IO.ofExcept (str (← IO.ofExcept (g "outcome")))) == "infra")
  if wantedNow then
    Bundle.write dir { attempts, causes := causes.getD [], missing, callerFiles, roots }
  let x := expected
  let written ← IO.ofExcept (bool ((x.get? "written").getD .null))
  let mut diffs : List (Option String) := [eqOr "written" (← dir.pathExists) written]
  unless written do return firstOf diffs
  for f in ← IO.ofExcept (list str ((x.get? "requiredFiles").getD (.arr []))) do
    diffs := diffs ++ [if ← (dir / f).pathExists then none else some s!"missing {f}"]
  for f in ← IO.ofExcept (list str ((x.get? "absentFiles").getD (.arr []))) do
    diffs := diffs ++ [if ← (dir / f).pathExists then some s!"present {f}" else none]
  let man ← tsv (dir / "manifest.tsv")
  let header := man.headD []
  if let some mc := x.get? "manifestColumns" then
    let cols ← IO.ofExcept (list str mc)
    diffs := diffs ++ [eqOr "manifest columns" (header.take cols.length) cols]
  if let some pr := x.get? "proofRows" then
    let wrs ← IO.ofExcept (list pure pr)
    let col (r : List String) (c : String) : String := (r[(header.idxOf c)]?).getD "?"
    let got := (man.drop 1).zip wrs |>.map fun (r, w) =>
      (match w with
        | .obj kvs => kvs.map fun (k, v) => (k, col r k, match v with
            | .str s => s
            | .bool b => toString b
            | .num n => n
            | _ => "?")
        | _ => [])
    diffs := diffs ++ [eqOr "proof row count" (man.length - 1) wrs.length] ++
      (got.flatten.map fun (k, a, w) => eqOr s!"manifest {k}" a w)
  if let some eo := x.get? "exactOutputBytes" then
    if let .obj kvs := eo then
      for (f, hb) in kvs do
        let got := (← IO.FS.readBinFile (dir / f)).toList
        diffs := diffs ++ [eqOr s!"bytes of {f}" got (← IO.ofExcept (hex hb))]
  let can ← if ← (dir / "canaries.tsv").pathExists then tsv (dir / "canaries.tsv") else pure []
  if let some cc := x.get? "canaryColumns" then
    diffs := diffs ++ [eqOr "canary columns" (can.headD []) (← IO.ofExcept (list str cc))]
  if let some cr := x.get? "canaryRows" then
    let wrs ← IO.ofExcept (list (fun r => do
      let h ← obj r ["kernel", "canary", "source", "status", "end"]
      return [← str (← h "kernel"), ← str (← h "canary"), ← str (← h "source"),
        ← str (← h "status"),
        ((← h "end").str?).getD "-"]) cr)
    diffs := diffs ++ [eqOr "canary rows" (can.drop 1) wrs]
  let ctx ← if ← (dir / "context.tsv").pathExists then tsv (dir / "context.tsv") else pure []
  if let some cf := x.get? "contextFields" then
    let launched := attempts.zipIdx.filter fun (a, _) => match a.origin with
      | .run _ => true
      | _ => false
    for f in ← IO.ofExcept (list str cf) do
      for (_, n) in launched do
        diffs := diffs ++ [if ctx.any (fun r => r.take 2 == [toString n, f]) then none
          else some s!"context of attempt {n} lacks {f}"]
  if x.get? "cacheHasNoObservation" == some (.bool true) then
    let cachedIdx := attempts.zipIdx.filterMap fun (a, n) => match a.origin with
      | .cached => some n
      | _ => none
    for n in cachedIdx do
      diffs := diffs ++ [if ctx.any (·.headD "" == toString n) then
        some s!"context rows for cached attempt {n}" else none]
  if let some mn := x.get? "mustNotContain" then
    let lits ← IO.ofExcept (list str mn)
    for f in ← dir.walkDir do
      unless ← f.isDir do
        let t := Bundle.bytesText (← IO.FS.readBinFile f)
        for l in lits do
          diffs := diffs ++ [if (t.splitOn l).length > 1 then some s!"{f} contains {l}" else none]
  if x.get? "escapeTsvControls" == some (.bool true) then
    for (name, rows) in [("manifest.tsv", man), ("canaries.tsv", can), ("context.tsv", ctx)] do
      let w := (rows.headD []).length
      diffs := diffs ++ [if rows.all (·.length == w) then none
        else some s!"{name}: a row off the header's width"]
  return firstOf diffs

/-- One profile row: the problems (each kernel's group in any order, groups in the required
order), and an invalid request reaches no launch, hash or copy. -/
def gradeProfile (root : String) (input expected : Json) : IO (Option String) := do
  let g ← IO.ofExcept (obj input ["request"])
  let req ← IO.ofExcept (request root (← IO.ofExcept (g "request")))
  let got := validate req
  let want ← IO.ofExcept (list problemOf ((expected.get? "problems").getD .null))
  let sortKeys (ps : List Problem) := (ps.map key).toArray.qsort (· < ·) |>.toList
  let mut diffs := [eqOr "problems" (sortKeys got) (sortKeys want),
    if sorted req got then none else some s!"problems out of order: {got.map key}",
    if sorted req want then none else some "the expected problems are out of order"]
  if expected.get? "outcome" == some (.str "invalid") then
    let s ← Spy.new
    let o ← recheck req fixtureTools (spyEffects s [] none none)
    diffs := diffs ++ [match o with
        | .invalid _ => none
        | _ => some "recheck is not invalid",
      eqOr "launches" (← s.launches.get) 0, eqOr "hashes" (← s.hashes.get).length 0,
      eqOr "copies" ((← s.proofCopies.get) + (← s.canaryCopies.get)) 0]
  return firstOf diffs

/-- The U40 files + their pinned row counts. -/
def files : List (String × Nat) :=
  [("profile", 109), ("records", 33), ("stream", 11), ("provenance", 9), ("runner", 30),
   ("cache", 25),
   ("identity", 50), ("matrix", 4), ("bundle", 8)]

def grade (root : String) (file : String) (input expected : Json) : IO (Option String) := do
  match file with
  | "profile" => gradeProfile root input expected
  | "records" => IO.ofExcept (gradeRecords input expected)
  | "stream" => IO.ofExcept (gradeStream input expected)
  | "provenance" => IO.ofExcept (gradeProvenance input expected)
  | "identity" => IO.ofExcept (gradeIdentity input expected)
  | "runner" | "cache" => gradeSteps root input expected
  | "matrix" => gradeMatrix root input expected
  | "bundle" => gradeBundle root input expected
  | f => throw (IO.userError s!"unknown file {f}")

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
    let ls := (← IO.FS.readFile path).splitOn "\n"
    let ls := if ls.getLast? == some "" then ls.dropLast else ls
    if ls.length != pin then
      IO.println s!"FAIL {f}.jsonl: {ls.length} rows, pinned {pin}"
      failed := failed + 1
    for (l, n) in ls.zipIdx 1 do
      total := total + 1
      let root ← IO.FS.createTempDir
      let r ← (do
        let j ← IO.ofExcept (Json.parse l)
        let g ← IO.ofExcept (obj j ["id", "unit", "clause", "input", "expected"])
        let id ← IO.ofExcept (str (← IO.ofExcept (g "id")))
        let verdict ←
          grade root.toString f (← IO.ofExcept (g "input")) (← IO.ofExcept (g "expected"))
        return (id, verdict) : IO _).toBaseIO
      try IO.FS.removeDirAll root catch _ => pure ()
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
  IO.println s!"AcceptRun: {total} vectors, {failed} failed"
  return failed

end FvaRecheckTest.AcceptRun
