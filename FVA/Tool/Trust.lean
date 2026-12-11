import Lean
import FVA.Trust.Canary
import FVA.Trust.Collect
import FVA.Trust.Rebuild
import FVA.Trust.Replay
import FVA.Trust.Verdict
import FVA.Tool.BaseManifest
import FVA.Tool.Bundle
import FVA.Tool.Sandbox
import FVA.Json
import FvaRecheck.Bundle

/-!
# `fva trust` (CLI glue)

`fva trust <lake-dir> [--spec-module M] [--root-module R] [--subject M]… [--paranoid]
[--surface-budget N] [--json]`: builds the project and reads its `lake env` (its search path),
both in the sandbox (`FVA.Tool.Sandbox`: the project's Lake configuration and modules are its
code), then reruns itself with that environment as `fva trust-run`, which imports the spec +
root modules, collects the facts, exports them (sandboxed), re-checks the export + the pinned
canaries through the shared re-check (`FvaRecheck.recheck`, fva's profile), and prints the
verdict of `FVA.Trust.verdict` (proven equal to `FVA.Trust.Pass`). rc 0 PASS, 1 FAIL, 2
usage/setup or a re-check that could not run (infrastructure: no verdict).
-/

namespace FVA.Tool.Trust

open Lean FVA.Trust

deriving instance ToJson for Proof

/-- U37 C3 shape `{kind, statement|why}` (the derived one nests the constructor name). -/
instance : ToJson Domain where
  toJson
    | .notRequired => Json.mkObj [("kind", "notRequired")]
    | .required s => Json.mkObj [("kind", "required"), ("statement", s)]
    | .unavailable w => Json.mkObj [("kind", "unavailable"), ("why", w)]

/-- A status as its word (the pre-U41 JSON) + a decline's reason as `detail`. -/
def statusFields (s : Status) : List (String × Json) :=
  ("status", toJson (statusWord s)) :: match s with
    | .decline d => [("detail", toJson d)]
    | _ => []

/-- D124: the statuses whose report line + JSON carry the kernel's final output line. -/
def needsLine : Status → Bool
  | .crash | .timeout | .decline _ => true
  | _ => false

instance : ToJson KernelRun where
  toJson k := Json.mkObj ([("kernel", toJson k.kernel), ("lineage", toJson k.lineage)] ++
    statusFields k.status)

instance : ToJson CanaryRun where
  toJson c := Json.mkObj ([("kernel", toJson c.kernel), ("canary", toJson c.canary)] ++
    statusFields c.status)

deriving instance ToJson for Claim, Flag, ReviewModule, FVA.Trust.Term, LinkKind, Link, Report,
  Issue, Verdict

/-- The report as JSON: each canary run with `knownAccept` (its pair in `known`), each proof run
with `lastLine` where `finals` holds its kernel's final output line (D124). -/
def reportJson (r : Report) (finals : List (String × String) := []) : Json :=
  let canaries := Json.arr (r.canaries.toArray.map fun c =>
    (toJson c).setObjVal! "knownAccept" (toJson (r.known.contains (c.kernel, c.canary))))
  let replay := Json.arr (r.replay.toArray.map fun k => match finals.lookup k.kernel with
    | some l => (toJson k).setObjVal! "lastLine" (toJson l)
    | none => toJson k)
  ((toJson r).setObjVal! "canaries" canaries).setObjVal! "replay" replay

/-- Parsed options. -/
structure Opts where
  dir : String := ""
  spec : Option Name := none
  root : Option Name := none
  subjects : Array Name := #[]
  paranoid : Bool := false
  budget : Option Nat := none
  json : Bool := false
  limit : Nat := 1200
  canaryLimit : Nat := 60
  canarySet : Option String := none
  known : Option String := none
  /-- `--no-sandbox` (D19): run the project's code unconfined. -/
  noSandbox : Bool := false
  /-- The sandbox mode `main` chose, for `trust-run`'s exporter (`Sandbox.Mode.word`). -/
  sandbox : String := "full"

/-- Parse options (`dir` first). -/
partial def parse (o : Opts) : List String → Except String Opts
  | [] => if o.dir.isEmpty then .error "no project directory given" else .ok o
  | "--spec-module" :: m :: r => parse { o with spec := some m.toName } r
  | "--root-module" :: m :: r => parse { o with root := some m.toName } r
  | "--subject" :: m :: r => parse { o with subjects := o.subjects.push m.toName } r
  | "--paranoid" :: r => parse { o with paranoid := true } r
  | "--no-sandbox" :: r => parse { o with noSandbox := true } r
  | "--sandbox-mode" :: m :: r => parse { o with sandbox := m } r
  | "--json" :: r => parse { o with json := true } r
  | "--surface-budget" :: n :: r => match n.toNat? with
    | some k => parse { o with budget := some k } r
    | none => .error s!"--surface-budget needs a number, got {n}"
  | "--kernel-limit" :: n :: r => match n.toNat? with
    | some 0 => .error "--kernel-limit needs a number above 0, got 0"
    | some k => parse { o with limit := k } r
    | none => .error s!"--kernel-limit needs a number, got {n}"
  | "--canary-set" :: f :: r => parse { o with canarySet := some f } r
  | "--known" :: f :: r => parse { o with known := some f } r
  | "--canary-limit" :: n :: r => match n.toNat? with
    | some 0 => .error "--canary-limit needs a number above 0, got 0"
    | some k => parse { o with canaryLimit := k } r
    | none => .error s!"--canary-limit needs a number, got {n}"
  | a :: r =>
    if a.startsWith "--" then .error s!"unknown option {a}"
    else if o.dir.isEmpty then parse { o with dir := a } r
    else .error s!"unexpected argument {a}"

/-- Options as arguments again (for `trust-run`). -/
def Opts.args (o : Opts) : Array String :=
  #[o.dir] ++ (o.spec.map fun m => #["--spec-module", m.toString]).getD #[] ++
    (o.root.map fun m => #["--root-module", m.toString]).getD #[] ++
    o.subjects.flatMap (fun m => #["--subject", m.toString]) ++
    (if o.paranoid then #["--paranoid"] else #[]) ++
    (o.budget.map fun b => #["--surface-budget", toString b]).getD #[] ++
    (if o.json then #["--json"] else #[]) ++ #["--kernel-limit", toString o.limit] ++
    #["--canary-limit", toString o.canaryLimit] ++
    (o.canarySet.map fun f => #["--canary-set", f]).getD #[] ++
    (o.known.map fun f => #["--known", f]).getD #[] ++ #["--sandbox-mode", o.sandbox]

/-- FVA base modules: every imported module whose source is byte-identical (sha256) to the FVA
library file of the same path in `baseManifest` (compiled into this binary), except the judged
package's own (`FVA.Self.*` when judging `FVA.Self.Spec`). An edited or unknown `FVA` file is
project code and enters the review surface. -/
def baseModules (env : Environment) (judged : Name) : IO NameSet := do
  let pinned : Std.HashMap String String :=
    FVA.Tool.baseManifest.foldl (fun m (p, h) => m.insert p h) {}
  let mut cands := #[]
  for m in env.header.moduleNames do
    if judged.isPrefixOf m then continue
    let rel := "/".intercalate (m.components.map toString) ++ ".lean"
    unless pinned.contains rel do continue
    if let some f ← sourceOf m then cands := cands.push (m, rel, f)
  let shas ← sha256Of (cands.map (·.2.2))
  let mut out := {}
  for (m, rel, f) in cands do
    if shas.get? f.toString == pinned.get? rel then out := out.insert m
  return out

/-- FVA's reviewed-once specs (`FVA.Spec.*` + the shared re-check's `FvaRecheck.Spec*` base
modules) in the spec module's import closure,
with their code lines: read once for every project, so the report counts them apart from the
surface (Decisions: Phase close). -/
def reviewedOnce (env : Environment) (spec : Name) (base : NameSet) :
    IO (List (String × Nat)) := do
  let mut out := #[]
  for m in closure #[spec] fun n => some (moduleImports env n) do
    unless base.contains m && ((`FVA.Spec).isPrefixOf m || (`FvaRecheck.Spec).isPrefixOf m) do
      continue
    let some f ← sourceOf m | continue
    out := out.push (m.toString, codeLines env (← IO.FS.readFile f))
  return (out.qsort (·.1 < ·.1)).toList

/-- The FVA package this binary was built in (`<pkg>/.lake/build/bin/fva`). -/
def fvaRoot : IO System.FilePath := do
  return (← IO.FS.realPath (← IO.appPath)).parent.bind (·.parent) |>.bind (·.parent)
    |>.bind (·.parent) |>.getD "."

/-- FVA's trust boundary (Decisions: Self-verification), shipped in every report. -/
def boundary : List (String × String) :=
  [("reviewed once", "FVA's specs: Wasm syntax + binary grammar, validation, execution " ++
      "semantics, integer + IEEE-754 numerics, the WASI preview1 model, claim forms, " ++
      "certificate relations, the verdict rules (FVA/Spec/**)"),
   ("verified implementation", "the decoder (sound + complete for the profile), the reference " ++
      "stepper, the optimized machine (core steps = reference-stepper steps; host calls = " ++
      "system-relation steps), the float operators, instantiation, the validator (validated " ++
      "modules never get stuck), the WASI host, the verdict function, the certificate checkers " ++
      "(FVA.Self: fva trust on FVA itself)"),
   ("trusted glue", "fact collection from the environment, the link and surface checks (a " ++
      "certificate's files included), process orchestration, the external kernels (each " ++
      "canaried)"),
   ("residual trust", "the Lean kernel cross-checked by an independent kernel, the Lean " ++
      "compiler that built fva, Mathlib at the pinned revision, the specs")]

/-- Project-derived text for the plain report: control and bidirectional-override characters
escaped, so a declaration name or file path cannot add report lines of its own. -/
def clean (s : String) : String :=
  s.foldl (init := "") fun acc c =>
    let n := c.toNat
    if n < 0x20 || n == 0x7f || (0x202a ≤ n && n ≤ 0x202e) || (0x2066 ≤ n && n ≤ 0x2069) then
      acc ++ "\\u{" ++ String.ofList (Nat.toDigits 16 n) ++ "}"
    else acc.push c

/-- One subject kind's label (`artifact` | `blob` | `native`) for a claim whose certificate
relation is `rel` (`FVA.Cert.Accepted rel …`, else `none`): blobs a certificate accepts =
`accepted output of R`; blobs a program claim reads (its input files, an expected output, U29f) =
`file data`, never a certificate's label. -/
def attachLabel (kind : String) (rel : Option Name) : String :=
  if kind == "blob" then
    match rel with
    | some n => s!"accepted output of {n}"
    | none => "file data"
  else kind

/-- How each claim attaches to the code: `artifact` (a lifted module the claim is about),
`accepted output of R` (a certificate over blobs), `file data` (blobs a program claim reads),
`native` (a declared Lean subject); a mixed claim lists each. -/
def attachments (env : Environment) (r : Report) : List (String × String) :=
  r.claims.map fun c =>
    let rel := match env.find? c.name.toName with
      | some (.defnInfo d) =>
        if d.value.isAppOfArity ``FVA.Cert.Accepted 3 then (d.value.getArg! 0).constName?
        else none
      | _ => none
    let kindOf (m : String) : String :=
      match r.links.find? (·.file.startsWith (m ++ " (")) with
      | some l => if l.kind == .blob then "blob" else "artifact"
      | none => "native"
    let kinds := (c.subjects.map kindOf).eraseDups
    let parts := kinds.map (attachLabel · rel)
    (c.name, ", ".intercalate parts)

/-- The report's line for a kernel mode other than `full` (contract U38 C11). -/
def kernelModeLine : String → String
  | "nested" => "kernel sandbox: bwrap that cannot stop user namespaces (no --disable-userns)"
  | "noNet" => "kernel sandbox: bwrap without its own network namespace"
  | "off" => "kernel sandbox: off (--no-sandbox: the kernels run unsandboxed too)"
  | m => s!"kernel sandbox: {m}"

/-- Plain report (`setFile` = the canary set used, `subjects` = the declared ones, `once` =
`reviewedOnce`, `finals` = a crashed, timed-out or declined kernel's final output line). -/
def render (r : Report) (v : Verdict) (is : List Issue) (times : List (String × Nat))
    (setFile : String) (subjects : Array Name) (attach : List (String × String) := [])
    (once : List (String × Nat) := []) (finals : List (String × String) := []) : String :=
  Id.run do
    let mut out := s!"fva trust: {if v == .pass then "PASS" else "FAIL"}\n"
    for i in is do out := out ++ s!"  [{i.tag}] {clean i.detail}\n"
    out := out ++ "\nClaims\n"
    for c in r.claims do
      let prfs := c.proofs.map fun p => s!"{p.name} (axioms: {", ".intercalate p.axioms})"
      let how := ((attach.find? (·.1 == c.name)).map fun (_, k) => s!" ({k})").getD ""
      out := out ++ s!"  {clean c.name} — about {clean (", ".intercalate c.subjects)}{how}\n" ++
        s!"    proved by {clean ("; ".intercalate prfs)}\n"
      match c.domain with
      | .notRequired => pure ()
      | .unavailable why => out := out ++ s!"    input domain: unavailable ({clean why})\n"
      | .required s =>
        out := out ++ s!"    input domain: {clean s}\n"
        unless c.witnesses.isEmpty do
          out := out ++ s!"    witnessed by {clean (", ".intercalate (c.witnesses.map (·.name)))}\n"
    unless r.unmarked.isEmpty do
      out := out ++ "\nProp definitions without @[fva_claim] (not claims: nothing proves them)\n"
      for n in r.unmarked do out := out ++ s!"  {clean n}\n"
    unless subjects.isEmpty do
      out := out ++ "\nDeclared subjects (Lean-native implementations: judged, never reviewed)\n"
      for m in subjects do out := out ++ s!"  {clean m.toString}\n"
    out := out ++ "\nKernel replay\n"
    unless r.kernelMode == "full" do out := out ++ s!"  {kernelModeLine r.kernelMode}\n"
    for k in r.replay do
      let ms := ((times.find? (·.1 == k.kernel)).map (·.2)).getD 0
      let last := ((finals.lookup k.kernel).map fun l => s!": {clean l}").getD ""
      let why := match k.status with
        | .decline d => if d.isEmpty then last else s!": {clean d}"
        | .crash | .timeout => last
        | _ => ""
      out := out ++ s!"  {k.kernel} ({k.lineage}): {statusName k.status} ({ms / 1000} s){why}\n"
    out := out ++ s!"\nCanaries ({r.canarySet.length} known-false exports, {clean setFile})\n"
    for k in r.selected do
      let cs := r.canaries.filter (·.kernel == k)
      let n (p : Status → Bool) := (cs.filter fun c => p c.status).length
      let rej := n fun | .reject => true | _ => false
      let dec := n fun | .decline _ => true | _ => false
      let bad := n fun | .crash | .timeout => true | _ => false
      let acc := n fun | .accept => true | _ => false
      out := out ++ s!"  {k}: {rej} rejected, {dec} declined, {bad} crashed or timed out, " ++
        s!"{acc} accepted\n"
    unless r.links.isEmpty do
      out := out ++ "\nLinks\n"
      for l in r.links do
        let kind := if l.kind == .blob then "blob" else "lifted"
        out := out ++ s!"  {clean l.file} [{kind}]: {if l.ok then "matches" else "MISMATCH"}\n"
    out := out ++ s!"\nRead these: {r.surfaceLines} code lines\n"
    for m in r.reviewModules do out := out ++ s!"  {clean m.module}: {m.codeLines} lines\n"
    unless once.isEmpty do
      out := out ++ s!"\nReviewed once: {(once.map (·.2)).sum} code lines in {once.length} " ++
        "modules of FVA's specifications that the spec module imports (read once for every " ++
        "project, not counted above)\n"
    unless r.vocabulary.isEmpty do
      out := out ++ "\nNames the claims use from outside the project (their meaning = their docs)\n"
      for t in r.vocabulary do
        out := out ++ s!"  {t.name} ({t.origin}){if t.doc.isEmpty then "" else ": " ++ t.doc}\n"
    out := out ++ "\nWhat a PASS rests on\n"
    for (layer, what) in boundary do out := out ++ s!"  {layer}: {what}\n"
    return out

/-- The `--json` document (`fva explain` reads it), the same for every verdict. -/
def json (r : Report) (v : Verdict) (is : List Issue) (attach : List (String × String))
    (setFile knownFile : String) (once : List (String × Nat) := [])
    (finals : List (String × String) := []) : Json :=
  Json.mkObj [("verdict", toJson v), ("issues", toJson is), ("report", reportJson r finals),
    ("attachments", Json.mkObj (attach.map fun (c, k) => (c, toJson k))),
    ("canarySet", toJson setFile), ("known", toJson knownFile), ("boundary", toJson boundary),
    ("reviewedOnce", Json.mkObj [("codeLines", toJson (once.map (·.2)).sum),
      ("modules", Json.arr (once.toArray.map fun (m, n) =>
        Json.mkObj [("module", toJson m), ("codeLines", toJson n)]))])]

/-- U29d I9: the failure bundle in `dir` (`FVA_TRUST_BUNDLE`, none = nothing written): the attempts,
the causes, the selected kernels' canaries without an attempt, the exporter's stderr + the export's
digest from `tmp`, the report; `tmp` + the project `root` scrubbed. -/
def writeBundle (dir : Option String) (tmp root : System.FilePath) (selected : List String)
    (digest : Option String) (attempts : List FvaRecheck.Attempt)
    (causes : List FvaRecheck.Cause) (missing : List String) (report : String) : IO Unit := do
  let some dir := dir | return
  let exportPath := tmp / "export.ndjson"
  let size ← if ← exportPath.pathExists then pure (← exportPath.metadata).byteSize else pure 0
  Bundle.write dir tmp.toString root.toString attempts causes
    (missing.flatMap fun n => selected.map (·, n))
    (← Bundle.readText (tmp / "export.ndjson.err"))
    report s!"{digest.getD "-"}  export.ndjson ({size} bytes)\n"

/-- An outcome without a verdict (contract U38 C11): an invalid profile or infrastructure → the
reason on stderr, infrastructure's attempts + causes in the bundle, rc 2 (never a report); `none`
= checked: the caller gives the verdict. -/
def refusal (o : FvaRecheck.Outcome) (mode : FvaRecheck.Mode)
    (bundle : List FvaRecheck.Attempt → List FvaRecheck.Cause → List String → String → IO Unit) :
    IO (Option UInt32) := do
  match o with
  | .invalid ps =>
    IO.eprintln (s!"fva trust: cannot re-check: fva's kernel profile is invalid: " ++
      ", ".intercalate (ps.map fun p => s!"{p.scope} {p.code} {p.subject}"))
    return some 2
  | .infra causes attempts missing =>
    census "trust" mode attempts
    IO.eprintln s!"fva trust: cannot re-check: {"; ".intercalate (causes.map causeText)}"
    bundle attempts causes missing ""
    return some 2
  | .checked .. => return none

/-- `fva trust-run`: everything after the build, inside the project's `lake env`. The imports
run no initializer of the project (`loadExts := false`); builtin extensions such as
`implemented_by` and `extern` still read their imported entries. -/
def run (argv : List String) : IO UInt32 := do
  let o ← match parse {} argv with
    | .ok o => pure o
    | .error e => IO.eprintln s!"fva trust: {e}"; return 2
  let root ← IO.FS.realPath o.dir
  let some spec := o.spec | IO.eprintln "fva trust: --spec-module is required"; return 2
  if o.subjects.contains spec then
    IO.eprintln "fva trust: the spec module cannot be a subject (it is what a reviewer reads)"
    return 2
  let rootMod := o.root.getD spec.getPrefix
  if rootMod.isAnonymous then
    IO.eprintln "fva trust: --root-module is required for a spec module without a prefix"
    return 2
  initSearchPath (← findSysroot)
  let fvaRoot ← fvaRoot
  let trustedPkgs ← try trustedPackages root fvaRoot catch e =>
    IO.eprintln s!"fva trust: cannot read the pinned packages: {e}"; return 2
  let env ← try importModules #[{ module := spec }, { module := rootMod }] {} catch e =>
    IO.eprintln s!"fva trust: cannot import {spec} and {rootMod} (built?): {e}"; return 2
  let base ← baseModules env spec.getPrefix
  let pinFile := fvaRoot / "trust" / "oleans.tsv"
  let oleanPins ← try readOleanPins pinFile catch e =>
    IO.eprintln s!"fva trust: cannot read the .olean pins {pinFile}: {e}"; return 2
  let input : Input :=
    { root, specModule := spec, rootModule := rootMod, subjects := o.subjects, base,
      trustedPkgs, oleanPins }
  let ctx : Core.Context := { fileName := "<fva trust>", fileMap := default }
  let ((r, rebuild), _) ← (collect input).toIO ctx { env }
  -- replay: claims + proofs + the fixed bundle, every run-set kernel on the export
  -- + each lifted module's `decode_eq`: the fact tying `module` to the bytes is replayed by every
  -- run-set kernel even when no proof uses it
  let decls := (r.claims.map (·.name.toName) ++ r.claims.flatMap fun c =>
    (c.proofs ++ c.witnesses).map (·.name.toName)).toArray ++
    (liftedModules env).toArray.map (fun (_, ns) => ns ++ `decode_eq) ++
    fixedBundle.filter env.contains
  let selected := selection o.paranoid
  let bundleDir ← IO.getEnv "FVA_TRUST_BUNDLE"
  -- every selected kernel on every pinned known-false export (statuses cached per invocation +
  -- canary sha256), and on the export
  let setFile := (o.canarySet.map System.FilePath.mk).getD (defaultCanarySet fvaRoot)
  let pinned := ((← readCanaries setFile).filter (·.bad)).toList
  let knownFile := (o.known.map System.FilePath.mk).getD (defaultKnown fvaRoot)
  let known := (← readKnown knownFile).toList
  let pinRows := (← tsvRows (kernelPinsFile fvaRoot)).toList
  let mode := kernelMode o.sandbox
  let cache ← canaryCache fvaRoot
  let sysroot ← findSysroot
  IO.FS.withTempDir fun tmp => do
    let exportPath := tmp / "export.ndjson"
    -- the rebuild + the exporter read the project's `.olean`s, the rebuild runs its code:
    -- sandboxed, the temp dir alone writable
    let smode := Sandbox.Mode.ofWord o.sandbox
    let leanPath := (← IO.getEnv "LEAN_PATH").getD ""
    let sandbox ← if smode == .off then pure #[] else
      pure ((← Sandbox.bwrapArgs root sysroot #[tmp] smode) ++ #["--setenv", "LEAN_PATH", leanPath])
    let rebuilt ← rebuildMismatches rebuild sysroot sandbox tmp o.limit
    let exportOk ← exportDecls rootMod decls exportPath sandbox
    -- `FVA_TRUST_EXPORT=<file>`: a copy of the replayed export (test-trust reads its names)
    if let some keep := ← IO.getEnv "FVA_TRUST_EXPORT" then
      if exportOk then IO.FS.writeBinFile keep (← IO.FS.readBinFile exportPath)
    let digest ← if exportOk then do pure ((← sha256Of #[exportPath]).get? exportPath.toString)
      else pure none
    let tools ← match ← FvaRecheck.Tools.resolve mode with
      | .ok t => pure t
      | .error e => IO.eprintln s!"fva trust: cannot re-check: {e}"; return 2
    let req : FvaRecheck.Request :=
      { sysroot := sysroot.toString, selected, policy := .fva, mode, work := tmp.toString,
        profile := profile (fvaSettings o.limit o.canaryLimit) pinRows,
        exportFile := digest.map fun h => { path := exportPath.toString, sha256 := h },
        canaries := some
          { files := pinned.map fun c =>
              { name := c.name, sha256 := c.sha256, path := (c.path fvaRoot).toString },
            known, cache } }
    let outcome ← FvaRecheck.recheck req tools (FvaRecheck.Effects.real tools)
    -- the bundle reads the exporter's files before the temp dir goes
    let bundle := writeBundle bundleDir tmp root selected digest
    if let some rc ← refusal outcome mode bundle then return rc
    match outcome with
    | .invalid _ | .infra .. => return 2
    | .checked attempts _ _ missing =>
      census "trust" mode attempts tmp.toString
      let replay := attempts.filterMap fun a =>
        if a.phase == .proof then
          a.status.map fun s =>
            ({ kernel := a.kernel, lineage := a.lineage, status := s } : KernelRun)
        else none
      let canaries := attempts.filterMap fun a => match a.phase, a.status with
        | .canary n, some s => some ({ kernel := a.kernel, canary := n, status := s } : CanaryRun)
        | _, _ => none
      let times := attempts.filterMap fun a => match a.phase, a.origin with
        | .proof, .run ob => some (a.kernel, ob.wallMs)
        | _, _ => none
      -- D124: a crashed, timed-out or declined kernel's final output line, scrubbed as bundles are
      let roots ← Bundle.scrubRoots tmp.toString root.toString
      let finals := attempts.filterMap fun a => match a.phase, a.origin, a.status with
        | .proof, .run ob, some s =>
          if needsLine s then (Bundle.finalLine roots ob.out.bytes).map (a.kernel, ·) else none
        | _, _, _ => none
      let r := { r with tampered := r.tampered ++ rebuilt.toList, exportOk, selected, replay,
                        canaries, canarySet := pinned.map (·.name), known,
                        kernelMode := o.sandbox, budget := o.budget }
      let is := issues r
      let v := verdict r
      let attach := attachments env r
      let once ← reviewedOnce env spec base
      let text := render r v is times s!"{setFile}; known acceptances {knownFile}" o.subjects
        attach once finals
      if o.json then
        IO.println (json r v is attach setFile.toString knownFile.toString once finals).pretty
      else IO.print text
      if v != .pass then bundle attempts [] missing text
      return if v == .pass then 0 else 1

/-- D127: the canary attempts a matrix runs side by side = one per 8 GiB of `budget` bytes, 1 to 4:
under a 13 GiB cap, 4 at once OOM-killed 3 attempts (CI run 48768263894) and 2 at once still 1
(run 48786989722: leanchecker at 6.5 GB beside leanchecker-paranoid, both on
`arena/good/perf/magma-list-deep-n36`; 10-s samples peak at 6.7 GB per kernel) ⇒ a 16 GB runner
runs one at a time (≈ 460 s of summed cell walls). `fva trust` keeps 4: its canaries are the
known-false set, the perf exports are positive controls the matrix alone runs. -/
def matrixJobs (budget : Nat) : Nat := max 1 (min 4 (budget / (8 * 2 ^ 30)))

/-- The number after `pre` on line `l` (spaces skipped), if `l` starts with `pre`. -/
def numAfter (pre l : String) : Option Nat :=
  if l.startsWith pre then
    let rest := (l.toList.drop pre.length).dropWhile (· == ' ')
    (String.ofList (rest.takeWhile Char.isDigit)).toNat?
  else none

/-- Free memory in bytes: `MemAvailable`, capped by this process's cgroup v2 headroom
(`memory.max` − `memory.current`), as `scripts/subject-matrix` budgets. -/
def memBudget : IO Nat := do
  let lines (f : System.FilePath) : IO (List String) := do
    if ← f.pathExists then return (← IO.FS.readFile f).splitOn "\n" else return []
  let avail := ((← lines "/proc/meminfo").findSome? (numAfter "MemAvailable:")).getD 0 * 1024
  let cg := ((← lines "/proc/self/cgroup").findSome? fun l =>
    if l.startsWith "0::" then some (String.ofList (l.toList.drop 3)) else none).getD ""
  let num (f : String) : IO (Option Nat) := do
    let p : System.FilePath := ⟨"/sys/fs/cgroup" ++ cg⟩ / f
    if ← p.pathExists then
      return (String.ofList ((← IO.FS.readFile p).toList.takeWhile Char.isDigit)).toNat?
    else return none
  match ← num "memory.max", ← num "memory.current" with
  | some m, some c => return min avail (m - c)
  | _, _ => return avail

/-- `fva trust-matrix [--canary-limit S]`: every bundled kernel on every pinned canary, known-false
and positive control (contract E2), sandboxed, as TSV: kernel, canary, kind, status, ms (`-` = a
cached status); a specimen whose file is missing or off its sha256 gives `missing` rows (rc 1),
an attempt that could not run `failed:<cause>` (rc 2). -/
def matrix (argv : List String) : IO UInt32 := do
  let limit ← match argv with
    | [] => pure 60
    | ["--canary-limit", n] => match n.toNat? with
      | some 0 =>
        IO.eprintln "fva trust-matrix: --canary-limit needs a number above 0, got 0"; return 2
      | some k => pure k
      | none => IO.eprintln s!"fva trust-matrix: --canary-limit needs a number, got {n}"; return 2
    | _ =>
      IO.eprintln
        "fva trust-matrix: unknown arguments. Run \"fva trust-matrix --help\" to see the options."
      return 2
  let root ← fvaRoot
  let cs ← readCanaries (defaultCanarySet root)
  if cs.isEmpty then
    IO.eprintln "fva trust-matrix: no pinned canaries (trust/canaries/set.tsv)"; return 2
  let tools ← match ← FvaRecheck.Tools.resolve .full with
    | .ok t => pure t
    | .error e => IO.eprintln s!"fva trust-matrix: cannot re-check: {e}"; return 2
  let pinRows := (← tsvRows (kernelPinsFile root)).toList
  let ids := kernelDefs.map (·.id)
  let jobs := matrixJobs (← memBudget)
  IO.FS.withTempDir fun tmp => do
    let req : FvaRecheck.Request :=
      { sysroot := (← findSysroot).toString, selected := ids, exportFile := none, policy := .fva,
        mode := .full, work := tmp.toString,
        profile := profile { fvaSettings limit limit with canaryJobs := jobs } pinRows,
        canaries := some { files := [], known := [], cache := ← canaryCache root } }
    let specimens := cs.toList.map fun c =>
      ({ name := c.name, kind := if c.bad then .bad else .good, sha256 := c.sha256,
         path := (c.path root).toString } : FvaRecheck.Specimen)
    match ← FvaRecheck.matrix req specimens tools (FvaRecheck.Effects.real tools) with
    | .invalid ps =>
      IO.eprintln (s!"fva trust-matrix: fva's kernel profile is invalid: " ++
        ", ".intercalate (ps.map fun p => s!"{p.scope} {p.code} {p.subject}"))
      return 2
    | .infra causes =>
      IO.eprintln s!"fva trust-matrix: cannot re-check: {"; ".intercalate (causes.map causeText)}"
      return 2
    | .rows rows =>
      census "matrix" .full (rows.filterMap (·.attempt)) tmp.toString
      IO.println "kernel\tcanary\tkind\tstatus\tms"
      let mut rc : UInt32 := 0
      for x in rows do
        let (st, ms) := match x.cell, x.attempt.map (·.origin) with
          | .status s, some (.run o) => (statusWord s, toString o.wallMs)
          | .status s, _ => (statusWord s, "-")
          | .missing, _ => ("missing", "-")
          | .failed c, _ => (s!"failed:{c.kind.name}", "-")
        match x.cell with
        | .missing => rc := max rc 1
        | .failed _ => rc := 2
        | .status _ => pure ()
        let kind := if x.kind == .bad then "bad" else "good"
        IO.println s!"{x.kernel}\t{x.canary}\t{kind}\t{st}\t{ms}"
      return rc

/-- `fva trust`: build, then `trust-run` under the project's `lake env`. -/
def main (argv : List String) : IO UInt32 := do
  let o ← match parse {} argv with
    | .ok o => if o.spec.isSome then pure o else
      IO.eprintln
        "fva trust: --spec-module is required. Run \"fva trust --help\" to see the options."
      return 2
    | .error e =>
      IO.eprintln s!"fva trust: {e}. Run \"fva trust --help\" to see the options."
      return 2
  -- `trust-run` runs inside the project: every path it gets must be absolute
  let o ← try pure { o with dir := (← IO.FS.realPath o.dir).toString } catch e =>
    IO.eprintln s!"fva trust: {e}"; return 2
  let root : System.FilePath := o.dir
  -- D23: the project's `fva.json` sets the surface budget; `--surface-budget` overrides it
  let cfg := root / "fva.json"
  let o ← if o.budget.isSome || !(← cfg.pathExists) then pure o else
    let budget := (FVA.parseJson (← IO.FS.readFile cfg)).bind
      (·.getObjValAs? (Option Nat) "surfaceBudget")
    match budget with
    | .ok b => pure { o with budget := b }
    | .error e => IO.eprintln s!"fva trust: fva.json: {e}"; return 2
  let sysroot ← Sandbox.sysrootAt root
  -- the sandbox keeps the project root read-only: Lake cannot write a manifest there
  unless ← (root / "lake-manifest.json").pathExists do
    IO.eprintln "fva trust: the project has no lake-manifest.json (run `lake update` once)"
    return 2
  let mode ← match ← Sandbox.choose root sysroot o.noSandbox with
    | .ok m => pure m
    | .error e =>
      IO.eprintln (s!"fva trust: the sandbox for the project's code cannot start (bwrap: {e}). " ++
        "Run fva trust outside the agent's sandbox, or with --no-sandbox inside a container you " ++
        "trust")
      return 2
  unless mode == .full do IO.eprintln s!"fva trust: sandbox: {mode.describe}"
  let o := { o with sandbox := mode.word }
  let b ← IO.Process.output (← Sandbox.spawnArgs root sysroot (sysroot / "bin" / "lake").toString
    #["build"] (mode := mode))
  if b.exitCode != 0 then
    let r : Report :=
      { built := false, claims := [], flags := [], reviewModules := [], subjectSyntax := [],
        unmarked := [], subjectMeaning := [],
        vocabulary := [], prelude := [], tampered := [], needsLink := false, links := [],
        exportOk := false, selected := selection o.paranoid,
        replay := [], canaries := [], canarySet := [], known := [], kernelMode := mode.word,
        budget := none }
    -- D63: `--json` keeps its shape on a build failure (`fva explain` reads it)
    if o.json then IO.println (json r .fail (issues r) [] "" "").pretty
    else IO.print (render r .fail (issues r) [] "" o.subjects)
    IO.eprintln (b.stdout.takeEnd 1500).toString
    return 1
  let abs (f : Option String) : IO (Option String) :=
    f.mapM fun f => return (← IO.FS.realPath f).toString
  let o ← try pure { o with canarySet := ← abs o.canarySet, known := ← abs o.known } catch e =>
    IO.eprintln s!"fva trust: {e}"; return 2
  let some env ← Sandbox.lakeEnv root sysroot mode
    | IO.eprintln "fva trust: lake env failed"; return 2
  let self ← IO.appPath
  let child ← IO.Process.spawn
    { cmd := self.toString, args := #["trust-run"] ++ o.args, cwd := o.dir, env }
  return ← child.wait

end FVA.Tool.Trust
