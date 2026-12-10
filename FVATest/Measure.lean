import FvaRecheck.Run
import FVA.Trust.Profile

/-!
# Kernel cap calibration (contract `docs/contracts/U38-recheck.md` C11: fva's address-space caps)

Test settings live here, never as `fva` flags. Every attempt goes through the package's launcher
(C7) with fva's profile, rendered under the given settings; each line names the attempt's directory
(`<work>/fvaRecheck/runs/<n>`), which `sample`'s records name too.

- `probe --sysroot S --pins F --kernel K --input FILE --sha H [--mode M] [--as BYTES]
  [--output-bytes BYTES] [--deadline-s N] [--reps N] [--env K=V]… [--bundle DIR] --work DIR`:
  kernel `K` on one file, each repetition a fresh process (no cache); `--as` defaults to the
  reference 64 GiB, `--output-bytes` (the file cap = the kept bytes) to a non-censoring 4 GiB;
  `--bundle` = the package's failure bundle per repetition (`DIR/rep<i>`: the rendered limits in
  `context.tsv`, the scientist's too-low-AS control); `--kernel vmcontrol:<MiB>:<holdMs>` = the
  sampler's control (this binary allocating `<MiB>` untouched, freeing it, then waiting).
- `replay … --export FILE --sha H --select K1,K2,… [--proof-jobs N] --work DIR`: the export's
  proof attempts.
- `sample ROOTPID OUT INTERVAL_MS NAME…`: until `ROOTPID` exits, every process below it whose
  `comm` is a `NAME`: max VmPeak + VmHWM (KiB), max threads, samples, first + last sight (ms), the
  attempt directory an ancestor's command line names (= a census row's work directory +
  `/fvaRecheck/runs/<n>`), the nearest `fva` ancestor's command line + its own; one TSV row per
  process at the end.
- `vmcontrol MIB HOLD_MS`: the control itself.
-/

namespace FVA.Test.Measure

open FvaRecheck

/-- Parsed options. -/
structure Opts where
  sysroot : String := ""
  pins : String := ""
  kernel : String := ""
  input : String := ""
  sha : String := ""
  exportFile : String := ""
  select : List String := []
  mode : Mode := .full
  asBytes : Nat := 64 * 1024 * 1024 * 1024
  outputBytes : Nat := 4 * 1024 * 1024 * 1024
  deadlineS : Nat := 1200
  reps : Nat := 1
  env : List (String × String) := []
  proofJobs : Nat := 3
  work : String := ""
  bundle : String := ""

/-- Parse options. -/
partial def parse (o : Opts) : List String → Except String Opts
  | [] => .ok o
  | "--sysroot" :: v :: r => parse { o with sysroot := v } r
  | "--pins" :: v :: r => parse { o with pins := v } r
  | "--kernel" :: v :: r => parse { o with kernel := v } r
  | "--input" :: v :: r => parse { o with input := v } r
  | "--sha" :: v :: r => parse { o with sha := v } r
  | "--export" :: v :: r => parse { o with exportFile := v } r
  | "--select" :: v :: r => parse { o with select := v.splitOn "," } r
  | "--mode" :: v :: r => match v with
    | "full" => parse { o with mode := .full } r
    | "off" => parse { o with mode := .off } r
    | "nested" => parse { o with mode := .nested } r
    | "noNet" => parse { o with mode := .noNet } r
    | _ => .error s!"unknown mode {v}"
  | "--as" :: v :: r => match v.toNat? with
    | some n => parse { o with asBytes := n } r
    | none => .error s!"--as {v}"
  | "--output-bytes" :: v :: r => match v.toNat? with
    | some n => parse { o with outputBytes := n } r
    | none => .error s!"--output-bytes {v}"
  | "--deadline-s" :: v :: r => match v.toNat? with
    | some n => parse { o with deadlineS := n } r
    | none => .error s!"--deadline-s {v}"
  | "--reps" :: v :: r => match v.toNat? with
    | some n => parse { o with reps := n } r
    | none => .error s!"--reps {v}"
  | "--proof-jobs" :: v :: r => match v.toNat? with
    | some n => parse { o with proofJobs := n } r
    | none => .error s!"--proof-jobs {v}"
  | "--env" :: v :: r => match v.splitOn "=" with
    | k :: rest => parse { o with env := o.env ++ [(k, "=".intercalate rest)] } r
    | [] => .error s!"--env {v}"
  | "--work" :: v :: r => parse { o with work := v } r
  | "--bundle" :: v :: r => parse { o with bundle := v } r
  | a :: _ => .error s!"unknown argument {a}"

/-- The pin table's rows. -/
def pinRows (f : String) : IO (List (List String)) := do
  return ((← IO.FS.readFile f).splitOn "\n").filterMap fun l =>
    if l.isEmpty || l.startsWith "#" then none else some (l.splitOn "\t")

/-- fva's profile under the options; `vmcontrol:<MiB>:<holdMs>` adds the control kernel (this
binary, pinned by its sha256). -/
def profileFor (o : Opts) : IO Profile := do
  let rows ← pinRows o.pins
  let p := FVA.Trust.profile
    { kernelLimit := o.deadlineS, canaryLimit := o.deadlineS, env := o.env,
      proofJobs := o.proofJobs,
      caps := { asBytes := fun _ => o.asBytes, outputBytes := fun _ => o.outputBytes } } rows
  match o.kernel.splitOn ":" with
  | ["vmcontrol", mib, hold] =>
    let self := (← IO.appPath).toString
    let h ← IO.Process.output { cmd := "sha256sum", args := #[self] }
    let some k0 := p.kernels.head? | throw (IO.userError "no kernel")
    let k := { k0 with
      id := "vmcontrol", lineage := "control", exe := .absolute self,
      pins := [(.absolute self, (h.stdout.take 64).toString)],
      argv := [[.lit "measure"], [.lit "vmcontrol"], [.lit mib], [.lit hold], [.exportPath]],
      config := none,
      rules := [{ exits := [0], tests := [], yields := .accept }] }
    return { p with kernels := p.kernels ++ [k] }
  | _ => return p

/-- The kernel id a `--kernel` names. -/
def kernelId (s : String) : String := (s.splitOn ":").head!

/-- An attempt's end, as a word + an exit code. -/
def endText (a : Attempt) : String × String :=
  match a.origin with
  | .run o => match o.end with
    | .exited n => ("exited", toString n)
    | .timedOut => ("timedOut", "-")
    | .setup m => ("setup:" ++ (m.replace "\t" " ").replace "\n" " ", "-")
    | .protocol m => ("protocol:" ++ (m.replace "\t" " ").replace "\n" " ", "-")
  | .cached => ("cached", "-")
  | .failed m => ("launch:" ++ (m.replace "\t" " ").replace "\n" " ", "-")

/-- A status as a word + its detail. -/
def statusText : Option Status → String × String
  | some .accept => ("accept", "")
  | some .reject => ("reject", "")
  | some (.decline d) => ("decline", (d.replace "\t" " ").replace "\n" " ")
  | some .crash => ("crash", "")
  | some .timeout => ("timeout", "")
  | none => ("none", "")

/-- One attempt as a TSV row: label, run dir, kernel, phase, status, detail, end, exit, wall ms,
output bytes. -/
def row (label : String) (dir : System.FilePath) (a : Attempt) : String :=
  let (st, d) := statusText a.status
  let (e, x) := endText a
  let (ms, out) := match a.origin with
    | .run o => (toString o.wallMs, toString o.out.total)
    | _ => ("-", "-")
  let phase := match a.phase with
    | .proof => "proof"
    | .canary n => n
  "\t".intercalate [label, dir.toString, a.kernel, phase, st, d, e, x, ms, out]

/-- Launches logged with monotonic start + end times (ms). -/
def logged (fx : Effects) : Effects :=
  { fx with launch := fun inv => do
      let t0 ← IO.monoMsNow
      IO.println s!"launch\t{inv.dir}\t{inv.kernel.id}\t{t0}"
      let r ← fx.launch inv
      IO.println s!"ended\t{inv.dir}\t{inv.kernel.id}\t{← IO.monoMsNow}"
      return r }

/-- `probe`: one kernel on one file, `reps` fresh processes. -/
def probe (o : Opts) : IO UInt32 := do
  let tools ← match ← Tools.resolve o.mode with
    | .ok t => pure t
    | .error e => IO.eprintln s!"measure: {e}"; return 2
  let prof ← profileFor o
  let id := kernelId o.kernel
  let mut bad := false
  for rep in List.range o.reps do
    let work := (o.work : System.FilePath) / s!"rep{rep}"
    IO.FS.createDirAll work
    let req : Request :=
      { sysroot := o.sysroot, profile := prof, selected := [id], exportFile := none,
        policy := Policy.fva, canaries := some { files := [], known := [], cache := none },
        mode := o.mode, work := work.toString }
    let spec : Specimen := { name := "input", kind := .good, sha256 := o.sha, path := o.input }
    match ← matrix req [spec] tools (logged (Effects.real tools)) with
    | .invalid ps =>
      for p in ps do IO.eprintln s!"measure: invalid {p.scope} {p.code} {p.subject}"
      return 2
    | .infra cs =>
      for c in cs do IO.eprintln s!"measure: infra {c.kind.name} {c.msg}"
      bad := true
    | .rows rs =>
      for r in rs do
        match r.attempt with
        | some a => IO.println (row s!"rep{rep}" (work / "fvaRecheck" / "runs" / "0") a)
        | none => IO.println s!"rep{rep}\t-\t{r.kernel}\tinput\tmissing"
      unless o.bundle.isEmpty do
        Bundle.write ((o.bundle : System.FilePath) / s!"rep{rep}")
          { attempts := rs.filterMap (·.attempt), causes := [], missing := [], callerFiles := [],
            roots := [] }
  return if bad then 1 else 0

/-- `replay`: the export's proof attempts. -/
def replay (o : Opts) : IO UInt32 := do
  let tools ← match ← Tools.resolve o.mode with
    | .ok t => pure t
    | .error e => IO.eprintln s!"measure: {e}"; return 2
  let prof ← profileFor o
  IO.FS.createDirAll o.work
  let req : Request :=
    { sysroot := o.sysroot, profile := prof, selected := o.select,
      exportFile := some { path := o.exportFile, sha256 := o.sha }, policy := Policy.fva,
      canaries := none, mode := o.mode, work := o.work }
  let base := (o.work : System.FilePath) / "fvaRecheck" / "runs"
  let show_ (as : List Attempt) : IO Unit := do
    for (a, n) in as.zipIdx do IO.println (row "replay" (base / toString n) a)
  match ← recheck req tools (logged (Effects.real tools)) with
  | .invalid ps =>
    for p in ps do IO.eprintln s!"measure: invalid {p.scope} {p.code} {p.subject}"
    return 2
  | .infra cs as _ =>
    for c in cs do IO.eprintln s!"measure: infra {c.kind.name} {c.msg}"
    show_ as
    return 1
  | .checked as pass _ _ =>
    show_ as
    IO.println s!"pass\t{pass}"
    return 0

/-- A `/proc` file's text (`none` once the process is gone). -/
def readProc (p : String) : IO (Option String) := do
  try return some (← IO.FS.readFile p) catch _ => return none

/-- A `/proc/<pid>/status` field's number (`VmPeak:   123 kB` → 123). -/
def field (status key : String) : Nat :=
  match (status.splitOn "\n").find? (·.startsWith (key ++ ":")) with
  | some l => ((l.drop (key.length + 1)).trimAscii.toString.splitOn " ").head!.toNat?.getD 0
  | none => 0

/-- The children of `pid` (every thread's `children` file). -/
def children (pid : String) : IO (List String) := do
  let tasks ← try pure (← System.FilePath.readDir s!"/proc/{pid}/task").toList catch _ => pure []
  let mut out := []
  for t in tasks do
    if let some s ← readProc s!"/proc/{pid}/task/{t.fileName}/children" then
      out := out ++ (s.splitOn " ").filter (!·.isEmpty)
  return out

/-- The attempt directory a command line names (`…/fvaRecheck/runs/<n>`), if any. -/
def attemptDir (cmdline : String) : Option String :=
  let parts := cmdline.splitOn (String.singleton (Char.ofNat 0))
  parts.findSome? fun a =>
    match a.splitOn "/fvaRecheck/runs/" with
    | [pre, post] =>
      let n := (post.takeWhile Char.isDigit).toString
      if n.isEmpty then none else some s!"{pre}/fvaRecheck/runs/{n}"
    | _ => none

/-- A process's command line (`""` once it is gone). -/
def cmdline (pid : String) : IO String := return (← readProc s!"/proc/{pid}/cmdline").getD ""

/-- A command line as one TSV field: its arguments joined by spaces, cut to 400 characters. -/
def cmdText (c : String) : String :=
  let args := (c.splitOn (String.singleton (Char.ofNat 0))).filter (!·.isEmpty)
  (((" ".intercalate args).map fun ch => if ch == '\t' || ch == '\n' then ' ' else ch).take
    400).toString

/-- One sampled process. -/
structure Seen where
  comm : String
  dir : String
  /-- The nearest `fva` ancestor's command line (the run: spec module, mode). -/
  ctx : String
  /-- The process's own command line (its input). -/
  argv : String
  samples : Nat
  first : Nat
  last : Nat
  vmPeak : Nat
  vmHWM : Nat
  threads : Nat

/-- `sample`: poll the tree under `root` every `interval` ms until `root` exits. -/
partial def sample (root out : String) (interval : Nat) (names : List String) : IO UInt32 := do
  let mut seen : Std.HashMap String Seen := {}
  let mut ticks := 0
  let t0 ← IO.monoMsNow
  repeat
    unless ← System.FilePath.pathExists s!"/proc/{root}" do break
    ticks := ticks + 1
    -- walk the tree, each process carrying the attempt directory an ancestor named + the command
    -- line of its nearest `fva` ancestor
    let mut stack : List (String × String × String) := [(root, "-", "-")]
    while !stack.isEmpty do
      let (pid, dir0, ctx0) := stack.head!
      stack := stack.tail
      let comm := ((← readProc s!"/proc/{pid}/comm").getD "").trimAscii.toString
      let want := names.contains comm
      let need := dir0 == "-" || (ctx0 == "-" && comm == "fva") || want
      let cmd ← if need then cmdline pid else pure ""
      let dir := if dir0 != "-" then dir0 else (attemptDir cmd).getD "-"
      let ctx := if ctx0 == "-" && comm == "fva" then cmdText cmd else ctx0
      for c in (← children pid) do stack := (c, dir, ctx) :: stack
      unless want do continue
      let some st ← readProc s!"/proc/{pid}/status" | continue
      let some stat ← readProc s!"/proc/{pid}/stat" | continue
      -- field 22 (starttime) after the command's closing parenthesis
      let after := ((stat.splitOn ")").getLast!.trimAscii.toString.splitOn " ")
      let start := after.getD 19 "0"
      let key := s!"{pid}:{start}"
      let now := (← IO.monoMsNow) - t0
      let s := (seen.get? key).getD
        { comm, dir, ctx, argv := cmdText cmd, samples := 0, first := now, last := now,
          vmPeak := 0, vmHWM := 0, threads := 0 }
      seen := seen.insert key
        { s with samples := s.samples + 1, last := now,
                 dir := if s.dir == "-" then dir else s.dir,
                 vmPeak := max s.vmPeak (field st "VmPeak"),
                 vmHWM := max s.vmHWM (field st "VmHWM"),
                 threads := max s.threads (field st "Threads") }
    IO.sleep interval.toUInt32
  let mut text :=
    "pid_start\tcomm\tdir\tsamples\tfirst_ms\tlast_ms\tvmpeak_kib\tvmhwm_kib\tthreads\tctx\targv\n"
  for (k, s) in seen.toList do
    text := text ++ "\t".intercalate [k, s.comm, s.dir, toString s.samples, toString s.first,
      toString s.last, toString s.vmPeak, toString s.vmHWM, toString s.threads, s.ctx,
      s.argv] ++ "\n"
  IO.FS.writeFile out text
  IO.println s!"sample: {seen.size} processes, {ticks} ticks"
  return 0

/-- A hexadecimal number's value (`/proc/self/maps` addresses). -/
def hexNat (s : String) : Nat :=
  s.foldl (fun n c => n * 16 + if c.isDigit then c.toNat - 48 else c.toNat - 87) 0

/-- `/proc/self/maps` lines of at least 64 MiB: size (MiB), permissions, name. -/
def bigMaps : IO (List String) := do
  let some maps ← readProc "/proc/self/maps" | return []
  return (maps.splitOn "\n").filterMap fun l =>
    match l.splitOn " " with
    | range :: perms :: rest =>
      match range.splitOn "-" with
      | [a, b] =>
        let mib := (hexNat b - hexNat a) / 2 ^ 20
        if mib ≥ 64 then some s!"{mib} {perms} {(rest.drop 3).filter (!·.isEmpty)}" else none
      | _ => none
    | _ => none

/-- `vmcontrol`: the launch environment's allowed + online CPUs; then `mib` MiB allocated, never
touched, its mappings of at least 64 MiB listed, freed; then a wait. -/
def vmcontrol (mib hold : Nat) : IO UInt32 := do
  if let some st ← readProc "/proc/self/status" then
    for l in st.splitOn "\n" do
      if l.startsWith "Cpus_allowed_list:" then IO.println s!"vmcontrol: {l}"
  if let some on ← readProc "/sys/devices/system/cpu/online" then
    IO.println s!"vmcontrol: online {on.trimAscii.toString}"
  -- one byte written: one page resident, the rest of the reservation untouched
  let a := (ByteArray.emptyWithCapacity (mib * 1024 * 1024)).push 1
  for m in ← bigMaps do IO.println s!"vmcontrol: map {m}"
  IO.println s!"vmcontrol: {a.size} byte written of {mib} MiB reserved"
  IO.sleep hold.toUInt32
  return 0

/-- Dispatch. -/
def main : List String → IO UInt32
  | "probe" :: args => do
    match parse {} args with
    | .ok o => probe o
    | .error e => IO.eprintln s!"measure probe: {e}"; return 2
  | "replay" :: args => do
    match parse {} args with
    | .ok o => replay o
    | .error e => IO.eprintln s!"measure replay: {e}"; return 2
  | "sample" :: root :: out :: interval :: names => do
    match interval.toNat? with
    | some i => sample root out i names
    | none => IO.eprintln "measure sample: INTERVAL_MS"; return 2
  | "vmcontrol" :: mib :: hold :: _ => do
    match mib.toNat?, hold.toNat? with
    | some m, some h => vmcontrol m h
    | _, _ => IO.eprintln "measure vmcontrol: MIB HOLD_MS"; return 2
  | args => do
    IO.eprintln s!"measure: unknown command {args}"
    return 2

end FVA.Test.Measure
