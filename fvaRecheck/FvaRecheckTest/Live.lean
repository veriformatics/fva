import FvaRecheck
import FvaRecheckTest.Units

/-! The launcher on this host (contract C7 + C8, MAIN's security review): real processes under
each mode, a stub kernel (a bash script acting on its input's first line) — deadline precedence, a
kernel's own exit 124, the fds the kernel holds, its environment, where it can write, its network,
nested user namespaces, a process tree past the deadline, output caps (+ the parent's RSS), the
merged capture. `kernels` = a smoke of real kernels from a toolchain (`fvaRecheckTest
live-kernels`). -/

namespace FvaRecheckTest.Live

open FvaRecheck

def stub : String := "#!/usr/bin/bash
read -r cmd < \"$1\"
case $cmd in
accept) exit 0 ;;
reject) echo rejected >&2; exit 1 ;;
decline) echo declined >&2; exit 2 ;;
sleep) sleep 30 ;;
exit124) exit 124 ;;
fds) for n in 3 4 5 6 7 8 9; do
if { : >&$n; } 2>/dev/null || { : <&$n; } 2>/dev/null; then echo \"open $n\"; fi
done ;;
env) while IFS= read -r -d '' v; do printf '%s\\n' \"$v\"; done < /proc/$$/environ ;;
write) for p in /fvaRecheck/src/x /usr/x /x /tmp/x; do
if { : > \"$p\"; } 2>/dev/null; then echo \"wrote $p\"; fi
done ;;
net) while read -r l; do case $l in *:*) echo \"${l%%:*}\" ;; esac; done < /proc/net/dev ;;
userns) if unshare -U true 2>/dev/null; then echo nested; fi ;;
tree) ( trap '' TERM; sleep 4; echo late ) & sleep 30 ;;
big) printf '%3000000s' x ;;
merged) printf a; printf b >&2 ;;
*) exit 3 ;;
esac
exit 0
"

def plainRules : List Rule :=
  [ { exits := [0], tests := [],
      yields := .accept }, { exits := [1], tests := [], yields := .reject },
   { exits := [2], tests := [], yields := .decline { source := .none } }]

def limits (out : Nat := 1048576) (keep : Nat := 65536) : Limits :=
 { deadlineMs := 1500, graceMs := some 500, asBytes := 2147483648, stack := .default,
   outputBytes := out, keepBytes := keep, tmpBytes := 16777216 }

/-- One attempt of the stub on an input whose first line is `cmd`: the outcome + the attempt's
directory. -/
def attempt (dir : System.FilePath) (tools : Tools) (mode : Mode) (cmd : String)
    (capture : Capture := .split) (out : Nat := 1048576) (keep : Nat := 65536) :
    IO (Outcome × System.FilePath) := do
  let exe := dir / "stub"
  let input := dir / s!"input-{cmd}"
  IO.FS.writeFile input (cmd ++ "\n")
  let some exeSha := (← hashWith "sha256sum" exe).toOption | throw (IO.userError "hash stub")
  let some inSha := (← hashWith "sha256sum" input).toOption | throw (IO.userError "hash input")
  let k : Kernel :=
    { id := "stub", lineage := "test", exe := .absolute exe.toString,
      pins := [(.absolute exe.toString, exeSha)], argv := [[.exportPath]], config := none,
      env := [("FVA_STUB", "1")], capture, proof := limits out keep, canary := limits out keep,
      rules := plainRules }
  let req : Request :=
    { sysroot := (dir / "sysroot").toString,
      profile := { kernels := [k], proofJobs := 1, canaryJobs := 1 }, selected := ["stub"],
      exportFile := some { path := input.toString, sha256 := inSha },
      policy := { required := [], independentOf := none, declines := .allow }, canaries := none,
      mode, work := (dir / s!"work-{cmd}").toString }
  let o ← recheck req tools (Effects.real tools)
  return (o, dir / s!"work-{cmd}" / "fvaRecheck" / "runs" / "0")

def obsOf : Outcome → Option (Option Status × Observation)
  | .checked [a] _ _ _ | .infra _ [a] _ => match a.origin with
    | .run o => some (a.status, o)
    | _ => none
  | _ => none

def outLines (o : Observation) : List String :=
  ((Bundle.bytesText o.out.bytes).splitOn "\n").filter (!·.isEmpty)

/-- The parent's resident set (kB), from `/proc/self/status`. -/
def rssKb : IO Nat := do
  let t ← IO.FS.readFile "/proc/self/status"
  let l := ((t.splitOn "\n").find? (·.startsWith "VmRSS:")).getD ""
  return (String.ofList (l.toList.filter Char.isDigit)).toNat?.getD 0

def run : IO Nat := do
  let failures ← IO.mkRef 0
  let check (name : String) (ok : Bool) (detail : String := "") : IO Unit := do
    unless ok do
      IO.println s!"FAIL live: {name} {detail}"
      failures.modify (· + 1)
  let dir ← IO.FS.createTempDir
  IO.FS.writeFile (dir / "stub") stub
  IO.setAccessRights (dir / "stub") { user := { read := true, write := true, execution := true } }
  IO.FS.createDirAll (dir / "sysroot")
  let mut ran := 0
  for mode in [Mode.full, Mode.off] do
    let tools ← match ← Tools.resolve mode with
      | .ok t => pure t
      | .error e =>
        check s!"{mode.name}: tools" false e
        continue
    let t (cmd : String) (capture : Capture := .split) (out : Nat := 1048576) :=
      attempt dir tools mode cmd capture out
    let m := mode.name
    let expect (cmd : String) (want : Option Status) (endOk : End → Bool) :
        IO (Option Observation) := do
      let (o, _) ← t cmd
      match obsOf o with
      | some (st, ob) =>
        check s!"{m} {cmd}: status" (st == want) s!"{repr st} {repr ob.end}"
        check s!"{m} {cmd}: end" (endOk ob.end) s!"{repr ob.end}"
        return some ob
      | none =>
        check s!"{m} {cmd}: an observation" false
        return none
    discard <| expect "accept" (some .accept) (· == .exited 0)
    discard <| expect "reject" (some .reject) (· == .exited 1)
    discard <| expect "decline" (some (.decline "")) (· == .exited 2)
    if let some ob ← expect "sleep" (some .timeout) (· == .timedOut) then
      check s!"{m} sleep: wall" (ob.wallMs < 10000) s!"{ob.wallMs} ms"
    discard <| expect "exit124" (some .crash) (· == .exited 124)
    if let some ob ← expect "fds" (some .accept) (· == .exited 0) then
      check s!"{m} fds: only 0–2 open" (outLines ob).isEmpty s!"{outLines ob}"
    -- the profile's environment alone (bwrap adds `PWD` = the guest working directory)
    if let some ob ← expect "env" (some .accept) (· == .exited 0) then
      let want := if mode == .off then ["FVA_STUB=1"] else ["FVA_STUB=1", "PWD=/fvaRecheck/src"]
      check s!"{m} env: the profile's alone" (((outLines ob).toArray.qsort (· < ·)).toList == want)
        s!"{outLines ob}"
    -- a process tree past the deadline + grace: the grandchild ignoring TERM is gone
    let (o, runDir) ← t "tree"
    check s!"{m} tree: timeout" ((obsOf o).map (·.1) == some (some .timeout))
    IO.sleep 5000
    let late := Bundle.bytesText (← IO.FS.readBinFile (runDir / "io" / "OUT"))
    check s!"{m} tree: grandchild gone" ((late.splitOn "late").length == 1) late
    -- output caps: the file cap ends the writer (SIGXFSZ → 153 → crash); below it, kept + cut
    let rss0 ← rssKb
    let (o, _) ← t "big" .split 1048576
    match obsOf o with
    | some (st, ob) =>
      check s!"{m} big at cap: crash" (st == some .crash) s!"{repr st} {repr ob.end}"
      check s!"{m} big at cap: total" (ob.out.total == 1048576 && !ob.out.complete)
        s!"{ob.out.total}"
    | none => check s!"{m} big at cap" false
    let t0 ← IO.monoMsNow
    let (o, _) ← t "big" .split 8388608
    let ms := (← IO.monoMsNow) - t0
    match obsOf o with
    | some (st, ob) =>
      check s!"{m} big below cap: accept" (st == some .accept) s!"{repr st}"
      check s!"{m} big below cap: kept" (ob.out.total == 3000000 && ob.out.bytes.size == 65536 &&
        !ob.out.complete) s!"{ob.out.total}"
      IO.println s!"Live| {m} 3 MB output: attempt {ms} ms, parent RSS {rss0} → {← rssKb} kB"
    | none => check s!"{m} big below cap" false
    let (o, _) ← t "merged" .merged
    match obsOf o with
    | some (_, ob) =>
      check s!"{m} merged" (Bundle.bytesText ob.out.bytes == "ab" && ob.err.bytes.isEmpty &&
        ob.err.complete) (Bundle.bytesText ob.out.bytes)
    | none => check s!"{m} merged" false
    if mode == .full then
      if let some ob ← expect "write" (some .accept) (· == .exited 0) then
        check "full write: /tmp alone" (outLines ob == ["wrote /tmp/x"]) s!"{outLines ob}"
      if let some ob ← expect "net" (some .accept) (· == .exited 0) then
        check "full net: lo alone" (outLines ob == ["lo"]) s!"{outLines ob}"
      if let some ob ← expect "userns" (some .accept) (· == .exited 0) then
        check "full userns: refused" (outLines ob).isEmpty s!"{outLines ob}"
    if mode == .full then
      -- an fd the launcher's caller leaves open reaches no kernel: the trampoline closes it (the
      -- outer `env` replaced by a wrapper opening fd 9)
      let wrap := dir / "env-fd9"
      IO.FS.writeFile wrap s!"#!/usr/bin/bash\nexec 9</dev/null\nexec {tools.env.path} \"$@\"\n"
      IO.setAccessRights wrap { user := { read := true, write := true, execution := true } }
      let t9 := { tools with env := { tools.env with path := wrap.toString } }
      let (o, _) ← attempt dir t9 mode "fds"
      match obsOf o with
      | some (_, ob) =>
        check "full fds: an inherited fd 9 closed" (outLines ob).isEmpty s!"{outLines ob}"
      | none => check "full fds: an inherited fd 9 closed" false
      -- keep = output (fva's setting): parent RSS + classification time on 3 MB kept
      let rss0 ← rssKb
      let t0 ← IO.monoMsNow
      let (o, _) ← attempt dir tools mode "big" .split 8388608 8388608
      let ms := (← IO.monoMsNow) - t0
      match obsOf o with
      | some (st, ob) =>
        let c0 ← IO.monoMsNow
        let again := classify Regex.searchBytes plainRules
          { «end» := ob.end, out := ob.out.stream, err := ob.err.stream }
        let cms := (← IO.monoMsNow) - c0
        check "full big kept whole: accept" (st == some .accept && again == st &&
          ob.out.bytes.size == 3000000 && ob.out.complete) s!"{repr st} {ob.out.bytes.size}"
        IO.println (s!"Live| full 3 MB kept whole: attempt {ms} ms, classify {cms} ms, " ++
          s!"parent RSS {rss0} → {← rssKb} kB")
      | none => check "full big kept whole" false
    ran := ran + 1
  for mode in [Mode.nested, Mode.noNet] do
    match ← Tools.resolve mode with
    | .error e => check s!"{mode.name}: tools" false e
    | .ok tools =>
      let (o, _) ← attempt dir tools mode "accept"
      check s!"{mode.name} accept" ((obsOf o).map (·.1) == some (some .accept))
  IO.FS.removeDirAll dir
  IO.println s!"Live: {ran} modes in full, {← failures.get} failed"
  return ← failures.get

/-- Real kernels from `sysroot` (leanchecker + con-leche, full mode, fva's arguments) on a good
export and a bad one; prints each attempt. -/
def kernels (sysroot good bad : String) : IO UInt32 := do
  let tools ← IO.ofExcept (← Tools.resolve .full)
  let sha (p : String) : IO String := do IO.ofExcept (← hashWith "sha256sum" p)
  let lib := ["libLake_shared.so", "libInit_shared.so", "libleanshared_2.so", "libleanshared_1.so",
    "libleanshared.so"]
  let mk (id lineage bin : String) (args : List (List Piece)) (libs : List String) : IO Kernel := do
    let files := s!"bin/{bin}" :: libs.map (s!"lib/lean/{·}")
    let pins ← files.mapM fun f => do return (Loc.sysroot f, ← sha (sysroot ++ "/" ++ f))
    let l : Limits :=
      { deadlineMs := 300000, graceMs := some 10000, asBytes := 34359738368, stack := .default,
        outputBytes := 134217728, keepBytes := 134217728, tmpBytes := 268435456 }
    pure
      { id, lineage, exe := .sysroot s!"bin/{bin}", pins, argv := args, config := none, env := [],
        capture := .merged, proof := l, canary := l, rules := plainRules }
  let lc ← mk "leanchecker" "lean" "leanchecker"
    [[.lit "--silent"], [.lit "--from-export"], [.exportPath]] lib
  let cl ← mk "con-leche" "con" "con-leche" [[.lit "--jobs=2"], [.exportPath]] []
  let req : Request :=
    { sysroot, profile := { kernels := [lc, cl], proofJobs := 2, canaryJobs := 2 },
      selected := ["leanchecker", "con-leche"],
      exportFile := some { path := good, sha256 := ← sha good }, policy := .fva,
      canaries := some { files := [{ name := "bad", sha256 := ← sha bad, path := bad }],
                         known := [], cache := none },
      mode := .full, work := (← IO.FS.createTempDir).toString }
  let o ← recheck req tools (Effects.real tools)
  let describe (a : Attempt) : String :=
    let e := match a.origin with
      | .run ob => s!"{repr ob.end} {ob.wallMs} ms out {ob.out.total} B"
      | .cached => "cached"
      | .failed m => s!"failed {m}"
    s!"{repr a.phase} {a.kernel}: {repr a.status} {e}"
  match o with
  | .checked as p c _ =>
    for a in as do IO.println s!"LIVE| {describe a}"
    IO.println s!"LIVE| pass {p} covered {c}"
    return if p && c == some true then 0 else 1
  | .infra cs as _ =>
    for a in as do IO.println s!"LIVE| {describe a}"
    for c in cs do IO.println s!"LIVE| infra {repr c}"
    return 2
  | .invalid ps =>
    IO.println s!"LIVE| invalid {repr ps}"
    return 2

end FvaRecheckTest.Live
