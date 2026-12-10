import FvaRecheck

/-! Unit + property checks of the runner's glue (fixed seeds): SHA-256 against FIPS 180-4's
vectors and the hash tool, the cache entry codec, the record parser, kept streams, TSV escaping +
scrubbing. -/

namespace FvaRecheckTest.Units

open FvaRecheck

/-- xorshift64. -/
structure Rng where
  s : UInt64

def Rng.next (r : Rng) : UInt64 × Rng :=
  let x := r.s ^^^ (r.s <<< 13)
  let x := x ^^^ (x >>> 7)
  let x := x ^^^ (x <<< 17)
  (x, ⟨x⟩)

def Rng.below (r : Rng) (n : Nat) : Nat × Rng :=
  let (x, r) := r.next
  (x.toNat % (max n 1), r)

def Rng.bytes (r : Rng) (n : Nat) : ByteArray × Rng := Id.run do
  let mut r := r
  let mut b := ByteArray.empty
  for _ in [0:n] do
    let (x, r') := r.next
    r := r'
    b := b.push x.toUInt8
  return (b, r)

/-- A random string over a small alphabet with line feeds, tabs, a NUL, multi-byte characters. -/
def Rng.text (r : Rng) (n : Nat) : String × Rng := Id.run do
  let cs := "ab\n\t\\é→ 0\r".toList.toArray.push (Char.ofNat 0)
  let mut r := r
  let mut s := ""
  for _ in [0:n] do
    let (i, r') := r.below cs.size
    r := r'
    s := s.push cs[i]!
  return (s, r)

def fips : List (String × String) :=
  [("", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
   ("abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
   ("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
    "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"),
   ("abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmn" ++
      "hijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu",
    "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1")]

/-- `esc`'s inverse. -/
def unesc (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut out := ""
  let mut i := 0
  while i < cs.size do
    if cs[i]! == '\\' then
      match cs[i + 1]! with
      | 't' => out := out.push '\t'; i := i + 2
      | 'n' => out := out.push '\n'; i := i + 2
      | 'r' => out := out.push '\r'; i := i + 2
      | 'x' =>
        let v := (String.ofList [cs[i + 2]!, cs[i + 3]!]).toList.foldl
          (fun a c => a * 16 + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0
        out := out.push (Char.ofNat v); i := i + 4
      | c => out := out.push c; i := i + 2
    else
      out := out.push cs[i]!
      i := i + 1
  return out

/-- The proof attempts' launch log under a timed fake launcher: four kernels, `proofJobs` 3, the
first one 400 ms, the others 20 ms each. -/
def proofLog : IO (Array String) := do
  let dir ← IO.FS.createTempDir
  let input := dir / "export"
  IO.FS.writeFile input "export\n"
  let some sha := (← hashWith "sha256sum" input).toOption | throw (IO.userError "hash export")
  let tool (n : String) : ToolInfo :=
    { name := n, path := s!"/fixture/tools/{n}", version := s!"{n} fixture",
      sha256 := String.ofList (List.replicate 64 '0') }
  let tools : Tools :=
    { bash := tool "bash", env := tool "env", timeout := tool "timeout",
      prlimit := tool "prlimit", hash := tool "sha256sum", bwrap := some (tool "bwrap") }
  let lim : Limits :=
    { deadlineMs := 60000, graceMs := some 1000, asBytes := 1 <<< 30, stack := .default,
      outputBytes := 65536, keepBytes := 65536, tmpBytes := 1 <<< 20 }
  let ids := ["k0", "k1", "k2", "k3"]
  let kernel (id : String) : Kernel :=
    { id, lineage := id, exe := .absolute input.toString,
      pins := [(.absolute input.toString, sha)], argv := [[.exportPath]], config := none,
      env := [], capture := .merged, proof := lim, canary := lim,
      rules := [{ exits := [0], tests := [], yields := .accept }] }
  let log ← IO.mkRef (#[] : Array String)
  let fx : Effects :=
    { hash := fun p => hashWith "sha256sum" p, copy := copyFile,
      cacheRead := fun _ => pure none, cacheWrite := fun _ _ => pure (),
      launch := fun inv => do
        log.modify (·.push s!"start {inv.kernel.id}")
        IO.sleep (if inv.kernel.id == "k0" then 400 else 20)
        log.modify (·.push s!"end {inv.kernel.id}")
        return .ok { «end» := .exited 0, out := default, err := default, wallMs := 0 } }
  let req : Request :=
    { sysroot := (dir / "sysroot").toString,
      profile := { kernels := ids.map kernel, proofJobs := 3, canaryJobs := 1 }, selected := ids,
      exportFile := some { path := input.toString, sha256 := sha },
      policy := { required := [], independentOf := none, declines := .allow }, canaries := none,
      mode := .full, work := (dir / "work").toString }
  discard <| recheck req tools fx
  IO.FS.removeDirAll dir
  log.get

def run : IO Nat := do
  let failures ← IO.mkRef 0
  let check (name : String) (ok : Bool) : IO Unit := do
    unless ok do
      IO.println s!"FAIL units: {name}"
      failures.modify (· + 1)
  for (m, d) in fips do check s!"sha256 {m.length} bytes" (Sha256.hexDigest m.toUTF8 == d)
  check "sha256 1,000,000 × a" (Sha256.hexDigest ⟨Array.replicate 1000000 97⟩ ==
    "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0")
  -- vs the hash tool: 200 inputs, lengths 0–299 (every block edge), seed 40
  let tmp ← IO.FS.createTempDir
  let mut r : Rng := ⟨40⟩
  let mut toolChecked := 0
  for i in [0:200] do
    let (n, r1) := r.below 300
    let (b, r2) := r1.bytes n
    r := r2
    let p := tmp / s!"b{i}"
    IO.FS.writeBinFile p b
    match ← hashWith "sha256sum" p with
    | .ok d =>
      check s!"sha256 vs sha256sum, {n} bytes" (Sha256.hexDigest b == d)
      toolChecked := toolChecked + 1
    | .error e => check s!"the hash tool: {e}" false
  IO.FS.removeDirAll tmp
  -- cache codec: round trip, other key, every truncation, other version (seed 41)
  r := ⟨41⟩
  for _ in [0:300] do
    let (k, r1) := r.below 5
    let (d, r2) := r1.text 12
    let (kk, r3) := r2.text 8
    r := r3
    let s : Status := match k with
      | 0 => .accept
      | 1 => .reject
      | 2 => .crash
      | _ => .decline d
    let key := s!"k{kk.length}-" ++ Sha256.hexDigest kk.toUTF8
    let b := Cache.encode key s
    check s!"cache round trip {repr s}" (Cache.decode key b == some s)
    check "cache other key" (Cache.decode (key ++ "x") b == none)
    check "cache other version" (Cache.decode key (Cache.encodeWith 2 key s) == none)
    for n in [0:b.size] do
      if Cache.decode key (b.extract 0 n) != none then check s!"cache truncation {n}" false
  check "a timeout is never cached" (!Cache.cacheable .timeout)
  -- kept streams: complete ↔ total ≤ keep ∧ total < cap (seed 42)
  r := ⟨42⟩
  for _ in [0:500] do
    let (n, r1) := r.below 40
    let (keep, r2) := r1.below 40
    let (cap, r3) := r2.below 45
    let (b, r4) := r3.bytes n
    r := r4
    let k := Kept.of b n keep cap
    check s!"kept {n}/{keep}/{cap}" (k.complete == (n ≤ keep && n < cap) &&
      k.bytes.toList == b.toList.take keep && k.total == n)
  -- records: one exit record equal to the supervisor's status → exited; the deadline marker wins
  -- with 124/137, else protocol; no record → setup
  for rc in [0, 1, 2, 3, 124, 137, 139, 255] do
    let st := s!"\{\"exit-code\": {rc}}\n".toUTF8
    let marker := "timeout: sending signal TERM to command 'x'\n".toUTF8
    check s!"records exited {rc}" (endOf rc st .empty .empty == .exited rc)
    check s!"records deadline {rc}" (endOf rc st marker .empty ==
      if rc == 124 || rc == 137 then .timedOut
      else .protocol s!"a deadline record with supervisor exit status {rc}")
    check s!"records none {rc}" (match endOf rc .empty .empty .empty with
      | .setup _ => true
      | _ => false)
    -- GNU coreutils names itself by the path it was run by (CI run 48229726500: read as setup)
    let gnu := "/usr/bin/timeout: sending signal TERM to command '/usr/bin/prlimit'\n".toUTF8
    check s!"records gnu deadline {rc}" (endOf rc .empty gnu .empty ==
      if rc == 124 || rc == 137 then .timedOut
      else .protocol s!"a deadline record with supervisor exit status {rc}")
    -- another program's line, or the words elsewhere in a line, is no deadline record
    for other in ["/usr/bin/xtimeout: sending signal TERM to command 'x'\n",
        "timeout-wrapper: sending signal TERM to command 'x'\n",
        "note: timeout: sending signal TERM\n", "timeout: sent signal TERM\n"] do
      check s!"records not deadline {rc} {other}" (endOf rc st other.toUTF8 .empty == .exited rc)
  -- TSV escaping round-trips and leaves no control character; scrub removes every root (seed 43)
  r := ⟨43⟩
  for _ in [0:300] do
    let (s, r1) := r.text 20
    r := r1
    let e := Bundle.esc s
    check s!"esc round trip {repr s}" (unesc e == s)
    check s!"esc controls {repr s}" (e.all fun c => 32 ≤ c.toNat && c.toNat != 127)
    let rootA := "/w/a"
    let scrubbed := Bundle.bytesText
      (Bundle.scrub [(rootA, "<a>"), ("/w", "<w>")] (s ++ rootA ++ s ++ "/w/b").toUTF8)
    check s!"scrub {repr s}" ((scrubbed.splitOn "/w").length == 1)
  -- proof attempts in groups of `proofJobs`, each awaited (`batched`): a pool starts k3 as k1
  -- ends, beside k0
  let l ← proofLog
  let pos (e : String) := l.findIdx? (· == e)
  check s!"proof groups: {l.toList}" <| ["k0", "k1", "k2"].all fun i =>
    match pos s!"end {i}", pos "start k3" with
    | some a, some b => a < b
    | _, _ => false
  IO.println s!"Units: sha256 vs tool {toolChecked} inputs, {← failures.get} failed"
  return ← failures.get

end FvaRecheckTest.Units
