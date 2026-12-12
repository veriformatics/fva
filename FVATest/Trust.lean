import FVA.Trust.Collect
import FVA.Trust.Replay
import FVA.Trust.Canary
import FVA.Trust.Verdict
import FVA.Tool.Sandbox
import FVA.Json
import FVA.Tool.Trust

/-!
# Trust glue checks (U7; built with `fvatest`, so `lake test` runs them)

The collector's pure parts by `#guard`, its file-system parts by `#eval` in temporary
directories (an exception fails the build). The report-text guards are the U12 `exes`-stage
kills of the verdict module's wording mutants.
-/

namespace FVA.Trust.Check

open FVA.Trust Lean

/-! ## Code lines (D11): comments + doc comments out; string, char and `«…»` contents in -/

-- Lean's own tokenizer (`FVA.Trust.Lines`): the counts the lexer it replaced gave, + Mathlib
-- notation outside the collector's token table
#eval show IO Unit from do
  let env ← mkEmptyEnvironment
  for (src, n) in ([
      ("def s := \"--x\"", 1),
      ("-- comment", 0),
      ("/- c -/ def x := 1", 1),
      ("/- multi\nline -/ def y := 2", 1),
      ("/- c\n-/ def hidden : Prop := False", 1),
      ("/-- doc -/", 0),
      ("/-! module doc\n  def notCode := 1\n-/", 0),
      ("/- /- nested -/ still a comment -/", 0),
      ("def c := '\"' -- quote char", 1),
      ("def h' := 1 -- prime", 1),
      ("def α' := '-'", 1),
      ("def r := r#\"a \"-- b\"#", 1),
      ("def m := \"a\n-- not a comment\nb\"", 3),
      ("def q := \"a\\\"--\" -- c", 1),
      ("def e := '\\''  /- c\n -/ x", 2),
      ("def «a--b» := 1", 1),
      ("\n\n  \n", 0),
      ("theorem t : ∑ i ∈ s, f i ≤ 3 := by\n  -- c\n  simp", 2),
      -- code after a doc comment, a token alone on its line, CRLF line ends
      ("/-- doc -/\ndef x := 1", 1), ("x\n-- c", 1), ("def x := 1\r\n-- c\r\ndef y := 2", 2),
      ("a\r\nb\r\nc", 3)] :
      List (String × Nat)) do
    unless codeLines env src == n do
      throw <| .userError s!"codeLines {repr src} = {codeLines env src}, pinned {n}"

/-! ## Listed commands (U36 C3, C5): by Lean's tokenizer, one entry per position, with its line -/

-- every command token in code position, one per line
#eval show IO Unit from do
  let env ← mkEmptyEnvironment
  let got := (listedTokens env ("\n".intercalate commandTokens)).toList
  unless got == commandTokens.zipIdx 1 do
    throw <| .userError s!"listedTokens over commandTokens = {got}"

#eval show IO Unit from do
  let env ← mkEmptyEnvironment
  for (src, want) in ([
      -- Mathlib's `eval%` splits in the builtin table: adjacency decides; `eval %` is `HMod`
      ("def c := eval% (1 + 1)", [("eval%", 1)]), ("def n := eval % 3", []),
      ("def n := eval/- c -/% 3", []),
      -- attribute names, escaped or not, after `local`/`scoped`/`-`; never their arguments
      ("@[term_elab foo] def f := 1", [("term_elab", 1)]),
      ("attribute [«term_elab» Lean.Parser.Term.hole] Lean.Elab.Term.elabHole", [("term_elab", 1)]),
      ("@[inherit_doc term_elab] def x := 1", []), ("@[macro K] def m := 1", [("macro", 1)]),
      ("@[simp, local command_elab x] def f := 1", [("command_elab", 1)]),
      ("@[foo [bar, term_parser]] def x := 1", []), ("attribute [local instance] foo", []),
      ("attribute [-builtin_init] x", [("builtin_init", 1)]),
      ("@[app_unexpander Foo] def u := 1", [("app_unexpander", 1)]),
      ("@[scoped tactic t] def t := 1", [("tactic", 1)]),
      ("def term_elab := 1\ndef app_unexpander := 2", []),
      -- terms interpolated into a string literal (one string token to the tokenizer); a plain
      -- literal's braces read as one too, and an escaped `\{`, unknown to the plain-string
      -- tokenizer, leaves the rest of the line to it as code (both conservative); raw strings
      -- and chars hold none
      ("def s := s!\"{((by_elab return default) : Nat)}\"", [("by_elab", 1)]),
      ("def t := s!\"{f \"x\"} {include_str \"p\"}\"", [("include_str", 1)]),
      ("def p := \"{#eval}\"", [("#eval", 1)]), ("def e := s!\"\\{#eval}\"", [("#eval", 1)]),
      ("def r := r\"{#eval}\"", []), ("def c := '{'", []),
      -- comments, doc comments, identifiers holding a listed word, escaped names
      ("-- #eval\n/- run_cmd -/\n/-- set_option -/\ndef x := 1", []),
      ("def elaborate := macroName syntaxTree set_optionX myinitialize x.meta Foo.initialize",
        []), ("def «run_cmd» := 1", []),
      -- every place, in order, with its line (CRLF ends, non-ASCII text before)
      ("def α := 1\r\nset_option pp.all true\r\n-- ∀ #eval\r\n#exit",
        [("set_option", 2), ("#exit", 4)]),
      ("@[macro K] macro \"x\" : term => `(1)", [("macro", 1), ("macro", 1)])] :
      List (String × List (String × Nat))) do
    let got := (listedTokens env src).toList
    unless got == want do
      throw <| .userError s!"listedTokens {repr src} = {got}, pinned {want}"

#guard (ruleSyntax { (default : Report) with
    reviewModules := [⟨"M", ["M.n"], ["run_cmd at line 3"], true, 1⟩] }).map
      (fun i => (i.tag, i.detail)) ==
  [("syntax", "M declares syntax, elaborators or initializers: M.n"),
   ("syntax", "M: run_cmd at line 3 (runs code or changes elaboration)")]

/-! ## Bounded JSON (D70): an exponent Lean's parser would expand aborts nothing -/

-- claim attachment labels (U29f E2a): a blob a certificate accepts vs a blob a program claim reads
#guard FVA.Tool.Trust.attachLabel "blob" (some `FVA.Cert.SortedPerm) =
  "accepted output of FVA.Cert.SortedPerm"
#guard FVA.Tool.Trust.attachLabel "blob" none = "file data"
#guard FVA.Tool.Trust.attachLabel "artifact" none = "artifact"
#guard FVA.Tool.Trust.attachLabel "native" none = "native"
#guard !(FVA.parseJson "[1e9999999999]").isOk
#guard !(FVA.parseJson "{\"n\": -2.5E+4097}").isOk
#guard (FVA.parseJson "[1.5e3, 2E-4096, \"1e9999999999\", true, null]").isOk
#guard (FVA.parseJson "{\"a\\\"e99999\": 0}").isOk

/-! ## Report text (E4): status words, link faults in check order, the canary count, axioms -/

#guard ([.accept, .reject, .decline "", .crash, .timeout] : List Status).map statusName ==
  ["accepted", "rejected", "declined", "crashed", "timed out"]
#guard ([.accept, .reject, .decline "x", .crash, .timeout] : List Status).map statusWord ==
  ["accept", "reject", "decline", "crash", "timeout"]
#guard Link.problems ⟨"L.lean", .wasm, true, true, true, true, true⟩ == []
#guard Link.problems ⟨"L.lean", .wasm, false, false, false, false, false⟩ ==
  ["the file is missing or outside the project", "`bytes` is not the file's bytes",
   "`len` is not the file's size", "`decode_eq` is missing or mistyped",
   "the module is not its generator's output for the file"]
#guard (ruleChecker { (default : Report) with
    canarySet := ["a", "b", "c"], selected := ["k"], replay := [⟨"k", "lean", .accept⟩],
    canaries := [⟨"k", "a", .reject⟩] }).map (·.detail) ==
  ["k did not decide 2 pinned canaries (first: b; missing file: scripts/fetch-canaries; " ++
   "timeout: --canary-limit)"]
-- U41 (contract U38 C11): each (selected kernel, canary) pair once, nothing outside the selection
-- or the set, no timeout; the selection + set themselves
#guard (ruleChecker { (default : Report) with
    canarySet := ["a"], selected := ["k"],
    canaries := [⟨"k", "a", .reject⟩, ⟨"k", "a", .reject⟩, ⟨"j", "a", .reject⟩,
      ⟨"k", "z", .timeout⟩] }).map (·.detail) ==
  ["k ran 2 times on a", "j ran on a: no selected kernel on a pinned canary",
   "k ran on z: no selected kernel on a pinned canary",
   "k timed out on the canary z (--canary-limit)"]
#guard (ruleChecker { (default : Report) with
    canarySet := ["a", "a"], selected := ["k", "k"] }).map (·.detail) ==
  ["a kernel is selected twice", "the canary set names a canary twice",
   "k did not decide 2 pinned canaries (first: a; missing file: scripts/fetch-canaries; " ++
   "timeout: --canary-limit)",
   "k did not decide 2 pinned canaries (first: a; missing file: scripts/fetch-canaries; " ++
   "timeout: --canary-limit)"]
#guard (ruleChecker { (default : Report) with canarySet := [], selected := [] }).map (·.detail) ==
  ["no kernel is selected", "no pinned canary set: the kernels are untested"]
-- an accept passes only as a known pair a reject of the same canary catches
#guard (ruleChecker { (default : Report) with
    canarySet := ["a"], selected := ["k", "j"], known := [("k", "a")],
    canaries := [⟨"k", "a", .accept⟩, ⟨"j", "a", .reject⟩] }).map (·.detail) == []
#guard (ruleChecker { (default : Report) with
    canarySet := ["a"], selected := ["k", "j"], known := [("j", "a")],
    canaries := [⟨"k", "a", .accept⟩, ⟨"j", "a", .reject⟩] }).map (·.detail) ==
  ["k accepted the known-false canary a"]
#guard (ruleReplay { (default : Report) with
    exportOk := true, selected := ["k", "n"],
    replay := [⟨"k", "lean", .accept⟩, ⟨"k", "lean", .accept⟩, ⟨"x", "con", .accept⟩] }).map
  (·.detail) == ["k ran 2 times on the export", "n did not run on the export",
    "x ran but is not selected"]
-- an export that failed: its runs are absent by construction, so no per-kernel issue
#guard (ruleReplay { (default : Report) with
    exportOk := false, selected := ["k"] }).map
  (·.detail) == ["the export failed", "no kernel outside Lean's own lineage accepted the export"]
#guard (ruleReplay { (default : Report) with
    exportOk := true, selected := ["k", "n"],
    replay := [⟨"k", "lean", .accept⟩, ⟨"n", "con", .decline "limit"⟩] }).map (·.detail) ==
  ["no kernel outside Lean's own lineage accepted the export"]
#guard (ruleReplay { (default : Report) with
    exportOk := true, selected := ["k", "n"],
    replay := [⟨"k", "lean", .timeout⟩, ⟨"n", "con", .accept⟩] }).map (·.detail) ==
  ["k timed out the export"]
#guard (ruleAxiom { (default : Report) with
    claims := [⟨"c", false, [⟨"p", ["propext", "Classical.choice", "Quot.sound", "sorryAx"]⟩],
      ["S"], .notRequired, [], []⟩] }).map (·.detail) == ["p (proof of c) depends on sorryAx"]
-- U37: a witness resting on `sorryAx` is an `[axiom]` like a proof, named by its role
#guard (ruleAxiom { (default : Report) with
    claims := [⟨"c", false, [⟨"p", []⟩], ["S"], .required "D", [⟨"w", ["sorryAx"]⟩], []⟩] }).map
  (·.detail) == ["w (witness of c) depends on sorryAx"]
-- U37 C3: one issue per claim without an accepted witness (its rejected lines folded in) or
-- without a derivable domain; a witnessed or domain-free claim none
#guard (ruleUnwitnessed { (default : Report) with
    claims := [⟨"c", false, [], [], .required "D", [], ["w: states another proposition: E"]⟩,
      ⟨"d", false, [], [], .unavailable "bound", [], []⟩,
      ⟨"e", false, [], [], .required "D", [⟨"x", []⟩], []⟩,
      ⟨"f", false, [], [], .notRequired, [], []⟩] }).map (fun i => (i.tag, i.detail)) ==
  [("unwitnessed", "c: input domain without a witness (prove it in a theorem marked " ++
      "@[fva_witness c] typed fva_obligation% c): D; rejected w: states another proposition: E"),
   ("unwitnessed", "d: domain unavailable: bound")]

#guard (ruleOlean { (default : Report) with tampered := ["M: x"] }).map
  (fun i => (i.tag, i.detail)) == [("olean", "M: x")]

#guard (ruleSubject { (default : Report) with subjectMeaning := ["I (M) is an instance"] }).map
    (fun i => (i.tag, i.detail)) == [("subject", "I (M) is an instance")]

/-! ## Status rules (U41, contract U38 C13 v2.3): the Lean runtime's fatal error (exit 1 +
`INTERNAL PANIC: `: con-leche's whole output past its address-space cap, and the same after a
partial stdout line) = crash for every kernel; exit 1 without it
= reject; exit 2 = decline; lean4lean's limit message on its final line stays a decline when an
earlier line quotes the panic text -/

/-- The status fva's rules give kernel `k`'s run that exited `code` with merged output `out`. -/
def statusOf (k : KernelDef) (code : Nat) (out : String) : Option Status :=
  (FvaRecheck.classifyWhy FvaRecheck.Regex.searchBytes (rulesFor k.declineOn)
    { «end» := .exited code, out := { bytes := out.toUTF8.toList, complete := true },
      err := { bytes := [], complete := true } }).1

#guard kernelDefs.all fun k => statusOf k 1 "INTERNAL PANIC: out of memory\n" == some .crash &&
  statusOf k 1 "Fva.declINTERNAL PANIC: out of memory\nFva.rest\n" == some .crash
#guard kernelDefs.all fun k => statusOf k 1 "error: Fva.x: type mismatch\n" == some .reject
#guard kernelDefs.all fun k =>
  statusOf k 2 "INTERNAL PANIC: out of memory\n" == some (.decline "")
#guard (kernelDefs.filter (·.id == "lean4lean")).all fun k =>
  statusOf k 1 ("Fva.«INTERNAL PANIC: x»\n" ++
    "uncaught exception: at Fva.y: (kernel) deep recursion detected\n") ==
    some (.decline "deep recursion detected")

/-! ## Subject meaning (D8): an occurrence is a subject function's input only directly under one -/

#guard occurrences (fun c => c == `S.f || c == `S.i)
    (mkApp2 (.const `Core.g []) (.const `S.i []) (mkApp (.const `S.f []) (.const `S.i []))) ==
  #[(`S.i, false), (`S.f, false), (`S.i, true)]

/-! ## Link kinds (U9): a blob has no `decode_eq`; every other part counts as for a lifted module -/

#guard Link.problems ⟨"B.lean", .blob, true, true, true, false, true⟩ == []
#guard Link.problems ⟨"B.lean", .blob, false, false, false, false, false⟩ ==
  ["the file is missing or outside the project", "`bytes` is not the file's bytes",
   "`len` is not the file's size", "the module is not its generator's output for the file"]
#guard (⟨"B.lean", .blob, true, true, true, false, true⟩ : Link).ok
#guard !(⟨"L.lean", .wasm, true, true, true, false, true⟩ : Link).ok
#guard Link.problems ⟨"L.lean", .wasm, true, true, true, false, true⟩ ==
  ["`decode_eq` is missing or mistyped"]

/-- Write a Lake manifest pinning `pkgs` (name, url, rev) under packages directory `dir`. -/
def writeManifest (root : System.FilePath) (dir : String)
    (pkgs : List (String × String × String)) : IO Unit := do
  IO.FS.createDirAll root
  let ps := pkgs.map fun (name, url, rev) =>
    Json.mkObj [("type", "git"), ("name", name), ("url", url), ("rev", rev)]
  IO.FS.writeFile (root / "lake-manifest.json")
    (Json.mkObj [("packagesDir", dir), ("packages", Json.arr ps.toArray)]).compress

/-- Check out package `name` under `root/dir` with `.git/HEAD` = `head`. -/
def checkout (root : System.FilePath) (dir name head : String) : IO Unit := do
  IO.FS.createDirAll (root / dir / name / ".git")
  IO.FS.writeFile (root / dir / name / ".git" / "HEAD") (head ++ "\n")

/-- Fail the build unless `got = want`. -/
def expect {α : Type} [BEq α] [ToString α] (what : String) (got want : α) : IO Unit :=
  unless got == want do throw <| .userError s!"{what}: got {got}, want {want}"

-- Sandbox (D12, U36 C6): the full mode unshares the user namespace and denies nested ones;
-- `nested` and `noNet` keep their arguments; each mode's word names it again
#eval show IO Unit from IO.FS.withTempDir fun tmp => do
  let has (m : FVA.Tool.Sandbox.Mode) (flag : String) : IO Bool :=
    return (← FVA.Tool.Sandbox.bwrapArgs tmp "/sysroot" #[] m).contains flag
  expect "full: user namespace" (← has .full "--unshare-user") true
  expect "full: nested ones denied" (← has .full "--disable-userns") true
  expect "nested: allowed" (← has .nested "--disable-userns") false
  expect "nested: unshared" (← has .nested "--unshare-all") true
  expect "noNet: allowed" (← has .noNet "--disable-userns") false
  expect "words" (([.full, .nested, .noNet, .off] : List FVA.Tool.Sandbox.Mode).all fun m =>
    FVA.Tool.Sandbox.Mode.ofWord m.word == m) true

-- Mathlib origin (F2): only packages pinned exactly as FVA pins them, checked out at that pin
#eval show IO Unit from IO.FS.withTempDir fun tmp => do
  let fva := tmp / "fva"
  writeManifest fva ".lake/packages"
    [("mathlib", "u/m", "a1"), ("batteries", "u/b", "b1"), ("aesop", "u/a", "c1"),
     ("Qq", "u/q", "d1")]
  let proj := tmp / "proj"
  writeManifest proj ".lake/packages"
    [("mathlib", "u/m", "a1"), ("batteries", "u/b", "b2"), ("aesop", "u/a", "c1"),
     ("Qq", "u/fork", "d1"), ("evil", "u/e", "e1")]
  for (name, head) in [("mathlib", "a1"), ("batteries", "b2"), ("aesop", "c2"), ("Qq", "d1"),
      ("evil", "e1")] do
    checkout proj ".lake/packages" name head
  let root ← IO.FS.realPath proj
  -- re-pinned (batteries), checked out elsewhere (aesop), forked (Qq), unknown (evil): project
  expect "trusted packages" (← trustedPackages root fva)
    #[root / ".lake" / "packages" / "mathlib"]
  -- the manifest's own packages directory is honored
  let proj2 := tmp / "proj2"
  writeManifest proj2 "deps" [("mathlib", "u/m", "a1")]
  checkout proj2 "deps" "mathlib" "a1"
  let root2 ← IO.FS.realPath proj2
  expect "custom packagesDir" (← trustedPackages root2 fva) #[root2 / "deps" / "mathlib"]

-- `.olean` pins (D48): the digest `scripts/make-olean-pins` computes in bash (sha256 of
-- "h1 h2 h3", "-" for an absent part); a pinned module with other bytes or no pin is reported
#eval show IO Unit from IO.FS.withTempDir fun tmp => do
  IO.FS.writeFile (tmp / "A.olean") "a"
  IO.FS.writeFile (tmp / "B.olean") "a"
  IO.FS.writeFile (tmp / "B.olean.server") "b"
  let a := tmp / "A.olean"
  let b := tmp / "B.olean"
  let ds ← oleanDigests #[a, b]
  expect "one part" (ds.get? a.toString)
    (some "c545c97dc734611e19c187b71324e981e60fb69b9ca7c9f5bcf246cda8880076")
  expect "two parts" (ds.get? b.toString)
    (some "d1c3aac6ba205523e88d33c47cb692371f8a22454ad65e0c575e84fe9093b27e")
  let pins : Std.HashMap String String :=
    ({} : Std.HashMap String String).insert "A" (ds.getD a.toString "")
      |>.insert "B" (ds.getD a.toString "")
  expect "mismatches" (← oleanMismatches pins #[(`A, a), (`B, b), (`C, a)])
    #[s!"B: compiled files differ from the pinned bytes ({b})",
      s!"C: not in the pinned .olean set ({a})"]

-- Link artifact path (F4): relative, no `..`, inside the project after symlinks
#eval show IO Unit from IO.FS.withTempDir fun tmp => do
  let proj := tmp / "proj"
  IO.FS.createDirAll (proj / "sub")
  IO.FS.writeFile (proj / "a.wasm") ""
  IO.FS.writeFile (tmp / "outside.wasm") ""
  let ln ← IO.Process.output
    { cmd := "ln", args := #["-s", (tmp / "outside.wasm").toString, (proj / "link.wasm").toString] }
  expect "ln rc" ln.exitCode 0
  let root ← IO.FS.realPath proj
  let ok (src : String) : IO Bool := return (← artifactPath root src).isSome
  expect "a.wasm" (← ok "a.wasm") true
  expect "absent file (reported absent later)" (← ok "missing.wasm") true
  expect "parent escape" (← ok "../outside.wasm") false
  expect "dot-dot inside" (← ok "sub/../a.wasm") false
  expect "absolute" (← ok (tmp / "outside.wasm").toString) false
  expect "symlink escape" (← ok "link.wasm") false

-- Replay statuses (F5 → U38 C13's fva rules, the package's classifier): exit codes, plus
-- lean4lean's limit messages on its final exception line turning rc 1 into decline
/-- What fva's rules give kernel `k` exiting `code` with (merged) output `out`. -/
def st (k : String) (code : Nat) (out : String) (complete := true) : Option Status :=
  let rules := ((kernelDefs.find? (·.id == k)).map fun d => rulesFor d.declineOn).getD []
  FvaRecheck.classify (fun _ _ => none) rules
    { «end» := .exited code, out := { bytes := out.toUTF8.toList, complete },
      err := { bytes := [], complete := true } }

#guard kernelDefs.map (·.id) ==
  ["leanchecker", "leanchecker-paranoid", "lean4lean", "nanoda", "con-leche", "con-ron"]
#guard st "leanchecker" 0 "" == some .accept
#guard st "leanchecker" 1 "type mismatch\n" == some .reject
#guard st "leanchecker" 2 "" == some (.decline "")
#guard st "leanchecker" 101 "panic\n" == some .crash
#guard st "leanchecker" 139 "" == some .crash
-- only lean4lean's limits decline
#guard st "leanchecker" 1 "uncaught exception: at X: (kernel) deep recursion detected\n" ==
  some .reject
#guard st "lean4lean" 1 "uncaught exception: at X: (kernel) deterministic timeout\n" ==
  some (.decline "deterministic timeout")
#guard st "lean4lean" 1
  "uncaught exception: at X: (kernel) deep recursion detected, use set_option\n" ==
  some (.decline "deep recursion detected, use set_option")
#guard st "lean4lean" 1 "uncaught exception: at X: (kernel) unknown constant 'Char.ofNat'\n" ==
  some (.decline "unknown constant 'Char.ofNat'")
#guard st "lean4lean" 1 "uncaught exception: at X: (kernel) declaration type mismatch\n" ==
  some .reject
-- D61: only the final exception's message decides; lean4lean prints the declarations it checks,
-- and a message can quote a declaration's name
#guard st "lean4lean" 1
  "deterministic timeout\nuncaught exception: at Y: (kernel) declaration type mismatch\n" ==
  some .reject
#guard st "lean4lean" 1 ("uncaught exception: at «deterministic timeout»: (kernel) declaration " ++
  "type mismatch, '«deterministic timeout»' has type\n") == some .reject
#guard st "lean4lean" 1 ("uncaught exception: at «x: (kernel) unknown constant»: (kernel) " ++
  "declaration type mismatch\n") == some .reject
#guard st "lean4lean" 1 "uncaught exception: deep recursion detected\n" ==
  some (.decline "deep recursion detected")
-- output cut short: the final line is unknown, so a limit message never declines
#guard st "lean4lean" 1 "uncaught exception: at X: (kernel) deterministic timeout\n"
  (complete := false) == some .reject
-- a decline's reason is capped at 1,024 bytes
#guard (st "lean4lean" 1 ("uncaught exception: at X: (kernel) deterministic timeout " ++
  String.ofList (List.replicate 2000 'x'))).map (fun
    | .decline d => d.utf8ByteSize
    | _ => 0) == some 1024

/-! ## A stopped kernel's final line (D124) -/

-- the last non-empty line, CR + blank lines skipped, the bundle's roots scrubbed
#guard FVA.Tool.Bundle.finalLine [("/r", "<root>")]
  "x\n/r/a: internal error: fuel exhausted: f [at theorem T]\r\n\n".toUTF8 ==
  some "<root>/a: internal error: fuel exhausted: f [at theorem T]"
#guard FVA.Tool.Bundle.finalLine [] " \n\n".toUTF8 == none
-- cut at 200 characters + an ellipsis
#guard (FVA.Tool.Bundle.finalLine [] (String.ofList (List.replicate 300 'a')).toUTF8).map
  (·.length) == some 201

/-! ## The matrix's canary attempts at a time (D127): one per 8 GiB free, 1 to 4 -/

#guard FVA.Tool.Trust.matrixJobs (16 * 10 ^ 9) == 1
#guard FVA.Tool.Trust.matrixJobs (13 * 2 ^ 30) == 1
#guard FVA.Tool.Trust.matrixJobs (16 * 2 ^ 30) == 2
#guard FVA.Tool.Trust.matrixJobs (55 * 2 ^ 30) == 4
#guard FVA.Tool.Trust.matrixJobs (4 * 2 ^ 30) == 1
#guard FVA.Tool.Trust.numAfter "MemAvailable:" "MemAvailable:   15995392 kB" == some 15995392
#guard FVA.Tool.Trust.numAfter "MemAvailable:" "MemFree: 1 kB" == none

end FVA.Trust.Check
