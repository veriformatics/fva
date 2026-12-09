import FvaRecheckTest.Oracle.Fva
import FvaRecheckTest.Oracle.Fvdep
import FvaRecheckTest.Oracle.Fvapi
import FvaRecheckTest.Oracle.RegexRef
import FvaRecheckTest.Oracle.Vectors
import Std.Data.HashSet.Basic

namespace FvaRecheckTest.Oracle

def expected (v : Vector) : Expect :=
  match v.tool with
  | "fva" => fva v.kernel v.obs
  | "fvdep" => fvdep v.kernel v.obs
  | "fvapi" => fvapi v.kernel v.obs
  | _ => .infra

private def result (name : String) (ok : Bool) : IO Nat := do
  unless ok do IO.eprintln s!"FAIL {name}"
  return if ok then 0 else 1

-- fvdep's nonrepresentable KFrame states still get the upstream exact fixture assertions.
private def depFrameCases : List (String × Bool) :=
  let run (o : Fvdep.Outcome) (f : Fvdep.KFrame) : Fvdep.KernelRun :=
    ⟨o, f, "Lean default kernel accepts the solution\n".toUTF8, .empty, true, 600⟩
  let ok (c : Fvdep.Child) (files : Nat) (full : Bool) := Fvdep.KFrame.ok c files full
  let shape k r := (Fvdep.kernelStatus k r).shape
  let f (line : Nat) (held : Bool) := (s!"tool/Tests.lean:{line} @ a69c26c77fd7", held)
  [f 3506 (shape .lean (run (.setupFailed "bwrap: x") (ok (.exited 0) 0 false)) == .infra
      .sandboxSetup),
   f 3508 (shape .lean (run .protocol (ok (.exited 0) 0 false)) == .infra .sandboxSetup),
   f 3509 (Fvdep.kernelStatus .nanoda (run .timedOut .invalid) == .status (.timeout 600)),
   f 3510 (shape .lean (run (.exited 0) .invalid) == .infra .io),
   f 3511 (shape .lean (run (.exited 0) .overflow) == .infra .io),
   f 3512 (shape .lean (run (.exited 0) (ok (.exited 1) 0 false)) == .infra .io),
   f 3513 (shape .lean (run (.exited 0) (ok (.exited 0) 1 false)) == .infra .io),
   f 3514 (shape .lean (run (.exited 0) (ok (.exited 0) 0 true)) == .infra .io),
   f 3515 (Fvdep.kernelStatus .lean (run (.exited 127) (ok (.notStarted "exec failed") 0 false)) ==
     .infra .io "the step did not start: exec failed"),
   f 3517 (shape .lean (run (.exited 137) (ok (.signaled 9) 0 false)) == .crash),
   f 3518 (shape .lean (run (.exited 0) (ok (.signaled 9) 0 false)) == .infra .io),
   f 3519 (shape .lean (run (.exited 0) (ok (.exited 0) 0 false)) == .accept)]

-- fva's first six tests use this custom declineOn, not the full lean4lean list.
private def fvaFixtureCases : List (String × Bool) :=
  let k : Fva.Kernel := {
    name := "k", lineage := "lean", bin := "k", args := ["EXPORT"],
    declineOn := ["deep recursion detected"] }
  (fvaSourceCases.take 6).map (fun c =>
    (c.vector.name ++ " / custom declineOn", Fva.runStatus k c.vector.obs == c.expected)) ++
  [("FVATest/Trust.lean:289 @ 78ac9174 / custom timeout",
    Fva.runStatus {k with declineOn := []} (textObs .timedOut "" "") == .status "timeout" "")]

-- fvapi Tests.lean:28–32: a custom profile (not one of verify/profile.json's six entries).
private def mappedKernel : Fvapi.KernelSpec :=
  { statusMap := [(0, .accept), (3, .reject), (4, .decline)]
    declinePattern := some "^UNSUPPORTED:(.*)$"
    crashPattern := some "deep recursion detected" }

private def apiFixtureCases : List (String × Bool) :=
  let k := mappedKernel
  let signalMap := { k with statusMap := [(128, .accept), (129, .accept)] }
  let noDecline := { k with declinePattern := none }
  let f (line : Nat) (held : Bool) := (s!"Tests.lean:{line} @ 2b5a9525a8c6", held)
  [f 163 (Fvapi.adaptStatus { k with declinePattern := some "^a*a*(b?)$" } (some 4) false "aa" ==
      (.decline "", some "unnamed_unsupported")),
   f 169 (Fvapi.mapStatus k (some 0) false "UNSUPPORTED:x" == .accept),
   f 170 (Fvapi.mapStatus k (some 3) false "UNSUPPORTED:x" == .reject),
   f 171 (Fvapi.mapStatus k (some 4) false "UNSUPPORTED:x" == .decline "x"),
   f 174 (Fvapi.adaptStatus signalMap (some 128) false "" == (.accept, none)),
   f 175 (Fvapi.adaptStatus signalMap (some 129) false "" == (.crash, none)),
   f 176 (Fvapi.adaptStatus signalMap (some 128) true "" == (.timeout, none)),
   f 180 (Fvapi.mapStatus k (some 0) true "" == .timeout),
   f 181 (Fvapi.mapStatus k (some 137) true "" == .timeout),
   f 186 (Fvapi.mapStatus k (some 3) false "deep recursion detected" == .crash),
   f 187 (Fvapi.mapStatus k (some 4) false "deep recursion detected" == .crash),
   f 188 (Fvapi.mapStatus noDecline (some 4) false "UNSUPPORTED:x" == .crash),
   f 190 (Fvapi.mapStatus k (some 0) false "deep recursion detected" == .accept),
   f 192 (Fvapi.adaptStatus k (some 4) false "no feature mapping" == (.crash, some
       "unnamed_unsupported")),
   f 194 (Fvapi.adaptStatus noDecline (some 4) false "UNSUPPORTED:x" == (.crash, some
       "unnamed_unsupported"))] ++
  [none, some 9, some 124, some 137, some 143].map (fun rc =>
    f 179 (Fvapi.mapStatus k rc false "UNSUPPORTED:x" == .crash)) ++
  ["no feature mapping", "UNSUPPORTED:", "UNSUPPORTED: "].map (fun s =>
    f 185 (!(Fvapi.mapStatus k (some 4) false s).admissible)) ++
  ["", " ", "\t\r"].map (fun feature =>
    f 198 (Fvapi.adaptStatus k (some 4) false ("UNSUPPORTED:" ++ feature) ==
      (.decline feature, some "unnamed_unsupported")))

-- Additional source integration cases at the classifier boundary only, not OS/process claims.
private def apiIntegrationCases : List (String × Bool) :=
  let k := { mappedKernel with crashPattern := none }
  let f (line : Nat) (label : String) (held : Bool) :=
    (s!"TestsU2/fixtures.py:{line} @ 2b5a9525a8c6 / fake-kernel.py:32–50 / {label}", held)
  [f 221 "reject" (Fvapi.mapStatus k (some 3) false "rejected\n" == .reject),
   f 222 "timeout" (Fvapi.mapStatus k (some 124) true "" == .timeout),
   f 223 "signal" (Fvapi.mapStatus k (some 143) false "" == .crash),
   f 224 "unmapped" (Fvapi.mapStatus k (some 9) false "UNSUPPORTED:x\n" == .crash),
   f 225 "unmatched decline" (Fvapi.adaptStatus k (some 4) false "no feature mapping\n" ==
     (.crash, some "unnamed_unsupported")),
   f 226 "empty decline" (Fvapi.adaptStatus k (some 4) false "UNSUPPORTED:\n" ==
     (.decline "", some "unnamed_unsupported")),
   f 227 "space decline" (Fvapi.adaptStatus k (some 4) false "UNSUPPORTED: \n" ==
     (.decline " ", some "unnamed_unsupported")),
   f 228 "reject despite decline line" (Fvapi.mapStatus k (some 3) false "UNSUPPORTED:x\n" ==
       .reject),
   f 234 "named decline" (Fvapi.mapStatus k (some 4) false "UNSUPPORTED:x\n" == .decline "x"),
   f 238 "accept despite decline line" (Fvapi.mapStatus k (some 0) false "UNSUPPORTED:x\n" ==
       .accept),
   ("tests/replay/ruled.py:147, tests/replay/actor.py:147–149 @ 2b5a9525a8c6",
     Fvapi.adaptStatus { k with statusMap := [(0, .accept), (4, .decline)] }
       (some 4) false "no supported-feature diagnostic\n" == (.crash, some "unnamed_unsupported"))]

private def checks (label : String) (cases : List (String × Bool)) : IO Nat := do
  let mut failed := 0
  for (name, ok) in cases do failed := failed + (← result name ok)
  IO.println s!"SelfCheck {label}: {cases.length} cases, {failed} failed"
  (← IO.getStdout).flush
  return failed

def vectorSeed : Nat := 122

def vectorsPerTool : Nat := 3000

private def statusTag : Expect → String
  | .infra => "infra"
  | .ioError => "ioError"
  | .status word _ => word

-- Generated data are run through the ports to expose missing/degenerate sample classes;
-- MAIN compares these same observations with the rule tables in the differential spike.
private def generatedCheck : IO Nat := do
  let vs := generated vectorSeed vectorsPerTool
  let mut failed := 0
  let tags := ["accept", "reject", "decline", "crash", "timeout", "infra", "ioError"]
  for t in ["fva", "fvdep", "fvapi"] do
    let group := vs.filter (·.tool == t)
    let got := group.map (statusTag ∘ expected)
    let counts := tags.map fun tag => s!"{tag}={(got.filter (· == tag)).length}"
    IO.println s!"Generated {t}: seed={vectorSeed}, {group.length} vectors, {String.intercalate ",
        " counts}"
    (← IO.getStdout).flush
    failed := failed + (← result (t ++ " generated count/status word")
      (group.length == vectorsPerTool && got.all tags.contains))
    let required := if t == "fvapi" then ["accept", "reject", "crash", "timeout", "infra"]
      else ["accept", "reject", "decline", "crash", "timeout", "infra"]
    failed := failed + (← result (t ++ " generated coverage") (required.all got.contains))
  return failed

def selfCheck : IO Nat := do
  let mut failed := 0
  for t in ["fva", "fvdep", "fvapi"] do
    let cs := namedCases.filter (·.vector.tool == t)
    let mut errs := 0
    for c in cs do
      let got := expected c.vector
      if got != c.expected then
        IO.eprintln (s!"FAIL {t}/{c.vector.kernel}: {c.vector.name}: got {repr got}; expected " ++
            s!"{repr c.expected}")
        errs := errs + 1
    IO.println s!"SelfCheck {t} named: {cs.length} cases, {errs} failed"
    (← IO.getStdout).flush
    failed := failed + errs
  failed := failed + (← checks "fva custom" fvaFixtureCases)
  failed := failed + (← checks "fvdep frames" depFrameCases)
  failed := failed + (← checks "fvapi custom" apiFixtureCases)
  failed := failed + (← checks "fvapi integration inputs" apiIntegrationCases)
  return failed + (← generatedCheck)

structure RegexCase where
  name : String
  pat : String
  text : String
  want : Option (Option String)

private def regexSrc (line : Nat) (pat text : String) (want : Option (Option String)) : RegexCase :=
  ⟨s!"Tests.lean:{line} @ 2b5a9525a8c6", pat, text, want⟩

private def regexEdge (pat text : String) (want : Option (Option String)) : RegexCase :=
  ⟨"regex boundary / verify/profile.json + Tests.lean:117–167 @ 2b5a9525a8c6", pat, text, want⟩

def regexNamed : List RegexCase :=
  [regexSrc 118 "^UNSUPPORTED:(.*)$" "noise\nUNSUPPORTED:x\n" (some (some "x")),
   regexSrc 119 "^UNSUPPORTED:(.*)$" "UNSUPPORTED:" (some (some "")),
   regexSrc 120 "^UNSUPPORTED:(.*)$" "UNSUPPORTED: \t" (some (some " \t")),
   regexSrc 121 "^UNSUPPORTED:(.*)$" "prefix UNSUPPORTED:x" (some none),
   regexSrc 123 "unknown constant '?([A-Za-z0-9_.']+)" "error: unknown constant 'Nat.missing" (some
       (some "Nat.missing")),
   regexSrc 125 "unknown constant '?([A-Za-z0-9_.']+)" "unknown constant Foo_2" (some (some
       "Foo_2")),
   regexSrc 127 "deep recursion detected" "error: deep recursion detected" (some (some "")),
   regexSrc 129 "^(ab)+$" "abab" (some (some "ab")),
   regexSrc 130 "^([a-c]*[^0-9]?)\\.$" "abcx." (some (some "abcx")),
   regexSrc 134 "^a*(a*)$" "aaa" (some (some "")),
   regexSrc 136 "^(a*)*$" "a" (some (some "")),
   regexSrc 138 "(a*b+)" "bab" (some (some "b")),
   regexSrc 139 "(b+a*)" "bab" (some (some "ba")),
   regexSrc 141 "^U:(.*)$" "noise\nU: \t\nU:named" (some (some " \t")),
   regexSrc 142 "U:([a-z]+)" "U:a U:longer" (some (some "a")),
   regexSrc 143 "a?(ab)?" "ab" (some (some "ab")),
   regexSrc 144 "^U:(.*)$" "U:\nU:named" (some (some "")),
   regexSrc 146 "^(\\r)$" "\r" (some (some "\r")),
   regexSrc 147 "^(\\t)$" "\t" (some (some "\t")),
   regexSrc 148 "^([a\\-z])$" "-" (some (some "-")),
   regexSrc 149 "^([a\\-z])$" "b" (some none),
   regexSrc 150 "^([a-a])$" "a" (some (some "a")),
   regexSrc 151 "^([a-a])$" "b" (some none),
   regexSrc 152 "^(\\n)$" "\n" (some none),
   regexSrc 154 "^(a+)$" "" (some none),
   regexSrc 154 "^(a+)$" "a" (some (some "a")),
   regexSrc 157 "(x)[^a]" "xb" (some (some "x")),
   regexSrc 157 "(x)[^a]" "xa" (some none),
   regexSrc 159 "(x)[a]" "xa" (some (some "x")),
   regexSrc 159 "(x)[a]" "xb" (some none),
   regexSrc 161 "^a*a*(b?)$" "aa" (some (some "")),
   regexSrc 162 "a*a*a*a*(b?)$" "" (some (some "")),
   regexSrc 166 "(b)" "ab" (some (some "b")),
   regexSrc 166 "(a*)$" "b" (some (some "")),
   regexSrc 167 "^(a*)$" "" (some (some "")),
   regexSrc 131 "(" "" none,
   regexSrc 131 "[" "" none,
   regexSrc 131 "[z-a]" "" none,
   regexSrc 131 "(a)(b)" "" none,
   regexSrc 131 "*x" "" none,
   regexSrc 131 "a|b" "" none,
   regexSrc 131 "\\" "" none,
   regexEdge "unknown constant '?([A-Za-z0-9_.']+)" "unknown constant " (some none),
   regexEdge "unknown constant '?([A-Za-z0-9_.']+)" "unknown constant '" (some (some "'")),
   regexEdge "unknown constant '?([A-Za-z0-9_.']+)" "unknown constant ''" (some (some "'")),
   regexEdge "unknown constant '?([A-Za-z0-9_.']+)" "unknown constant 'λ" (some (some "'")),
   regexEdge "unknown constant '?([A-Za-z0-9_.']+)" "unknown constant λ" (some none),
   regexEdge "unknown constant '?([A-Za-z0-9_.']+)" "unknown constants Foo" (some none),
   regexEdge "unknown constant '?([A-Za-z0-9_.']+)" "unknown constant Foo-2" (some (some "Foo")),
   regexEdge "unknown constant '?([A-Za-z0-9_.']+)" "unknown constant\nFoo" (some none),
   regexEdge "unknown constant '?([A-Za-z0-9_.']+)"
       "unknown constant X_2.\r\nunknown constant Longer" (some (some "X_2.")),
   regexEdge "deep recursion detected" "deep recursion detecte" (some none),
   regexEdge "deep recursion detected" "deep recursion detectedx" (some (some "")),
   regexEdge "deep recursion detected" "Deep recursion detected" (some none),
   regexEdge "deep recursion detected" "deep recursion\ndetected" (some none),
   regexEdge "deep recursion detected" "deep recursion detected\r\n" (some (some "")),
   regexEdge "^(\\d)$" "d" (some (some "d")),
   regexEdge "^(\\d)$" "1" (some none),
   regexEdge "^([λ-ω]+)$" "λμω" (some (some "λμω")),
   regexEdge "^([^λ-ω]+)$" "😀a" (some (some "😀a")),
   regexEdge "^([\\]a]+)$" "]a" (some (some "]a")),
   regexEdge "^()$" "" (some (some "")),
   regexEdge "^(a?)+$" "a" (some (some "")),
   regexEdge "^a?(ab)?$" "ab" (some (some "ab")),
   regexEdge "^U:(.*)$" "noise\nU:λ\r\nU:next" (some (some "λ\r")),
   regexEdge "" "a" (some (some "")),
   regexEdge "[]" "" none,
   regexEdge "[^]" "" none,
   regexEdge "^*" "" none,
   regexEdge "$+" "" none,
   regexEdge "a**" "" none,
   regexEdge "(a(b))" "" none,
   regexEdge ")" "" none,
   regexEdge "[\\]" "" none,
   regexEdge "a|" "" none,
   regexEdge "a??" "" none]

private def portRegex (pat text : String) : Option (Option String) :=
  match Regex.compile pat with
  | .error _ => none
  | .ok _ => some (Regex.search pat text)

private def words (alphabet : List String) : Nat → List String
  | 0 => [""]
  | n + 1 => alphabet.flatMap fun c => (words alphabet n).map (c ++ ·)

-- The full pattern/text domain of fvapi's tests/verify/regex-oracle.py:136–222 @ 2b5a9525a8c6.
-- The source generates its own finite greedy AST histories; here parse and check those spellings
-- against RegexRef. Deduplicate pairs as the Python corpus dictionary does.
def upstreamRegexPairs : List (String × String) := Id.run do
  let lines := (List.range 4).flatMap (words ["a", "b"])
  let lines := lines ++ ["λ", "😀", "aλ", "λa", "\r", "\t", "-", "z", ".", "d", "a\tb", "a\rb"]
  let atoms := ["a", "b", "λ", "😀", "\\r", "\\t", "\\.", "-", "d", ".", "[a-b]", "[^a]",
    "[a-a]", "[a\\-z]", "[\\r\\t]", "[λ-ω]"]
  let quants := ["", "*", "+", "?"]
  let mut pairs : Array (String × String) := #[]
  for atom in atoms do
    for q in quants do
      for pat in ["(" ++ atom ++ q ++ ")", "^(" ++ atom ++ q ++ ")$", "(x)" ++ atom ++ q] do
        for line in lines ++ ["xa", "xb", "xλ", "x\t"] do pairs := pairs.push (pat, line)
  let pool := ["a", "b", "a*", "a?", "b+", ".*"]
  let bodies := [""] ++ pool ++ (pool.flatMap fun a => pool.map (a ++ ·)) ++ ["^a*", "a?$", "^$"]
  let contexts := [("", ""), ("^", "$"), ("a*", "$"), ("a?", "b?"),
    ("^a*a*", "$"), ("a*a*a*a*", "$")]
  for body in bodies do
    for q in quants do
      for (before, after) in contexts do
        let pat := before ++ "(" ++ body ++ ")" ++ q ++ after
        for line in lines do pairs := pairs.push (pat, line)
  for n in [2:9] do
    let pat := "^" ++ String.join (List.replicate n "a*") ++ "(b?)$"
    for len in [:9] do
      let line := String.ofList (List.replicate len 'a')
      pairs := pairs.push (pat, line) |>.push (pat, line ++ "b")
  for text in ["noise\nU: \t\nU:named", "U:\nU:named", "U:a U:longer", "U:λ\r\nU:later"] do
    pairs := pairs.push ("^U:(.*)$", text)
  pairs := pairs.push ("^(\\d)$", "d") |>.push ("^(\\n)$", "\n") |>.push ("a?(ab)?", "ab")
  for pat in ["deep recursion detected", "^U:(.*)$", "unknown constant '?([A-Za-z0-9_.']+)",
      "^(ab)+$"] do
    for line in ["", "a", "abab", "U:λ\r", "U: \t", "deep recursion detected",
        "error: deep recursion detected",
        "unknown constant 'Nat.missing", "unknown constant Foo_2", "unknown constant ''",
        "error: unknown constant 'Nat.missing", "noise"] do pairs := pairs.push (pat, line)
  let mut seen : Std.HashSet (String × String) := {}
  let mut unique := #[]
  for pair in pairs do
    unless seen.contains pair do
      seen := seen.insert pair
      unique := unique.push pair
  return unique.toList

private def choose (xs : Array String) : StateM Nat String := do
  let n ← draw xs.size
  return xs[n]?.getD ""

private def genTerm : StateM Nat String := do
  let atom ← choose #["a", "b", "c", "x", ".", "λ", "😀", "\\r", "\\t", "\\n", "\\d", "\\.",
    "[a-c]", "[^ab]", "[a\\-z]", "[a-a]", "[λ-ω]", "[\\]a]", "^", "$"]
  if atom == "^" || atom == "$" then return atom
  return atom ++ (← choose #["", "", "*", "+", "?"])

private def genSequence : StateM Nat String := do
  let len ← draw 4
  let mut s := ""
  for _ in [:len] do s := s ++ (← genTerm)
  return s

private def genPattern : StateM Nat String := do
  match ← draw 6 with
  | 0 => choose #["(", ")", "[]", "[^]", "[z-a]", "\\", "a|b", "*", "(a)(b)", "^*", "a??"]
  | 1 => genSequence
  | 2 => choose #["^UNSUPPORTED:(.*)$", "deep recursion detected",
      "unknown constant '?([A-Za-z0-9_.']+)"]
  | _ => return (← genSequence) ++ "(" ++ (← genSequence) ++ ")" ++
      (← choose #["", "*", "+", "?"]) ++ (← genSequence)

private def genText : StateM Nat String := do
  if (← draw 4) == 0 then
    return ← choose #["aabba", "U:λ\nU:later", "\r\n", "UNSUPPORTED:x", "UNSUPPORTED: \t",
      "unknown constant 'Nat.missing", "unknown constant ", "deep recursion detecte",
          "deep recursion detected",
      "error: unknown constant Foo_2", "λ😀", "x\t"]
  let len ← draw 9
  let mut s := ""
  for _ in [:len] do
    s := s ++ (← choose #["a", "b", "a", "b", "c", "x", "λ", "😀", "\n", "\r", "\t", "-", ".", "]",
        "z"])
  return s

def regexGenerated (seed n : Nat) : List (String × String) :=
  ((do
    let mut pairs : Array (String × String) := #[]
    for _ in [:n] do pairs := pairs.push (← genPattern, ← genText)
    return pairs.toList : StateM Nat (List (String × String))).run seed).1

private def checkRegexPairs (label : String) (pairs : List (String × String)) : IO Nat := do
  let mut failed := 0
  for (pat, text) in pairs do
    let a := portRegex pat text
    let b := regexRef pat text
    if a != b then
      IO.eprintln s!"FAIL regex {label}: {repr pat} / {repr text}; port={repr a}, ref={repr b}"
      failed := failed + 1
  IO.println s!"Regex {label}: {pairs.length} pairs, {failed} failed"
  (← IO.getStdout).flush
  return failed

def regexSeed : Nat := 90373

def regexCount : Nat := 6000

def regexCheck : IO Nat := do
  let mut failed := 0
  for c in regexNamed do
    let a := portRegex c.pat c.text
    let b := regexRef c.pat c.text
    if a != c.want || b != c.want then
      IO.eprintln (s!"FAIL regex {c.name}: {repr c.pat} / {repr c.text}; port={repr a}, " ++
          s!"ref={repr b}, expected={repr c.want}")
      failed := failed + 1
  IO.println s!"Regex named: {regexNamed.length} cases, {failed} failed"
  (← IO.getStdout).flush
  failed := failed + (← checkRegexPairs "upstream corpus domain" upstreamRegexPairs)
  failed := failed + (← checkRegexPairs s!"generated seed={regexSeed}" (regexGenerated regexSeed
      regexCount))
  return failed

end FvaRecheckTest.Oracle
