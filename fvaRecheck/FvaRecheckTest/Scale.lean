import FvaRecheckTest.Tables

/-! Scale (pre-mortem S1): classification of outputs far past today's — 300,000 lines, and 2.1 MB
on one line — finishes in linear time without exhausting the stack. -/

namespace FvaRecheckTest.Scale

open FvaRecheck

/-- `n` copies of `line`, each ended by a line feed. -/
def repeatLines (line : List UInt8) (n : Nat) : List UInt8 := Id.run do
  let mut acc : Array UInt8 := #[]
  for _ in [0:n] do
    acc := acc ++ line.toArray
    acc := acc.push 10
  return acc.toList

def obsOut (code : Nat) (out : List UInt8) : Obs := ⟨.exited code, ⟨out, true⟩, ⟨[], true⟩⟩
def obsErr (code : Nat) (err : List UInt8) : Obs := ⟨.exited code, ⟨[], true⟩, ⟨err, true⟩⟩

/-- (name, status, expected) at `n` lines and one line of `7n` bytes. -/
def cases (n : Nat) : List (String × Option Status × Option Status) :=
  let manyLines := repeatLines (Tables.u "decl") n ++
    Tables.u "uncaught exception: at X: (kernel) deep recursion detected\n"
  let longLine := Tables.u "uncaught exception: " ++ List.replicate (7 * n) (97 : UInt8) ++ [10]
  let longDecline := Tables.u "con-leche: not implemented yet: " ++ List.replicate (7 * n) 120
  [("lean4lean decline after 300,000 lines",
     classify Regex.searchBytes (Tables.fva "lean4lean") (obsOut 1 manyLines),
     some (.decline "deep recursion detected")),
   ("lean4lean 2 MB final line without its marker",
     classify Regex.searchBytes (Tables.fva "lean4lean") (obsOut 1 longLine), some .reject),
   ("con-leche 2 MB decline line, cut + cap",
     classify Regex.searchBytes (Tables.fvdep "con-leche") (obsErr 2 longDecline),
     some (.decline ("con-leche: not implemented yet: " ++ String.ofList (List.replicate 989 'x') ++
       "...")))]

/-- fva's out-of-memory rule (a regex over the merged capture, exit 1) before its exit-1 reject. -/
def oomRules : List Rule :=
  [{ exits := [1], tests := [.regex .out "INTERNAL PANIC: "], yields := .crash },
   { exits := [1], tests := [], yields := .reject }]

/-- (name, status, expected) for one line of `7n` bytes under `oomRules`: the literal absent, then
after the line's bytes (mid-line, as buffered output leaves it). -/
def regexCases (n : Nat) : List (String × Option Status × Option Status) :=
  let line := List.replicate (7 * n) (97 : UInt8)
  [("regex literal absent from a 2 MB line",
     classify Regex.searchBytes oomRules (obsOut 1 (line ++ [10])), some .reject),
   ("regex literal at the end of a 2 MB line",
     classify Regex.searchBytes oomRules
       (obsOut 1 (line ++ Tables.u "INTERNAL PANIC: out of memory\n")), some .crash)]

/-- Starts `Regex.matchLineRuns` runs its cursor from on that 2 MB line under `oomRules`' pattern:
its two ends alone, since no character of the line opens `INTERNAL PANIC: ` (the start skip; one
start per byte without it). -/
def regexRuns (n : Nat) : Nat :=
  match Regex.compile "INTERNAL PANIC: " with
  | .ok p => (Regex.matchLineRuns p (String.ofList (List.replicate (7 * n) 'a'))).2
  | .error _ => 0

/-- Runs the cases under a wall bound far above linear time (a quadratic scan never ends); the
size is read at run time (`FVARECHECK_SCALE_LINES`, default 300,000) so the cases are computed
inside the bound, never hoisted into initialization. -/
def run : IO Nat := do
  let n := ((← IO.getEnv "FVARECHECK_SCALE_LINES").bind String.toNat?).getD 300000
  let t0 ← IO.monoMsNow
  let mut bad := 0
  for (name, got, want) in cases n do
    if got != want then
      IO.eprintln s!"FAIL scale {name}: got {(repr got).pretty.take 120}"
      bad := bad + 1
  let ms := (← IO.monoMsNow) - t0
  if ms > 60000 then
    IO.eprintln s!"FAIL scale: {ms} ms"
    bad := bad + 1
  let t1 ← IO.monoMsNow
  let rcs := regexCases n
  for (name, got, want) in rcs do
    if got != want then
      IO.eprintln s!"FAIL scale {name}: got {(repr got).pretty.take 120}"
      bad := bad + 1
  let runs := regexRuns n
  if runs != 2 then
    IO.eprintln s!"FAIL scale: the regex ran its cursor from {runs} starts of the 2 MB line, want 2"
    bad := bad + 1
  let msRegex := (← IO.monoMsNow) - t1
  if msRegex > 60000 then
    IO.eprintln s!"FAIL scale: regex cases {msRegex} ms"
    bad := bad + 1
  IO.println
    s!"Scale cases: {(cases n).length + rcs.length} at {n} lines, {bad} failed, {ms} + {msRegex} ms"
  return bad

end FvaRecheckTest.Scale
