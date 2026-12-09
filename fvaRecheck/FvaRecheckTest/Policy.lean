import FvaRecheck

/-! Named cases for C2–C4 (contract `docs/contracts/U38-recheck.md`): each expected value is read
from the contract's text, so a plant in a specification and its evaluator together (C15) still
turns a case red. -/

namespace FvaRecheckTest.Policy

open FvaRecheck

def r (k l : String) (s : Status) : Run := ⟨k, l, s⟩
def lc (s : Status) : Run := r "leanchecker" "lean" s
def lcp (s : Status) : Run := r "leanchecker-paranoid" "lean" s
def cl (s : Status) : Run := r "con-leche" "con" s
def nd (s : Status) : Run := r "nanoda" "nanoda" s

/-- (name, value, expected). -/
def policyCases : List (String × Bool × Bool) :=
  let two := ["leanchecker", "con-leche"]
  [("fva: both accept", Policy.fva.eval two [lc .accept, cl .accept], true),
   ("fva: Lean's alone accepts", Policy.fva.eval two [lc .accept, cl (.decline "x")], false),
   ("fva: a decline passes", Policy.fva.eval two [lc (.decline "x"), cl .accept], true),
   ("fva: an empty decline passes", Policy.fva.eval two [lc (.decline ""), cl .accept], true),
   ("fva: a reject fails", Policy.fva.eval two [lc .reject, cl .accept], false),
   ("fva: a crash fails", Policy.fva.eval two [lc .crash, cl .accept], false),
   ("fva: a timeout fails", Policy.fva.eval two [lc .timeout, cl .accept], false),
   ("fva: a repeated run fails", Policy.fva.eval two [lc .accept, cl .accept, cl .accept], false),
   ("fva: an unselected run fails", Policy.fva.eval two [lc .accept, cl .accept, nd .accept],
     false),
   ("fva: a missing run fails", Policy.fva.eval two [cl .accept], false),
   ("fva: an empty selection fails", Policy.fva.eval [] [], false),
   ("fva: a repeated selection fails",
     Policy.fva.eval ["con-leche", "con-leche"] [cl .accept], false),
   ("fva: Lean's lineage alone fails",
     Policy.fva.eval ["leanchecker", "leanchecker-paranoid"] [lc .accept, lcp .accept], false),
   ("fvapi: Lean + nanoda accept",
     Policy.fvapi.eval ["leanchecker", "nanoda"] [lc .accept, nd .accept], true),
   ("fvapi: a named decline passes",
     Policy.fvapi.eval ["leanchecker", "nanoda", "con-leche"]
       [lc .accept, nd .accept, cl (.decline "feature")], true),
   ("fvapi: a blank decline fails",
     Policy.fvapi.eval ["leanchecker", "nanoda", "con-leche"]
       [lc .accept, nd .accept, cl (.decline " \t")], false),
   ("fvapi: leanchecker required",
     Policy.fvapi.eval ["leanchecker-paranoid", "nanoda"] [lcp .accept, nd .accept], false),
   ("fvapi: another lineage required",
     Policy.fvapi.eval ["leanchecker", "leanchecker-paranoid"] [lc .accept, lcp .accept], false),
   ("fvdep: all three accept",
     Policy.fvdep.eval ["leanchecker", "con-leche", "nanoda"] [lc .accept, cl .accept, nd .accept],
     true),
   ("fvdep: a named decline fails",
     Policy.fvdep.eval ["leanchecker", "con-leche", "nanoda"]
       [lc .accept, cl (.decline "feature"), nd .accept], false),
   ("fvdep: a required kernel unselected fails",
     Policy.fvdep.eval ["leanchecker", "con-leche"] [lc .accept, cl .accept], false)]

def c (k n : String) (s : Status) : CanaryRun := ⟨k, n, s⟩

def coveredCases : List (String × Bool × Bool) :=
  let sel := ["leanchecker", "con-leche"]
  let bad := ["b1", "b2"]
  let allReject := [c "leanchecker" "b1" .reject, c "leanchecker" "b2" .reject,
    c "con-leche" "b1" .reject, c "con-leche" "b2" .reject]
  let acc := [c "leanchecker" "b1" .accept, c "leanchecker" "b2" .reject,
    c "con-leche" "b1" .reject, c "con-leche" "b2" .reject]
  [("covered: every pair rejects", covered sel bad [] allReject, true),
   ("covered: an empty bad set", covered sel [] [] [], false),
   ("covered: an empty selection", covered [] bad [] [], false),
   ("covered: a missing pair", covered sel bad [] allReject.tail, false),
   ("covered: a repeated pair", covered sel bad [] (allReject ++ [c "leanchecker" "b1" .reject]),
     false),
   ("covered: an extra canary run",
     covered sel bad [] (allReject ++ [c "leanchecker" "good" .reject]), false),
   ("covered: an unselected kernel's run",
     covered sel bad [] (allReject ++ [c "nanoda" "b1" .reject]), false),
   ("covered: a timeout", covered sel bad [] (allReject.set 0 (c "leanchecker" "b1" .timeout)),
     false),
   ("covered: crash + decline count as observed",
     covered sel bad [] [c "leanchecker" "b1" .crash, c "leanchecker" "b2" (.decline ""),
       c "con-leche" "b1" .reject, c "con-leche" "b2" .reject], true),
   ("covered: a known accept caught by a reject",
     covered sel bad [("leanchecker", "b1")] acc, true),
   ("covered: an unknown accept", covered sel bad [] acc, false),
   ("covered: a known accept another kernel's canary pair names",
     covered sel bad [("con-leche", "b1")] acc, false),
   ("covered: a known accept with no reject of its canary",
     covered sel bad [("leanchecker", "b1")]
       (acc.set 2 (c "con-leche" "b1" .crash)), false)]

def u (s : String) : List UInt8 := s.toUTF8.data.toList

def obs (e : End) (out : String) (outComplete : Bool := true) : Obs :=
  ⟨e, ⟨u out, outComplete⟩, ⟨[], true⟩⟩

def noRe : Search := fun _ _ => none

def classifyCases : List (String × Option Status × Option Status) :=
  let firstWins : List Rule :=
    [{ exits := [1], tests := [], yields := .reject },
      { exits := [1], tests := [], yields := .accept }]
  let anyCode : List Rule := [{ exits := [], tests := [], yields := .accept }]
  let needsAll : List Rule :=
    [{ exits := [1], tests := [.complete .out], yields := .decline { source := .none } }]
  let digits : List Rule :=
    [{ exits := [0], tests := [.digitsBetween .out .whole (u "accepted ") (u " decls\n")]
       yields := .accept }]
  let capped : List Rule :=
    [{ exits := [2], tests := []
       yields := .decline
         { source := .select .out .whole, cutLast := some " t=", cap := some 10 } }]
  [("classify: the first matching rule", classify noRe firstWins (obs (.exited 1) ""),
     some .reject),
   ("classify: a code above 128 crashes before the rules",
     classify noRe anyCode (obs (.exited 139) ""), some .crash),
   ("classify: 128 reaches the rules", classify noRe anyCode (obs (.exited 128) ""), some .accept),
   ("classify: a cut stream fails complete",
     classify noRe needsAll (obs (.exited 1) "x" false), some .crash),
   ("classify: a whole stream passes complete",
     classify noRe needsAll (obs (.exited 1) "x"), some (.decline "")),
   ("classify: no rule → crash", classify noRe needsAll (obs (.exited 3) ""), some .crash),
   ("classify: timedOut", classify noRe firstWins (obs .timedOut ""), some .timeout),
   ("classify: setup = no status", classify noRe firstWins (obs (.setup "m") ""), none),
   ("classify: protocol = no status", classify noRe firstWins (obs (.protocol "m") ""), none),
   ("classify: digits between", classify noRe digits (obs (.exited 0) "accepted 12 decls\n"),
     some .accept),
   ("classify: no digits", classify noRe digits (obs (.exited 0) "accepted  decls\n"),
     some .crash),
   ("classify: a digit-free middle", classify noRe digits (obs (.exited 0) "accepted 1x decls\n"),
     some .crash),
   ("classify: cut then cap",
     classify noRe capped (obs (.exited 2) "abcdefghijklmnop t=9"), some (.decline "abcdefg...")),
   ("classify: within the cap", classify noRe capped (obs (.exited 2) "abcdefghij t=1"),
     some (.decline "abcdefghij"))]

/-- Runs every case; the number that failed. -/
def run : IO Nat := do
  let mut bad := 0
  for (name, got, want) in policyCases ++ coveredCases do
    if got != want then
      IO.eprintln s!"FAIL {name}: got {got}, expected {want}"
      bad := bad + 1
  for (name, got, want) in classifyCases do
    if got != want then
      IO.eprintln s!"FAIL {name}: got {repr got}, expected {repr want}"
      bad := bad + 1
  let n := policyCases.length + coveredCases.length + classifyCases.length
  IO.println s!"Named cases: {n}, {bad} failed"
  return bad

end FvaRecheckTest.Policy
