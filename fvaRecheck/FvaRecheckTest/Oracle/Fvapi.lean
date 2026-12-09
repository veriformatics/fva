import FvaRecheckTest.Oracle.Obs

import FvaRecheckTest.Oracle.Regex

/-! Independent port of fvapi @ 2b5a9525a8c6: Verify/Replay/Decision.lean:7–29;
Verify/Profile.lean:35–52 (classifier-relevant fields), Verify/Policy.lean:34–57,
verify/profile.json (all six KernelSpecs, projection). -/

namespace FvaRecheckTest.Oracle
namespace Fvapi

inductive Mapped where
  | accept
  | reject
  | decline
  deriving DecidableEq, Repr

structure KernelSpec where
  statusMap : List (Nat × Mapped)
  declinePattern : Option String
  crashPattern : Option String
  deriving Repr

inductive KernelStatus where
  | accept
  | reject
  | decline (feature : String)
  | crash
  | timeout
  deriving DecidableEq, Repr

def KernelStatus.admissible : KernelStatus → Bool
  | .accept => true
  | .decline feature => !feature.trimAscii.isEmpty
  | .reject | .crash | .timeout => false

/-- The deadline flag comes from the supervisor. A missing capture is malformed (crash);
a matched blank capture stays a decline fact, whose inadmissibility P1 judges. -/
def adaptStatus (spec : KernelSpec) (rc : Option Nat) (timedOut : Bool)
    (stderr : String) : KernelStatus × Option String :=
  if timedOut then (.timeout, none)
  else match rc with
  | none => (.crash, none)
  | some rc =>
    if rc > 128 then (.crash, none)
    else match spec.statusMap.lookup rc with
    | some .accept => (.accept, none)
    | some .reject =>
      if (spec.crashPattern.bind (Regex.search · stderr)).isSome then (.crash, none)
      else (.reject, none)
    | some .decline =>
      if (spec.crashPattern.bind (Regex.search · stderr)).isSome then (.crash, none)
      else match spec.declinePattern.bind (Regex.search · stderr) with
      | none => (.crash, some "unnamed_unsupported")
      | some feature => (.decline feature,
          if feature.trimAscii.isEmpty then some "unnamed_unsupported" else none)
    | none => (.crash, none)

def mapStatus (spec : KernelSpec) (rc : Option Nat) (timedOut : Bool)
    (stderr : String) : KernelStatus :=
  (adaptStatus spec rc timedOut stderr).1

-- The actual service profile: none of its status maps contains a decline.
def profiles : List (String × KernelSpec) :=
  [("leanchecker", ⟨[(0, .accept), (1, .reject)], none, none⟩),
   ("leanchecker-paranoid", ⟨[(0, .accept), (1, .reject)], none, none⟩),
   ("lean4lean", ⟨[(0, .accept), (1, .reject)], some "unknown constant '?([A-Za-z0-9_.']+)", some
       "deep recursion detected"⟩),
   ("nanoda", ⟨[(0, .accept), (1, .reject)], none, none⟩),
   ("con-leche", ⟨[(0, .accept), (1, .reject)], none, none⟩),
   ("con-ron", ⟨[(0, .accept), (1, .reject)], none, none⟩)]

def asExpect : KernelStatus → Expect
  | .accept => .status "accept" ""
  | .reject => .status "reject" ""
  | .decline feature => .status "decline" feature
  | .crash => .status "crash" ""
  | .timeout => .status "timeout" ""

-- Replay/Process.lean:61–73; the supervisor's stderr is empty in this mapping.
def runStatus (spec : KernelSpec) (o : Obs) : Expect :=
  let stderr := (String.fromUTF8? o.err).getD ""
  match o.«end» with
  | .setup _ | .protocol _ => .infra
  | .timedOut => asExpect ((adaptStatus spec none true stderr).1)
  | .exited n => asExpect ((adaptStatus spec (some n) false stderr).1)

end Fvapi

def fvapi (kernel : String) (o : Obs) : Expect :=
  match Fvapi.profiles.lookup kernel with
  | some spec => Fvapi.runStatus spec o
  | none => .infra

end FvaRecheckTest.Oracle
