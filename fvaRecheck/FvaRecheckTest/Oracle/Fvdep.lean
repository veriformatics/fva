import FvaRecheckTest.Oracle.Obs

/-! Independent port of fvdep @ a69c26c77fd7: Judge/Kernel.lean:62–212, Evidence.lean:48–52,78–92,
Phase/Result.lean:12–22, Sandbox.lean:159–164, Index/Command.lean:27–30,
Profile/Check.lean:28–36 + Profile/Types.lean:26 (all under tool/FvdepCore/).
Keep the full KFrame/KResult seam for source fixture tests; Obs maps only the valid frame. -/

namespace FvaRecheckTest.Oracle
namespace Fvdep

inductive Kernel where
  | lean
  | conLeche
  | nanoda
  deriving DecidableEq, Repr

inductive KernelStatus where
  | accept
  | reject
  | crash
  | timeout (seconds : Nat)
  | decline (detail : String)
  deriving DecidableEq, Repr

inductive Infra where
  | sandboxSetup
  | toolMissing
  | adapter
  | fetchFailed
  | io
  deriving DecidableEq, Repr

inductive Outcome where
  | exited (code : Nat)
  | timedOut
  | setupFailed (detail : String)
  | protocol
  deriving DecidableEq, Repr

inductive Child where
  | exited (code : Nat)
  | signaled (signal : Nat)
  | notStarted (reason : String)
  deriving DecidableEq, Repr

/-- The helper's exit code for its child's status (R8). -/
def Child.helperExit : Child → Nat
  | .exited c => c
  | .signaled n => 128 + n
  | .notStarted _ => 127

def textOfBytes (b : ByteArray) : String :=
  match String.fromUTF8? b with
  | some s => s
  | none => String.ofList (b.data.toList.map fun x => Char.ofNat x.toNat)

def detailMax : Nat := 1024

/-- The longest prefix of `cs` within `n` UTF-8 bytes (it stops at the first character that does
not fit: a prefix ends on a character boundary). -/
def takeBytes : Nat → List Char → List Char
  | _, [] => []
  | n, c :: cs => if c.utf8Size ≤ n then c :: takeBytes (n - c.utf8Size) cs else []

/-- T's detail cap: a string over 1,024 UTF-8 bytes → its longest prefix of ≤ 1,021 bytes ending on
a character boundary + `...`. -/
def cutDetail (s : String) : String :=
  if s.utf8ByteSize ≤ detailMax then s
  else String.ofList (takeBytes (detailMax - 3) s.toList) ++ "..."

/-- K2's view of the step's frame: unreadable, over its cap, or the child's status + the data files
it carried + whether a tmpfs was full in the helper's sample after the child. -/
inductive KFrame where
  | invalid
  | overflow
  | ok (child : Child) (files : Nat) (full : Bool)
  deriving DecidableEq, Repr

/-- K2's input: one kernel step as U5 observed it + the two streams as kept (`whole` = no byte
dropped from either) + the step's deadline in seconds. -/
structure KernelRun where
  outcome : Outcome
  frame : KFrame
  stdout : ByteArray
  stderr : ByteArray
  whole : Bool
  deadline : Nat

/-- K2's result: infrastructure (exit 2, never a verdict) or the kernel's status (U2's). -/
inductive KResult where
  | infra (code : Infra) (detail : String)
  | status (s : KernelStatus)
  deriving DecidableEq, Repr

/-- A result without its texts (the claims' view: the details = tested presentation). -/
inductive KShape where
  | infra (code : Infra)
  | accept
  | reject
  | crash
  | timeout (seconds : Nat)
  | decline
  deriving DecidableEq, Repr

def KResult.shape : KResult → KShape
  | .infra c _ => .infra c
  | .status .accept => .accept
  | .status .reject => .reject
  | .status .crash => .crash
  | .status (.timeout s) => .timeout s
  | .status (.decline _) => .decline

/-- `b`'s bytes = `s`'s UTF-8. -/
def bytesAre (s : String) (b : ByteArray) : Bool := b.data.toList == s.toUTF8.data.toList

/-- `b`'s bytes begin with `p`'s UTF-8. -/
def bytesStart (p : String) (b : ByteArray) : Bool := p.toUTF8.data.toList.isPrefixOf b.data.toList

def isDigitByte (c : UInt8) : Bool := 48 ≤ c && c ≤ 57

def leanAccept : String := "Lean default kernel accepts the solution\n"

def leanReject : String := "Lean default kernel rejects the solution: "

def quotReject : String := "Quotient post-check rejects the solution: "

def conAcceptHead : String := "con-leche: accepted "

def conAcceptTail : String := " declarations (--verified)\n"

def conReject : String := "con-leche: invalid:"

def conDecline : String := "con-leche: not implemented yet:"

def nanodaReject : String := "Error: export file declares unpermitted axiom"

/-- con-leche's accept line: `con-leche: accepted <N> declarations (--verified)` + LF, N = one or
more decimal digits. -/
def isConAccept (b : ByteArray) : Bool :=
  let xs := b.data.toList
  let p := conAcceptHead.toUTF8.data.toList
  let q := conAcceptTail.toUTF8.data.toList
  p.isPrefixOf xs && q.isSuffixOf xs && p.length + q.length < xs.length &&
    ((xs.drop p.length).take (xs.length - p.length - q.length)).all isDigitByte

/-- A stream's lines, split at LF in bytes (each line decoded alone: a later invalid byte never
re-decodes an earlier line). -/
def splitLf : List UInt8 → List (List UInt8)
  | [] => [[]]
  | b :: rest =>
    if b == 10 then [] :: splitLf rest
    else
      match splitLf rest with
      | l :: ls => (b :: l) :: ls
      | [] => [[b]]

def lineText (l : List UInt8) : String :=
  textOfBytes (ByteArray.mk l.toArray)

/-- A decline's detail: the kernel's first stderr line, its run time (` t=…`) cut — two equal
declines must compare equal (U2's conflict check, K5's reuse) —, at most 1,024 bytes. -/
def declineDetail (err : ByteArray) : String :=
  let l := lineText ((splitLf err.data.toList).headD [])
  let core :=
    match l.splitOn " t=" with
    | [] => l
    | [x] => x
    | parts => " t=".intercalate parts.dropLast
  cutDetail core

/-- K2's accept per kernel + exit code: leanchecker 0 + exactly its accept line, con-leche 0 +
exactly its accept line, NanoDa 0 + no stdout; stderr empty. -/
def acceptsB : Kernel → Nat → ByteArray → ByteArray → Bool
  | .lean, 0, out, err => bytesAre leanAccept out && bytesAre "" err
  | .conLeche, 0, out, err => isConAccept out && bytesAre "" err
  | .nanoda, 0, out, err => bytesAre "" out && bytesAre "" err
  | _, _, _, _ => false

/-- K2's reject: leanchecker 1 + its rejection (or the accept line, then the quotient post-check's
rejection) on stdout; con-leche 1 + `invalid` on stderr; NanoDa 1 + an unpermitted axiom on
stderr. -/
def rejectsB : Kernel → Nat → ByteArray → ByteArray → Bool
  | .lean, 1, out, _ => bytesStart leanReject out || bytesStart (leanAccept ++ quotReject) out
  | .conLeche, 1, _, err => bytesStart conReject err
  | .nanoda, 1, _, err => bytesStart nanodaReject err
  | _, _, _, _ => false

/-- K2's decline: con-leche 2 + `not implemented yet` on stderr. -/
def declinesB : Kernel → Nat → ByteArray → Bool
  | .conLeche, 2, err => bytesStart conDecline err
  | _, _, _ => false

/-- K2's per-kernel table over the child's exit code + its streams: an accept (both streams whole),
else a reject, else a decline, else a crash. -/
def kernelTable (k : Kernel) (code : Nat) (out err : ByteArray) (whole : Bool) : KernelStatus :=
  if whole && acceptsB k code out err then .accept
  else
    if rejectsB k code out err then .reject
    else if declinesB k code err then .decline (declineDetail err) else .crash

/-- K2 (total, in order): U5's step observation first — setup + protocol failures, an unreadable or
over-cap frame, a status the helper contradicts, a data file, a full tmpfs, a child that never
started → infrastructure; the deadline → `timeout`; a signal → crash; then the kernel's table. -/
def kernelStatus (k : Kernel) (r : KernelRun) : KResult :=
  match r.outcome with
  | .setupFailed d => .infra .sandboxSetup d
  | .protocol => .infra .sandboxSetup "the step reported two exit codes"
  | .timedOut => .status (.timeout r.deadline)
  | .exited n =>
    match r.frame with
    | .invalid => .infra .io "the step helper failed"
    | .overflow => .infra .io "the step's outputs exceeded their cap"
    | .ok child files full =>
      if child.helperExit != n then .infra .io "the step helper failed"
      else
        if files != 0 then .infra .io "the kernel step wrote a file"
        else
          if full then .infra .io "the step exceeded a size cap"
          else
            match child with
            | .notStarted why => .infra .io s!"the step did not start: {why}"
            | .signaled _ => .status .crash
            | .exited c => .status (kernelTable k c r.stdout r.stderr r.whole)

def asExpect : KResult → Expect
  | .infra _ _ => .infra
  | .status .accept => .status "accept" ""
  | .status .reject => .status "reject" ""
  | .status .crash => .status "crash" ""
  | .status (.timeout _) => .status "timeout" ""
  | .status (.decline detail) => .status "decline" detail

def ofObs (o : Obs) : KernelRun :=
  let (outcome, frame) := match o.«end» with
    | .exited n => (Outcome.exited n, KFrame.ok (.exited n) 0 false)
    | .timedOut => (.timedOut, .invalid)
    | .setup msg => (.setupFailed msg, .invalid)
    | .protocol _ => (.protocol, .invalid)
  ⟨outcome, frame, o.out, o.err, o.outComplete && o.errComplete, 600⟩

end Fvdep

def fvdep (kernel : String) (o : Obs) : Expect :=
  let k : Option Fvdep.Kernel := match kernel with
    | "leanchecker" => some .lean
    | "con-leche" => some .conLeche
    | "nanoda" => some .nanoda
    | _ => none
  match k with
  | some k => Fvdep.asExpect (Fvdep.kernelStatus k (Fvdep.ofObs o))
  | none => .infra

end FvaRecheckTest.Oracle
