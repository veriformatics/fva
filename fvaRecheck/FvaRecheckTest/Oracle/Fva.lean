import FvaRecheckTest.Oracle.Obs

/-! Independent port of fva @ 78ac9174, FVA/Trust/Replay.lean:17–84,138–142
(status type: FVA/Spec/Trust.lean:150–152). Only IO and Obs/Expect adapters differ. -/

namespace FvaRecheckTest.Oracle
namespace Fva

inductive Status where
  | accept | reject | decline | crash | timeout
deriving Repr, DecidableEq, Inhabited

/-- A kernel binary bundled with the toolchain. -/
structure Kernel where
  /-- Report name. -/
  name : String
  /-- Implementation lineage (`"lean"` = Lean's own kernel family: lean4lean ports its
  inductive types). -/
  lineage : String
  /-- Binary name in the toolchain's `bin/`. -/
  bin : String
  /-- Arguments; `EXPORT` and `CONFIG` are replaced by the paths. -/
  args : List String
  /-- Messages that turn an exit code 1 into a decline (the kernel ran out of a resource; it
  never decided the file), matched at the start of its final exception's message
  (`finalMessage`). -/
  declineOn : List String := []
  /-- An absolute binary path in place of the toolchain's (planted kernels in checks). -/
  binPath : Option String := none
  /-- Run with the main thread's stack unlimited (`ulimit -s unlimited`). -/
  bigStack : Bool := false

/-- The con kernels' worker threads (U35, `docs/contracts/U35-ci-envelope.md`): at the host's
thread count each holds ≈ 8–9 GB on CppEH's export, and `fva trust` runs nanoda + con-leche +
con-ron as one batch (21 GB when the peaks meet on a 16 GB runner); at 2 they hold 4.6 + 5.5 GB
for +33 % / +42 % wall (1: half again, at +75 % / +82 %). -/
def conJobs : Nat := 2

/-- Every bundled kernel (Lake `Check.lean` `bundledKernels` + `leanchecker`). -/
def kernels : List Kernel :=
  [{ name := "leanchecker", lineage := "lean", bin := "leanchecker",
     args := ["--silent", "--from-export", "EXPORT"] },
   { name := "leanchecker-paranoid", lineage := "lean", bin := "leanchecker-paranoid",
     args := ["--silent", "--from-export", "EXPORT"] },
   -- lean4lean (export mode) exits 1 on its own limits, never on a refuted proof: its recursion
   -- limit (FVA's self export, `instrStep_sound`), its heartbeat limit (Lz4Wasm's 433-step
   -- encoder run by `kernel_rfl`; no flag raises it) and constants it needs before the export
   -- introduces them (`Char.ofNat` under a string literal, `Decidable.intro` under `Nat.mod`)
   { name := "lean4lean", lineage := "lean", bin := "lean4lean", args := ["--import", "EXPORT"],
     declineOn := ["deep recursion detected", "deterministic timeout", "unknown constant"] },
   -- nanoda checks on its main thread (`num_threads` 1, `nanodaConfig`): its worker threads get
   -- a fixed stack, which FVA's own export overflows (the decoder proofs' term depth)
   { name := "nanoda", lineage := "nanoda", bin := "nanoda_bin", args := ["CONFIG"],
     bigStack := true },
   { name := "con-leche", lineage := "con", bin := "con-leche",
     args := [s!"--jobs={conJobs}", "EXPORT"] },
   { name := "con-ron", lineage := "con", bin := "con-ron",
     args := [s!"--jobs={conJobs}", "EXPORT"] }]

/-- The default run set: Lean's kernel + con-leche, whose default mode carries a machine-checked
guarantee that no file declaring a theorem of `False` is accepted. -/
def defaultKernels : List String := ["leanchecker", "con-leche"]

/-- The message of a kernel's final `uncaught exception:` line: after its last `: (kernel) `
(lean4lean: `uncaught exception: at <name>: (kernel) <message>`), else after the prefix. Only
this line decides a decline: lean4lean prints the declarations it checks, and a message may
quote a declaration's name, so a name such as «deterministic timeout» must match nothing. -/
def finalMessage (out : String) : String :=
  match (out.splitOn "\n").reverse.find? (·.startsWith "uncaught exception: ") with
  | some l =>
    if (l.splitOn ": (kernel) ").length > 1 then (l.splitOn ": (kernel) ").getLast!
    else (l.drop "uncaught exception: ".length).toString
  | none => ""

/-- Status of a kernel exit (`none` = the wall limit hit). -/
def statusOf : Option UInt32 → Status
  | none => .timeout
  | some 0 => .accept
  | some 1 => .reject
  | some 2 => .decline
  | some _ => .crash

def asExpect : Status → Expect
  | .accept => .status "accept" ""
  | .reject => .status "reject" ""
  | .decline => .status "decline" ""
  | .crash => .status "crash" ""
  | .timeout => .status "timeout" ""

-- runKernel's status tail; readFile is reached only on reject with a declineOn list.
def runStatus (k : Kernel) (o : Obs) : Expect := Id.run do
  match o.«end» with
  | .setup _ | .protocol _ => return .infra
  | .timedOut => return asExpect (statusOf none)
  | .exited n =>
    let rc := UInt32.ofNat n
    let st := statusOf (if rc == 124 || rc == 137 then none else some rc)
    if st == .reject && !k.declineOn.isEmpty then
      let some out := String.fromUTF8? o.out | return .ioError
      let msg := finalMessage out
      if k.declineOn.any (msg.startsWith ·) then return asExpect .decline
    return asExpect st

end Fva

def fva (kernel : String) (o : Obs) : Expect :=
  match Fva.kernels.find? (·.name == kernel) with
  | some k => Fva.runStatus k o
  | none => .infra

end FvaRecheckTest.Oracle
