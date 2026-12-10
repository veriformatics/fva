import FvaRecheck.Profile
import FVA.Spec.Trust

/-!
# fva's kernel profile (trusted glue, contract `docs/contracts/U38-recheck.md` C11 + C13)

The six bundled kernels as `fvaRecheck` data: arguments, nanoda's configuration, the status rules
of C13's fva table (exit 0 accept, 1 reject, 2 decline; lean4lean's limit messages on its final
exception line → decline; any other exit → crash), the limits `--kernel-limit` + `--canary-limit`
set and the pins of `trust/kernel-pins.tsv`. The package launches, sandboxes + classifies.
-/

namespace FVA.Trust

open FvaRecheck

/-- The con kernels' worker threads (U35, `docs/contracts/U35-ci-envelope.md`): at the host's
thread count each holds ≈ 8–9 GB on CppEH's export, and paranoid's nanoda + con-leche + con-ron
check one batch (21 GB when the peaks meet on a 16 GB runner); at 2 they hold 4.6 + 5.5 GB for
+33 % / +42 % wall. -/
def conJobs : Nat := 2

/-- One kernel as fva runs it. -/
structure KernelDef where
  /-- Report name = the profile's kernel id. -/
  id : String
  /-- Implementation lineage (`"lean"` = Lean's own kernel family: lean4lean ports its inductive
  types). -/
  lineage : String
  /-- Binary in the toolchain's `bin/` (the pin table's `binary` column). -/
  bin : String
  argv : List (List Piece)
  /-- nanoda's configuration file. -/
  config : Option (List Piece) := none
  /-- nanoda checks on its main thread (`num_threads` 1): its worker threads get a fixed stack,
  which FVA's own export overflows (the decoder proofs' term depth). -/
  stack : Stack := .default
  /-- Final exception messages that make an exit 1 a decline: lean4lean exits 1 on its own
  limits, never on a refuted proof — its recursion limit (FVA's self export), its heartbeat limit
  (Lz4Wasm's 433-step encoder run by `kernel_rfl`; no flag raises it), constants it needs before
  the export introduces them (`Char.ofNat` under a string literal, `Decidable.intro` under
  `Nat.mod`). -/
  declineOn : List String := []

/-- nanoda's configuration (`unpermitted_axiom_hard_error`: without it nanoda skips an axiom
outside `permitted_axioms` and accepts the file, as it does the arena's `011_nonTypeAxiom`). -/
def nanodaTemplate : List Piece :=
  [.lit "{\"export_file_path\":\"", .exportPath,
   .lit ("\",\"nat_extension\":true,\"num_threads\":1,\"permitted_axioms\":[" ++
     ",".intercalate (standardAxioms.map fun a => s!"\"{a}\"") ++
     "],\"string_extension\":true,\"unpermitted_axiom_hard_error\":true,\"use_stdin\":false}")]

/-- Every bundled kernel (Lake `Check.lean` `bundledKernels` + `leanchecker`), in report order. -/
def kernelDefs : List KernelDef :=
  [{ id := "leanchecker", lineage := "lean", bin := "leanchecker",
     argv := [[.lit "--silent"], [.lit "--from-export"], [.exportPath]] },
   { id := "leanchecker-paranoid", lineage := "lean", bin := "leanchecker-paranoid",
     argv := [[.lit "--silent"], [.lit "--from-export"], [.exportPath]] },
   { id := "lean4lean", lineage := "lean", bin := "lean4lean",
     argv := [[.lit "--import"], [.exportPath]],
     declineOn := ["deep recursion detected", "deterministic timeout", "unknown constant"] },
   { id := "nanoda", lineage := "nanoda", bin := "nanoda_bin", argv := [[.configPath]],
     config := some nanodaTemplate, stack := .unlimited },
   { id := "con-leche", lineage := "con", bin := "con-leche",
     argv := [[.lit s!"--jobs={conJobs}"], [.exportPath]] },
   { id := "con-ron", lineage := "con", bin := "con-ron",
     argv := [[.lit s!"--jobs={conJobs}"], [.exportPath]] }]

/-- The default run set: Lean's kernel + con-leche, whose default mode carries a machine-checked
guarantee that no file declaring a theorem of `False` is accepted. `--paranoid` = every kernel. -/
def defaultKernels : List String := ["leanchecker", "con-leche"]

/-- The kernels a run selects. -/
def selection (paranoid : Bool) : List String :=
  if paranoid then kernelDefs.map (·.id) else defaultKernels

private def bytes (s : String) : List UInt8 := s.toUTF8.toList

/-- A kernel's final exception message: the last line starting `uncaught exception: `, after its
last `: (kernel) ` (lean4lean: `uncaught exception: at <name>: (kernel) <message>`). Only this
line decides a decline: lean4lean prints the declarations it checks, and a message may quote a
declaration's name. -/
def finalLine : Select := .lastWith (bytes "uncaught exception: ") (some (bytes ": (kernel) "))

/-- The Lean runtime's fatal errors (`lean_internal_panic`: an allocation past the address-space
cap, …) print `INTERNAL PANIC: ` and exit 1, which the kernels' own rejects also use: such an
exit is a crash, never a verdict (anywhere in the merged capture: buffered stdout can follow the
message, or precede it on its line). -/
def internalPanic : Rule :=
  { exits := [1], tests := [.regex .out "INTERNAL PANIC: "], yields := .crash }

/-- C13's fva rules (merged capture): a decline on a listed limit message (the whole output kept,
the message as detail), then the runtime's fatal errors crash, then exit 0 accept, 1 reject,
2 decline; no match = crash. -/
def rulesFor (declineOn : List String) : List Rule :=
  (if declineOn.isEmpty then [] else
    [{ exits := [1], tests := [.complete .out, .prefixAny .out finalLine (declineOn.map bytes)],
       yields := .decline { source := .select .out finalLine, cap := some 1024 } }]) ++
  [internalPanic,
   { exits := [0], tests := [], yields := .accept },
   { exits := [1], tests := [], yields := .reject },
   { exits := [2], tests := [], yields := .decline { source := .none } }]

/-- Per kernel id: address space (bytes, one value for proof + canary attempts, M7) and the output
file cap, which classification keeps whole (C11: keep = output; lean4lean's decline rule reads its
final line). -/
structure Caps where
  asBytes : String → Nat
  outputBytes : String → Nat
  /-- Each sandbox's `/tmp` (the kernels write nothing there). -/
  tmpBytes : Nat := 256 * 1024 * 1024

/-- The settings a run renders into the profile. -/
structure Settings where
  /-- Per-attempt deadlines, seconds. -/
  kernelLimit : Nat := 1200
  canaryLimit : Nat := 60
  caps : Caps
  /-- The kernels' environment (cleared but for these). -/
  env : List (String × String) := []
  proofJobs : Nat := 3
  canaryJobs : Nat := 4

/-- The pin table's platform word for this build (`trust/kernel-pins.tsv`). -/
def pinPlatform : String :=
  if System.Platform.target.startsWith "aarch64" then "aarch64" else "x86_64"

/-- The pins of `bin` on `platform` from the table's rows (platform, binary, path, sha256). -/
def pinsOf (rows : List (List String)) (platform bin : String) : List (Loc × String) :=
  rows.filterMap fun
    | [p, b, path, sha] => if p == platform && b == bin then some (.sysroot path, sha) else none
    | _ => none

/-- fva's profile: every kernel, its pins from `rows` (none for a kernel the table lacks: the
package's validation refuses it). -/
def profile (s : Settings) (rows : List (List String)) : Profile :=
  { kernels := kernelDefs.map fun k =>
      let lim (deadline : Nat) : Limits :=
        { deadlineMs := deadline * 1000, graceMs := some 10000, asBytes := s.caps.asBytes k.id,
          stack := k.stack, outputBytes := s.caps.outputBytes k.id,
          keepBytes := s.caps.outputBytes k.id, tmpBytes := s.caps.tmpBytes }
      { id := k.id, lineage := k.lineage, exe := .sysroot s!"bin/{k.bin}",
        pins := pinsOf rows pinPlatform k.bin, argv := k.argv, config := k.config, env := s.env,
        capture := .merged, proof := lim s.kernelLimit, canary := lim s.canaryLimit,
        rules := rulesFor k.declineOn }
    proofJobs := s.proofJobs, canaryJobs := s.canaryJobs }

end FVA.Trust
