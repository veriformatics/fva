import Lean
import FVA.Spec.Trust
import FVA.Trust.Profile
import FVA.Trust.Canary
import FvaRecheck.Run

/-!
# Kernel replay (trusted glue, contract F5 + U38 C11)

The bundled exporter writes the closure of the claims, the proofs and the kernel's fixed bundle
from the built `.olean`s; the shared re-check `fvaRecheck` (D122) runs each selected kernel on that
export and on every pinned known-false canary — fva's profile (`FVA.Trust.Profile`) supplies the
kernels, rules, limits + pins; the package stages the files, checks the pins, launches each
kernel sandboxed, reads its records and gives its status.
-/

namespace FVA.Trust

/-- Write the export of `decls` (+ their closure) from module `root` to `out`; `true` = ok.
`sandbox` = the `bwrap` arguments the exporter runs under (it reads the project's `.olean`s;
`out`'s directory writable), empty = none; its errors go to `out.err` (failure bundles).
`exportPath` names avoid the `export` keyword. -/
def exportDecls (root : Lean.Name) (decls : Array Lean.Name) (out : System.FilePath)
    (sandbox : Array String := #[]) : IO Bool := do
  let bin := (← Lean.findSysroot) / "bin" / "leanexport"
  let cmd := #["bash", "-c", "out=$1; shift; exec \"$@\" >\"$out\" 2>\"$out.err\"", "_",
    out.toString,
    bin.toString, root.toString, "--"] ++ decls.map (·.toString)
  let (c, args) := if sandbox.isEmpty then (cmd[0]!, cmd.extract 1)
    else ("bwrap", sandbox ++ #["--"] ++ cmd)
  let child ← IO.Process.spawn
    { cmd := c, args, stdout := .null, stderr := .null, stdin := .null }
  return (← child.wait) == 0

/-- fva's caps (contract C11 + v2.3): the address space per kernel = scientist-4's M8 P4 formula
`G·⌈(A + max(G, A/4, 2R))/G⌉` over the peaks measured on the proof host (P3–P3c: A = max(VmPeak,
startup floor), R = the largest within-cell spread), one value for proof + canary attempts (M7),
appraised by scientist-5; an id without a measured value gets 0, which validation refuses. The
output file cap = 1 MiB per kernel, kept whole (every measured output ≤ 11,520 B). -/
def fvaCaps : Caps :=
  { asBytes := fun
      | "leanchecker" => 12 * 2 ^ 30
      | "leanchecker-paranoid" => 13 * 2 ^ 30
      | "lean4lean" => 9 * 2 ^ 30
      | "nanoda" => 8 * 2 ^ 30
      | "con-leche" => 17 * 2 ^ 30
      | "con-ron" => 18 * 2 ^ 30
      | _ => 0
    outputBytes := fun _ => 2 ^ 20 }

/-- fva's settings for a run's two limits (seconds): `fva trust`, `fva trust-matrix` + the U41
vectors render the profile from these. -/
def fvaSettings (kernelLimit canaryLimit : Nat) : Settings :=
  { kernelLimit, canaryLimit, caps := fvaCaps }

/-- The kernel pin table (`scripts/make-kernel-pins`). -/
def kernelPinsFile (fvaRoot : System.FilePath) : System.FilePath :=
  fvaRoot / "trust" / "kernel-pins.tsv"

/-- The canary status cache: `FVA_CANARY_CACHE` (empty = none), else
`.cache/canaries/results`. -/
def canaryCache (fvaRoot : System.FilePath) : IO (Option String) := do
  match ← IO.getEnv "FVA_CANARY_CACHE" with
  | some "" => return none
  | some d => IO.FS.createDirAll d; return some d
  | none =>
    let d := fvaRoot / ".cache" / "canaries" / "results"
    IO.FS.createDirAll d
    return some d.toString

/-- The package's kernel mode for fva's sandbox word (`full`, `nested`, `noNet`, `off`). -/
def kernelMode : String → FvaRecheck.Mode
  | "nested" => .nested
  | "noNet" => .noNet
  | "off" => .off
  | _ => .full

/-- A cause as one line. -/
def causeText (c : FvaRecheck.Cause) : String :=
  let at_ := (c.kernel.map (s!" {·}")).getD "" ++ (c.path.map (s!" {·}")).getD ""
  s!"{c.kind.name}{at_}: {c.msg}"

/-- `FVA_RECHECK_CENSUS`: one row per attempt appended (cold runs show real launches vs cache
hits): label, kernel, phase, origin, status, end, wall ms, output bytes, mode, input sha256, the
request's work directory (its attempts run in `<work>/fvaRecheck/runs/<n>`). -/
def census (label : String) (mode : FvaRecheck.Mode) (as : List FvaRecheck.Attempt)
    (work : String := "-") : IO Unit := do
  let some f ← IO.getEnv "FVA_RECHECK_CENSUS" | return
  let lines := as.map fun a =>
    let (origin, ms, out) := match a.origin with
      | .run o => ("run", toString o.wallMs, toString (o.out.total + o.err.total))
      | .cached => ("cached", "-", "-")
      | .failed _ => ("failed", "-", "-")
    let phase := match a.phase with
      | .proof => "proof"
      | .canary n => n
    "\t".intercalate [label, a.kernel, phase, origin, (a.status.map FvaRecheck.Cache.word).getD "-",
      a.endWord.getD "-", ms, out, mode.name, a.inputSha, work] ++ "\n"
  let h ← IO.FS.Handle.mk f .append
  h.putStr (String.join lines)
  h.flush

end FVA.Trust
