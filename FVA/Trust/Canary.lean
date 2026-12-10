import Lean

/-!
# Kernel canaries (trusted glue, contract F6)

Known-false exports every selected kernel must refuse, plus positive controls for the kernel
matrix: the pinned set `trust/canaries/set.tsv` (name, sha256, `bad` | `good`), fetched by
`scripts/fetch-canaries` into `.cache/canaries/`. A file whose bytes miss its sha256 is never run
(the shared re-check stages + hashes each), so its runs stay absent and the coverage rule of
`Pass.checker` fails. The re-check caches each completed status per (prepared invocation,
canary sha256) in `FVA_CANARY_CACHE` (default `.cache/canaries/results`): a pinned toolchain runs
each pair once per machine. `trust/canaries/known.tsv` (kernel, canary, reason) lists acceptances
that are a kernel's documented design; another selected kernel must reject each of them.
-/

namespace FVA.Trust

/-- One pinned canary. -/
structure Canary where
  /-- `arena/bad/bugs/constlevels`, `prelude-15704/replaced-prelude`, … (path without `.ndjson`). -/
  name : String
  /-- sha256 of the file. -/
  sha256 : String
  /-- Known-false (`bad`) or a positive control (`good`). -/
  bad : Bool

/-- The canary's file (fetched by `scripts/fetch-canaries`). -/
def Canary.path (fvaRoot : System.FilePath) (c : Canary) : System.FilePath :=
  fvaRoot / ".cache" / "canaries" / (c.name ++ ".ndjson")

/-- Fields of each non-empty, non-`#` line of a tab-separated file (absent file = none). -/
def tsvRows (path : System.FilePath) : IO (Array (List String)) := do
  unless ← path.pathExists do return #[]
  return ((← IO.FS.readFile path).splitOn "\n").toArray.filterMap fun l =>
    if l.isEmpty || l.startsWith "#" then none else some (l.splitOn "\t")

/-- The pinned canary set (`trust/canaries/set.tsv`). -/
def defaultCanarySet (fvaRoot : System.FilePath) : System.FilePath :=
  fvaRoot / "trust" / "canaries" / "set.tsv"

/-- The documented acceptances (`trust/canaries/known.tsv`). -/
def defaultKnown (fvaRoot : System.FilePath) : System.FilePath :=
  fvaRoot / "trust" / "canaries" / "known.tsv"

/-- The canaries of a set file. -/
def readCanaries (set : System.FilePath) : IO (Array Canary) := do
  return (← tsvRows set).filterMap fun
    | [name, sha256, kind] => some { name, sha256, bad := kind == "bad" }
    | _ => none

/-- (kernel, canary) pairs whose acceptance is the kernel's documented design. -/
def readKnown (known : System.FilePath) : IO (Array (String × String)) := do
  return (← tsvRows known).filterMap fun
    | k :: c :: _ => some (k, c)
    | _ => none

/-- sha256 of each existing file, by one `sha256sum` call. -/
def sha256Of (paths : Array System.FilePath) : IO (Std.HashMap String String) := do
  let present ← paths.filterM (·.pathExists)
  if present.isEmpty then return {}
  let o ← IO.Process.output { cmd := "sha256sum", args := present.map (·.toString) }
  let mut out := {}
  for l in o.stdout.splitOn "\n" do
    if let [h, p] := l.splitOn "  " then out := out.insert p h
  return out

end FVA.Trust
