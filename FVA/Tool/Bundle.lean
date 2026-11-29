import FVA.Trust.Canary

/-!
# Failure bundles (contract U29d I9)

`FVA_TRUST_BUNDLE=<dir>`: when `fva trust` does not PASS, `<dir>` receives what reproducing and
reading the replay needs — `manifest.tsv` (per run-set kernel: its configuration, limit, status,
wall time and the first declaration its output names), each kernel's output, the exporter's
errors, the export's sha256 + size and the report — host paths scrubbed (a bundle leaves the host
as a job artifact). A PASS writes nothing.
-/

namespace FVA.Tool.Bundle

/-- `s` with the run's temp dir, the project root and the home directory replaced by
placeholders. -/
def scrub (tmp root : String) (home : Option String) (s : String) : String :=
  let s := (s.replace tmp "<tmp>").replace root "<root>"
  match home with
  | some h => if h.length > 1 then s.replace h "~" else s
  | none => s

/-- A character of a printed Lean name (`.`-separated, unicode letters included). -/
def nameChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '.' || c == '!' || c == '?' || c.toNat > 127

/-- The first quoted name in a checker's output (`'X.y'` or `` `X.y` ``): the declaration the
kernel stopped at when it names one, best effort (each kernel words it its own way). -/
def firstNamed (s : String) : Option String :=
  go s.toList
where
  go : List Char → Option String
    | [] => none
    | q :: rest =>
      if q == '`' || q == '\'' then
        let tok := rest.takeWhile nameChar
        match rest.drop tok.length with
        | c :: _ => if c == q && tok.any Char.isAlpha then some (String.ofList tok) else go rest
        | [] => none
      else go rest

/-- A kernel's run for the manifest. -/
structure Row where
  kernel : String
  config : String
  limit : Nat
  status : String
  ms : Nat
  output : String

/-- The manifest: one row per kernel. -/
def manifest (rows : Array Row) : String :=
  "kernel\tconfig\tlimit_s\tstatus\tms\tfirst_named\n" ++ String.join (rows.toList.map fun r =>
    s!"{r.kernel}\t{r.config}\t{r.limit}\t{r.status}\t{r.ms}\t{(firstNamed r.output).getD "-"}\n")

/-- A file's bytes as text: UTF-8, else a size note. -/
def readText (f : System.FilePath) : IO String := do
  if !(← f.pathExists) then return ""
  let b ← IO.FS.readBinFile f
  return (String.fromUTF8? b).getD s!"<{b.size} bytes, not UTF-8>"

/-- Write the bundle into `dir` (created): the manifest, each kernel's output, the exporter's
errors, the export's digest and the report, every text scrubbed. -/
def write (dir : System.FilePath) (tmp root : String) (rows : Array Row) (exportErr report : String)
    (exportDigest : String) : IO Unit := do
  let home ← IO.getEnv "HOME"
  let sc := scrub tmp root home
  IO.FS.createDirAll (dir / "kernels")
  IO.FS.writeFile (dir / "manifest.tsv") (sc (manifest rows))
  for r in rows do IO.FS.writeFile (dir / "kernels" / s!"{r.kernel}.out") (sc r.output)
  IO.FS.writeFile (dir / "export.err") (sc exportErr)
  IO.FS.writeFile (dir / "export.sha256") exportDigest
  IO.FS.writeFile (dir / "report.txt") (sc report)

end FVA.Tool.Bundle
