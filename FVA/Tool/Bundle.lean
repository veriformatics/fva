import FvaRecheck.Bundle

/-!
# Failure bundles (contract U29d I9 + U38 C10)

`FVA_TRUST_BUNDLE=<dir>`: when `fva trust` does not PASS (or cannot re-check), `<dir>` receives what
reproducing and reading the replay needs — the shared re-check's bundle (`manifest.tsv`: per proof
attempt its kernel, prepared identity, limit, status, wall time and the first declaration its
output names, then its end, output bytes + mode; each kernel's kept output; `canaries.tsv`;
`infra.txt`; `context.tsv` per attempt) + fva's own files: the exporter's errors, the export's
sha256 + size and the report — host paths scrubbed (a bundle leaves the host as a job artifact).
A PASS writes nothing.
-/

namespace FVA.Tool.Bundle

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

/-- A file's bytes as text: UTF-8, else a size note. -/
def readText (f : System.FilePath) : IO String := do
  if !(← f.pathExists) then return ""
  let b ← IO.FS.readBinFile f
  return (String.fromUTF8? b).getD s!"<{b.size} bytes, not UTF-8>"

/-- The scrub roots of fva's bundle + report texts: fva's temp dir → `<tmp>`, the project root →
`<root>`, `$HOME` → `~`. -/
def scrubRoots (tmp root : String) : IO (List (String × String)) := do
  let home := match ← IO.getEnv "HOME" with
    | some h => if h.length > 1 then [(h, "~")] else []
    | none => []
  return [(tmp, "<tmp>"), (root, "<root>")] ++ home

/-- D124: a kernel's last non-empty output line (con-leche's fuel-out stop line `internal error:
fuel exhausted: … [at theorem …]`), `roots` scrubbed as bundles are, cut at 200 characters. -/
def finalLine (roots : List (String × String)) (b : ByteArray) : Option String :=
  let cs := (FvaRecheck.Bundle.bytesText (FvaRecheck.Bundle.scrub roots b)).toList
  let strip (l : List Char) :=
    ((l.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse
  let lines := cs.foldr (init := [[]]) fun c acc =>
    if c == '\n' then [] :: acc
    else match acc with
      | l :: rest => (c :: l) :: rest
      | [] => [[c]]
  ((lines.map strip).filter (!·.isEmpty)).getLast?.map fun l =>
    if l.length ≤ 200 then String.ofList l else String.ofList (l.take 200) ++ "…"

/-- Write the bundle into `dir`: the re-check's attempts, infrastructure causes + canary pairs
without an attempt, then the exporter's errors, the export's digest line and the report; fva's
temp dir → `<tmp>`, the project root → `<root>`, `$HOME` → `~` in every file. -/
def write (dir : System.FilePath) (tmp root : String) (attempts : List FvaRecheck.Attempt)
    (causes : List FvaRecheck.Cause) (missing : List (String × String))
    (exportErr report exportDigest : String) : IO Unit := do
  FvaRecheck.Bundle.write dir
    { attempts, causes, missing, roots := ← scrubRoots tmp root,
      callerFiles := [("export.err", exportErr.toUTF8), ("export.sha256", exportDigest.toUTF8),
        ("report.txt", report.toUTF8)],
      firstNamed := fun a => match a.origin with
        | .run o => (firstNamed (FvaRecheck.Bundle.bytesText o.out.bytes)).getD "-"
        | _ => "-" }

end FVA.Tool.Bundle
