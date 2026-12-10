import Lean

/-!
# Package module graph

The modules of the root package and of each local path package (`Config.packages`): one
explicit file ↔ module map (a module name from two files = a setup error), imports within that
set (from each file's header, `Lean.parseImports`), upstream closures (dependency digests,
contract R2) and downstream modules in a fixed order (the `proofs` stage, contract K3:
topological, ties broken lexicographically, so the first failing module is deterministic).
-/

namespace FVA.Mutate

open Lean

/-- Module name of a path relative to its package's directory (`A/B.lean` ↦ `A.B`). -/
def modOfRel (p : String) : Name :=
  ((p.dropEnd 5).toString.splitOn "/").foldl Name.str .anonymous

/-- Module name of a repo-relative `.lean` path: a local path package's file is named from that
package's directory. -/
def modOfFile (packages : List String) (p : String) : Name :=
  match packages.find? fun d => p.startsWith (d ++ "/") with
  | some d => modOfRel (p.drop (d.length + 1)).toString
  | none => modOfRel p

/-- Build directories: the root package's, then each local path package's. -/
def buildRoots (packages : List String) : List String :=
  ".lake/build" :: packages.map (· ++ "/.lake/build")

/-- Every `.lean` file under the given roots (directories or files), repo-relative, sorted. -/
partial def leanFiles (root : System.FilePath) (roots : List String) : IO (Array String) := do
  let mut out := #[]
  for r in roots do
    let p := root / r
    if ← p.isDir then
      for e in ← p.walkDir do
        if e.extension == some "lean" && !(← e.isDir) then
          out := out.push ((e.toString.drop (root.toString.length + 1)).toString)
    else if ← p.pathExists then out := out.push r
  return out.qsort (· < ·)

/-- Package modules, their files and their imports within the graph. -/
structure Graph where
  /-- Direct imports of each module, within the graph. -/
  imports : Std.HashMap Name (Array Name)
  /-- Every graph module, in file order. -/
  mods : Array Name
  /-- Repo-relative file of each module. -/
  fileOf : Std.HashMap Name String
  /-- Module of each repo-relative file. -/
  modOf : Std.HashMap String Name

/-- Repo-relative file of module `m` (outside the graph: its root-package path). -/
def Graph.file (g : Graph) (m : Name) : String :=
  (g.fileOf.get? m).getD ("/".intercalate (m.components.map (·.toString)) ++ ".lean")

/-- Module of repo-relative file `f` (outside the graph: read as a root-package path). -/
def Graph.mod (g : Graph) (f : String) : Name := (g.modOf.get? f).getD (modOfRel f)

/-- Repo-relative file of a diagnostic's path: Lake prints it relative to the directory of the
package that owns the module. -/
def Graph.diagFile (g : Graph) (f : String) : String :=
  if g.modOf.contains f then f else (g.fileOf.get? (modOfRel f)).getD f

/-- Build the graph of the `.lean` files under `srcRoots`, minus paths under `exclude`. -/
def Graph.build (root : System.FilePath) (srcRoots exclude packages : List String) :
    IO Graph := do
  let files := (← leanFiles root srcRoots).filter fun f => !exclude.any (f.startsWith ·)
  let mut fileOf : Std.HashMap Name String := {}
  let mut modOf : Std.HashMap String Name := {}
  let mut mods := #[]
  for f in files do
    let m := modOfFile packages f
    if let some other := fileOf.get? m then
      throw <| IO.userError s!"module {m} is both {other} and {f}"
    fileOf := fileOf.insert m f
    modOf := modOf.insert f m
    mods := mods.push m
  let set : NameSet := mods.foldl (·.insert ·) {}
  let mut imports := {}
  for f in files do
    let (imps, _, _) ← Lean.Elab.parseImports (← IO.FS.readFile (root / f)) f
    imports := imports.insert (modOf.getD f .anonymous) ((imps.map (·.module)).filter set.contains)
  return { imports, mods, fileOf, modOf }

/-- `m` and every package module it imports transitively, sorted. -/
partial def Graph.upstream (g : Graph) (m : Name) : Array Name :=
  (go [m] {}).toArray.qsort Name.lt
where
  /-- Depth-first walk over `todo`, accumulating `seen`. -/
  go (todo : List Name) (seen : NameSet) : NameSet :=
    match todo with
    | [] => seen
    | x :: rest =>
      if seen.contains x then go rest seen
      else go ((g.imports.getD x #[]).toList ++ rest) (seen.insert x)

/-- The union of the upstream closures of `roots`. -/
def Graph.closure (g : Graph) (roots : Array Name) : NameSet :=
  roots.foldl (fun s r => (g.upstream r).foldl (·.insert ·) s) {}

/-- Modules of `within` that import `m` transitively (`m` excluded), each after its imports,
ties broken lexicographically. -/
partial def Graph.downstream (g : Graph) (m : Name) (within : NameSet) : Array Name := Id.run do
  let down := within.toArray.filter fun p => p != m && (g.upstream p).contains m
  let downSet : NameSet := down.foldl (·.insert ·) {}
  let mut done : NameSet := {}
  let mut out := #[]
  let mut left := down.qsort Name.lt
  while !left.isEmpty do
    let ready := left.filter fun p =>
      (g.imports.getD p #[]).all fun q => !downSet.contains q || done.contains q
    let some next := ready[0]? | break
    out := out.push next
    done := done.insert next
    left := left.filter (· != next)
  return out

end FVA.Mutate
