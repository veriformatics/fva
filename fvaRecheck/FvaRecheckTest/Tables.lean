import FvaRecheck

/-! Spike S (contract `docs/contracts/U38-recheck.md` C13): each tool's current status
classification as rule data. fva = `FVA/Trust/Replay.lean` (78ac9174; merged capture); fvdep =
`tool/FvdepCore/Judge/Kernel.lean` K2 (a69c26c77fd7); fvapi = `verify/profile.json` +
`Replay/Decision.lean` `adaptStatus` (2b5a9525a8c6). -/

namespace FvaRecheckTest.Tables

open FvaRecheck

/-- A literal's UTF-8 bytes. -/
def u (s : String) : List UInt8 := s.toUTF8.data.toList

/-- lean4lean's final `uncaught exception:` message (fva `finalMessage`). -/
def finalMessage : Select := .lastWith (u "uncaught exception: ") (some (u ": (kernel) "))

/-- fva: exit 0 accept, 1 reject, 2 decline, else crash; lean4lean's exit 1 is a decline when the
final message of its whole output reports one of its own limits. -/
def fva (kernel : String) : List Rule :=
  (if kernel = "lean4lean" then
    [{ exits := [1]
       tests := [.complete .out, .prefixAny .out finalMessage
         [u "deep recursion detected", u "deterministic timeout", u "unknown constant"]]
       yields := .decline { source := .select .out finalMessage, cap := some 1024 } }]
  else []) ++
  [{ exits := [0], tests := [], yields := .accept },
   { exits := [1], tests := [], yields := .reject },
   { exits := [2], tests := [], yields := .decline { source := .none } }]

/-- Both streams kept whole. -/
def whole : List Test := [.complete .out, .complete .err]

/-- fvdep's K2 table. -/
def fvdep : String → List Rule
  | "leanchecker" =>
    [{ exits := [0]
       tests := [.eq .out .whole (u "Lean default kernel accepts the solution\n"),
         .eq .err .whole []] ++ whole
       yields := .accept },
     { exits := [1]
       tests := [.prefixAny .out .whole [u "Lean default kernel rejects the solution: ",
         u "Lean default kernel accepts the solution\nQuotient post-check rejects the solution: "]]
       yields := .reject }]
  | "con-leche" =>
    [{ exits := [0]
       tests := [.digitsBetween .out .whole (u "con-leche: accepted ")
           (u " declarations (--verified)\n"),
         .eq .err .whole []] ++ whole
       yields := .accept },
     { exits := [1], tests := [.prefixAny .err .whole [u "con-leche: invalid:"]]
       yields := .reject },
     { exits := [2], tests := [.prefixAny .err .whole [u "con-leche: not implemented yet:"]]
       yields := .decline
         { source := .select .err .firstLine, cutLast := some " t=", cap := some 1024 } }]
  | "nanoda" =>
    [{ exits := [0], tests := [.eq .out .whole [], .eq .err .whole []] ++ whole
       yields := .accept },
     { exits := [1]
       tests := [.prefixAny .err .whole [u "Error: export file declares unpermitted axiom"]]
       yields := .reject }]
  | _ => []

/-- What an fvapi status map sends an exit code to. -/
inductive Mapped where
  | accept | reject | decline
deriving Repr, DecidableEq

/-- fvapi's `adaptStatus` as rules, per status-map entry in order (the first entry for a code wins):
a reject or a decline becomes a crash when the crash pattern matches stderr; a decline needs the
decline pattern to match a complete stderr (its capture = the detail), else it is a crash. -/
def fvapiOf (map : List (Nat × Mapped)) (declinePat crashPat : Option String) : List Rule :=
  map.flatMap fun (code, m) =>
    let crashes : List Rule :=
      crashPat.toList.map fun p => { exits := [code], tests := [.regex .err p], yields := .crash }
    match m with
    | .accept => [{ exits := [code], tests := [], yields := .accept }]
    | .reject => crashes ++ [{ exits := [code], tests := [], yields := .reject }]
    | .decline => crashes ++
        declinePat.toList.map (fun p =>
          { exits := [code], tests := [.complete .err, .regex .err p]
            yields := .decline { source := .capture .err p } }) ++
        [{ exits := [code], tests := [], yields := .crash }]

/-- fvapi's shipped profile (`verify/profile.json`): status map, decline pattern, crash pattern. -/
def fvapiProfile : List (String × List (Nat × Mapped) × Option String × Option String) :=
  let plain : List (Nat × Mapped) × Option String × Option String :=
    ([(0, .accept), (1, .reject)], none, none)
  [("leanchecker", plain), ("leanchecker-paranoid", plain),
   ("lean4lean", ([(0, .accept), (1, .reject)], some "unknown constant '?([A-Za-z0-9_.']+)",
     some "deep recursion detected")),
   ("nanoda", plain), ("con-leche", plain), ("con-ron", plain)]

/-- fvapi's rules for a kernel of its profile. -/
def fvapi (kernel : String) : List Rule :=
  match fvapiProfile.lookup kernel with
  | some (m, d, c) => fvapiOf m d c
  | none => []

/-- A tool's rules for a kernel. -/
def rules : String → String → List Rule
  | "fva", k => fva k
  | "fvdep", k => fvdep k
  | "fvapi", k => fvapi k
  | _, _ => []

end FvaRecheckTest.Tables
