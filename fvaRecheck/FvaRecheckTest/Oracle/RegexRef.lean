import Init

namespace FvaRecheckTest.Oracle
namespace Backtrack

/-! Reference: parse a flat sequence with at most one non-nested group; enumerate finite,
greedy histories of that sequence, not graph states. P2's first LF line, leftmost start,
longest span; the first history at that span wins ties (fvapi regex tests, esp. G1). -/

inductive Atom where
  | literal (c : Char)
  | any
  | charSet (negated : Bool) (ranges : List (Char × Char))
  | beginning
  | ending

inductive Quant where
  | one | optional | star | plus

structure Term where
  atom : Atom
  quant : Quant

inductive Piece where
  | single (term : Term)
  | group (body : List Term) (quant : Quant)

private def unescape : Char → Char
  | 'n' => '\n'
  | 'r' => '\r'
  | 't' => '\t'
  | c => c

-- Keep whether '-' was escaped until inclusive ranges have been read.
private def bracketTokens : List Char → Option (List (Char × Bool) × List Char)
  | [] => none
  | ']' :: rest => some ([], rest)
  | '\\' :: [] => none
  | '\\' :: c :: rest => do
    let (tokens, tail) ← bracketTokens rest
    return ((unescape c, true) :: tokens, tail)
  | c :: rest => do
    let (tokens, tail) ← bracketTokens rest
    return ((c, false) :: tokens, tail)

private def toRanges : List (Char × Bool) → Option (List (Char × Char))
  | (lo, _) :: ('-', false) :: (hi, _) :: rest => do
    if hi < lo then none else return (lo, hi) :: (← toRanges rest)
  | (c, _) :: rest => return (c, c) :: (← toRanges rest)
  | [] => some []

private def readClass (cs : List Char) : Option (Atom × List Char) := do
  let (neg, cs) := match cs with
    | '^' :: rest => (true, rest)
    | _ => (false, cs)
  let (tokens, tail) ← bracketTokens cs
  if tokens.isEmpty then none
  else return (.charSet neg (← toRanges tokens), tail)

private def readQuant : List Char → Quant × List Char
  | '*' :: rest => (.star, rest)
  | '+' :: rest => (.plus, rest)
  | '?' :: rest => (.optional, rest)
  | cs => (.one, cs)

private def readAtom (c : Char) (cs : List Char) : Option (Atom × List Char) :=
  match c, cs with
  | '(', _ | ')', _ | '*', _ | '+', _ | '?', _ | '|', _ => none
  | '.', _ => some (.any, cs)
  | '[', _ => readClass cs
  | '\\', [] => none
  | '\\', d :: rest => some (.literal (unescape d), rest)
  | _, _ => some (.literal c, cs)

private def readTerm : List Char → Option (Term × List Char)
  | [] => none
  | '^' :: rest => some (⟨.beginning, .one⟩, rest)
  | '$' :: rest => some (⟨.ending, .one⟩, rest)
  | c :: rest => do
    let (atom, tail) ← readAtom c rest
    let (quant, tail) := readQuant tail
    return (⟨atom, quant⟩, tail)

private def readGroup : Nat → List Char → Option (List Term × List Char)
  | 0, _ => none
  | _ + 1, ')' :: rest => some ([], rest)
  | _ + 1, [] => none
  | n + 1, cs => do
    let (t, tail) ← readTerm cs
    let (ts, tail) ← readGroup n tail
    return (t :: ts, tail)

private def readPieces : Nat → Bool → List Char → Option (List Piece)
  | 0, _, _ => none
  | _ + 1, _, [] => some []
  | n + 1, false, '(' :: rest => do
    let (body, tail) ← readGroup (rest.length + 1) rest
    let (quant, tail) := readQuant tail
    return Piece.group body quant :: (← readPieces n true tail)
  | n + 1, used, cs => do
    let (term, tail) ← readTerm cs
    return Piece.single term :: (← readPieces n used tail)

-- An atom consumes one scalar or is a zero-width anchor.
private def nextPos (atom : Atom) (line : Array Char) (pos : Nat) : Option Nat :=
  match atom with
  | .beginning => if pos == 0 then some pos else none
  | .ending => if pos == line.size then some pos else none
  | .literal c => if line[pos]? == some c then some (pos + 1) else none
  | .any => if pos < line.size then some (pos + 1) else none
  | .charSet neg ranges => do
    let c ← line[pos]?
    if (ranges.any fun (lo, hi) => lo ≤ c && c ≤ hi) != neg then some (pos + 1) else none

-- Repetition alternatives in greedy order. Fuel bounds the positive-width steps.
private def atomRepeat (a : Atom) (line : Array Char) : Nat → Nat → Bool → List Nat
  | 0, pos, need => if need then [] else [pos]
  | fuel + 1, pos, need =>
    let more := match nextPos a line pos with
      | some stop => if stop == pos then [stop] else atomRepeat a line fuel stop false
      | none => []
    more ++ (if need then [] else [pos])

private def termEnds (t : Term) (line : Array Char) (pos : Nat) : List Nat :=
  match t.quant with
  | .one => (nextPos t.atom line pos).toList
  | .optional => (nextPos t.atom line pos).toList ++ [pos]
  | .star => atomRepeat t.atom line (line.size - pos + 1) pos false
  | .plus => atomRepeat t.atom line (line.size - pos + 1) pos true

-- No backreferences: the future depends on the current position, not how it was reached.
-- Keeping the first (greediest) history per endpoint preserves the order of distinct ends.
private def firstBy {α : Type} (key : α → Nat) (xs : List α) : List α := Id.run do
  let mut seen : List Nat := []
  let mut kept := []
  for x in xs do
    let pos := key x
    unless seen.contains pos do
      seen := pos :: seen
      kept := x :: kept
  return kept.reverse

private def sequenceEnds (line : Array Char) (pos : Nat) (body : List Term) : List Nat :=
  body.foldl (fun ends t => firstBy id (ends.flatMap (termEnds t line))) [pos]

structure History where
  pos : Nat
  capture : String

private def captureBody (body : List Term) (line : Array Char) (h : History) : List History :=
  (sequenceEnds line h.pos body).map fun stop =>
    ⟨stop, String.ofList (line.extract h.pos stop).toList⟩

-- Enumerate one-or-more group iterations in greedy order, memoizing the suffix alternatives
-- by start position. For q > pos, explore further iterations at q before stopping at q.
-- A zero-width iteration finishes this repetition; it cannot alter the span by repeating.
-- The first history per endpoint supplies the last capture, including the final empty one.
private def groupMore (body : List Term) (line : Array Char) (start : Nat) : List History := Id.run
    do
  let mut suffix : Array (List History) := Array.replicate (line.size + 1) []
  for distance in [:line.size - start + 1] do
    let pos := line.size - distance
    let choices := (captureBody body line ⟨pos, ""⟩).flatMap fun h =>
      if h.pos == pos then [h]
      else suffix[h.pos]?.getD [] ++ [h]
    suffix := suffix.set! pos (firstBy (·.pos) choices)
  return suffix[start]?.getD []

private def pieceHistories (line : Array Char) (h : History) : Piece → List History
  | .single t => (termEnds t line h.pos).map fun stop => { h with pos := stop }
  | .group body .one => captureBody body line h
  | .group body .optional => captureBody body line h ++ [h]
  | .group body .plus => groupMore body line h.pos
  | .group body .star => groupMore body line h.pos ++ [h]

private def histories (line : Array Char) (h : History) (pieces : List Piece) : List History :=
  pieces.foldl (fun hs p => firstBy (·.pos) (hs.flatMap fun next => pieceHistories line next p)) [h]

private def matchOne (pieces : List Piece) (line : String) : Option String := Id.run do
  let chars := line.toList.toArray
  for start in [:chars.size + 1] do
    let best := (histories chars ⟨start, ""⟩ pieces).foldl (fun best h =>
      match best with
      | none => some h
      | some prior => if prior.pos < h.pos then some h else best) (none : Option History)
    if let some h := best then return some h.capture
  return none

def search (pat text : String) : Option (Option String) := do
  let pieces ← readPieces (pat.length + 1) false pat.toList
  return (text.splitOn "\n").findSome? (matchOne pieces)

end Backtrack

def regexRef (pat line : String) : Option (Option String) := Backtrack.search pat line

end FvaRecheckTest.Oracle
