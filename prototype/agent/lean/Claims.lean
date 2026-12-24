/-! PROTOTYPE body (prototype/agent/test_claims.py puts the imports in front): read a claim's
elaborated
statement and (1) lint it, (2) turn it into test cases for the shipped wasm.

The two lint questions + the walk over instance arguments (`overrides`) are adapted from
allsmog/Formal-Verify-Anything 0.4.0 (`FormalVerify/Statement.lean`, `FormalVerify/Checker.lean`;
MIT License, Copyright (c) 2026 Shayaun Nejad): there the generalized constants are an agent-written
model's, here the lifted artifact's. -/

open Lean Meta Elab

namespace FVAProto

/-- A module that `fva lift` or `fva blob` generated: it declares `<ns>.source`. -/
def generated (env : Environment) : NameSet := Id.run do
  let mut out := {}
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    if !(`FVA).isPrefixOf m && d.constNames.any (fun
        | .str ns "source" => d.constNames.contains (ns ++ `len)
        | _ => false) then
      out := out.insert m
  return out

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

/-- Reviewed project text: neither the toolchain, Mathlib + its packages, FVA's base nor
generated. -/
def isProject (env : Environment) (gen : NameSet) (n : Name) : Bool :=
  let m := moduleOf env n
  !m.isAnonymous && !gen.contains m &&
    !([`Init, `Std, `Lean, `Lake, `Mathlib, `Batteries, `Aesop, `Qq, `Plausible, `ProofWidgets,
       `ImportGraph, `LeanSearchClient, `Cli, `FVA, `FvaRecheck].contains m.getRoot)

partial def reaches (env : Environment) (gen : NameSet) (n : Name) (seen : NameSet := {}) : Bool :=
  if gen.contains (moduleOf env n) then true
  else if !isProject env gen n || seen.contains n then false
  else match (env.find? n).bind (·.value?) with
    | some v => v.getUsedConstants.any (reaches env gen · (seen.insert n))
    | none => false

/-- The claim with every project definition that reaches the artifact unfolded. -/
partial def expand (env : Environment) (gen : NameSet) (e : Expr) (fuel : Nat := 16) :
    MetaM Expr := do
  let hit n := isProject env gen n && reaches env gen n
  if fuel == 0 || !e.getUsedConstants.any hit then return e
  expand env gen (← Core.betaReduce (← deltaExpand e hit)) (fuel - 1)

/-- One bounded silent attempt; true only for a complete term of exactly `goal`. -/
def proves (goal : Expr) : Term.TermElabM Bool := do
  let msgs ← Core.getMessageLog
  let st ← Term.saveState
  let start ← IO.getNumHeartbeats
  let ok ← tryCatchRuntimeEx
    (withTheReader Core.Context
        (fun c => { c with maxHeartbeats := 20000000, initHeartbeats := start }) do
      let hole ← mkFreshExprMVar goal
      let tac ← `(tactic| (intros; first
        | rfl | trivial | assumption | contradiction | (simp_all; done) | omega | grind))
      discard <| Tactic.run hole.mvarId! (Tactic.withoutRecover (Tactic.evalTactic tac))
      let p ← instantiateMVars hole
      if p.hasExprMVar || p.hasSorry then return false
      -- the kernel decides, never the elaborator
      addDecl (.thmDecl { name := `FVAProto.any, levelParams := [], type := goal, value := p })
      return true)
    (fun _ => return false)
  st.restore
  Core.setMessageLog msgs
  return ok

/-- Replace every generated constant (the module, its bytes, its functions) by a variable: a claim
still provable then says nothing about this artifact. `none` = the generalized claim is
ill-typed, or the claim names no generated constant. -/
def holdsForAny (env : Environment) (gen : NameSet) (e : Expr) : Term.TermElabM (Option Bool) := do
  let cs := e.getUsedConstants.filter (fun n => gen.contains (moduleOf env n))
  if cs.isEmpty then return none
  let decls := cs.map fun n => (n.componentsRev.headD `x,
    fun (_ : Array Expr) => (pure (env.find? n).get!.type : Term.TermElabM Expr))
  withLocalDeclsD decls fun xs => do
    let g ← mkForallFVars xs (e.replace fun
      | .const n _ => (cs.idxOf? n).map (xs[·]!)
      | _ => none)
    try Meta.check g catch _ => return none
    return some (← proves g)

partial def overrides (env : Environment) (gen : NameSet) (mine : Expr → Bool) (e : Expr) :
    StateM NameSet Unit := do
  match e with
  | .app .. =>
    let args := e.getAppArgs
    if let .const f _ := e.getAppFn then
      let mut ty : Option Expr := (env.find? f).map (·.type)
      for a in args do
        let some (.forallE _ d b bi) := ty | break
        if bi == .instImplicit && !mine d && mine a && !d.getAppFn.isConstOf ``Decidable then
          for n in a.getUsedConstants do
              -- a proof inside an instance argument (`NeZero`, …) changes no meaning
              if isProject env gen n && !((env.find? n) matches some (.thmInfo _)) then
                modify (·.insert n)
        ty := some (b.instantiate1 a)
    else overrides env gen mine e.getAppFn
    for a in args do overrides env gen mine a
  | .lam _ t b _ | .forallE _ t b _ => overrides env gen mine t; overrides env gen mine b
  | .letE _ t v b _ => overrides env gen mine t; overrides env gen mine v; overrides env gen mine b
  | .mdata _ b | .proj _ _ b => overrides env gen mine b
  | _ => return

/-- Instances of the reviewed text at classes + types it did not define (`LT (BitVec 32)`): the
notation a reader sees has another meaning. `Decidable` = a subsingleton, exempt. -/
partial def redefined (env : Environment) (gen : NameSet) (start : Expr) : NameSet := Id.run do
  let mine (e : Expr) := e.getUsedConstants.any (isProject env gen)
  let mut queue := [start]
  let mut seen : NameSet := {}
  let mut out : NameSet := {}
  repeat
    let e :: rest := queue | break
    queue := rest
    for n in e.getUsedConstants do
      if isProject env gen n && !seen.contains n then
        seen := seen.insert n
        if let some v := (env.find? n).bind (·.value?) then queue := v :: queue
    let (_, found) := (overrides env gen mine e).run {}
    for n in found do out := out.insert n
  return out
/-! ## Test cases -/

open FVA.Wasm.Exec in
def valStr : Val → String
  | .i32 v => s!"i32:{v.toNat}" | .i64 v => s!"i64:{v.toNat}" | _ => "unsupported"

inductive Kind | direct | observed
  deriving Inhabited

/-- Input widths, the called export, and the two evaluators' source terms. -/
structure Shape where
  widths : Array Nat
  fn : String
  kind : Kind
  /-- `Array Nat → List Val`. -/
  args : Expr
  /-- direct: `Array Nat → Nat → Bool × List Val` (premises, expected results);
  observed: `Array Nat → Nat → Bool × Bool` (premises, conclusion at the observed result). -/
  judge : Expr
  literals : Array Nat
  /-- The called module (a claim may be about another artifact than the file under test). -/
  artifact : Expr
  /-- `∃ r, Returns … [r] ∧ …`: a call that does not return breaks the claim. -/
  mustReturn : Bool

partial def conjuncts (e : Expr) : List Expr :=
  match e.and? with | some (a, b) => conjuncts a ++ conjuncts b | none => [e]

def single? (res : Expr) : Option Expr :=
  if res.isAppOfArity ``List.cons 3 && (res.getArg! 2).isAppOf ``List.nil then
    let v := res.getArg! 1
    if v.isAppOfArity ``FVA.Wasm.Exec.Val.i32 1 || v.isAppOfArity ``FVA.Wasm.Exec.Val.i64 1 then
      some v.appArg!
    else none
  else none

def isReturns (e : Expr) : Bool := e.isAppOfArity ``FVA.Wasm.Exec.Returns 4

def decideAll (ps : List Expr) : MetaM Expr := do
  ps.foldrM (init := mkConst ``Bool.true) fun p acc => do
    let d ← try mkDecide p catch _ => throwError "cannot evaluate {← ppExpr p}"
    mkAppM ``and #[d, acc]

def width (ty : Expr) : MetaM Nat := do
  let ty ← whnfR ty
  if ty.isAppOfArity ``BitVec 1 then
    if let some w ← getNatValue? ty.appArg! then return w
  if ty.isConstOf ``Nat then return 0
  if ty.isConstOf ``Bool then return 1
  throwError "an input of type {← ppExpr ty}"

def ofNat (w : Nat) (ty raw : Expr) : MetaM Expr := do
  if (← whnfR ty).isConstOf ``Nat then return raw
  if (← whnfR ty).isConstOf ``Bool then return ← mkAppM ``Nat.testBit #[raw, mkNatLit 0]
  mkAppM ``BitVec.ofNat #[mkNatLit w, raw]

def shape (e : Expr) : MetaM Shape :=
  forallTelescope e fun xs body => do
  withLocalDeclD `xs (← mkAppM ``Array #[mkConst ``Nat]) fun arr => do
  withLocalDeclD `obs (mkConst ``Nat) fun obs => do
    let mut prem := []
    let mut call : Option Expr := none
    let mut data := #[]
    for x in xs do
      let ty ← inferType x
      if ← isProp ty then
        if isReturns ty then
          if call.isSome then throwError "two calls in one claim"
          call := some ty
        else prem := prem ++ [ty]
      else data := data.push x
    let mut result : Option Expr := none
    let mut concl := conjuncts body
    if let some c := call then
      let some r := single? (c.getArg! 3)
        | throwError "the premise call returns more than one value"
      unless data.contains r do throwError "the premise call's result is not a variable"
      result := some r
    let fin (concl : List Expr) (c : Expr) (result : Option Expr) (mustReturn := false) :
        MetaM Shape := do
      let .lit (.strVal fn) := c.getArg! 1 | throwError "the export's name is not a literal"
      let inputs := data.filter (some · != result)
      let mut ws := #[]
      let mut vals := #[]
      for x in inputs do
        let ty ← inferType x
        let w ← width ty
        let raw ← mkAppM ``Array.getD #[arr, mkNatLit ws.size, mkNatLit 0]
        vals := vals.push (← ofNat w ty raw)
        ws := ws.push w
      let mut fr := inputs
      if let some r := result then
        let ty ← inferType r
        fr := fr.push r
        vals := vals.push (← ofNat (← width ty) ty obs)
      let sub (e : Expr) := e.replaceFVars fr vals
      let args ← mkLambdaFVars #[arr] (sub (c.getArg! 2))
      let ok ← decideAll (prem.map sub)
      let (kind, second) ← if result.isSome then
          pure (Kind.observed, ← decideAll (concl.map sub))
        else pure (Kind.direct, sub (c.getArg! 3))
      let judge ← mkLambdaFVars #[arr, obs] (← mkAppM ``Prod.mk #[ok, second])
      return {
        widths := ws, fn, kind, args, judge, literals := literalsOf e
        artifact := c.getArg! 0, mustReturn }
    if let some c := call then return ← fin concl c result
    if let [b] := concl then
      if b.isAppOfArity ``Exists 2 then
        return ← lambdaTelescope b.appArg! fun ys inner => do
          let #[r] := ys | throwError "more than one unknown result"
          let cs := conjuncts inner
          let [c] := cs.filter isReturns | throwError "the claim makes no single call under ∃"
          unless single? (c.getArg! 3) == some r do
            throwError "the unknown is not the call's result"
          fin (cs.filter (!isReturns ·)) c (some r) (mustReturn := true)
    let [c] := concl.filter isReturns | throwError "its conclusion is not one Returns call"
    unless concl.length == 1 do throwError "its conclusion states more than the call"
    fin [] c none
where
  literalsOf (e : Expr) : Array Nat :=
    (go e).run #[] |>.2 |>.toList.eraseDups.toArray
  go (e : Expr) : StateM (Array Nat) Unit := do
    match e with
    | .lit (.natVal n) => modify (·.push n)
    | .app f a => go f; go a
    | .lam _ t b _ | .forallE _ t b _ => go t; go b
    | .letE _ t v b _ => go t; go v; go b
    | .mdata _ b | .proj _ _ b => go b
    | _ => return

def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- Case `i` of `n`: small values first, then wider ones, then boundary values, so that a statement
whose evaluation grows with its input still gives results before it runs out. -/
def inputs (ws lits : Array Nat) (seed i n : Nat) : Array Nat := Id.run do
  let mut s := lcg (seed * 1000003 + i)
  let mut out := #[]
  for w in ws do
    let w := if w == 0 then 8 else w
    s := lcg s
    let pick := s / 2 ^ 40
    s := lcg s
    let raw := s / 2 ^ 16
    let v :=
      if pick % 5 == 0 && !out.isEmpty then (out[raw % out.size]! + pick / 5 % 3 + 2 ^ w - 1)
      else if i * 10 < n * 5 then raw % 24
      else if i * 10 < n * 7 then raw % 2 ^ (1 + pick / 5 % w)
      else
        let edge := #[0, 1, 2, 2 ^ (w - 1) - 1, 2 ^ (w - 1), 2 ^ w - 1, 2 ^ w - 2] ++
          lits.flatMap fun k => #[k, k + 1, k + 2 ^ w - 1]
        edge[raw % edge.size]!
    out := out.push (v % 2 ^ w)
  return out

/-- Append one result line to `FVA_OUT` (Lean holds an elaborator's stdout back until it ends, and a
costly input may stop it before that). -/
def say (tag : String) (j : Json) : IO Unit := do
  let some out ← IO.getEnv "FVA_OUT" | throw (.userError "FVA_OUT is not set")
  let h ← IO.FS.Handle.mk out .append
  h.putStrLn s!"{tag} {j.compress}"

/-- The bytes `lo … hi − 1` as one little-endian number. -/
partial def littleEndian (b : ByteArray) (lo hi : Nat) : Nat :=
  if hi ≤ lo then 0
  else if hi == lo + 1 then b[lo]!.toNat
  else
    let mid := (lo + hi) / 2
    littleEndian b lo mid + littleEndian b mid hi <<< (8 * (mid - lo))

/-- The claim's module is the lifted form of the `.wasm` file under test (`FVA_WASM`). -/
unsafe def checkArtifact (m : Expr) : MetaM Unit := do
  let some file ← IO.getEnv "FVA_WASM" | throwError "FVA_WASM is not set"
  let .const (.str ns _) _ := m | throwError "the called module is not a lifted artifact"
  let env ← getEnv
  unless (generated env).contains (moduleOf env m.constName!) && env.contains (ns ++ `bytes) do
    throwError "the called module {m} is not a lifted artifact"
  let nat (n : Name) := evalExpr Nat (mkConst ``Nat) (mkConst (ns ++ n))
  let b ← IO.FS.readBinFile file
  unless b.size == (← nat `len) && littleEndian b 0 b.size == (← nat `bytes) do
    throwError "another artifact: the claim is about {ns}, whose bytes are not {file}"

unsafe def cases (claim : Name) (e : Expr) (seed n : Nat) : MetaM Unit := do
  let s ← shape e
  checkArtifact s.artifact
  let nat := mkConst ``Nat
  let arrT ← mkAppM ``Array #[nat]
  let valsT ← mkAppM ``List #[mkConst ``FVA.Wasm.Exec.Val]
  let args ← evalExpr (Array Nat → List FVA.Wasm.Exec.Val) (← mkArrow arrT valsT) s.args
  let bool := mkConst ``Bool
  let jT (r : Expr) := do mkArrow arrT (← mkArrow nat (← mkAppM ``Prod #[bool, r]))
  let head := [("claim", toJson claim), ("fn", toJson s.fn)]
  match s.kind with
  | .direct =>
    let judge ← evalExpr (Array Nat → Nat → Bool × List FVA.Wasm.Exec.Val) (← jT valsT) s.judge
    say "SHAPE" (.mkObj (head ++ [("kind", toJson "direct")]))
    for i in [0:n] do
      let xs := inputs s.widths s.literals seed i n
      let (ok, want) := judge xs 0
      if ok then
        say "CASE" (.mkObj (head ++ [("xs", toJson xs), ("args", toJson ((args xs).map valStr)),
          ("want", toJson (want.map valStr))]))
      else say "SKIP" (.mkObj head)
  | .observed =>
    let judge ← evalExpr (Array Nat → Nat → Bool × Bool) (← jT bool) s.judge
    say "SHAPE" (.mkObj (head ++ [("kind", toJson "observed")]))
    if let some file ← IO.getEnv "FVA_OBSERVED" then
      for l in ← IO.FS.lines file do
        let .ok j := Json.parse l | continue
        let .ok c := j.getObjValAs? Name "claim" | continue
        if c == claim then
          let .ok xs := j.getObjValAs? (Array Nat) "xs" | continue
          let .ok o := j.getObjValAs? Nat "obs" | continue
          let (ok, holds) := judge xs o
          say "JUDGED" (.mkObj (head ++ [("xs", toJson xs), ("obs", toJson o),
            ("premises", toJson ok), ("holds", toJson holds)]))
    else for i in [0:n] do
      let xs := inputs s.widths s.literals seed i n
      -- under ∃ the premises stand outside the result: decided here
      if s.mustReturn && !(judge xs 0).1 then say "SKIP" (.mkObj head)
      else say "CASE" (.mkObj (head ++ [("xs", toJson xs),
        ("args", toJson ((args xs).map valStr)), ("mustReturn", toJson s.mustReturn)]))

unsafe def main (spec : Name) (seed n : Nat) (lint : Bool) (only : Name := .anonymous) :
    Term.TermElabM Unit := do
  let env ← getEnv
  let gen := generated env
  let some i := env.getModuleIdx? spec | throwError "{spec} is not imported"
  for c in env.header.moduleData[i.toNat]!.constNames do
    unless FVA.claimAttr.hasTag env c && (only.isAnonymous || only == c) do continue
    let some v := (env.find? c).bind (·.value?) | continue
    let e ← expand env gen v
    if lint then
      let any ← holdsForAny env gen e
      say "LINT" (.mkObj [("claim", toJson c), ("holdsForAnyArtifact", toJson any),
        ("mentionsArtifact", toJson (e.getUsedConstants.any (gen.contains <| moduleOf env ·))),
        ("redefines", toJson (← (redefined env gen v).toArray.mapM fun n => do
          return s!"{← ppExpr (← forallTelescope (env.find? n).get!.type fun _ r => pure r)}")),
        ("says", toJson ((← findDocString? env c).getD "").trimAscii.toString)])
    else
      try cases c e seed n
      catch err =>
        say "UNTESTABLE" (.mkObj [("claim", toJson c),
          ("why", toJson (← err.toMessageData.toString))])

end FVAProto
