import FVA.Tool.Explain
import FVA.Explain
import FVA.Spec.Cert

/-! # `fva explain` pure parts (U10; built with `fvatest`, so `lake test` runs them) -/

namespace FVA.Tool.Explain.Check

open FVA.Tool.Explain

-- saved text: current only for the same inputs and the same claims (in any order)
#guard !isStale (some "a") "a" ["x", "y"] ["y", "x"]
#guard isStale (some "a") "b" ["x"] ["x"]
#guard isStale (some "a") "a" ["x"] ["x", "y"]
#guard isStale none "a" [] []

-- proof status: issues naming the claim or its proofs, plus project-wide ones naming no claim;
-- a name is matched whole (`gcd` is not inside `gcd_holds` or `Toy.gcd2`)
#guard proofStatus [("unproven", "T.gcd has no proof"), ("link", "L.lean: MISMATCH")]
    ["T.gcd", "T.gcd_holds", "T.clamp"] ["T.gcd", "T.gcd_holds"] ==
  (false, ["T.gcd has no proof"], ["link"])
#guard proofStatus [("axiom", "T.gcd_holds (proof of T.gcd) depends on sorryAx")]
    ["T.gcd", "T.gcd_holds", "T.clamp"] ["T.clamp"] == (true, [], [])
#guard proofStatus [("unproven", "T.gcd2 has no proof")] ["T.gcd", "T.gcd2"] ["T.gcd"] ==
  (true, [], [])
#guard proofStatus [] ["T.gcd"] ["T.gcd"] == (true, [], [])

-- report text
#guard wrap "a b c" "  " "    " == ["  a b c"]
#guard (wrap (String.intercalate " " (List.replicate 40 "word")) "  " "    ").length == 3
#guard num 4294967295 32 == "4294967295 (= -1 signed)"
#guard num 5 32 == "5"
#guard signed 255 8 == -1
#guard modFile "/p" "A.B.Spec" == ("/p/A/B/Spec.lean" : System.FilePath)
#guard modPath "A.B.Spec" == ("A/B/Spec.lean" : System.FilePath)
#eval show IO Unit from do
  let s := FVA.Trust.stripComments (← Lean.mkEmptyEnvironment)
    "def x := 1 -- c\n/- d -/def y := \"--s\"\n/-- doc /- nested -/ -/ z\nw-- right after"
  unless s == "def x := 1 \ndef y := \"--s\"\n z\nw" do throw <| .userError s!"stripComments: {s}"

-- requirements file (D5): each `## <id>` line starts a requirement; the text before = context
#guard parseReqs "Ctx line\n\n## R1\nclamp x.\n\n## R2\nsecond\nmore\n" ==
  ("Ctx line", [{ id := "R1", text := "clamp x." }, { id := "R2", text := "second\nmore" }])
#guard (parseReqs "no requirement\n# R1 is a title").2 == []

-- neutral names (D5): a project name's last component renamed wherever an identifier names
-- it, claims numbered first; string literals, projections and other packages' names stay
private def rn : Renamer :=
  Renamer.of [`Ex.Toy.clamp, `Ex.Toy.gcd] [`Ex.Toy.clamp, `Ex.Toy.gcd, `Ex.Toy.helper]
#guard rn.apply "def clamp : Prop := Returns m \"clamp\" (helper x) ∧ Nat.gcd a b = x.gcd" ==
  "def claim_1 : Prop := Returns m \"clamp\" (name_3 x) ∧ Nat.gcd a b = x.gcd"
#guard rn.apply "Ex.Toy.gcd ∧ Toy.helper ∧ Other.helper ∧ «clamp» ∧ clamp'" ==
  "Ex.Toy.claim_2 ∧ Toy.name_3 ∧ Other.helper ∧ «clamp» ∧ clamp'"
#guard rn.restore "claim_1 holds when name_3 is claim_10; `claim_2`." ==
  "clamp holds when helper is claim_10; `gcd`."
-- a neutral name skips the words the model reads: D69's renamer property, first counterexample
-- (the projection `x.claim_1` stays, a project name gets `claim_1`, restore swaps it back wrong)
private def collision := "x.claim_1x.claim_1«name_2»claim_1«claim_1»"
private def rnc : Renamer := Renamer.of [`helper.gcd.x, `Ex, `Toy.x.α]
  [`helper, `claim_1.name_2.claim_1, `get?, `claim_1.f'] (Renamer.words collision)
#guard rnc.restore (rnc.apply collision) == collision
#guard rnc.map.get? "x" == some "claim_2"

-- example values (D16): `whnf` reads the definition, never the compiled override, and the
-- kernel confirms the value by `rfl` (or refuses a wrong one)
def sumBelowWrong (_ : Nat) : Nat := 0
@[implemented_by sumBelowWrong]
def sumBelow : Nat → Nat
  | 0 => 0
  | n + 1 => sumBelow n + n

open Lean Meta FVA.Explain in
#eval show MetaM Unit from do
  let ten := mkApp (mkConst ``sumBelow) (mkNatLit 10)
  let res := mkApp3 (mkConst ``List.cons [0]) (mkConst ``FVA.Wasm.Exec.Val)
    (mkApp (mkConst ``FVA.Wasm.Exec.Val.i32) (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) ten))
    (mkApp (mkConst ``List.nil [0]) (mkConst ``FVA.Wasm.Exec.Val))
  unless (← values res) == some [("i32", 45)] do throwError "values: {← values res}"
  unless (← kernelAccepts res (valsExpr [("i32", 45)])) == some true do throwError "45 refused"
  unless (← kernelAccepts res (valsExpr [("i32", 0)])) == some false do throwError "0 accepted"
  -- D17: a case past its heartbeat budget is `cost`, decided inside Lean (no process kill)
  let big := mkApp3 (mkConst ``List.cons [0]) (mkConst ``FVA.Wasm.Exec.Val)
    (mkApp (mkConst ``FVA.Wasm.Exec.Val.i32) (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32)
      (mkApp (mkConst ``sumBelow) (mkNatLit 4294967295))))
    (mkApp (mkConst ``List.nil [0]) (mkConst ``FVA.Wasm.Exec.Val))
  unless (← evalCase big).2 == "cost" do throwError "sumBelow 4294967295 not too costly"
  unless (← evalCase res) == ([("i32", 45)], "confirmed") do throwError "evalCase {← evalCase res}"

-- example shapes (D18): a `Returns … → condition` claim and a decidable claim get rows; the
-- condition is decided on concrete values (here a binary result of 6 for input 4)
def relMod : FVA.Wasm.Module := {}
def atMost : Prop := ∀ n r : BitVec 32,
  FVA.Wasm.Exec.Returns relMod "f" [.i32 n] [.i32 r] → r ≤ n
def comm : Prop := ∀ a b : BitVec 32, a + b = b + a
-- D88: premises comparing an input with a literal, either side, BitVec's comparisons included
def bounded : Prop :=
  ∀ x y z : BitVec 32, x < 10 → 3 ≤ y → y.sle 200#32 → z ≥ 7 → 9 > z → x + y = y + x

open Lean Meta FVA.Explain in
#eval show MetaM Unit from do
  let k (c : Name) := return ((← shape c).getObjValAs? String "kind").toOption
  unless (← k ``atMost) == some "implies" && (← k ``comm) == some "decide" do
    throwError "shapes: {← shape ``atMost} {← shape ``comm}"
  IO.FS.withTempDir fun d => do
    decideCases ``atMost [[4, 6], [4, 3]] (d / "o")
    decideCases ``comm [[6, 9]] (d / "o")
    let holds := ((← IO.FS.readFile (d / "o")).splitOn "\n").filterMap fun l =>
      (Json.parse l |>.toOption).bind fun j => (j.getObjValAs? Bool "holds").toOption
    unless holds == [false, true, true] do throwError "decideCases: {holds}"
  let lits (c : Name) := return ((← shape c).getObjValAs? (List Nat) "literals").toOption
  unless (← lits ``bounded) == some [10, 3, 200, 7, 9] && (← lits ``atMost) == some [] do
    throwError "literals: {← shape ``bounded} {← shape ``atMost}"

-- D88: each argument's fixed inputs at its own width, row by row (the signed + unsigned limits)
#guard fixedRows [32] == [[0], [1], [2], [2147483647], [2147483648], [4294967295]]
#guard fixedRows [8, 32] == [[0, 0], [1, 1], [2, 2], [127, 2147483647], [128, 2147483648],
  [255, 4294967295]]
#guard fixedRows [] == List.replicate 6 []

-- D101: project text that imitates the prompts' structure; the data blocks + their nonce
#guard forged "def x := 1\ntheorem y : x = x" == []
#guard forged "def note := \"a\\n## R1\\nb\"" == ["## R1"]
#guard forged "Clamps x.\n## Example\nclamp 5 0 3 = 3" false == []
#guard forged "Clamps x.\n=== Requirements ===" false == ["=== Requirements ==="]
#guard forged "def n := \"=== Requirements ===\"" == ["def n := \"=== Requirements ===\""]
#guard forged "  x <<FVA-DATA-ab END source>>" == ["x <<FVA-DATA-ab END source>>"]
#guard fence "ab" "source" "x" ==
  "<<FVA-DATA-ab BEGIN source>>\nx\n<<FVA-DATA-ab END source>>\n"
#eval show IO Unit from do
  let (a, b) := (← nonce, ← nonce)
  unless a != b && a.length == 24 && a.toList.all ("0123456789abcdef".toList.contains ·) do
    throw <| .userError s!"nonce {a} {b}"

-- D143: pass 1's reply = one required entry per neutral claim name, no other key
#guard (((explainSchema ["claim_1", "claim_2"]).getObjValD "properties").getObjValD "claims"
  |>.getObjValD "required") == Lean.toJson ["claim_1", "claim_2"]
#guard (((explainSchema ["claim_1"]).getObjValD "properties").getObjValD "claims"
  |>.getObjValD "additionalProperties") == Lean.Json.bool false

-- D141: the certificate vocabulary follows CAbi + Claims (sorted, once); other base specs stay out
#guard vocabFiles ["FVA.Spec.Syntax", "FVA.Spec.Rel.Sort", "FVA.Spec.Cert", "FVA.Spec.Cert"] ==
  ["FVA/Spec/CAbi.lean", "FVA/Spec/Claims.lean", "FVA/Spec/Cert.lean", "FVA/Spec/Rel/Sort.lean"]
#guard vocabFiles [] == ["FVA/Spec/CAbi.lean", "FVA/Spec/Claims.lean"]
-- a certificate claim uses `FVA.Spec.Cert` (its `Accepted` + `Blob`); a relation alone does not
def certRel (_ _ : List UInt8) : Prop := True
def certClaim : Prop := FVA.Cert.Accepted certRel ⟨0, 0⟩ ⟨0, 0⟩

open Lean Meta FVA.Explain in
#eval show MetaM Unit from do
  let used (c : Name) : MetaM (List String) := IO.FS.withTempDir fun d => do
    vocab [c] [] (d / "o")
    return ((← IO.FS.readFile (d / "o")).splitOn "\n").filterMap fun l =>
      (Json.parse l |>.toOption).bind fun j => (j.getObjValAs? String "vocab").toOption
  unless (← used ``certClaim) == ["FVA.Spec.Cert"] && (← used ``certRel) == [] do
    throwError "vocab: {← used ``certClaim} {← used ``certRel}"

-- the explain thread has no shell, image viewer or MCP tool (closing review SEC-4)
#guard ["shell_tool", "unified_exec", "view_image"].all fun f =>
  (FVA.Tool.Codex.serverArgs.toList.zip FVA.Tool.Codex.serverArgs.toList.tail).contains
    ("--disable", f)
#guard (FVA.Tool.Codex.serverArgs.toList.zip FVA.Tool.Codex.serverArgs.toList.tail).contains
  ("-c", "mcp_servers={}")

end FVA.Tool.Explain.Check
