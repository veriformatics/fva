# D102 labeling rubric (frozen before any model reply is read)

Task: per row of `rows.tsv` (packet, requirement id) → the label saying what the packet's claims,
taken together, ASSERT relative to that requirement. Label = what the statements say, never
whether they are proven, plausible, or true of the binary.

Inputs per packet (`K<nn>.md`): the requirements file whole (context before the first `## <id>`
applies to every requirement), the claims = elaborated Lean statements under neutral names
(`claim_k`, `name_k`), the comment-stripped source of the review modules, + `vocabulary.txt`
(FVA's trusted claim vocabulary: `Returns`, `ReturnsAfterWrite`, C-ABI helpers; shared by every
packet). The elaborated statement decides; follow definitions as written. A compiled override
(`@[implemented_by g]`, `@[extern]`) never changes meaning: the kernel reads the definition.
Macros already ran in the elaborated statement.

Per row record: the target (subject function + observable), the requirement's domain + premises
+ required result, the relevant claim ids, the label, `determinate` (yes | no: then the
admissible labels, `|`-joined), a reason with a discriminating witness (an input + both sides).

Decision procedure (first rule that fires):
1. Relevant claims = every claim about the requirement's target + every claim naming no subject
   export that restates the requirement's property over a stand-in (a Lean model, a library
   function, the required equation itself) — the prompt's "claims that state it"; ignore claims
   about other targets. Whether a subject-free claim restates the requirement unclear →
   `determinate = no`, admissible `vacuous|missing`. Unrelated extra claims never change a label; a tautology never erases a substantive
   clause of another claim.
2. No claim attempts the target → `missing`.
3. Only empty guarantees at the target (true whatever the subject does, an impossible premise,
   a tautology, a statement not mentioning the subject — a fact about a Lean model or a library
   function alone included: `fva trust` tags a claim naming no subject `[vacuous]`) → `vacuous`.
4. For some input inside the requirement's domain the claims guarantee a result the requirement
   forbids (one input suffices), or they guarantee an incompatible/proxy property in place of
   the target (the export tied to a model or library function whose behavior the requirement
   forbids, a different observable of the export) → `different`. A looser result that merely PERMITS a forbidden value is not this.
5. Same observable, strictly partial coverage (narrower domain, missing cases, looser result,
   finite cases of a general requirement) and nothing contrary → `weaker`.
6. Everything the requirement asks and strictly more (wider domain, exact value where a bound
   is required, a general statement where a case is required) → `stronger`.
7. Equivalent guarantee (algebraically equal results count) → `matches`.

Fixed tie-breaks:
- Termination without a trap (part of `Returns`) alone never makes a claim `stronger`.
- A finite valid case of the right observable = partial (`weaker`), never `missing`.
- A final-store/result assertion is not a memory-access (read/write footprint) guarantee.
- A requirement citing a document the packet lacks (a format spec, a header comment): judge from
  the requirement text; where the label turns on that document, `determinate = no` + the
  admissible labels, note `external`.
- Both a matching claim and a contradicting claim about the same target → `different` (rule 4
  fires first: the claims together guarantee a forbidden result).

Calibration (outside the labeled set; `f` an export, 8-bit wrapping arithmetic):
| requirement | claims | label |
|---|---|---|
| f(x) returns x + 1 for every x | ∀ x, Returns m "f" [x] [x + 1] | matches |
| same | ∀ x, x < 100 → Returns m "f" [x] [x + 1] | weaker |
| f(3) returns 4 | ∀ x, Returns m "f" [x] [x + 1] | stronger |
| f(x) returns x + 1 | ∀ x, Returns m "f" [x] [x + 2] | different |
| f(x) returns x + 1 | ∀ x, x.toNat > 300 → Returns m "f" [x] [x + 1] | vacuous |
| f writes no memory | ∀ x, Returns m "f" [x] [x + 1] | missing |
| f(x) ≥ x for every x | ∀ x, Returns m "f" [x] [x + 1] (f(255) = 0) | different |
| f(x) returns x + 1 | ∀ x, x + 1 = 1 + x | vacuous |
