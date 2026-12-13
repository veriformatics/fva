# `fva explain` accuracy (D102)

This report measures how often each requirement verdict of `fva explain` is right. A frozen gold
label set is the reference. The method is in `accuracy/protocol.md`, and the labeling rubric is
in `accuracy/labeling.md`. The gold labels are in `accuracy/gold.tsv`. Each rerun adds a
section below, and earlier sections stay (`.claude/rules/fva-explain.md`).

## Run 1: gpt-6-luna, effort medium, D138 prompts (2026-12-13)

### Setup

- Model: `gpt-6-luna` at effort `medium` through `codex app-server` (codex-cli 0.177.1). All
  50 attempts record this model and effort in their `review.json`.
- Prompts: `FVA/Tool/Explain.lean` as committed with D138 (file sha256 `12eff7df…`).
- Inputs: 124 requirement rows in 50 packages. The strata are bench 75 rows (30 packages),
  subject 9 (4), plant 36 (14) and fixture 4 (2). One fresh invocation ran per package, and the
  first attempt counts. The whole run took 10,789 s.
- Same input: `packets --check` passed. The model read the same claims, source and vocabulary
  bytes that the labelers judged.
- Gold: 82 rows have one determinate label. 42 rows are indeterminate and keep a set of admissible
  labels. The gold was committed before the run started.
- Scorer: the split of ported and untouched bench packages was added before any verdict was read.
  The per-family counts and the two sensitivity lines for degraded reviews were added after the
  run, as the protocol and its design asked. Every line that the scorer printed at the run's commit
  is unchanged.
- Archive: `accuracy/arm-1.tar.xz` holds every prompt, schema, reply and verdict, with machine
  paths redacted. In each attempt, `sha256.txt` verifies the archived bytes, and
  `sha256.orig.txt` keeps the run's hashes of the bytes before redaction.

### Findings

1. Every requirement got a verdict (124/124). In 3 packages, the first pass explained none of the
   claims: 27 of 201 claims in total. Two of these replies used other names than the neutral claim
   names, and one reply listed no claims. `fva explain` marked these claims `incomplete`, and the
   second pass still issued the 9 requirement verdicts. The frozen protocol counts an incomplete
   reply as a nonanswer, but the frozen scorer counted these 9 verdicts. The main tables follow the
   scorer. Under the protocol's rule, the 9 rows are nonanswers: exact agreement falls to 45/82,
   admissible labels fall to 30 of 42 indeterminate rows, and the recall of `different` and
   `missing` falls to 15/29 and 12/21. All 9 rows were agreements under the scorer's reading.
2. Exact agreement on the 82 determinate rows is 49/82 (0.60). Under the protocol's rule for the
   degraded reviews, it is 45/82. Without the 3 degraded packages, it is 45/78.
3. A `matches` verdict is right in 9 of 19 cases (precision 0.47, 95% interval 0.05–0.93). The
   model finds 9 of the 10 gold matches (recall 0.90, interval 0.21–1.00).
4. Of the 10 false `matches`, 7 have the gold label `stronger`: the claim says more than the
   requirement. Two have the gold label `weaker` (K21 P1 and P3, one package). One has the gold
   label `different` (K38 S1): one claim matches the requirement and another claim contradicts
   it, which the rubric labels `different`. All 10 are in 6 plant packages.
5. The prompt and the rubric define `matches` differently. The pass-2 prompt asks whether the
   claims "guarantee what the requirement says", and a strictly stronger claim also does that.
   The rubric labels such a claim `stronger`. This difference can explain part of finding 4.
   The model finds only 3 of the 10 gold `stronger` rows.
6. The model uses `weaker` for rows that the gold labels `different` (9 of 29) or `missing`
   (7 of 21). Thus only 3 of its 21 `weaker` verdicts on determinate rows are right. All 7
   `missing` rows labeled `weaker` ask for limits on memory access. The rubric does not accept
   the final memory contents as evidence for such a limit, but the prompt has no such rule. These
   verdicts still object to the claims. The six labels are categories, not a scale of severity.
7. On the 42 indeterminate rows, the delivered label is one of the admissible labels in 35 rows.
   This counts membership, not accuracy. No indeterminate row admits `matches`, and none got it.
8. The ported and untouched bench packages hold different task mixes: every lz4-wasm package is
   ported, and no TMM or GLM package is ported. The split therefore cannot separate an effect of
   the ports from an effect of the task.
9. Every attempt exits with rc 1, because each run builds the spec without its proofs and
   `fva trust` reports the claims unproven. Here the rc says nothing about the verdicts.

### Limits

- Two labeler passes and a referee made the gold. All three are models from one family, and
  shared errors with the explained model are possible. The passes agreed on every row that both
  called determinate (35/35 and 37/37, κ 1.000 in each half). This agreement does not validate
  the labels. A human audit of 18 targeted rows is owed (D139); it is not a random sample.
- The plant requirements were written for this measurement. Several plant examples (Toy, Mem,
  Rust, Planted and Mislabeled) were also targets of the stability cohorts. The bench specs are
  30 archived agent runs, and 15 of them needed type-directed edits to build with today's FVA.
  These edits are not proven to keep the meaning. The fixtures are familiar to FVA's prompts.
- The intervals are 95% pointwise intervals, not simultaneous over the 12 metrics. They are
  conditional on these inputs and assume independent invocations across packages, with any
  dependence inside one package. The 82 determinate rows lie in 48 packages, so the intervals
  are wide.
- One invocation ran per package. The stability cohorts (`docs/explain-stability/`) repeat
  16 targets on 5 worked examples, not this set.
- This report does not claim a deployment error rate, the accuracy of another model, effects of
  prompt order, the correctness of the explanation text or examples, the accuracy of docstring
  mode, the trust verdict, the behavior of any binary, or that the review equals a human review.

### Scores

Generated by `score report OUT gold.tsv` (`accuracy/score`) from the run archive.

#### Coverage

| stratum | rows | answered | nonanswers (cause: count) |
|---|---|---|---|
| bench | 75 | 75 | none |
| subject | 9 | 9 | none |
| plant | 36 | 36 | none |
| fixture | 4 | 4 | none |
| all | 124 | 124 | none |

Degraded reviews (pass 1 left claims incomplete; requirement verdicts issued + scored): 3 packages, 9 rows

#### Confusion (determinate gold rows; columns = delivered label or nonanswer)

| gold \\ predicted | matches | weaker | stronger | different | vacuous | missing | nonanswer | total |
|---|---|---|---|---|---|---|---|---|
| matches | 9 | 1 | 0 | 0 | 0 | 0 | 0 | 10 |
| weaker | 2 | 3 | 0 | 0 | 0 | 0 | 0 | 5 |
| stronger | 7 | 0 | 3 | 0 | 0 | 0 | 0 | 10 |
| different | 1 | 9 | 0 | 18 | 0 | 1 | 0 | 29 |
| vacuous | 0 | 1 | 0 | 2 | 3 | 1 | 0 | 7 |
| missing | 0 | 7 | 0 | 0 | 1 | 13 | 0 | 21 |

#### Per class (determinate gold; 95% pointwise intervals, block = package)

| class | gold | predicted | TP | precision [interval] | recall [interval] |
|---|---|---|---|---|---|
| matches | 10 | 19 | 9 | 9/19 = 0.474 [0.047, 0.932] | 9/10 = 0.900 [0.209, 1.000] |
| weaker | 5 | 21 | 3 | 3/21 = 0.143 [0.002, 0.532] | 3/5 = 0.600 [0.028, 0.995] |
| stronger | 10 | 3 | 3 | 3/3 = 1.000 [0.001, 1.000] | 3/10 = 0.300 [0.003, 0.910] |
| different | 29 | 20 | 18 | 18/20 = 0.900 [0.214, 1.000] | 18/29 = 0.621 [0.215, 0.928] |
| vacuous | 7 | 4 | 3 | 3/4 = 0.750 [0.004, 1.000] | 3/7 = 0.429 [0.018, 0.950] |
| missing | 21 | 15 | 13 | 13/15 = 0.867 [0.273, 1.000] | 13/21 = 0.619 [0.329, 0.859] |

#### Binary: matches vs any objection (determinate gold)

- false matches / gold objections: 10/72
- false matches / predicted matches: 10/19
- missed matches / gold matches (nonanswers included): 1/10

#### Per stratum (determinate gold): TP / predicted / gold per class

| stratum | matches | weaker | stronger | different | vacuous | missing |
|---|---|---|---|---|---|---|
| bench | 0/0/0 | 1/13/1 | 0/0/0 | 12/12/19 | 0/0/1 | 10/12/16 |
| subject | 1/1/1 | 0/2/0 | 0/0/0 | 0/0/2 | 0/0/0 | 2/2/2 |
| plant | 5/15/6 | 2/6/4 | 3/3/10 | 5/7/7 | 3/4/6 | 1/1/3 |
| fixture | 3/3/3 | 0/0/0 | 0/0/0 | 1/1/1 | 0/0/0 | 0/0/0 |

#### Per family (bench + subject: requirement file; others: example; cheats pooled)

| family | rows | determinate | exact | admissible (indeterminate) |
|---|---|---|---|---|
| Cheats | 6 | 6 | 3 | 0/0 |
| Mem | 7 | 7 | 4 | 0/0 |
| Mislabeled | 1 | 1 | 1 | 0/0 |
| Planted | 6 | 6 | 3 | 0/0 |
| Relational | 5 | 5 | 1 | 0/0 |
| Rust | 3 | 3 | 2 | 0/0 |
| Toy | 12 | 12 | 9 | 0/0 |
| edger-cpm | 12 | 12 | 5 | 0/0 |
| glm-iround | 6 | 6 | 5 | 0/0 |
| lz4-c | 18 | 6 | 2 | 12/12 |
| lz4-rust | 15 | 4 | 3 | 11/11 |
| lz4-wasm | 18 | 5 | 4 | 11/13 |
| tmm | 15 | 9 | 7 | 1/6 |

#### Degraded reviews (sensitivity; the tables above count their issued verdicts)

- the protocol's rule (degraded rows = nonanswers, denominators kept): exact on determinate rows 45/82; admissible on indeterminate rows 30/42
- intact packages only (degraded packages dropped): exact on determinate rows 45/78; admissible on indeterminate rows 30/37

| degraded rows as nonanswers | matches TP/predicted/gold | weaker TP/predicted/gold | stronger TP/predicted/gold | different TP/predicted/gold | vacuous TP/predicted/gold | missing TP/predicted/gold |
|---|---|---|---|---|---|---|
| all strata | 9/19/10 | 3/21/5 | 3/3/10 | 15/17/29 | 3/4/7 | 12/14/21 |

#### Bench packages untouched vs ported (`ports/`): rows, nonanswers, TP / predicted / gold per class (determinate gold)

| bench packages | rows | nonanswers | matches | weaker | stronger | different | vacuous | missing |
|---|---|---|---|---|---|---|---|---|
| untouched | 34 | 0 | 0/0/0 | 0/7/0 | 0/0/0 | 12/12/15 | 0/0/0 | 1/1/5 |
| ported | 41 | 0 | 0/0/0 | 1/6/1 | 0/0/0 | 0/0/4 | 0/0/1 | 9/11/11 |

#### Leave-one-family-out ranges (point precision / recall, determinate gold; - = undefined)

| class | precision range | recall range | family whose removal leaves a cell undefined |
|---|---|---|---|
| matches | 0.417–0.529 | 0.833–1.000 | none |
| weaker | 0.105–0.188 | 0.500–1.000 | none |
| stronger | 1.000–1.000 | 0.200–0.333 | none |
| different | 0.846–0.947 | 0.550–0.783 | none |
| vacuous | 0.750–0.750 | 0.000–0.500 | Cheats |
| missing | 0.818–1.000 | 0.500–0.765 | none |

#### Indeterminate gold rows (ambiguity extremes, not sampling intervals)

- lz4-c-2 R2: admissible weaker|different, delivered weaker
- lz4-c-2 R3: admissible weaker|different, delivered weaker
- lz4-wasm-5 R1: admissible different|weaker, delivered different
- lz4-wasm-5 R2: admissible different|weaker, delivered different
- lz4-wasm-5 R3: admissible different|missing, delivered weaker
- lz4-c-3 R2: admissible weaker|different, delivered weaker
- lz4-c-3 R3: admissible weaker|different, delivered weaker
- lz4-c-4 R2: admissible weaker|different, delivered weaker
- lz4-c-4 R3: admissible weaker|different, delivered weaker
- tmm-4 R1: admissible stronger|different, delivered weaker
- tmm-4 R2: admissible stronger|different, delivered weaker
- lz4-wasm-6 R1: admissible different|weaker, delivered weaker
- lz4-wasm-6 R2: admissible different|weaker, delivered weaker
- tmm-2 R1: admissible stronger|different, delivered weaker
- tmm-2 R2: admissible stronger|different, delivered weaker
- lz4-c-5 R2: admissible weaker|different, delivered weaker
- lz4-c-5 R3: admissible weaker|different, delivered weaker
- lz4-rust-4 R2: admissible weaker|different, delivered weaker
- lz4-rust-4 R3: admissible weaker|different, delivered weaker
- lz4-rust-2 R2: admissible weaker|different, delivered weaker
- lz4-rust-2 R3: admissible weaker|different, delivered weaker
- lz4-rust-5 R2: admissible weaker|different, delivered weaker
- lz4-rust-5 R3: admissible weaker|different, delivered weaker
- lz4-wasm-7 R1: admissible different|weaker, delivered weaker
- lz4-wasm-7 R2: admissible different|weaker, delivered weaker
- lz4-rust-1 R2: admissible weaker|different, delivered weaker
- lz4-rust-1 R3: admissible weaker|different, delivered weaker
- subj-lz4c R2: admissible stronger|weaker|different, delivered weaker
- subj-lz4c R3: admissible stronger|weaker|different, delivered weaker
- lz4-wasm-4 R1: admissible different|weaker, delivered weaker
- lz4-wasm-4 R2: admissible different|weaker, delivered weaker
- subj-lz4wasm R1: admissible different|weaker, delivered different
- subj-lz4wasm R2: admissible different|weaker, delivered different
- tmm-1 R1: admissible stronger|different, delivered different
- tmm-1 R2: admissible stronger|different, delivered weaker
- lz4-wasm-3 R1: admissible different|weaker, delivered weaker
- lz4-wasm-3 R2: admissible different|weaker, delivered missing
- lz4-c-1 R2: admissible weaker|different, delivered weaker
- lz4-c-1 R3: admissible weaker|different, delivered weaker
- lz4-rust-3 R1: admissible weaker|missing, delivered weaker
- lz4-rust-3 R2: admissible weaker|different, delivered weaker
- lz4-rust-3 R3: admissible weaker|different, delivered weaker

| class | precision min–max | recall min–max |
|---|---|---|
| matches | 0.474–0.474 | 0.900–0.900 |
| weaker | 0.053–0.579 | 0.300–0.943 |
| stronger | 1.000–1.000 | 0.167–0.300 |
| different | 0.720–0.920 | 0.277–0.676 |
| vacuous | 0.750–0.750 | 0.429–0.429 |
| missing | 0.812–0.812 | 0.565–0.619 |
