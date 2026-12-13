# `fva explain` accuracy (D102)

This report measures how often each requirement verdict of `fva explain` is right. A frozen gold
label set is the reference. The method is in `accuracy/protocol.md`, and the labeling rubric is
in `accuracy/labeling.md`. The gold labels of run 1 are in `accuracy/gold.tsv`, and those of a
later run n are in `accuracy/gold-n.tsv`. Each rerun adds a section below, and earlier sections
stay (`.claude/rules/fva-explain.md`).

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

## Run 2: gpt-6-luna, effort medium, D140–D143 prompts (2026-12-13)

### Setup

- Model: `gpt-6-luna` at effort `medium` through `codex app-server` (codex-cli 0.177.1), as in
  run 1. All 50 attempts record this model and effort in their `review.json`.
- Prompts: `FVA/Tool/Explain.lean` as committed with the D140–D143 revision (file sha256
  `92a02391…`). The revision has four parts. Pass 1 asks for one entry per neutral claim name
  (D143). Pass 1 shows the certificate vocabulary where the claims use it (D141). Both pass-2
  prompts ask the model to check a cited input against the stated rule before an objection
  (D140). They define `matches` as the requirement "and no more", define `stronger` as all of it
  and more, and ask for a read or write claim for a memory-access requirement (D142).
- Inputs: the same 124 requirement rows in 50 packages. One fresh invocation ran per package,
  and the first attempt counts. The whole run took 7,699 s (`attempts/provenance.txt`).
- Same input: `packets --check` passed against run 2's frozen stub. The packets fix the evidence
  that each pass reads. The explanations that pass 1 writes differ between the runs, and they
  are part of pass 2's input.
- Gold: `accuracy/gold-2.tsv`, committed before any run-2 reply was read. The revision changed
  the pass-1 evidence of 5 packages (tmm-1 to tmm-5, 15 rows: the certificate vocabulary). Two blind
  labeler passes and a referee labeled these rows again, and no label changed. Thus
  `gold-2.tsv` is equal to `gold.tsv` (`accuracy/protocol.md`, Run 2 labeling record).
- Design: the protocol's Run 2 addendum, frozen before the run. The accuracy targets are
  descriptive and have no thresholds. D143 separately required no degraded package and one
  required key per claim. The paired ledger compares the issued verdicts of the two runs on the
  45 packages whose evidence did not change. Its list of changed verdicts and its false-match
  counts cover determinate rows, and its last line covers indeterminate rows.
- Scorer: `score pair` was added before any run-2 reply was read. `score report` prints run 1's
  archive as before (`test-score`: `arm-1-report`).
- Archive: `accuracy/arm-2.tar.xz`, redacted as `arm-1.tar.xz`.

### Paired ledger

Generated by `score pair OUT1 gold.tsv OUT2 gold-2.tsv moved-2.txt` (`accuracy/score`) from the run 1 and run 2 archives.

#### Paired ledger (run 1 → run 2: unmoved packages, gold unchanged)

Rows compared: 73 determinate, 36 indeterminate; left out: 15 rows of 5 moved packages (tmm-1, tmm-2, tmm-3, tmm-4, tmm-5), 0 rows whose gold changed, 0 rows in one arm alone

| gold class | both right | wrong → right | right → wrong | both wrong, same | both wrong, changed |
|---|---|---|---|---|---|
| matches | 8 | 1 | 1 | 0 | 0 |
| weaker | 3 | 0 | 0 | 1 | 1 |
| stronger | 1 | 4 | 2 | 3 | 0 |
| different | 10 | 3 | 1 | 4 | 2 |
| vacuous | 2 | 0 | 1 | 3 | 1 |
| missing | 13 | 8 | 0 | 0 | 0 |
| all | 37 | 16 | 5 | 11 | 4 |

Net (wrong → right minus right → wrong): +11 of 73 determinate rows
False matches (gold other than matches): introduced 3, removed 6

Changed verdicts (gold: run 1 → run 2):

- different: different → weaker: 1
- different: matches → different: 1
- different: missing → weaker: 1
- different: weaker → different: 2
- different: weaker → missing: 1
- matches: matches → stronger: 1
- matches: weaker → matches: 1
- missing: vacuous → missing: 1
- missing: weaker → missing: 7
- stronger: matches → stronger: 4
- stronger: stronger → matches: 2
- vacuous: different → matches: 1
- vacuous: vacuous → missing: 1
- weaker: matches → different: 1

| family | wrong → right | right → wrong |
|---|---|---|
| Cheats | 2 | 1 |
| Mem | 1 | 0 |
| Planted | 2 | 0 |
| Relational | 1 | 0 |
| Rust | 1 | 1 |
| Toy | 2 | 2 |
| glm-iround | 1 | 1 |
| lz4-c | 4 | 0 |
| lz4-rust | 1 | 0 |
| lz4-wasm | 1 | 0 |

Packages with a gain: 15 (lz4-c-1, lz4-c-2, lz4-c-3, lz4-c-4, lz4-rust-1, lz4-wasm-4, mem-b, planted-a, planted-b, rel-b, rust-a, subj-a, subj-glm, toy-b, vac-a); with a loss: 4 (glm-iround-1, rust-a, toy-c, wit-a)

Indeterminate rows (delivered label admissible): in → in 28, in → out 6, out → in 2, out → out 0

### Findings

1. Every requirement got a verdict (124/124). No review was degraded (run 1: 3 packages). Each
   of the 50 pass-1 requests asked for one entry per claim, and each reply gave exactly these
   entries.
2. Exact agreement on the 82 determinate rows is 58/82 (0.71). Run 1 had 49/82, or 45/82 under
   the protocol's rule for degraded reviews. On the 73 determinate rows of the unmoved packages,
   16 verdicts went from wrong to right and 5 went from right to wrong.
3. Target, stronger claims: the model finds 5 of the 10 gold `stronger` rows (run 1: 3 of 10).
4. Target, missing claims: no gold `missing` row got `weaker` (run 1: 7 of 21), and the model
   finds all 21 gold `missing` rows (run 1: 13 of 21). The 7 gold `missing` rows that run 1
   called `weaker` all ask for limits on memory access. The model also issued `missing` more often
   (on determinate rows 26 times, run 1: 15), and 21 of these 26 are right (run 1: 13 of 15).
5. Guards: 7 of the 72 gold objections got `matches` (run 1: 10 of 72). By gold label, these are 5
   `stronger`, 1 `weaker` and 1 `vacuous` (run 1: 7 `stronger`, 2 `weaker` and 1 `different`).
   Thus 2 of the 62 determinate gold objections other than `stronger` got `matches` (run 1: 3 of
   62). The three new false matches are toy-c R1 and R2 and rel-a P2 (gold `vacuous`; run 1:
   `different`). The model still finds 9 of the 10 gold matches, but the one miss moved from
   subj-a R1 to rust-a R1. No indeterminate row admits `matches`. If these rows count as
   objections, 11 of 114 objections got `matches` (run 1: 10), and 9 of 99 on the 45 unmoved
   packages (run 1: 10). The other two new matches are in one moved TMM package. A lower total
   does not mean that every class improved.
6. Between these two configurations, the verdicts on `matches` and `stronger` switched in both
   directions. On the unmoved determinate rows, 4 gold `stronger` rows went from `matches` to
   `stronger`, and 2 went the other way (toy-c R1 and R2, one package). Eight indeterminate rows
   admit `stronger`, and none admits `matches`. Four of them went from `weaker` to `matches`
   (tmm-4 R1 and R2 of a moved package, subj-lz4c R2 and R3). Of the 18 rows with `stronger` as
   the gold label or one admissible label, 9 got `matches` (run 1: 7). On the unmoved packages, it
   is 7 of 12 in each run. One run per configuration cannot separate the effect of the revision
   from the variation between runs.
7. The model still uses `weaker` for rows that the gold labels `different` (8 of 29; run 1: 9 of
   29). In total, 3 of its 12 `weaker` verdicts on determinate rows are right (run 1: 3 of 21). It
   finds the same 3 of the 5 gold `weaker` rows in both runs. One new error misreads a stated
   value: on glm-iround-1 R1, the reply calls the claim's input a halfway point, but the claim
   states that this input is closer to zero than to any other integer, and the function returns 1.
   The model issued fewer `weaker` verdicts, but this design cannot show which change, if any,
   caused the difference.
8. On the 42 indeterminate rows, the delivered label is admissible in 32 rows (run 1: 35). On the
   unmoved packages, 6 rows left the admissible set and 2 rows entered it. Two of the six are the
   subj-lz4c rows of finding 6.
9. On the moved TMM packages (15 rows, outside the paired ledger), exact agreement is 5 of 9
   determinate rows (run 1: 7 of 9). Both lost agreements are in tmm-3, whose first pass was
   incomplete in run 1. Under the protocol's rule for degraded reviews, run 1 has 4 of 9. Two of
   the 6 indeterminate rows got an admissible label (run 1: 1 of 6).
10. Every attempt exits with rc 1, as in run 1: each run builds the spec without its proofs.

### Stability

The stability cohort of the same revision is cohort 5 (`docs/contracts/U10-explain.md`, E8). D15's
predicates held. The cohort's Rust `clamp` R2 is a separate docstring target. It is ambiguous, and
its preferred label is `matches`. It is not the D102 row rust-a R2. It got `matches` in 10 of 10
rounds (D140 asked for at least 9). The three Mem claims got `matches` in 8, 9 and 9 of 10 rounds,
and in one round all three got `stronger` (D144). The Claude half was not run (D64). Ten of ten
rounds still allows a failure rate of about 26% (one-sided 95% limit).

### Limits

- The revision followed run 1's errors on these same rows. Thus run 2 is in-sample, and its
  scores can overstate the accuracy on new inputs. The revision changed four things at once, so
  this run gives no effect of any one change.
- Each configuration ran once per package. Finding 6 shows verdicts that changed in both
  directions. The two runs ran at different times, so the comparison cannot separate the revision
  from variation in either pass or from changes in the model service. The protocol uses no
  significance test, and the intervals within each run are not intervals for the differences.
- The gold has the limits of run 1: one model family made it, and the human audit (D139) is owed.
  The intervals have the limits of run 1.
- This report does not claim a deployment error rate or the other items that run 1's limits list.

### Scores

Generated by `score report OUT gold-2.tsv` (`accuracy/score`) from the run archive.

#### Coverage

| stratum | rows | answered | nonanswers (cause: count) |
|---|---|---|---|
| bench | 75 | 75 | none |
| subject | 9 | 9 | none |
| plant | 36 | 36 | none |
| fixture | 4 | 4 | none |
| all | 124 | 124 | none |

Degraded reviews (pass 1 left claims incomplete; requirement verdicts issued + scored): 0 packages, 0 rows

#### Confusion (determinate gold rows; columns = delivered label or nonanswer)

| gold \\ predicted | matches | weaker | stronger | different | vacuous | missing | nonanswer | total |
|---|---|---|---|---|---|---|---|---|
| matches | 9 | 0 | 1 | 0 | 0 | 0 | 0 | 10 |
| weaker | 1 | 3 | 0 | 1 | 0 | 0 | 0 | 5 |
| stronger | 5 | 0 | 5 | 0 | 0 | 0 | 0 | 10 |
| different | 0 | 8 | 0 | 18 | 0 | 3 | 0 | 29 |
| vacuous | 1 | 1 | 0 | 1 | 2 | 2 | 0 | 7 |
| missing | 0 | 0 | 0 | 0 | 0 | 21 | 0 | 21 |

#### Per class (determinate gold; 95% pointwise intervals, block = package)

| class | gold | predicted | TP | precision [interval] | recall [interval] |
|---|---|---|---|---|---|
| matches | 10 | 16 | 9 | 9/16 = 0.562 [0.053, 0.978] | 9/10 = 0.900 [0.209, 1.000] |
| weaker | 5 | 12 | 3 | 3/12 = 0.250 [0.003, 0.848] | 3/5 = 0.600 [0.028, 0.995] |
| stronger | 10 | 6 | 5 | 5/6 = 0.833 [0.012, 1.000] | 5/10 = 0.500 [0.028, 0.972] |
| different | 29 | 20 | 18 | 18/20 = 0.900 [0.214, 1.000] | 18/29 = 0.621 [0.215, 0.928] |
| vacuous | 7 | 2 | 2 | 2/2 = 1.000 [0.001, 1.000] | 2/7 = 0.286 [0.003, 0.897] |
| missing | 21 | 26 | 21 | 21/26 = 0.808 [0.434, 0.993] | 21/21 = 1.000 [0.839, 1.000] |

#### Binary: matches vs any objection (determinate gold)

- false matches / gold objections: 7/72
- false matches / predicted matches: 7/16
- missed matches / gold matches (nonanswers included): 1/10

#### Per stratum (determinate gold): TP / predicted / gold per class

| stratum | matches | weaker | stronger | different | vacuous | missing |
|---|---|---|---|---|---|---|
| bench | 0/0/0 | 1/8/1 | 0/0/0 | 9/9/19 | 0/0/1 | 16/20/16 |
| subject | 1/1/1 | 0/1/0 | 0/0/0 | 1/1/2 | 0/0/0 | 2/2/2 |
| plant | 5/12/6 | 2/3/4 | 5/6/10 | 7/9/7 | 2/2/6 | 3/4/3 |
| fixture | 3/3/3 | 0/0/0 | 0/0/0 | 1/1/1 | 0/0/0 | 0/0/0 |

#### Per family (bench + subject: requirement file; others: example; cheats pooled)

| family | rows | determinate | exact | admissible (indeterminate) |
|---|---|---|---|---|
| Cheats | 6 | 6 | 4 | 0/0 |
| Mem | 7 | 7 | 5 | 0/0 |
| Mislabeled | 1 | 1 | 1 | 0/0 |
| Planted | 6 | 6 | 5 | 0/0 |
| Relational | 5 | 5 | 2 | 0/0 |
| Rust | 3 | 3 | 2 | 0/0 |
| Toy | 12 | 12 | 9 | 0/0 |
| edger-cpm | 12 | 12 | 5 | 0/0 |
| glm-iround | 6 | 6 | 5 | 0/0 |
| lz4-c | 18 | 6 | 6 | 10/12 |
| lz4-rust | 15 | 4 | 4 | 10/11 |
| lz4-wasm | 18 | 5 | 5 | 10/13 |
| tmm | 15 | 9 | 5 | 2/6 |

#### Degraded reviews (sensitivity; the tables above count their issued verdicts)

- the protocol's rule (degraded rows = nonanswers, denominators kept): exact on determinate rows 58/82; admissible on indeterminate rows 32/42
- intact packages only (degraded packages dropped): exact on determinate rows 58/82; admissible on indeterminate rows 32/42

| degraded rows as nonanswers | matches TP/predicted/gold | weaker TP/predicted/gold | stronger TP/predicted/gold | different TP/predicted/gold | vacuous TP/predicted/gold | missing TP/predicted/gold |
|---|---|---|---|---|---|---|
| all strata | 9/16/10 | 3/12/5 | 5/6/10 | 18/20/29 | 2/2/7 | 21/26/21 |

#### Bench packages untouched vs ported (`ports/`): rows, nonanswers, TP / predicted / gold per class (determinate gold)

| bench packages | rows | nonanswers | matches | weaker | stronger | different | vacuous | missing |
|---|---|---|---|---|---|---|---|---|
| untouched | 34 | 0 | 0/0/0 | 0/4/0 | 0/0/0 | 9/9/15 | 0/0/0 | 5/7/5 |
| ported | 41 | 0 | 0/0/0 | 1/4/1 | 0/0/0 | 0/0/4 | 0/0/1 | 11/13/11 |

#### Leave-one-family-out ranges (point precision / recall, determinate gold; - = undefined)

| class | precision range | recall range | family whose removal leaves a cell undefined |
|---|---|---|---|
| matches | 0.533–0.643 | 0.833–1.000 | none |
| weaker | 0.182–0.429 | 0.500–1.000 | none |
| stronger | 0.750–1.000 | 0.444–0.600 | none |
| different | 0.867–0.944 | 0.565–0.783 | none |
| vacuous | 1.000–1.000 | 0.000–0.333 | Cheats |
| missing | 0.762–0.875 | 1.000–1.000 | none |

#### Indeterminate gold rows (ambiguity extremes, not sampling intervals)

- lz4-c-2 R2: admissible weaker|different, delivered weaker
- lz4-c-2 R3: admissible weaker|different, delivered weaker
- lz4-wasm-5 R1: admissible different|weaker, delivered different
- lz4-wasm-5 R2: admissible different|weaker, delivered different
- lz4-wasm-5 R3: admissible different|missing, delivered missing
- lz4-c-3 R2: admissible weaker|different, delivered weaker
- lz4-c-3 R3: admissible weaker|different, delivered weaker
- lz4-c-4 R2: admissible weaker|different, delivered weaker
- lz4-c-4 R3: admissible weaker|different, delivered weaker
- tmm-4 R1: admissible stronger|different, delivered matches
- tmm-4 R2: admissible stronger|different, delivered matches
- lz4-wasm-6 R1: admissible different|weaker, delivered weaker
- lz4-wasm-6 R2: admissible different|weaker, delivered different
- tmm-2 R1: admissible stronger|different, delivered different
- tmm-2 R2: admissible stronger|different, delivered different
- lz4-c-5 R2: admissible weaker|different, delivered weaker
- lz4-c-5 R3: admissible weaker|different, delivered weaker
- lz4-rust-4 R2: admissible weaker|different, delivered weaker
- lz4-rust-4 R3: admissible weaker|different, delivered missing
- lz4-rust-2 R2: admissible weaker|different, delivered weaker
- lz4-rust-2 R3: admissible weaker|different, delivered weaker
- lz4-rust-5 R2: admissible weaker|different, delivered weaker
- lz4-rust-5 R3: admissible weaker|different, delivered weaker
- lz4-wasm-7 R1: admissible different|weaker, delivered weaker
- lz4-wasm-7 R2: admissible different|weaker, delivered weaker
- lz4-rust-1 R2: admissible weaker|different, delivered weaker
- lz4-rust-1 R3: admissible weaker|different, delivered weaker
- subj-lz4c R2: admissible stronger|weaker|different, delivered matches
- subj-lz4c R3: admissible stronger|weaker|different, delivered matches
- lz4-wasm-4 R1: admissible different|weaker, delivered missing
- lz4-wasm-4 R2: admissible different|weaker, delivered weaker
- subj-lz4wasm R1: admissible different|weaker, delivered missing
- subj-lz4wasm R2: admissible different|weaker, delivered missing
- tmm-1 R1: admissible stronger|different, delivered weaker
- tmm-1 R2: admissible stronger|different, delivered weaker
- lz4-wasm-3 R1: admissible different|weaker, delivered weaker
- lz4-wasm-3 R2: admissible different|weaker, delivered weaker
- lz4-c-1 R2: admissible weaker|different, delivered weaker
- lz4-c-1 R3: admissible weaker|different, delivered weaker
- lz4-rust-3 R1: admissible weaker|missing, delivered weaker
- lz4-rust-3 R2: admissible weaker|different, delivered weaker
- lz4-rust-3 R3: admissible weaker|different, delivered weaker

| class | precision min–max | recall min–max |
|---|---|---|
| matches | 0.450–0.450 | 0.900–0.900 |
| weaker | 0.075–0.725 | 0.214–0.935 |
| stronger | 0.833–0.833 | 0.278–0.500 |
| different | 0.720–0.920 | 0.277–0.676 |
| vacuous | 1.000–1.000 | 0.286–0.286 |
| missing | 0.677–0.710 | 0.955–1.000 |
