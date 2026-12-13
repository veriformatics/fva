---
paths:
  - "FVA/Tool/Explain.lean"
  - "FVA/Tool/Codex.lean"
  - "scripts/explain-stability"
  - "bench/regrade/fva-explain/**"
---

# fva explain measurements

- Two measurements grade the shipped model + prompts (Decisions: Non-expert review aid): a change to a prompt, schema, model, effort or what pass 1 shows (comment stripping, neutral names, vocabulary files) reruns both in its own unit, results in its commit body.
  - Stability = `scripts/explain-stability run OUT 10` + `report OUT`: D15's predicates + per-row counts; cohort records `docs/explain-stability/`, contract `docs/contracts/U10-explain.md` (one E row per cohort).
  - Accuracy (D102) = `bench/regrade/fva-explain/accuracy/` (`protocol.md`, rubric `labeling.md`): `prep OUT` → `run OUT` → `packets OUT --check` → `score report OUT gold-<n>.tsv` (run 1: `gold.tsv`) + `score pair` against the previous arm (`moved-<n>.txt`: packages whose pass-1 evidence moved); the report `bench/regrade/fva-explain/accuracy.md` gains a section per rerun (model, prompts commit, paired ledger, scores), earlier sections kept.
- The gold labels the claims + source text the model reads; it binds a rerun while `packets --check` passes: unpack the committed arm archive's `arm/stub/` (`accuracy/arm-<n>.tar.xz`, the latest) into OUT first (the gold's packet bytes), then `run OUT`, then `packets OUT --check`. A red package (its spec, requirements or pass-1 rendering moved) → relabeled blind (two labelers + referee, `labeling.md`) into `gold-<n>.tsv` before any reply of run n is read; each earlier gold file stays (each run is scored by its own).
- OUT lies outside the checkout (`bench/tasks/prepare` refuses inputs naming it). `run` prints id, rc + seconds alone: read no verdict before the gold freezes. An arm archive (`accuracy/arm-<n>.tar.xz`, one per rerun) is redacted before commit (machine paths → `/home/developer`, zero hits for host + workspace labels); each attempt's `sha256.txt` is rewritten over the redacted bytes, the run's own kept as `sha256.orig.txt`.
- `test-score` (test-checks) = the scorer's own controls; a scorer change keeps it green + adds a case for the change.
