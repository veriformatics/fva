---
paths:
  - "fvaRecheck/**"
  - "scripts/check-recheck"
---

# fvaRecheck package law

- `fvaRecheck/` = Lake package `fvaRecheck` (contract `docs/contracts/U38-recheck.md`, Decisions "Shared multi-kernel re-check"): imports Init, Std + its own modules alone; library `FvaRecheck` + test driver `FvaRecheckTest.Main` never reach `FvaRecheck.Proof*`; proofs = library `FvaRecheckProof` (root `FvaRecheck.Proof`, a default target): a new proof module joins `FvaRecheck/Proof.lean`'s imports, else `scripts/check-recheck` fails it as unbuilt.
- Reviewed once: `FvaRecheck/Spec.lean` + `FvaRecheck/Spec/Rules.lean`. Verified: `Policy.lean` (`Policy.eval` ↔ `Pass`, `covered` ↔ `Covered`), `Rules.lean` (`classify` satisfies `Classify`, which holds of one value). The executable selection + cut run in one pass (`linesTR`, `lastAt`), each proven = the reviewed reading: the reviewed `lines`/`afterLast`/`beforeLast` as code recurse per line + scan per position (the scale test: > 300 s on them, 0.66 s on the one-pass path). Bridges `Proof/Bridge.lean`: fva's D122 formula, fvapi 2b5a9525a8c6 `Pass`, fvdep a69c26c77fd7 `kernelWalk`, each transcribed apart from the presets. Glue: `Regex.lean` (fvapi's subset), `Json.lean` (RFC 8259 reader: a number kept as its lexeme, a lone surrogate = an error).
- `lake test` = named cases from the contract's text (`FvaRecheckTest/Policy.lean`), scale (`Scale.lean`; `FVARECHECK_SCALE_LINES` explores), tester-9's oracle ports + vectors (`Oracle/*`, seed 122; regex corpus seed 90373), the spike differential (`Spike.lean`: C13's tables through `classify` vs each oracle, departures counted), tester-11's blind acceptance vectors (`FvaRecheckTest/Accept/*.jsonl`, grammar `schema.txt`; `Accept.lean` fails closed: a row that does not decode, a repeated id or a file off its pinned row count = a failure; a unit adding vectors moves the pin). Each C15 package-core plant goes red twice: the specification alone at its proof or bridge, the specification + implementation together at its named case + ≥ 1 acceptance vector. Seen firing (driver): an expected value flipped, an extra key, a dropped row, a repeated id, an uppercase hex digit → 1 failure each.
- A released version never changes: once tag `fvaRecheck-v<version>` exists on the remote, a change under `fvaRecheck/` bumps `version` in its lakefile (`scripts/check-recheck`).
- Builds + tests run on the proof host (`CLAUDE.local.md`): `scripts/check-recheck` builds a copy of the package alone; `--static` = every check but the build (local-safe).
