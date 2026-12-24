# Review snapshot `fva-desk/0` (desk input)

`fixtures/<case>.json` = `fva-review snapshot` output (`../make-fixtures` rebuilds all). Real `fva trust --json` runs (`trust/`, vflab) + committed `fva-explain.json`; review ledgers = QA states.

Cases: `toy-unreviewed` (PASS, 0/3 approved), `toy-partial` (1 accepted, 1 rejected), `toy-verified` (VERIFIED), `toy-stale` (one approval for an older fingerprint), `mem`, more examples + `cheat-*` (trust FAIL, no explanation) as their runs land.

Top level:
- `subject`, `title`, `specModule`, `specFile`, `specSource` (the reviewed Lean text, whole), `artifacts[]` {path, sha256, bytes, kind, linkOk}
- `trust`: `verdict` pass|fail; `issues[]` {tag, text}; `kernels[]` {kernel, lineage, status}; `canaries` {set, runs, accepted}; `surface` {lines (per-project review surface), modules[] {module, lines}, reviewedOnce (FVA base lines, reviewed once for all projects)}; `vocabulary[]` {origin core|mathlib|base|project, name, module, doc} = every name the claims use
- `explain`: null (never run) | {generated, model, stale, injection[], requirementsFile, requirements[] {id, text, verdict matches|weaker|stronger|different|vacuous|missing, reason, claims[]}}
- `claims[]`: {name, short, intent (docstring), statement (elaborated Lean, null without explain), fingerprint (sha256 of statement + artifact; null without statement),
  proof {status proven|unproven|failed|"proven, project failed", theorems[], axioms[], witness[], domain, issues[]},
  explain {summary, verdict, reason, serves[], examples[] {args[], spec[], binary[], holds, status confirmed|cost|…}, kind, fn, params[] {name, bits}, resultBits[]} | null,
  catalog {pattern, sentence} | null (reviewed-once pattern: show the sentence in place of bespoke review),
  controlled {supported: true, text} | {supported: false, reason} (deterministic controlled-language sentence; D24),
  review {status unreviewed|approved|rejected|stale, approval {claim, fingerprint, decision accept|reject, note, reviewer, at} | null}}
- `tests` (absent = never run; `prototype/agent/test_claims.py`: testing, never proof, no part of `review`; the snapshot refuses results of another spec module or `.wasm`): `claims{name}` {status NONE FOUND|COUNTEREXAMPLE|NOT TESTABLE|NO INPUT, tested, export, why, counterexample {args, wasmReturns, claimSays}, skipped (inputs outside the premises), unjudged (no judgment: too slow), note, mentionsArtifact, holdsForAnyArtifact true|false|null (ill-typed generalization, or no artifact mentioned), redefines[] (what the spec defines anew, e.g. `LT (BitVec 32)`), says (the claim's docstring)}, `exportsWithoutTestedClaim[]`, `planted` {tried, places, caught, sameAnswers, undecided, unnoticed[] {change, function, export, args, original, changed}} | null
- `glossary` {term: definition} = the controlled language's words, reviewed once
- `review` {state "FAIL" | "PROVEN, UNREVIEWED" | "VERIFIED", rc 1|2|0, approved, total}
- `snapshotSha` = identity of this snapshot (a receipt binds to it)

Receipt (the desk exports it; `fva-review apply-receipt <snapshot> <receipt>` records it):
`{"schema": "fva-desk-receipt/0", "snapshotSha", "subject", "at", "decisions": [{"claim", "fingerprint", "decision": "accept"|"reject", "note"}]}` — only claims the reviewer decided; a claim without fingerprint (no statement) or of a FAIL snapshot cannot be accepted.
