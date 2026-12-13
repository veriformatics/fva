# Multi-kernel re-check across the Veriformatics tools (D121)

Three re-checks of Lean proofs by several kernels exist, each with its own kernel set, limits, sandbox + challenge form. This table = the input to the user's ruling on one owner (`.agent/spec.md` Decisions → Roles). Sources: fva ded52cf5, fvdep a33efa5, fvapi 2b5a9525 (2026-12-08); fvdep + fvapi rows = researcher-9 + researcher-10 (`path:line` + excerpt each), key anchors rematched by MAIN at source; fva rows = MAIN.

## Shared ground

- All three run the same Lean 4.35.0 toolchain binaries: con-leche sha256 `23a32522…e621` (fva `.tools/lean-4.35.0/bin`, fvdep `tool/FvdepCore/Judge/Profile.lean:64`, fvapi `verify/profile.json:125`); fvdep's leanchecker `12c38901…` + nanoda `cbf13950…` pins = fva's toolchain files. ⇒ a limit of one bundled kernel binds all three. D120 = one: con-leche `67f04630` (Lean 4.35.0's pin) bounds its checker recursion at `checkFuel` = 100,000 levels (`ConLeche/Kernel/Core.lean:2063`, exhaustion = exit 3 `fuel exhausted: whnfCore`, `:2029`); `c26f7931` raised it to 2^62 (a deeper recursion then ends on the ≈ 1 GiB thread stack, exit 134); first bundled in Lean v4.37.0-rc1 (pin `6810492c`); Lean v4.36.0 bundles `b46cb0e6`, 2,581 commits behind 4.35.0's, without it.
- Export = `leanexport` (format 3.1.0) of a root set's closure; statuses from each kernel's own exit code (never Lake's "any nonzero = rejected").
- Standard axioms {propext, Classical.choice, Quot.sound}; nanoda run with `unpermitted_axiom_hard_error: true`.

## Comparison

| row | fva `trust` | fvdep `check` | fvapi `dev replay` (U2) |
|---|---|---|---|
| entry | `fva trust <dir> --spec-module M …` → `FVA/Tool/Trust.lean:283–333` | `fvdep check [ids]` → `Workflow.Check.plan` (`tool/FvdepCore/Workflow/Check.lean:379`) | `fvapi dev replay --package DIR --inventory F --profile F --expected-source DIR --axioms …` → `Fvapi/Verify/Replay.lean:284` |
| challenge (what the kernels must check, bound how) | claims = `@[fva_claim]` defs of the reviewed spec module; proofs = theorems typed by the claim constant (`Expr` equality, collector); spec closure recompiled from source + compared (D65); witnesses (U37) | fixed template: a monomorphic theorem `@Eq.{u} T impl spec` (or `… (shape spec)`); trusted export e1 vs proof export e2, trusted closure compared by structural α-equivalence (`Judge/Statement.lean:4–8`, `Judge/Compare.lean:4–10`) | challenge module = the reviewed modules copied + the proof stubbed `sorry`, solution built beside it; snapshot hash = inventory's `expected_snapshot` (`Replay/Input.lean:109`); proof type exactly `.const claim` (`tools/lean/Inventory.lean:166`); `lake comparator` on challenge vs solution |
| export roots | claims + proofs + witnesses + each lifted `decode_eq` + `fixedBundle` (`FVA/Tool/Trust.lean:286–289`) | e2 = proof + mandatory set (`Judge/Plan.lean:17–21`) | proof + allowed axioms + comparator targets (`Replay.lean:138`) |
| kernel set | default {leanchecker, con-leche}; `--paranoid` = all 6 (`FVA/Trust/Replay.lean:43–65`) | fixed {leanchecker, con-leche, nanoda}, no option (`Evidence.lean:54`) | profile-supplied: service = all 6; caller profile = any set ∋ leanchecker + a non-Lean lineage (`Verify/Profile.lean:16,31`) |
| acceptance | none reject/crash/timeout + ≥ 1 non-Lean-lineage accept (`FVA/Spec/Trust.lean:246–247`); decline tolerated | unanimity: all 3 accept, any decline/reject/crash fails (`Evidence.lean:311–320, 574`) | leanchecker accepts + ≥ 1 non-Lean accept; every result accept or a named decline (`Verify/Policy.lean:59`) |
| status map | rc 0/1/2 = accept/reject/decline, other rc or signal = crash, wall limit = timeout; lean4lean rc 1 + limit message = decline (`Replay.lean:79–86, 124–143`) | per-kernel table over rc + both streams; signal = crash; deadline = timeout; setup faults = infrastructure (overrides the verdict) (`Judge/Kernel.lean:182–197`) | profile adapter: rc map + crash regex per kernel; rc > 128 / unmapped = crash; decline needs a captured feature name (`Replay/Decision.lean:9–25`) |
| limits | 1200 s per kernel (`--kernel-limit`), 3 kernels side by side, con `--jobs=2`, nanoda 1 thread + unlimited stack; no memory cap | sequential; leanchecker 89 s, con-leche 71 s (2 jobs), nanoda 60 s (2 threads); tmpfs work 1 GiB; no memory cap (`Judge/Profile.lean:64–66`, fvdep `docs/contracts/U5-sandbox.md:14`) | sequential; 120 s each; `prlimit --as` 8 GiB per process; nanoda 4 threads (`verify/profile.json:63,117,353`, `Replay/Process.lean:51–52`) |
| binary integrity | toolchain sysroot via `lean-toolchain`; no expected kernel hash (hashed only as cache keys: canaries, D74) | sha256 per kernel binary + toolchain fingerprint pinned, checked each run (`FvdepIO/Judge.lean:42–56`) | sha256 per binary + runtime digest pinned, rechecked just before each run (`Verify/Host.lean:35`, `Replay.lean:174–180, 233`) |
| canaries | 72 known-false (Lean Kernel Arena round-2026-09 + lean4#15704) on every run, statuses cached per binary × invocation × canary; verdict rule `checker`: each run-set kernel decides each canary, an acceptance only if known + another kernel rejects (`FVA/Spec/Trust.lean:248–252`) | 6 controls (arena + 1 fixture) in a gate stage alone, not at `check` time | none per claim; self-audit = pinned fva (`verify/capsule.lock` 79f7058e) `trust --paranoid` on fvapi's own claims |
| sandbox: project code | bwrap full (`/` ro, home covered, no network, `--disable-userns`; writable = `.lake` + temp) for build, `lake env`, rebuild + exporter; the collector imports project `.olean`s in-process (D62) | bwrap ≥ 0.8 mandatory, `--cap-drop ALL`, every load of built code inside a step, size-capped tmpfs (`FvdepCore/Sandbox.lean:59, 84–108`) | none: plain `lake build` + `lake env` under timeout + AS cap; hostile packages out of U2's scope (`docs/contracts/U2-trust.md:82`) |
| sandbox: kernels | none (timeout only) | the same bwrap runner, e2 + config visible alone, `LEAN_ABORT_ON_PANIC=1` (`Judge/Kernel.lean:46–56`) | setsid + timeout + prlimit; the comparator's kernels in bwrap |
| reuse | canary statuses; gate-only verdict reuse (D74) | command-local memo of completed statuses (`Judge/Reuse.lean:11–36`) | none |
| failure evidence | `FVA_TRUST_BUNDLE`: per-kernel output, export digest, scrubbed report | first nonblank stream line per kernel, ≤ 1,024 B | JSON per claim (rc, status, lineage, time, feature, config id); temp files removed |
| planted checks | test-trust cheats (axiom, sorry, skip-kernel, Decline), planted canary sets | judge suite R cases + gate plants | blackbox comparator controls + kernel fixture controls (`TestsU2/fixtures.py`) |
| depends on | — | — (fvapi code ported for JSON/FS/hash, not replay) | pinned fva for self-audit |

Planned: fvapi U9 "Client core + re-check" (`fvapi/.agent/spec.md:75`; `docs/api.md:111` `verify DIR --challenge FILE`): a caller-side re-check with its own kernel policy + canaries, unbuilt; U12 admission sandbox. ⇒ a fourth copy unless one owner is ruled first.

## What differs (the parts a single owner reconciles)

- Kernel-run layer (export → kernels → statuses → policy): same job three times, three status maps, three limit sets, two integrity schemes. Shareable.
- Acceptance policy: three different rules (≥ 1 independent accept + no bad; unanimity; Lean + independent accept + named declines). A shared layer carries policies as data; each tool picks one.
- Isolation: fvdep's kernel + project sandbox is the strictest; fva confines project code but not kernels and maps project `.olean`s in-process (D62); fvapi's dev replay confines nothing.
- Canaries: only fva runs them per check and folds them into its verdict.
- Challenge construction (claim attribute, Eq template, comparator challenge) = each tool's own product surface; stays with the tool.

## Consumption forms for one owner

- Focus order (Decisions → Roles): fva → fvdep → fvapi; fva's trusted core takes no fvdep module ⇒ fvdep cannot own a layer fva uses; fva owning it = the direction already ruled.
- fva's kernel-run modules (`FVA.Trust.Replay`, `.Canary`, `.Verdict`, `FVA.Spec.Trust`, `FVA.Proof.Trust`) import `Lean` alone, no Mathlib ⇒ they can leave the Mathlib package as a package of their own. fvapi's shipped runner is Std-only (`Fvapi/Verify/Replay.lean:5`) ⇒ a shared runner it links must drop `Lean` (Json, `findSysroot`, `Name`) for Std, or fvapi calls it as a process.
- Forms: (a) a Lean-core package in the fva repo, required by fva, fvdep + fvapi at a pinned fva release; (b) an `fva` command (e.g. `fva recheck EXPORT --profile F`) the others run at a pinned release (each must then build or fetch fva + Mathlib); (c) three copies (status quo).
- Content of a shared layer = the strictest of each: fvdep's kernel sandbox + pinned binary hashes + infrastructure status, fva's canary coverage rule + failure bundles + decline handling, fvapi's kernel profile as data + address-space cap; acceptance policy = data each tool picks (≥ 1 independent accept | unanimity | Lean + independent accept); challenge construction stays with each tool. fvdep's judge proofs (`FvdepCore/Evidence.lean`) + fva's verdict proof re-target its types.

## Ruling

User ruling 2026-12-08 (Decisions → Roles): owner = fva, form (a) — a Lean-core package in the fva repo, required by fva, fvdep + fvapi at a pinned fva release, with the content above. Built in the IMPLEMENT scope `Shared multi-kernel re-check` (request = D122's row; record `.agent/archive/implement-shared-recheck.md`; live law `.agent/spec.md` Decisions → Shared multi-kernel re-check).

## Outcome

- Package `fvaRecheck/` (Lean core alone; contract `docs/contracts/U38-recheck.md`), released as tag `fvaRecheck-v0.1.0` (record `release/fvaRecheck/release.json`). `fva trust` re-checks through it: its kernels now run sandboxed, at pinned sha256, under address-space caps (the fva column above = the state before it).
- A3: fvdep's `semver.compare@1.0.0` e2 + fvapi's `policy-exact` export re-checked through the released package under each tool's settings → each tool's own verdict (`release/fvaRecheck/<tool>.actual.json` vs `<tool>.oracle.json`).
- fvdep + fvapi production migration = their own scopes (fvdep: `.agent/deferred.md` D130; fvapi: delivered, fvapi 714d10f5).
