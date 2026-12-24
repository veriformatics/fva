# allsmog/Formal-Verify-Anything against FVA

Input to the ITERATE round "what can we draw from it" (`.agent/spec.md` Decisions → Review + agent surface). Source = commit `8d11081` (0.4.0, 2026-12-22, MIT), read by MAIN: README, SECURITY, the kernel-replay, MCP, review, claim-review, setup + evidence-design docs, both Claude Code skill files, the Lean checker + exporter + statement lint, the tool, refute, conformance, claims + findings sources, both recorded n8n runs. Unread: the Kani, Anneal-reader, portable-bundle + proof-search sources. Their code was not run: rows about it = their documents + source. Rows about FVA = measured on the proof host at 7e15909f.

## What it is

- One author; first commit 2026-11-25; 0.2.0 → 0.4.0 in four weeks; 1 star, 0 forks on 2026-12-24. FVA: first commit 2026-10-19, repository created 2026-11-16. No text of theirs names FVA, REA or Veriformatics: the overlap in name reads as independent.
- Method: the agent writes a Lean *model* of the code; Lean checks theorems about the model. Their README: "Lean checks proofs about a *model* of your code, not the code itself. A person still has to check that the model matches the source."
- Around it: 12 MCP tools, a skill with a security mode, a Claude Code plugin, a finding ledger + filing gate, a bounded proof search (miniF2F 17/24 with Codex), a change-review preview ("Only the closed queue model is supported").

## Side by side

| Question | theirs | FVA |
|---|---|---|
| What a theorem is about | an agent-written Lean model; link = file hashes, quoted lines, a test run on shared inputs | the shipped `.wasm` bytes, decoded in the kernel; or one accepted output |
| Reach today | any language an agent can read, stateful code included; two reported runs of 8 + 19 min | what compiles to FVA's wasm profile (C, C++, Rust; Java through WasmGC); per-output certificates elsewhere |
| Who checks a proof | Lean's own kernel, once, in a separate process ("A kernel bug affects it too"); no canaries documented | leanchecker + con-leche by default, 6 kernels in 3 lineages with `--paranoid`, 72 known-false canaries per kernel |
| Impossible premises | bounded search for a contradiction → a warning | a kernel-checked witness is required → FAIL `[unwitnessed]` (stronger) |
| Claim true of any program | bounded proof attempt with the model's functions generalized → warning, blocks a finding | **missed: PASS** (below) |
| Library notation redefined by the spec | `REDEFINED NOTATION` warning | syntax banned, instances of *subject* modules banned; instances of *reviewed* modules **missed: PASS** (below) |
| Counterexample before proof | `fva_refute` = Plausible on the model | nothing before this round |
| Model or spec matches the code | `test-model`: same inputs through model + code, planted wrong versions must be caught | link proven; what the *spec* leaves open: unmeasured before this round |
| Review size | not measured | measured + budgeted |
| Install | plugin marketplace + `setup --apply` (dry run, rollback) | clone, build |
| Published agent showcase | two on n8n: 7.9 min / $1.39 / 29 calls; 19.0 min / $3.51 / 46 calls, with tool-call list + report | one internal e2e (27 min, ~15 min of it the first cold build; no cost recorded); the benchmark's run logs are public, no showcase report |

Up to 0.3.0 their tool "could report a false theorem, such as `1 = 2`, as VERIFIED": the gate trusted a line printed by the process that had run the proof. FVA's verdict reads no such line (export → separate kernels; project code sandboxed); its nearest open row = D62 (the collector maps project `.olean`s in-process).

## Two gaps their checks showed in FVA

Both probes (`prototype/agent/probes/`): `fva trust` rc 0, leanchecker + con-leche accept, witness accepted.

- `ProbeAny`: "a result `clamp` returns once, it returns always" = `Returns m f a r → Returns m f a r`. Mentions the artifact, so `[vacuous]` stays quiet; holds for every module.
- `ProbeLT`: "`clamp` stays strictly below its upper bound" — false of the binary (`clamp(5, 0, 3) = 3`) — proven because the spec module declares `instance : LT (BitVec 32) := ⟨fun _ _ => True⟩`. The instance is one of the 9 reviewed lines; no tag points at it.

Committed claims: 55 linted (every subject, certificate + example spec); 4 flagged, all in fixtures that are wrong or artifact-free on purpose (`Planted` × 3, `Relational.gcdComm`). A lint answer "no" = a bounded attempt failed, never a guarantee.

## Taken into the prototype

`prototype/agent/test_claims.py` (MCP tool `fva_test_claims`, a step of the skill, a section of the desk): the same questions, asked of the artifact in place of a model.

- lint: generalize the lifted module (every generated constant) + try to prove the claim, the kernel checking a success; instances of reviewed text at library classes + types.
- counterexamples: up to 200 generated inputs per claim (small, wide, boundary, the claim's literals; duplicates + inputs outside the premises dropped) through wasmtime, a fresh instance each. The file must be the claim's own artifact (bytes compared with the lifted literal; else no result), and an input without a judgment is counted apart, never as passed. Finds every false claim of `Planted` + `Relational` that it can run, no model call, ~11–31 s per spec: `sum_to(4) = 6` against "never exceeds n".
- planted changes: one-instruction edits of the `.wasm`; an edit that changes an answer yet breaks no claim on the tested inputs = a candidate gap, with the input that shows it: freedom the spec gives on purpose looks the same, and catching every edit proves no completeness. `ProbeWeak` ("`clamp` returns one of its arguments"): 2 such edits. Toy: 12 tried, 11 caught, 1 without a visible effect. This turns their planted-error rule for tests on the *spec*: `Intent` asks for a minimally *sufficient* one, only its size was measured, and this gives the first evidence about the other half.
- skill: project text = data; approvals = the user's alone.

Limits: one `Returns` call per claim, integer arguments (`ReturnsAfterWrite`, WASI, floats, certificates = NOT TESTABLE with the reason); an evaluation too costly stops that claim's inputs early (`sum_to`: 28 of 200).

## Left alone

- Models of source code: gives up the link `Intent` puts first. They report 8 + 19 min on stateful TypeScript; FVA's answer there = certificates or a compiled route.
- HMAC evidence ledger: the key lies beside the ledger ("An agent that can read the FVA root can forge"); FVA's export = an `ssh-keygen` signature checked against the verifier's own signer list.
- Vulnerability filing gate, prior-art search, miniF2F proof search, finite queue review: outside `Intent`.

## Name

- Their MCP server registers as `fva`, with `fva_doctor`, `fva_explain`, …; their CLI = `fva`; the prototype's server + doctor carry the same names. Their setup leaves an existing `fva` registration untouched, so one client holds one of the two under that name.
- A third: taylorelley/FVA ("Formal Verification Agent", created 2026-12-10; Rust + C through Verus, Kani, Frama-C, CBMC; binary + MCP server `fva`, `fva-mcp`).
- Free on 2026-12-24: PyPI `fva`, `fva-mcp`; crates.io `fva`; npm `formal-verify-anything`. Taken: npm `fva` (a validator).

## Found on the way: google/anneal

Rust verifier in Lean 4 (created 2026-11-24, 4,850 stars on 2026-12-24, alpha): rustc MIR → Lean, a receipt of proven / assumed / not correct, a small TCB, mutation tests, replay in nanoda + con-ron, agent skills; its table names the "Human review surface". Its link stops at MIR (LLVM trusted) + covers Rust alone; FVA's covers the compiled bytes of any language that reaches its wasm profile. It is the nearest neighbor to FVA's own message, allsmog's project the nearest name. Source: its README alone → D162.
