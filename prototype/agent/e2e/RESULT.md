# e2e run 2 (D147 acceptance)

`prototype/agent/e2e/run`: `claude -p`, tools = the fva MCP server alone (`--tools ""`, `--strict-mcp-config`), `FVA_REMOTE=vflab`.

- Verdict: `fva_trust` PASS (rc 0) for claim `AbsDiff.absDiff` stating R1 over every `a b : BitVec 32`, witness theorem included; review surface = 9 code lines (`AbsDiff.Spec`) + 2,309 reviewed-once lines in 14 FVA modules.
- Tool calls (29 turns, 27 min wall, of which ≈ 15 min = the first cold build of the vendored FVA package): doctor 1, compile_c 1, init 1, project read 12 / write 6 / list 2, build 3, trust 2; no tool outside `mcp__fva__*`.
- Claim as written:

```lean
@[fva_claim] def absDiff : Prop :=
  ∀ a b : BitVec 32, ∃ r : BitVec 32, r.toNat = ((a.toNat : Int) - b.toNat).natAbs ∧
    Returns Lifted.module "abs_diff" [.i32 a, .i32 b] [.i32 r]
```

- Defect found by the agent: the first trust = `[link]` FAIL — the checkout's `*.wasm` ignore rule kept `absdiff.wasm` out of fvrun's sync; it added a `.gitignore` exception itself. Fix: `runner.unignore` adds each ignored project file (outside `.lake`) as an exception before a remote run and reports it (`unignored`); checked on a scratch project (`git check-ignore` rc 1 after), not by a third e2e run.
- Run 1 stopped at `fva_doctor` (local Lean 4.36 ≠ pin) → doctor checks the build host when `FVA_REMOTE` is set.
