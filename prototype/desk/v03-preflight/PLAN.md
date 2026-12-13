# Pre-flight checklist

- Porcelain #F0F3F7 (surround + etched lines); white #FFFFFF (sheet); ink #18263A (type); signal blue #174F85 (proof/checklist); amber #F1C66A (awaiting sign-off); maroon #8A3042 (failed or rejected).
- System sans: 48/52 status, 26/30 subject, 20/26 section, 16/25 body, 14/20 metadata. System mono only for Lean. Reading width ≤ 68ch.

```text
 FVA / Review desk                       Pre-flight checklist
 ┌─────────────────────────────────────────────────────────┐
 │ Recorded sign-off state         ■ □ □   1 / 3 accepted  │
 │ PROVEN, UNREVIEWED                                      │
 │ Proof checks passed. Human sign-off is incomplete.      │
 └─────────────────────────────────────────────────────────┘
 Subject title
 ┌─ Claim checklist ───────────────────┬─ Proof evidence ─┐
 │ 1   sumTo       Rejected    Read +   │ Trust verdict     │
 │     [expanded: statement, evidence]  │ Review surface    │
 │     [Accept] [Reject]  Note          │ Kernel replays    │
 │ 2   clamp       Pending     Read +   │ Issues            │
 │ 3   gcd         Accepted    Read +   │                   │
 │ Finish review / Export receipt       │                   │
 └──────────────────────────────────────┴───────────────────┘
```

- Premise test: a generic dashboard shows equally weighted cards and naked actions. Use one dense sign-off sheet with numbered reading order, vertically ruled checklist rows, an attached proof docket, and a prominent dispatch-state panel. No free-floating controls.
- Open each item to reach its actions; collapse to recover the overview. Lean + example vectors stay on demand. No accept-all, no default draft decisions. Notes travel only with an explicit decision.
- Keep recorded sign-off and in-page draft separate: choosing Accept does not make a snapshot VERIFIED. Pending = no recorded decision for this fingerprint and no draft decision. Rejection resolves a pending decision but does not count as an approval.
- Mobile: verdict → title → checklist → proof docket; small-screen link jumps to proof docket. Each row wraps. Native disclosure and button controls support keyboard; no animated transitions.

| Check | Result |
|---|---|
| Build + fixture coverage | `desk-build` rc 0, 1 × 5, no failures in worktree (`UV_NO_SYNC=1` + editable package in `out/.venv`) and isolated copy (standard command, offline). Synthetic trust FAIL also renders: null `statement`/`explain`/fingerprint. |
| Desktop + mobile captures | `webcap` rc 0 + inspected 6/6 full pages: toy-unreviewed / toy-partial / mem × 1280 / 390. Expanded toy-partial at 390 inspected. Main text pairs ≥7.31:1 on white/base; no animation. |
| Browser receipt flow | ChromiumFish: Space opens focused item, actions hidden while closed; draft/clear update pending; recorded state unchanged; downloaded JSON byte-equal to copyable text; one selected toy-partial acceptance applied to temporary ledger, rc 0. Synthetic FAIL refuses Accept and exports Reject with null fingerprint. Clipboard picker not exercised. |
| Constraints + obstacles | Seed checkout lacks `desk/uv.lock`; `--no-lock` unsupported, `--frozen` needs lock. Build tests above stayed in write allowlist. Browser harness adjusted for fresh tab, scrollbar width, native disclosure visibility and Space key; first ledger check used a file overwritten by second QA download, rerun with distinct filenames passed. Browser drafts are page-local and lost on reload. Consumer `apply-receipt` does not enforce fail/null-fingerprint accept eligibility independently; lead notified. |
