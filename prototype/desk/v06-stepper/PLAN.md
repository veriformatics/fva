# Inspection carriage

Palette: bench #e8eaf5; paper #ffffff; ink #1d243e; rail #393385; graphite #536078; warning #962f46. Rail + position scale = one bold element. Type: system sans 14 / 16 / 21 / 38; monospace only for actual Lean. Prose ≤ 67ch.

```text
 Review desk                            Snapshot evidence ▸
 [subject]                         [state / trust / surface]
 ┌ numbered rail ┐  ┌ inspection carriage ─────────────────┐
 │ Claim 1       │  │ Claim 1 of N       [Previous] [Next] │
 │ Claim 2       │  │ name / proof / prior review         │
 │ Claim N       │  │ Reviewed sentence or explanation    │
 │ Receipt       │  │ ▸ examples  ▸ Lean statement         │
 └───────────────┘  │ decision + note                     │
                    └──────────────────────────────────────┘
```

- Model the file as an inspection carriage: rail indexes each statement, proof context follows the snapshot, the reviewer handles one claim at a time.
- Separate recorded approvals from this session's decisions; switching steps retains notes and decisions but never silently approves a claim.
- Replace generic wizard dots with named claim stops + readable decision state. Mobile rail becomes a compact step toolbar. Keep all claim evidence available inside its step, close bulky examples and Lean by default.
- Receipt stop summarizes new decisions, supports partial work, downloads the same JSON it exposes for copying.
