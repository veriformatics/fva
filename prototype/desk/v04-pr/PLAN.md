# PR review desk

Palette: paper #ffffff; workspace #f3f2f8; rule #d1cde0; ink #232137; muted #59556c; merge violet #56358d. Violet header = sole bold element; text + explicit labels encode states without color dependence.

Type: system sans 14/16/22/36 px (metadata/body/claim/page); system mono 13 px for actual Lean + source paths. Prose ≲72ch; source lines wrap without losing their gutter numbers.

```
+ FVA / Pull request review ─────────── [Submit review] +
| Review [spec title]                                   |
| Proof check: PASS / Recorded review: ...              |
+ Claim files      + C1 .../Spec.lean                   +
| proof details    |   12  @[fva_claim] def ...         |
| ├ claim A        |   13  ∀ ...                        |
| ├ claim B        |       └ Review thread              |
| └ claim C        |          Explanation + examples   |
|                  |          Recorded decision + note |
|                  |          [Accept] [Reject]         |
|                  |          [note for receipt...]     |
|                  |   14  ...                          |
+──────────────────+───────────────────────────────────+
```

Premise check: dashboard-card grid → one continuous file with real numbered hunks; fabricated additions/deletions → verified snapshot lines, no before-version claim; detached claim cards → nested threads next to the declaration; global approval → submission of explicit local drafts only; reusable sidebar stats → file navigator + proof checks. Mobile flows header, proof, file, then exports; threads align with source gutter. Browser-native disclosure for evidence; no animation.
