# Requirements register

- Ink #232a3b (text), Graphite #4c576c (secondary), Paper #ffffff (claim), Ledger #eef1f7 (requirement), Iris #393176 (alignment rail + focus), Rust #892c32 (exceptions).
- System sans only: 36 px register title, 23 px claim heads, 16 px body, 13 px labels. Spec excerpts retain fixed-width syntax. Text ≤ 75ch.

```
audit register / project      Snapshot state [proof evidence]
[ requirements | claims mapped | gaps | claims outside ]
What it should do  | Explain's assessment | What we proved
R#  requirement    | Matches + reason     | claim / proof / saved review
                   |                       | statement + evidence [expand]
                   |                       | new Accept / Reject / note
R#  requirement    | Missing              | No claim in this snapshot
Claims outside the requirements           | claim / review controls
[Snapshot pending] [Draft decisions] [Export receipt]
```

- Requirement order, not claim names, sets reading order. One uninterrupted iris column ties the evidence pairs together; no floating cards. Gaps get named in both directions. Assessments are advisory and never preselect a control.
- At 390 px each row reads as requirement → assessment → linked claim. The mobile rail becomes a full-width horizontal strip in each row. One editor per claim; later rows reference its first occurrence.
- Premise test: remove a generic hero, repeated status tiles, and an unstructured orphan list. The register opens instead with the gap counts and a matrix. A project without requirements explains why the right cell stands alone, rather than fabricating requirement links from docstrings.
