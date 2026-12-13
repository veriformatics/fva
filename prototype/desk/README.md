# Review desk variants (PROTOTYPE, D27)

Run: `uv run --project prototype/desk desk-build` → `prototype/desk/out/index.html`; screenshots + contact sheet: `uv run --project prototype/desk desk-shots toy-unreviewed cheat-…`.

Every variant `v<NN>-<slug>/render.py`: `render(bundle: dict) -> str`, module docstring line 1 = its premise. Input = `prototype/review/fixtures/*.json` (`SCHEMA.md` there). Each page:
- one self-contained HTML file: inline CSS + JS, no network, no external fonts; Python stdlib only
- shows the review state (FAIL / PROVEN, UNREVIEWED / VERIFIED) + why: trust verdict + issues, review surface lines, kernels; per claim: proof status, the plain-English explanation + examples where present, the catalog sentence or controlled-language sentence, the Lean statement on demand, the claim's review status
- per-claim Accept / Reject + note (Accept disabled for FAIL snapshots + claims without fingerprint); pending count; Export receipt (download + copyable JSON, schema in SCHEMA.md); nothing accepted by default; no "accept all"
- quality floor: responsive to 390 px, visible keyboard focus, prefers-reduced-motion honored, WCAG AA contrast, flat CSS specificity; text escaped (fixture strings are untrusted)
