---
paths:
  - "FVATest/Subjects/JavaReverse/**"
  - ".github/workflows/j2wasm.yml"
---

# Java subject (D51, `docs/contracts/U31-gc.md` I6)

- `r1.wasm` = `build`'s output alone: J2Wasm (J2CL `3472ba92`, Bazel 8.3.1) of `Integer.reverse` behind `u30/R1.java`, offline from closure v5 (`SHA256SUMS` b96207fe…: every file + `SYMLINKS.tsv`; no file outside the pins). Published: fva-artifacts `subject-builds-v3` (`r1.wasm`, placed by `scripts/fetch-subjects`, sha256-pinned in `bench/subjects/manifest.json`) + `j2wasm-closure-v5` (the closure without its GPL parts). Never committed (Decisions: Repository contents).
- The GPL parts (Zulu 21 + 25, Bazel's java_tools v16.0, checker-compat-qual 2.5.5) come from their publishers (Azul's CDN, GitHub, Maven Central), each sha256-pinned in `build` (user ruling: FVA republishes no GPL binary); `build` assembles `.cache/j2wasm/closure-v5`, then checks the whole tree. A new closure version moves three places together: `sums` + the archive pin in `build`, the manifest's `source`, `NOTICE-closure.txt`.
- Two vendor marker records name the freezing host, not the vendored bytes: the maven hub's `ENV:JAVA_HOME` and rules_python's `FILE:/usr/bin/chmod`; `build` rewrites them in its per-build copy, else Bazel refetches those repositories and fails offline (`download is disabled`). Any other host-naming record → rc 2. The work tree lies outside `/tmp` (the sandbox mounts its own tmp there).
- Gate placement: `.github/workflows/j2wasm.yml` (weekly, `ci/j2wasm-*`, dispatch at each phase close) runs `build` (≈ 12–15 min) and compares with the published bytes; per commit, `fetch-subjects` checks the published bytes' pin alone. Seen firing (planted, restored): `R1.java` edited after the pin check → emitted sha256 `f984f61f…` ≠ `414c14fe…`, rc 1.
- `Neg/Ident.lean` (`ident_neg`: `reverse 1 = 1` along `r1`'s proof path) must fail at the kernel (`scripts/test-subjects` `negerr`: `(kernel) declaration type mismatch, 'Subjects.JavaReverse.Neg.ident_neg.`); `Proof.lean` = its building control.
