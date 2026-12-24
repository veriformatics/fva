# FVA — Formally Verify Anything (preview)

FVA checks formal proofs about the software that you actually ship. It reads the compiled WebAssembly file, not a model of the source code. A person reads a short specification. Independent proof checkers verify the rest.

This is a preview release. Commands and file formats can change.

## Install

```sh
uv tool install --prerelease allow fva
fva help
```

The package contains the `fva` program for Linux on x86_64 and the Lean sources that a project needs. `fva` unpacks them into `~/.local/share/fva` when it first runs. Set `FVA_HOME` to use another directory.

You also need these programs:

- `elan`, which installs Lean 4.35.0, to build proofs.
- `bwrap` (bubblewrap) 0.8 or later, for `fva trust`.
- `curl` and `bash`. The first `fva trust` downloads a pinned set of known false proofs. FVA uses them to test each proof checker.

## Verify a function

```sh
fva init myproof --lib MyProof --wasm f.wasm
cd myproof && lake exe cache get && lake build
# write each claim in MyProof/Spec.lean and its proof in MyProof/Proof.lean
fva trust . --spec-module MyProof.Spec --root-module MyProof
```

`fva trust` prints PASS or FAIL, the reasons for a FAIL, and the files that you must review.

AI agents can use FVA through the package `fva-mcp`. The full guide is in the [repository](https://github.com/veriformatics/fva).

## License

FVA is available under the Apache License 2.0. The program contains parts of Lean, Mathlib and other libraries. Their licenses are in `THIRD-PARTY-NOTICES`.
