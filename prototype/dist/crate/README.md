# fva — FVA for Cargo users (preview)

FVA (Formally Verify Anything) checks formal proofs about the software that you actually ship. This crate installs the `fva` command.

```sh
cargo install fva --version 0.1.0-alpha.1
fva help
```

The checker is written in Lean, not in Rust. When `fva` first runs, it downloads the release archive for Linux on x86_64 from the [FVA repository](https://github.com/veriformatics/fva/releases), compares it with a SHA-256 digest that is built into this crate, and unpacks it into `~/.local/share/fva`. Set `FVA_HOME` to use another directory. It needs `curl`, `sha256sum`, `tar` and `bash`.
