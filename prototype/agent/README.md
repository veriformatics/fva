# fva-mcp — FVA for AI agents (preview)

<!-- mcp-name: io.github.veriformatics/fva -->

This MCP server lets an AI agent use FVA (Formally Verify Anything). The agent compiles a function to WebAssembly, writes short claims about it, tests the claims on the real program, proves them in Lean, and gets a PASS or FAIL from independent proof checkers.

This is a preview release for Linux on x86_64. Tools and results can change.

## Install

Claude Code:

```sh
claude mcp add fva -- uvx --prerelease allow fva-mcp --root ~/my-projects
```

Codex:

```sh
codex mcp add fva -- uvx --prerelease allow fva-mcp --root ~/my-projects
```

The server reads and writes files only below the directories that you give with `--root`. You can give more than one. Without `--root`, it uses the directory in which it starts. The tools also build Lean projects in these directories, and a build runs code from the project, so list only projects that you trust.

Ask the agent to run `fva_doctor` first. It names each missing program and says how to install it. You need `elan`, `bwrap` 0.8 or later, `wasmtime` and `wasm-tools`; to compile C you also need `clang` with the `wasm32` target.

## What the result means

Only the verdict of `fva_trust` counts. A PASS means that the claims are proven for the exact `.wasm` file. It does not mean that the claims say what you need: read them before you rely on them.
