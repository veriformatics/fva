---
paths:
  - "prototype/dist/**"
  - "prototype/agent/**"
  - ".github/workflows/preview.yml"
---

# Preview packages (user ruling: names claimed by working releases; `docs/name-claims.md`)

- One version in `prototype/dist/fva/pyproject.toml`, `prototype/agent/pyproject.toml` (the build stops when they differ), `prototype/agent/server.json`, `prototype/dist/npm/{package.json,fva-mcp.js}`, `prototype/dist/crate/{Cargo.toml,README.md,src/main.rs}` (URL + `SHA256` of the release archive: `@SHA256@` until that release exists); a published version number is spent for good, on every registry.
- `fva` finds its files from its own path (`<root>/.lake/build/bin/fva`) → the wheel carries that layout (`_root/`), and unpacks it once per build id into `${FVA_HOME:-~/.local/share/fva}`: `uvx` environments are short-lived, and `fva trust` needs its canaries below the root.
- The vendored file list = `FVA/Tool/Init.lean` `vendored`, read by `prototype/dist/build`; a wheel's `fva init` project lacks whatever that list lacks.
- Test = `prototype/dist/test-install DIST [--full]`; `preview.yml` runs it with `--full` on a machine that holds the wheels + Toy's inputs alone (`git push -f origin HEAD:ci/preview-<n>`, the branch deleted after). Publishing = `gh workflow run preview.yml -f publish=true` on `main`, never from a machine: PyPI trusted publishing, no token, one environment per project (`pypi` = `fva`, `pypi-mcp` = `fva-mcp`: PyPI refuses two pending projects with one configuration).
- Order: PyPI + the GitHub release → the MCP registry (it reads `mcp-name` in the PyPI README) → npm (its launcher starts the PyPI version; npm wants the user's security key at the login + at each publish → `npm login --auth-type=web`, `npm publish --access public --tag next` with a `--userconfig` in `$XDG_RUNTIME_DIR`, the user at the desktop, then `npm logout`) → crates.io (its launcher pins the release archive's sha256).
