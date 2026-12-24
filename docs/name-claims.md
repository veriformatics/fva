# Where FVA's names can be claimed

Checked 2026-12-24 (each registry's API, one known package per registry as the control; domains = the registry's RDAP). User ruling: FVA aims to be the definitive `fva` / FVA / Formally Verify Anything. Held already: GitHub organization `veriformatics`; `veriformatics.com`, `.org`, `.ai` (nameservers present; the site = `veriformatics.ai`).

Rule everywhere that matters: a name is claimed by a working release, never by an empty one. PyPI (PEP 541): invalid = "name squatting (package has no functionality or is empty)". npm: "It is against npm's Terms of Use to publish a package, register a username or an organization name simply for the purposes of reserving it for future use". crates.io lists as not allowed what "exists only to reserve a name for a prolonged period of time". GitHub: "account names may not be reserved or inactively held for future use".

| Place | Names | State | What claims it |
|---|---|---|---|
| PyPI | `fva`, `fva-mcp` | **ours**: 0.1.0a1, account `veriformatics`, published by `preview.yml` | done; `formally-verify-anything` is free |
| crates.io | `fva` | **ours**: 0.1.0-alpha.1, account `veriformatics-dev` | done; `fva-mcp` is free |
| npm | `fva-mcp`, scope `@veriformatics` | free; the package is ready (`prototype/dist/npm`), account `veriformatics-dev`; npm refuses a publish without two-factor login (E403). `fva` = an unrelated data validator (no transfer: only a trademark dispute) | the account's two-factor login, then `npm publish --tag next`; the scope = a free organization `veriformatics`, once a package goes under it |
| MCP registry | `io.github.veriformatics/fva` | `preview.yml`'s `registry` job publishes `prototype/agent/server.json` | that job green |
| Claude Code plugin | marketplace `veriformatics/fva` | ours by the repository path | a marketplace manifest in the repository (D158) |
| Reservoir (Lean packages) | `@veriformatics/fva` | ours by the repository path, not listed | indexed by itself at 2 stars (1 today); license + root manifest are in place |
| Homebrew | `fva` | free | own tap now (`veriformatics/tap/fva`); the main list has admission rules (unread) |
| AUR | `fva`, `fva-bin` | free | a package that installs a release binary |
| conda-forge, Bioconda | `fva` | free | a recipe over a release; poor fit for the name (below) |
| Docker Hub | `veriformatics` (lookup finds none; `fva` impossible: 4 characters at least) | free by lookup | an image; `ghcr.io/veriformatics/fva` = ours already |
| GitHub | `formally-verify-anything` (organization) | free; `fva` = a user since 2012 | active use only |
| Hugging Face | `veriformatics`, `formally-verify-anything` | free; `fva` = a user | a dataset or Space |
| VS Code (Open VSX) | `veriformatics` | free | an extension |
| Domains | `formallyverifyanything.com`, `.org`, `.dev`, `.ai`; `fva.dev`, `fva.sh`, `fva.tools` | unregistered | a purchase, renewed yearly |
| Domains, taken | `fva.com`, `.org` (Fife Voluntary Action), `.net`, `.io`, `.app`; `fva.ai` (for sale by offer) | taken | - |
| RubyGems, NuGet, Hex, Hackage, opam, Snap | `fva` | free | no user of FVA installs from there: leave |

Unchecked: VS Code Marketplace, MCP directories (Smithery, Glama, PulseMCP, mcp.so), social accounts, trademark registers. Debian's lookup gave no usable answer.

Limits of the aim: "FVA" also = flux variability analysis, an established method in metabolic modeling, in the very field Veriformatics serves (e.g. CNApy's description names it): in bioinformatics text, write "Formally Verify Anything (FVA)" in full. The full name is the distinctive one. Only a trademark stops another project from using a name; that needs a lawyer.
