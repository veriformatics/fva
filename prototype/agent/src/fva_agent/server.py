"""`fva-mcp`: fva's workflow as MCP tools (stdio). PROTOTYPE (D6): wraps the fva CLI.

Tools return JSON objects: rc + the command's parsed or raw output. A project path is a Lake
project directory below one of the server's roots (`--root DIR`, repeatable; else the checkout or the
start directory); file tools stay inside it (path checks below = the prototype's only guard).
"""
import argparse
import json
import os
import re
import shlex
from pathlib import Path

from mcp.server.fastmcp import FastMCP

from . import doctor as doc
from .runner import CHECKOUT, DATA, REPO, heavy, light, run, wheel

ROOTS = [CHECKOUT or Path.cwd()]

mcp = FastMCP("fva", instructions=(
    "FVA proves properties of a compiled WebAssembly artifact in Lean. Start with fva_doctor. "
    "Read the resource fva://guide before writing claims. Workflow: fva_compile_c (or your own "
    "build) → fva_init → write <Lib>/Spec.lean claims (project_write) → "
    "fva_test_claims → write <Lib>/Proof.lean → fva_build → fva_trust. Only fva_trust's verdict counts; report it with its review surface."))


def project_path(project: str) -> Path:
    p = Path(project).expanduser()
    # a relative path = below the first root that holds it, else (a new project) the first root
    p = p if p.is_absolute() else next((r / p for r in ROOTS if (r / p).exists()), ROOTS[0] / p)
    p = p.resolve()
    if not any(p == r or r in p.parents for r in ROOTS):
        raise ValueError(f"{p} lies outside the server's roots: {', '.join(map(str, ROOTS))}")
    return p


def inside(project: str, rel: str) -> Path:
    root = project_path(project)
    f = (root / rel).resolve()
    if root != f and root not in f.parents:
        raise ValueError(f"{rel} lies outside the project {root}")
    if ".lake" in f.relative_to(root).parts:
        raise ValueError("files under .lake are build state: never edit them")
    return f


@mcp.tool()
def fva_doctor(project: str = ".") -> dict:
    """Check every prerequisite (fva binary, Lean at the project's pin, bwrap sandbox, wasmtime,
    pinned kernels + canaries, codex login for explain). ok=false lists the failing checks; each
    check carries a fix. Run this first; no model call, no build."""
    if os.environ.get("FVA_REMOTE"):
        # builds + trust run on the build host: its toolchain, sandbox + kernels are what count
        rel = project_path(project).relative_to(REPO)
        code = ("import json,sys; sys.path.insert(0, sys.argv[1]); from fva_agent.doctor import doctor; "
                "from pathlib import Path; print(json.dumps(doctor(Path('.').resolve())))")
        r = heavy(f'FVA_BIN="$FVA" python3 -c {shlex.quote(code)} "$OLDPWD/prototype/agent/src"',
                  project_path(project), timeout=600)
        try:
            out = json.loads(r["stdout"].strip().splitlines()[-1])
        except (ValueError, IndexError):
            return {"ok": False, "where": r.get("where"), "error": (r["stdout"] + r["stderr"])[-2000:]}
        local = doc.doctor(project_path(project))
        out["where"] = f"build host: {r.get('where')}; project {rel}"
        out["mcpHost"] = [c for c in local["checks"] if c["id"] in ("fva", "wasmtime", "wasm-tools")]
        return out
    return doc.doctor(project_path(project))


@mcp.tool()
def fva_help(command: str = "") -> str:
    """fva's command list, or one command's arguments."""
    r = light([command, "--help"] if command else ["help"])
    return r["stdout"] + r["stderr"]


@mcp.tool()
def fva_compile_c(project: str, source: str, out: str, exports: list[str], opt: str = "-O2") -> dict:
    """Compile a C file of the project to a freestanding wasm32 module exporting `exports`
    (clang --target=wasm32 -nostdlib). The compiler is untrusted: FVA verifies the .wasm."""
    src, dst = inside(project, source), inside(project, out)
    argv = ["clang", "--target=wasm32", opt, "-nostdlib", "-Wl,--no-entry"]
    argv += [f"-Wl,--export={e}" for e in exports] + ["-o", str(dst), str(src)]
    return run(argv, cwd=project_path(project))


@mcp.tool()
def fva_init(project: str, lib: str, wasm: str) -> dict:
    """Create an FVA project at `project` for library `lib` around `wasm` (vendored FVA,
    <lib>/Lifted.lean, <lib>/Spec.lean + <lib>/Proof.lean skeletons)."""
    return light(["init", str(project_path(project)), "--lib", lib, "--wasm", wasm])


@mcp.tool()
def fva_lift(project: str, wasm: str, ns: str, out: str) -> dict:
    """Lift `wasm` (relative to the project root) to `out` = the bytes as one numeral + the
    decoded module + decode_eq (kernel-checked at build). Never edit the generated file."""
    inside(project, out)
    r = light(["lift", wasm, out, "--ns", ns], cwd=project_path(project))
    if r["rc"] == 0:
        text = inside(project, out).read_text()
        r["lines"] = text.count("\n")
        r["has_decode_eq"] = "decode_eq" in text
    return r


@mcp.tool()
def fva_difftest(project: str, wasm: list[str], cases: int = 20) -> dict:
    """Compare FVA's semantics (Lean-predicted results) with wasmtime on every export of each
    module: evidence for FVA's specs, not a proof."""
    return light(["difftest", *wasm, "--cases", str(cases)], cwd=project_path(project))


@mcp.tool()
def fva_call(project: str, lifted: str, export: str, args: list[str], spec: str, proof: str) -> dict:
    """Run one call (args like i32:5) on the verified machine and write its claim (spec file) +
    proof: the way to pin a defect found on the artifact."""
    return light(["call", lifted, export, *args, "--spec", spec, "--proof", proof],
                 cwd=project_path(project))


@mcp.tool()
def project_read(project: str, path: str) -> str:
    """Read a file of the project."""
    return inside(project, path).read_text()


@mcp.tool()
def project_write(project: str, path: str, content: str) -> dict:
    """Write a file of the project (Spec.lean, Proof.lean, requirements.md, C sources). Lifted
    modules are generated: write them with fva_lift."""
    f = inside(project, path)
    if f.name == "Lifted.lean":
        raise ValueError("Lifted.lean is generated by fva_lift")
    if f.suffix == ".wasm":
        raise ValueError("a .wasm file is the verified artifact: build it with fva_compile_c or the project's build")
    f.parent.mkdir(parents=True, exist_ok=True)
    f.write_text(content)
    return {"written": str(f.relative_to(project_path(project))), "bytes": len(content.encode())}


@mcp.tool()
def project_list(project: str) -> list[str]:
    """List the project's source files (no .lake)."""
    root = project_path(project)
    return sorted(str(p.relative_to(root)) for p in root.rglob("*")
                  if p.is_file() and ".lake" not in p.parts and ".git" not in p.parts)


@mcp.tool()
def fva_build(project: str, target: str = "") -> dict:
    """lake build (all, or one module). Success proves nothing on its own (sorry, axioms):
    only fva_trust decides. Errors come back as Lean messages."""
    # a fresh project fetches Mathlib's oleans first (never a Mathlib rebuild)
    cmd = "[ -d .lake/packages/mathlib/.lake/build ] || lake exe cache get >/dev/null 2>&1; "
    r = heavy(cmd + (f"lake build {shlex.quote(target)}" if target else "lake build"), project_path(project))
    r["stdout"] = r["stdout"][-12000:]
    return r


@mcp.tool()
def fva_test_claims(project: str, spec_module: str, wasm: str, cases: int = 200, planted: int = 0) -> dict:
    """Test the built spec's claims before you prove them. (1) Runs the .wasm on generated inputs and
    returns the smallest one that breaks a claim. (2) Flags a claim that holds for every artifact
    or mentions none (it says nothing) and reviewed text that redefines library notation (`<` on BitVec). (3) planted=N:
    makes N one-instruction changes to the .wasm and lists each change of behavior that no claim
    notices, with the input that shows it: a possible gap, or freedom the spec gives on purpose. Testing, never proof: rc 0 = nothing found, 1 = a finding,
    2 = could not run. Claim shapes it cannot run are NOT TESTABLE, with the reason."""
    inside(project, wasm)
    if not re.fullmatch(r"[\w.]+", spec_module):
        raise ValueError("spec_module must be a Lean module name")
    # a remote run starts in the checkout's copy (heavy: cd from it), a local one uses this checkout
    tester = '"$OLDPWD"/prototype/agent' if os.environ.get("FVA_REMOTE") else shlex.quote(str(DATA))
    cmd = (f"lake build {spec_module} >&2 && python3 {tester}/test_claims.py --json "
           f"--spec-module {spec_module} --wasm {shlex.quote(wasm)} --cases {int(cases)} --planted {int(planted)}")
    r = heavy(cmd, project_path(project))
    try:
        r["report"] = json.loads(next(l for l in reversed(r["stdout"].splitlines()) if l.startswith("{")))
        r["stdout"] = ""
        if "error" not in r["report"]:
            r["stderr"] = ""
    except (StopIteration, ValueError):
        r["stdout"] = r["stdout"][-8000:]
    return r


@mcp.tool()
def fva_trust(project: str, spec_module: str, root_module: str = "", paranoid: bool = False) -> dict:
    """The verdict: rebuilds + collects the claims, checks axioms, links, witnesses, replays every
    proof in independent kernels + runs the canaries. verdict pass|fail; issues carry [tags]
    (unproven, axiom, unwitnessed, link, syntax, replay, …). rc 2 = no verdict (infrastructure)."""
    if wheel is not None and wheel.ensure_canaries() != 0:
        return {"rc": 2, "stderr": "could not fetch the known-false test proofs (network?): no verdict"}
    cmd = f'"$FVA" trust . --spec-module {shlex.quote(spec_module)} --json'
    if root_module:
        cmd += f" --root-module {shlex.quote(root_module)}"
    if paranoid:
        cmd += " --paranoid"
    r = heavy(cmd, project_path(project))
    try:
        r["report"] = json.loads(r["stdout"][r["stdout"].index("{"):])
        r["stdout"] = ""
    except ValueError:
        r["stdout"] = r["stdout"][-8000:]
    return r


@mcp.tool()
def fva_explain_saved(project: str, spec_dir: str) -> dict:
    """The saved plain-English review (fva-explain.json beside the spec module): per claim the
    explanation + computed examples, per requirement its verdict. No model call; `fva explain`
    itself (needs codex) regenerates it."""
    f = inside(project, str(Path(spec_dir) / "fva-explain.json"))
    if not f.exists():
        return {"saved": False, "hint": "run fva explain (signed-in codex) to create it"}
    j = json.loads(f.read_text())
    return {"saved": True, "generated": j.get("generated"),
            "requirements": [{k: r.get(k) for k in ("id", "verdict", "claims", "reason")}
                             for r in j.get("requirements", [])],
            "claims": [{k: c.get(k) for k in ("name", "summary", "verdict", "serves")}
                       for c in j.get("claims", [])]}


@mcp.resource("fva://guide")
def guide() -> str:
    """FVA's agent guide (AGENT.md): claim forms, proof recipes, the trust tags."""
    return (REPO / "AGENT.md").read_text()


@mcp.prompt()
def verify_c_function(source: str, requirement: str) -> str:
    """Verify one C function of a fresh project end to end."""
    return (f"Verify {source} against this requirement: {requirement}\n"
            "Steps: fva_doctor; fva_compile_c; fva_init; read fva://guide; write the claim in "
            "<Lib>/Spec.lean with its docstring = the requirement; attack it (edge cases, premises); fva_test_claims (planted=40); "
            "prove it in <Lib>/Proof.lean with a witness; fva_build until clean; fva_trust. "
            "Report the verdict, the review surface + any requirement the artifact breaks.")


def main():
    ap = argparse.ArgumentParser(prog="fva-mcp", description="FVA's MCP server (stdio)")
    ap.add_argument("--root", action="append", type=Path, metavar="DIR",
                    help="a directory whose projects the tools may read, write + build (repeatable)")
    given = ap.parse_args().root
    if given:
        ROOTS[:] = [r.expanduser().resolve() for r in given]
        if missing := [str(r) for r in ROOTS if not r.is_dir()]:
            ap.error(f"no such directory: {', '.join(missing)}")
    mcp.run()
