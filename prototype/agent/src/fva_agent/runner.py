"""How the prototype reaches `fva` (PROTOTYPE shortcut: IMPLEMENT puts these tools inside `fva`).

Light commands (help, lift, difftest, call) run a local `fva` binary: FVA_BIN, else
prototype/agent/.bin/fva (a copy of the proof host's build), else the `fva` wheel's, else PATH.
Heavy commands (build, trust) run where FVA_REMOTE says: unset = locally; `vflab` = through
`offload fvrun` from the fva checkout (the project must lie inside it; CLAUDE.local.md Runs).
"""
import os
import shlex
import shutil
import subprocess
from pathlib import Path

try:
    import fva as wheel  # the published pair of packages; absent in a checkout
except ImportError:
    wheel = None

_up = Path(__file__).resolve().parents
CHECKOUT = _up[4] if len(_up) > 4 and (_up[4] / "FVA/Spec").is_dir() else None
if CHECKOUT is None and wheel is None:
    raise SystemExit("fva-mcp: neither an FVA checkout nor the fva package is present")
# FVA's own files: AGENT.md, trust/, scripts/, .cache/canaries
REPO = CHECKOUT or wheel.root()
DATA = CHECKOUT / "prototype/agent" if CHECKOUT else Path(__file__).with_name("_data")
if CHECKOUT is None:
    os.environ["PATH"] = f"{os.environ.get('PATH', '')}:{REPO / '.tools/bin'}"


def fva_bin() -> str | None:
    if env := os.environ.get("FVA_BIN"):
        return env
    local = REPO / "prototype/agent/.bin/fva"
    if local.exists():
        return str(local)
    if CHECKOUT is None:
        return str(wheel.binary())
    return shutil.which("fva")


def run(argv: list[str], cwd: Path | None = None, timeout: int = 600) -> dict:
    try:
        p = subprocess.run(argv, cwd=cwd, capture_output=True, text=True, timeout=timeout)
        return {"rc": p.returncode, "stdout": p.stdout, "stderr": p.stderr, "argv": argv}
    except FileNotFoundError as e:
        return {"rc": 127, "stdout": "", "stderr": str(e), "argv": argv}
    except subprocess.TimeoutExpired:
        return {"rc": 124, "stdout": "", "stderr": f"timed out after {timeout} s", "argv": argv}


def light(args: list[str], cwd: Path | None = None) -> dict:
    b = fva_bin()
    if b is None:
        return {"rc": 127, "stdout": "", "stderr": "no fva binary (set FVA_BIN; run fva-doctor)",
                "argv": ["fva", *args]}
    return run([b, *args], cwd=cwd)


def unignore(project: Path, rel: Path) -> list[str]:
    """fvrun syncs unignored files alone; the checkout's `*.wasm` rule would drop the verified
    artifact (`[link]` FAIL) ⇒ add each ignored project file outside `.lake` to the project's
    own .gitignore as an exception (e2e run 2's finding). The checkout itself is no such project: its
    ignore rules keep caches + fetched subjects off the proof host."""
    if project.resolve() == REPO:
        return []
    p = subprocess.run(["git", "ls-files", "-o", "-i", "--exclude-standard", "--", str(rel)],
                       cwd=REPO, capture_output=True, text=True)
    files = [f for f in p.stdout.splitlines()
             if ".lake" not in Path(f).parts and "__pycache__" not in Path(f).parts]
    if files:
        gi = project / ".gitignore"
        old = gi.read_text() if gi.exists() else ""
        lines = [f"!/{Path(f).relative_to(rel)}" for f in files]
        gi.write_text(old + ("" if old.endswith("\n") or not old else "\n")
                      + "# synced to the proof host (fva-mcp: a parent ignore rule dropped them)\n"
                      + "\n".join(lines) + "\n")
    return files


def heavy(shell_cmd: str, project: Path, timeout: int = 7200) -> dict:
    """Run `shell_cmd` in `project` (the repo's built fva = `$FVA`)."""
    remote = os.environ.get("FVA_REMOTE", "")
    if remote == "vflab":
        rel = project.resolve().relative_to(REPO)
        added = unignore(project, rel)
        script = ("export PATH=$PWD/.tools/bin:$PATH; lake build fva >/dev/null || exit 2; "
                  f"FVA=$PWD/.lake/build/bin/fva; cd {shlex.quote(str(rel))} && {shell_cmd}")
        env = {**os.environ, "OFFLOAD_FVRUN_MEMORY": "55G",
               "OFFLOAD_FVRUN_TIMEOUT": str(timeout)}
        argv = ["offload", "fvrun", "--", "bash", "-c", script]
        try:
            p = subprocess.run(argv, cwd=REPO, capture_output=True, text=True,
                               timeout=timeout + 300, env=env)
            r = {"rc": p.returncode, "stdout": p.stdout, "stderr": p.stderr,
                 "where": "vflab (offload fvrun)"}
            if added:
                r["unignored"] = added
            return r
        except subprocess.TimeoutExpired:
            return {"rc": 124, "stdout": "", "stderr": "timed out", "where": "vflab"}
    b = fva_bin() or "fva"
    r = run(["bash", "-c", f"FVA={shlex.quote(b)}; {shell_cmd}"], cwd=project, timeout=timeout)
    r["where"] = "local"
    return r
