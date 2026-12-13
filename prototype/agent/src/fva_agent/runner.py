"""How the prototype reaches `fva` (PROTOTYPE shortcut: IMPLEMENT puts these tools inside `fva`).

Light commands (help, lift, difftest, call) run a local `fva` binary: FVA_BIN, else
prototype/agent/.bin/fva (a copy of the proof host's build), else `fva` on PATH.
Heavy commands (build, trust) run where FVA_REMOTE says: unset = locally; `vflab` = through
`offload fvrun` from the fva checkout (the project must lie inside it; CLAUDE.local.md Runs).
"""
import os
import shlex
import shutil
import subprocess
from pathlib import Path

REPO = Path(__file__).resolve().parents[4]


def fva_bin() -> str | None:
    if env := os.environ.get("FVA_BIN"):
        return env
    local = REPO / "prototype/agent/.bin/fva"
    if local.exists():
        return str(local)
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


def heavy(shell_cmd: str, project: Path, timeout: int = 7200) -> dict:
    """Run `shell_cmd` in `project` (the repo's built fva = `$FVA`)."""
    remote = os.environ.get("FVA_REMOTE", "")
    if remote == "vflab":
        rel = project.resolve().relative_to(REPO)
        script = ("export PATH=$PWD/.tools/bin:$PATH; lake build fva >/dev/null || exit 2; "
                  f"FVA=$PWD/.lake/build/bin/fva; cd {shlex.quote(str(rel))} && {shell_cmd}")
        env = {**os.environ, "OFFLOAD_FVRUN_MEMORY": "55G",
               "OFFLOAD_FVRUN_TIMEOUT": str(timeout)}
        argv = ["offload", "fvrun", "--", "bash", "-c", script]
        try:
            p = subprocess.run(argv, cwd=REPO, capture_output=True, text=True,
                               timeout=timeout + 300, env=env)
            return {"rc": p.returncode, "stdout": p.stdout, "stderr": p.stderr,
                    "where": "vflab (offload fvrun)"}
        except subprocess.TimeoutExpired:
            return {"rc": 124, "stdout": "", "stderr": "timed out", "where": "vflab"}
    b = fva_bin() or "fva"
    r = run(["bash", "-c", f"FVA={shlex.quote(b)}; {shell_cmd}"], cwd=project, timeout=timeout)
    r["where"] = "local"
    return r
