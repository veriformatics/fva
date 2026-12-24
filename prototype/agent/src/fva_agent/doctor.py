"""`fva-doctor [--json] [--project DIR]`: every prerequisite of the fva workflow with its status.

PROTOTYPE stand-in for `fva doctor --json` (D6). No model call, no build, no network.
rc 0 = every required check ok; 1 = a required check failed; warnings never fail.
"""
import argparse
import hashlib
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

from .runner import CHECKOUT, REPO, fva_bin


def sh(argv, timeout=20):
    try:
        p = subprocess.run(argv, capture_output=True, text=True, timeout=timeout)
        return p.returncode, (p.stdout + p.stderr).strip()
    except (FileNotFoundError, PermissionError) as e:
        return 127, str(e)
    except subprocess.TimeoutExpired:
        return 124, "timed out"


def check(id, needed_for, required=True):
    def wrap(f):
        f.meta = {"id": id, "neededFor": needed_for, "required": required}
        return f
    return wrap


def sha256(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def pinned_version(project: Path) -> str | None:
    f = project / "lean-toolchain"
    if not f.exists():
        return None
    return f.read_text().strip().split(":")[-1].lstrip("v")


@check("fva", ["every command"])
def c_fva(ctx):
    b = fva_bin()
    if not b:
        return "missing", "no fva binary on PATH (or FVA_BIN)", "build it: lake build fva"
    rc, out = sh([b, "help"])
    if rc != 0:
        return "broken", f"{b} help → rc {rc}: {out[:200]}", "rebuild fva"
    return "ok", b, None


@check("lean", ["build", "trust", "explain"])
def c_lean(ctx):
    want = pinned_version(ctx["project"])
    lean = shutil.which("lean")
    if not lean:
        return "missing", "no lean on PATH", "install elan (it reads lean-toolchain)"
    rc, out = sh(["lean", "--version"])
    m = re.search(r"version (\S+?)[,\s]", out + " ")
    got = m.group(1) if m else out
    ctx["sysroot"] = sh(["lean", "--print-prefix"])[1]
    if want and got != want:
        elan = " (elan absent: the system lean ignores lean-toolchain)" if not shutil.which("elan") else ""
        return ("mismatch", f"lean {got} at {lean}; the project pins {want}{elan}",
                f"put Lean {want} first on PATH (elan, or the official release tarball); "
                "a build with another version rewrites .lake/packages")
    return "ok", f"lean {got} ({lean})", None


@check("lake", ["build", "trust"])
def c_lake(ctx):
    rc, out = sh(["lake", "--version"])
    return ("ok", out.splitlines()[0], None) if rc == 0 else ("missing", out[:200], "comes with Lean")


@check("bwrap", ["trust", "explain"])
def c_bwrap(ctx):
    if not shutil.which("bwrap"):
        return ("missing", "bwrap not on PATH: fva trust runs project code + kernels in bwrap",
                "install bubblewrap ≥ 0.8 (or pass --no-sandbox, which runs project code unconfined)")
    rc, out = sh(["bwrap", "--version"])
    v = out.split()[-1] if out else "?"
    rc, out = sh(["bwrap", "--unshare-all", "--unshare-user", "--disable-userns",
                  "--ro-bind", "/", "/", "true"])
    if rc != 0:
        return ("degraded", f"bwrap {v}: --disable-userns sandbox fails ({out[:160]}); fva trust "
                "falls back to its nested mode (noted on stderr)",
                "bwrap ≥ 0.8 with unprivileged user namespaces enabled")
    return "ok", f"bwrap {v}, user namespace + --disable-userns work", None


@check("wasmtime", ["difftest", "explain examples", "run comparisons"])
def c_wasmtime(ctx):
    rc, out = sh(["wasmtime", "--version"])
    return ("ok", out, None) if rc == 0 else ("missing", out[:200], f"bash {REPO}/scripts/fetch-tools")


@check("wasm-tools", ["spec suite", "profile classifier"], required=False)
def c_wasmtools(ctx):
    rc, out = sh(["wasm-tools", "--version"])
    return ("ok", out, None) if rc == 0 else ("missing", out[:200], f"bash {REPO}/scripts/fetch-tools")


@check("kernels", ["trust"])
def c_kernels(ctx):
    sysroot = Path(ctx.get("sysroot") or "")
    pins = REPO / "trust/kernel-pins.tsv"
    if not pins.exists():
        return "unknown", "trust/kernel-pins.tsv not found", None
    head = pins.read_text().splitlines()[0]
    rows = [l.split("\t") for l in pins.read_text().splitlines()
            if l and not l.startswith("#") and l.startswith("x86_64")]
    bad, missing, ok = [], [], set()
    for _, kernel, rel, digest in rows:
        f = sysroot / rel
        if not f.exists():
            missing.append(f"{kernel}:{rel}")
        elif sha256(f) != digest:
            bad.append(f"{kernel}:{rel}")
        else:
            ok.add(kernel)
    kernels = sorted({r[1] for r in rows})
    if missing or bad:
        return ("mismatch", f"sysroot {sysroot}: {len(missing)} missing, {len(bad)} off their pin "
                f"({', '.join((bad + missing)[:4])}…); pins = {head.lstrip('# ')}",
                "fva trust stops (rc 2, infrastructure) before any kernel runs: use the pinned Lean release")
    return "ok", f"{len(kernels)} kernels at their pins: {', '.join(kernels)}", None


@check("canaries", ["trust"])
def c_canaries(ctx):
    set_tsv = REPO / "trust/canaries/set.tsv"
    root = REPO / ".cache/canaries"
    names = [l.split("\t")[0] for l in set_tsv.read_text().splitlines() if l and not l.startswith("#")]
    have = [n for n in names if (root / n).exists() or any(root.glob(n + "*"))]
    if len(have) < len(names):
        return ("missing", f"{len(have)}/{len(names)} pinned canaries under {root}",
                f"bash {REPO}/scripts/fetch-canaries (a missing canary = [checker] FAIL)")
    return "ok", f"{len(names)} pinned canaries present", None


@check("codex", ["explain"], required=False)
def c_codex(ctx):
    if not shutil.which("codex"):
        return "missing", "codex not on PATH", "install codex-cli, then codex login"
    rc, out = sh(["codex", "login", "status"])
    if rc != 0 or "Logged in" not in out:
        return "signed-out", out[:200], "codex login (fva explain needs it; nothing else does)"
    return "ok", out.splitlines()[0], None


@check("mathlib-cache", ["build"], required=False)
def c_mathlib(ctx):
    p = ctx["project"] / ".lake/packages/mathlib/.lake/build/lib"
    if not p.exists():
        return "missing", f"{p} absent", "lake exe cache get (oleans from the cache, never a rebuild)"
    return "ok", str(p), None


CHECKS = [c_fva, c_lean, c_lake, c_bwrap, c_wasmtime, c_wasmtools, c_kernels, c_canaries,
          c_codex, c_mathlib]


def doctor(project: Path) -> dict:
    ctx = {"project": project}
    out = []
    for c in CHECKS:
        try:
            status, detail, fix = c(ctx)
        except Exception as e:  # a crashing check = an unknown status, never a crash of doctor
            status, detail, fix = "unknown", f"{type(e).__name__}: {e}", None
        out.append({**c.meta, "status": status, "detail": detail, "fix": fix})
    failed = [c["id"] for c in out if c["required"] and c["status"] not in ("ok", "degraded")]
    return {"ok": not failed, "failed": failed, "project": str(project), "checks": out}


def main():
    ap = argparse.ArgumentParser(prog="fva-doctor", description=__doc__.splitlines()[0])
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--project", default=str(CHECKOUT or Path.cwd()), help="the Lake project (default: the fva checkout, else here)")
    a = ap.parse_args()
    r = doctor(Path(a.project).resolve())
    if a.json:
        print(json.dumps(r, indent=2, ensure_ascii=False))
    else:
        mark = {"ok": "ok  "}
        for c in r["checks"]:
            tag = mark.get(c["status"], c["status"].upper() if c["required"] else c["status"])
            print(f"{tag:<11} {c['id']:<14} {c['detail']}")
            if c["status"] != "ok" and c["fix"]:
                print(f"{'':<26}fix: {c['fix']}")
        print("\nfva doctor: " + ("ready" if r["ok"] else "not ready: " + ", ".join(r["failed"])))
    sys.exit(0 if r["ok"] else 1)
