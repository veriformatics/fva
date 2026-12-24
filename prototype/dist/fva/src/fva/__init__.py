"""`fva` from a wheel (PREVIEW): the prebuilt checker beside the FVA package it was built from.

`fva` finds its sources, pins + canaries relative to its own path (`<root>/.lake/build/bin/fva`),
and `fva trust` needs the canaries below that root. A wheel's directory can be read-only or
short-lived (`uvx`) => the root is unpacked once per build into the user's data directory.
"""
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

PACKED = Path(__file__).with_name("_root")


def root() -> Path:
    """The unpacked FVA package of this wheel."""
    base = os.environ.get("FVA_HOME") or Path(os.environ.get("XDG_DATA_HOME") or Path.home() / ".local/share") / "fva"
    dst = Path(base) / (PACKED / "BUILD").read_text().strip()
    if not dst.exists():
        dst.parent.mkdir(parents=True, exist_ok=True)
        tmp = Path(tempfile.mkdtemp(prefix=".unpack-", dir=dst.parent))
        try:
            shutil.copytree(PACKED, tmp / "root")
            (tmp / "root/.lake/build/bin/fva").chmod(0o755)
            try:
                os.rename(tmp / "root", dst)  # atomic: a parallel first run sees all or nothing
            except OSError:
                if not dst.exists():
                    raise
        finally:
            shutil.rmtree(tmp, ignore_errors=True)
    return dst


def binary() -> Path:
    return root() / ".lake/build/bin/fva"


def ensure_canaries() -> int:
    """Known-false proofs every kernel must refuse (sha256-pinned); fetched once."""
    return subprocess.run(["bash", str(root() / "scripts/fetch-canaries")], stdout=sys.stderr).returncode


def main():
    args = sys.argv[1:]
    r = root()
    # wasmtime + wasm-tools, once `<root>/scripts/fetch-tools` has placed them
    os.environ["PATH"] = f"{os.environ.get('PATH', '')}:{r / '.tools/bin'}"
    if args[:1] in (["trust"], ["explain"]) and not {"-h", "--help"} & set(args) and ensure_canaries() != 0:
        print("fva: could not fetch the known-false test proofs; fva trust cannot pass without them", file=sys.stderr)
        sys.exit(2)
    b = str(binary())
    os.execv(b, [b, *args])
