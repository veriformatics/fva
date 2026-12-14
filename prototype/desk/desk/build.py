"""desk-build: every variant v*/render.py × every fixture → out/<variant>/<case>.html + out/index.html.
desk-shots [CASE…]: webcap each variant's pages at 1280 + 390 px → out/shots/ + out/contact-<case>.png.

A variant = a directory v<NN>-<slug>/ with render.py defining render(bundle: dict) -> str (one
self-contained HTML page: inline CSS + JS, no network). Python stdlib only.
"""
import html
import importlib.util
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FIX = ROOT.parent / "review/fixtures"
OUT = ROOT / "out"


def variants():
    return sorted(p for p in ROOT.glob("v[0-9][0-9]-*") if (p / "render.py").exists())


def load(v: Path):
    spec = importlib.util.spec_from_file_location(f"variant_{v.name.replace('-', '_')}", v / "render.py")
    m = importlib.util.module_from_spec(spec)
    sys.path.insert(0, str(v))
    try:
        spec.loader.exec_module(m)
    finally:
        sys.path.remove(str(v))
    return m


def main():
    cases = sorted(FIX.glob("*.json"))
    rows, failed = [], 0
    for v in variants():
        (OUT / v.name).mkdir(parents=True, exist_ok=True)
        links = []
        try:
            m = load(v)
        except Exception as e:
            print(f"{v.name}: import failed: {e}", file=sys.stderr)
            failed += 1
            continue
        premise = (m.__doc__ or "").strip().splitlines()[0] if m.__doc__ else ""
        for c in cases:
            try:
                page = m.render(json.loads(c.read_text()))
                (OUT / v.name / f"{c.stem}.html").write_text(page)
                links.append(f'<a href="{v.name}/{c.stem}.html">{c.stem}</a>')
            except Exception as e:
                print(f"{v.name} × {c.stem}: {type(e).__name__}: {e}", file=sys.stderr)
                links.append(f"<s>{c.stem}</s>")
                failed += 1
        rows.append(f"<tr><th>{v.name}</th><td>{html.escape(premise)}</td><td>{' · '.join(links)}</td></tr>")
    (OUT / "index.html").write_text(
        "<!doctype html><meta charset=utf-8><title>FVA review desk variants</title>"
        "<style>body{font:15px/1.5 system-ui;margin:2rem;max-width:80rem}td,th{padding:.4rem .6rem;"
        "border-bottom:1px solid #ccc;text-align:left;vertical-align:top}</style>"
        "<h1>Review desk variants (prototype)</h1><table>" + "".join(rows) + "</table>")
    print(f"{OUT / 'index.html'}: {len(rows)} variants × {len(cases)} cases, {failed} failures")
    sys.exit(1 if failed else 0)


def shots():
    cases = sys.argv[1:] or ["toy-unreviewed"]
    sd = OUT / "shots"
    sd.mkdir(parents=True, exist_ok=True)
    bad = 0
    for c in cases:
        tiles = []
        for v in variants():
            page = OUT / v.name / f"{c}.html"
            if not page.exists():
                print(f"{page}: missing (run desk-build first)", file=sys.stderr)
                bad += 1
                continue
            for w in (1280, 390):
                png = sd / f"{v.name}.{c}.{w}.png"
                r = subprocess.run(["webcap", page.as_uri(), "--png", str(png), "--width", str(w),
                                    "--height", "900", "--wait", "300"], check=False,
                                   capture_output=True)
                if r.returncode or not png.exists():
                    print(f"{png}: capture failed (webcap rc {r.returncode})", file=sys.stderr)
                    bad += 1
            tiles.append(sd / f"{v.name}.{c}.1280.png")
        sheet = OUT / f"contact-{c}.png"
        if not tiles or subprocess.run(["montage", "-label", "%t", *map(str, tiles), "-tile", "4x",
                                        "-geometry", "640x450+8+8", "-title", c, str(sheet)],
                                       check=False).returncode:
            print(f"{sheet}: not written", file=sys.stderr)
            bad += 1
            continue
        print(sheet)
    sys.exit(1 if bad else 0)
