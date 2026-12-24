"""`fva-mcp-demo`: an MCP client that starts fva-mcp over stdio and drives each tool once.

Transcript to stdout. Heavy tools (fva_build, fva_test_claims, fva_trust) run only with FVA_REMOTE set
(`vflab`: offload fvrun) or --heavy; otherwise they are listed as skipped.
"""
import argparse
import asyncio
import json
import os
import sys
import tempfile
from pathlib import Path

from mcp import ClientSession, StdioServerParameters
from mcp.client.stdio import stdio_client

from .runner import REPO


def show(title, value, limit=1800):
    text = value if isinstance(value, str) else json.dumps(value, indent=2, ensure_ascii=False)
    if len(text) > limit:
        text = text[:limit] + f"\n… ({len(text) - limit} more characters)"
    print(f"\n── {title}\n{text}")


async def call(s, name, **args):
    r = await s.call_tool(name, args)
    body = "\n".join(c.text for c in r.content if hasattr(c, "text"))
    try:
        body = json.loads(body)
    except ValueError:
        pass
    return ("ERROR " if r.isError else "") , body


async def demo(heavy: bool):
    params = StdioServerParameters(command=sys.executable, args=["-m", "fva_agent.server_main"],
                                   env={**os.environ})
    async with stdio_client(params) as (r, w), ClientSession(r, w) as s:
        init = await s.initialize()
        show("server", {"name": init.serverInfo.name, "instructions": init.instructions})
        tools = await s.list_tools()
        show("tools", [f"{t.name}: {t.description.splitlines()[0]}" for t in tools.tools])
        res = await s.list_resources()
        show("resources", [str(x.uri) for x in res.resources])
        for name, args in [
            ("fva_doctor", {"project": "."}),
            ("fva_help", {}),
        ]:
            err, body = await call(s, name, **args)
            if name == "fva_doctor":
                body = {"ok": body["ok"], "failed": body["failed"],
                        "checks": [f"{c['status']:<10} {c['id']}: {c['detail'][:110]}" for c in body["checks"]]}
            show(f"{err}{name} {args}", body)
        tmp = Path(tempfile.mkdtemp(prefix="fva-mcp-demo-", dir=REPO / "prototype/agent"))
        rel = tmp.relative_to(REPO)
        (tmp / "toy.wasm").write_bytes((REPO / "FVATest/Examples/Toy/toy.wasm").read_bytes())
        err, body = await call(s, "fva_lift", project=str(rel), wasm="toy.wasm", ns="Demo.Lifted",
                               out="Lifted.lean")
        show(f"{err}fva_lift toy.wasm", {k: body.get(k) for k in ("rc", "lines", "has_decode_eq", "stderr")})
        err, body = await call(s, "fva_difftest", project=str(rel), wasm=["toy.wasm"], cases=3)
        show(f"{err}fva_difftest toy.wasm", {k: body.get(k) for k in ("rc", "stdout", "stderr")})
        err, body = await call(s, "project_write", project=str(rel), path="../escape.txt", content="x")
        show(f"{err}project_write ../escape.txt (guard)", body)
        for f in tmp.iterdir():
            f.unlink()
        tmp.rmdir()
        err, body = await call(s, "fva_explain_saved", project=".", spec_dir="FVATest/Examples/Toy")
        show(f"{err}fva_explain_saved Toy", body)
        if heavy or os.environ.get("FVA_REMOTE"):
            err, body = await call(s, "fva_test_claims", project=".", spec_module="FVATest.Examples.Relational.Spec",
                                   wasm="FVATest/Examples/Toy/toy.wasm", planted=12)
            show(f"{err}fva_test_claims Relational ({body.get('where')})",
                 {"rc": body.get("rc"), "claims": (body.get("report") or {}).get("claims"),
                  "planted": (body.get("report") or {}).get("planted"), "stderr": body.get("stderr", "")[-600:]})
            err, body = await call(s, "fva_trust", project=".", spec_module="FVATest.Examples.Toy.Spec",
                                   root_module="FVATest.Examples.Toy")
            rep = body.get("report") or {}
            show(f"{err}fva_trust Toy ({body.get('where')})",
                 {"rc": body.get("rc"), "verdict": rep.get("verdict"), "issues": rep.get("issues"),
                  "replay": (rep.get("report") or {}).get("replay"), "stderr": body.get("stderr", "")[-600:]})
        else:
            show("fva_build / fva_test_claims / fva_trust", "skipped: heavy (set FVA_REMOTE=vflab or pass --heavy)")


def main():
    ap = argparse.ArgumentParser(prog="fva-mcp-demo")
    ap.add_argument("--heavy", action="store_true", help="also run fva_test_claims + fva_trust on the examples")
    asyncio.run(demo(ap.parse_args().heavy))
