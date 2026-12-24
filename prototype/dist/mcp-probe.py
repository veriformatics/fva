"""An MCP client against the installed fva-mcp: its tools, its two write guards, its root limit."""
import asyncio
import json
import os
import sys

from mcp import ClientSession, StdioServerParameters
from mcp.client.stdio import stdio_client


async def main(root, claims):
    async with stdio_client(StdioServerParameters(command="fva-mcp", args=["--root", root], env=dict(os.environ))) as (r, w), \
            ClientSession(r, w) as s:
        await s.initialize()

        async def call(name, **a):
            x = await s.call_tool(name, a)
            return x.isError, "".join(c.text for c in x.content if hasattr(c, "text"))

        if claims:
            err, t = await call("fva_test_claims", project="myproof", spec_module="MyProof.Spec",
                                wasm="MyProof/toy.wasm", planted=12)
            rep = {} if err else json.loads(t).get("report") or {}
            if [c["status"] for c in rep.get("claims", [])] != ["NONE FOUND"] * 3:
                sys.exit(f"claim tests: {t[-3000:]}")
            return
        names = {t.name for t in (await s.list_tools()).tools}
        assert {"fva_doctor", "fva_test_claims", "fva_trust"} <= names, names
        assert "fva_claim" in (await s.read_resource("fva://guide")).contents[0].text, "guide"
        err, t = await call("fva_doctor", project="myproof")
        print(t)
        ok = {c["id"]: c["status"] for c in json.loads(t)["checks"]}
        assert not err and ok["fva"] == "ok", ok
        for name, args in [("project_read", {"project": "/etc", "path": "hostname"}),
                           ("project_write", {"project": ".", "path": "../x", "content": ""}),
                           ("project_write", {"project": "myproof", "path": "MyProof/Lifted.lean", "content": ""}),
                           ("project_write", {"project": "myproof", "path": "MyProof/toy.wasm", "content": ""})]:
            err, t = await call(name, **args)
            assert err, f"{name} {args} was allowed: {t}"
        err, t = await call("project_write", project="myproof", path="notes.md", content="x")
        assert not err, t


asyncio.run(main(sys.argv[1], "--claims" in sys.argv))
