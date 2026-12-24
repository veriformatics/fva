#!/usr/bin/env node
// Starts FVA's MCP server (the PyPI package of the same version) through uv.
const { spawn } = require("node:child_process");
const pin = "fva-mcp==0.1.0a1";
const child = spawn("uvx", ["--prerelease", "allow", pin, ...process.argv.slice(2)], { stdio: "inherit" });
child.on("error", (e) => {
  console.error(e.code === "ENOENT"
    ? "fva-mcp: uv is not installed. Install it from https://docs.astral.sh/uv/, then run fva-mcp again."
    : `fva-mcp: ${e.message}`);
  process.exit(2);
});
for (const s of ["SIGINT", "SIGTERM", "SIGHUP"]) process.on(s, () => child.kill(s));
child.on("exit", (code, signal) => process.exit(signal ? 1 : code));
