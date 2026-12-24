"""Review snapshot = everything a reviewer sees, as one JSON (the desk's input; D27).

Built from `fva trust --json`, the saved `fva-explain.json`, the spec source, the artifact
bytes + the review ledger. No model call, no build.
"""
import hashlib
import json
import re
from pathlib import Path

from . import catalog, cl, ledger


def bundle(project: Path, trust: dict, explain: dict | None, spec_file: Path, ledger_file: Path,
           subject: str, title: str, tests: dict | None = None) -> dict:
    rep = trust.get("report", {})
    artifacts = []
    for link in rep.get("links", []):
        m = re.search(r"\((.+)\)", link.get("file", ""))
        if m and (project / m.group(1)).exists():
            b = (project / m.group(1)).read_bytes()
            artifacts.append({"path": m.group(1), "sha256": hashlib.sha256(b).hexdigest(),
                              "bytes": len(b), "kind": link.get("kind"),
                              "linkOk": bool(link.get("bytesMatch") and link.get("decodeEq"))})
    wasm_sha = ledger.sha("".join(a["sha256"] for a in artifacts))
    led = ledger.load(ledger_file)
    ex_claims = {c["name"]: c for c in (explain or {}).get("claims", [])}
    issues = [{"tag": i.get("tag", "?"), "text": i.get("detail", "")} if isinstance(i, dict)
              else {"tag": i[0], "text": i[1]} for i in trust.get("issues", [])]
    claims = []
    names = [c["name"] for c in rep.get("claims", [])] or list(ex_claims)
    tc = {c["name"]: c for c in rep.get("claims", [])}
    for name in names:
        e, t = ex_claims.get(name, {}), tc.get(name, {})
        stmt = e.get("statement")
        my_issues = [i for i in issues if name in i["text"] or name.split(".")[-1] in i["text"].split()]
        proof = ("failed" if my_issues else "proven") if t.get("proofs") else "unproven"
        if trust.get("verdict") != "pass" and not my_issues and proof == "proven":
            proof = "proven, project failed"
        fp = ledger.fingerprint(ledger.sha(stmt), wasm_sha) if stmt else None
        claims.append({
            "name": name, "short": name.split(".")[-1],
            "intent": e.get("intent"), "statement": stmt, "fingerprint": fp,
            "proof": {"status": proof, "theorems": [p["name"] for p in t.get("proofs", [])],
                      "axioms": sorted({a for p in t.get("proofs", []) for a in p.get("axioms", [])}),
                      "witness": [w["name"] for w in t.get("witnesses", [])],
                      "domain": (t.get("domain") or {}).get("statement"), "issues": my_issues},
            "explain": {k: e.get(k) for k in ("summary", "verdict", "reason", "serves", "examples",
                                              "kind", "fn", "params", "resultBits") if k in e} or None,
            "catalog": catalog.match(stmt) if stmt else None,
            "controlled": cl.render(stmt) if stmt else {"supported": False, "reason": "no statement (fva explain not run)"},
            "review": ledger.claim_status(led, name, fp) if fp else {"status": "unreviewed", "approval": None},
        })
    surface = rep.get("reviewModules", [])
    b = {
        "schema": "fva-desk/0", "subject": subject, "title": title,
        # paths are relative to the project root (no host path in fixtures)
        "project": ".", "specModule": next((m["module"] for m in surface), None),
        "specFile": str(spec_file.relative_to(project)) if spec_file.is_absolute() else str(spec_file),
        "specSource": (project / spec_file).read_text() if (project / spec_file).exists() else None,
        "artifacts": artifacts,
        "trust": {"verdict": trust.get("verdict"), "issues": issues,
                  "kernels": rep.get("replay", []), "kernelMode": rep.get("kernelMode"),
                  "canaries": {"set": len(rep.get("canarySet", [])), "runs": len(rep.get("canaries", [])),
                               "accepted": sum(c.get("status") == "accept" for c in rep.get("canaries", []))},
                  "surface": {"lines": sum(m.get("codeLines", 0) for m in surface),
                              "modules": [{"module": m["module"], "lines": m.get("codeLines")} for m in surface],
                              "reviewedOnce": (trust.get("reviewedOnce") or {}).get("codeLines")},
                  "vocabulary": rep.get("vocabulary", [])},
        "explain": None if explain is None else {
            "generated": explain.get("generated"), "model": explain.get("model"),
            # freshness = fva explain's inputsSha over the review inputs: recomputed by fva explain
            # alone (PROTOTYPE: not rechecked here; the desk shows it as unchecked)
            "stale": None, "injection": explain.get("injection", []),
            "requirementsFile": explain.get("requirementsFile"),
            "requirements": [{k: r.get(k) for k in ("id", "text", "verdict", "reason", "claims")}
                             for r in explain.get("requirements", [])]},
        "claims": claims,
        "glossary": cl.GLOSSARY,
    }
    if tests is not None:  # testing, never proof: shown to the reviewer, no part of the state
        # results of another spec or another build would mislead the reviewer
        if tests["specModule"] not in {m["module"] for m in surface} \
                or tests.get("wasmSha256") not in {a["sha256"] for a in artifacts}:
            raise ValueError(f"the test results are for {tests['specModule']} on {tests.get('wasm')}: not this snapshot's spec + artifact")
        b["tests"] = {"claims": {c["claim"]: {k: c[k] for k in ("status", "tested", "export", "why", "counterexample",
                                                              "holdsForAnyArtifact", "mentionsArtifact", "skipped",
                                                              "unjudged", "note", "redefines", "says") if k in c}
                                 for c in tests["claims"]},
                      "exportsWithoutTestedClaim": tests.get("exportsWithoutTestedClaim", []),
                      "planted": tests.get("planted")}
    b["review"] = ledger.state(trust.get("verdict"), claims, explain)
    b["snapshotSha"] = ledger.sha(json.dumps({k: v for k, v in b.items() if k != "review"}, sort_keys=True))
    return b
