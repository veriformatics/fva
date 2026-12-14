"""Review state (D25 prototype): approvals keyed to the claim's statement + the artifact's bytes.

state = FAIL (trust failed) | PROVEN, UNREVIEWED (k of n claims approved) | VERIFIED (every claim's
current fingerprint approved). rc 1 / 2 / 0. An approval names its fingerprint; a changed
statement or artifact makes it stale, never silently current.
"""
import hashlib
import json
import subprocess
import os
import time
from pathlib import Path


def sha(s: bytes | str) -> str:
    return hashlib.sha256(s.encode() if isinstance(s, str) else s).hexdigest()


def fingerprint(statement_sha: str, wasm_sha: str) -> str:
    return sha(f"fva-review/0\n{statement_sha}\n{wasm_sha}")


def load(path: Path) -> dict:
    if path.exists():
        return json.loads(path.read_text())
    return {"schema": "fva-review/0", "approvals": []}


def claim_status(ledger: dict, name: str, fp: str) -> dict:
    mine = [a for a in ledger["approvals"] if a["claim"] == name]
    cur = [a for a in mine if a["fingerprint"] == fp]
    if cur:
        a = cur[-1]
        return {"status": "rejected" if a.get("decision") == "reject" else "approved", "approval": a}
    if mine:
        return {"status": "stale", "approval": mine[-1]}
    return {"status": "unreviewed", "approval": None}


def state(trust_verdict: str, claims: list[dict], explain: dict | None = None) -> dict:
    """VERIFIED = trust PASS + every claim approved + a saved explanation without an injection
    report (its inputsSha freshness = fva explain's check, outside this prototype)."""
    n = len(claims)
    ok = sum(c["review"]["status"] == "approved" for c in claims)
    if trust_verdict != "pass":
        return {"state": "FAIL", "rc": 1, "approved": ok, "total": n, "why": "trust FAIL"}
    why = []
    if not (n and ok == n):
        why.append(f"{n - ok} of {n} claims without a current approval")
    if explain is None:
        why.append("no saved explanation (fva explain)")
    elif explain.get("injection"):
        why.append("the saved explanation reports an injection attempt")
    if why:
        return {"state": "PROVEN, UNREVIEWED", "rc": 2, "approved": ok, "total": n, "why": "; ".join(why)}
    return {"state": "VERIFIED", "rc": 0, "approved": ok, "total": n, "why": ""}


def reviewer() -> str:
    if env := os.environ.get("FVA_REVIEWER"):  # make-fixtures: a fixed QA identity
        return env
    try:
        name = subprocess.run(["git", "config", "user.name"], capture_output=True, text=True).stdout.strip()
        mail = subprocess.run(["git", "config", "user.email"], capture_output=True, text=True).stdout.strip()
        return f"{name} <{mail}>" if name else "unknown"
    except FileNotFoundError:
        return "unknown"


def record(path: Path, claim: str, fp: str, decision: str, note: str, who: str | None = None) -> dict:
    led = load(path)
    a = {"claim": claim, "fingerprint": fp, "decision": decision, "note": note,
         "reviewer": who or reviewer(),
         "at": time.strftime("%Y-%m-%dT%H:%M:%SZ",
                             time.gmtime(int(os.environ.get("SOURCE_DATE_EPOCH", time.time()))))}
    led["approvals"].append(a)
    path.write_text(json.dumps(led, indent=1, ensure_ascii=False) + "\n")
    return a
