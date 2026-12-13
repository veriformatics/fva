"""`attest` (D25 prototype): the review state as an in-toto Statement v1, signed with ssh-keygen.

Signing: `ssh-keygen -Y sign -n fva-review`. Verification takes the verifier's own
allowed_signers file + identity; a signer list inside the project is refused (a project cannot
vouch for itself).
"""
import json
import subprocess
import tempfile
from pathlib import Path

NAMESPACE = "fva-review"
PREDICATE = "https://github.com/veriformatics/fva/review/v0"


def statement(bundle: dict) -> dict:
    return {
        "_type": "https://in-toto.io/Statement/v1",
        "subject": [{"name": a["path"], "digest": {"sha256": a["sha256"]}} for a in bundle["artifacts"]],
        "predicateType": PREDICATE,
        "predicate": {
            "specModule": bundle["specModule"],
            "trustVerdict": bundle["trust"]["verdict"],
            "state": bundle["review"]["state"],
            "claims": [{"claim": c["name"], "fingerprint": c["fingerprint"],
                        "decision": (c["review"]["approval"] or {}).get("decision"),
                        "reviewer": (c["review"]["approval"] or {}).get("reviewer")}
                       for c in bundle["claims"] if c["review"]["status"] == "approved"],
        },
    }


def sign(bundle: dict, key: Path, out: Path) -> dict:
    if bundle["review"]["state"] != "VERIFIED":
        return {"rc": 2, "error": f"state is {bundle['review']['state']}: approve every claim first"}
    out.write_text(json.dumps(statement(bundle), indent=1, ensure_ascii=False) + "\n")
    p = subprocess.run(["ssh-keygen", "-Y", "sign", "-f", str(key), "-n", NAMESPACE, str(out)],
                       capture_output=True, text=True)
    return {"rc": p.returncode, "statement": str(out), "signature": str(out) + ".sig",
            "stderr": p.stderr.strip()}


def verify(att: Path, allowed: Path, identity: str, project: Path, bundle: dict | None) -> dict:
    allowed, project = allowed.resolve(), project.resolve()
    if project == allowed or project in allowed.parents:
        return {"rc": 2, "valid": False, "error": "allowed_signers lies inside the project: "
                "the verifier chooses the signers, never the project"}
    p = subprocess.run(["ssh-keygen", "-Y", "verify", "-f", str(allowed), "-I", identity, "-n",
                        NAMESPACE, "-s", str(att) + ".sig"], stdin=att.open("rb"),
                       capture_output=True, text=True)
    if p.returncode != 0:
        return {"rc": 1, "valid": False, "error": "NOT VALID: " + (p.stderr or p.stdout).strip()}
    if bundle is not None:
        signed = json.loads(att.read_text())
        now = statement(bundle)
        if signed["subject"] != now["subject"]:
            return {"rc": 1, "valid": False, "error": "NOT VALID: the artifact changed since signing"}
        fps = {c["claim"]: c["fingerprint"] for c in signed["predicate"]["claims"]}
        cur = {c["name"]: c["fingerprint"] for c in bundle["claims"]}
        if fps != cur:
            diff = sorted(k for k in set(fps) | set(cur) if fps.get(k) != cur.get(k))
            return {"rc": 1, "valid": False, "error": "NOT VALID: claims changed since signing: " + ", ".join(diff)}
    return {"rc": 0, "valid": True, "signer": identity, "detail": p.stdout.strip()}
