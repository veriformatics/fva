"""fva-review: review state, approvals, attestation, catalog + controlled language (PROTOTYPE).

  fva-review snapshot --trust T.json [--explain E.json] [--tests C.json] --spec Spec.lean [--project DIR]
                      [--ledger L] --subject S [--title T] --out B.json
  fva-review status B.json [--json]               rc 0 VERIFIED, 2 PROVEN-UNREVIEWED, 1 FAIL
  fva-review approve B.json --claim C --confirm FP12 [--reject] [--note N] [--ledger L]
  fva-review apply-receipt B.json R.json [--ledger L]     (decisions exported by the desk)
  fva-review attest sign B.json --key K --out A.json
  fva-review attest verify A.json --allowed-signers F --identity I --bundle B.json [--project DIR]
  fva-review show B.json                           per claim: catalog sentence or CL text
"""
import argparse
import json
import sys
from pathlib import Path

from . import attest, bundle as bnd, ledger

REPO = Path(__file__).resolve().parents[4]


def load(p):
    return json.loads(Path(p).read_text())


def main():
    ap = argparse.ArgumentParser(prog="fva-review", description=__doc__.splitlines()[0],
                                 formatter_class=argparse.RawDescriptionHelpFormatter, epilog=__doc__)
    sub = ap.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("snapshot")
    s.add_argument("--trust", required=True); s.add_argument("--explain")
    s.add_argument("--tests", help="prototype/agent/test_claims.py --json output")
    s.add_argument("--spec", required=True); s.add_argument("--project", default=str(REPO))
    s.add_argument("--ledger"); s.add_argument("--subject", required=True)
    s.add_argument("--title", default=""); s.add_argument("--out", required=True)
    st = sub.add_parser("status"); st.add_argument("bundle"); st.add_argument("--json", action="store_true")
    a = sub.add_parser("approve"); a.add_argument("bundle"); a.add_argument("--claim", required=True)
    a.add_argument("--confirm", required=True, help="the first 12 characters of the claim's fingerprint")
    a.add_argument("--reject", action="store_true"); a.add_argument("--note", default="")
    a.add_argument("--ledger")
    rc = sub.add_parser("apply-receipt"); rc.add_argument("bundle"); rc.add_argument("receipt")
    rc.add_argument("--ledger")
    at = sub.add_parser("attest"); atsub = at.add_subparsers(dest="sub", required=True)
    sg = atsub.add_parser("sign"); sg.add_argument("bundle"); sg.add_argument("--key", required=True)
    sg.add_argument("--out", required=True)
    vf = atsub.add_parser("verify"); vf.add_argument("att"); vf.add_argument("--allowed-signers", required=True)
    vf.add_argument("--identity", required=True)
    vf.add_argument("--bundle", required=True, help="the current snapshot: a valid signature over another subject or other claims is NOT VALID")
    vf.add_argument("--project", default=str(REPO))
    sh = sub.add_parser("show"); sh.add_argument("bundle")
    o = ap.parse_args()

    def led_path(b):
        return Path(o.ledger) if o.ledger else REPO / Path(b["specFile"]).parent / "fva-review.json"

    if o.cmd == "snapshot":
        proj = Path(o.project).resolve()
        spec = Path(o.spec)
        lp = Path(o.ledger) if o.ledger else proj / spec.parent / "fva-review.json"
        try:
            b = bnd.bundle(proj, load(o.trust), load(o.explain) if o.explain else None, spec, lp,
                           o.subject, o.title or o.subject, load(o.tests) if o.tests else None)
        except ValueError as e:
            print(f"fva review: {e}", file=sys.stderr)
            sys.exit(2)
        Path(o.out).write_text(json.dumps(b, indent=1, ensure_ascii=False) + "\n")
        print(f"{o.out}: {b['review']['state']} ({b['review']['approved']}/{b['review']['total']} approved)")
        return 0
    if o.cmd == "status":
        b = load(o.bundle)
        r = b["review"]
        if o.json:
            print(json.dumps({**r, "claims": [{"claim": c["name"], "status": c["review"]["status"],
                                              "fingerprint": c["fingerprint"]} for c in b["claims"]]}, indent=1))
        else:
            print(f"fva review: {r['state']} — {r['approved']} of {r['total']} claims approved; trust {b['trust']['verdict'].upper()}"
                  + (f" ({r['why']})" if r.get("why") else ""))
            for c in b["claims"]:
                print(f"  {c['review']['status']:<11} {c['name']}  {(c['fingerprint'] or '-')[:12]}")
            if r["state"] == "PROVEN, UNREVIEWED":
                print("PROVEN means the proofs check. VERIFIED also needs a person's approval of each claim.")
        sys.exit(r["rc"])
    if o.cmd == "approve":
        b = load(o.bundle)
        c = next((c for c in b["claims"] if c["name"] == o.claim), None)
        if c is None or not c["fingerprint"]:
            print(f"fva review: no claim {o.claim} with a statement in this snapshot", file=sys.stderr)
            sys.exit(2)
        if not c["fingerprint"].startswith(o.confirm) or len(o.confirm) < 12:
            print(f"fva review: --confirm must be the first 12 characters of {o.claim}'s fingerprint "
                  "(read the claim first)", file=sys.stderr)
            sys.exit(2)
        if b["trust"]["verdict"] != "pass" and not o.reject:
            print("fva review: trust FAIL: a claim of a failing project cannot be approved", file=sys.stderr)
            sys.exit(1)
        a = ledger.record(led_path(b), o.claim, c["fingerprint"], "reject" if o.reject else "accept", o.note)
        print(json.dumps(a, ensure_ascii=False))
        return 0
    if o.cmd == "apply-receipt":
        b, r = load(o.bundle), load(o.receipt)
        if r.get("snapshotSha") != b["snapshotSha"]:
            print("fva review: receipt is for another snapshot (stale): nothing recorded", file=sys.stderr)
            sys.exit(2)
        if r.get("schema") != "fva-desk-receipt/0" or r.get("subject") != b["subject"]:
            print("fva review: not a desk receipt for this subject: nothing recorded", file=sys.stderr)
            sys.exit(2)
        fps = {c["name"]: c["fingerprint"] for c in b["claims"]}
        n = 0
        for d in r.get("decisions", []):
            if d.get("decision") not in ("accept", "reject") or not d.get("fingerprint") \
                    or fps.get(d.get("claim")) != d["fingerprint"]:
                print(f"skip {d.get('claim')}: malformed, unknown claim or fingerprint mismatch", file=sys.stderr)
                continue
            if d["decision"] == "accept" and b["trust"]["verdict"] != "pass":
                print(f"skip {d['claim']}: trust FAIL: a claim of a failing project cannot be accepted", file=sys.stderr)
                continue
            ledger.record(led_path(b), d["claim"], d["fingerprint"], d["decision"], d.get("note", ""))
            n += 1
        print(f"recorded {n} decision(s); rebuild the snapshot to see the new state")
        return 0
    if o.cmd == "attest" and o.sub == "sign":
        r = attest.sign(load(o.bundle), Path(o.key), Path(o.out))
    elif o.cmd == "attest":
        r = attest.verify(Path(o.att), Path(o.allowed_signers), o.identity, Path(o.project),
                          load(o.bundle))
    elif o.cmd == "show":
        b = load(o.bundle)
        for c in b["claims"]:
            print(f"\n{c['name']}  [{c['proof']['status']}, {c['review']['status']}]")
            if c["catalog"]:
                print(f"  pattern {c['catalog']['pattern']}: {c['catalog']['sentence']}")
            elif c["controlled"]["supported"]:
                print(f"  CL: {c['controlled']['text']}")
            else:
                print(f"  bespoke (CL: {c['controlled']['reason']})")
            if c["explain"]:
                print(f"  explain: {c['explain'].get('summary')}")
        return 0
    print(json.dumps(r, indent=1))
    sys.exit(r["rc"])
