#!/usr/bin/env python3
"""Test a spec module's claims against the shipped wasm before proving them (PROTOTYPE).

  test_claims.py --spec-module M [--wasm F.wasm] [--cases N] [--seed S] [--planted N] [--json]

1. lint: a claim that holds for ANY artifact, or reviewed text that redefines library notation;
2. counterexamples: generated inputs (small, wide, boundary, the claim's own literals) run on the
   real .wasm in wasmtime, a fresh instance each, compared with what the claim states;
3. --planted N: N planted one-instruction changes of the .wasm; each one that changes an answer yet
   breaks no tested claim = behavior the claims do not pin down, with the input that shows it.

Testing, never proof: nothing found shows nothing; fva trust alone gives a verdict. rc 0 = no
finding, 1 = a counterexample, a lint finding or an unnoticed change, 2 = could not run (also:
no claim is about this .wasm). An unnoticed change = a candidate gap: the claims may leave that
behavior open on purpose. Inputs without a judgment (too costly, no answer in time) are counted
apart, never as passed.
Run in a built Lake project (lake env lean; wasmtime + wasm-tools on PATH). Stdlib only.
"""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

BODY = Path(__file__).with_name("lean") / "Claims.lean"
NOTE = "testing, not proof: nothing found shows nothing; only fva trust gives a verdict"
# one-instruction changes (WAT text); constants change by one
SWAP = {"add": "sub", "sub": "add", "mul": "add", "lt_s": "lt_u", "lt_u": "lt_s", "gt_s": "gt_u",
        "gt_u": "gt_s", "le_s": "lt_s", "le_u": "lt_u", "ge_s": "gt_s", "ge_u": "gt_u", "eq": "ne",
        "ne": "eq", "and": "or", "or": "and", "xor": "or", "shl": "shr_u", "shr_u": "shr_s",
        "shr_s": "shr_u", "div_u": "div_s", "div_s": "div_u", "rem_u": "rem_s", "rem_s": "rem_u"}


LATE = "no answer in 5 s"
# a judgment that shows nothing about the claim; every other non-None one breaks it
OUTSIDE, UNJUDGED = "outside the premises", "not judged"


class Setup(Exception):
    pass


def lean(module, seed, n, lint, claim="", observed=None, wasm="", timeout=300):
    """Run the Lean side; keep every complete line (evaluation may stop on a costly input)."""
    head = f"import Lean\nimport FVA.Spec.CAbi\nimport {module}\n"
    tail = f"\nset_option maxRecDepth 100000\nrun_elab FVAProto.main `{module} {seed} {n} {'true' if lint else 'false'}{' `' + claim if claim else ''}\n"
    with tempfile.TemporaryDirectory() as d:
        f = Path(d) / "Claims.lean"
        f.write_text(head + BODY.read_text() + tail)
        out, log = Path(d) / "out", Path(d) / "log"
        env = {**os.environ, "FVA_OUT": str(out), "FVA_WASM": str(wasm)}
        if observed is not None:
            o = Path(d) / "observed.jsonl"
            o.write_text("".join(json.dumps(x) + "\n" for x in observed))
            env["FVA_OBSERVED"] = str(o)
        out.touch()
        with log.open("w") as h:
            try:
                rc = subprocess.run(["lake", "env", "lean", "-M", "12000", str(f)], stdout=h,
                                    stderr=subprocess.STDOUT, env=env, timeout=timeout).returncode
            except subprocess.TimeoutExpired:
                rc = 124
        text, said = out.read_text(), log.read_text(errors="replace")
    rows = []
    for l in text.splitlines():
        m = re.match(r"(LINT|SHAPE|CASE|SKIP|UNTESTABLE|JUDGED) (\{.*\})$", l)
        if m:
            rows.append((m[1], json.loads(m[2])))
    if not rows and (lint or observed is not None):
        raise Setup(f"the Lean side gave no result (rc {rc}): {said[-1500:]}")
    return rows, rc, "\n".join(l for l in said.splitlines() if "error" in l)[:600]


def call(wasm, fn, args):
    """One call in a fresh instance: a list of unsigned values, or the failure's name."""
    vals = []
    for a in args:
        ty, v = a.split(":")
        w = {"i32": 32, "i64": 64}[ty]
        v = int(v)
        vals.append(str(v - (1 << w) if v >> (w - 1) else v))
    try:
        p = subprocess.run(["wasmtime", "run", "-W", "timeout=5s", "--invoke", fn, str(wasm), *vals],
                           capture_output=True, text=True, timeout=30)
    except subprocess.TimeoutExpired:
        return LATE
    if p.returncode:
        err = p.stderr
        if "interrupt" in err:
            return LATE
        m = re.search(r"wasm trap: (.*)", err)
        return "trap: " + (m[1] if m else err.strip().splitlines()[-1][:120])
    return [int(x) for x in p.stdout.split()]


def same(got, want):
    if isinstance(got, str) or len(got) != len(want):
        return False
    for g, w in zip(got, want):
        ty, v = w.split(":")
        if g % (1 << {"i32": 32, "i64": 64}[ty]) != int(v):
            return False
    return True


def run_all(pool, wasm, cases):
    return list(pool.map(lambda c: call(wasm, c["fn"], c["args"]), cases))


def judge(module, seed, n, answers, wasm):
    """Per case: None = passes, OUTSIDE, UNJUDGED, else why it breaks the claim. `answers` may
    hold several programs' answers: [(program, case, answer)]."""
    out, ask = {}, []
    for key, c, a in answers:
        if a == LATE and key == "base":
            out[key, c["i"]] = UNJUDGED  # slow or endless: a planted change that hangs = caught
        elif "want" in c:
            out[key, c["i"]] = None if same(a, c["want"]) else "differs"
        elif isinstance(a, str) or len(a) != 1:
            # a premise "f returns r" is false for a call that does not return; an ∃ claims the return
            out[key, c["i"]] = "does not return" if c.get("mustReturn") else OUTSIDE
        else:
            ask.append({"claim": c["claim"], "xs": c["xs"], "obs": a[0] % (1 << 64), "id": (key, c["i"])})
    if ask:
        uniq = {json.dumps([x["claim"], x["xs"], x["obs"]]): x for x in ask}
        rows, _, _ = lean(module, seed, n, False, observed=[{k: x[k] for k in ("claim", "xs", "obs")} for x in uniq.values()], wasm=wasm)
        verdict = {json.dumps([r["claim"], r["xs"], r["obs"]]): r for t, r in rows if t == "JUDGED"}
        for x in ask:
            r = verdict.get(json.dumps([x["claim"], x["xs"], x["obs"]]))
            out[x["id"]] = (UNJUDGED if r is None else OUTSIDE if not r["premises"]
                             else None if r["holds"] else "breaks the condition")
    return out


def exports(wasm):
    p = subprocess.run(["wasm-tools", "print", str(wasm)], capture_output=True, text=True)
    return set(re.findall(r'\(export "([^"]+)" \(func', p.stdout))


def mutants(wasm, limit, d):
    p = subprocess.run(["wasm-tools", "print", str(wasm)], capture_output=True, text=True)
    if p.returncode:
        raise Setup("wasm-tools print: " + p.stderr[:300])
    lines = p.stdout.splitlines()
    spots, fn = [], "?"
    for i, l in enumerate(lines):
        if m := re.match(r"\s*\(func (\S+)", l):
            fn = m[1]
        if m := re.match(r"\s*i(32|64)\.(\w+)$", l):
            if m[2] in SWAP:
                spots.append((i, fn, l.strip(), l.replace("." + m[2], "." + SWAP[m[2]])))
        elif m := re.match(r"(\s*i(?:32|64)\.const )(-?\d+)$", l):
            spots.append((i, fn, l.strip(), f"{m[1]}{int(m[2]) + 1}"))
    step = max(1, len(spots) / limit)
    picked = [spots[int(k * step)] for k in range(min(limit, len(spots)))]
    out = []
    for k, (i, fn, old, new) in enumerate(picked):
        wat, w = Path(d) / f"m{k}.wat", Path(d) / f"m{k}.wasm"
        wat.write_text("\n".join(lines[:i] + [new] + lines[i + 1:]))
        if subprocess.run(["wasm-tools", "parse", str(wat), "-o", str(w)], capture_output=True).returncode == 0 \
                and subprocess.run(["wasm-tools", "validate", str(w)], capture_output=True).returncode == 0:
            out.append({"wasm": w, "function": fn, "change": f"{old} → {new.strip()}"})
    return out, len(spots)


def says_nothing(r):
    return bool(r["holdsForAnyArtifact"]) or not r["mentionsArtifact"]


def test(module, wasm, n, seed, n_mut):
    lint = [r for t, r in lean(module, seed, 0, True)[0] if t == "LINT"]
    if wasm is None:
        return {"specModule": module, "claims": [{**r, "status": "LINT ONLY", "tested": 0} for r in lint], "note": NOTE,
                "finding": any(says_nothing(r) or r["redefines"] for r in lint)}
    # one process per claim: an input too costly to evaluate ends that claim's cases alone
    with ThreadPoolExecutor(3) as pool:
        runs = list(pool.map(lambda r: lean(module, seed, n, False, r["claim"], wasm=wasm), lint))
    rows = [x for run in runs for x in run[0]]
    claims = {r["claim"]: {"claim": r["claim"], "holdsForAnyArtifact": r["holdsForAnyArtifact"],
                           "mentionsArtifact": r["mentionsArtifact"],
                           "redefines": r["redefines"], "says": r["says"], "status": "NOT TESTABLE", "tested": 0} for r in lint}
    cases = []
    for t, r in rows:
        c = claims[r["claim"]]
        if t == "SHAPE":
            c.update(status="NONE FOUND", export=r["fn"])
        elif t == "UNTESTABLE":
            c["why"] = r["why"][:300]
        elif t == "CASE":
            key = json.dumps([r["claim"], r["xs"]])
            if not any(x["key"] == key for x in cases[-n:]):
                cases.append({**r, "key": key, "i": len(cases)})
        elif t == "SKIP":
            c["skipped"] = c.get("skipped", 0) + 1
    for r, (_, rc, err) in zip(lint, runs):
        if rc != 0:
            claims[r["claim"]]["note"] = "stopped at an input too costly to evaluate" + (f": {err}" if err else "")
    other = [c for c in claims.values() if c.get("why", "").startswith("another artifact")]
    if other and not any(t == "SHAPE" for t, _ in rows):
        raise Setup(other[0]["why"])
    result = {"wasm": str(wasm), "wasmSha256": hashlib.sha256(Path(wasm).read_bytes()).hexdigest(), "specModule": module, "claims": list(claims.values()), "note": NOTE}
    with ThreadPoolExecutor(os.cpu_count()) as pool, tempfile.TemporaryDirectory() as d:
        base = run_all(pool, wasm, cases)
        bad = judge(module, seed, n, [("base", c, a) for c, a in zip(cases, base)], wasm)
        for c, a in zip(cases, base):
            row, why = claims[c["claim"]], bad["base", c["i"]]
            if why in (OUTSIDE, UNJUDGED):
                k = "skipped" if why == OUTSIDE else "unjudged"
                row[k] = row.get(k, 0) + 1
                continue
            row["tested"] += 1
            if why:
                size = sum(c["xs"])
                old = row.get("counterexample")
                row["status"] = "COUNTEREXAMPLE"
                if old is None or size < old["size"]:
                    row["counterexample"] = {"args": c["args"], "wasmReturns": a, "size": size,
                                             **({"claimSays": c["want"]} if "want" in c else {})}
        for row in claims.values():
            if row["status"] == "NONE FOUND" and not row["tested"]:
                row["status"] = "NO INPUT"
        used = [c for c in cases if claims[c["claim"]]["status"] == "NONE FOUND"]
        result["exportsWithoutTestedClaim"] = sorted(exports(wasm) - {c["fn"] for c in used})
        if n_mut and used:
            muts, spots = mutants(wasm, n_mut, d)
            answers = []
            for k, m in enumerate(muts):
                answers += [(k, c, a) for c, a in zip(used, run_all(pool, m["wasm"], used))]
            verdict = judge(module, seed, n, answers, wasm)
            table = {"tried": len(muts), "places": spots, "caught": 0, "sameAnswers": 0, "undecided": 0, "unnoticed": []}
            by = {}
            for k, c, a in answers:
                by.setdefault(k, []).append((c, a))
            for k, m in enumerate(muts):
                said = {verdict[k, c["i"]] for c, _ in by[k]}
                if said - {None, OUTSIDE, UNJUDGED}:
                    table["caught"] += 1
                    continue
                diff = [(c, a) for c, a in by[k] if a != base[c["i"]]]
                if not diff:
                    table["sameAnswers"] += 1
                    continue
                if UNJUDGED in said:
                    table["undecided"] += 1
                    continue
                c, a = min(diff, key=lambda x: sum(x[0]["xs"]))
                table["unnoticed"].append({"change": m["change"], "function": m["function"], "export": c["fn"],
                                           "args": c["args"], "original": base[c["i"]], "changed": a})
            result["planted"] = table
    result["finding"] = any(c["status"] == "COUNTEREXAMPLE" or says_nothing(c) or c["redefines"]
                            for c in claims.values()) or bool(result.get("planted", {}).get("unnoticed"))
    return result


def show(r):
    for c in r["claims"]:
        print(f"{c['status']:<15} {c['claim']}  ({c['tested']} inputs judged"
              + "".join(f", {c[k]} {k}" for k in ("skipped", "unjudged") if c.get(k)) + ")" + (f"  {c['why']}" if "why" in c else ""))
        if x := c.get("counterexample"):
            print(f"    {c['export']}({', '.join(x['args'])}): the .wasm gives {x['wasmReturns']}"
                  + (f", the claim says {x['claimSays']}" if "claimSays" in x else ", which breaks the claim's condition"))
        if not c["mentionsArtifact"]:
            print("    SAYS NOTHING about the artifact: the claim does not mention it")
        elif c["holdsForAnyArtifact"]:
            print("    SAYS NOTHING: the claim is provable for every artifact")
        elif c["holdsForAnyArtifact"] is None:
            print("    not checked: whether the claim holds for every artifact (its text needs this one's definitions)")
        if c["redefines"]:
            print(f"    REDEFINED NOTATION: the reviewed text defines its own {', '.join(c['redefines'])}")
        if "note" in c:
            print(f"    {c['note']}")
    if x := r.get("exportsWithoutTestedClaim"):
        print(f"exports without a tested claim: {', '.join(x)}")
    if m := r.get("planted"):
        print(f"planted changes: {m['tried']} tried of {m['places']} places; {m['caught']} caught, "
              f"{m['sameAnswers']} gave the same answers, {m['undecided']} undecided, {len(m['unnoticed'])} unnoticed")
        for u in m["unnoticed"]:
            print(f"    {u['change']} in {u['function']}: {u['export']}({', '.join(u['args'])}) "
                  f"{u['original']} → {u['changed']}, no claim breaks")
    print(r["note"])


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--spec-module", required=True)
    ap.add_argument("--wasm", type=Path, help="without it: the lint alone")
    ap.add_argument("--cases", type=int, default=200)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--planted", type=int, default=0)
    ap.add_argument("--json", action="store_true")
    a = ap.parse_args()
    if not re.fullmatch(r"[\w.]+", a.spec_module):
        ap.error("--spec-module must be a Lean module name")
    try:
        r = test(a.spec_module, a.wasm, a.cases, a.seed, a.planted)
    except (Setup, OSError) as e:
        print(json.dumps({"error": str(e)}) if a.json else f"test_claims: {e}", file=sys.stdout if a.json else sys.stderr)
        sys.exit(2)
    print(json.dumps(r, ensure_ascii=False)) if a.json else show(r)
    sys.exit(1 if r["finding"] else 0)


if __name__ == "__main__":
    main()
