"""Inspect one claim at a time in an indexed stepper, then export decisions from the receipt step."""

import json
from html import escape
from pathlib import Path

HERE = Path(__file__).resolve().parent


def h(value):
    return escape(str(value))


def shown(value):
    return "Not available" if value is None else h(value if isinstance(value, str) else json.dumps(value))


def disclosure(label, body):
    return f'<details><summary>{label}</summary>{body}</details>'


def issues(items):
    return "<ul>" + "".join(
        f"<li><strong>{h(item['tag'])}</strong>: {h(item['text'])}</li>"
        if isinstance(item, dict) else f"<li>{h(item)}</li>" for item in items
    ) + "</ul>" if items else "<p>No issues reported.</p>"


def evidence(bundle):
    trust = bundle["trust"]
    kernels = "".join(f"<li>{h(k['kernel'])}: {h(k['status'])} ({h(k['lineage'])})</li>"
                      for k in trust["kernels"])
    modules = "".join(f"<li>{h(m['module'])}: {h(m['lines'])} lines</li>"
                      for m in trust["surface"]["modules"])
    artifacts = "".join(f"<li>{h(a['path'])}: {'linked' if a['linkOk'] else 'not linked'}"
                        f"<br>{h(a['sha256'])}</li>" for a in bundle["artifacts"])
    surface = trust["surface"]
    return disclosure("View snapshot evidence", f"""<div class="snapshot-grid">
    <section><h3>Kernel replay</h3>{f'<ul>{kernels}</ul>' if kernels else '<p>No kernels reported.</p>'}
    <h3>Trust issues</h3>{issues(trust['issues'])}</section>
    <section><h3>Review surface</h3><p>{h(surface['lines'])} project lines;
    {h(surface['reviewedOnce'])} base lines reviewed once.</p><ul>{modules}</ul>
    <h3>Artifacts</h3><ul>{artifacts}</ul></section></div>""")


def examples(info):
    rows = info["examples"]
    if not rows:
        return ""
    cells = "".join("<tr>" + "".join(f"<td>{shown(row[column])}</td>"
                                    for column in ("args", "spec", "binary", "holds", "status"))
                    + "</tr>" for row in rows)
    return disclosure(f"Examples ({len(rows)})", f"""<div class="table-scroll" tabindex="0"
    role="region" aria-label="Examples table"><table><thead><tr><th>Inputs</th><th>Spec result</th>
    <th>Binary result</th><th>Holds</th><th>Status</th></tr></thead><tbody>{cells}</tbody></table></div>""")


def claim_body(claim, requirements, stale):
    info, catalog, controlled = claim["explain"], claim["catalog"], claim["controlled"]
    deterministic = (
        f"<p><strong>Reviewed pattern:</strong> {h(catalog['sentence'])}</p>" if catalog else
        f"<p><strong>Controlled language:</strong> {h(controlled['text'])}</p>" if controlled["supported"] else
        f"<p><strong>Bespoke review:</strong> {h(controlled['reason'])}</p>"
    )
    english = (f"<p>{h(info['summary'])}</p>" if info and info.get("summary")
               else "<p>No plain-English explanation is available.</p>")
    if info and info.get("verdict"):
        english += f"<p><strong>Intent check:</strong> {h(info['verdict'])}. {h(info['reason'])}</p>"
    matched = [r for r in requirements if claim['name'] in r['claims']]
    if matched:
        english += disclosure("Requirements checked", "".join(
            f"<p><strong>{h(r['id'])} ({h(r['verdict'])})</strong>: {h(r['text'])}<br>{h(r['reason'])}</p>"
            for r in matched))
    p = claim["proof"]
    proof = f"<p>Theorems: {h(', '.join(p['theorems']) or 'none')}</p>" + issues(p['issues'])
    return f"""<div class="reading">
    <h3>What the claim says</h3>{deterministic}
    <div class="explanation"><h3>Saved explanation{' (stale)' if stale else ''}</h3>{english}</div>
    {disclosure('Stated intent', f"<p>{h(claim['intent'] or 'No docstring was provided.')}</p>")}
    {examples(info) if info else ''}
    {disclosure('Lean statement', f"<pre>{h(claim['statement'])}</pre>" if claim['statement'] is not None else '<p>No elaborated statement is available.</p>')}
    {disclosure('Proof details', proof)}
    </div>"""


def claim_step(i, n, c, b):
    review, proof = c["review"], c["proof"]
    prior = review["approval"]
    old_note = f'<p class="prior-note"><strong>Recorded note:</strong> {h(prior["note"])}</p>' if prior and prior["note"] else ""
    explain = b['explain'] or {}
    blocked = ("The snapshot failed its trust checks." if b['trust']['verdict'] == 'fail'
               or b['review']['state'] == 'FAIL' else "The claim has no fingerprint." if not c['fingerprint'] else "")
    help_text = f'<p class="warning">Accept is unavailable. {blocked}</p>' if blocked else ''
    return f"""<section class="step" data-panel {'' if i == 0 else 'hidden'} aria-labelledby="claim-{i}">
    <p class="position">Claim {i + 1} of {n}</p>
    <h2 id="claim-{i}" tabindex="-1">{h(c['short'])}</h2>
    <p class="qualified">{h(c['name'])}</p>
    <div class="known"><span><strong>Proof:</strong> {h(proof['status'])}</span>
    <span><strong>Recorded review:</strong> {h(review['status'])}</span></div>{old_note}
    {claim_body(c, explain.get('requirements', []), explain.get('stale', False))}
    <fieldset class="decision">
    <legend>Your decision</legend><p>Does this claim say what the program must do?</p>{help_text}
    <div class="choices">
      <button type="button" data-decision="accept" aria-pressed="false" {'disabled' if blocked else ''}>Accept</button>
      <button type="button" data-decision="reject" aria-pressed="false">Reject</button>
      <button type="button" data-decision="" disabled>Clear decision</button>
    </div>
    <label for="note-{i}">Note (optional)</label><textarea id="note-{i}" rows="2"></textarea>
    </fieldset>
    </section>"""


def render(bundle):
    claims, review, trust = bundle["claims"], bundle["review"], bundle["trust"]
    n = len(claims)
    initial = next((i for i, c in enumerate(claims) if c['review']['status'] != 'approved'), 0)
    meta = {"subject": bundle["subject"], "snapshotSha": bundle["snapshotSha"],
            "claims": [{"claim": c["name"], "fingerprint": c["fingerprint"], "short": c["short"],
                        "review": c["review"]["status"]} for c in claims], "initial": initial}
    # JSON inside a raw-text script element must not be able to close the tag.
    data = json.dumps(meta).replace("<", "\\u003c")
    stops = "".join(f'''<li><button type="button" class="stop" data-go="{i}">
    <span class="number">{i + 1}</span><span>{h(c['short'])}
    <small data-stop-state>{h(c['review']['status'])}</small></span></button></li>'''
                    for i, c in enumerate(claims))
    panels = "".join(claim_step(i, n, c, bundle) for i, c in enumerate(claims))
    why = {"FAIL": "Trust checks did not pass.",
           "PROVEN, UNREVIEWED": "The proofs passed. Human approval is incomplete.",
           "VERIFIED": "The proofs passed and all claims have current approvals."}[review["state"]]
    stale = (bundle['explain'] or {}).get('stale', False)
    return f"""<!doctype html><html lang="en"><head><meta charset="utf-8">
    <meta name="viewport" content="width=device-width,initial-scale=1">
    <title>{h(bundle['title'])} | Claim review desk</title><style>{(HERE / 'desk.css').read_text()}</style></head>
    <body><header class="snapshot"><div class="masthead"><div><p class="brand">FVA Review Desk</p>
    <h1>{h(bundle['title'])}</h1></div><div class="verdict"><strong>{h(review['state'])}</strong>
    <p>{why}</p></div></div>
    <div class="snapshot-facts"><span>Trust: <strong>{h(trust['verdict'].upper())}</strong></span>
    <span><strong>{h(trust['surface']['lines'])}</strong> review lines</span>
    <span><strong>{h(review['approved'])} of {h(review['total'])}</strong> approvals recorded</span></div>
    {evidence(bundle)}
    {'<p class="warning"><strong>Stale explanation.</strong> Its text may describe an older snapshot.</p>' if stale else ''}
    </header>
    <main class="desk"><nav class="rail" aria-label="Review steps"><h2>Inspection route</h2>
    <ol>{stops}<li><button type="button" class="stop" data-go="{n}">
    <span class="number" aria-hidden="true">▤</span><span>Receipt<small>Export</small></span></button></li></ol></nav>
    <div class="carriage"><div class="meter"><span id="progress-label">{n} claims</span>
    <span id="pending" aria-live="polite">{n} pending this session</span></div>
    <noscript><p>Enable JavaScript to move between claims and export a receipt.</p></noscript>
    {panels}
    <section class="step" data-panel {'hidden' if n else ''} aria-labelledby="receipt-title">
    <p class="position">Closing step</p><h2 id="receipt-title" tabindex="-1">Review receipt</h2>
    <p>The receipt includes only decisions made on this page. Apply it to the same snapshot to record them.</p>
    <ul id="summary"></ul><div class="choices">
    <button type="button" id="export" disabled>Export receipt</button>
    <button type="button" id="copy" disabled>Copy JSON</button></div>
    <label for="receipt">Receipt JSON</label><textarea id="receipt" readonly rows="6"></textarea>
    <p id="notice" role="status"></p></section>
    <footer><button type="button" id="previous" disabled>Previous</button>
    <button type="button" id="next">{ 'Review receipt' if n == 1 else 'Next claim' }</button></footer>
    </div></main><script type="application/json" id="desk-data">{data}</script>
    <script>{(HERE / 'desk.js').read_text()}</script></body></html>"""
