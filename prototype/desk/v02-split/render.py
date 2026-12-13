"""A two-pane desk keeps the claim index in view while you inspect and decide one claim at a time."""

import json
from html import escape
from pathlib import Path

ASSETS = Path(__file__).resolve().parent
STATUS = {'approved': '✓ Accepted', 'rejected': '× Rejected', 'stale': '↻ Stale', 'unreviewed': '◇ Unreviewed'}


def h(value):
    return escape(str(value) if value is not None else '—')


def disclosure(label, body):
    return f'<details><summary>{h(label)}</summary>{body}</details>'


def issue_list(issues):
    if not issues:
        return '<p>No issues reported.</p>'
    return '<ul>' + ''.join(
        f'<li><strong>{h(i["tag"])}</strong> {h(i["text"])}</li>' if isinstance(i, dict)
        else f'<li>{h(i)}</li>' for i in issues
    ) + '</ul>'


def value(v):
    return h(', '.join(map(str, v))) if isinstance(v, list) else h(v)


def example_table(rows):
    if not rows:
        return '<p class="quiet">No examples recorded for this claim.</p>'
    holds = any(r['holds'] is not None for r in rows)
    body = ''.join(
        '<tr>' + ''.join(f'<td>{value(r[k])}</td>' for k in
                         (('args', 'spec', 'binary', 'holds', 'status') if holds else
                          ('args', 'spec', 'binary', 'status'))) + '</tr>'
        for r in rows)
    return ('<table><caption>Examples</caption><thead><tr><th scope="col">Inputs</th>'
            '<th scope="col">Spec</th><th scope="col">Binary</th>'
            + ('<th scope="col">Holds</th>' if holds else '')
            + '<th scope="col">Check</th></tr></thead><tbody>' + body + '</tbody></table>')


def claim_panel(i, c, requirements):
    proof, explain, catalog, controlled = (c[k] for k in ('proof', 'explain', 'catalog', 'controlled'))
    status = c['review']['status']
    approval = c['review']['approval']
    previous = (f'<aside class="prior"><strong>Snapshot decision</strong><p>{h(approval["note"])}</p></aside>'
                if approval and approval['note'] else '')
    statement = (f'<pre>{h(c["statement"])}</pre>' if c['statement'] is not None
                 else '<p>No elaborated statement in this snapshot.</p>')
    sentence = controlled['text'] if controlled['supported'] else None
    if catalog and sentence:
        statement += f'<h3>Controlled language</h3><p>{h(sentence)}</p>'
    label = 'Reviewed catalog sentence' if catalog else 'Controlled-language sentence' if sentence else 'Stated intent'
    lead = catalog['sentence'] if catalog else sentence or c['intent'] or 'No intent text in this snapshot.'
    reason = (f'<p class="quiet">{h(explain["verdict"].capitalize())}: {h(explain["reason"])}</p>'
              if explain and explain['verdict'] and explain['reason'] else '')
    req = ''.join(f'<li><strong>{h(r["id"])}: {h(r["verdict"])}</strong><p>{h(r["text"])}</p>'
                  f'<p class="quiet">{h(r["reason"])}</p></li>' for r in requirements if c['name'] in r['claims'])
    meta = ''.join(f'<p><strong>{label}:</strong> {value(proof[key])}</p>'
                   for key, label in [('theorems', 'Theorems'), ('axioms', 'Axioms'), ('witness', 'Witnesses')]
                   if proof[key])
    return f'''<article id="claim-{i}"{' hidden' if i else ''}>
<p class="claim-path">{h(c['name'])}</p><div class="claim-title"><h2 tabindex="-1">{h(c['short'])}</h2>
<div class="claim-status"><span>Proof: {h(proof['status'])}</span><span class="{h(status)}">{h(STATUS[status])}</span></div></div>
{previous}
<section class="statement"><h3>{label}</h3><p>{h(lead)}</p></section>
<section class="explanation"><h3>Plain-English explanation</h3>
<p>{h(explain['summary']) if explain else 'No explanation in this snapshot.'}</p>{reason}</section>
{disclosure('Lean statement', statement)}
{disclosure('Requirements', '<ul>' + req + '</ul>') if req else ''}
{disclosure('Proof evidence', meta + issue_list(proof['issues']))}
{example_table(explain['examples'] if explain else [])}
</article>'''


def render(bundle: dict) -> str:
    t, r, claims = (bundle[k] for k in ('trust', 'review', 'claims'))
    expl = bundle['explain']
    requirements = expl['requirements'] if expl else []
    kernels = ''.join(f'<li>{h(k["kernel"])}: {h(k["status"])}</li>' for k in t['kernels'])
    pending = sum(c['review']['status'] != 'approved' for c in claims)
    claim_rows = ''.join(
        f'<li><button type="button" class="claim-select" data-index="{i}" aria-controls="claim-{i}"'
        f'{" aria-current=true" if i == 0 else ""}><strong>{h(c["short"])}</strong>'
        f'<span class="{h(c["review"]["status"])} row-status">{h(STATUS[c["review"]["status"]])}</span></button></li>'
        for i, c in enumerate(claims))
    panels = ''.join(claim_panel(i, c, requirements) for i, c in enumerate(claims))
    payload = json.dumps(dict(snapshotSha=bundle['snapshotSha'], subject=bundle['subject'],
                              passTrust=t['verdict'] == 'pass', claims=[
                                  {k: c[k] for k in ('name', 'short', 'fingerprint', 'review')} for c in claims
                              ]), ensure_ascii=True).replace('<', r'\u003c').replace('>', r'\u003e').replace('&', r'\u0026')
    surface = t['surface']
    state_why = {'FAIL': 'The proof checks did not pass.',
                 'VERIFIED': 'The proofs passed and all claims have current approvals.',
                 'PROVEN, UNREVIEWED': 'The proofs passed. Review is not complete.'}[r['state']]
    warn = ('<p class="notice">The saved explanation is stale. Check the Lean statement before deciding.</p>'
            if expl and expl['stale'] else '')
    if expl and expl['injection']:
        warn += '<p class="notice">The explanation reports an injection attempt. Treat it as untrusted.</p>'
    evidence = disclosure('Project evidence', f'<ul class="kernels">{kernels}</ul>'
                          f'<p>{h(surface["reviewedOnce"])} lines in the shared basis, reviewed once.</p>'
                          + issue_list(t['issues']))
    return f'''<!doctype html><html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>{h(bundle['title'])} | Review desk</title><style>{(ASSETS / 'desk.css').read_text()}</style></head>
<body><div class="desk">
<header class="mast"><div><p class="product">FVA Review desk</p><h1>{h(bundle['title'])}</h1></div>
<div class="snapshot"><strong>{h(r['state'])}</strong><p>{state_why}</p></div></header>
<section class="replay" aria-label="Verification evidence"><div><span>Trust verdict</span><strong>{h(t['verdict'].upper())}</strong></div>
<div><span>Project review surface</span><strong>{h(surface['lines'])} lines</strong></div>
<div><span>Kernel rechecks</span><strong>{sum(k['status'] == 'accept' for k in t['kernels'])} / {len(t['kernels'])} accepted</strong></div>
{evidence}</section>{warn}
<div class="work">
<aside class="index"><div class="index-head"><h2>Claims</h2><span>{h(r['approved'])} / {h(r['total'])} accepted</span></div>
<nav aria-label="Claim index"><ul>{claim_rows}</ul></nav>
<section class="export"><p id="pending" aria-live="polite">{pending} pending approval</p>
<p id="draft-count" aria-live="polite">No draft decisions</p><button type="button" id="export" disabled>Export receipt</button></section></aside>
<main class="reading"><div id="evidence" class="sheet">{panels or '<p>No claims in this snapshot.</p>'}</div>
<footer class="bar"{'' if claims else ' hidden'}><p class="decision-caption"><strong id="target">{h(claims[0]['short']) if claims else ''}</strong>
<span id="draft-state" aria-live="polite">No draft decision</span></p><label class="note">Note <span>(optional)</span>
<input id="note" type="text" autocomplete="off" placeholder="Reason for this decision"></label>
<div class="actions"><button type="button" id="reject" aria-pressed="false">Reject</button>
<button type="button" id="accept" aria-pressed="false" aria-describedby="blocked">Accept</button></div>
<p id="blocked" class="quiet" hidden></p></footer></main></div></div>
<dialog aria-labelledby="receipt-title"><form method="dialog" class="dialog-head"><h2 id="receipt-title">Export receipt</h2><button>Close</button></form>
<p>This receipt contains only your draft decisions. Exporting does not change the snapshot.</p>
<label for="receipt">Receipt JSON</label><textarea readonly id="receipt" spellcheck="false"></textarea>
<a class="download" download="fva-review-receipt.json">Download JSON</a></dialog>
<script type="application/json" id="bundle">{payload}</script><script>{(ASSETS / 'desk.js').read_text()}</script></body></html>'''
