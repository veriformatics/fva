"""A keyboard-first review console that advances through claims with terminal commands."""
import json
from html import escape
from pathlib import Path

HERE = Path(__file__).resolve().parent
REVIEW = {"unreviewed": "Pending", "approved": "Accepted", "rejected": "Rejected", "stale": "Stale"}


def e(value):
    return escape(str(value))


def details(label, content):
    return f'<details><summary>{e(label)}</summary><div class="detail">{content}</div></details>'


def issues(items):
    return ('<ul class="warnings">' + ''.join(
        f'<li>{e(i.get("tag", ""))} {e(i["text"])}</li>' if isinstance(i, dict) else f'<li>{e(i)}</li>'
        for i in items) + '</ul>') if items else ''


def examples(rows):
    if not rows:
        return ''
    def cell(value):
        return '—' if value is None else e(json.dumps(value, ensure_ascii=False))
    labels = ('Inputs', 'Spec', 'Binary', 'Holds', 'Check')
    fields = ('args', 'spec', 'binary', 'holds', 'status')
    head = ''.join(f'<th scope="col">{label}</th>' for label in labels)
    body = ''.join('<tr>' + ''.join(
        f'<td>{cell(row.get(key)) if key != "status" else e(row[key])}</td>' for key in fields) + '</tr>'
        for row in rows)
    table = f'<table aria-label="Examples"><thead><tr>{head}</tr></thead><tbody>{body}</tbody></table>'
    return details(f'Examples ({len(rows)})', f'<div class="table" tabindex="0" aria-label="Example results">{table}</div>')


def claim_panel(claim, i, requirements, fail):
    proof, explain = claim['proof'], claim['explain']
    catalog, controlled = claim['catalog'], claim['controlled']
    review, statement = claim['review'], claim['statement']
    approval = review['approval']
    recorded = '' if not approval else f'<p class="recorded">Recorded note: {e(approval["note"] or "None")}</p>'
    if catalog:
        meaning = f'<h3>Catalog claim</h3><p class="meaning">{e(catalog["sentence"])}</p>'
    elif controlled['supported']:
        meaning = f'<h3>Controlled language</h3><p class="meaning">{e(controlled["text"])}</p>'
    else:
        meaning = ''
    explanation = ''
    if explain:
        summary = f'<p>{e(explain["summary"])}</p>' if explain['summary'] else ''
        reason = f'<p>{e(explain["verdict"])}: {e(explain["reason"])}</p>' if explain['verdict'] else ''
        explanation = f'<div class="explanation"><h3>Plain-English explanation (advisory)</h3>{summary}{reason}</div>'
    else:
        explanation = '<p class="muted">No saved explanation.</p>'
    req = ''.join(f'<p><strong>{e(r["id"])}: {e(r["verdict"])}</strong> {e(r["text"])}</p><p>{e(r["reason"])}</p>'
                  for r in requirements if claim['name'] in r['claims'])
    proof_detail = ''.join(f'<p><strong>{label}:</strong> {e(", ".join(proof[key]) or "None")}</p>'
                           for key, label in [('theorems', 'Theorems'), ('axioms', 'Axioms'), ('witness', 'Witnesses')])
    if proof['domain']:
        proof_detail += f'<p><strong>Input domain</strong></p><pre>{e(proof["domain"])}</pre>'
    lock = ('This snapshot failed its trust checks.' if fail else
            'This claim has no fingerprint.' if not claim['fingerprint'] else '')
    hidden = ' hidden' if i else ''
    inactive = ' disabled' if lock else ''
    short = claim['short'] or claim['name']
    return f'''<article id="claim-{i}" aria-labelledby="claim-title-{i}"{hidden}>
      <header class="claim-header"><p class="muted identity">{e(claim["name"])}</p>
      <h2 tabindex="-1" id="claim-title-{i}">{e(short)}</h2>
      <p>Proof: <strong>{e(proof['status'])}</strong> <span class="separator">/</span>
      Recorded review: <strong>{REVIEW[review['status']]}</strong></p>{recorded}</header>
      {issues(proof['issues'])}{meaning}{explanation}
      <div class="evidence">{examples(explain['examples']) if explain else ''}
      {details('Lean statement', f'<pre>{e(statement)}</pre>' if statement is not None else '<p>No elaborated statement in this snapshot.</p>')}
      {details('Intent and requirements', f'<p>{e(claim["intent"])}</p>{req}')}
      {details('Proof details', proof_detail)}</div>
      <div class="decide"><h3>Draft decision</h3>
      <div class="actions"><button type="button" data-decision="accept" aria-pressed="false"{inactive}>Accept</button>
      <button type="button" data-decision="reject" aria-pressed="false">Reject</button>
      <button type="button" data-clear disabled>Clear decision</button></div>
      {f'<p class="warnings">Cannot accept. {e(lock)}</p>' if lock else ''}
      <label for="note-{i}">Note <span class="muted">(optional)</span></label>
      <textarea id="note-{i}" rows="2" placeholder="Add context for your decision"></textarea></div>
    </article>'''


def render(bundle):
    title, claims, trust = bundle['title'], bundle['claims'], bundle['trust']
    review, explain = bundle['review'], bundle['explain']
    fail = trust['verdict'] == 'fail'
    kernels = ', '.join(f'{k["kernel"]}: {k["status"]} ({k["lineage"]})' for k in trust['kernels'])
    reason = {
        'FAIL': 'The trust checks failed. You cannot accept a claim in this snapshot.',
        'PROVEN, UNREVIEWED': 'The proofs passed. The snapshot does not have a current approval for every claim.',
        'VERIFIED': 'The proofs passed and a reviewer approved every claim in this snapshot.',
    }[review['state']]
    facts = f'<p>Reviewed once in FVA: {e(trust["surface"]["reviewedOnce"])} lines.</p>'
    facts += ''.join(f'<p>{e(m["module"])}: {e(m["lines"])} lines</p>' for m in trust['surface']['modules'])
    c = trust['canaries']
    facts += f'<p>Canaries: {e(c["set"])} known false proofs; {e(c["runs"])} runs; {e(c["accepted"])} accepts.</p>'
    facts += f'<p>Snapshot: {e(bundle["snapshotSha"])}</p>'
    for a in bundle['artifacts']:
        facts += f'<p>{e(a["path"])} ({e(a["bytes"])} bytes, link {"passed" if a["linkOk"] else "failed"})<br>SHA-256: {e(a["sha256"])}</p>'
    warnings = issues(trust['issues'])
    if explain and explain['stale']:
        warnings += '<p class="warnings">The saved explanation is stale.</p>'
    if explain:
        warnings += issues(explain['injection'])
    queue = ''.join(
        f'<li><button type="button" aria-controls="claim-{i}" aria-current="{"true" if not i else "false"}">'
        f'<span class="cursor" aria-hidden="true"></span><span class="short">{e(c["short"] or c["name"])}</span>'
        f'<span class="marker">{REVIEW[c["review"]["status"]]}</span></button></li>' for i, c in enumerate(claims))
    panels = ''.join(claim_panel(c, i, explain['requirements'] if explain else [], fail) for i, c in enumerate(claims))
    data = {'snapshotSha': bundle['snapshotSha'], 'subject': bundle['subject'],
            'claims': [{k: c[k] for k in ('name', 'fingerprint')} | {'status': c['review']['status']} for c in claims]}
    # JSON inside a raw-text script element: escaping '&lt;' with HTML entities would change values.
    payload = json.dumps(data).replace('&', '\\u0026').replace('<', '\\u003c').replace('>', '\\u003e')
    commands = ''.join(f'<button type="button" data-key="{k}" aria-keyshortcuts="{k.upper()}"><kbd>{k}</kbd> {label}</button>'
                       for k, label in [('j', 'Next'), ('k', 'Previous'), ('a', 'Accept'), ('r', 'Reject'),
                                        ('n', 'Note'), ('e', 'Export')])
    pending = sum(c['review']['status'] in ('unreviewed', 'stale') for c in claims)
    css = (HERE / 'desk.css').read_text()
    js = (HERE / 'desk.js').read_text()
    return f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>{e(title)} | FVA review desk</title><style>{css}</style></head><body>
<main id="console"><header class="project">
<p class="brand">fva <span class="separator">/</span> review desk</p>
<h1>{e(title)}</h1>
<p class="state {'warnings' if fail else ''}">{e(review['state'])}</p><p class="state-reason">{reason}</p>
<div class="facts"><p>Trust: <strong>{e(trust['verdict'].upper())}</strong></p><p>Review surface: {e(trust['surface']['lines'])} lines</p>
<p>Approved in snapshot: {e(review['approved'])}/{e(review['total'])}</p></div>
<p class="kernels">Kernels: {e(kernels or 'None reported')}</p>{warnings}
{details('Snapshot details', facts)}</header>
<nav class="commands" aria-label="Review commands">{commands}</nav>
<div class="workspace"><aside class="queue" aria-label="Claim queue">
<h2>Claim queue</h2><p id="pending" role="status">{pending} pending / {len(claims)} claims</p>
<ol>{queue}</ol><p class="key-help">Use the command keys when focus is in the desk. They do not run while you type in a note. Press Esc to leave the note.</p>
<label class="key-toggle"><input type="checkbox" id="shortcuts" checked> Letter shortcuts</label></aside>
<section class="worksheet" aria-label="Current claim">{panels or '<p>This snapshot has no claims.</p>'}</section></div>
<p class="sr-only" id="announcement" role="status"></p></main>
<dialog id="receipt" aria-labelledby="receipt-title"><h2 id="receipt-title">Export receipt</h2>
<p id="receipt-count"></p><label for="receipt-json">Receipt JSON</label>
<textarea id="receipt-json" readonly rows="10"></textarea>
<div class="actions"><button type="button" id="download">Download JSON</button>
<button type="button" id="copy">Copy JSON</button><form method="dialog"><button>Close</button></form></div>
<p id="copy-result" role="status"></p></dialog>
<script type="application/json" id="snapshot-data">{payload}</script><script>{js}</script></body></html>'''
