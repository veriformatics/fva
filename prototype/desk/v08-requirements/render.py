"""Trace each requirement through an advisory assessment to the claims you can review."""

from html import escape
import json
from pathlib import Path

HERE = Path(__file__).parent


def h(x):
    return escape(str(x))


def details(label, body):
    return f'<details><summary>{h(label)}</summary>{body}</details>'


def issue_list(issues):
    lines = [f'{h(i.get("tag", ""))}: {h(i.get("text", ""))}' if isinstance(i, dict) else h(i) for i in issues]
    return '<ul>' + ''.join(f'<li>{line}</li>' for line in lines) + '</ul>' if lines else ''


def examples(rows):
    def cell(x):
        if x is None:
            return '—'
        if isinstance(x, list):
            return ', '.join(map(h, x)) or '—'
        return ('Yes' if x else 'No') if isinstance(x, bool) else h(x)

    cols = [('args', 'Inputs'), ('spec', 'Spec'), ('binary', 'Binary')]
    if any(row.get('holds') is not None for row in rows):
        cols.append(('holds', 'Holds'))
    cols.append(('status', 'Check'))
    head = ''.join(f'<th scope="col">{label}</th>' for _, label in cols)
    body = ''.join('<tr>' + ''.join(f'<td>{cell(row.get(k))}</td>' for k, _ in cols) + '</tr>' for row in rows)
    return details(f'Examples ({len(rows)})', f'<div class="table-wrap" tabindex="0" role="region" aria-label="Example results"><table><thead><tr>{head}</tr></thead><tbody>{body}</tbody></table></div>')


def claim_card(c, i, passing, links):
    review, proof, ex = c['review'], c['proof'], c['explain'] or {}
    catalog, controlled = c['catalog'] or {}, c['controlled'] or {}
    state = review['status']
    saved = {'approved': 'Approved', 'rejected': 'Rejected', 'stale': 'Stale approval', 'unreviewed': 'Not reviewed'}.get(state, state)
    note = (review.get('approval') or {}).get('note')
    saved_note = f'<p class="saved-note"><strong>Saved note:</strong> {h(note)}</p>' if note else ''
    blocked = 'Proof checks failed.' if not passing else 'This claim has no statement fingerprint.' if not c['fingerprint'] else ''
    block_notice = f'<p class="small warning">Accept unavailable: {blocked}</p>' if blocked else ''
    sentence = catalog.get('sentence') or controlled.get('text')
    source = 'Reviewed pattern' if catalog.get('sentence') else 'Controlled language'
    reading = f'<p class="reading">{h(sentence)}</p><p class="small source">{source}</p>' if sentence else ''
    if ex.get('summary'):
        reading += f'<p><strong>Explain:</strong> {h(ex["summary"])}</p>'
    reading = reading or '<p class="small">No plain-English explanation is available.</p>'
    checks = examples(ex['examples']) if ex.get('examples') else ''
    lean = details('Lean statement', f'<pre>{h(c["statement"])}</pre>') if c['statement'] is not None else '<p class="small">Elaborated Lean statement unavailable.</p>'
    intent = details('Claim’s stated intent', f'<p>{h(c["intent"])}</p>') if c.get('intent') else ''
    evidence = ''.join(f'<p><strong>{label}:</strong> {h(", ".join(proof.get(k) or []) or "None recorded")}</p>' for k, label in [('theorems', 'Theorems'), ('witness', 'Witnesses'), ('axioms', 'Axioms')]) + issue_list(proof.get('issues'))
    mapping = ', '.join(f'<a href="#req-{j}">{h(label)}</a>' for j, label in links) if len(links) > 1 else ''
    mapping = f'<p class="small">Mapped to {mapping}</p>' if mapping else ''
    flag = 'warning' if state in ('stale', 'rejected') else ''
    return f'''<article id="claim-{i}" tabindex="-1" class="claim">
<h3>{h(c.get('short') or c['name'])}</h3><p class="meta"><span><strong>Proof:</strong> {h(proof['status'].capitalize())}</span><span class="{flag}"><strong>Review:</strong> {h(saved)}</span></p>
{saved_note}{mapping}{reading}{checks}{lean}{intent}{details('Proof record', evidence)}
<fieldset data-claim="{i}"><legend>New decision <span class="sr">for {h(c['name'])}</span></legend>
<div class="switch"><label><input type="radio" name="decision-{i}" value="accept" {'disabled' if blocked else ''}>Accept</label>
<label><input type="radio" name="decision-{i}" value="reject">Reject</label><button class="clear" type="button" hidden>Clear draft</button></div>{block_notice}
<label class="note" for="note-{i}">Note <span>(optional)</span></label><textarea id="note-{i}" rows="2"></textarea></fieldset></article>'''


def assessment(row, *, orphan=False):
    verdict = row.get('verdict')
    reason = f'<p>{h(row["reason"])}</p>' if row.get('reason') else ''
    label = '<p class="small">Claim assessment</p>' if orphan else '<p class="small mobile-label">Explain’s assessment</p>'
    return f'<div class="assessment">{label}<strong>{h(verdict.capitalize() if verdict else "No assessment")}</strong>{reason}</div>'


def render(bundle: dict) -> str:
    trust, review, ex = bundle['trust'], bundle['review'], bundle['explain'] or {}
    passing = trust['verdict'] == 'pass' and review['state'] != 'FAIL'
    reqs, claims = ex.get('requirements') or [], bundle['claims']
    indices = {c['name']: i for i, c in enumerate(claims)}
    mapped = [list(dict.fromkeys(q['claims'])) for q in reqs]
    links = {i: [] for i in range(len(claims))}
    for j, names in enumerate(mapped):
        for name in names:
            if name in indices:
                links[indices[name]].append((j, reqs[j]['id']))
    used = set()

    def claim(i):
        c = claims[i]
        if i in used:
            return f'<p><a href="#claim-{i}">{h(c.get("short") or c["name"])}</a><br><span class="small">Review this claim at its first requirement.</span></p>'
        used.add(i)
        return claim_card(c, i, passing, links[i])

    rows, gaps = [], 0
    for j, (q, names) in enumerate(zip(reqs, mapped)):
        matched = ''.join(claim(indices[n]) if n in indices else f'<p class="warning">Claim not in snapshot: {h(n)}</p>' for n in names)
        missing = not any(n in indices for n in names)
        gaps += missing
        mark = 'gap' if missing or q.get('verdict') != 'matches' else ''
        alert = '<p class="warning">No claim in this snapshot.</p>' if missing else ''
        rows.append(f'''<section class="record {mark}" aria-labelledby="req-{j}">
<div class="requirement"><h2 id="req-{j}">{h(q['id'])}</h2><p class="req-text">{h(q['text'])}</p></div>
{assessment(q)}<div class="evidence">{alert}{matched}</div></section>''')
    orphans = [i for i in range(len(claims)) if not links[i]]
    if orphans:
        reason = ('The requirements do not name these claims. Review them separately.' if reqs else
                  'No explanation has been saved. This snapshot has no requirement links.' if not ex else
                  'No requirement entries are available in the saved explanation.' if ex.get('requirementsFile') else
                  'The explanation has no requirements file. It compares each claim with its stated intent instead.')
        cards = ''.join(f'<div class="orphan">{assessment(claims[i]["explain"] or {}, orphan=True)}<div class="evidence">{claim(i)}</div></div>' for i in orphans)
        rows.append(f'''<section class="record outside" aria-labelledby="outside-title"><div class="requirement">
<h2 id="outside-title">Claims outside the requirements</h2><p>{reason}</p></div><div class="orphan-list">{cards}</div></section>''')
    if not rows:
        rows.append('<p class="empty">No requirements or claims are listed in this snapshot.</p>')

    state = review['state']
    reason = {'FAIL': 'Proof checks failed. This snapshot cannot be verified.', 'VERIFIED': 'Proof checks passed. All claims have current approval.', 'PROVEN, UNREVIEWED': 'Proof checks passed. Not every claim has current approval.'}.get(state, '')
    notice = 'Explain’s assessments are advisory. They do not record human decisions.'
    if ex.get('stale'):
        notice = 'The saved explanation is stale. Compare the requirements with the current Lean statements. ' + notice
    if ex.get('injection'):
        notice = 'The explanation flagged input injection. Do not rely on its assessments. ' + notice
    columns = '<div class="column-heads" aria-hidden="true"><span>Requirement</span><span>Explain’s assessment</span><span>Claim and review</span></div>' if reqs else ''
    path = f'<p class="small path">{h(ex["requirementsFile"])}</p>' if ex.get('requirementsFile') else ''
    kernels = ''.join(f'<li>{h(k["kernel"])} ({h(k["lineage"])}): {h(k["status"])}</li>' for k in trust['kernels'])
    kernels = f'<ul>{kernels}</ul>' if kernels else '<p>No kernel results were recorded.</p>'
    issues = issue_list(trust['issues']) or '<p>No trust issues were reported.</p>'
    surface = trust['surface']
    audit = details('Proof checks and review surface', f'<div class="audit-body"><p>{h(surface["reviewedOnce"])} shared lines reviewed once.</p>{issues}<p><strong>Kernel results</strong></p>{kernels}</div>')
    title = h(bundle['title'])
    pending = review['total'] - review['approved']
    # Keep snapshot data out of executable script and away from HTML parser control characters.
    data = json.dumps({'subject': bundle['subject'], 'snapshotSha': bundle['snapshotSha'], 'claims': [
        {'claim': c['name'], 'fingerprint': c['fingerprint']} for c in claims
    ]}).replace('<', r'\u003c').replace('>', r'\u003e').replace('&', r'\u0026')
    return f'''<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title} | Requirements register</title><style>{(HERE / 'style.css').read_text()}</style></head><body><main>
<header class="masthead"><div><p class="edition">FVA review desk</p><h1>Requirements register</h1><p class="project">{title}</p></div>
<div class="snapshot{' warning' if not passing else ''}"><p class="small">Snapshot review state</p><p class="state">{h(state)}</p><p class="state-reason">{reason}</p></div></header>
<div class="proofbar"><p><strong>Trust {h(trust['verdict'].upper())}</strong><span aria-hidden="true"> / </span> {h(surface['lines'])} lines to review</p>{audit}</div>
<section class="trace" aria-label="Requirement coverage"><dl class="counts">
<div><dt>Requirements</dt><dd>{len(reqs)}</dd></div><div><dt>Claims mapped</dt><dd>{len(claims) - len(orphans)}</dd></div>
<div class="{'warning' if gaps else ''}"><dt>Without claims</dt><dd>{gaps}</dd></div><div class="{'warning' if orphans else ''}"><dt>Claims outside</dt><dd>{len(orphans)}</dd></div></dl>
{path}<p class="notice{' warning' if ex.get('stale') or ex.get('injection') else ''}">{notice}</p>{columns}{''.join(rows)}</section>
<section class="receipt" aria-labelledby="receipt-title"><h2 id="receipt-title">Review receipt</h2>
<p>Export your new decisions for this snapshot. Exporting does not change the saved review state.</p>
<p><strong>{h(pending)} of {h(review['total'])} pending approval in snapshot.</strong> <span id="count" aria-live="polite">0 new decisions.</span></p>
<button id="export" type="button" disabled>Export receipt</button><div id="receipt-output" hidden>
<label for="receipt-json">Receipt JSON (select and copy)</label><textarea id="receipt-json" rows="8" readonly></textarea></div></section>
</main><script id="snapshot-data" type="application/json">{data}</script><script>{(HERE / 'desk.js').read_text()}</script></body></html>'''
