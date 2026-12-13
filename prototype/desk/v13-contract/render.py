"""Review the program as an agreement: initial or strike each clause, then export the marked copy."""

import json
from html import escape
from pathlib import Path

HERE = Path(__file__).parent


def h(value):
    return escape(str(value))


def details(label, body):
    return f'<details><summary>{h(label)}</summary><div class="detail">{body}</div></details>'


def item_list(items):
    return '<ul>' + ''.join(f'<li>{h(item)}</li>' for item in items) + '</ul>'


def examples(rows):
    def fmt(value):
        return 'Not reported' if value is None else h(json.dumps(value, ensure_ascii=False))

    cells = ''.join(
        '<tr>' + ''.join(f'<td>{fmt(row.get(k))}</td>' for k in ('args', 'spec', 'binary', 'holds'))
        + f'<td>{h(row["status"])}</td></tr>' for row in rows
    )
    return ('<div class="tablewrap" tabindex="0" role="region" aria-label="Examples table">'
            '<table><thead><tr><th scope="col">Input</th><th scope="col">Spec</th>'
            '<th scope="col">Binary</th><th scope="col">Holds</th><th scope="col">Check</th>'
            f'</tr></thead><tbody>{cells}</tbody></table></div>')


def clause(c, n, failed, explain):
    proof, review = c['proof'], c['review']
    number = f'{n:02}'
    status = {'approved': 'Accepted', 'rejected': 'Rejected', 'stale': 'Stale mark',
              'unreviewed': 'Unreviewed'}[review['status']]
    historical = f'<p class="prior">On record: <strong>{status}</strong>'
    if (a := review.get('approval')) is not None:
        if a.get('note'):
            historical += f'<br>{h(a["note"])}'
        if review['status'] == 'stale':
            historical += '<br>This mark is for an earlier fingerprint.'
    historical += '</p>'
    cat, control, e = c.get('catalog'), c.get('controlled') or {}, c.get('explain') or {}
    wording, label = None, None
    if cat and cat.get('sentence'):
        wording, label = cat['sentence'], f'Reviewed pattern: {cat["pattern"]}'
    elif control.get('supported'):
        wording, label = control['text'], 'Controlled-language clause'
    else:
        wording = e.get('summary') or c.get('intent')
        label = 'Plain-English explanation' if e.get('summary') else 'Stated intent'
    term = (f'<p class="role">{h(label)}</p><p class="wording">{h(wording)}</p>' if wording else
            '<p class="wording">No plain-language clause is available for this claim.</p>')
    if e.get('summary') and wording == e['summary'] and explain.get('stale'):
        term += '<p class="prior">This explanation is stale. Check the current Lean statement.</p>'
    supplements = []
    if e.get('summary') and e['summary'] != wording:
        supplements.append(f'<p><strong>Plain-English explanation:</strong> {h(e["summary"])}</p>')
    if e.get('reason'):
        supplements.append(f'<p><strong>Intent check ({h(e.get("verdict", ""))}):</strong> {h(e["reason"])}</p>')
    if cat and control.get('supported'):
        supplements.append(f'<p><strong>Controlled-language version:</strong> {h(control["text"])}</p>')
    if c.get('intent') and c['intent'] != wording:
        supplements.append(f'<p><strong>Stated intent:</strong> {h(c["intent"])}</p>')
    if e.get('examples'):
        supplements.append(examples(e['examples']))
    statement = (f'<pre>{h(c["statement"])}</pre>' if c.get('statement') else
                 '<p>The snapshot has no elaborated statement for this clause.</p>')
    evidence = details('Lean statement', statement)
    if supplements:
        evidence = details('Explanation and examples' if e.get('examples') else 'Explanation and intent',
                           ''.join(supplements)) + evidence
    if proof.get('issues'):
        evidence = f'<p><strong>Proof issues</strong></p>{item_list(f'[{i["tag"]}] {i["text"]}' for i in proof["issues"])}' + evidence
    blocked = ('Acceptance is unavailable because the proof check failed.' if failed else
               'Acceptance is unavailable because this clause has no fingerprint.' if not c.get('fingerprint') else '')
    warning = f'<p class="prior">{blocked}</p>' if blocked else ''
    disabled = ' disabled' if blocked else ''
    initial = 'true' if review['status'] in {'unreviewed', 'stale'} else 'false'
    data = h(json.dumps({'claim': c['name'], 'fingerprint': c.get('fingerprint')}))
    return f'''
      <article class="clause" data-binding="{data}" data-pending="{initial}" aria-labelledby="clause-{n}">
        <div class="folio" aria-hidden="true">§ {number}</div>
        <div class="clause-body">
          <header class="clause-head"><h3 id="clause-{n}"><span class="sr">Clause {number}: </span>{h(c['short'])}</h3>
            <span class="proof">Proof: <strong>{h(proof['status'])}</strong></span></header>
          {term}{evidence}
          <fieldset><legend>Your mark for clause {number}</legend>
          <div class="mark">
            {historical}
            <div class="signing">
              <label for="note-{n}">Note (optional)</label><textarea id="note-{n}" rows="1"></textarea>
              <div class="stamps">
                <button type="button" data-decision="accept" aria-pressed="false"{disabled}>Accept</button>
                <button type="button" data-decision="reject" aria-pressed="false">Reject</button>
                <output aria-live="polite" class="mark-state"></output>
              </div>
              {warning}
            </div>
          </div></fieldset>
        </div>
      </article>'''


def render(b: dict) -> str:
    trust, review, ex = b['trust'], b['review'], b.get('explain') or {}
    surface = trust['surface']
    failed = trust['verdict'] == 'fail' or review['state'] == 'FAIL'
    state_help = {
        'FAIL': 'The proof check failed. You can reject clauses, but cannot accept them.',
        'PROVEN, UNREVIEWED': 'The proofs check. Full human approval is not on record.',
        'VERIFIED': 'The proofs check. Every current clause has a recorded approval.',
    }[review['state']]
    kernels = ', '.join(f'{x["kernel"]}: {x["status"]}' for x in trust['kernels'])
    issues = ('<p>No proof issues reported.</p>' if not trust['issues'] else
              item_list(f'[{i["tag"]}] {i["text"]}' for i in trust['issues']))
    artifacts = ''.join(
        f'<p><strong>{h(a["path"])}</strong><br>{h(a["bytes"])} bytes; '
        f'{"link confirmed" if a.get("linkOk") else "link not confirmed"}<br>SHA-256: {h(a["sha256"])}</p>'
        for a in b['artifacts'])
    schedules = details('Schedule A: proof and artifact record', f'{issues}{artifacts}'
                        f'<p>Snapshot SHA-256: {h(b["snapshotSha"])}</p>')
    reqs = ''.join(f'<p><strong>{h(r["id"])}: {h(r["verdict"])}</strong><br>{h(r["text"])}'
                   f'<br>{h(r["reason"])}</p>' for r in ex.get('requirements', []))
    schedules += details('Schedule B: requirements and Lean source',
                         (reqs or '<p>No requirements file in this snapshot.</p>') +
                         f'<p><strong>{h(b["specFile"])}</strong></p><pre>{h(b["specSource"])}</pre>')
    notices = []
    if not b.get('explain'):
        notices.append('No explanation is available for this snapshot.')
    if ex.get('stale'):
        notices.append('The saved explanation is stale. Check the current Lean statements.')
    if ex.get('injection'):
        notices.append('The explanation reports untrusted instructions. Do not rely on it.')
    notices = ''.join(f'<p class="notice">{s}</p>' for s in notices)
    clauses = ''.join(clause(c, n, failed, ex) for n, c in enumerate(b['claims'], 1))
    clauses = clauses or '<p>This snapshot contains no claims.</p>'
    pending = sum(c['review']['status'] in {'stale', 'unreviewed'} for c in b['claims'])
    binding = h(json.dumps({'snapshotSha': b['snapshotSha'], 'subject': b['subject']}))
    return f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>{h(b['title'])} | Review agreement</title><style>{(HERE / 'desk.css').read_text()}</style></head>
<body><main data-receipt="{binding}">
<header class="cover">
  <div class="cover-id"><span>FVA</span><span>Software assurance agreement</span></div>
  <h1>{h(b['title'])}</h1>
</header>
<section class="docket" aria-label="Snapshot status">
  <dl class="facts"><div><dt>Proof check</dt><dd>{h(trust['verdict'].upper())}</dd></div>
  <div><dt>Review status</dt><dd>{h(review['state'])}</dd></div>
  <div><dt>Approvals on record</dt><dd>{h(review['approved'])} of {h(review['total'])}</dd></div></dl>
  <p>{state_help}</p>
  <p class="meta">{h(surface['lines'])} project lines to review; {h(surface['reviewedOnce'])} base lines reviewed separately.</p>
  <p class="meta">Kernels: {h(kernels or 'none reported')}</p>
  {issues if failed else ''}{notices}{schedules}
</section>
<section aria-labelledby="clauses"><h2 id="clauses">Terms for review</h2>
<p class="instructions">Accept if the clause says what the program should do. Reject if it does not. You can add a note to either mark.</p>
{clauses}</section>
<section class="execution" aria-labelledby="execution">
  <h2 id="execution">Record your marks</h2>
  <p>Export a receipt for this exact snapshot. It contains only marks you make here. It does not change the review record until you apply it.</p>
  <div class="execution-line"><p class="tally" aria-live="polite"><span id="pending">{pending}</span> pending review; <span id="drafts">0</span> marked here.</p>
  <button class="export" type="button" id="export" disabled>Export receipt</button></div>
  <div id="receipt" hidden><label for="receipt-json">Receipt JSON</label>
  <textarea id="receipt-json" rows="8" readonly></textarea>
  <button type="button" id="copy">Copy JSON</button><span id="export-state" role="status"></span></div>
</section>
</main><script>{(HERE / 'desk.js').read_text()}</script></body></html>'''
