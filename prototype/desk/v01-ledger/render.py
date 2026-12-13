"""An accounting ledger aligns recorded marks, proof checks, claim language and fresh decisions in ruled rows with inline working papers."""

from html import escape
from pathlib import Path

HERE = Path(__file__).resolve().parent


def h(value):
    return escape(str(value), quote=True)


def disclosure(title, body, cls="working"):
    return f'<details class="{cls}"><summary>{h(title)}</summary><div class="inside">{body}</div></details>'


def labeled(label, text):
    return f'<p><strong>{h(label)}:</strong> {h(text)}</p>' if text else ''


def issue_list(issues):
    if not issues:
        return ''
    def item(issue):
        if isinstance(issue, dict):
            return f'{h(issue["tag"])}: {h(issue["text"])}'
        return h(issue)
    return '<ul>' + ''.join(f'<li>{item(issue)}</li>' for issue in issues) + '</ul>'


def evidence(bundle):
    trust = bundle['trust']
    surface = trust['surface']
    kernels = '; '.join(f'{k["kernel"]}: {k["status"]}' for k in trust['kernels']) or 'No kernel results'
    caption = f'{surface["lines"]} lines to review / {surface["reviewedOnce"]} lines reviewed once'
    verdict = trust['verdict'].upper()
    return (f'<div class="evidence"><p><strong>Trust {h(verdict)}</strong></p>'
            f'<p>{h(caption)}</p><p>{h(kernels)}</p></div>'
            + issue_list(trust['issues']))


def examples(rows):
    if not rows:
        return ''
    def cell(val):
        if val is None:
            return 'Not available'
        return h(', '.join(str(item) for item in val) if isinstance(val, list) else val)
    keys = ('args', 'spec', 'binary', 'holds', 'status')
    headings = ('Arguments', 'Spec result', 'Binary result', 'Condition holds', 'Status')
    head = ''.join(f'<th scope="col">{title}</th>' for title in headings)
    body = ''.join('<tr>' + ''.join(f'<td>{cell(row.get(key))}</td>' for key in keys) + '</tr>' for row in rows)
    return (f'<div class="table-scroll" tabindex="0" role="region" aria-label="Examples table">'
            f'<table><caption>Examples</caption><thead><tr>{head}</tr></thead><tbody>{body}</tbody></table></div>')


def claim_row(claim, idx, trust_pass):
    review = claim['review']
    status = review['status']
    mark = {'approved': '✓ Approved', 'rejected': '× Rejected', 'stale': '△ Stale',
            'unreviewed': '○ Unreviewed'}[status]
    fingerprint = claim['fingerprint'] or ''
    disabled = not (trust_pass and fingerprint)
    block = ('Trust failed' if not trust_pass else 'No claim fingerprint') if disabled else ''
    proof = claim['proof']
    ex, catalog, controlled = claim['explain'], claim['catalog'], claim['controlled']
    if catalog:
        sentence, source = catalog['sentence'], 'Catalog sentence'
    elif controlled['supported']:
        sentence, source = controlled['text'], 'Controlled language'
    else:
        sentence, source = (ex.get('summary') if ex else None) or claim['intent'], 'Explanation' if ex and ex.get('summary') else 'Stated intent'
    details = labeled('Stated intent', claim['intent'])
    if ex:
        details += labeled('Plain-English explanation', ex.get('summary'))
        details += labeled('Intent check', ': '.join(filter(None, (ex.get('verdict'), ex.get('reason')))))
    if catalog:
        details += labeled('Catalog pattern', catalog['pattern'])
    if controlled['supported']:
        if source != 'Controlled language':
            details += labeled('Controlled language', controlled['text'])
    else:
        details += labeled('Controlled language unavailable', controlled.get('reason'))
    if review['approval']:
        approval = review['approval']
        details += labeled('Recorded note', approval.get('note'))
        details += labeled('Recorded by', approval.get('reviewer'))
        details += labeled('Recorded at', approval.get('at'))
    details += issue_list(proof['issues'])
    details += labeled('Theorems', '; '.join(proof['theorems']))
    details += labeled('Witnesses', '; '.join(proof['witness']))
    details += labeled('Axioms', '; '.join(proof['axioms']))
    if ex:
        details += examples(ex.get('examples'))
    statement = claim['statement']
    details += (disclosure('Lean statement', f'<pre>{h(statement)}</pre>', 'statement') if statement else
                '<p>No elaborated Lean statement in this snapshot.</p>')
    acc = f'<input type="radio" name="decision-{idx}" value="accept" {"disabled" if disabled else ""}> Accept'
    rej = f'<input type="radio" name="decision-{idx}" value="reject"> Reject'
    return f'''<article class="entry" aria-labelledby="claim-{idx}" data-claim="{h(claim['name'])}"
 data-fingerprint="{h(fingerprint)}" data-recorded="{h(status)}">
 <div class="mark mark-{status}">{mark}</div>
 <div class="proof"><span class="mobile">Proof: </span>{h(proof['status'][:1].upper() + proof['status'][1:])}</div>
 <div class="claim"><h3 id="claim-{idx}">{h(claim['short'])}</h3>
 <p>{h(sentence or 'No plain-language sentence in this snapshot.')}</p>
 <span class="source">{h(source)}</span></div>
 <div class="decision"><fieldset><legend class="sr">New decision for {h(claim['short'])}</legend>
 <label>{acc}</label><label>{rej}</label></fieldset>
 {f'<p class="block">Accept unavailable: {h(block)}</p>' if block else ''}
 <button type="button" class="clear" hidden>Clear decision</button></div>
 {disclosure('Evidence and note', details + f'<label class="note" for="note-{idx}">Note for this receipt</label><textarea id="note-{idx}" class="claim-note" rows="2"></textarea>')}
 </article>'''


def render(bundle):
    trust_pass = bundle['trust']['verdict'] == 'pass'
    review, explain = bundle['review'], bundle['explain']
    title = h(bundle['title'] or bundle['subject'])
    state = review['state']
    why = {'FAIL': 'Trust checks failed. This snapshot cannot be approved.',
           'PROVEN, UNREVIEWED': 'Trust checks passed. Not every claim has a current approval.',
           'VERIFIED': 'Trust checks passed. Every claim has a current approval.'}[state]
    notice = ''
    if not explain:
        notice = '<p class="notice">No saved explanation is available for this snapshot.</p>'
    elif explain['stale'] or explain['injection']:
        warnings = []
        if explain['stale']:
            warnings.append('The saved explanation is stale.')
        if explain['injection']:
            warnings.append('The explanation reported possible prompt injection.')
        notice = '<p class="notice">' + ' '.join(warnings) + '</p>'
    rows = ''.join(claim_row(c, i, trust_pass) for i, c in enumerate(bundle['claims']))
    style = (HERE / 'ledger.css').read_text(encoding='utf-8')
    script = (HERE / 'receipt.js').read_text(encoding='utf-8')
    pending = sum(c['review']['status'] in ('unreviewed', 'stale') for c in bundle['claims'])
    return f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title} | Review ledger</title><style>{style}</style></head>
<body><main data-snapshot="{h(bundle['snapshotSha'])}" data-subject="{h(bundle['subject'])}">
<header class="spine"><div><p>Review ledger</p><h1>{title}</h1></div>
<div class="balance"><p>Recorded balance</p><p><strong>{h(review['approved'])}</strong> / {h(review['total'])} approved</p></div></header>
<section aria-labelledby="state"><div class="state"><h2 id="state">{h(state)}</h2><p>{why}</p></div>
{evidence(bundle)}{notice}</section>
<section class="ledger" aria-labelledby="claims-title">
<div class="ledger-title"><h2 id="claims-title">Claim register</h2><p>New decisions do not change this snapshot.</p></div>
<div class="column-head" aria-hidden="true"><span>Recorded mark</span><span>Proof</span><span>Claim</span><span>New decision</span></div>
{rows or '<p class="empty">There are no claims in this snapshot.</p>'}
</section>
<section class="receipt" aria-labelledby="receipt-heading"><div><h2 id="receipt-heading">Review receipt</h2>
<p id="tally" role="status">{pending} pending / 0 new decisions</p></div>
<div class="receipt-tools"><button type="button" id="export" disabled>Export receipt</button></div>
<p class="receipt-hint">Only new decisions go in the receipt. Export it before closing this page.</p>
<div id="receipt-output" hidden><label for="receipt-json">Receipt JSON</label>
<textarea id="receipt-json" readonly rows="8" spellcheck="false"></textarea>
<button type="button" id="copy">Copy JSON</button><a id="download" download="fva-review-receipt.json">Download JSON</a>
<p id="copy-status" role="status"></p></div></section>
</main><script>{script}</script></body></html>'''
