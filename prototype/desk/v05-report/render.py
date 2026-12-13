"""A printed verification audit pairs numbered evidence sections with a right-margin decision for each claim."""
from html import escape
from pathlib import Path


def esc(value):
    return escape(str(value), quote=True)


def details(label, content):
    return f'<details><summary>{esc(label)}</summary>{content}</details>'


def pre(value):
    return f'<pre>{esc(value)}</pre>'


def table(headers, rows):
    head = ''.join(f'<th scope="col">{esc(h)}</th>' for h in headers)
    body = ''.join('<tr>' + ''.join(f'<td>{esc(x)}</td>' for x in row) + '</tr>' for row in rows)
    return f'<table><thead><tr>{head}</tr></thead><tbody>{body}</tbody></table>'


def section(number, title, body, margin='', attrs=''):
    return f'''<section class="report-row" id="section-{number}" {attrs}>
    <div class="section-text"><h2><span class="index">{number:02}</span>{esc(title)}</h2>{body}</div>
    {margin}</section>'''


def examples_html(examples):
    if not examples:
        return '<p class="quiet">No examples in this snapshot.</p>'

    def values(items):
        if items is None:
            return 'Not available'
        return ', '.join(map(str, items)) if isinstance(items, list) else str(items)

    def row(example):
        holds = example.get('holds')
        return (values(example.get('args')), values(example.get('spec')), values(example.get('binary')),
                str(example['status']) + ('' if holds is None else ('; holds' if holds else '; does not hold')))

    return details(f'Examples ({len(examples)})', table(('Inputs', 'Spec', 'Binary', 'Check'), map(row, examples)))


def issues_html(issues):
    return '<ul>' + ''.join(f'<li><b>{esc(i["tag"])}</b> {esc(i["text"])}</li>' for i in issues) + '</ul>'


def claim_section(c, i, fail):
    proof = c['proof']
    explain = c['explain']
    catalog = c['catalog']
    ctrl = c['controlled']
    review = c['review']
    approval = review['approval']
    scope = f'<p class="proof">Proof: <strong>{esc(proof["status"])}</strong></p>'
    if catalog:
        scope += f'<p class="finding">{esc(catalog["sentence"])}</p><p class="quiet">Reviewed pattern: {esc(catalog["pattern"])}</p>'
    elif ctrl['supported']:
        scope += f'<p class="finding">{esc(ctrl["text"])}</p><p class="quiet">Controlled-language statement</p>'
    else:
        scope += f'<p class="quiet">No controlled-language statement: {esc(ctrl["reason"])}</p>'
    if c['intent']:
        scope += f'<p><b>Stated intent.</b> {esc(c["intent"])}</p>'
    if explain:
        if explain['summary']:
            scope += f'<p><b>Plain-English explanation.</b> {esc(explain["summary"])}</p>'
        if explain['verdict']:
            scope += f'<p><b>Intent check: {esc(explain["verdict"])}</b>. {esc(explain["reason"])}</p>'
        if explain['serves']:
            scope += f'<p class="quiet">Requirements: {esc(", ".join(explain["serves"]))}</p>'
        scope += examples_html(explain['examples'])
    else:
        scope += '<p class="quiet">No saved explanation or examples.</p>'
    if c['statement']:
        scope += details('Lean statement', pre(c['statement']))
    else:
        scope += '<p class="quiet">No elaborated Lean statement in this snapshot.</p>'
    fields = (('Theorems', ', '.join(proof['theorems'])), ('Axioms', ', '.join(proof['axioms'])),
              ('Witnesses', ', '.join(proof['witness'])), ('Input domain', proof['domain']),
              ('Claim fingerprint', c['fingerprint']))
    evidence = ''.join(f'<dt>{label}</dt><dd>{esc(value)}</dd>' for label, value in fields if value)
    if evidence:
        scope += details('Proof references', '<dl>' + evidence + '</dl>')
    if proof['issues']:
        scope += issues_html(proof['issues'])

    disposition = {'unreviewed': 'Not reviewed', 'approved': 'Accepted',
                   'rejected': 'Rejected', 'stale': 'Earlier decision is stale'}[review['status']]
    prior = f'<p class="recorded">On record: <strong>{disposition}</strong></p>'
    if approval:
        if approval.get('note'):
            prior += f'<p class="record-note">{esc(approval["note"])}</p>'
        prior += details('Decision record', f'<p>{esc(approval["reviewer"])}<br>{esc(approval["at"])}</p>')
    disabled = fail or not c['fingerprint']
    why = ('Acceptance requires a passing trust verdict.' if fail else
           'Acceptance requires a claim fingerprint.' if disabled else '')
    margin = f'''<aside class="margin">
      {prior}
      <p class="draft-print" hidden></p>
      <fieldset class="draft-controls">
        <legend>New decision</legend>
        <div class="choices">
          <label><input type="radio" name="decision-{i}" value="accept" {'disabled' if disabled else ''}> Accept</label>
          <label><input type="radio" name="decision-{i}" value="reject"> Reject</label>
        </div>
        {'<p class="quiet">'+why+'</p>' if why else ''}
        <label for="note-{i}">Note <span class="quiet">(optional)</span></label>
        <textarea id="note-{i}" rows="2"></textarea>
        <button type="button" class="clear" hidden>Clear draft</button>
      </fieldset>
    </aside>'''
    attrs = f'data-claim="{esc(c["name"])}" data-fingerprint="{esc(c["fingerprint"] or "")}"'
    return section(i, f'Claim: {c["short"]}', scope, margin, attrs)


def render(bundle):
    trust = bundle['trust']
    surface = trust['surface']
    review = bundle['review']
    explain = bundle['explain']
    claims = bundle['claims']
    fail = trust['verdict'] == 'fail'
    status_text = {
        'FAIL': 'The trust check failed. The report cannot accept claims from this snapshot.',
        'PROVEN, UNREVIEWED': 'The proofs passed. Not every claim has a current human approval.',
        'VERIFIED': 'The proofs passed and every claim has a current human approval.',
    }[review['state']]
    summary = f'''<div class="stamp"><span>Snapshot verdict</span><strong>{esc(review['state'])}</strong></div>
    <p class="finding">{status_text}</p>
    <p><b>{esc(review['approved'])} of {esc(review['total'])}</b> claims accepted on record.
    Review what each claim says, not only whether its proof passed.</p>'''
    rail = f'''<aside class="margin summary-margin">
    <div class="screen-only"><p class="recorded">Review receipt</p>
    <p id="pending" role="status">{len(claims)} pending in this session</p>
    <button id="export" disabled>Export receipt</button>
    <p class="quiet">Drafts stay on this page until exported. Existing decisions are not copied into the receipt.</p>
    <div id="receipt" hidden><label for="receipt-json">Receipt JSON</label>
      <textarea id="receipt-json" readonly rows="6"></textarea>
      <a id="download" download="fva-review-receipt.json">Download JSON</a>
    </div></div></aside>'''
    reviewed_once = surface['reviewedOnce']
    base = (f'The shared specification has {esc(reviewed_once)} lines reviewed once for all projects.'
            if reviewed_once is not None else 'No shared specification line count was reported.')
    evidence = f'''<p><strong>Trust verdict: {esc(trust['verdict'].upper())}.</strong></p>
    {issues_html(trust['issues']) if trust['issues'] else '<p>No trust issues reported.</p>'}
    <p><strong>{esc(surface['lines'])} lines</strong> in the project review surface.
    {base}</p>'''
    if surface['modules']:
        evidence += details('Review surface by module', table(('Module', 'Lines'),
                            ((module['module'], module['lines']) for module in surface['modules'])))
    if trust['kernels']:
        evidence += table(('Kernel', 'Lineage', 'Result'),
                          ((kernel['kernel'], kernel['lineage'], kernel['status']) for kernel in trust['kernels']))
    else:
        evidence += '<p>No kernel results in this snapshot.</p>'
    if bundle['artifacts']:
        artifacts = '<dl>' + ''.join(
            f'<dt>{esc(a["path"])}</dt><dd>{esc(a["bytes"])} bytes; '
            f'{"link checked" if a["linkOk"] else "link not confirmed"}<br>SHA-256: {esc(a["sha256"])}</dd>'
            for a in bundle['artifacts']) + '</dl>'
        evidence += '<div class="screen-only">' + details('Compiled artifacts', artifacts) + '</div>'
        evidence += '<div class="print-only"><p><strong>Compiled artifacts</strong></p>' + artifacts + '</div>'
    if bundle['specSource'] is not None:
        evidence += details('Project specification', f'<p>{esc(bundle["specFile"])}</p>' + pre(bundle['specSource']))
    if explain and explain['requirements']:
        reqs = ''.join(f'<dt>{esc(r["id"])}: {esc(r["verdict"])}</dt>'
                       f'<dd>{esc(r["text"])}<br>{esc(r["reason"])}</dd>' for r in explain['requirements'])
        evidence += details('Requirements comparison', '<dl>' + reqs + '</dl>')

    n = len(claims) + 3
    toc = ''.join(f'<li><a href="#section-{i}">{esc(c["short"])}</a></li>' for i, c in enumerate(claims, 3))
    toc = f'''<nav class="margin register screen-only" aria-label="Report sections"><p class="recorded">Section register</p>
    <ol start="3">{toc}<li><a href="#section-{n}">What is not covered</a></li></ol></nav>'''
    limit = ('<p>This report is limited to the claims shown and the artifacts and input domains that they name. '
             'It does not cover other builds or behavior outside those claims.</p>'
             '<p>Examples illustrate claims. They are not proofs and do not extend the scope of a proof. '
             'A printed report is not a review receipt.</p>')
    notice = ''
    if explain is None:
        notice = '<p><strong>This snapshot has no saved plain-English explanation.</strong></p>'
    elif explain['stale']:
        notice = '<p><strong>The saved explanation is stale.</strong> Use the Lean statements to check what was proven.</p>'
    if explain and explain['injection']:
        notice += '<p><strong>The saved explanation reported untrusted instructions. Do not rely on it for approval.</strong></p>'
    if notice:
        summary += notice
    claim_rows = ''.join(claim_section(c, i, fail) for i, c in enumerate(claims, 3))
    files = Path(__file__).parent
    return f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>{esc(bundle['title'])} | Verification audit</title><style>{(files/'report.css').read_text(encoding='utf-8')}</style></head>
<body><main id="report" data-snapshot="{esc(bundle['snapshotSha'])}" data-subject="{esc(bundle['subject'])}">
<header class="mast"><div class="folio"><span><b>FVA</b> / Verification audit</span><span>Subject: {esc(bundle['subject'])}</span></div>
<h1>{esc(bundle['title'])}</h1></header>
{section(1, 'Summary', summary, rail)}
{section(2, 'What was checked', evidence, toc)}
{claim_rows}
{section(n, 'What is not covered', limit, '<aside class="margin screen-only"><a href="#section-1">Back to the review receipt</a></aside>')}
<footer>End of report <span>Snapshot SHA-256: {esc(bundle['snapshotSha'])}</span></footer>
</main><script>{(files/'report.js').read_text(encoding='utf-8')}</script></body></html>'''
