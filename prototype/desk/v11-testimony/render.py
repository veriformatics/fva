"""The artifact gives testimony: read each claim into the record, examine its exhibits, and rule to admit or strike it."""

from html import escape
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def e(value):
    return escape(str(value if value is not None else "—"), quote=True)


def exhibit(label, body, *, opened=False):
    return f'<details{" open" if opened else ""}><summary>{e(label)}</summary><div class="exhibit">{body}</div></details>'


def issues(items):
    return '<ul class="issues">' + ''.join(
        f'<li><strong>{e(i["tag"])}</strong> {e(i["text"])}</li>' for i in items
    ) + '</ul>' if items else '<p>No issues reported.</p>'


def table(headers, rows):
    return ('<div class="table-scroll" tabindex="0" role="region" aria-label="Evidence table"><table><thead><tr>'
            + ''.join(f'<th scope="col">{e(h)}</th>' for h in headers) + '</tr></thead><tbody>'
            + ''.join('<tr>' + ''.join(f'<td>{e(v)}</td>' for v in row) + '</tr>' for row in rows)
            + '</tbody></table></div>')


def values(xs):
    return ', '.join(map(str, xs)) if xs else ('—' if xs is None else '∅')


def docket(bundle):
    trust = bundle['trust']
    kernels = ''.join(f'<li><strong>{e(k["kernel"])}</strong><span>{e(k["status"].capitalize())}</span></li>'
                      for k in trust['kernels'])
    surface = trust['surface']
    artifacts = ''.join(f'<li><strong>{e(a["path"])}</strong><br>{e(a["bytes"])} bytes. '
                        f'{"Link checked." if a["linkOk"] else "Link not confirmed."}'
                        f'<br><code>{e(a["sha256"])}</code></li>' for a in bundle['artifacts'])
    source = f'<pre>{e(bundle["specSource"])}</pre>' if bundle.get('specSource') else '<p>Source not included.</p>'
    case = (f'<p><strong>{e(bundle.get("specFile"))}</strong></p>{source}'
            f'<h3>Artifacts</h3>{"<ul>" + artifacts + "</ul>" if artifacts else "<p>No artifacts listed.</p>"}')
    canaries = trust['canaries']
    if canaries:
        case += (f'<h3>Checker challenges</h3><p>{e(canaries["set"])} false proofs; '
                 f'{e(canaries["runs"])} checks; {e(canaries["accepted"])} accepts.</p>')
    return f'''<aside class="docket" aria-label="Case docket">
    <h2>Case docket</h2>
    <nav aria-label="Claims"><ol>{''.join(f'<li><a href="#claim-{i}">{e(c["short"])}</a></li>' for i, c in enumerate(bundle['claims'], 1))}</ol></nav>
    <section class="findings" aria-label="Kernel verdicts">
      <p class="label">Kernel verdicts</p>
      {'<ul>' + kernels + '</ul>' if kernels else '<p>No kernel verdicts reported.</p>'}
      <p><strong>{e(surface['lines'])}</strong> lines to review</p>
      {f'<p>{e(surface["reviewedOnce"])} base lines reviewed once</p>' if surface.get('reviewedOnce') is not None else ''}
    </section>
    {exhibit('Case file and artifacts', case)}
    <a class="receipt-link" href="#receipt">Go to receipt</a>
    </aside>'''


def claim(c, i, can_accept, requirements):
    proof = c['proof']
    review = c['review']
    explain = c['explain'] or {}
    catalog = c['catalog']
    controlled = c['controlled']
    status = review['status']
    status_copy = {'unreviewed': 'Awaiting review', 'approved': 'Admitted', 'rejected': 'Struck', 'stale': 'Prior ruling is stale'}[status]
    statement = None
    primary = ''
    if catalog:
        statement, primary, origin = catalog['sentence'], 'Catalog sentence', 'Reviewed-once pattern'
    elif controlled['supported']:
        statement, primary, origin = controlled['text'], 'Controlled sentence', 'Rendered from Lean'
    elif explain.get('summary'):
        statement, primary, origin = explain['summary'], 'Advisory explanation', 'Model-generated; not proof'

    if statement is not None:
        quote = f'<figure class="testimony"><blockquote>{e(statement)}</blockquote><figcaption>{e(primary)} <span>{e(origin)}</span></figcaption></figure>'
    else:
        quote = '<p class="unavailable">No plain-English statement is available in this snapshot.</p>'

    translation = ''
    if explain.get('summary') and primary != 'Advisory explanation':
        translation += f'<p><strong>Advisory explanation.</strong> {e(explain["summary"])}</p>'
    if explain.get('verdict') or explain.get('reason'):
        translation += f'<p><strong>Intent check:</strong> {e(explain.get("verdict") or "Not reported")}. {e(explain.get("reason") or "")}</p>'
    if c['intent']:
        translation += f'<p><strong>Intent in the spec.</strong> {e(c["intent"])}</p>'
    if catalog and controlled['supported']:
        translation += f'<p><strong>Controlled sentence.</strong> {e(controlled["text"])}</p>'
    if not controlled['supported']:
        translation += f'<p><strong>No controlled sentence.</strong> {e(controlled["reason"])}</p>'
    translation += ''.join(f'<p><strong>{e(r["id"])} ({e(r["verdict"])})</strong> {e(r["text"])}<br>{e(r["reason"])}</p>'
                           for r in requirements if c['name'] in (r.get('claims') or []))
    examples = explain.get('examples') or []
    example_body = table(['Inputs', 'Spec', 'Binary', 'Result', 'Holds'], (
        (values(x['args']), values(x['spec']), values(x['binary']), x['status'], x['holds']) for x in examples
    )) if examples else '<p>No examples in this snapshot.</p>'
    lean = f'<pre>{e(c["statement"])}</pre>' if c['statement'] else '<p>No elaborated Lean statement in this snapshot.</p>'
    proof_body = '<dl>' + ''.join(f'<dt>{label}</dt><dd>{e(value)}</dd>' for label, value in (
        ('Theorems', ', '.join(proof['theorems']) or 'None'), ('Axioms', ', '.join(proof['axioms']) or 'None'),
        ('Domain witness', ', '.join(proof['witness']) or 'None'), ('Domain', proof['domain']),
    )) + '</dl>' + issues(proof['issues'])
    approval = review['approval']
    note = f'<p class="prior"><strong>Stored note:</strong> {e(approval["note"])}</p>' if approval and approval['note'] else ''
    reason = ('Acceptance is unavailable because trust failed.' if not can_accept else
              'Acceptance requires a fingerprint. Generate the explanation, then rebuild the snapshot.') if not can_accept or not c['fingerprint'] else ''

    return f'''<article id="claim-{i}" class="claim" data-claim="{e(c['name'])}" data-fingerprint="{e(c['fingerprint'] or '')}" data-status="{e(status)}">
    <header class="claim-head">
      <span class="claim-no" aria-hidden="true">{i:02}</span>
      <h2>{e(c['short'])}<span class="proof">Proof: {e(proof['status'])}</span></h2>
      <p class="snapshot-status" data-kind="{e(status)}">{status_copy}</p>
    </header>
    {quote}
    <div class="exhibits" aria-label="Claim exhibits">
      {exhibit('Reading and intent', translation or '<p>No additional reading available.</p>')}
      {exhibit(f'Examples ({len(examples)})', example_body)}
      {exhibit('Lean statement', lean)}
      {exhibit('Proof record', proof_body)}
    </div>
    <fieldset class="ruling">
      <legend>Ruling for {e(c['short'])}</legend>
      {note}
      <div class="ruling-line"><div class="choices">
        <label class="choice"><input type="radio" name="ruling-{i}" value="accept" {'disabled' if reason else ''}> Accept <span>Admit</span></label>
        <label class="choice"><input type="radio" name="ruling-{i}" value="reject"> Reject <span>Strike</span></label>
      </div><button type="button" class="clear" hidden>Clear draft</button></div>
      {f'<p class="reason">{e(reason)}</p>' if reason else ''}
      <label class="note" for="note-{i}">Note <span>(optional)</span></label>
      <textarea id="note-{i}" rows="1" aria-label="Optional note for {e(c['short'])}"></textarea>
    </fieldset>
    </article>'''


def render(bundle: dict) -> str:
    trust, review = bundle['trust'], bundle['review']
    explanation = bundle['explain']
    passed = trust['verdict'] == 'pass'
    reason = ('The proof checks did not pass. No claim can be admitted.' if not passed else
              'The proofs passed and every claim has current human approval.' if review['state'] == 'VERIFIED' else
              'The proofs passed. The current snapshot does not have approval for every claim.')
    alerts = ''
    if trust['issues'] or not passed:
        alerts += f'<section class="alert" aria-label="Trust issues"><h2>Trust issues</h2>{issues(trust["issues"])}</section>'
    if explanation is None:
        alerts += '<p class="alert">No saved explanation. An elaborated statement is required for acceptance.</p>'
    else:
        if explanation['stale']:
            alerts += '<p class="alert">The saved explanation is stale. Check the current Lean source before relying on it.</p>'
        if explanation['injection']:
            alerts += '<div class="alert"><strong>The explanation reports possible prompt injection.</strong><ul>' + ''.join(f'<li>{e(item)}</li>' for item in explanation['injection']) + '</ul></div>'
    claims = ''.join(claim(c, i, passed, (explanation or {}).get('requirements') or [])
                     for i, c in enumerate(bundle['claims'], 1))
    pending = sum(c['review']['status'] in ('unreviewed', 'stale') for c in bundle['claims'])
    return f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>{e(bundle['title'])} | Claim hearing</title><style>{(ROOT / 'style.css').read_text()}</style></head>
<body data-snapshot="{e(bundle['snapshotSha'])}" data-subject="{e(bundle['subject'])}">
<a href="#testimony" class="skip">Skip to testimony</a>
<header class="bench"><div class="bench-inner">
  <div><p class="wordmark"><span aria-hidden="true">§</span> FVA Claim Hearing</p><h1>{e(bundle['title'])}</h1></div>
  <div class="record"><p class="label">Snapshot ruling</p><strong>{e(review['state'])}</strong>
    <p>{e(review['approved'])} of {e(review['total'])} approved <span class="divide">/</span> Trust {e(trust['verdict'].upper())}</p></div>
</div></header>
<div class="layout">{docket(bundle)}
<main id="testimony">
  <header class="opening"><p class="label">On the record</p><p>{reason}</p></header>
  {alerts}
  {claims or '<p class="unavailable">There are no claims in this snapshot.</p>'}
  <section class="filing" id="receipt"><h2>File the rulings</h2>
    <p id="tally" role="status">{pending} pending · 0 draft decisions</p>
    <p>Only draft decisions go in this receipt. Exporting does not change the snapshot or file your rulings in the project.</p>
    <button type="button" id="export" disabled>Export receipt</button>
    <div id="receipt-output" hidden><label for="receipt-json">Receipt JSON (select text to copy)</label>
      <textarea id="receipt-json" rows="7" readonly spellcheck="false"></textarea></div>
  </section>
</main></div><script>{(ROOT / 'receipt.js').read_text()}</script></body></html>'''
