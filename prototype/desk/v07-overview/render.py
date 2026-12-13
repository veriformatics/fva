"""A single proof-and-approval overview band sits above a compact claim register."""

from html import escape
from pathlib import Path

HERE = Path(__file__).resolve().parent
STATE_REASON = {
    "FAIL": "The proof checks did not pass. You cannot accept claims in this snapshot.",
    "PROVEN, UNREVIEWED": "The proofs check. Human approval is incomplete.",
    "VERIFIED": "The proofs check and every claim has a current approval.",
}
REVIEW_LABEL = {
    "approved": "Approved", "rejected": "Rejected",
    "unreviewed": "Not reviewed", "stale": "Stale approval",
}


def h(value):
    return escape(str(value), quote=True)


def detail(label, body):
    return f'<details><summary>{h(label)}</summary><div class="detail">{body}</div></details>'


def issues(items):
    return '<ul>' + ''.join(
        f'<li><strong>{h(x["tag"])}</strong> {h(x["text"])}</li>' if isinstance(x, dict)
        else f'<li>{h(x)}</li>' for x in items
    ) + '</ul>'


def example_table(rows):
    def value(v):
        if v is None:
            return 'Not available'
        return h(', '.join(map(str, v)) if isinstance(v, list) else v)

    data = ''.join(
        f'<tr><td>{value(row["args"])}</td><td>{value(row["spec"])}</td>'
        f'<td>{value(row["binary"])}</td><td>{h(row["status"])}'
        + (f'<br>Claim holds: {"Yes" if row["holds"] else "No"}'
           if row["holds"] is not None else '') + '</td></tr>' for row in rows
    )
    return ('<div class="table-scroll" tabindex="0" role="region" aria-label="Example results">'
            '<table class="examples"><thead><tr><th scope="col">Inputs</th><th scope="col">Spec</th>'
            '<th scope="col">Binary</th><th scope="col">Result</th></tr></thead>'
            f'<tbody>{data}</tbody></table></div>')


def claim_row(c, i, failed):
    name = c['short']
    proof = c['proof']
    ex = c['explain']
    receipt = c['review']['approval']
    review_state = c['review']['status']
    fp = c['fingerprint']
    # Prefer the reviewed-once sentence, then the deterministic version.
    if c['catalog']:
        label, sentence = 'Catalog', c['catalog']['sentence']
    elif c['controlled']['supported']:
        label, sentence = 'Controlled language', c['controlled']['text']
    else:
        label, sentence = 'Stated intent', c['intent'] or 'No intent was recorded.'
    proof_detail = f'<p><strong>Claim identifier</strong><br>{h(c["name"])}</p>'
    for key, heading in [('theorems', 'Theorems'), ('axioms', 'Axioms'), ('witness', 'Witnesses')]:
        if proof[key]:
            proof_detail += f'<p><strong>{heading}</strong><br>{h(", ".join(proof[key]))}</p>'
    if proof['issues']:
        proof_detail += issues(proof['issues'])
    proof_detail = detail('Proof record', proof_detail)
    if ex:
        explanation = f'<p>{h(ex["summary"])}</p>'
        if ex['verdict']:
            explanation += f'<p><strong>Intent check:</strong> {h(ex["verdict"])}. {h(ex["reason"])}</p>'
    else:
        explanation = '<p>No plain-English explanation is available.</p>'
    if ex and ex['examples']:
        explanation += example_table(ex['examples'])
    lean = (detail('Lean statement', f'<pre>{h(c["statement"])}</pre>') if c['statement']
            else '<p class="muted">Lean statement unavailable.</p>')
    old_note = f'<p class="muted">{h(receipt["note"])}</p>' if receipt and receipt['note'] else ''
    lock_reason = ('Trust failed.' if failed else 'No statement fingerprint.' if not fp else '')
    lock = f'<p class="muted">Accept unavailable. {lock_reason}</p>' if lock_reason else ''
    disabled = ' disabled' if lock_reason else ''
    return f'''<tr class="claim" data-claim="{h(c['name'])}" data-fingerprint="{h(fp or '')}">
      <th role="rowheader" scope="row" id="claim-{i}">
        <div class="claim-name">{h(name)}</div>
        <p class="statement"><span class="source">{label}</span> {h(sentence)}</p>
        <div class="claim-evidence">{detail('Explanation and examples', explanation)}{lean}{proof_detail}</div>
      </th>
      <td role="cell"><span class="mobile-label" aria-hidden="true">Proof</span>{h(proof['status'].capitalize())}</td>
      <td role="cell"><span class="mobile-label" aria-hidden="true">Recorded review</span>
        <strong class="{'negative' if review_state in {'rejected', 'stale'} else ''}">{h(REVIEW_LABEL[review_state])}</strong>{old_note}</td>
      <td role="cell" class="draft"><fieldset>
        <legend class="sr-only">New decision for {h(name)}</legend>
        <span class="mobile-label" aria-hidden="true">New decision</span>
        <div class="choices">
          <label><input type="radio" name="decision-{i}" value="accept"{disabled}> Accept</label>
          <label><input type="radio" name="decision-{i}" value="reject"> Reject</label>
        </div>{lock}
        <label class="note-label" for="note-{i}">Note for {h(name)} <span>(optional)</span></label>
        <textarea id="note-{i}" rows="2"></textarea>
        <button type="button" class="clear" hidden>Clear decision</button>
      </fieldset></td></tr>'''


def trust_detail(bundle):
    trust = bundle['trust']
    surface = trust['surface']
    modules = ''.join(f'<li>{h(m["module"])}: {h(m["lines"])} lines</li>' for m in surface['modules'])
    artifacts = ''.join(f'<li>{h(a["path"])}: {"linked" if a["linkOk"] else "not linked"}'
                        f'<br><span class="muted">SHA-256: {h(a["sha256"])}</span></li>'
                        for a in bundle['artifacts'])
    return detail('Trust report and source', f'''<div class="columns">
      <div><h3>Project trust issues</h3>{issues(trust['issues']) if trust['issues'] else '<p>No issues reported.</p>'}</div>
      <div><h3>Review surface by module</h3>{f'<ul>{modules}</ul>' if modules else '<p>No review modules listed.</p>'}</div>
      <div><h3>Linked artifacts</h3>{f'<ul>{artifacts}</ul>' if artifacts else '<p>No artifacts listed.</p>'}</div></div>
      {detail('Reviewed source', f'<p>{h(bundle["specFile"])}</p><pre>{h(bundle["specSource"])}</pre>')}''')


def render(bundle: dict) -> str:
    trust, review = bundle['trust'], bundle['review']
    state = review['state']
    failed = trust['verdict'] == 'fail'
    kernels = ''.join(f'<li>{h(k["kernel"])}: {h(k["status"])}</li>' for k in trust['kernels'])
    trust_issues = (f'<p class="notice">{len(trust["issues"])} trust '
                    f'{"issue" if len(trust["issues"]) == 1 else "issues"} reported. See the trust report.</p>'
                    if trust['issues'] else '')
    ex = bundle['explain']
    if ex is None:
        explain_note = '<p class="notice">No saved explanation is available for this snapshot.</p>'
    elif ex['stale'] or ex['injection']:
        explain_note = '<p class="notice">Do not rely on the saved explanation. It is stale or flagged.</p>'
    else:
        explain_note = ''
    rows = ''.join(claim_row(c, i, failed) for i, c in enumerate(bundle['claims']))
    return f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'; script-src 'unsafe-inline'; form-action 'none'; base-uri 'none'">
<title>{h(bundle['title'])} | Claim review</title><style>{(HERE / 'style.css').read_text()}</style></head>
<body data-subject="{h(bundle['subject'])}" data-snapshot="{h(bundle['snapshotSha'])}">
<header class="mast"><strong>FVA</strong><span>Claim review</span></header>
<main>
<section class="band" aria-label="Snapshot overview">
  <div class="identity"><div class="band-label">Review state</div><div class="state">{h(state)}</div>
    <p>{STATE_REASON[state]}</p><h1>{h(bundle['title'])}</h1></div>
  <div class="fact"><div class="band-label">Trust verdict</div><div class="measure">{h(trust['verdict'].upper())}</div>
    {f'<ul class="kernels">{kernels}</ul>' if kernels else '<p>No kernel results</p>'}</div>
  <div class="fact"><div class="band-label">Project review surface</div>
    <div class="measure">{trust['surface']['lines']:,} <small>lines</small></div>
    <p>{trust['surface']['reviewedOnce']:,} shared lines<br>reviewed once</p></div>
  <div class="fact"><div class="band-label">Pending approval</div>
    <div class="measure">{review['total'] - review['approved']} <small>claims</small></div>
    <p>{review['approved']} of {review['total']} approved<br>in this snapshot</p></div>
</section>
{trust_issues}{explain_note}<div class="trust-report">{trust_detail(bundle)}</div>
<section aria-labelledby="claims-title">
  <div class="register-head"><div><h2 id="claims-title">Claims</h2>
    <p>New decisions stay in this page until you export a receipt.</p></div>
    <div class="export-controls"><span id="draft-count" role="status">0 draft decisions</span>
    <button type="button" id="export" disabled>Export receipt</button></div></div>
  <section id="receipt" class="receipt" aria-label="Receipt export" hidden>
    <label for="receipt-json">Receipt JSON</label>
    <textarea id="receipt-json" rows="7" readonly></textarea>
    <a id="download" download="fva-review-receipt.json">Download receipt</a>
    <p class="muted">Apply the receipt with <code>fva-review apply-receipt</code>, then rebuild the snapshot.</p>
  </section>
  <table class="register" role="table" aria-labelledby="claims-title">
    <colgroup><col class="claim-col"><col class="proof-col"><col class="review-col"><col class="draft-col"></colgroup>
    <thead role="rowgroup"><tr role="row"><th role="columnheader" scope="col">Claim</th>
      <th role="columnheader" scope="col">Proof</th><th role="columnheader" scope="col">Recorded review</th>
      <th role="columnheader" scope="col">New decision</th></tr></thead>
    <tbody role="rowgroup">{rows}</tbody>
  </table>
  {'' if rows else '<p>No claims were reported in this snapshot.</p>'}
</section>
</main><script>{(HERE / 'receipt.js').read_text()}</script></body></html>'''
