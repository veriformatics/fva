"""A pre-flight checklist separates the proof verdict from human sign-off and opens each claim before offering a decision."""

from html import escape
from pathlib import Path

HERE = Path(__file__).resolve().parent
STATUS = {"approved": "Accepted", "rejected": "Rejected", "stale": "Stale approval", "unreviewed": "Pending"}
STATE_REASON = {
    "FAIL": "This snapshot did not pass trust checks. You cannot accept its claims.",
    "PROVEN, UNREVIEWED": "Proof checks passed. Human sign-off is incomplete.",
    "VERIFIED": "Proof checks passed. All claims have current human approval.",
}


def h(value):
    return escape(str(value))


def line(label, text):
    return f'<dt>{h(label)}</dt><dd>{h(text)}</dd>'


def text_list(items):
    return "<ul>" + "".join(f"<li>{h(item)}</li>" for item in items) + "</ul>"


def details(label, content):
    return f'<details class="sub"><summary>{h(label)}</summary>{content}</details>'


def issue_text(issue):
    return f"{issue['tag']}: {issue['text']}" if isinstance(issue, dict) else str(issue)


def shown(value):
    if value is None:
        return "Not available"
    if isinstance(value, list):
        return "[" + ", ".join(map(str, value)) + "]"
    return str(value)


def examples(rows):
    if not rows:
        return ""
    # A definition list per case reflows without horizontal table scrolling.
    cards = []
    for row in rows:
        result = row.get("holds")
        checks = line("Claim holds", "Yes" if result else "No") if result is not None else ""
        cards.append('<li><dl>' + line("Inputs", shown(row.get("args")))
                     + line("Spec result", shown(row.get("spec")))
                     + line("Binary result", shown(row.get("binary")))
                     + checks + line("Check", row["status"]) + '</dl></li>')
    return details(f'Examples ({len(rows)})', '<ol class="examples">' + ''.join(cards) + '</ol>')


def claim_item(claim, number, trust_ok, explain_warning):
    name, short = claim["name"], claim["short"]
    proof, review = claim["proof"], claim["review"]
    status = review["status"]
    explanation, catalog, controlled = claim["explain"], claim["catalog"], claim["controlled"]
    lead = ''
    if catalog:
        lead = f'<section><h3>Catalog statement</h3><p class="reading">{h(catalog["sentence"])}</p><p class="minor">Reviewed pattern: {h(catalog["pattern"])}</p></section>'
    elif controlled["supported"]:
        lead = f'<section><h3>Controlled-language statement</h3><p class="reading">{h(controlled["text"])}</p></section>'
    else:
        lead = f'<p>There is no controlled-language statement. {h(controlled["reason"])}</p>'
    commentary = ''
    if explanation:
        warning = f'<p class="issue">{h(explain_warning)}</p>' if explain_warning else ''
        verdict = (f'<p><strong>Intent check: {h(explanation["verdict"])}</strong> '
                   f'{h(explanation.get("reason") or "")}</p>') if explanation.get("verdict") else ''
        commentary = (f'<section><h3>Plain-English explanation</h3>{warning}'
                      f'<p>{h(explanation.get("summary") or "No summary is available.")}</p>'
                      f'{verdict}{examples(explanation.get("examples") or [])}</section>')
    else:
        commentary = '<p class="minor">No plain-English explanation is available.</p>'
    lean = (f'<pre><code>{h(claim["statement"])}</code></pre>' if claim["statement"] is not None
            else '<p>No elaborated statement is available.</p>')
    evidence = line("Claim", name) + ''.join(line(label, ', '.join(proof[key]) or "None") for label, key in
                                       [("Theorems", "theorems"), ("Axioms", "axioms"), ("Domain witnesses", "witness")])
    if proof.get("domain"):
        evidence += line("Input domain", proof["domain"])
    proof_markup = '<dl>' + evidence + '</dl>'
    if proof["issues"]:
        proof_markup += '<h3>Claim issues</h3>' + text_list(map(issue_text, proof["issues"]))
    approval = review["approval"]
    record = ''
    if approval:
        extra = '<p class="issue">This decision applies to an older statement or artifact.</p>' if status == 'stale' else ''
        note = f'<p class="note-text">{h(approval["note"])}</p>' if approval["note"] else ''
        record = (f'<section class="record"><h3>Recorded decision: {STATUS[status]}</h3>'
                  f'<p class="minor">{h(approval["reviewer"])}<br>{h(approval["at"])}</p>{extra}{note}</section>')
    reason = ('Trust checks failed for this snapshot.' if not trust_ok else
              'This claim has no statement fingerprint.' if not claim['fingerprint'] else '')
    reason_html = f'<p class="issue">You cannot accept this claim. {reason}</p>' if reason else ''
    intent = f'<section><h3>Stated intent</h3><p>{h(claim["intent"])}</p></section>' if claim['intent'] else ''
    fp = claim['fingerprint'] or ''
    disabled = ' disabled' if reason else ''
    return f'''<li><details class="item" data-claim="{h(name)}" data-fingerprint="{h(fp)}" data-review="{h(status)}">
      <summary class="item-head">
        <span class="number" aria-hidden="true">{number:02d}</span>
        <span class="claim-name"><strong>{h(short)}</strong><small>Proof: {h(proof["status"])}</small></span>
        <span class="item-status" data-state="{h(status)}">{STATUS[status]}</span>
        <span class="open-label" aria-hidden="true"><span class="open">Read +</span><span class="close">Close −</span></span>
      </summary>
      <div class="item-body">
        {intent}{lead}{commentary}
        {details('Lean statement', lean)}{details('Proof details', proof_markup)}{record}
        <fieldset class="draft"><legend>Draft decision</legend>{reason_html}
          <label for="note-{number}">Note (optional)</label>
          <textarea id="note-{number}" rows="2"></textarea>
          <div class="actions"><button type="button" data-choice="accept" aria-pressed="false"{disabled}>Accept</button>
          <button type="button" data-choice="reject" aria-pressed="false">Reject</button>
          <button type="button" data-choice="clear" hidden>Clear draft</button></div>
        </fieldset>
      </div>
    </details></li>'''


def docket(bundle):
    trust = bundle['trust']
    surface = trust['surface']
    rows = ''.join('<li><span>' + h(k['kernel']) + '</span><strong>' + h(k['status']) + '</strong></li>'
                   for k in trust['kernels'])
    issues = text_list(map(issue_text, trust['issues'])) if trust['issues'] else '<p>No trust issues reported.</p>'
    artifact_rows = ''
    for a in bundle['artifacts']:
        artifact_rows += '<dl>' + line('Path', a['path']) + line('Link', 'Matches' if a['linkOk'] else 'Does not match') + line('SHA-256', a['sha256']) + '</dl>'
    code = bundle['specSource']
    source = details('Spec source', f'<p>{h(bundle["specFile"])}</p><pre><code>{h(code)}</code></pre>'
                     if code is not None else '<p>No spec source is available.</p>')
    reviewed_once = surface["reviewedOnce"]
    reviewed_once_label = f'{reviewed_once} lines' if reviewed_once is not None else 'Not reported'
    explanation = bundle['explain']
    requirements = ''
    if explanation and explanation['requirements']:
        requirements = details('Requirements', ''.join(
            f'<section><h3>{h(r["id"])}: {h(r["verdict"])}</h3><p>{h(r["text"])}</p><p>{h(r["reason"])}</p></section>'
            for r in explanation['requirements']))
    return f'''<aside class="docket" id="proof" aria-labelledby="proof-title">
        <h2 id="proof-title">Proof docket</h2>
        <dl>{line('Trust verdict', trust['verdict'].upper())}
        {line('Review surface', f'{surface["lines"]} lines to review')}
        {line('Reviewed once in FVA', reviewed_once_label)}</dl>
        <h3>Kernel replays</h3><ul class="kernels">{rows or '<li>None reported.</li>'}</ul>
        <h3>Trust issues</h3><div class="issues">{issues}</div>
        {details('Linked artifacts', artifact_rows or '<p>None reported.</p>')}{source}{requirements}
      </aside>'''


def render(bundle: dict) -> str:
    title = bundle['title']
    review, claims, explanation = bundle['review'], bundle['claims'], bundle['explain']
    state = review['state']
    warning = ''
    if explanation:
        if explanation.get('injection'):
            warning = 'This explanation was flagged for untrusted instructions. Check the Lean statement instead.'
        elif explanation.get('stale'):
            warning = 'The saved explanation is stale. Check the current Lean statement instead.'
    pending = sum(c['review']['status'] in {'unreviewed', 'stale'} for c in claims)
    items = ''.join(claim_item(c, i, bundle['trust']['verdict'] == 'pass', warning) for i, c in enumerate(claims, 1))
    marks = ''.join('<span data-state="' + h(c['review']['status']) + '"></span>' for c in claims)
    return f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>{h(title)} | FVA review desk</title><style>{(HERE / 'sheet.css').read_text()}</style></head>
<body><main id="snapshot" data-sha="{h(bundle['snapshotSha'])}" data-subject="{h(bundle['subject'])}">
  <header class="mast"><span><strong>FVA</strong><span class="slash">/</span>Review desk</span><span>Pre-flight checklist</span></header>
  <section class="banner" aria-label="Recorded sign-off state" data-state="{h(state)}">
    <div><div class="banner-label">Recorded sign-off state</div><div class="state">{h(state)}</div>
      <p>{STATE_REASON[state]}</p></div>
    <div class="tally"><div class="marks" aria-hidden="true">{marks}</div>
      <p><strong>{h(review['approved'])} / {h(review['total'])}</strong> claims accepted</p></div>
  </section>
  <header class="subject"><h1>{h(title)}</h1><a class="proof-jump" href="#proof">See proof docket</a></header>
  <div class="sheet">
    <section class="checklist" aria-labelledby="checklist-title">
      <div class="checklist-head"><h2 id="checklist-title">Claim checklist</h2>
        <p>Open each claim to read it before accepting or rejecting it.</p></div>
      <ol class="items">{items}</ol>
      <section class="release" aria-labelledby="release-title">
        <h2 id="release-title">Review receipt</h2>
        <p id="counts" role="status">{pending} pending. 0 draft decisions.</p>
        <p>Export only the decisions made here. The recorded state changes only when you apply the receipt to this snapshot.</p>
        <button type="button" id="export" disabled>Export receipt</button>
        <div id="receipt-panel" hidden>
          <label for="receipt">Receipt JSON</label><textarea id="receipt" readonly rows="8" spellcheck="false"></textarea>
          <button type="button" id="copy">Copy JSON</button> <span id="copy-status" role="status"></span>
        </div>
      </section>
    </section>
    {docket(bundle)}
  </div>
  <footer>Snapshot <span>{h(bundle['snapshotSha'])}</span></footer>
</main><script>{(HERE / 'receipt.js').read_text()}</script></body></html>'''
