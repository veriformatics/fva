"""Lab notebook: claims read as measured entries and decisions as recorded observations."""
import json
from html import escape
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def e(value):
    return escape(str(value))


def readings(values):
    if values is None:
        return "Not available"
    if not values:
        return "[]"
    return " ".join(f'<span class="value">{e(json.dumps(v, ensure_ascii=False))}{"," if i + 1 < len(values) else ""}</span>'
                    for i, v in enumerate(values))


def issues(items):
    if not items:
        return ""
    return "<ul>" + "".join(
        f"<li>{e(item['tag'])}: {e(item['text'])}</li>" if isinstance(item, dict)
        else f"<li>{e(item)}</li>" for item in items
    ) + "</ul>"


def measurements(explanation):
    if not explanation or not explanation["examples"]:
        return '<p class="secondary">No example readings recorded.</p>'
    rows = []
    for x in explanation["examples"]:
        status = {"confirmed": "Confirmed", "cost": "Spec not computed"}.get(x["status"], x["status"])
        if x["holds"] is False:
            status = f"{status}; condition false"
        elif x["holds"] is True:
            status = f"{status}; condition true"
        rows.append(f"<tr><td>{readings(x['args'])}</td><td>{readings(x['spec'])}</td>"
                    f"<td>{readings(x['binary'])}</td><td>{e(status)}</td></tr>")
    return ('<table><caption>Example readings</caption><thead><tr><th scope="col">Input</th>'
            '<th scope="col">Spec value</th><th scope="col">Binary value</th>'
            '<th scope="col">Check</th></tr></thead><tbody>' + "".join(rows) + '</tbody></table>')


def entry(n, claim, failed):
    explanation = claim["explain"]
    summary = (explanation or {}).get("summary")
    controlled = claim["controlled"]
    catalog = claim["catalog"]
    review = claim["review"]
    proof = claim["proof"]
    if catalog:
        sentence, source = catalog["sentence"], "Reviewed pattern"
    elif controlled["supported"]:
        sentence, source = controlled["text"], "Controlled language"
    else:
        sentence, source = summary or claim["intent"], "Saved explanation" if summary else "Stated intent"
    interpretation = (f'<p class="interpretation">{e(summary)}</p>' if summary and summary != sentence else '')
    statement = (f'<details><summary>Lean statement</summary><pre>{e(claim["statement"])}</pre></details>'
                 if claim["statement"] is not None else '<p class="secondary">No Lean statement recorded.</p>')
    approval = review["approval"]
    review_label = {"unreviewed": "Not reviewed", "approved": "Accepted", "rejected": "Rejected", "stale": "Stale decision"}
    prior = ''
    if approval:
        who = approval["reviewer"] or "Reviewer not recorded"
        old = "Previous observation (older fingerprint)" if review["status"] == "stale" else "Recorded observation"
        decision = "Accepted" if approval["decision"] == "accept" else "Rejected"
        prior = (f'<div class="prior"><p><strong>{old}:</strong> {decision}</p>'
                 f'<p>{e(approval["note"] or "No note recorded.")}</p>'
                 f'<p class="secondary">{e(who)}<br>{e(approval["at"])}</p></div>')
    reason = ('Proof checks failed. You can reject this claim, but you cannot accept it.' if failed else
              'There is no statement fingerprint. You can reject this claim, but you cannot accept it.'
              if not claim["fingerprint"] else '')
    disabled = ' disabled' if reason else ''
    return f'''<article id="entry-{n}" class="entry">
    <header class="entry-head"><span class="index" aria-label="Entry {n}">{n:02}</span>
      <div><h2>{e(claim['short'])}</h2><p class="secondary">Proof: {e(proof['status'])}</p></div>
      <span class="review {e(review['status'])}">{review_label[review['status']]}</span></header>
    <div class="entry-body"><div class="sentence"><span class="secondary">{source}</span>
    <p>{e(sentence or 'No plain-language sentence recorded.')}</p></div>{interpretation}
    {issues(proof['issues'])}{measurements(explanation)}{statement}{prior}
    <fieldset data-index="{n - 1}"><legend>New observation</legend>
      <div class="decide"><label><input name="d{n}" type="radio" value="accept"{disabled}> Accept</label>
      <label><input name="d{n}" type="radio" value="reject"> Reject</label>
      <button class="clear" type="button" hidden>Clear decision</button></div>
      {f'<p class="secondary">{reason}</p>' if reason else ''}
      <label class="note" for="note{n}">Note (optional)</label>
      <textarea id="note{n}" rows="2" spellcheck="true"></textarea>
    </fieldset></div></article>'''


def render(bundle: dict) -> str:
    trust = bundle['trust']
    verdict = trust['verdict']
    review = bundle['review']
    failed = verdict == 'fail' or review['state'] == 'FAIL'
    kernels = ', '.join(f"{e(k['kernel'])}: {e(k['status'])}" for k in trust['kernels']) or 'None reported'
    explanation = bundle['explain']
    notice = ('Saved explanation is stale. Treat it as a previous record.' if explanation and explanation['stale'] else
              'No saved explanation is available.' if explanation is None else '')
    data = json.dumps({
        'subject': bundle['subject'], 'snapshotSha': bundle['snapshotSha'],
        'claims': [{'claim': c['name'], 'fingerprint': c['fingerprint'],
                    'approved': c['review']['status'] == 'approved'} for c in bundle['claims']],
    }, ensure_ascii=True).replace('<', r'\u003c')
    entries = ''.join(entry(n, c, failed) for n, c in enumerate(bundle['claims'], 1))
    why = ('Proof checks failed.' if failed else 'Proofs checked. All claims have current approval.'
           if review['state'] == 'VERIFIED' else 'Proofs checked. Not all claims have current approval.'
           if bundle['claims'] else 'Proof checks passed. There are no claims to approve.')
    return f'''<!doctype html><html lang="en"><meta charset="utf-8">
    <meta name="viewport" content="width=device-width,initial-scale=1">
    <title>{e(bundle['title'])} | FVA review notebook</title>
    <style>{(ROOT/'notebook.css').read_text()}</style>
    <main><header class="cover"><p>FVA review desk</p><h1>Review notebook</h1>
    <p>{e(bundle['title'])}</p></header>
    <section class="overview" aria-label="Snapshot status">
      <div><p class="stamp {e(verdict)}">{e(review['state'])}</p><p>{why}</p></div>
      <dl><div><dt>Proof checks</dt><dd>{e(verdict.upper())}</dd></div>
        <div><dt>Review surface</dt><dd>{e(trust['surface']['lines'])} lines</dd></div>
        <div><dt>Replay kernels</dt><dd>{kernels}</dd></div></dl>
      <p id="pending" role="status">{review['total'] - review['approved']} of {review['total']} entries lack current approval.</p>
      {f'<p class="warning">{notice}</p>' if notice else ''}{issues(trust['issues'])}
    </section>
    {entries or '<p class="overview">No claims to review in this snapshot.</p>'}
    <section class="export" aria-labelledby="export-heading">
      <h2 id="export-heading">Review receipt</h2>
      <p>Export this session’s decisions. The receipt does not change the snapshot or its review state.</p>
      <button id="export" type="button" disabled>Export receipt</button>
      <div id="receipt-box" hidden><label for="receipt">Receipt JSON</label>
        <textarea id="receipt" rows="8" readonly></textarea>
        <button id="copy" type="button">Copy receipt</button>
      </div><p id="export-message" role="status"></p>
    </section></main>
    <script id="snapshot" type="application/json">{data}</script>
    <script>{(ROOT/'receipt.js').read_text()}</script></html>'''
