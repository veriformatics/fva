"""FVA presents its proofs as a correspondence and the reviewer replies to each claim in the transcript."""
from html import escape
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
STATE_TEXT = {
    "FAIL": "The trust check failed. You can reject claims, but you cannot accept them.",
    "PROVEN, UNREVIEWED": "The proofs check. This snapshot does not have a current approval for every claim.",
    "VERIFIED": "The proofs check and every claim has a current approval in this snapshot.",
}
REVIEW_TEXT = {
    "unreviewed": "Awaiting reply", "approved": "Accepted",
    "rejected": "Rejected", "stale": "Reply for an older version",
}


def h(value):
    return escape(str(value)) if value is not None else ""


def prose(label, value):
    return f'<p><strong>{label}</strong><br>{h(value)}</p>' if value else ""


def disclosure(label, body):
    return f'<details><summary>{label}</summary><div class="attachment">{body}</div></details>'


def issues(items):
    if not items:
        return ""
    return '<ul class="issues">' + ''.join(
        f'<li><strong>{h(i["tag"])}</strong>: {h(i["text"])}</li>' for i in items
    ) + '</ul>'


def briefing(b):
    trust, explain = b['trust'], b['explain']
    surface = trust['surface']
    kernels = ', '.join(f'{h(k["kernel"])} ({h(k["status"])})' for k in trust['kernels'])
    once = surface['reviewedOnce']
    context = []
    if explain is None:
        context.append('No saved explanation. Some review material is unavailable.')
    elif explain['stale']:
        context.append('The saved explanation is stale. Check the Lean statement before relying on it.')
    if explain and explain['injection']:
        context.append('The explanation reports an instruction embedded in project text. Treat its wording as untrusted.')
    refs = ''.join(prose('Review module', f'{m["module"]} ({m["lines"]} lines)') for m in surface['modules'])
    refs += ''.join(prose('Artifact', f'{a["path"]} ({a["bytes"]} bytes)') for a in b['artifacts'])
    if b.get('specSource'):
        refs += disclosure('Read the source specification', f'<pre>{h(b["specSource"])}</pre>')
    notices = ''.join(f'<p class="notice">{h(text)}</p>' for text in context)
    return f'''<section class="turn" id="briefing" aria-labelledby="brief-title">
      <div class="incoming">
        <span class="avatar" aria-hidden="true">F</span>
        <div class="message">
          <div class="byline">FVA <span>Snapshot briefing</span></div>
          <h2 id="brief-title">Here is what I checked.</h2>
          <div class="checks">
            <p><strong>{h(trust['verdict'].upper())}</strong><br>Trust verdict</p>
            <p><strong>{h(surface['lines'])} lines</strong><br>Project review surface</p>
            <p><strong>{h(once) if once is not None else 'Not reported'}</strong><br>Base lines reviewed once</p>
          </div>
          <p><strong>Kernels:</strong> {kernels or 'No results reported.'}</p>
          {issues(trust['issues'])}{notices}
          {disclosure('Open the snapshot sources', refs or '<p>No sources listed.</p>')}
        </div>
      </div>
    </section>'''


def examples(rows):
    if not rows:
        return ''

    def cell(value):
        if isinstance(value, list):
            return ', '.join(h(x) for x in value) if value else '[]'
        if isinstance(value, bool):
            return 'Yes' if value else 'No'
        return h(value) if value is not None else '—'

    values = ''.join('<tr>' + ''.join(f'<td>{cell(r.get(key))}</td>' for key in
                     ('args', 'spec', 'binary', 'holds', 'status')) + '</tr>' for r in rows)
    return disclosure(f'See examples ({len(rows)})', f'''
      <div class="table-wrap" role="region" aria-label="Examples table" tabindex="0">
        <table><thead><tr><th scope="col">Inputs</th><th scope="col">Spec</th>
          <th scope="col">Binary</th><th scope="col">Holds</th><th scope="col">Result</th>
        </tr></thead><tbody>{values}</tbody></table>
      </div>''')


def turn(i, c, b):
    short, proof, ex, rev = h(c['short']), c['proof'], c['explain'] or {}, c['review']
    accept = b['trust']['verdict'] == 'pass' and bool(c['fingerprint'])
    blocked = '' if accept else ('Trust failed for this snapshot.' if b['trust']['verdict'] != 'pass'
                                else 'This claim has no statement fingerprint.')
    composer_status = (f'<p id="blocked-{i}">Acceptance unavailable. {blocked}</p>' if blocked else '')
    disabled = f' disabled aria-describedby="blocked-{i}"' if blocked else ''
    proven = {'proven': 'I proved this claim.', 'proven, project failed':
              'This claim has a proof, but the project failed its trust check.'}.get(
                  proof['status'], 'I could not establish this claim.')
    cat, cl = c['catalog'], c['controlled']
    if cat:
        wording = prose('Reviewed catalog wording', cat['sentence'])
    elif cl['supported']:
        wording = prose('Controlled wording', cl['text'])
    else:
        wording = prose('No catalog or controlled wording', cl.get('reason'))
    drafts = rev['approval']
    prior = ''
    if drafts:
        prior = f'''<div class="outgoing">
          <aside class="message previous" aria-label="Recorded reply for {short}">
            <div class="byline">Recorded reply <span>{h(drafts['at'])}</span></div>
            <p><strong>{h(REVIEW_TEXT[rev['status']])}</strong></p>
            {f'<p class="preserve">{h(drafts["note"])}</p>' if drafts['note'] else ''}
            {f'<p class="quiet">{h(drafts["reviewer"])}</p>' if drafts['reviewer'] else ''}
          </aside>
          <span class="avatar" aria-hidden="true">R</span>
        </div>'''
    requirements = ''.join(
        prose('Requirement', f'{r["id"]}: {r["text"]}') + prose('Advisory fit', f'{r["verdict"]}: {r["reason"]}')
        for r in (b['explain'] or {}).get('requirements', []) if c['name'] in r['claims']
    )
    explanation = prose('Saved explanation', ex.get('summary')) or '<p>No saved explanation for this claim.</p>'
    statement = (disclosure('Read the Lean statement', f'<pre>{h(c["statement"])}</pre>') if c['statement']
                 else '<p class="quiet">Lean statement not in this snapshot.</p>')
    return f'''<section class="turn" id="turn-{i}" aria-labelledby="claim-{i}"
      data-name="{h(c['name'])}" data-fingerprint="{h(c['fingerprint'])}" data-review="{h(rev['status'])}">
      <div class="incoming">
        <span class="avatar" aria-hidden="true">F</span>
        <div class="message">
          <div class="byline">FVA <span>Claim {i:02}</span></div>
          <div class="claim-title"><h2 id="claim-{i}">{short}</h2>
            <span class="pill" data-state="{h(rev['status'])}">{h(REVIEW_TEXT[rev['status']])}</span></div>
          <p class="proof">{proven} <span>Proof status: {h(proof['status'])}.</span></p>
          {wording}{explanation}{issues(proof['issues'])}
          <div class="attachments">
            {disclosure('Read the stated intent', prose('Intent', c['intent']) + requirements) if c['intent'] or requirements else ''}
            {examples(ex.get('examples', []))}{statement}
          </div>
        </div>
      </div>
      {prior}
      <div class="outgoing">
        <div class="message composer" role="group" aria-label="Your reply to {short}">
          <div class="byline">You <span class="draft" role="status">No new reply</span></div>
          {composer_status}
          <label for="note-{i}">Note (optional)</label>
          <textarea id="note-{i}" class="note" rows="1"></textarea>
          <div class="replies">
            <button type="button" data-decision="accept" aria-pressed="false"{disabled}>Accept</button>
            <button type="button" data-decision="reject" aria-pressed="false">Reject</button>
            <button type="button" class="clear" hidden>Clear reply</button>
          </div>
        </div>
        <span class="avatar you" aria-hidden="true">Y</span>
      </div>
    </section>'''


def render(bundle: dict) -> str:
    b = bundle
    rev, claims = b['review'], b['claims']
    open_count = sum(c['review']['status'] in ('unreviewed', 'stale') for c in claims)
    index = ''.join(f'<li><a href="#turn-{i}"><span>{i:02}</span>{h(c["short"])}</a></li>'
                    for i, c in enumerate(claims, 1))
    transcript = ''.join(turn(i, c, b) for i, c in enumerate(claims, 1))
    css, js = ((HERE / name).read_text(encoding='utf-8') for name in ('desk.css', 'desk.js'))
    receipt = dict(schema='fva-desk-receipt/0', snapshotSha=b['snapshotSha'], subject=b['subject'])
    return f'''<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
  <title>Proof correspondence: {h(b['title'])}</title><style>{css}</style>
</head>
<body data-receipt="{h(json.dumps(receipt))}">
  <a href="#briefing" class="skip">Skip to transcript</a>
  <header class="masthead">
    <div class="mast-inner">
      <div class="headline">
        <div class="edition"><span aria-hidden="true">▰</span> FVA Review Desk</div>
        <h1>Proof correspondence</h1>
        <p class="subject">{h(b['title'])}</p>
      </div>
      <div class="verdict">
        <span class="verdict-label">Snapshot verdict</span>
        <strong>{h(rev['state'])}</strong>
        <p>{h(STATE_TEXT[rev['state']])}</p>
      </div>
    </div>
  </header>
  <main class="layout">
    <aside class="rail" aria-label="Review progress and navigation">
      <div class="rail-inner">
        <p class="progress"><b>{h(rev['approved'])} / {h(rev['total'])}</b><br> approved in this snapshot</p>
        <p class="pending"><span id="pending" aria-live="polite"><strong>{open_count}</strong> pending {'reply' if open_count == 1 else 'replies'}</span></p>
        <nav aria-label="Transcript index">
          <ol><li><a href="#briefing"><span aria-hidden="true">§</span>Briefing</a></li>{index}</ol>
        </nav>
        <a class="export-link" href="#receipt">Export receipt <span aria-hidden="true">↓</span></a>
      </div>
    </aside>
    <div class="thread">
      {briefing(b)}{transcript}
      <section id="receipt" class="receipt" aria-labelledby="receipt-title">
        <h2 id="receipt-title">Export receipt</h2>
        <p>The receipt includes only your new replies. It does not change this snapshot. Apply it with <code>fva-review apply-receipt</code> to record your decisions.</p>
        <p id="receipt-count" role="status">No new decisions.</p>
        <button id="download" type="button" disabled>Download JSON</button>
        <button id="copy" type="button" disabled>Copy JSON</button>
        <p id="copy-status" role="status"></p>
        <label for="receipt-json">Receipt JSON</label>
        <textarea id="receipt-json" rows="6" readonly></textarea>
      </section>
    </div>
  </main>
  <script>{js}</script>
</body></html>'''
