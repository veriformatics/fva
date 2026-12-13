"""Review the verified Lean file like a pull request, with claim threads anchored to source lines and one review submission."""

from html import escape
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent


def h(value):
    return escape(str(value), quote=True)


def details(label, content):
    return f'<details><summary>{h(label)}</summary>{content}</details>'


STATUS = {"approved": "Accepted", "rejected": "Rejected", "stale": "Out of date",
          "unreviewed": "Unreviewed"}


def proof_panel(b):
    trust = b["trust"]
    surface = trust["surface"]
    surface_lines = h(surface["lines"])
    kernels = "".join(f'<li>{h(k["kernel"])} <strong>{h(k["status"])}</strong>'
                      f'<br><small>{h(k["lineage"])} lineage</small></li>' for k in trust["kernels"])
    issues = "".join(f'<li><strong>{h(i["tag"])}</strong>: {h(i["text"])}</li>' for i in trust["issues"])
    check = (f'<h2>Proof checks</h2><p>{surface_lines} lines in the review surface</p>'
             f'<p>{h(surface["reviewedOnce"])} shared lines reviewed once</p>'
             f'<ul class="checks">{kernels or "<li>No kernel results</li>"}</ul>')
    if issues:
        check += f'<h3>Trust issues</h3><ul class="issues">{issues}</ul>'
    return check


def examples_table(examples):
    def cell(value):
        if value is None:
            return "—"
        if isinstance(value, list):
            return h(", ".join(map(str, value)) if value else "[]")
        if isinstance(value, bool):
            return "Yes" if value else "No"
        return h(value)

    has_holds = any(x.get("holds") is not None for x in examples)
    keys = ["args", "spec", "binary", "status"] + (["holds"] if has_holds else [])
    headings = ["Arguments", "Spec", "Binary", "Check"] + (["Holds"] if has_holds else [])
    rows = ''.join('<tr>' + ''.join(f'<td>{cell(x.get(k))}</td>' for k in keys) + '</tr>' for x in examples)
    head = ''.join(f'<th scope="col">{column}</th>' for column in headings)
    return details(f'Show {len(examples)} examples',
                   f'<div class="table-scroll" tabindex="0" role="region" aria-label="Examples">'
                   f'<table><thead><tr>{head}</tr></thead><tbody>{rows}</tbody></table></div>')


def claim_thread(c, i, pass_trust, explain):
    review, proof = c["review"], c["proof"]
    label = STATUS[review["status"]]
    prev = review["approval"]
    history = ''
    if prev:
        time = f'<time datetime="{h(prev["at"])}">{h(prev["at"][:10])}</time>'
        old_note = f'<p>{h(prev["note"])}</p>' if prev["note"] else ''
        history = (f'<div class="previous"><small><strong>{label}</strong> in the recorded review '
                   f'&nbsp; {time} by {h(prev["reviewer"])}</small>{old_note}</div>')
    preferred = c["catalog"]
    controlled = c["controlled"]
    plain = c["explain"]
    if preferred:
        reading = f'<p><strong>Catalog pattern:</strong> {h(preferred["sentence"])}</p>'
        if controlled["supported"]:
            reading += details('Show controlled wording', f'<p>{h(controlled["text"])}</p>')
    elif controlled["supported"]:
        reading = f'<p><strong>Controlled wording:</strong> {h(controlled["text"])}</p>'
    else:
        reading = f'<p class="muted">No catalog or controlled wording: {h(controlled["reason"])}</p>'
    if plain:
        stale = ' <strong>(out of date)</strong>' if explain and explain["stale"] else ''
        reading += f'<p><strong>Explanation{stale}:</strong> {h(plain["summary"])}</p>'
        if plain["verdict"] or plain["reason"]:
            reading += f'<p><strong>{h(plain["verdict"])}</strong> {h(plain["reason"])}</p>'
        if plain["examples"]:
            reading += examples_table(plain["examples"])
    else:
        reading += '<p class="muted">No saved explanation.</p>'
    if c["statement"] is not None:
        reading += details('Show elaborated Lean', f'<pre>{h(c["statement"])}</pre>')
    else:
        reading += '<p class="muted">The elaborated Lean statement is not in this snapshot.</p>'
    if proof["issues"]:
        reading += '<ul class="issues">' + ''.join(
            '<li>' + h(x.get("text", x) if isinstance(x, dict) else x) + '</li>' for x in proof["issues"]) + '</ul>'
    disabled = '' if pass_trust and c["fingerprint"] else ' disabled'
    reason = ''
    if disabled:
        reason = '<small class="muted">'
        reason += 'Accept is unavailable because the proof check failed.' if not pass_trust else 'Accept requires a statement fingerprint.'
        reason += '</small>'
    approved = 'true' if review["status"] == 'approved' else 'false'
    return f'''<section id="claim-{i}" class="thread" aria-labelledby="heading-{i}"
 data-claim="{h(c["name"])}" data-fingerprint="{h(c["fingerprint"] or '')}" data-approved="{approved}">
<div class="thread-header"><h3 id="heading-{i}">{h(c["short"])}</h3>
<span class="tag">Proof: {h(proof["status"])}</span><span class="tag">Review: {label}</span></div>
<div class="thread-body">{reading}{history}
<fieldset><legend>Your review</legend><div class="decide">
<label class="choice"><input type="radio" name="decision-{i}" value="accept"{disabled}> Accept</label>
<label class="choice"><input type="radio" name="decision-{i}" value="reject"> Reject</label>
<button type="button" class="clear" hidden>Clear decision</button></div>{reason}
<label class="note-label" for="note-{i}">Note <small>(optional)</small></label>
<textarea id="note-{i}" rows="1" placeholder="What should the author know?"></textarea></fieldset>
</div></section>'''


def file_review(source, claims, pass_trust, explain):
    lines = source.splitlines()
    insert, marked, unmatched, order = {}, set(), [], []
    for i, c in enumerate(claims):
        term = r"(?<![\w'])" + re.escape(c["short"]) + r"(?=\s|:|\(|\{|\[|$)"
        declaration = re.compile(r'^\s*(?:@\[.*?\]\s*)?(?:(?:protected|private|noncomputable)\s+)*(?:abbrev|def|theorem)\s+' + term)
        matches = [n for n, line in enumerate(lines) if declaration.search(line)]
        tagged = [n for n in matches if "fva_claim" in '\n'.join(lines[max(0, n-1):n+1])]
        matches = tagged or matches
        thread = claim_thread(c, i, pass_trust, explain)
        if len(matches) != 1:
            unmatched.append((i, thread))
            continue
        start = end = matches[0]
        indent = len(lines[start]) - len(lines[start].lstrip())
        while end + 1 < len(lines) and lines[end+1].strip() and len(lines[end+1]) - len(lines[end+1].lstrip()) > indent:
            end += 1
        marked.update(range(start, end+1))
        insert.setdefault(end, []).append((i, thread))
    rows = []
    for n, line in enumerate(lines):
        style = 'line marked' if n in marked else 'line'
        rows.append(f'<div class="{style}" id="L{n+1}"><a class="line-no" aria-label="Line {n+1}" href="#L{n+1}">{n+1}</a>'
                    f'<code>{h(line)}</code></div>')
        for i, thread in insert.get(n, ()):
            order.append(i)
            rows.append(thread)
    if not lines:
        rows.append('<p class="empty">No Lean source in this snapshot.</p>')
    if unmatched:
        rows.append('<p class="empty">Review threads without a unique source line</p>')
        for i, thread in unmatched:
            order.append(i)
            rows.append(thread)
    return ''.join(rows), order


def render(bundle):
    b = bundle
    trust, review, claims = b["trust"], b["review"], b["claims"]
    pass_trust = trust["verdict"] == "pass"
    outcome = {"FAIL": "The proof check failed. No claim can be accepted on this snapshot.",
               "PROVEN, UNREVIEWED": "The proofs check. The recorded review is not complete.",
               "VERIFIED": "The proofs check. The recorded review accepts every current claim."}[review["state"]]
    title = h(b["title"])
    spec_path = h(b["specFile"])
    source, order = file_review(b["specSource"], claims, pass_trust, b["explain"])
    nav = ''.join(f'<li><a href="#claim-{i}"><span>{h(claims[i]["short"])}</span>'
                  f'<small>{STATUS[claims[i]["review"]["status"]]}</small></a></li>' for i in order)
    pending = sum(c["review"]["status"] != "approved" for c in claims)
    css = (HERE / 'style.css').read_text()
    script = (HERE / 'review.js').read_text()
    warning = ''
    if b["explain"] and b["explain"]["stale"]:
        warning += '<p><strong>The saved explanation is out of date.</strong> Review the current Lean source.</p>'
    if b["explain"] and b["explain"]["injection"]:
        warning += '<p><strong>The explanation flagged untrusted instructions.</strong></p>'
    return f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>{title} | FVA pull request review</title><style>{css}</style></head>
<body data-subject="{h(b['subject'])}" data-snapshot="{h(b['snapshotSha'])}">
<header class="masthead"><div class="topbar"><span class="brand">FVA <span aria-hidden="true">/</span> Pull request review</span>
<div class="submit-bar"><span id="draft-count" aria-live="polite">0 draft decisions</span>
<button id="submit" class="submit" type="button">Submit review</button></div></div></header>
<main><header class="intro"><h1>{title}</h1>
<div class="verdict"><strong class="state">{h(review['state'])}</strong><span>Trust: <strong>{h(trust['verdict'].upper())}</strong></span>
<span>{h(review['approved'])} of {h(review['total'])} accepted</span></div><p>{outcome}</p>{warning}</header>
<div class="workspace"><aside><nav aria-labelledby="claims-label"><h2 id="claims-label">Claim threads</h2>
<ul class="claim-nav">{nav}</ul></nav><section class="proof-panel">{proof_panel(b)}</section></aside>
<section class="file" aria-labelledby="file-name"><div class="file-header"><h2 id="file-name"><code>{spec_path}</code></h2>
<span>{len(b['specSource'].splitlines())} source lines</span></div>{source}</section></div>
<footer><span id="pending" aria-live="polite">{pending} pending acceptance</span><p>Drafts do not change the recorded review. Export a receipt to record your decisions.</p></footer>
</main>
<dialog id="receipt" aria-labelledby="receipt-title"><div class="dialog-inner">
<h2 id="receipt-title">Export receipt</h2><p>Your receipt includes only the decisions you made on this page. Download it or copy the JSON.</p>
<label for="receipt-json">Receipt JSON</label><textarea id="receipt-json" rows="12" readonly spellcheck="false"></textarea>
<div class="dialog-actions"><button id="download" type="button" class="primary">Download receipt</button><button id="copy" type="button">Copy JSON</button>
<form method="dialog"><button>Close</button></form></div><p id="copy-status" aria-live="polite"></p></div></dialog>
<script>{script}</script></body></html>'''
