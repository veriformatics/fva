"""Sort proof claims like a card deck: read the front, flip for evidence, then file into Accepted or Rejected."""
from html import escape
import json
from pathlib import Path
from string import Template


def h(value):
    return escape(str(value), quote=True)


def details(label, body):
    return f'<details><summary>{h(label)}</summary>{body}</details>'


def line(label, value):
    return f'<div><dt>{h(label)}</dt><dd>{h(value)}</dd></div>'


def issues(rows):
    if not rows:
        return '<p>No issues reported.</p>'
    return '<ul>' + ''.join(
        f'<li>{h(row["tag"])}: {h(row["text"])}</li>' if isinstance(row, dict)
        else f'<li>{h(row)}</li>' for row in rows
    ) + '</ul>'


def examples(rows):
    def item(value):
        if isinstance(value, list):
            return ', '.join(map(str, value)) or 'None'
        return {None: 'Not checked', True: 'Yes', False: 'No'}.get(value, value)

    if not rows:
        return '<p>No examples available.</p>'
    headings = ('Inputs', 'Spec', 'Binary', 'Holds?', 'Check')
    columns = ('args', 'spec', 'binary', 'holds', 'status')
    head = ''.join(f'<th scope="col">{name}</th>' for name in headings)
    body = ''.join('<tr>' + ''.join(f'<td>{h(item(row.get(k)))}</td>' for k in columns) + '</tr>'
                   for row in rows)
    return (f'<div class="table-wrap" tabindex="0" role="region" aria-label="Claim examples">'
            f'<table><caption>Example values</caption><thead><tr>{head}</tr></thead>'
            f'<tbody>{body}</tbody></table></div>')


def claim_template(claim, index):
    explain = claim['explain'] or {}
    catalog = claim['catalog'] or {}
    controlled = claim['controlled']
    if catalog:
        sentence, source = catalog['sentence'], 'Reviewed pattern'
    elif explain.get('summary'):
        sentence, source = explain['summary'], 'Plain-English explanation'
    elif controlled['supported']:
        sentence, source = controlled['text'], 'Controlled-language sentence'
    else:
        sentence, source = 'No plain-language explanation is available.', 'Explanation unavailable'
    front = f'<p class="caption">{h(source)}</p><p class="sentence">{h(sentence)}</p>'
    if explain.get('summary') and explain['summary'] != sentence:
        front += f'<h3>Plain-English explanation</h3><p>{h(explain["summary"])}</p>'
    if controlled['supported'] and controlled['text'] != sentence:
        front += details('Controlled-language sentence', f'<p>{h(controlled["text"])}</p>')
    if claim.get('intent'):
        front += details('Written intent', f'<p>{h(claim["intent"])}</p>')
    if explain.get('reason'):
        front += details('Explanation verdict', f'<p><strong>{h(explain.get("verdict", ""))}</strong> '
                         f'{h(explain["reason"])}</p>')
    if explain.get('examples'):
        front += details(f'Examples ({len(explain["examples"])})', examples(explain['examples']))

    p = claim['proof']
    record = claim['review']['approval']
    saved = '' if not record else (f'<h3>Recorded decision</h3><dl>'
             + line('Reviewer', record['reviewer']) + line('Date', record['at'])
             + line('Note', record['note'] or 'No note') + '</dl>')
    facts = ''.join(line(label, ', '.join(p[key]) or 'None recorded') for label, key in
                    [('Theorems', 'theorems'), ('Axioms', 'axioms'), ('Witnesses', 'witness')])
    back = (f'<h3>Lean statement</h3><pre>{h(claim["statement"] or "No elaborated statement in this snapshot.")}</pre>'
            f'<h3>Proof evidence</h3><dl>{facts}</dl>{issues(p["issues"])}'
            f'<h3>Input domain</h3><pre>{h(p["domain"] or "No domain recorded.")}</pre>{saved}')
    return f'<template id="front-{index}">{front}</template><template id="back-{index}">{back}</template>'


def render(bundle):
    trust = bundle['trust']
    review = bundle['review']
    surface = trust['surface']
    verdict = 'PASS' if trust['verdict'] == 'pass' else 'FAIL'
    state = review['state']
    state_reason = {
        'FAIL': 'The proof checks failed. You can reject claims, but you cannot accept them.',
        'PROVEN, UNREVIEWED': 'The proof checks passed. Some claims lack a current approval.',
        'VERIFIED': 'The proof checks passed. Every claim has a current approval.',
    }[state]
    explanation = bundle['explain']
    stale = bool(explanation and explanation['stale'])
    banner = ''
    if explanation is None:
        banner = '<p class="warning">No plain-English explanation has been generated.</p>'
    elif stale:
        banner = '<p class="warning">The explanation is stale. Check the Lean statement before deciding.</p>'
    if explanation and explanation['injection']:
        banner += '<p class="warning">The explanation reports untrusted instructions.</p>'
    kernels = ', '.join(f'{k["kernel"]}: {k["status"]} ({k["lineage"]})' for k in trust['kernels'])
    evidence = ('<dl>' + line('Kernels', kernels or 'None reported')
                + line('Review surface', f'{surface["lines"]} project lines; {surface["reviewedOnce"]} shared lines reviewed once')
                + line('Specification', bundle.get('specModule') or bundle['specFile']) + '</dl>'
                + '<h3>Trust issues</h3>' + issues(trust['issues']))
    for artifact in bundle['artifacts']:
        evidence += ('<dl>' + line('Artifact', artifact['path']) + line('SHA-256', artifact['sha256'])
                     + line('Link check', 'Passed' if artifact['linkOk'] else 'Not passed') + '</dl>')
    claims = [{k: c[k] for k in ('name', 'short', 'fingerprint')} | {
        'proof': c['proof']['status'], 'review': c['review']['status'],
    } for c in bundle['claims']]
    data = {'snapshotSha': bundle['snapshotSha'], 'subject': bundle['subject'],
            'canAccept': verdict == 'PASS', 'claims': claims}
    # The script's JSON slot is raw text: escape tag delimiters as JSON, not HTML.
    encoded = json.dumps(data).replace('&', r'\u0026').replace('<', r'\u003c').replace('>', r'\u003e')
    template = Template(Path(__file__).with_name('page.html').read_text(encoding='utf-8'))
    return template.substitute(title=h(bundle['title']), state=h(state), state_reason=h(state_reason),
                               verdict=verdict, recorded=f'{review["approved"]} of {review["total"]}',
                               lines=h(surface['lines']), evidence=evidence, banner=banner, data=encoded,
                               templates=''.join(claim_template(c, i) for i, c in enumerate(bundle['claims'])))
