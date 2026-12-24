"""An input atlas maps each claim’s input space and puts the review decision beside it."""
from html import escape
from math import log2
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
REVIEW = {'approved': 'Accepted', 'rejected': 'Rejected', 'stale': 'Stale', 'unreviewed': 'Unreviewed'}


def h(x):
    return escape(str(x), quote=True)


def para(x):
    return f'<p>{h(x)}</p>' if x else ''


def detail(title, body):
    return f'<details><summary>{h(title)}</summary>{body}</details>'


def label(x, y, value, anchor='start'):
    return f'<text x="{x}" y="{y}" text-anchor="{anchor}">{h(value)}</text>'


def graph(title, caption, body, height):
    return (f'<figure><div class="plate"><strong>{h(title)}</strong>'
            f'<svg viewBox="0 0 440 {height}" role="img" aria-label="{h(title)}">{body}</svg></div>'
            f'<figcaption>{h(caption)}</figcaption></figure>')


def valid(args, count):
    return len(args) == count and all(type(v) is int and 0 <= v < 2**32 for v in args)


def clamp_map(rows):
    buckets = [[[] for _ in range(3)] for _ in range(2)]
    for i, row in enumerate(rows, 1):
        if valid(row['args'], 3):
            x, lo, hi = (v if v < 2**31 else v - 2**32 for v in row['args'])
            buckets[lo > hi][0 if x < lo else 2 if x > hi else 1].append(i)
    cells = [label(96 + i * 116, 27, t) for i, t in enumerate(('x < lo', 'lo ≤ x ≤ hi', 'x ≥ lo, x > hi'))]
    for r, bounds in enumerate(('lo ≤ hi', 'lo > hi')):
        y = 40 + r * 64
        cells.append(label(7, y + 25, bounds))
        for j, outcome in enumerate(('Returns lo', 'Returns x', 'Returns hi')):
            x = 86 + j * 116
            ids = buckets[r][j]
            empty = r == 1 and j == 1
            cls = 'absent' if empty else 'zone'
            cells.append(f'<rect class="{cls}" x="{x}" y="{y}" width="113" height="58"/>')
            cells.append(label(x + 10, y + 20, 'No inputs' if empty else outcome))
            if ids:
                compact = str(ids[0]) if len(ids) == 1 else f'{ids[0]}–{ids[-1]}' if ids[-1] - ids[0] + 1 == len(ids) else f'{len(ids)} rows'
                cells.append(label(x + 10, y + 43, '• ' + compact))
    return graph('Signed branch map', 'Read left to right. With reversed bounds, the middle region is empty. Numbers and ranges identify example rows; a count marks nonconsecutive rows.', ''.join(cells), 174)


def axes_map(rows, params):
    pair = len(params) == 2
    left, right = 54, 389
    top, base = (28, 176) if pair else (22, 65)
    def lift(n):
        return log2(n + 1) / 32
    ticks = ((0, '0'), (255, '2⁸ − 1'), (65535, '2¹⁶ − 1'), (2**24-1, '2²⁴ − 1'), (2**32-1, '2³² − 1'))
    grid = [f'<rect class="zone" x="{left}" y="{top}" width="{right-left}" height="{base-top}"/>']
    for n, value in ticks:
        x = left + lift(n) * (right-left)
        y = base - lift(n) * (base-top)
        grid += [f'<path class="grid" d="M {x} {top} V {base}"/>', label(x, base + 18, value, 'middle')]
        if pair:
            grid += [f'<path class="grid" d="M {left} {y} H {right}"/>', label(left - 8, y + 4, value, 'end')]
    grid.append(f'<path class="axis" d="M {left} {top} V {base} H {right}"/>')
    grid.append(label(right, base + 40, params[0]['name'][:20], 'end'))
    if pair:
        grid.append(label(left, 16, params[1]['name'][:20]))
    for i, row in enumerate(rows, 1):
        args = row['args']
        if valid(args, len(params)):
            x = left + lift(args[0]) * (right-left)
            y = base - lift(args[1]) * (base-top) if pair else (top + base) / 2
            grid.append(f'<circle class="point" data-row="{i}" cx="{x:.2f}" cy="{y:.2f}" r="4.5"/>')
    return graph('Input plane' if pair else 'Input number line', 'Dots show examples, not proof coverage. Axes display unsigned bit values on a log₂(1 + value) scale. Select an example number to locate its dot.', ''.join(grid), base + 46)


def memory_map():
    lines = ('<path class="zone" d="M66 156 V42 L378 156 Z"/>'
             '<path class="axis" d="M66 42 V156 H378"/>'
             '<path class="boundary" d="M66 42 L378 156"/>')
    labels = (label(66, 25, 'Array length (words)') + label(58, 47, '16,384', 'end') +
              label(58, 160, '0', 'end') + label(378, 175, '65,536', 'middle') +
              label(378, 197, 'Address (bytes)', 'end') + label(92, 132, 'In bounds') +
              label(220, 66, 'Outside the claim'))
    return graph('Memory boundary', 'This diagram shows the bound p + 4 × length ≤ 65,536, including the diagonal. It does not show the array contents. No example points were recorded.', lines + labels, 205)


def picture(c, params, rows):
    if (c['catalog'] or {}).get('pattern') == 'clamp-s32' and [p['bits'] for p in params] == [32]*3:
        return clamp_map(rows), 0
    statement = c['statement'] or ''
    if not rows and 'p.toNat + 4 * xs.length ≤ 65536 →' in statement and 'ReturnsAfterWrite' in statement:
        return memory_map(), 0
    if len(params) in (1, 2) and all(p['bits'] == 32 for p in params) and any(valid(r['args'], len(params)) for r in rows):
        return axes_map(rows, params), len(params)
    return '<div class="no-map"><strong>Read the claim in words</strong><p>No input map is available for this claim.</p></div>', 0


def value(v):
    if v is None or v == []:
        return '—'
    if isinstance(v, bool):
        return 'Yes' if v else 'No'
    return ', '.join(map(str, v)) if isinstance(v, list) else str(v)


def table(rows, plotted):
    if not rows:
        return ''
    body = []
    for i, row in enumerate(rows, 1):
        mark = f'<button class="locator" type="button" data-locate="{i}" aria-pressed="false" aria-label="Locate example {i}">{i}</button>' if plotted and valid(row['args'], plotted) else i
        body.append(f'<tr><th scope="row">{mark}</th>' + ''.join(f'<td>{h(value(row.get(key)))}</td>' for key in ('args', 'spec', 'binary', 'holds', 'status')) + '</tr>')
    head = ''.join(f'<th scope="col">{x}</th>' for x in ('Example', 'Inputs', 'Spec', 'Binary', 'Holds', 'Status'))
    return detail(f'Recorded examples ({len(rows)})', '<div class="scroll" tabindex="0" role="region" aria-label="Example values"><table><thead><tr>' + head + '</tr></thead><tbody>' + ''.join(body) + '</tbody></table></div>')


def shown(args):
    """Typed unsigned values (`i32:4294967295`) as signed ones, wasmtime's form of a result."""
    out = []
    for a in args:
        ty, v = a.split(':')
        w, v = int(ty[1:]), int(v)
        out.append(str(v - 2**w if v >> (w - 1) else v))
    return ', '.join(out)


def outcome(v):
    return f'fails ({v})' if isinstance(v, str) else 'returns ' + ', '.join(str(x) for x in v)


def tests_note(t, planted):
    """What testing found for one claim: warnings first, then what the claim leaves open."""
    if not t:
        return ''
    out = []
    if t.get('mentionsArtifact') is False:
        out.append('<p class="warning"><strong>This claim does not mention this program.</strong> It can say nothing about it.</p>')
    elif t.get('holdsForAnyArtifact'):
        out.append('<p class="warning"><strong>This claim says nothing about this program.</strong> It holds for every program.</p>')
    if t.get('redefines'):
        out.append('<p class="warning"><strong>The spec changes the meaning of ordinary notation.</strong> '
                   'An operator in this claim does not mean what it normally means. The review source defines its own '
                   + ', '.join(f'<code>{h(x)}</code>' for x in t['redefines']) + '.</p>')
    x = t.get('counterexample')
    if x:
        says = f" The claim says {shown(x['claimSays'])}." if 'claimSays' in x else ' That breaks the claim.'
        out.append(f'<p class="warning"><strong>An input breaks this claim.</strong> '
                   f"{h(t['export'])}({h(shown(x['args']))}) {h(outcome(x['wasmReturns']))}.{h(says)}</p>")
    elif t.get('tested'):
        out.append(f"<p>{t['tested']} generated inputs ran on the program. None breaks this claim.</p>")
        if t.get('unjudged') or t.get('note'):
            out.append('<p>More inputs were too costly to judge. They show nothing.</p>')
    else:
        out.append('<p>No generated input could test this claim.</p>')
    left = [u for u in (planted or {}).get('unnoticed', []) if u['export'] == t.get('export')]
    if left:
        items = ''.join(f"<li>{h(u['export'])}({h(shown(u['args']))}) {h(outcome(u['original']))}. "
                        f"A changed program {h(outcome(u['changed']))}.</li>" for u in left)
        out.append(f'<p class="warning"><strong>The claims may leave behavior open.</strong> '
                   f'{len(left)} planted {"change" if len(left) == 1 else "changes"} to the program broke no claim on these inputs. This is a gap only if the program must keep that behavior.</p>'
                   + detail('Changes that no claim notices', f'<ul>{items}</ul>'))
    if x or left:
        out.append('<p>Numbers are signed.</p>')
    return '<section class="tests" aria-label="Test results"><strong>Tests</strong>' + ''.join(out) + '</section>'


def claim(c, i, fail, tests=None):
    ex = c['explain'] or {}
    rows = ex.get('examples') or []
    scene, plotted = picture(c, ex.get('params') or [], rows)
    rule = c['catalog'] or c['controlled']
    sentence = rule.get('sentence') or rule.get('text')
    name = 'Reviewed catalog pattern' if c['catalog'] else 'Controlled language'
    said = (((tests or {}).get('claims') or {}).get(c['name']) or {}).get('says', '')
    prose = para(ex.get('summary') or c['intent'] or said.replace('`', ''))
    if sentence:
        prose = f'<div class="rule"><strong>{name}</strong>{para(sentence)}</div>' + prose
    elif rule.get('reason'):
        prose += para(rule['reason'])
    lean = detail('Elaborated Lean statement', f'<pre>{h(c["statement"])}</pre>') if c['statement'] else para('No elaborated statement in this snapshot.')
    facts = ''.join(f'<dt>{key.capitalize()}</dt><dd>{h(value(c["proof"][key]))}</dd>'
                    for key in ('theorems', 'witness', 'axioms', 'domain', 'issues') if c['proof'].get(key))
    if facts:
        lean += detail('Proof details', '<dl>' + facts + '</dl>')
    approval = c['review']['approval'] or {}
    saved = para('Prior decision does not match this claim’s fingerprint.') if c['review']['status'] == 'stale' else ''
    saved += para(approval.get('note'))
    disabled = ' disabled' if fail or not c['fingerprint'] else ''
    why = ('This snapshot failed proof checks.' if fail else 'This claim has no fingerprint.') if disabled else ''
    warning = ' warning' if c['proof']['status'] != 'proven' else ''
    return f'''<article id="claim-{i}" data-index="{i}">
      <header class="claim-head"><h2>{h(c['short'])}</h2><span class="proof{warning}">Proof: {h(c['proof']['status'])}</span></header>
      <div class="claim-grid"><div>{scene}{table(rows, plotted)}</div>
      <div class="margin">{prose}{tests_note(((tests or {}).get('claims') or {}).get(c['name']), (tests or {}).get('planted'))}{lean}<fieldset><legend>Record a decision</legend>
      <p class="saved">Snapshot review: <strong>{h(REVIEW.get(c['review']['status'], c['review']['status']))}</strong></p>{saved}
      <label for="note-{i}">Review note</label><textarea id="note-{i}" rows="2"></textarea>
      <div class="actions"><button type="button" aria-pressed="false" data-choice="accept"{disabled}>Accept</button>
      <button type="button" aria-pressed="false" data-choice="reject">Reject</button>
      <button type="button" data-choice="" hidden>Clear</button></div>
      {para(why)}<p class="local" aria-live="polite">No new decision.</p></fieldset></div></div></article>'''


def render(b):
    trust, review, claims = b['trust'], b['review'], b['claims']
    fail = trust['verdict'] == 'fail' or review['state'] == 'FAIL'
    hint = {'FAIL': 'Proof checks failed. You can reject claims, but cannot accept them.',
            'VERIFIED': 'Proof checks passed and every claim has a current approval.',
            'PROVEN, UNREVIEWED': 'Proof checks passed. Some claims still lack current approval.'}
    kernels = ', '.join(f"{k['kernel']}: {k['status']}" for k in trust['kernels']) or 'None reported'
    issues = ''.join(f'<li><strong>{h(i["tag"])}</strong> {h(i["text"])}</li>' for i in trust['issues'])
    issues = f'<ul>{issues}</ul>' if issues else ''
    ex = b['explain']
    explain = para('No saved plain-English explanation.' if ex is None else 'The saved explanation is stale.' if ex['stale'] else '')
    if ex and ex['injection']:
        explain += para('The explanation reports untrusted instructions: ' + value(ex['injection']))
    index = ''.join(f'<a href="#claim-{i}">{h(c["short"])} <small>{h(REVIEW.get(c["review"]["status"], c["review"]["status"]))}</small></a>' for i, c in enumerate(claims))
    data = {'snapshotSha': b['snapshotSha'], 'subject': b['subject'], 'fail': fail,
            'claims': [{'claim': c['name'], 'fingerprint': c['fingerprint']} for c in claims]}
    payload = json.dumps(data, ensure_ascii=True).translate({ord(c): chr(92) + f'u{ord(c):04x}' for c in '<>&'})
    css = (HERE / 'atlas.css').read_text()
    js = (HERE / 'receipt.js').read_text()
    open_exports = (b.get('tests') or {}).get('exportsWithoutTestedClaim') or []
    if open_exports:
        explain += para('No tested claim covers these functions: ' + ', '.join(open_exports) + '.')
    source = detail('Review source', '<pre>' + h(b['specSource']) + '</pre>')
    return f'''<!doctype html><html lang="en"><head><meta charset="utf-8">
    <meta name="viewport" content="width=device-width, initial-scale=1"><title>Input atlas | {h(b['title'])}</title>
    <style>{css}</style></head><body><main>
    <header class="hero"><div><p class="mast">FVA Review Desk</p><h1>Input atlas</h1>
    <p class="subject">{h(b['title'])}</p></div><section class="snapshot" aria-label="Snapshot state">
    <strong class="status{' warning' if fail else ''}">{h(review['state'])}</strong>{para(hint.get(review['state']))}
    <p>{h(review['approved'])} of {h(review['total'])} claims accepted in this snapshot.</p></section></header>
    <section class="evidence" aria-label="Proof evidence"><dl><dt>Trust verdict</dt><dd>{h(trust['verdict'].upper())}</dd>
    <dt>Review surface</dt><dd>{h(trust['surface']['lines'])} lines</dd><dt>Replay kernels</dt><dd>{h(kernels)}</dd></dl>{issues}{explain}{source}</section>
    <nav class="claim-index" aria-label="Jump to a claim">{index}</nav>
    <section class="receipt-bar" aria-label="New review decisions"><p id="pending" role="status">{len(claims)} {'claim' if len(claims) == 1 else 'claims'} with no new decision.</p>
    <button type="button" id="export" disabled>Export receipt</button></section>
    <dialog id="receipt" aria-labelledby="receipt-title"><h2 id="receipt-title">Review receipt</h2>
    <p>Download this receipt or copy the JSON to import it into FVA. The snapshot has not changed.</p>
    <label for="receipt-text">Receipt JSON</label><textarea id="receipt-text" rows="10" readonly></textarea>
    <div class="actions"><button type="button" id="download">Download JSON</button><button type="button" id="copy">Copy JSON</button>
    <form method="dialog"><button>Close</button></form></div><p id="copy-state" role="status"></p></dialog>
    {''.join(claim(c, i, fail, b.get('tests')) for i, c in enumerate(claims))}
    </main><script id="snapshot" type="application/json">{payload}</script><script>{js}</script></body></html>'''
