'use strict';
const template = JSON.parse(document.body.dataset.receipt);
const turns = Array.from(document.querySelectorAll('[data-review]'));
const json = document.querySelector('#receipt-json');
const count = document.querySelector('#receipt-count');
const message = document.querySelector('#copy-status');
const download = document.querySelector('#download');
const copy = document.querySelector('#copy');
const drafts = new Map();

function update() {
  const decisions = turns.filter(turn => drafts.has(turn)).map(turn => ({
    claim: turn.dataset.name,
    fingerprint: turn.dataset.fingerprint || null,
    decision: drafts.get(turn),
    note: turn.querySelector('.note').value,
  }));
  const pending = turns.filter(turn => !drafts.has(turn) &&
    ['unreviewed', 'stale'].includes(turn.dataset.review)).length;
  const progress = document.querySelector('#pending');
  progress.firstElementChild.textContent = pending;
  progress.lastChild.textContent = pending === 1 ? ' pending reply' : ' pending replies';
  count.textContent = decisions.length
    ? decisions.length + (decisions.length === 1 ? ' new decision.' : ' new decisions.')
    : 'No new decisions.';
  json.value = JSON.stringify({...template, at: new Date().toISOString(), decisions}, null, 2) + String.fromCharCode(10);
  download.disabled = copy.disabled = !decisions.length;
  message.textContent = '';
}

for (const turn of turns) {
  const buttons = Array.from(turn.querySelectorAll('[data-decision]'));
  const clear = turn.querySelector('.clear');
  function reply(value) {
    if (value) drafts.set(turn, value);
    else drafts.delete(turn);
    for (const button of buttons) {
      button.setAttribute('aria-pressed', String(button.dataset.decision === value));
    }
    turn.querySelector('.draft').textContent = value === 'accept' ? 'Draft: accept' :
      value === 'reject' ? 'Draft: reject' : 'No new reply';
    clear.hidden = !value;
    update();
  }
  for (const button of buttons) {
    button.addEventListener('click', () => { if (!button.disabled) reply(button.dataset.decision); });
  }
  clear.addEventListener('click', () => {
    reply(null);
    turn.querySelector('.note').focus();
  });
  turn.querySelector('.note').addEventListener('input', () => { if (drafts.has(turn)) update(); });
}

download.addEventListener('click', () => {
  if (download.disabled) return;
  const url = URL.createObjectURL(new Blob([json.value], {type: 'application/json'}));
  const link = document.createElement('a');
  link.href = url;
  link.download = 'fva-review-receipt.json';
  document.body.append(link);
  link.click();
  link.remove();
  setTimeout(() => URL.revokeObjectURL(url), 1000);
});
copy.addEventListener('click', async () => {
  try {
    await navigator.clipboard.writeText(json.value);
    message.textContent = 'Copied the receipt.';
  } catch {
    json.select();
    json.focus();
    message.textContent = 'The clipboard is unavailable. Copy the selected JSON.';
  }
});
update();
