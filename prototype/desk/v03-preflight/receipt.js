'use strict';
const snapshot = document.querySelector('#snapshot');
const items = [...document.querySelectorAll('.item')];
const exportButton = document.querySelector('#export');
const counts = document.querySelector('#counts');
const panel = document.querySelector('#receipt-panel');
const json = document.querySelector('#receipt');
const copyStatus = document.querySelector('#copy-status');
const decisions = new Map();

function update() {
  const pending = items.filter(item => !decisions.has(item) && ['unreviewed', 'stale'].includes(item.dataset.review)).length;
  const draft = decisions.size;
  counts.textContent = pending + ' pending. ' + draft + (draft === 1 ? ' draft decision.' : ' draft decisions.');
  exportButton.disabled = !draft;
  panel.hidden = true;
}

for (const item of items) {
  const status = item.querySelector('.item-status');
  const initial = status.textContent;
  const choices = [...item.querySelectorAll('[aria-pressed]')];
  const clear = item.querySelector('[data-choice="clear"]');
  const note = item.querySelector('textarea');
  function choose(choice) {
    if (!item.open) return;
    if (choice === 'accept' && choices[0].disabled) return;
    if (choice) decisions.set(item, choice);
    else decisions.delete(item);
    for (const button of choices) button.setAttribute('aria-pressed', String(button.dataset.choice === choice));
    clear.hidden = !choice;
    status.textContent = choice === 'accept' ? 'Draft accept' : choice === 'reject' ? 'Draft reject' : initial;
    status.dataset.state = choice === 'accept' ? 'approved' : choice === 'reject' ? 'rejected' : item.dataset.review;
    update();
  }
  for (const button of choices) button.addEventListener('click', () => choose(button.dataset.choice));
  clear.addEventListener('click', () => {
    choose(null);
    choices.find(button => !button.disabled).focus();
  });
  note.addEventListener('input', update);
}

exportButton.addEventListener('click', () => {
  if (!decisions.size) return;
  const receipt = {
    schema: 'fva-desk-receipt/0',
    snapshotSha: snapshot.dataset.sha,
    subject: snapshot.dataset.subject,
    at: new Date().toISOString(),
    decisions: items.filter(item => decisions.has(item)).map(item => ({
      claim: item.dataset.claim,
      fingerprint: item.dataset.fingerprint || null,
      decision: decisions.get(item),
      note: item.querySelector('textarea').value,
    })),
  };
  json.value = JSON.stringify(receipt, null, 2) + '\n';
  panel.hidden = false;
  copyStatus.textContent = '';
  const download = document.createElement('a');
  const url = URL.createObjectURL(new Blob([json.value], { type: 'application/json' }));
  download.href = url;
  download.download = 'fva-review-receipt.json';
  download.click();
  setTimeout(() => URL.revokeObjectURL(url), 3000);
});

document.querySelector('#copy').addEventListener('click', async () => {
  try {
    await navigator.clipboard.writeText(json.value);
    copyStatus.textContent = 'Copied.';
  } catch {
    json.focus();
    json.select();
    copyStatus.textContent = 'JSON selected. Use your browser’s copy shortcut.';
  }
});
