'use strict';

const claims = [...document.querySelectorAll('.claim')];
const count = document.querySelector('#draft-count');
const exportButton = document.querySelector('#export');
const receipt = document.querySelector('#receipt');
const text = document.querySelector('#receipt-json');
const download = document.querySelector('#download');
let url;

const chosen = row => row.querySelector('input:checked:not(:disabled)');

function refresh() {
  const n = claims.filter(chosen).length;
  count.textContent = n === 1 ? '1 draft decision' : n + ' draft decisions';
  exportButton.disabled = n === 0;
  receipt.hidden = true;
  if (url) URL.revokeObjectURL(url);
  url = undefined;
  for (const row of claims) row.querySelector('.clear').hidden = !chosen(row);
}

for (const row of claims) {
  row.addEventListener('input', refresh);
  row.querySelector('.clear').addEventListener('click', () => {
    const current = chosen(row);
    if (current) {
      current.checked = false;
      current.focus();
    }
    refresh();
  });
}

exportButton.addEventListener('click', () => {
  const decisions = claims.flatMap(row => {
    const choice = chosen(row);
    return choice ? [{claim: row.dataset.claim, fingerprint: row.dataset.fingerprint || null,
      decision: choice.value, note: row.querySelector('textarea').value}] : [];
  });
  const json = JSON.stringify({schema: 'fva-desk-receipt/0', snapshotSha: document.body.dataset.snapshot,
    subject: document.body.dataset.subject, at: new Date().toISOString(), decisions}, null, 2) + '\n';
  if (url) URL.revokeObjectURL(url);
  url = URL.createObjectURL(new Blob([json], {type: 'application/json'}));
  download.href = url;
  text.value = json;
  receipt.hidden = false;
  text.focus();
  text.select();
});

refresh();
