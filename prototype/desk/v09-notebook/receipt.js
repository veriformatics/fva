'use strict';
const snapshot = JSON.parse(document.querySelector('#snapshot').textContent);
const entries = Array.from(document.querySelectorAll('fieldset[data-index]'));
const pending = document.querySelector('#pending');
const exportButton = document.querySelector('#export');
const receipt = document.querySelector('#receipt');
const box = document.querySelector('#receipt-box');
const message = document.querySelector('#export-message');
let download;

function decisions() {
  return entries.flatMap(entry => {
    const selected = entry.querySelector('input:checked:not(:disabled)');
    if (!selected) return [];
    const {claim, fingerprint} = snapshot.claims[Number(entry.dataset.index)];
    return [{claim, fingerprint, decision: selected.value, note: entry.querySelector('textarea').value}];
  });
}
function update() {
  const count = decisions().length;
  const remaining = snapshot.claims.filter(claim => !claim.approved).length;
  pending.textContent = remaining + ' of ' + entries.length + ' entries lack current approval. '
    + count + ' new ' + (count === 1 ? 'decision' : 'decisions') + ' in this draft.';
  for (const entry of entries) entry.querySelector('.clear').hidden = !entry.querySelector('input:checked');
  exportButton.disabled = count === 0;
  box.hidden = true;
  message.textContent = '';
}
for (const entry of entries) {
  entry.addEventListener('input', update);
  entry.querySelector('.clear').addEventListener('click', () => {
    const selected = entry.querySelector('input:checked');
    if (!selected) return;
    selected.checked = false;
    selected.focus();
    update();
  });
}
update();
exportButton.addEventListener('click', () => {
  const entries = decisions();
  if (!entries.length) return;
  receipt.value = JSON.stringify({schema:'fva-desk-receipt/0', snapshotSha:snapshot.snapshotSha,
    subject:snapshot.subject, at:new Date().toISOString(), decisions:entries}, null, 2) + '\n';
  box.hidden = false;
  if (download) URL.revokeObjectURL(download);
  download = URL.createObjectURL(new Blob([receipt.value], {type:'application/json'}));
  const link = document.createElement('a');
  link.href = download;
  link.download = 'fva-review-receipt.json';
  link.click();
  message.textContent = 'Receipt ready. Save the download or copy the JSON.';
});
document.querySelector('#copy').addEventListener('click', async () => {
  try {
    await navigator.clipboard.writeText(receipt.value);
    message.textContent = 'Receipt copied.';
  } catch {
    receipt.focus();
    receipt.select();
    message.textContent = 'Receipt selected. Use your keyboard to copy it.';
  }
});
