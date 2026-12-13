const claims = [...document.querySelectorAll('.claim')];
const exportButton = document.querySelector('#export');
const output = document.querySelector('#receipt-output');
const receiptText = document.querySelector('#receipt-json');
const selected = claim => claim.querySelector('input:checked:not(:disabled)');

function refresh() {
  let pending = 0, drafts = 0;
  for (const claim of claims) {
    const draft = selected(claim);
    claim.querySelector('.clear').hidden = !draft;
    if (draft) drafts++;
    else if (['unreviewed', 'stale'].includes(claim.dataset.status)) pending++;
  }
  document.querySelector('#tally').textContent =
    pending + ' pending · ' + drafts + (drafts === 1 ? ' draft decision' : ' draft decisions');
  exportButton.disabled = drafts === 0;
  output.hidden = true;
}
for (const claim of claims) {
  claim.addEventListener('input', refresh);
  claim.querySelector('.clear').addEventListener('click', () => {
    const draft = selected(claim);
    if (!draft) return;
    draft.checked = false;
    draft.focus();
    refresh();
  });
}
exportButton.addEventListener('click', () => {
  const decisions = claims.flatMap(claim => {
    const draft = selected(claim);
    if (!draft) return [];
    return [{claim: claim.dataset.claim, fingerprint: claim.dataset.fingerprint || null,
             decision: draft.value, note: claim.querySelector('textarea').value}];
  });
  if (!decisions.length) return;
  const {snapshot, subject} = document.body.dataset;
  const payload = JSON.stringify({schema: 'fva-desk-receipt/0', snapshotSha: snapshot, subject,
                                  at: new Date().toISOString(), decisions}, null, 2) + '\n';
  output.hidden = false;
  receiptText.value = payload;
  const link = document.createElement('a');
  link.href = URL.createObjectURL(new Blob([payload], {type: 'application/json'}));
  link.download = 'fva-desk-receipt.json';
  link.click();
  setTimeout(() => URL.revokeObjectURL(link.href), 1000);
});
refresh();
