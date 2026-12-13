const main = document.querySelector('main');
const clauses = [...main.querySelectorAll('.clause')];
const exportButton = document.querySelector('#export');
const receipt = document.querySelector('#receipt');
const receiptJson = document.querySelector('#receipt-json');
const exportState = document.querySelector('#export-state');

function refresh() {
  const drafts = clauses.filter(clause => clause.dataset.mark);
  document.querySelector('#drafts').textContent = drafts.length;
  document.querySelector('#pending').textContent = clauses.filter(
    clause => clause.dataset.pending === 'true' && !clause.dataset.mark).length;
  exportButton.disabled = !drafts.length;
  receipt.hidden = true;
  exportState.textContent = '';
}

for (const clause of clauses) {
  const buttons = [...clause.querySelectorAll('[data-decision]')];
  for (const button of buttons) button.addEventListener('click', () => {
    const mark = button.dataset.decision;
    clause.dataset.mark = clause.dataset.mark === mark ? '' : mark;
    for (const option of buttons) {
      option.setAttribute('aria-pressed', option.dataset.decision === clause.dataset.mark);
    }
    clause.querySelector('.mark-state').textContent =
      {accept: 'Initialed', reject: 'Struck out', '': 'Mark cleared'}[clause.dataset.mark];
    refresh();
  });
  clause.querySelector('textarea').addEventListener('input', refresh);
}

exportButton.addEventListener('click', () => {
  const decisions = clauses.filter(clause => clause.dataset.mark).map(clause => ({
    ...JSON.parse(clause.dataset.binding),
    decision: clause.dataset.mark,
    note: clause.querySelector('textarea').value
  }));
  const payload = {schema: 'fva-desk-receipt/0', ...JSON.parse(main.dataset.receipt),
    at: new Date().toISOString(), decisions};
  receiptJson.value = JSON.stringify(payload, null, 2) + '\n';
  receipt.hidden = false;
  const url = URL.createObjectURL(new Blob([receiptJson.value], {type: 'application/json'}));
  const link = document.createElement('a');
  link.href = url;
  link.download = 'fva-review-receipt.json';
  link.click();
  setTimeout(() => URL.revokeObjectURL(url), 1000);
  exportState.textContent = 'Receipt ready.';
});

document.querySelector('#copy').addEventListener('click', async () => {
  try {
    await navigator.clipboard.writeText(receiptJson.value);
    exportState.textContent = 'Receipt copied.';
  } catch {
    receiptJson.focus();
    receiptJson.select();
    exportState.textContent = 'Receipt selected. Use your browser’s Copy command.';
  }
});
