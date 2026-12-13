'use strict';
const threads = [...document.querySelectorAll('.thread')];
const decision = thread => thread.querySelector('input:checked')?.value;
const modal = document.querySelector('#receipt');
const json = document.querySelector('#receipt-json');
const submit = document.querySelector('#submit');
const status = document.querySelector('#copy-status');

function refresh() {
  const drafts = threads.filter(decision).length;
  const pending = threads.filter(t => decision(t) ? decision(t) !== 'accept' : t.dataset.approved !== 'true').length;
  document.querySelector('#draft-count').textContent = drafts + (drafts === 1 ? ' draft decision' : ' draft decisions');
  document.querySelector('#pending').textContent = pending + ' pending acceptance';
  submit.disabled = drafts === 0;
}
for (const thread of threads) {
  const clear = thread.querySelector('.clear');
  thread.addEventListener('change', () => {
    clear.hidden = !decision(thread);
    refresh();
  });
  clear.addEventListener('click', () => {
    const selected = thread.querySelector('input:checked');
    selected.checked = false;
    selected.focus();
    clear.hidden = true;
    refresh();
  });
}
submit.addEventListener('click', () => {
  const decisions = threads.flatMap(thread => {
    const chosen = decision(thread);
    if (!chosen || (chosen === 'accept' && thread.querySelector('input:checked').disabled)) return [];
    return [{claim:thread.dataset.claim, fingerprint:thread.dataset.fingerprint || null, decision:chosen,
      note:thread.querySelector('textarea').value}];
  });
  if (!decisions.length) return;
  const {subject, snapshot:snapshotSha} = document.body.dataset;
  json.value = JSON.stringify({schema:'fva-desk-receipt/0', snapshotSha, subject, at:new Date().toISOString(), decisions}, null, 2) + '\n';
  status.textContent = '';
  modal.showModal();
});
document.querySelector('#download').addEventListener('click', () => {
  const href = URL.createObjectURL(new Blob([json.value], {type:'application/json'}));
  const link = document.createElement('a');
  link.href = href;
  link.download = 'fva-review-receipt.json';
  link.click();
  setTimeout(() => URL.revokeObjectURL(href), 1000);
});
document.querySelector('#copy').addEventListener('click', async () => {
  try {
    await navigator.clipboard.writeText(json.value);
    status.textContent = 'Receipt copied.';
  } catch {
    json.focus();
    json.select();
    status.textContent = 'Receipt selected. Use your keyboard to copy it.';
  }
});
refresh();
