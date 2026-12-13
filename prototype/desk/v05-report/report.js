(() => {
  const report = document.querySelector('#report');
  const rows = [...report.querySelectorAll('[data-claim]')];
  const exportButton = document.querySelector('#export');
  const pending = document.querySelector('#pending');
  const receipt = document.querySelector('#receipt');
  const json = document.querySelector('#receipt-json');
  const download = document.querySelector('#download');
  let url;

  function decisions() {
    return rows.flatMap(row => {
      const choice = row.querySelector('input:checked:not(:disabled)');
      return choice ? [{
        claim: row.dataset.claim,
        fingerprint: row.dataset.fingerprint || null,
        decision: choice.value,
        note: row.querySelector('textarea').value,
      }] : [];
    });
  }

  function changed() {
    const count = decisions().length;
    pending.textContent = rows.length - count + ' pending in this session';
    exportButton.disabled = !count;
    receipt.hidden = true;
    if (url) URL.revokeObjectURL(url);
    url = undefined;
  }

  for (const row of rows) {
    const field = row.querySelector('fieldset');
    const note = field.querySelector('textarea');
    const clear = field.querySelector('.clear');
    const print = row.querySelector('.draft-print');
    function refresh() {
      const choice = field.querySelector('input:checked:not(:disabled)');
      clear.hidden = !choice && !note.value;
      print.hidden = !choice;
      print.textContent = choice ? 'Draft: ' + (choice.value === 'accept' ? 'Accept' : 'Reject') +
        (note.value ? '\n' + note.value : '') : '';
      changed();
    }
    field.addEventListener('input', refresh);
    clear.addEventListener('click', () => {
      field.querySelectorAll('input').forEach(radio => { radio.checked = false; });
      note.value = '';
      field.querySelector('input:not(:disabled)').focus();
      refresh();
    });
    refresh();
  }

  exportButton.addEventListener('click', () => {
    const data = {
      schema: 'fva-desk-receipt/0', snapshotSha: report.dataset.snapshot,
      subject: report.dataset.subject, at: new Date().toISOString(), decisions: decisions(),
    };
    json.value = JSON.stringify(data, null, 2);
    if (url) URL.revokeObjectURL(url);
    url = URL.createObjectURL(new Blob([json.value + '\n'], {type: 'application/json'}));
    download.href = url;
    receipt.hidden = false;
    json.focus();
    json.select();
  });
})();
