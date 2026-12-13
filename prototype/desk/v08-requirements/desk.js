(() => {
  const snapshot = JSON.parse(document.querySelector('#snapshot-data').textContent);
  const editors = [...document.querySelectorAll('[data-claim]')];
  const count = document.querySelector('#count');
  const exportButton = document.querySelector('#export');
  const output = document.querySelector('#receipt-output');
  const json = document.querySelector('#receipt-json');

  function decisions() {
    return editors.flatMap(editor => {
      const choice = editor.querySelector('input:checked:not(:disabled)');
      return choice ? [{
        ...snapshot.claims[Number(editor.dataset.claim)],
        decision: choice.value,
        note: editor.querySelector('textarea').value,
      }] : [];
    });
  }

  function update() {
    const n = decisions().length;
    count.textContent = n + (n === 1 ? ' new decision.' : ' new decisions.');
    exportButton.disabled = n === 0;
    output.hidden = true;
  }

  for (const editor of editors) {
    const clear = editor.querySelector('.clear');
    const note = editor.querySelector('textarea');
    editor.addEventListener('change', event => {
      if (event.target.type === 'radio') clear.hidden = false;
      update();
    });
    note.addEventListener('input', () => { output.hidden = true; });
    clear.addEventListener('click', () => {
      const choice = editor.querySelector('input:checked');
      if (!choice) return;
      choice.checked = false;
      clear.hidden = true;
      choice.focus();
      update();
    });
  }

  exportButton.addEventListener('click', () => {
    const reviewed = decisions();
    if (!reviewed.length) return;
    json.value = JSON.stringify({
      schema: 'fva-desk-receipt/0', snapshotSha: snapshot.snapshotSha,
      subject: snapshot.subject, at: new Date().toISOString(), decisions: reviewed,
    }, null, 2);
    output.hidden = false;
    const url = URL.createObjectURL(new Blob([json.value + '\n'], {type:'application/json'}));
    const a = document.createElement('a');
    a.href = url;
    a.download = 'fva-review-receipt.json';
    a.click();
    setTimeout(() => URL.revokeObjectURL(url), 1000);
    json.focus();
    json.select();
  });
})();
