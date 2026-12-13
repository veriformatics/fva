(() => {
  const q = (selector) => document.querySelector(selector);
  const get = (id) => document.getElementById(id);
  const data = JSON.parse(get('snapshot-data').textContent);
  const panels = [...document.querySelectorAll('.worksheet article')];
  const rows = [...document.querySelectorAll('.queue button')];
  const buttons = Object.fromEntries([...document.querySelectorAll('[data-key]')].map(b => [b.dataset.key, b]));
  const drafts = Array(panels.length).fill(null);
  const receipt = get('receipt');
  const json = get('receipt-json');
  const announcement = get('announcement');
  let active = 0;

  function update() {
    rows.forEach((row, i) => {
      if (!row.dataset.recorded) row.dataset.recorded = row.querySelector('.marker').textContent;
      row.setAttribute('aria-current', String(i === active));
      row.querySelector('.marker').textContent = drafts[i] ? 'Draft ' + drafts[i] : row.dataset.recorded;
      panels[i].hidden = i !== active;
      panels[i].querySelectorAll('[data-decision]').forEach(button =>
        button.setAttribute('aria-pressed', String(button.dataset.decision === drafts[i])));
      panels[i].querySelector('[data-clear]').disabled = !drafts[i];
    });
    const panel = panels[active];
    buttons.a.disabled = !panel || panel.querySelector('[data-decision=accept]').disabled;
    buttons.r.disabled = buttons.n.disabled = !panel;
    buttons.j.disabled = buttons.k.disabled = panels.length < 2;
    const count = data.claims.filter((claim, i) => !drafts[i] && ['unreviewed', 'stale'].includes(claim.status)).length;
    get('pending').textContent = count + ' pending / ' + panels.length + ' claims';
  }

  function select(i, source) {
    active = i;
    update();
    get('claim-title-' + i).focus({preventScroll: source === 'queue' && !matchMedia('(max-width: 680px)').matches});
  }

  function decide(decision) {
    if (!panels[active] || (decision === 'accept' && buttons.a.disabled)) return;
    if (decision === null && document.activeElement.matches('[data-clear]')) get('claim-title-' + active).focus();
    drafts[active] = decision;
    update();
    announcement.textContent = get('claim-title-' + active).textContent + ': ' +
      (decision ? 'draft ' + decision : 'draft decision cleared') + '.';
  }

  function exportReceipt() {
    const decisions = data.claims.flatMap((claim, i) => drafts[i] ? [{claim: claim.name,
      fingerprint: claim.fingerprint, decision: drafts[i], note: get('note-' + i).value}] : []);
    const record = {schema: 'fva-desk-receipt/0', snapshotSha: data.snapshotSha, subject: data.subject,
      at: new Date().toISOString(), decisions};
    json.value = JSON.stringify(record, null, 2) + '\n';
    get('receipt-count').textContent = decisions.length === 0 ? 'No draft decisions. This receipt records nothing.' :
      decisions.length + (decisions.length === 1 ? ' draft decision. ' : ' draft decisions. ') +
      'The receipt contains only decisions you made here.';
    get('copy-result').textContent = '';
    receipt.showModal();
  }

  const commands = {
    j: () => select((active + 1) % panels.length, 'command'),
    k: () => select((active + panels.length - 1) % panels.length, 'command'),
    a: () => decide('accept'), r: () => decide('reject'), n: () => get('note-' + active).focus(), e: exportReceipt,
  };
  Object.entries(buttons).forEach(([key, b]) => b.addEventListener('click', commands[key]));
  rows.forEach((row, i) => row.addEventListener('click', () => select(i, 'queue')));
  panels.forEach((panel, i) => {
    panel.querySelectorAll('[data-decision]').forEach(b => b.addEventListener('click', () => decide(b.dataset.decision)));
    panel.querySelector('[data-clear]').addEventListener('click', () => decide(null));
    get('note-' + i).addEventListener('keydown', event => {
      if (event.key === 'Escape') get('claim-title-' + i).focus();
    });
  });
  document.addEventListener('keydown', event => {
    if (event.defaultPrevented || event.repeat || event.isComposing || event.altKey || event.ctrlKey || event.metaKey || event.shiftKey ||
        receipt.open || !get('shortcuts').checked || event.target.matches('input,textarea,select,[contenteditable]')) return;
    const button = buttons[event.key];
    if (!Object.hasOwn(buttons,event.key) || button.disabled) return;
    event.preventDefault();
    button.click();
  });
  get('copy').addEventListener('click', async () => {
    try {
      await navigator.clipboard.writeText(json.value);
      get('copy-result').textContent = 'Receipt copied.';
    } catch {
      json.focus();
      json.select();
      get('copy-result').textContent = 'Copy is unavailable. Use your browser’s copy command for the selected JSON.';
    }
  });
  get('download').addEventListener('click', () => {
    const href = URL.createObjectURL(new Blob([json.value], {type: 'application/json'}));
    const anchor = document.createElement('a');
    anchor.href = href;
    anchor.download = 'fva-review-receipt.json';
    anchor.click();
    setTimeout(() => URL.revokeObjectURL(href), 1000);
  });
  update();
})();
