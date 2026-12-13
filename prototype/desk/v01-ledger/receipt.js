const get = id => document.getElementById(id);
const rows = [...document.querySelectorAll('.entry')];
const selected = row => row.querySelector('input:checked');
const output = get('receipt-output');
const json = get('receipt-json');
const copyStatus = get('copy-status');
let url;

function refresh() {
  let pending = 0;
  let drafted = 0;
  for (const row of rows) {
    const picked = selected(row);
    if (picked) drafted++;
    else if (['unreviewed', 'stale'].includes(row.dataset.recorded)) pending++;
    row.querySelector('.clear').hidden = !picked;
  }
  get('tally').textContent = pending + ' pending / ' + drafted + (drafted === 1 ? ' new decision' : ' new decisions');
  get('export').disabled = !drafted;
  output.hidden = true;
  if (url) URL.revokeObjectURL(url);
  url = undefined;
  copyStatus.textContent = '';
}

for (const row of rows) {
  row.addEventListener('change', refresh);
  row.querySelector('.claim-note').addEventListener('input', refresh);
  row.querySelector('.clear').addEventListener('click', () => {
    const picked = selected(row);
    picked.checked = false;
    picked.focus();
    refresh();
  });
}

get('export').addEventListener('click', () => {
  const root = document.querySelector('main');
  const decisions = rows.flatMap(row => {
    const picked = selected(row);
    if (!picked || picked.disabled) return [];
    return [{claim: row.dataset.claim, fingerprint: row.dataset.fingerprint || null,
             decision: picked.value, note: row.querySelector('.claim-note').value}];
  });
  json.value = JSON.stringify({schema: 'fva-desk-receipt/0', snapshotSha: root.dataset.snapshot,
                               subject: root.dataset.subject, at: new Date().toISOString(), decisions}, null, 2) + '\n';
  if (url) URL.revokeObjectURL(url);
  url = URL.createObjectURL(new Blob([json.value], {type: 'application/json'}));
  const download = get('download');
  download.href = url;
  output.hidden = false;
  download.click();
  json.focus();
  json.select();
});

get('copy').addEventListener('click', async () => {
  try {
    await navigator.clipboard.writeText(json.value);
    copyStatus.textContent = 'Copied receipt JSON.';
  } catch {
    json.focus();
    json.select();
    copyStatus.textContent = 'Receipt selected. Use your browser’s copy command.';
  }
});
refresh();
