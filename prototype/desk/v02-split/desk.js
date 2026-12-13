'use strict';
const $ = (id) => document.getElementById(id);
const data = JSON.parse($('bundle').textContent);
const claims = data.claims;
const rows = Array.from(document.querySelectorAll('.claim-select'));
const dialogs = document.querySelector('dialog');
const drafts = new Map();
const notes = new Map();
const states = {approved:'✓ Accepted', rejected:'× Rejected', stale:'↻ Stale', unreviewed:'◇ Unreviewed'};
let current = 0;
let receiptURL;
function refresh() {
  let pending = 0;
  rows.forEach((row, i) => {
    const draft = drafts.get(i);
    const original = claims[i].review.status;
    pending += !(draft ? draft === 'accept' : original === 'approved');
    row.querySelector('.row-status').textContent = draft === 'accept' ? '✓ Accept draft' :
      draft === 'reject' ? '× Reject draft' : states[original];
    row.toggleAttribute('aria-current', i === current);
    if (i === current) row.setAttribute('aria-current', 'true');
    $('claim-' + i).hidden = i !== current;
  });
  $('pending').textContent = pending + ' pending approval';
  $('draft-count').textContent = drafts.size ? drafts.size + ' draft ' + (drafts.size === 1 ? 'decision' : 'decisions') : 'No draft decisions';
  $('export').disabled = drafts.size === 0;
  const claim = claims[current];
  if (!claim) return;
  $('target').textContent = claim.short;
  $('note').value = notes.get(current) || '';
  const draft = drafts.get(current);
  $('draft-state').textContent = draft ? (draft === 'accept' ? 'Accept draft' : 'Reject draft') : 'No draft decision';
  const block = !data.passTrust ? 'Accept is unavailable because trust failed.' :
    !claim.fingerprint ? 'Accept is unavailable because the statement has no fingerprint.' : '';
  $('accept').disabled = !!block;
  $('blocked').hidden = !block;
  $('blocked').textContent = block;
  ['accept','reject'].forEach(k => $(k).setAttribute('aria-pressed', draft === k));
}
rows.forEach((row, i) => row.addEventListener('click', () => {
  current = i;
  refresh();
  $('evidence').scrollTop = 0;
  $('claim-' + i).querySelector('h2').focus({preventScroll:true});
  if (matchMedia('(max-width:760px)').matches) $('evidence').scrollIntoView({block:'start'});
}));
$('note').addEventListener('input', (e) => notes.set(current, e.target.value));
['accept','reject'].forEach(decision => $(decision).addEventListener('click', () => {
  if (decision === 'accept' && (!data.passTrust || !claims[current].fingerprint)) return;
  if (drafts.get(current) === decision) drafts.delete(current);
  else drafts.set(current, decision);
  refresh();
}));
$('export').addEventListener('click', () => {
  const decisions = claims.flatMap((claim, i) => drafts.has(i) ? [{
    claim:claim.name, fingerprint:claim.fingerprint, decision:drafts.get(i), note:notes.get(i) || ''
  }] : []);
  const receipt = {schema:'fva-desk-receipt/0', snapshotSha:data.snapshotSha,
    subject:data.subject, at:new Date().toISOString(), decisions};
  const json = JSON.stringify(receipt, null, 2) + '\n';
  $('receipt').value = json;
  if (receiptURL) URL.revokeObjectURL(receiptURL);
  receiptURL = URL.createObjectURL(new Blob([json], {type:'application/json'}));
  dialogs.querySelector('.download').href = receiptURL;
  dialogs.showModal();
});
refresh();
