'use strict';
const $ = (query, node = document) => node.querySelector(query);
const all = (query, node = document) => [...node.querySelectorAll(query)];
const {subject, snapshotSha, claims, initial} = JSON.parse($('#desk-data').textContent);
const panels = all('[data-panel]'), stops = all('[data-go]');
const notes = claims.map((_, i) => $('textarea', panels[i]));
const decisions = claims.map(() => null);
const n = claims.length;
const previous = $('#previous'), next = $('#next'), receipt = $('#receipt');
let step = initial, at = new Date().toISOString();

function paintReceipt() {
  const accepted = decisions.filter(d => d === 'accept').length;
  const rejected = decisions.filter(d => d === 'reject').length;
  const list = $('#summary');
  list.replaceChildren();
  claims.forEach((c, i) => {
    const li = document.createElement('li');
    li.textContent = c.short + ': ' + (decisions[i] ?? 'no new decision') +
      ' (recorded: ' + c.review + ')';
    list.append(li);
  });
  const entries = claims.flatMap(({claim, fingerprint}, i) => decisions[i] ?
    [{claim, fingerprint, decision: decisions[i], note: notes[i].value}] : []);
  receipt.value = JSON.stringify({schema:'fva-desk-receipt/0', snapshotSha, subject, at, decisions:entries}, null, 2);
  $('#export').disabled = $('#copy').disabled = accepted + rejected === 0;
  $('#notice').textContent = '';
}

function paint() {
  panels.forEach((panel, i) => { panel.hidden = step !== i; });
  stops.forEach((stop, i) => {
    if (step === i) stop.setAttribute('aria-current', 'step');
    else stop.removeAttribute('aria-current');
    if (i < n) $('[data-stop-state]', stop).textContent = decisions[i] ?
      (decisions[i] === 'accept' ? 'Accepted here' : 'Rejected here') : claims[i].review;
  });
  const pending = decisions.filter(d => d === null).length;
  $('#progress-label').textContent = (n - pending) + ' of ' + n + ' decided this session';
  $('#pending').textContent = pending + ' pending';
  previous.disabled = step === 0;
  next.hidden = step === n;
  if (step === n) paintReceipt();
  else {
    all('[data-decision]', panels[step]).forEach(button => {
      if (button.dataset.decision) button.setAttribute('aria-pressed', String(decisions[step] === button.dataset.decision));
      else button.disabled = decisions[step] === null;
    });
    next.textContent = step === n - 1 ? 'Review receipt' : decisions[step] === null ? 'Skip for now' : 'Next claim';
  }
}

function go(i) {
  step = i;
  paint();
  $('h2', panels[step]).focus();
}

stops.forEach((stop, i) => stop.addEventListener('click', () => go(i)));
previous.addEventListener('click', () => go(step - 1));
next.addEventListener('click', () => go(step + 1));
claims.forEach((_, i) => {
  notes[i].addEventListener('input', () => { at = new Date().toISOString(); });
  all('[data-decision]', panels[i]).forEach(button => button.addEventListener('click', () => {
    decisions[i] = button.dataset.decision || null;
    at = new Date().toISOString();
    paint();
    if (!decisions[i]) $('[data-decision=reject]', panels[i]).focus();
  }));
});
$('#export').addEventListener('click', () => {
  const link = document.createElement('a');
  const url = URL.createObjectURL(new Blob([receipt.value], {type:'application/json'}));
  link.href = url;
  link.download = 'fva-review-receipt.json';
  link.click();
  setTimeout(() => URL.revokeObjectURL(url), 1000);
  $('#notice').textContent = 'Receipt download started.';
});
$('#copy').addEventListener('click', async () => {
  try {
    await navigator.clipboard.writeText(receipt.value);
    $('#notice').textContent = 'Receipt JSON copied.';
  } catch {
    receipt.focus();
    receipt.select();
    $('#notice').textContent = 'Receipt JSON selected. Use your keyboard shortcut to copy it.';
  }
});
paint();
