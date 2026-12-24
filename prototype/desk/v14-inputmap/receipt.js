const snapshot = JSON.parse(document.querySelector('#snapshot').textContent);
const articles = [...document.querySelectorAll('article[data-index]')];
const choices = new Map();
const exportButton = document.querySelector('#export');
const dialog = document.querySelector('#receipt');
const receiptText = document.querySelector('#receipt-text');
const copyState = document.querySelector('#copy-state');

function choose(article, choice) {
  const index = Number(article.dataset.index);
  if (choice === 'accept' && (snapshot.fail || !snapshot.claims[index].fingerprint)) return;
  if (choice) choices.set(index, choice);
  else choices.delete(index);
  for (const button of article.querySelectorAll('[data-choice]')) {
    if (button.dataset.choice) button.setAttribute('aria-pressed', Boolean(choice && button.dataset.choice === choice));
    else button.hidden = !choice;
  }
  article.querySelector('.local').textContent = choice
    ? (choice === 'accept' ? 'Accept' : 'Reject') + ' selected for this receipt.'
    : 'No new decision.';
  const left = articles.length - choices.size;
  document.querySelector('#pending').textContent = `${left} ${left === 1 ? 'claim' : 'claims'} with no new decision.`;
  exportButton.disabled = !choices.size;
}

for (const article of articles) {
  for (const button of article.querySelectorAll('[data-choice]')) {
    button.addEventListener('click', () => {
      choose(article, button.dataset.choice);
      if (!button.dataset.choice) article.querySelector('[data-choice="reject"]').focus();
    });
  }
  for (const button of article.querySelectorAll('[data-locate]')) {
    button.addEventListener('click', () => {
      const id = button.dataset.locate;
      const active = button.getAttribute('aria-pressed') !== 'true';
      for (const other of article.querySelectorAll('[data-locate]')) other.setAttribute('aria-pressed', active && other === button);
      for (const point of article.querySelectorAll('[data-row]')) {
        const selected = active && point.dataset.row === id;
        point.classList.toggle('active', selected);
        if (selected) point.parentElement.append(point);
      }
    });
  }
}

exportButton.addEventListener('click', () => {
  const decisions = [...choices.keys()].sort((a, b) => a - b).map(i => ({
    ...snapshot.claims[i], decision: choices.get(i), note: articles[i].querySelector('textarea').value,
  }));
  receiptText.value = JSON.stringify({schema: 'fva-desk-receipt/0', snapshotSha: snapshot.snapshotSha,
    subject: snapshot.subject, at: new Date().toISOString(), decisions}, null, 2);
  copyState.textContent = '';
  dialog.showModal();
});

document.querySelector('#download').addEventListener('click', () => {
  const link = document.createElement('a');
  link.href = URL.createObjectURL(new Blob([receiptText.value], {type: 'application/json'}));
  link.download = 'fva-review-receipt.json';
  link.click();
  setTimeout(() => URL.revokeObjectURL(link.href), 1000);
});

document.querySelector('#copy').addEventListener('click', async () => {
  try {
    await navigator.clipboard.writeText(receiptText.value);
    copyState.textContent = 'Receipt copied.';
  } catch {
    receiptText.focus();
    receiptText.select();
    copyState.textContent = 'Receipt selected. Use your browser’s Copy command.';
  }
});
