(() => {
  'use strict';
  const el = id => document.getElementById(id);
  const coins = Array.from(document.querySelectorAll('.tosses span'));
  const modes = document.querySelectorAll('[data-span]');
  let span = 2, start = 0;
  function draw() {
    const window = coins.slice(start, start + span).map(coin => coin.textContent);
    const weights = span === 2 ? [1, 1] : [1, 2, 2];
    const limit = span === 2 ? 1 : 3;
    const values = window.map((coin, i) => coin === 'H' ? weights[i] : 0);
    const total = values.reduce((sum, x) => sum + x, 0);
    const ring = total > limit;
    el('frame').style.left = (100 * start / coins.length) + '%';
    el('frame').style.width = (100 * span / coins.length) + '%';
    el('frame').classList.toggle('ring', ring);
    coins.forEach((coin,i) => coin.classList.toggle('dim', i < start || i >= start + span));
    modes.forEach(b => b.setAttribute('aria-pressed', String(+b.dataset.span === span)));
    el('step').textContent = 'Check ' + (start + 1) + ' · ' + window.join('');
    el('score').textContent = values.join(' + ') + ' = ' + total + '. Ring above ' + limit + '.';
    el('weights').textContent = span === 2 ? 'Each toss has weight 1.' : 'Multiply the tosses by 1, 2 and 2, oldest first.';
    el('signal').textContent = ring ? 'Alarm' : 'Pass';
    el('signal').classList.toggle('ring', ring);
    el('next').disabled = ring || start + span === coins.length;
    el('prev').disabled = el('reset').disabled = start === 0;
  }
  modes.forEach(b => b.addEventListener('click', () => {
    if (+b.dataset.span !== span) {span = +b.dataset.span; start = 0; draw();}
  }));
  el('prev').addEventListener('click', () => { start--; draw(); });
  el('next').addEventListener('click', () => { start++; draw(); });
  el('reset').addEventListener('click', () => { start = 0; draw(); });
  draw();

  // Integer targets keep every decision away from the rounding boundaries.
  const [shortcut, mean, bound] = Array.from(document.querySelectorAll('.bar-row strong'), n => +n.textContent);
  const limit = el('limit');
  function screen() {
    const t = Number(limit.value);
    el('threshold').textContent = t + ' windows';
    limit.setAttribute('aria-valuetext', t + ' windows');
    document.querySelector('.target').style.setProperty('--target', (100 * t / Number(limit.max)) + '%');
    const shortcutText = shortcut <= t ? 'the proposed formula would approve the chart.' : 'the proposed formula exceeds the target.';
    const actual = mean <= t ? 'The true mean meets the target.' : 'The true mean exceeds the target.';
    const certified = bound <= t ? 'The proven upper bound also certifies a pass.' : 'The proven upper bound alone leaves the decision open.';
    el('decision').textContent = 'At ' + t + ' ' + shortcutText + ' ' + actual + ' ' + certified;
  }
  limit.addEventListener('input', screen);
  screen();
})();
