// Offline replay of a SchurLab run download. No browser or packages required.
'use strict';
const fs = require('node:fs');
const path = require('node:path');
const Schur = require('./check.js');
const {Search} = require('./engine.js');
const limit = 5_000_000;
const integer = (n, lo, hi) => Number.isSafeInteger(n) && n >= lo && n <= hi;

function replay(file, allowLong) {
  const info = fs.statSync(file);
  if (!info.isFile() || info.size > 65536) throw Error('Expected a run file of at most 64 KiB.');
  let run;
  try { run = JSON.parse(fs.readFileSync(file, 'utf8')); }
  catch { throw Error('Could not read the run as JSON.'); }
  if (run?.tool !== 'SchurLab' || run.version !== 1 || !Array.isArray(run.progress) || !run.progress.length) {
    throw Error('Expected a SchurLab v1 run with worker progress. A coloring alone cannot be replayed.');
  }
  const {word, initial, progress} = run;
  for (const value of [initial, word]) {
    if (!Schur.valid(value) || value.length !== 539) throw Error('Both colorings must be 539 digits from 1 to 6.');
  }
  const start = Schur.check(initial).score;
  const final = Schur.check(word);
  let total = 0, lowest = start;
  for (const [i, p] of progress.entries()) {
    if (!integer(p?.seed, 1, 2147483647) || !['repair', 'explore', 'restart'].includes(p.mode) ||
        !integer(p.best, 0, start) || !integer(p.steps, 0, Number.MAX_SAFE_INTEGER - total)) {
      throw Error('Invalid seed, mode, best score or move count for worker ' + (i + 1) + '.');
    }
    total += p.steps;
    lowest = Math.min(lowest, p.best);
  }
  if (final.score !== lowest) throw Error('The saved word does not have the reported minimum score.');
  if (!allowLong && total > limit) {
    throw Error('Run exceeds 5,000,000 total moves. Add --allow-long to replay all ' + total + ' moves.');
  }

  const baseline = fs.readFileSync(path.join(__dirname, 'mckenna538.word'), 'utf8').trim();
  let matched = false;
  for (const [i, {mode, seed, steps, best}] of progress.entries()) {
    const search = new Search({word: initial, baseline, mode, seed});
    while (search.steps < steps && search.score) search.advance();
    const result = search.progress(0);
    if (result.steps !== steps || result.score !== best || Schur.check(result.word).score !== best) {
      throw Error('Worker ' + (i + 1) + ' did not reproduce its recorded moves and score.');
    }
    // Equal scores can arrive in any order in the browser.
    if (result.word === word) matched = true;
  }
  if (!matched) throw Error('No worker reproduced the exact saved word.');
  console.log('Replay verified. Workers: ' + progress.length + '. Moves: ' + total +
    '. Final conflicts: ' + final.score + ' across ' + final.pairs + ' pairs. Exact word matched.');
}

try {
  const args = process.argv.slice(2);
  const files = args.filter(arg => arg !== '--allow-long');
  if (files.length !== 1 || args.length > 2) throw Error('Usage: node SchurLab/replay.cjs run.json [--allow-long]');
  replay(files[0], args.includes('--allow-long'));
} catch (error) {
  console.error(error.message);
  process.exitCode = 1;
}
