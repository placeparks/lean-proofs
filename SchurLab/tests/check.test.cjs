// node SchurLab/tests/check.test.cjs [--export path.lean]
'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const Schur = require('../check.js');
const read = name => fs.readFileSync(path.join(__dirname, '..', name), 'utf8').replace(/\r\n/g, '\n');
const seed = read('mckenna538.word').trim();
const near = read('near539.word').trim();
const template = read('Lean/Schur.lean');
const args = process.argv.slice(2);
if (args.length && !(args.length === 2 && args[0] === '--export' && args[1].endsWith('.lean'))) {
  throw Error('Usage: node SchurLab/tests/check.test.cjs [--export path.lean]');
}

// Count by sum, using one-based numeric arrays, independent of check.js and the worker.
function recount(a) {
  let bad = 0;
  for (let z = 2; z < a.length; z++) {
    for (let x = 1; 2 * x <= z; x++) {
      if (a[x] === a[z] && a[z - x] === a[z]) bad++;
    }
  }
  return bad;
}

// Recount every single-position recolouring, including no-ops and repeated addends.
function testCosts(word) {
  const a = Uint8Array.from('0' + word, Number);
  const report = Schur.check(word, seed);
  assert.equal(report.score, recount(a));
  const changes = [];
  for (let i = 1; i <= word.length; i++) {
    if (i <= seed.length && word[i - 1] !== seed[i - 1]) changes.push(i);
    const old = a[i];
    const costs = Schur.costs(word, report, i);
    assert.equal(costs.length, 6);
    for (let c = 1; c <= 6; c++) {
      a[i] = c;
      assert.equal(costs[c - 1], recount(a), 'wrong cost at position ' + i + ', colour ' + c);
      assert.equal(Schur.replace(word, i, c), a.subarray(1).join(''));
    }
    a[i] = old;
  }
  assert.deepEqual(report.changes, changes);
  return report;
}

assert.match(seed, /^[1-6]{538}$/);
assert.match(near, /^[1-6]{539}$/);
assert.equal(Schur.parse('\n' + seed.match(/.{1,17}/g).join(' \r\n\t')), seed);
assert.equal(Schur.parse(JSON.stringify({ word: near, score: 0 })), near);
for (const value of [null, undefined, 123, [], {}, '', ' \n', '0' + seed, seed + '7',
  seed + '\0', seed.slice(1), near + '1', '１' + seed, '1'.repeat(65537)]) {
  assert.equal(Schur.valid(value), false);
  assert.throws(() => Schur.check(value));
  assert.throws(() => Schur.parse(value));
}
for (const text of ['{', '{}', '{"word":""}', '{"word":1}', '{"word":null}', '{"word":[]}',
  JSON.stringify({ word: seed + '7' }), ' '.repeat(65537) + seed]) {
  assert.throws(() => Schur.parse(text));
}

const baseline = testCosts(seed);
assert.equal(baseline.n, 538);
assert.equal(baseline.pairs, 72361);
assert.equal(baseline.score, 0);
assert.deepEqual(baseline.counts, [0, 131, 85, 58, 67, 63, 134]);
assert.deepEqual(Schur.costs(seed + '3', Schur.check(seed + '3'), 539), [60, 42, 28, 33, 31, 61]);
assert.equal(Schur.extend(seed), seed + '3');
assert.throws(() => Schur.extend(near));
assert.deepEqual(Schur.check(seed + '3', seed).changes, []);
for (const i of [0, -1, 1.5, 539, '1', NaN]) {
  assert.throws(() => Schur.replace(seed, i, 1));
  assert.throws(() => Schur.costs(seed, baseline, i));
}
for (const c of [0, 7, 2.5, '3', NaN]) assert.throws(() => Schur.replace(seed, 1, c));

const miss = testCosts(near);
assert.equal(miss.pairs, 72630);
assert.equal(miss.score, 2);
assert.equal(miss.changes.length, 327);
assert.deepEqual(miss.conflicts, [[145, 145, 290], [145, 290, 435]]);
assert.equal(miss.incidence[145], 2); // counted once in the double
assert.equal(miss.incidence[290], 2);
assert.equal(miss.incidence[435], 1);
assert.equal(miss.incidence.reduce((x, y) => x + y), 5);
assert.equal(Schur.check('1'.repeat(539)).score, 72630);
testCosts('123456'.repeat(90).slice(0, 539));

for (const name of ['Distance', 'Stronger']) {
  const source = read('Lean/' + name + '.lean');
  assert.deepEqual(source.match(/^def reference : String := .*$/gm),
    ['def reference : String := "' + seed + '"'], name + ' reference differs from the fixture');
}
assert.throws(() => Schur.lean(near, template), /conflicts/);
assert.throws(() => Schur.lean('', template));
assert.throws(() => Schur.lean(seed, ''), /template/);
const proof = Schur.lean(seed, template);
assert.equal(Schur.lean(seed, template), proof);
assert.deepEqual(proof.match(/^def supplied : String := .*$/gm), ['def supplied : String := "' + seed + '"']);
assert.deepEqual(proof.match(/^def target : Nat := .*$/gm), ['def target : Nat := 538']);
assert.match(proof, /^theorem checked : check supplied target = true := by native_decide$/m);
assert.match(proof, /^theorem lowerBound : ∃ c : Nat → Fin 6,/m);
assert.doesNotMatch(proof, /\b(?:sorry|admit|axiom)\b/);
assert.ok(proof.endsWith(template.slice(template.indexOf('def SchurFree'))));
console.log('Checker tests passed for both fixtures, 9,696 recolourings and Lean sources.');
if (args.length) {
  fs.writeFileSync(args[1], proof, 'utf8');
  console.log('Exported the 538 proof to ' + args[1]);
}
