// A lower bound on the edit distance from this specific near miss.
// Run with node SchurLab/tests/near-bound.cjs [--show].
//
// If u changes to colour k, take a triple containing u in which all the
// other positions are currently k. They form one "blocker": at least one
// of them must change, or this triple will be monochromatic. Pairwise
// disjoint blockers force distinct edits. A loop such as (u,u,2u) only
// needs one such position. A packing suffices; optimality isn't assumed.
'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const input = fs.readFileSync(path.resolve(__dirname, '../near539.word'), 'utf8').trim();
assert.match(input, /^[1-6]{539}$/);
const word = [0, ...Array.from(input, Number)];
const n = 539;
const bad = [];
const colours = [1, 2, 3, 4, 5, 6];

function triples(visit) {
  for (let x = 1; x + x <= n; ++x) {
    for (let y = x; x+y <= n; ++y) visit(x,y,x+y);
  }
}
triples((x,y,z) => {
  if (word[x] === word[y] && word[x] === word[z]) bad.push([x,y,z]);
});
assert.deepStrictEqual(bad, [[145,145,290], [145,290,435]]);

function pack(u,k) {
  const packed = [];
  let options = [];
  triples((x,y,z) => {
    const t = [x,y,z];
    if (!t.includes(u)) return;
    const support = [...new Set(t.filter(v => v !== u))];
    if (support.every(i => word[i] === k)) options.push({t,support});
  });
  // Prefer singletons, then the edges touching the fewest alternatives.
  while (options.length) {
    const degree = new Uint16Array(n+1);
    for (const {support} of options) for (const v of support) degree[v]++;
    const choice = options.find(o => o.support.length === 1) ||
      options.find(o => o.support.some(i => degree[i] === 1)) || options[0];
    packed.push(choice.t);
    options = options.filter(o => !o.support.some(i => choice.support.includes(i)));
  }
  return packed;
}

function check(u,k,packed) {
  assert.ok(k !== word[u] && colours.includes(k));
  const occupied = new Set();
  for (const [x,y,z] of packed) {
    assert.ok(1 <= x && x <= y && x+y === z && z <= n);
    assert.ok([x,y,z].includes(u));
    const support = new Set([x,y,z]);
    support.delete(u);
    assert.ok(support.size > 0);
    for (const v of support) {
      assert.equal(word[v], k);
      assert.ok(!occupied.has(v));
      occupied.add(v);
    }
  }
  return packed.length;
}

const minimum = new Map();
for (const u of new Set(bad.flat())) {
  const alternatives = colours.filter(k => k !== word[u]);
  const sizes = alternatives.map(k => {
    const packed = pack(u,k);
    if (process.argv.includes('--show')) console.log(JSON.stringify({u,k,packed}));
    return check(u,k,packed);
  });
  minimum.set(u, Math.min(...sizes));
  console.log(u, 'blocker counts for new colours', alternatives, sizes);
}

// For zero conflicts the first bad triple must be changed. For at most
// one conflict either bad triple must be changed, and at most one of the
// resulting blocker triples can remain. Count u once then add the number
// of blockers that must change. Never add counts from different u or k.
const toZero = 1 + Math.min(...bad[0].map(u => minimum.get(u)));
const toOne = 1 + Math.min(...minimum.values()) - 1;
assert.equal(toZero, 24);
assert.equal(toOne, 23);
console.log('Reaching zero conflicts requires at least', toZero, 'edits.');
console.log('Reaching one or fewer conflicts requires at least', toOne, 'edits.');
