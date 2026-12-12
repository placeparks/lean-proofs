// node SchurLab/tests/blockers.cjs
'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const Blockers = require('../blockers.js');
const rows = require('../candidates.json');
const read = name => fs.readFileSync(path.join(__dirname, '..', name), 'utf8').trim();
const near = read('near539.word');
const colors = [1, 2, 3, 4, 5, 6];
const positions = Array.from({length: 539}, (_, k) => k + 1);

// Enumerate all sums once, removing i and collapsing repeated addends.
const supports = Array.from({length: 540}, () => []);
for (let z = 2; z <= 539; z++) {
  for (let x = 1; x <= z - x; x++) {
    const vertices = [...new Set([x, z - x, z])];
    for (const i of vertices) supports[i].push(vertices.filter(v => v !== i));
  }
}

// Independent upper bound. Charge one slot for each possible singleton.
// After removing those positions, each pair consumes two vertices in the
// same connected component, so a component of size s contributes at most
// floor(s/2). Matching this bound checks the count without repeating pack.
function upperBound(options) {
  const singles = new Set(options.filter(t => t.length === 1).map(t => t[0]));
  const edges = new Map();
  for (const [a, b] of options) {
    if (!b || singles.has(a) || singles.has(b)) continue;
    if (!edges.has(a)) edges.set(a, []);
    if (!edges.has(b)) edges.set(b, []);
    edges.get(a).push(b);
    edges.get(b).push(a);
  }
  let bound = singles.size;
  for (const root of edges.keys()) {
    const pending = [root];
    let size = 0;
    while (pending.length) {
      const u = pending.pop();
      if (!edges.has(u)) continue;
      size++;
      pending.push(...edges.get(u));
      edges.delete(u);
    }
    bound += Math.floor(size / 2);
  }
  return bound;
}

let tested = 0;
function counts(word, i) {
  const groups = Array.from({length: 7}, () => []);
  for (const s of supports[i]) {
    const c = word[s[0] - 1];
    if (s.length === 1 || word[s[1] - 1] === c) groups[+c].push(s);
  }
  return colors.filter(c => c !== +word[i - 1]).map(c => {
    const packed = Blockers.pack(word, i, c);
    const used = new Set();
    for (const t of packed) {
      assert.ok(Array.isArray(t) && t.length === 3 && t.every(Number.isInteger));
      const [x, y, z] = t;
      assert.ok(x >= 1 && x <= y && x + y === z && z <= 539 && t.includes(i));
      const support = new Set(t.filter(v => v !== i));
      assert.ok(support.size > 0);
      for (const v of support) {
        assert.equal(+word[v - 1], c);
        assert.ok(!used.has(v));
        used.add(v);
      }
    }
    assert.equal(packed.length, upperBound(groups[c]), 'wrong count for position ' + i + ', color ' + c);
    tested++;
    return packed.length;
  });
}

const table = positions.map(i => counts(near, i));
for (const [i, expected] of [
  [145, [25, 26, 33, 34, 23]],
  [290, [25, 30, 28, 37, 28]],
  [435, [28, 27, 34, 35, 24]],
]) {
  assert.equal(near[i - 1], '6');
  assert.deepEqual(table[i - 1], expected);
  console.log('Position', i, 'counts for colors 1 through 5', expected);
}
const extension = read('mckenna538.word') + '3';
for (const word of [extension, ...rows.map(row => row.word)]) {
  for (const i of positions) counts(word, i);
}

// Isolate each doubled role and exercise dense paths at both boundaries.
assert.deepEqual(Blockers.pack('211' + '1'.repeat(536), 2, 2), [[1, 1, 2]]);
assert.deepEqual(Blockers.pack('12' + '1'.repeat(537), 1, 2), [[1, 1, 2]]);
assert.deepEqual(Blockers.pack('1'.repeat(539), 1, 2), []);
for (const i of [1, 2, 180, 269, 270, 538, 539]) {
  counts('1'.repeat(i - 1) + '2' + '1'.repeat(539 - i), i);
}
for (const w of [null, 42, [], near.slice(1), near + '1', '7' + near.slice(1), near.slice(1) + '\n']) {
  assert.throws(() => Blockers.pack(w, 1, 2));
}
for (const i of [0, -1, 540, NaN, 2.5, '2']) assert.throws(() => Blockers.pack(near, i, 2));
for (const c of [0, 7, NaN, 1.5, '1', 6]) assert.throws(() => Blockers.pack(near, 145, c));
console.log('Verified supports and counts for', tested, 'recolorings.');
