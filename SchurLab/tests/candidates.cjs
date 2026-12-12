// Direct verification of the local candidate collection and both Lean inputs.
'use strict';
const fs=require('node:fs');
const path=require('node:path');
const assert=require('node:assert/strict');
const Schur=require('../check.js');
const {count}=require('../engine.js');
const rows=require('../candidates.json');
const read=name=>fs.readFileSync(path.join(__dirname,'..',name),'utf8');
const primary=read('near539.word').trim();
for (const file of ['Exact','Near']) {
  const source=read('Lean/'+file+'.lean');
  assert.deepEqual(source.match(/^def reference : String := .*$/gm),
    ['def reference : String := "'+primary+'"']);
  assert.doesNotMatch(source,/\b(sorry|admit|axiom)\b/);
}
const words=new Set([primary]), signatures=new Set();
assert.equal(rows.length,59);
for(const {word,conflicts} of rows) {
  assert.ok(!words.has(word));
  words.add(word);
  const report=Schur.check(word);
  assert.equal(report.n,539);
  assert.equal(report.pairs,72630);
  assert.equal(report.score,2);
  assert.equal(count(Uint8Array.from('0'+word,Number)),2);
  assert.deepEqual(report.conflicts.slice().sort(),conflicts.slice().sort());
  signatures.add(JSON.stringify(report.conflicts));
}
assert.equal(signatures.size,27);
const distinct=rows.filter(r=>r.conflicts.every(([x,y])=>x!==y));
assert.equal(distinct.length,1);
assert.deepEqual(distinct[0].conflicts,[[4,11,15],[4,15,19]]);
console.log('Both Lean inputs match. 59 additional two-conflict words, 27 conflict lists.');
console.log('Both sums have different addends for seed',distinct[0].seed);
