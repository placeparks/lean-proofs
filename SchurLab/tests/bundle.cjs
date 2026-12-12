// Check that all scripts parse, and the downloads match the reviewed files.
'use strict';
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const assert = require('node:assert/strict');
const root = path.resolve(__dirname, '..');
const read = name => fs.readFileSync(path.join(root,name),'utf8').replace(/\r\n/g,'\n');
const html = read('../output/schurlab-site/schur.html');
const scripts = [...html.matchAll(/<script>([\s\S]*?)<\/script>/g)].map(m=>m[1]);
assert.equal(scripts.length,3);
new vm.Script(scripts.join('\n'));
const data = JSON.parse(scripts[0].match(/const LAB = (.*);/)[1]);
assert.deepEqual(data.candidates,JSON.parse(read('candidates.json')));
assert.equal(data.near,read('near539.word').trim());
assert.equal(data.base,read('mckenna538.word').trim());
assert.equal(data.worker,read('engine.js'));
for (const [key,file] of Object.entries({exact:'Exact',nearProof:'Near',lean:'Schur',distance:'Distance',stronger:'Stronger'})) {
  assert.equal(data[key],read('Lean/'+file+'.lean'));
}
const ids=[...html.split('<script>')[0].matchAll(/\bid="([^"]+)"/g)].map(m=>m[1]);
assert.equal(new Set(ids).size,ids.length);
for(const id of ['barrier','gallery','originalBoard','moreBoards','applyDemo','nearProof'])assert.ok(ids.includes(id));
console.log('Offline bundle matches the boards, solver worker and five Lean sources.');
