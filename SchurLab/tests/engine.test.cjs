// Run with node SchurLab/tests/engine.test.cjs [path/to/538digits.txt [--replay]].
// Only built-in Node modules are used. No fetches, writes or live workers.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const engine = path.resolve(__dirname, '../engine.js');
const {Search} = require(engine);
const N = 539;
const sample = '1'.repeat(N);
const near = fs.readFileSync(path.resolve(__dirname, '../near539.word'), 'utf8').trim();
assert.match(near, /^[1-6]{539}$/);
const baseline = process.argv[2] ?
  fs.readFileSync(process.argv[2], 'utf8').replace(/\s/g, '') :
  '154236'.repeat(90).slice(0, N - 1);
assert.match(baseline, /^[1-6]{538}$/);

// Oracle with a different enumeration. The doubled edge (x,x,2x)
// is treated as one violation even when every colour is the same.
function brute(w) {
  let conflicts = 0;
  for (let x = 1; 2*x <= N; x++) {
    for (let y = x; x+y <= N; y++) {
      if (w[x] === w[y] && w[y] === w[x+y]) conflicts++;
    }
  }
  return conflicts;
}

function check(search) {
  const {current, best, w, cost, anchor, distance, score} = search;
  assert.equal(current, brute(w));
  assert.equal(score, brute(best));
  assert.ok(score <= current);
  let edits = 0;
  for (let i = 1; i < N; i++) edits += w[i] !== anchor[i];
  assert.equal(distance, edits);
  // Cross-check several whole rows by colouring the given position in
  // all six ways and recomputing the full objective, with no caching.
  const scratch = w.slice();
  for (const i of [1, 2, 179, 180, 269, 270, 360, 538, 539]) {
    for (let c = 1; c <= 6; c++) {
      scratch[i] = c;
      assert.equal(brute(scratch), current + cost[i*8+c] - cost[i*8+w[i]]);
    }
    scratch[i] = w[i];
  }
}

const base = {mode:'repair', seed: 42, word: sample, baseline};
for (const bad of [{word: '0'+sample.slice(1)}, {word: baseline}, {word: null},
                   {baseline: 'bad'}, {seed: NaN}, {mode:'unsupported'}]) {
  assert.throws(() => new Search({...base, ...bad}));
}
const allOne = new Search(base);
assert.equal(allOne.score, 72630);
check(allOne);
// Specifically cover doubling, halving and the middle of this interval.
for (const i of [1, 539, 2, 269, 538, 270, 360, 180]) {
  allOne.move(i, 2);
  check(allOne);
}
if (process.argv[2]) {
  const totals = [1, 2, 3, 4, 5, 6].map(c => brute('0'+baseline+c));
  assert.deepEqual(totals, [60,42,28,33,31,61], 'Expected the McKenna Figure 1 word');
}
const triples = [];
for (let x = 1; 2*x <= N; x++) {
  for (let y = x; x+y <= N; y++) {
    if (near[x-1]===near[y-1] && near[y-1]===near[x+y-1]) triples.push([x,y,x+y,+near[x-1]]);
  }
}
assert.deepEqual(triples, [[145,145,290,6],[145,290,435,6]]);
if (process.argv[3] === '--replay') {
  const trial = new Search({...base,mode:'restart',word:baseline+'3'});
  for (let i=0; i<549641; i++) trial.advance();
  assert.equal(trial.score,3);
  trial.advance();
  assert.equal(trial.score,2);
  assert.equal(trial.progress(0).word, near);
  console.log('Reproduced 2 conflicts in 549642 steps with seed 42.');
}
for (const mode of ['repair','explore','restart']) {
  const config = {...base, mode, word:baseline+'3'};
  const search = new Search(config);
  const first = search.score;
  check(search);
  for (let i=0; i<3200; i++) {
    search.advance();
    if (i % 593 === 0) check(search);
  }
  for (let i=0; i<3; i++) {
    search.restart();
    check(search);
  }
  const result = search.progress(9.2);
  assert.match(result.word, /^[1-6]{539}$/);
  assert.equal(result.steps, 3200);
  assert.equal(result.elapsed, 9);
  const twin = new Search(config);
  for (let i=0; i<3200; i++) twin.advance();
  for (let i=0; i<3; i++) twin.restart();
  assert.deepEqual(result, twin.progress(9.2), 'Seed replay failed');
  console.log(mode+': '+first+' -> '+result.score+' with '+result.steps+' proposals');
}

// Exercise classic worker handling, update cadence in active execution,
// invalid input, and a second run cancelling queued work from the first.
const messages = [], callbacks = [];
let time = 0;
const worker = {postMessage: m => messages.push(m)};
vm.runInNewContext(fs.readFileSync(engine,'utf8'), {
  self: worker, performance:{now:()=>time+=3}, setTimeout: fn => callbacks.push(fn)
});
assert.equal(callbacks.length, 0);
assert.equal(messages.length, 0);
worker.onmessage({data:{...base, type:'start', word:''}});
assert.equal(messages.pop().type, 'error');
worker.onmessage({data:{...base, type:'start'}});
assert.equal(messages.pop().score, 72630);
worker.onmessage({data:{...base, type:'start',word:baseline+'3'}});
assert.equal(callbacks.length,2);
for (let i=0; i<20; i++) callbacks.shift()();
assert.equal(callbacks.length,1);
assert.ok(messages.length>=3);
for (const [i,msg] of messages.entries()) {
  assert.equal(msg.type,'progress');
  assert.equal(msg.score,brute('0'+msg.word));
  if (i>0) {
    assert.ok(msg.steps>messages[i-1].steps);
    assert.ok(msg.score<=messages[i-1].score);
    assert.ok(msg.elapsed-messages[i-1].elapsed<=300);
  }
}
console.log('All engine checks passed.');
