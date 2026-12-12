/* SchurLab • Hannan Shoukat / OpenAI Codex
 * One independent deterministic search stream per dedicated browser worker.
 * No network, storage or external dependencies. Nothing runs until "start".
 */
(function () {
  'use strict';

  const N = 539;
  const K = 6;
  const HALF = N >>> 1;
  const SLOTS = (N + 1) * 8;
  const FAR = 65; // Diversification target only. Never used to reject a word.
  const isWord = (s, n) => typeof s === 'string' && s.length === n && /^[1-6]+$/.test(s);
  const digits = s => Uint8Array.from('0' + s, Number);
  const encode = w => w.subarray(1).join('');

  // Direct, unordered x <= y enumeration, including x = y. Used again
  // independently of the incrementally maintained search score at the finish.
  function count(w) {
    let result = 0;
    for (let z = 2; z <= N; z++) {
      for (let x = 1; x <= (z >>> 1); x++) {
        if (w[x] === w[z] && w[z - x] === w[z]) result++;
      }
    }
    return result;
  }

  class Search {
    constructor({word, baseline, seed, mode}) {
      if (!isWord(word, N)) throw new Error('Expected 539 colours, each from 1 to 6.');
      if (baseline != null && !isWord(baseline, N - 1)) {
        throw new Error('Expected a 538-colour reference.');
      }
      if (!['repair', 'explore', 'restart'].includes(mode)) throw new Error('Unknown search strategy.');
      if (!Number.isSafeInteger(seed)) throw new Error('An integer seed is required.');
      this.mode = mode;
      this.state = seed >>> 0;
      this.w = digits(word);
      this.anchor = baseline == null ? this.w.slice(0, N) : digits(baseline);
      this.start = this.w.slice();
      this.best = this.w.slice();
      // Eight slots per index, so the cell for (i,c) is (i << 3) + c.
      this.cost = new Uint16Array(SLOTS);
      this.tabu = new Float64Array(SLOTS);
      this.active = new Uint16Array(N);
      this.order = new Uint16Array(N - 1);
      for (let i = 0; i < N - 1; i++) this.order[i] = i + 1;
      this.steps = 0;
      this.restarts = 0;
      this.rebuild();
      this.score = this.current;
      this.resetEpoch();
    }

    // Mulberry32. The proposal sequence depends on steps, never the wall clock.
    rand(max) {
      let a = this.state = (this.state + 0x6d2b79f5) | 0;
      a = Math.imul(a ^ a >>> 15, a | 1);
      a ^= a + Math.imul(a ^ a >>> 7, a | 61);
      return Math.floor(((a ^ a >>> 14) >>> 0) * (max / 4294967296));
    }

    rebuild() {
      const {w, cost, anchor} = this;
      cost.fill(0);
      this.distance = 0;
      this.current = 0;
      for (let x = 1; x <= N - 1; x++) {
        if (w[x] !== anchor[x]) this.distance++;
        for (let y = x, z = x + x; z <= N; y++, z++) {
          const a = w[x], b = w[y], c = w[z];
          // The doubled triple (x,x,2x) is a binary edge. Recolouring
          // x changes both occurrences simultaneously.
          if (x === y) {
            cost[(x << 3) + c]++;
            cost[(z << 3) + a]++;
          } else {
            if (b === c) cost[(x << 3) + b]++;
            if (a === c) cost[(y << 3) + a]++;
            if (a === b) cost[(z << 3) + a]++;
          }
          if (a === b && b === c) this.current++;
        }
      }
      this.record();
    }

    record() {
      if (this.current < this.score) {
        this.score = this.current;
        this.best.set(this.w);
      }
    }

    // cost[i,c] counts violated constraints containing i if w[i] were c.
    // For each distinct triple touching u, only the other two rows change.
    // The two incident edges of type (x,x,2x) are handled separately.
    move(u, next) {
      const {w, cost, anchor} = this;
      const prev = w[u], row = u << 3;
      this.current += cost[row + next] - cost[row + prev];
      if (u !== N) this.distance += (prev === anchor[u]) - (next === anchor[u]);
      for (let x = 1, y = u - 1; x < y; x++, y--) {
        const a = w[x], b = w[y];
        if (b === prev) cost[(x << 3) + prev]--;
        if (b === next) cost[(x << 3) + next]++;
        if (a === prev) cost[(y << 3) + prev]--;
        if (a === next) cost[(y << 3) + next]++;
      }
      for (let y = 1, z = u + 1; z <= N; y++, z++) {
        if (u === y) continue;
        const b = w[y], c = w[z];
        if (b === prev) cost[(z << 3) + prev]--;
        if (b === next) cost[(z << 3) + next]++;
        if (c === prev) cost[(y << 3) + prev]--;
        if (c === next) cost[(y << 3) + next]++;
      }
      if (u <= HALF) {
        cost[(u << 4) + prev]--;
        cost[(u << 4) + next]++;
      }
      if ((u & 1) === 0) {
        cost[(u << 2) + prev]--;
        cost[(u << 2) + next]++;
      }
      w[u] = next;
      this.steps++;
      this.record();
    }

    resetEpoch() {
      this.tabu.fill(0);
      this.local = this.current;
      this.lastGain = this.steps;
      this.limit = this.mode === 'repair' ? 900 : this.mode === 'explore' ? 2200 : 4300;
      this.tenure = 3 + this.rand(this.mode === 'repair' ? 6 : 16);
    }

    restart() {
      this.restarts++;
      const {w, anchor, start, best, order} = this;
      if (this.mode === 'restart' && this.restarts % 3 !== 0) {
        // Alternate unstructured starts with partially reflected starts.
        // Exact symmetry is impossible at 539 (180 + 180 = 360).
        const reflection = this.restarts % 3 === 1;
        for (let i = 1; i <= N; i++) {
          w[i] = reflection && i > 270 && this.rand(5) ? w[540 - i] : 1 + this.rand(K);
        }
      } else {
        // Disrupt different neighbourhoods, but retain an untouched incumbent.
        if (this.restarts % 3 === 1) w.set(best);
        else if (this.restarts % 3 === 2) w.set(anchor);
        else w.set(start);
        w[N] = 1 + this.rand(K);
        const size = this.mode === 'repair' ? 3 + this.rand(21) : FAR + this.rand(110);
        for (let i = 0; i < size; i++) {
          const j = i + this.rand(order.length - i);
          const u = order[j];
          order[j] = order[i];
          order[i] = u;
          w[u] = 1 + (w[u] + this.rand(K - 1)) % K;
        }
      }
      this.rebuild();
      this.resetEpoch();
    }

    advance() {
      if (this.score === 0) return;
      if (this.steps - this.lastGain >= this.limit) {
        this.restart();
        if (!this.score) return;
      }
      const {w, cost, tabu, active, anchor, steps} = this;
      const spread = this.mode === 'explore' && this.distance <= FAR;
      let size = 0;
      for (let i = 1; i <= N; i++) {
        if (cost[(i << 3) + w[i]]) active[size++] = i;
      }
      if (!size) throw new Error('Inconsistent conflict index.');

      // Tabu descent on the conflict frontier. Sample it on very noisy
      // starts. Some moves probe unconflicted positions to cross plateaux.
      const walk = this.rand(100) < (this.mode === 'repair' ? 6 : 13);
      const shake = !walk && this.rand(100) < (spread ? 30 : 8);
      const probes = walk ? 1 : shake ? 16 : Math.min(48, size);
      let target = 0, colour = 0, ties = 0, value = Infinity;
      for (let p = 0; p < probes; p++) {
        const u = shake ? 1 + this.rand(N - 1) :
          active[probes === size ? p : this.rand(size)];
        const row = u << 3;
        const old = w[u], base = cost[row + old];
        for (let c = 1; c <= K; c++) {
          if (c === old) continue;
          const delta = cost[row + c] - base;
          const forbidden = tabu[row + c] > steps && this.current + delta >= this.score;
          // Soft penalties only. Every candidate is scored with the actual
          // triple count, and all colours are always eligible for selection.
          let weight = delta * 4 + (forbidden ? 140 : 0);
          if (spread && u !== N) weight += 10 * ((c === anchor[u]) - (old === anchor[u]));
          if (walk) weight += this.rand(17);
          if (weight > value) continue;
          if (weight === value && this.rand(++ties)) continue;
          if (weight < value) ties = 1;
          value = weight;
          target = u;
          colour = c;
        }
      }
      tabu[(target << 3) + w[target]] = steps + this.tenure + this.rand(6);
      this.move(target, colour);
      if (this.current < this.local) {
        this.local = this.current;
        this.lastGain = this.steps;
      }
    }

    progress(elapsed) {
      if (this.score !== count(this.best)) throw new Error('Incumbent failed independent verification.');
      return {
        type: 'progress', word: encode(this.best), score: this.score, steps: this.steps,
        restarts: this.restarts, current: this.current, elapsed: Math.round(elapsed)
      };
    }
  }

  // Node tests can import the same kernel. Browser use is a classic Worker.
  if (typeof module !== 'undefined' && module.exports) {
    module.exports = {Search, count};
    return;
  }
  let generation = 0;
  self.onmessage = ({data}) => {
    if (!data || data.type !== 'start') return;
    const id = ++generation;
    const start = performance.now();
    let solver, last = start;
    function fail(err) {
      self.postMessage({type:'error', message:String(err.message || err)});
    }
    function loop() {
      if (id !== generation) return;
      try {
        const until = performance.now() + 24;
        let time;
        do {
          for (let i = 0; i < 32 && solver.score; i++) solver.advance();
          time = performance.now();
        } while (solver.score && time < until);
        if (time - last >= 145 || !solver.score) {
          self.postMessage(solver.progress(time - start));
          last = time;
        }
        if (solver.score) setTimeout(loop, 0);
      } catch (err) { fail(err); }
    }
    try {
      solver = new Search(data);
      self.postMessage(solver.progress(0));
      if (solver.score) setTimeout(loop, 0);
    } catch (err) { fail(err); }
  };
})();
