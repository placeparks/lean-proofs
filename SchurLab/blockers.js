// If i changes to color c, each returned triple becomes monochromatic
// unless another position in it changes. No such position is reused.
const Blockers = (() => {
  'use strict';
  const n = 539;

  function pack(word, i, color) {
    if (typeof word !== 'string' || word.length !== n || /[^1-6]/.test(word)) {
      throw Error('Expected 539 digits from 1 to 6.');
    }
    if (!Number.isInteger(i) || i < 1 || i > n || !Number.isInteger(color) || color < 1 || color > 6) {
      throw Error('Bad position or color.');
    }
    const c = String(color);
    if (word[i - 1] === c) throw Error('Select a different color.');

    const triples = [];
    const used = new Uint8Array(n + 1);
    function available(v) {
      return !used[v] && word[v - 1] === c;
    }
    // A doubled addend gives just one other position in either role.
    if (2 * i <= n && available(2 * i)) {
      triples.push([i, i, 2 * i]);
      used[2 * i] = 1;
    }
    if (i % 2 === 0 && available(i / 2)) {
      triples.push([i / 2, i / 2, i]);
      used[i / 2] = 1;
    }
    // With i an addend, the other positions differ by i. Work down
    // from the largest endpoint, which has no other remaining partner.
    for (let z = n; z > i; z--) {
      const a = z - i;
      if (available(z) && available(a)) {
        triples.push([Math.min(i, a), Math.max(i, a), z]);
        used[z] = used[a] = 1;
      }
    }
    // With i the sum, all remaining pairs are already disjoint.
    for (let x = 1; 2 * x < i; x++) {
      if (available(x) && available(i - x)) triples.push([x, i - x, i]);
    }

    // Independently check the claimed support of every triple.
    used.fill(0);
    for (const [x, y, z] of triples) {
      if (x < 1 || y < x || x + y !== z || z > n || (x !== i && y !== i && z !== i)) {
        throw Error('Invalid blocking sum.');
      }
      for (const v of new Set([x, y, z])) {
        if (v === i) continue;
        if (!available(v)) throw Error('Invalid or overlapping blocker.');
        used[v] = 1;
      }
    }
    return triples;
  }
  return {pack};
})();
if (typeof module !== 'undefined' && module.exports) module.exports = Blockers;
