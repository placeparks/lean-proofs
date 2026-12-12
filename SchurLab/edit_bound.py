"""How many of McKenna's old entries must change to reach 539?

Run: python SchurLab/edit_bound.py [path/to/538digits.txt]

Default data: Adam McKenna, The sixth Schur number is at least 538,
Figure 1, https://doi.org/10.5281/zenodo.23937655
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/ (digits joined).
This script reports a lower bound on the
Hamming distance from this one word. It does not rule out 539.

Proof. Fix the colour c of 539. Each pair (x,539-x) originally coloured
(c,c) forces at least one edit. These pairs are disjoint. Pick any one
such pair. One endpoint u must acquire another colour k. Every old pair
of colour k making a Schur triple with u must lose at least one member
of colour k. A single old index can also block a change, e.g. 2u in k.
Disjoint blockers force separate edits. They were all k, so none counts
toward the first set of edits, which were originally c. Take the minimum
over the two endpoints and all five new colours, the maximum over the
forced pairs, then the minimum total over c. Only one forced pair's
extra cost is charged, so no independence between pairs is assumed.

Independent Python check by OpenAI Codex. See also Lean/Distance.lean.
"""
from pathlib import Path
import re
import sys

COLOURS = range(1, 7)


def read_word():
    if len(sys.argv) == 2:
        digits = ''.join(Path(sys.argv[1]).read_text().split())
    elif len(sys.argv) == 1:
        digits = Path(__file__).with_name('mckenna538.word').read_text().strip()
    else:
        raise SystemExit('Usage: python SchurLab/edit_bound.py [538digits.txt]')
    if not re.fullmatch(r'[1-6]{538}', digits):
        raise ValueError('Expected 538 digits in 1..6 from Figure 1')
    return (0,) + tuple(map(int, digits))


def check_word(w):
    count = 0
    for x in range(1, 270):
        for y in range(x, 539 - x):
            if w[x] == w[y] == w[x+y]:
                raise ValueError(f'Conflict at {x} + {y} = {x+y}')
            count += 1
    return count


def blockers(w, u, k):
    # Greedy packing suffices. A maximum matching is unnecessary.
    candidates = [(u, u, 2*u)] if 2*u <= 538 else []
    if u % 2 == 0:
        candidates.append((u//2, u//2, u))
    candidates.extend((i, u-i, u) for i in range(1, (u+1)//2))
    candidates.extend((i, u, i+u) for i in range(1, 539-u))
    used, packing = set(), []
    for triple in candidates:
        others = set(triple) - {u}
        if others.isdisjoint(used) and all(w[i] == k for i in others):
            used.update(others)
            packing.append(triple)
    return packing


def verify_packing(w, u, k, packing):
    seen = set()
    for x, y, z in packing:
        if not (1 <= x <= 538 and 1 <= y <= 538 and x+y == z <= 538):
            raise ValueError('Invalid triple')
        if u not in (x, y, z) or w[u] == k:
            raise ValueError('Invalid recolouring')
        for i in {x, y, z} - {u}:
            if i in seen or w[i] != k:
                raise ValueError('Overlapping or wrongly coloured blockers')
            seen.add(i)
    return len(packing)


def lower_bound(w, c):
    forced = [(x, 539-x) for x in range(1, 270) if w[x] == w[539-x] == c]
    if not forced:
        return 0, 0, None
    def cost(pair):
        return min(verify_packing(w, u, k, blockers(w, u, k))
                   for u in pair for k in COLOURS if k != c)
    strongest = max(forced, key=cost)
    return len(forced), cost(strongest), strongest


if __name__ == '__main__':
    word = read_word()
    print('Checked', check_word(word), 'sums with no violation.')
    print('539 colour | forced | extra | lower bound | selected pair')
    totals = []
    for colour in COLOURS:
        initial, extra, pair = lower_bound(word, colour)
        totals.append(initial + extra)
        print(f'{colour:10} | {initial:6} | {extra:5} | {totals[-1]:11} | {pair}')
    print('Every valid 539-colouring must change at least', min(totals),
          'of the first 538 entries relative to this word.')
