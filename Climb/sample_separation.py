"""Reproducible estimates for Q_j(L), plus a 3n-1 comparison on identical pairs.

The shortcuts skip no possible first visits. All reported counts concern
finite clocks. A timeout does not imply a divergent or periodic trajectory.
"""
import argparse
import json
from random import Random

BITS = 12
BASE = 1 << BITS
LIMITS = (8, 10, 12, 16)
DESIGN = {18: 10000, 32: 10000, 64: 10000, 128: 10000, 256: 10000,
          512: 8000, 1024: 6000, 2048: 4000, 4096: 2500}
SEED = 20261212


def step(x, sign):
    return (3*x + sign) if x & 1 else x >> 1


def build(sign):
    """r+2^BITS*q advances to b+3^a*q in BITS shortcut steps."""
    table = []
    for r in range(BASE):
        x, mul, cost = r, 1, BITS
        for _ in range(BITS):
            if x & 1:
                x = 3*x + sign
                cost += 1
                mul *= 3
            x >>= 1
        table.append((mul, x, cost))
    return table


class Run:
    def __init__(self, sign, cap):
        self.sign, self.cap = sign, cap
        self.table = build(sign)
        self.small = {}

    def first(self, x):
        """First visit to 1, or cap+1 if there is no hit through cap."""
        n = 0
        while x > BASE and n < self.cap:
            m, b, cost = self.table[x & (BASE-1)]
            x = (x >> BITS) * m + b
            n += cost
        if n > self.cap:
            return self.cap + 1
        if x not in self.small:
            z, t = x, 0
            seen = set()
            while z != 1 and t < self.cap:
                if z in seen:
                    break
                seen.add(z)
                z, t = step(z, self.sign), t + 1
            self.small[x] = t if z == 1 else self.cap + 1
        return min(n + self.small[x], self.cap + 1)

    def at(self, x, t):
        while t >= 2*BITS:
            m, b, cost = self.table[x & (BASE-1)]
            x, t = (x >> BITS)*m + b, t-cost
        for _ in range(t):
            x = step(x, self.sign)
        return x

    def events(self, x, y, bits):
        """Return disagreement at 8*bits and indicators of separation."""
        a, b = self.first(x), self.first(y)
        if b < a:
            x, y, a, b = y, x, b, a
        if not (a <= 8*bits < b):
            return [0] * (1 + len(LIMITS))
        result = [1]
        for L in LIMITS:
            T = L*bits
            # Both successful arms meet at 1. Otherwise y has b-T steps
            # left. To have met x, its current state must be the state
            # with exactly that many steps left on x's successful path.
            left = b - T
            apart = left > a or (left > 0 and self.at(x, a-left) != self.at(y, T))
            result.append(int(apart))
        return result


def direct(x, y, sign, bits):
    def arm(z):
        seen = {z}
        for _ in range(max(LIMITS)*bits):
            z = step(z, sign)
            seen.add(z)
            if (_ + 1) % bits == 0 and (_ + 1)//bits in LIMITS:
                yield seen.copy()
    pairs = list(zip(arm(x), arm(y)))
    disagree = (1 in pairs[0][0]) != (1 in pairs[0][1])
    return [int(disagree)] + [int(disagree and a.isdisjoint(b)) for a, b in pairs]


def check():
    rng = Random(314159)
    for sign in (1, -1):
        for bits in (5, 12, 19, 33, 100, 257):
            model = Run(sign, 24*bits)
            top = 1 << bits
            for _ in range(80):
                x = rng.randrange(top//2, top-1)
                y = x + rng.randint(1, min(top-x-1, 1 << (bits//2)))
                if model.events(x, y, bits) != direct(x, y, sign, bits):
                    raise AssertionError((x, y, sign, bits))


def sample(j, draws):
    # Keep original denominator, give zero weight to crossings.
    rng = Random((SEED << 32) + j)
    models = [Run(s, 24*(j+1)) for s in (1, -1)]
    counts = [[0] * (1 + len(LIMITS)) for _ in models]
    crossed = 0
    for _ in range(draws):
        x = (1 << j) + rng.getrandbits(j)
        y = x + 1 + rng.getrandbits(j//2)
        if y >= 2 << j:
            crossed += 1
            continue
        for model, row in zip(models, counts):
            flags = model.events(x, y, j+1)
            for i, value in enumerate(flags):
                row[i] += value
    return dict(j=j, draws=draws, crossed=crossed, plus=counts[0], minus=counts[1])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("j", type=int, nargs="*", default=list(DESIGN))
    args = parser.parse_args()
    check()
    print(json.dumps(dict(seed=SEED, fields=["disagree"] + [f"Q{n}" for n in LIMITS])), flush=True)
    for j in args.j:
        print(json.dumps(sample(j, DESIGN[j])), flush=True)
