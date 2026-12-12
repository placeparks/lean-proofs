"""Exact finite disagreement rates for ordinary Collatz orbits, using Python 3.13.

For j >= 1, n in [2**j, 2**(j+1)) and h in [1, H], give each (n, h) equal
weight. Here H = 2**floor(j/(2*bit_length(j)**A)) for A in {0, 1}.
Each start x has its own inclusive time budget 8*x.bit_length(). Time zero
counts. A visit to 5 counts immediately for target 5, but the orbit continues
for target 1. After reaching 1 the cycle 1, 4, 2 never visits 5.

This measures bounded visits only. A timeout says nothing about eventual
convergence or whether the two orbits ever meet.
"""

from argparse import ArgumentParser
from fractions import Fraction
from itertools import accumulate


def width(j, a):
    return 1 << (j // (2 * j.bit_length() ** a))


def hit_table(limit, target):
    """Compute first visits up to a common cap, then apply each start's budget."""
    cap = 8 * limit.bit_length()
    # A suffix starting at a smaller value might need more time than that
    # value's own budget. Keep its distance up to the global cap for reuse.
    distance = [cap + 1] * (limit + 1)
    hits = bytearray(limit + 1)
    for start in range(1, limit + 1):
        x, steps = start, 0
        while x >= start and x != target and x != 1 and steps < cap:
            x = 3 * x + 1 if x & 1 else x // 2
            steps += 1
        if x == target:
            distance[start] = steps
        elif x < start:
            distance[start] = min(cap + 1, steps + distance[x])
        hits[start] = distance[start] <= 8 * start.bit_length()
    return hits


def rate(j, hmax, hits, prefix):
    lo = 1 << j
    different = 0
    for n in range(lo, 2 * lo):
        ones = prefix[n + hmax + 1] - prefix[n + 1]
        different += hmax - ones if hits[n] else ones
    return Fraction(different, lo * hmax)


def direct_hit(start, target):
    x = start
    for _ in range(8 * start.bit_length()):
        if x == target:
            return True
        x = x // 2 if x % 2 == 0 else 3 * x + 1
    return x == target


def check_small(j, hmax, target, hits, measured):
    lo = 1 << j
    for x in range(lo, 2 * lo + hmax):
        if hits[x] != direct_hit(x, target):
            raise AssertionError(("hit", x, target))
    different = sum(
        direct_hit(n, target) != direct_hit(n + h, target)
        for n in range(lo, 2 * lo)
        for h in range(1, hmax + 1)
    )
    if measured != Fraction(different, lo * hmax):
        raise AssertionError(("rate", j, hmax, target))


def experiment(max_j=18):
    if max_j < 1:
        raise ValueError("max_j must be positive")
    limit = (1 << (max_j + 1)) - 1 + width(max_j, 0)
    results = {}
    for target in (1, 5):
        hits = hit_table(limit, target)
        prefix = list(accumulate(hits, initial=0))
        for j in range(1, max_j + 1):
            for a in (0, 1):
                hmax = width(j, a)
                measured = rate(j, hmax, hits, prefix)
                if j <= 7:
                    check_small(j, hmax, target, hits, measured)
                results[j, a, target] = measured
    return results


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--max-j", type=int, default=18)
    args = parser.parse_args()
    rates = experiment(args.max_j)
    print("j A H target_1 target_5")
    for j in range(1, args.max_j + 1):
        for a in (0, 1):
            print(j, a, width(j, a), rates[j, a, 1], rates[j, a, 5])
