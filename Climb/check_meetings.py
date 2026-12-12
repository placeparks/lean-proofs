"""Count disagreements about hitting 1 and bounded meetings, using Python 3.

An arm from x includes times 0 through 8*x.bit_length() inclusive under
ordinary Collatz. A meeting allows different times on the two arms. The
larger start gets its own, longer deadline when it crosses the octave.
"""

from argparse import ArgumentParser
from bisect import bisect_left, bisect_right
from collections import defaultdict
from typing import NamedTuple


class Counts(NamedTuple):
    pairs: int
    disagree: int
    disagree_and_meet: int


def widths(j):
    return sorted({1 << (j // 2), 1 << (j // (2 * j.bit_length()))}, reverse=True)


def endpoint(n, budget):
    """Return zero on success, otherwise the exact state at the deadline."""
    for _ in range(budget):
        if n == 1:
            return 0
        n = 3*n + 1 if n & 1 else n // 2
    return 0 if n == 1 else n


def crossing(upper, hmax):
    """Only H(H+1)/2 pairs cross, so use literal set intersection there."""
    def states(n):
        seen = {n}
        for _ in range(8 * n.bit_length()):
            n = 3*n + 1 if n & 1 else n // 2
            seen.add(n)
        return seen

    right = [states(n) for n in range(upper, upper + hmax)]
    disagree = meet = 0
    for gap in range(1, hmax + 1):
        left = states(upper - gap)
        for i in range(hmax + 1 - gap):
            if (1 in left) != (1 in right[i]):
                disagree += 1
                meet += not left.isdisjoint(right[i])
    return Counts(hmax * (hmax + 1) // 2, disagree, meet)


def count(j):
    """Return same-octave and crossing counts for both window sizes."""
    if j < 1:
        raise ValueError("j must be positive")
    lower, upper, budget = 1 << j, 2 << j, 8*(j + 1)
    hs = widths(j)
    failures, successes = [], []
    by_state = defaultdict(list)
    for n in range(lower, upper):
        end = endpoint(n, budget)
        if end:
            failures.append(n)
            by_state[end].append(n)
        else:
            successes.append(n)

    # Each disagreeing unordered pair has a unique success x and failure y.
    # If they meet, y's remaining steps stay on x's path before its first 1,
    # since y misses 1. Even a meeting in the 1, 4, 2 cycle is covered:
    # every successful x >= 4 passed both 4 and 2. At j=1 both starts hit.
    # Conversely, seeing y's endpoint on x's path witnesses a meeting.
    # The prefix up to the first 1 is repetition-free, so no double counts.
    disagree = [0] * len(hs)
    meet = [0] * len(hs)
    for x in successes:
        for i, h in enumerate(hs):
            disagree[i] += bisect_right(failures, x+h) - bisect_left(failures, x-h)
        z = x
        while z != 1:
            matches = by_state.get(z)
            if matches:
                for i, h in enumerate(hs):
                    meet[i] += bisect_right(matches, x+h) - bisect_left(matches, x-h)
            z = 3*z + 1 if z & 1 else z // 2

    result = {}
    for i, h in enumerate(hs):
        cross = crossing(upper, h)
        same = Counts(lower*h - cross.pairs, disagree[i], meet[i])
        result[h] = same, cross
    return result


def naive(j, hmax):
    """Exhaustive check using full lists and no endpoint criterion."""
    lo, hi = 2**j, 2**(j + 1)
    arms = {}
    for start in range(lo, hi + hmax):
        path = [start]
        for _ in range(8 * start.bit_length()):
            x = path[-1]
            path.append(x // 2 if x % 2 == 0 else 3*x + 1)
        arms[start] = path
    rows = [[0, 0, 0], [0, 0, 0]]
    for n in range(lo, hi):
        for y in range(n + 1, n + hmax + 1):
            row = rows[int(y >= hi)]
            row[0] += 1
            if (1 in arms[n]) != (1 in arms[y]):
                row[1] += 1
                row[2] += any(z in arms[y] for z in arms[n])
    return tuple(Counts(*r) for r in rows)


def test_small():
    for j in range(1, 10):
        for h, result in count(j).items():
            direct = naive(j, h)
            if direct != result:
                raise AssertionError((j, h, result, direct))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("j", nargs="*", type=int, default=[12, 15, 18])
    args = parser.parse_args()
    test_small()
    print("j H region pairs disagree disagree_and_meet disagree_without_meeting")
    for j in args.j:
        for h, results in count(j).items():
            for region, row in zip(("same", "cross"), results):
                print(j, h, region, *row, row.disagree - row.disagree_and_meet)
