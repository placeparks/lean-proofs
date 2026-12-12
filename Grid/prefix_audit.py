"""Check the three-way exclusion with at most two prefixes, using Python 3.10+.

Run from the repository root with python -B Grid/prefix_audit.py.
No Lean tables, project imports, external packages or input files are used.
"""

from itertools import product

# Regression targets for eligibility and the number of live ordered pairs.
# The search and its witness family do not use these to discard any pair.
EXPECTED = {
    5: (1, [5, 0]),
    6: (6, [108, 11, 0]),
    7: (25, [1007, 98, 8, 0]),
    8: (100, [10180, 1056, 113, 9, 0]),
    9: (370, [101060, 8542, 774, 95, 10, 0]),
    10: (1289, [874935, 74899, 8259, 1022, 109, 11, 0]),
}


def canonical_tables(n):
    """Enumerate all ternary words and keep one labeling per partition."""
    for word in product(range(3), repeat=n):
        if len(set(word)) != 3 or not word.index(0) < word.index(1) < word.index(2):
            continue
        yield [tuple(word[:i].count(z) for z in range(3)) for i in range(n + 1)]


def non_ann(table):
    # Each pair can use a different prefix to witness the reversal.
    return all(
        any(row[a] < row[b] for row in table)
        for a, b in ((0, 1), (0, 2), (1, 2))
    )


def cuts(n, k):
    """Return i,j for u = e_i + k e_j. The empty prefix e_0 is zero."""
    for i in range(1, n + 1):
        if k == 0:
            yield i, 0
        else:
            for j in range(1, n + 1):
                if i != j and (k > 1 or i < j):
                    yield i, j


def filter_pairs(tables, live, i, j, k):
    # Block totals are nonnegative and at most the sum of the input weights.
    at_most = [0] * (i + k * j + 1)
    spreads = []
    for q, table in enumerate(tables):
        a, b, c = table[i]
        x, y, z = table[j]
        a, b, c = a + k * x, b + k * y, c + k * z
        r = max(a, b, c) - min(a, b, c)
        spreads.append(r)
        at_most[r] |= 1 << q
    for r in range(1, len(at_most)):
        at_most[r] |= at_most[r - 1]

    # Keep ties. A bit disappears only when Q's spread exceeds P's.
    survivors = {}
    for p, mask in live.items():
        keep = mask & at_most[spreads[p]]
        if keep:
            survivors[p] = keep
    return survivors


def audit(n):
    tables = list(canonical_tables(n))
    count = len(tables)
    if count != (3**n - 3 * 2**n + 3) // 6:
        raise RuntimeError(f"Unexpected partition count at n={n}")

    # Bit q of live[p] means that the ordered pair (p,q) still needs a witness.
    everyone = (1 << count) - 1
    live = {p: everyone ^ (1 << p) for p, table in enumerate(tables) if non_ann(table)}
    eligible = len(live)
    pairs = sum(mask.bit_count() for mask in live.values())
    if n == 4:
        if eligible:
            raise RuntimeError("Expected no eligible originals for four items")
        print(n, count, eligible, pairs, 0, "-")
        return

    tests = 0
    remaining = []
    for k in range(n - 3):
        for i, j in cuts(n, k):
            live = filter_pairs(tables, live, i, j, k)
            tests += 1
        remaining.append(sum(mask.bit_count() for mask in live.values()))
    print(n, count, eligible, pairs, tests, remaining, flush=True)
    if live:
        raise RuntimeError(f"Unexcluded pairs remain at n={n}")
    if (eligible, remaining) != EXPECTED[n]:
        raise RuntimeError(f"Counts differ from the published audit for n={n}")


if __name__ == "__main__":
    print("n words eligible pairs tests survivors_after_each_k")
    for size in range(4, 11):
        audit(size)
