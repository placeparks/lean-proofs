"""Exact finite V_j from SiblingLoss.md, §6. For small levels only."""
from functools import lru_cache
from fractions import Fraction
from math import comb


def depth(j):
    # Round j / (2 log_2(4/3)) to the nearest integer without floats.
    k = 0
    while 4**(2*k+1) < (1 << j) * 3**(2*k+1):
        k += 1
    return k


@lru_cache(maxsize=None)
def accepts(n, budget):
    while n != 1 and budget > 0:
        n = 3*n+1 if n % 2 else n//2
        budget -= 1
    return n == 1 and budget >= 0


def exact(j):
    """Sum the conditional variance over cells of the finest possible start."""
    k = depth(j)
    cap = 8*(j+1)-k
    m, q = 3**k, 2**(k-j)
    den = 2**cap
    w = [comb(s-1, k-1) << (cap-s) for s in range(k, cap+1)]
    if sum(w) + sum(comb(cap, r) for r in range(k)) != den:
        raise AssertionError("negative binomial tail")
    total, covered = 0, 0
    # In the coordinate u=3^k*x, a cell is ((n-1)*q,n*q].
    for n in range(m//q + 1, (2*m+q-1)//q + 1):
        width = min(2*m, n*q) - max(m, (n-1)*q)
        covered += width
        success = 0
        ancestor = n
        for d, weight in enumerate(w):
            if accepts(ancestor, cap-k-d):
                success += weight
            ancestor = (ancestor+1)//2
        total += 2*width*success*(den-success)
    if covered != m:
        raise AssertionError("incomplete interval")
    return Fraction(total, m*den*den)


def direct(j):
    """Independent full grid, no ancestor recursion or variance identity."""
    k = depth(j)
    cap = 8*(j+1)-k
    m = 3**k
    # The kth head of fair coins occurs at time s exactly when there
    # are k-1 heads just beforehand. Count all length-cap strings.
    row, weights = [1] + [0]*k, {}
    for s in range(1, cap+1):
        if s >= k:
            weights[s] = row[k-1] * 2**(cap-s)
        row = [row[0]] + [row[r]+row[r-1] for r in range(1, k+1)]
    tail = sum(row[:k])
    count = 0
    for u in range(m+1, 2*m+1):
        by_label = [[], []]
        by_label[0].append(tail)
        for s, weight in weights.items():
            z = -(-(u << j)//2**s)
            for _ in range(cap-s):
                if z == 1:
                    break
                z = z//2 if z % 2 == 0 else z*3+1
            by_label[int(z == 1)].append(weight)
        count += sum(2*a*b for a in by_label[0] for b in by_label[1])
    return Fraction(count, m*4**cap)


if __name__ == "__main__":
    print("j depth V_j (decimal rounded)")
    for j in range(2, 11):
        v = exact(j)
        if j <= 6 and direct(j) != v:
            raise AssertionError(j)
        print(j, depth(j), f"{float(v):.10f}")
    print("V_6 =", exact(6))
