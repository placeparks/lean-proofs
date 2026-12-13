"""Exact finite audit capacity comparison for the 400-unit clean-log case.

Research direction by Hannan Shoukat. Analysis and code by OpenAI Codex.
Run with Python 3 from any directory. No simulations or external packages.
"""
from collections import Counter
from functools import lru_cache
from math import comb

from certify import Design, Record, plan
from exact import cutoff, propose

CAPS = (60, 80, 100, 120, 150, None)
TOTAL = 1 << 400
G, R = Design().g, Design().r
RN, RD = R.numerator, R.denominator
ROWS = [[comb(m, h) for h in range(m+1)] for m in range(361)]
RP = [RN**h for h in range(361)]
RQ = [RD**h for h in range(361)]


def clean_count(m, n, h):
    """Audit orders with h misses, all outside the first n checks."""
    return ROWS[m-n][h] if h <= m-n else 0


@lru_cache(None)
def minimum(m, h, inverse):
    """First clean prefix with probability at most 1/inverse at h misses."""
    if h > m:
        return 0
    lo, hi = -1, m
    while hi-lo > 1:
        n = (lo+hi)//2
        if clean_count(m, n, h)*inverse <= ROWS[m][h]:
            hi = n
        else:
            lo = n
    return hi


def original(m, first, num, den):
    """Apply both the 5% guard and the original geometric budget."""
    if first > m:
        return 0

    def fits(n):
        # Maximize q_h/r^h by locating the change of its consecutive ratio.
        h = max(first, m - n*RD//(RD-RN))
        return clean_count(m, n, h)*den*RQ[h] <= ROWS[m][h]*num*RP[h]

    lo = minimum(m, first, 20)
    if fits(lo):
        return lo
    hi = m
    while hi-lo > 1:
        n = (lo+hi)//2
        if fits(n):
            hi = n
        else:
            lo = n
    return hi


def improved(m, first):
    return max(minimum(m, first, 20), minimum(m, first+1, 1000))


def counts():
    """Joint histogram of clean-path costs. A failed screen is None."""
    hist = Counter()
    for u in range(41):  # preventable assigned control
        for w in range(41):  # persistent assigned control
            c, t = u+w, 40-w
            weight = comb(40, u)*comb(40, w)
            base = G**c * R**t / 20
            a, b = base.numerator, base.denominator
            h1 = 0
            while a*RP[h1] >= b*RQ[h1]:
                h1 += 1
            h2 = cutoff(c)-t+1
            if h2 <= 0:
                assert h1 == 0
                hist[None, None] += weight << 320
                continue
            for v, ways in enumerate(ROWS[320]):  # neutral assigned treatment
                m = 40-u+v
                n1 = original(m, h1, a, b) if h1 else None
                n2 = improved(m, h2)
                hist[n1, n2] += weight*ways
    assert sum(hist.values()) == TOTAL
    for i, expected in enumerate((284534897434952382733722, 649327340446148788670608)):
        assert sum(k for pair, k in hist.items() if pair[i] is not None) == expected << 320
    return hist


def cross_check():
    """Check the fast first stage against the full proposal routines."""
    for c, t in ((0, 0), (40, 20), (45, 18), (50, 15), (55, 7), (80, 0)):
        for m in (0, 20, 100, 180, 250, 320):
            if c+t+m > 400:
                continue
            rec = Record(400-m-t, m+t, c, t)
            base = G**c * R**t / 20
            h1 = next(h for h in range(361) if base*R**h < 1)
            h2 = cutoff(c)-t+1
            for actual, expected in (
                (original(m, h1, base.numerator, base.denominator) if h1 else None, plan(rec)),
                (improved(m, h2) if h2 > 0 else None, propose(rec)),
            ):
                assert actual == (expected[0] if expected else None)


def results(hist, cap):
    limit = 400 if cap is None else cap
    awarded, work = [0, 0], [0, 0]
    gain, loss = 0, 0
    for pair, weight in hist.items():
        passed = [n is not None and n <= limit for n in pair]
        for i, n in enumerate(pair):
            awarded[i] += weight*passed[i]
            work[i] += weight*min(n or 0, limit)
        gain += weight*(passed[1] and not passed[0])
        loss += weight*(passed[0] and not passed[1])
    assert awarded[1]-awarded[0] == gain-loss
    return (*awarded, *work, gain, loss)


def screened(hist):
    """Index by cap and rule. Values count awards and checks after skipping.

    A path with a feasible first threshold n contributes at every cap >= n.
    With clean logs it passes at n. Withholding on infeasible paths costs zero.
    """
    rows = [[[0, 0] for _ in range(2)] for _ in range(401)]
    for pair, weight in hist.items():
        for i, n in enumerate(pair):
            if n is not None:
                rows[n][i][0] += weight
                rows[n][i][1] += n*weight
    for cap in range(1, len(rows)):
        for i in range(2):
            for j in range(2):
                rows[cap][i][j] += rows[cap-1][i][j]
    return rows


def main():
    cross_check()
    hist = counts()
    rows = screened(hist)
    print("## Unoptimized audits")
    print()
    print("| Cap | v1 power | v2 power | Change (pp) | v1 mean | v2 mean | Gained | Lost |")
    print("|---|---:|---:|---:|---:|---:|---:|---:|")
    for cap in CAPS:
        a, b, x, y, g, l = results(hist, cap)
        (a1, x1), (b1, y1) = rows[400 if cap is None else cap]
        assert (a, b) == (a1, b1) and x1 <= x and y1 <= y
        if cap is None:
            assert (x1, y1) == (x, y)
        print(f"| {cap or 'Unlimited'} | {a/TOTAL:.4%} | {b/TOTAL:.4%} | "
              f"{100*(b-a)/TOTAL:+.4f} | {x/TOTAL:.2f} | {y/TOTAL:.2f} | "
              f"{g/TOTAL:.4%} | {l/TOTAL:.4%} |")

    target = rows[-1][0][1]
    best = max(k for k, row in enumerate(rows) if row[1][1] <= target)
    assert rows[best][1][1] <= target < rows[best+1][1][1]
    print()
    print("## Skip infeasible audits")
    print()
    print("| Cap | v1 power | v2 power | v1 mean | v2 mean |")
    print("|---|---:|---:|---:|---:|")
    for cap in sorted(set(CAPS[:-1]) | {best, best+1, 400}):
        (a, x), (b, y) = rows[cap]
        print(f"| {cap if cap < 400 else 'Unlimited'} | {a/TOTAL:.4%} | "
              f"{b/TOTAL:.4%} | {x/TOTAL:.4f} | {y/TOTAL:.4f} |")
    print()
    print("Largest v2 cap with mean work at most unrestricted v1:", best)
    print(f"Power change against unrestricted v1: "
          f"{100*(rows[best][1][0]-rows[-1][0][0])/TOTAL:+.4f} pp")


if __name__ == "__main__":
    main()
