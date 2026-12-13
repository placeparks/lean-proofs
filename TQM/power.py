"""Exact prospective power for a specified monotone, fully logged scenario.

Assume D1 of the D0 defects persist. No case becomes newly defective under the
change. All treated pass records are available for the planned audit. This is
a planning assumption, not required by the error-control result.
"""
from fractions import Fraction as F
from math import comb
from certify import Design


def honest_power(D0, D1, design=Design()):
    if not (isinstance(D0,int) and isinstance(D1,int) and 0 <= D1 <= D0):
        raise ValueError("Expected integer potential counts with 0 <= D1 <= D0")
    x = D0-D1
    prefix = [0]
    for k in range(x+1):
        prefix.append(prefix[-1]+comb(x,k))
    g, r = design.g, design.r
    product = design.alpha*(1-design.reserve)
    floor = design.alpha*design.reserve
    total = min_c = 0
    for t in range(D1+1):
        while product+floor < 1 and min_c <= D0-t:
            product *= g
            min_c += 1
        if min_c > D0-t:
            break
        # t treated persistents, D1-t control persistents, k control beneficiaries.
        needed = max(0,min_c-D1+t)
        total += comb(D1,t)*(prefix[-1]-prefix[needed])
        product *= r
    return F(total,2**D0)


if __name__ == "__main__":
    print("Illustrative fixed cohorts with 20% potential defects under control")
    print("Exact probabilities rounded to 3 decimals in percent")
    print("| Opportunities | D0 | 50% reduction | 70% reduction |")
    print("|---:|---:|---:|---:|")
    for D0 in (80, 100, 160, 200, 300, 400, 500):
        p50 = float(honest_power(D0,D0//2))
        p70 = float(honest_power(D0,3*D0//10))
        print(f"| {D0*5} | {D0} | {100*p50:.3f} | {100*p70:.3f} |")
