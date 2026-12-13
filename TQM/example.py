"""Exact first-clean-path comparison for one constructed 1,000-unit rollout.

The comparison lets the split-budget benchmark know the entire initial record
in advance. It is a lower bound for that benchmark class, not a prescription
to choose a test after the fact. All decision comparisons use rational numbers.
"""
from math import comb
from fractions import Fraction as F
from certify import Design, Record, plan

D = Design(reserve=F(1,2), guard=F(1))
EXAMPLE = Record(500, 500, 40, 10)


def clean_prob(M, h, n):
    return F(comb(M-n, h), comb(M, h))


def separate_min(M, j, allowance):
    """First clean n that rules out h >= j+1 with the specified allowance."""
    if allowance < 0:
        return None
    lo, hi = 0, M
    while lo < hi:
        mid = (lo+hi)//2
        if clean_prob(M, j+1, mid) <= allowance:
            hi = mid
        else:
            lo = mid+1
    return lo


def factors(s):
    return 2*s**4-1, 1+2/s-2*s**4


def bound_peak(C, U):
    """Enclose max g(s)^C r(s)^U over valid s for target 4/5.

    Both log factors are strictly concave for s>=1, r(s)>0. The upper
    endpoint 1.08 covers the maximum for C=40 and U>=10. No log evaluated.
    """
    lo, hi = F(1), F(108,100)

    def sign(s):
        g, r = factors(s)
        return 8*C*s**3*r - U*(2/s**2+8*s**3)*g

    if not (U > 0 and factors(hi)[1] > 0 and sign(hi) < 0):
        raise ValueError("Derivative bracket not established for this record")
    if sign(lo) <= 0:
        return F(1), F(1)
    for _ in range(48):
        s = (lo+hi)/2
        if sign(s) > 0:
            lo = s
        else:
            hi = s
    g0, r0 = factors(lo)
    g1, _ = factors(hi)
    return g0**C*r0**U, g1**C*r0**U


def oracle():
    """Search all allowed hidden totals. Upper/lower optima must agree."""
    M = EXAMPLE.M
    rows = []
    for j in range(M+1):
        lb, ub = bound_peak(40,10+j)
        if D.alpha*ub < 1:
            break  # Every further power of r weakly reduces each candidate.
        n_min = separate_min(M, j, D.alpha - 1/ub)
        n_max = separate_min(M, j, D.alpha - 1/lb)
        if n_min != n_max or n_min is None:
            raise ArithmeticError("Need tighter bounds")
        rows.append(n_min)
    return rows


def worst_clean(n):
    M = EXAMPLE.M
    base = D.alpha*(1-D.reserve)*D.g**40*D.r**10
    ratios = []
    for h in range(M+1):
        cap = D.reserve*D.alpha+base*D.r**h
        if cap < 1:
            ratios.append((clean_prob(M,h,n)/cap,h))
    return max(ratios)


def main():
    m = EXAMPLE.M
    a = plan(EXAMPLE, D)
    split = plan(EXAMPLE, D, split=True)
    print("Constructed example: 500 control, 500 treated. C=40, T=10, M=490.")
    print("Inspection thresholds in order of cumulative misses from zero")
    print("  Primary guarded method:", plan(EXAMPLE))
    print("  No benefit of hiding (guard 0):", plan(EXAMPLE, Design(guard=F(0))))
    print("  Blended, unguarded:", a)
    print("  Equal split:            ", split)
    print("  Unblended, unguarded:  ", plan(EXAMPLE, Design(guard=F(1))))
    for n in [a[0]-1, a[0]]:
        ratio,h = worst_clean(n)
        print(f"  Blend at n={n}, worst clean-path probability/budget = {float(ratio):.8f} at h={h}.")
    for n in [169,170]:
        print(f"  Guard at n={n}, probability of no miss if h=7: {float(clean_prob(m,7,n)):.8f}")
    rows = oracle()
    print("Best split by cutoff j starting at zero, optimizing the factor too:", rows)
    print("Oracle split minimum:", min(rows))
    print(f"Fewer clean inspections with guard vs oracle split: {100*(1-plan(EXAMPLE)[0]/min(rows)):.2f}%.")
    cap5 = D.alpha*(D.reserve + (1-D.reserve)*D.g**40*D.r**15)
    only = separate_min(m,4,cap5)
    ratio,h = worst_clean(only)
    print(f"Checking h=5 alone would stop at {only}, overspending the h={h} budget by a factor of {float(ratio):.2f}.")


if __name__ == "__main__":
    main()
