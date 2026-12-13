"""Conditional-event comparator screens for the finite randomized audit.

Standalone research calculations. Run python -B TQM/review/causal_comparator.py.
No dependency beyond Python 3.10+ and the study files. No operational decisions.
These comparisons reuse the study's computational routines and are not an
independent implementation of the rollout checker, nor Lean theorems.
"""
from collections import Counter
from functools import lru_cache
from math import comb
from pathlib import Path
from statistics import NormalDist
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import exact
from capacity import improved, ROWS

PRESET = exact.wins


@lru_cache(None)
def last_t(n, mid):
    """Largest k in the lower binomial tail passing at 5%, or -1."""
    # Binomial(n,4/9), probabilities scaled by 9**n.
    mass, before, scale = 5**n, 0, 9**n
    for k in range(n+1):
        if 10*(2*before+(1 if mid else 2)*mass) > scale:
            return k-1
        before += mass
        mass = mass*(n-k)*4//(5*(k+1))
    raise ArithmeticError("Tail never exceeded the threshold")


def conditional(c,t):
    return t <= last_t(c+t, False)


def raw_score(c,t):
    # Rounded coefficient, cross-checked on the whole count triangle.
    return c+t > 0 and 1000*max(4*c-5*t,0)**2 >= 54111*(c+t)


def guarded_score(c,t):
    return c >= 5 and raw_score(c,t)


def guarded_mid(c,t):
    return c >= 5 and t <= last_t(c+t, True)


def power_count(rule, z=40):
    return exact.direct(80-z,0,z,lambda c,t:int(rule(c,t)))


def capacities():
    # In the 80-to-40 example only the first threshold matters on clean logs.
    hist = Counter()
    for u in range(41):
        for w in range(41):
            first = exact.cutoff(u+w)-(40-w)+1
            if first <= 0:
                continue
            wt = comb(40,u)*comb(40,w)
            for v,ways in enumerate(ROWS[320]):
                hist[improved(40-u+v,first)] += wt*ways
    assert sum(hist.values()) == power_count(exact.wins) << 320
    return [(k,100*sum(w for n,w in hist.items() if n<=k)/2**400,
             sum(n*w for n,w in hist.items() if n<=k)/2**400)
            for k in (80,120,127,400)]


def compare(rule):
    # The original scanner uses a monotone cutoff, with a pay allowance of
    # 1000, 50, 1 thousandths on passes, adjacent misses, and all other misses.
    # Restrict the substitution to this calibration and clear the shared cache.
    with patch.object(exact,"wins",rule):
        exact.calibrate.cache_clear()
        try:
            missing,extra = [],[]
            for c in range(401):
                cutoff = exact.cutoff(c)
                for t in range(401-c):
                    p = rule(c,t)
                    assert p == (t<=cutoff)
                    if p and t:
                        assert rule(c,t-1)
                    if p and c+t<400:
                        assert rule(c+1,t)
                    if p and not PRESET(c,t):
                        extra.append((c,t))
                    if not p and PRESET(c,t):
                        missing.append((c,t))
            r = exact.calibrate()
            assert r.tested == 6974088
            x,y,z = r.witness
            assert exact.direct(x,y,z) << (400-x-y-z) == r.maximum
            print(rule.__name__, "max allowance", r.witness, f"{r.maximum/r.scale:.9%}",
                  "valid" if r.valid else "FAILED")
            print("  count pairs v2 alone / comparator alone",len(missing),len(extra),
                  "examples",missing[:2],extra[:2])
            print("  0%, 20%, 30%, 40%, 50%, 60%, 70%, 80% reduction")
            print(" ",*[f"{power_count(rule,k)/2**80:.6%}" for k in (80,64,56,48,40,32,24,16)])
            if r.valid:
                for cap,p,m in capacities():
                    print(f"  cap {cap} power {p:.6f}% mean {m:.6f}")
            else:
                clean = exact.direct(x,y,z,lambda c,t:int(rule(c,t)))
                print("  full-report false credit at witness",f"{clean}/{2**(x+y+z)}")
            print(flush=True)
        finally:
            exact.calibrate.cache_clear()


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    threshold = 20*NormalDist().inv_cdf(.95)**2
    for c in range(401):
        for t in range(401-c):
            assert raw_score(c,t) == (c+t>0 and max(4*c-5*t,0)**2 >= threshold*(c+t))
    for n in range(81):
        for t in range(n+1):
            below = sum(comb(n,j)*4**j*5**(n-j) for j in range(t))
            mass = comb(n,t)*4**t*5**(n-t)
            assert conditional(n-t,t) == (20*(below+mass) <= 9**n)
            assert (t<=last_t(n,True)) == (10*(2*below+mass) <= 9**n)
    for rule in [raw_score,guarded_score,guarded_mid,conditional,PRESET]:
        compare(rule)


if __name__=="__main__":
    main()
