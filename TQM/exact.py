"""Exact integer calibration of a 20% improvement test and its blinded audit.

The Lean integration check is in Replay.lean. This separate implementation
packs the y coordinate of the assignment table into carry-free integer lanes.
Only the standard library is required.
"""
import argparse
from dataclasses import dataclass
from functools import lru_cache
from math import comb
from certify import Record, Design, earliest, decide
from verify import replay

LIMIT = 400
DEN = 1000


def wins(c, t):
    return max(4*c-5*t, 0)**2 >= 52*(c+t)+90


def pay(c, t):
    if wins(c,t):
        return DEN
    if wins(c,max(0,t-1)):
        return 50
    return 1


def cutoff(c):
    """Largest t that clears the full-information screen, or -1."""
    lo, hi = -1, c+1
    while hi-lo > 1:
        mid = (lo+hi)//2
        if wins(c,mid):
            lo = mid
        else:
            hi = mid
    return lo


def allowances(rec):
    m, c, t = rec.M, rec.verified_control_defects, rec.charged_treated_defects
    return [comb(m,h)*pay(c,t+h)//DEN for h in range(m+1)]


def propose(rec):
    """Candidate only. The separate validator is authoritative for the audit."""
    j = cutoff(rec.verified_control_defects) - rec.charged_treated_defects
    if j < 0:
        return ()
    if j >= rec.M:
        return (0,)
    return earliest(rec.M,j,allowances(rec))


def validate(rec, steps):
    if rec.controls+rec.treated > LIMIT:
        raise ValueError("This rule has been calibrated only up to 400 units")
    rates = replay(rec.M,steps)
    for h,rate in enumerate(rates):
        if DEN*rate > pay(rec.verified_control_defects,rec.charged_treated_defects+h):
            raise ValueError(f"Rejected schedule at hidden count {h}")
    return rates


@dataclass(frozen=True)
class Report:
    population: int
    tested: int
    maximum: int
    scale: int
    witness: tuple
    by_size: tuple = ()

    @property
    def valid(self):
        return 20*self.maximum <= self.scale


@lru_cache(maxsize=2)
def calibrate(N=LIMIT):
    """All possible null populations of size up to N, integer comparisons only."""
    if type(N) is not int or not 0 <= N <= LIMIT:
        raise ValueError("Need an integer calibration horizon in [0,400]")
    # Each lane must hold even the unused upper triangle after both transforms.
    width = (2*N+DEN.bit_length()+4+7)//8
    bits = 8*width
    # For a fixed c the pay function has three pieces in t. Precompute
    # binomial partial sums, including the two tails when c is too small.
    cum = []
    for y in range(N+1):
        row = [0]
        for t in range(y+1):
            row.append(row[-1]+comb(y,t))
        cum.append(row)
    a = []
    for c in range(N+1):
        j = cutoff(c)
        row = []
        for y in range(N+1):
            v = 1<<y
            if j >= 0:
                v += 950*cum[y][min(j+1,y+1)] + 49*cum[y][min(j+2,y+1)]
            row.append(v.to_bytes(width,"little"))
        a.append(int.from_bytes(b"".join(row),"little"))
    # Pascal transform of the control-only count.
    for start in range(1,N+1):
        for i in range(N,start-1,-1):
            a[i] += a[i-1]
    worst, witness, tested = -1, None, 0
    by_size = [(-1, None)]*(N+1)
    for z in range(N+1):
        next_plane = []
        for x, packed in enumerate(a):
            upper = N-x-z
            low = max(0,(4*x-z+4)//5)
            if low <= upper:
                buf = (packed >> (bits*low)).to_bytes(width*(N-low+1),"little")
                for i,y in enumerate(range(low,upper+1)):
                    count = int.from_bytes(buf[i*width:(i+1)*width],"little")
                    size = x+y+z
                    if count > by_size[size][0]:
                        by_size[size] = (count, (x,y,z))
                    scaled = count << (upper-y)
                    if scaled > worst:
                        worst,witness = scaled,(x,y,z)
                tested += upper-low+1
            if upper:
                # F(x,y,z+1) = F(x+1,y,z)+F(x,y+1,z)-2F(x,y,z).
                # Every retained lane is nonnegative. The discarded high lanes
                # cannot affect the low-order result modulo the row width.
                val = a[x+1]+(packed >> bits)-2*packed
                next_plane.append(val & ((1 << (upper*bits))-1))
        a = next_plane
    return Report(N,tested,worst,DEN << N,witness,tuple(by_size))


def plan(rec):
    if not isinstance(rec,Record) or rec.treated+rec.controls > LIMIT:
        raise ValueError("Use a prespecified cohort of at most 400, never split a larger one")
    if not calibrate().valid:
        raise ArithmeticError("Rollout calibration failed")
    schedule = propose(rec)
    validate(rec,schedule)
    return schedule


def direct(x,y,z,score=pay):
    """Slow independent binomial sum for a selected potential population."""
    return sum(comb(x,i)*comb(y,j)*comb(z,k)*score(i+k,j+z-k)
               for i in range(x+1) for j in range(y+1) for k in range(z+1))


def dominates():
    """Check every possible full-report pass of the original product test."""
    d = Design()
    n = 0
    rpow = [d.r**t for t in range(LIMIT+1)]
    for c in range(LIMIT+1):
        score = d.alpha*d.g**c
        for t in range(LIMIT+1-c):
            if score*rpow[t] < 1:
                break
            if not wins(c,t):
                raise ValueError(f"Lost original full-data pass at {(c,t)}")
            n += 1
    return n


def evaluate(rec, audit, cap=None):
    """Apply a prospective capacity cap. A stopped, inconclusive audit gets no credit."""
    if min(rec.controls, rec.treated) == 0:
        raise ValueError("Empty comparison arm. Withhold credit.")
    if cap is None:
        cap = rec.M
    if type(cap) is not int or cap < 0:
        raise ValueError("Capacity must be a nonnegative integer")
    if len(audit) > min(rec.M, cap) or set(audit) - set("01"):
        raise ValueError("Use the frozen binary prefix within the manifest and capacity")
    steps = plan(rec)
    if steps and all(n > cap for n in steps):
        return steps, "capacity insufficient, skip audit and withhold credit", 0, 0
    status, n, h = decide(rec.M, steps, audit)
    if n >= cap and status == "continue audit":
        status = "capacity exhausted, no credit"
    return steps, status, n, h


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for field in Record.__dataclass_fields__:
        parser.add_argument("--"+field.replace("_","-"),type=int)
    parser.add_argument("--audit", help="Cumulative frozen prefix, 0 clean and 1 missed")
    parser.add_argument("--capacity", type=int, help="Precommitted maximum checks")
    parser.add_argument("--design-confirmed", action="store_true",
                        help="Confirm all design requirements in UPGRADE.md")
    args = parser.parse_args()
    if any(x is not None and x is not False for x in vars(args).values()):
        counts = [getattr(args, k) for k in Record.__dataclass_fields__]
        if not args.design_confirmed or None in counts:
            parser.error("A record needs all four counts and --design-confirmed. See UPGRADE.md")
        try:
            steps,status,n,h = evaluate(Record(*counts), args.audit or "", args.capacity)
        except (ArithmeticError, ValueError) as err:
            parser.error(str(err))
        print("N <= 400. Rollout calibration and schedule replay passed.")
        print("Inspection thresholds by miss count, starting at zero:", steps)
        print(f"{status} after {n} checks and {h} misses.")
        print("Research only. No automatic closure, operational release or safety decision.")
        return
    result=calibrate()
    x,y,z = result.witness
    value = direct(x,y,z)
    if value << (LIMIT-x-y-z) != result.maximum or not result.valid:
        raise ArithmeticError("Calibration or witness check failed")
    print("Null triples checked:",result.tested)
    print("Maximal budget expectation at (control only, treated only, both):",result.witness)
    print(f"Bound: {value} / {DEN << (x+y+z)} = {100*result.maximum/result.scale:.8f}%")
    print("Original full-data count pairs retained:",dominates())
    for x,z in [(40,40),(56,24)]:
        n = direct(x,0,z,lambda c,t:int(wins(c,t)))
        print(f"Power D0={x+z}, D1={z}: {n}/{2**(x+z)} = {100*n/(2**(x+z)):.6f}%")


if __name__=="__main__":
    main()
