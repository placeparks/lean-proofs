"""A research prototype for a fixed, fair-coin rollout and a subsequent blinded audit.

Use only the Python standard library. The decision path uses integer arithmetic.
See METHOD.md for the estimand, registration requirements and limitations.
Research direction: Hannan Shoukat. Method development and code: OpenAI Codex.
"""

import argparse
from dataclasses import dataclass
from fractions import Fraction as F
from math import comb


@dataclass(frozen=True)
class Design:
    """Precommit all choices before assigning any units.

    The null is D1 >= target * D0. Defects are binary, one per eligible unit.
    """
    target: F = F(4, 5)
    tilt: F = F(103, 100)
    alpha: F = F(1, 20)
    reserve: F = F(0)
    guard: F = F(1, 20)

    def __post_init__(self):
        if not all(isinstance(x, F) for x in
                   (self.target, self.tilt, self.alpha, self.reserve, self.guard)):
            raise ValueError("Use fractions, not floating point, for design constants")
        if not 0 < self.alpha < 1 or not 0 < self.target <= 1 or self.tilt <= 1:
            raise ValueError("Require 0 < alpha < 1, 0 < target <= 1 and tilt > 1")
        if self.target.denominator > 100:
            raise ValueError("Use a target with denominator at most 100")
        if not 0 <= self.reserve < 1:
            raise ValueError("Reserve share must be in [0,1)")
        if not 0 <= self.guard <= 1:
            raise ValueError("Guard probability must lie in [0,1]")
        if not 0 < self.r < 1:
            raise ValueError("Tilt too large for this target")

    @property
    def g(self):
        return 2 * self.tilt ** self.target.numerator - 1

    @property
    def r(self):
        p, q = self.target.numerator, self.target.denominator
        return 1 + 2 * (self.tilt ** (p - q) - self.tilt ** p)


@dataclass(frozen=True)
class Record:
    """Counts fixed before the audit. M is the full treated pass manifest size."""
    controls: int
    treated: int
    verified_control_defects: int
    charged_treated_defects: int

    def __post_init__(self):
        values = (self.controls, self.treated, self.verified_control_defects,
                  self.charged_treated_defects)
        if not all(type(x) is int and x >= 0 for x in values):
            raise ValueError("Counts must be nonnegative integers")
        if self.verified_control_defects > self.controls:
            raise ValueError("Control defects exceed control opportunities")
        if self.charged_treated_defects > self.treated:
            raise ValueError("Treated defects exceed treated opportunities")
        if self.treated + self.controls == 0:
            raise ValueError("Empty rollout")

    @property
    def M(self):
        return self.treated - self.charged_treated_defects


def budgets(M, base, r, floor=F(0), cutoff=None, guard=F(1)):
    """Largest allowed number of certifying binary strings for each hidden total.

    All C(M,h) orderings with h ones are equiprobable. Floor the exact
    budget, carrying the unrounded ratio forward for the next h.
    """
    num, den = base.numerator, base.denominator
    rn, rd = r.numerator, r.denominator
    allowed, last, ways = [], -1, 1
    u, v = floor.numerator, floor.denominator
    for h in range(M + 1):
        unrestricted = h <= cutoff if cutoff is not None else num*v >= (v-u)*den
        if unrestricted:
            last = h
            allowed.append(ways)
        else:
            cap = ways*u//v if cutoff is not None else ways*(v*num+u*den)//(v*den)
            allowed.append(min(cap, ways*guard.numerator//guard.denominator))
        ways = ways * (M-h) // (h+1)
        num *= rn
        den *= rd
    return last, allowed


def boundary(M, base, r, floor=F(0), split=False, guard=F(1)):
    """Lexicographically earliest deterministic lower-count audit thresholds.

    Below floor + base * r**h = 1, also apply guard to that budget.
    For each j, find the first n_j at which j
    misses or fewer permit certification. The empty tuple means abstain.
    """
    if type(M) is not int or M < 0 or not isinstance(base, F) or not isinstance(r, F):
        raise ValueError("Need M >= 0 and rational budget and multiplier")
    if not isinstance(guard, F) or not 0 <= guard <= 1:
        raise ValueError("Invalid guard")
    if not isinstance(floor, F) or not 0 <= floor < 1 or not 0 < r < 1 or base <= 0:
        raise ValueError("Invalid conditional budget")
    offset = F(0) if split else floor
    if base + offset < 1:
        return ()
    if base * r**M + offset >= 1:
        return (0,)
    cutoff = None
    if split:
        # Separate rollout and audit error budgets. No partial credit below 1.
        cutoff, value = 0, base
        while value*r >= 1:
            cutoff += 1
            value *= r
    J, remaining = budgets(M, base, r, floor, cutoff, guard)
    return earliest(M, J, remaining)


def earliest(M, J, remaining):
    """Spend a precomputed integer ceiling, subtracted in place at each stage."""
    stages = []

    def new_paths(n, j):
        return comb(n, j) - sum(a * comb(n-t, j-i)
                                for i, (t, a) in enumerate(stages))

    def fits(n, j, spend=False):
        # First crossing at this stage requires exactly j misses.
        a = new_paths(n, j)
        tail = M-n
        start = J+1
        if start > tail+j:
            return True
        count = a * comb(tail, start-j)
        for h in range(start, tail+j+1):
            if count > remaining[h]:
                return False
            if spend:
                remaining[h] -= count
            count = count * (tail - h + j) // (h-j+1)
        return True

    for j in range(J+1):
        lo = max(j, stages[-1][0] if stages else 0)
        hi = M
        while lo < hi:
            mid = (lo+hi)//2
            if fits(mid, j):
                hi = mid
            else:
                lo = mid+1
        if not fits(lo, j, spend=True):
            raise ArithmeticError("Internal error in audit budget")
        stages.append((lo, new_paths(lo, j)))
    return tuple(n for n, _ in stages)


def plan(record, design=Design(), *, split=False):
    c, t = record.verified_control_defects, record.charged_treated_defects
    floor = design.alpha * design.reserve
    base = (design.alpha-floor) * design.g**c * design.r**t
    return boundary(record.M, base, design.r, floor, split, design.guard)


def decide(M, thresholds, stream):
    """Read a prefix of the *one* precommitted random inspection order.

    0 = confirmed clean, 1 = missed defect. Never reshuffle or restart.
    Returns status, number inspected through the decision, missed defects.
    """
    if len(stream) > M or set(stream) - set("01"):
        raise ValueError("Expected at most M binary outcomes")
    if not thresholds:
        return "insufficient evidence", 0, 0
    if thresholds[0] == 0:
        return "passes research test", 0, 0
    misses = 0
    for i, value in enumerate(stream, 1):
        misses += int(value)
        if misses >= len(thresholds):
            return "insufficient evidence", i, misses
        if i >= thresholds[misses]:
            return "passes research test", i, misses
    return "continue audit", len(stream), misses


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for field in Record.__dataclass_fields__:
        parser.add_argument("--"+field.replace("_", "-"), required=True, type=int)
    parser.add_argument("--audit", default="", help="Frozen order, 0 clean, 1 missed defect")
    parser.add_argument("--design-confirmed", action="store_true",
                        help="Confirm the prospective requirements in METHOD.md")
    args = parser.parse_args()
    if not args.design_confirmed:
        parser.error("No inference without the prospective design in METHOD.md")
    rec = Record(*(getattr(args, k) for k in Record.__dataclass_fields__))
    if min(rec.controls, rec.treated) == 0:
        parser.error("No operational comparison with an empty arm. Withhold credit.")
    if rec.treated + rec.controls > 10000 or rec.M > 2000:
        parser.error("Prototype limit exceeded. Do not split a cohort to fit.")
    schedule = plan(rec)
    result, inspected, hidden = decide(rec.M, schedule, args.audit)
    print("Research only. Fixed cohort, target >20% reduction, alpha 0.05, guard 0.05.")
    print("Treated passes on manifest:", rec.M)
    if schedule:
        print("Maximum cumulative misses -> inspections required, if still undecided")
    for j, n in enumerate(schedule):
        print(f"  {j} -> {n}")
    print(f"{result} after {inspected} checks and {hidden} misses.")
    print("No automatic closure, operational release or safety decision.")


if __name__ == "__main__":
    main()
