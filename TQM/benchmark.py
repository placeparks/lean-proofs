"""Synthetic stress tests. Seeded Monte Carlo, separate from the exact proofs.

Run with Python 3.10+ from this directory. No third-party packages.
All cohorts below are constructed examples and all methods use the same data.
"""
from collections import Counter
from functools import lru_cache
from random import Random
from math import sqrt
from fractions import Fraction as F
from certify import Record, Design, plan, decide

REPS = 6000
SEED = 185901
N = 400
D0 = 80
BLEND = Design(reserve=F(1,2), guard=F(1))
PURE = Design(guard=F(1))
PRIMARY = Design()
# (name, adverse under treatment, adverse in both potential states, treated
# reporting probability). Controls have complete reporting in this experiment.
CASES = [
    ("Unchanged, complete logs", 80, 80, 100),
    ("Unchanged, half logged", 80, 80, 50),
    ("Exactly 20% reduction, half logged", 64, 64, 50),
    ("Exactly 20% reduction, mixed effects", 64, 32, 50),
    ("50% reduction, complete logs", 40, 40, 100),
    ("70% reduction, complete logs", 24, 24, 100),
    ("70% reduction, 90% logged", 24, 24, 90),
    ("70% reduction, half logged", 24, 24, 50),
]

@lru_cache(maxsize=100000)
def schedules(rec):
    return (plan(rec, BLEND), plan(rec, BLEND, split=True), plan(rec, PURE), plan(rec))

@lru_cache(maxsize=None)
def enough(c, t):
    return PRIMARY.alpha * PRIMARY.g**c * PRIMARY.r**t >= 1


def experiment(d1, both, report_pct, rng, reps):
    counts = Counter()
    successful = Counter()
    inspections = Counter()
    for _ in range(reps):
        # One iid fair coin per opportunity, condensed into four disjoint strata.
        tt_both = rng.getrandbits(both).bit_count()
        tt_benefit = rng.getrandbits(D0-both).bit_count()
        tt_harm = rng.getrandbits(d1-both).bit_count()
        tt_neither = rng.getrandbits(N-D0-d1+both).bit_count()
        nt = tt_both + tt_benefit + tt_harm + tt_neither
        c = D0 - tt_both - tt_benefit
        true_t = tt_both + tt_harm
        t = sum(rng.randrange(100) < report_pct for _ in range(true_t))
        rec = Record(N-nt, nt, c, t)
        # Positions of unreported defects in a uniform permutation of passes.
        missed = rng.sample(range(rec.M), true_t-t)
        path = bytearray(b"0"*rec.M)
        for pos in missed:
            path[pos] = ord("1")
        stream = path.decode()
        counts["raw"] += (0 < nt < N and 5*t*(N-nt) < 4*c*nt)
        counts["naive"] += enough(c, t)
        counts["full"] += enough(c, true_t)
        for key, schedule in zip(("blend", "split", "pure", "guard"), schedules(rec)):
            status, n, _ = decide(rec.M, schedule, stream)
            ok = status == "passes research test"
            counts[key] += ok
            inspections[key] += n
            if ok:
                successful[key] += n
            if status == "continue audit":
                raise RuntimeError("Incomplete census")
    return counts, inspections, successful


def main():
    print(f"Seed {SEED}, {REPS:,} replications per row, {N} opportunities, D0={D0}.")
    print("Entries are percentages of rollouts passing each rule.")
    print()
    print("| Scenario | Raw target | Logs only | Full data | Split | Pure | Blend | Guard |")
    print("|---|---:|---:|---:|---:|---:|---:|---:|")
    costs = []
    for i, (name,d1,both,pct) in enumerate(CASES):
        counts, inspections, successful = experiment(d1,both,pct,Random(SEED+i),REPS)
        values = [counts[k] for k in ("raw", "naive", "full", "split", "pure", "blend", "guard")]
        print("|",name,"|", " | ".join(f"{100*n/REPS:.2f}" for n in values), "|", flush=True)
        costs.append((name, counts, inspections, successful))
    print()
    print("Mean additional treated-pass inspections per rollout / per passing rollout")
    print()
    print("| Scenario | Split | Pure | Blend | Guard |")
    print("|---|---:|---:|---:|---:|")
    for name, counts, inspections, successful in costs:
        parts = []
        for k in ("split","pure","blend","guard"):
            avg = f"{successful[k]/counts[k]:.1f}" if counts[k] else "n/a"
            parts.append(f"{inspections[k]/REPS:.1f} / {avg}")
        print("|",name,"|", " | ".join(parts),"|")
    print()
    print(f"Maximum Monte Carlo standard error for an individual rate: {50/sqrt(REPS):.2f} percentage points.")
    print("Zero observed is not zero risk. These runs do not estimate performance at real sites.")


if __name__ == "__main__":
    main()
