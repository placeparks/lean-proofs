"""Reproduce the paired simulation rows and append the independent repeat.

Run python -B TQM/figure_sim.py. Intervals quantify Monte Carlo uncertainty
for each individual rate. They do not bound the error of the procedure.
"""
import csv
from math import sqrt
from pathlib import Path
from statistics import NormalDist

import comparison
import stress

DEST = Path(__file__).resolve().parent / "figures" / "simulations.csv"
Z = NormalDist().inv_cdf(0.975)


def row(case, rule, passed, trials, seed):
    """Two-sided pointwise 95% Wilson score interval without continuity correction."""
    p = passed/trials
    denominator = 1 + Z**2/trials
    center = (p + Z**2/(2*trials))/denominator
    radius = Z*sqrt(p*(1-p)/trials + Z**2/(4*trials**2))/denominator
    low = 0.0 if passed == 0 else center-radius
    high = 1.0 if passed == trials else center+radius
    assert 0 <= low <= p <= high <= 1
    return case, rule, passed, trials, seed, p, low, high


def main():
    rows = []
    for i, (_, d1, both, pct) in enumerate(comparison.CASES):
        seed = comparison.SEED+i
        counts = comparison.paired(d1, both, pct, seed)[0]
        reduction = 100*(comparison.D0-d1)//comparison.D0
        effect = "Unchanged" if reduction == 0 else f"{reduction}% reduction"
        if d1 != both:
            effect += " (mixed)"
        label = f"{effect}, {pct}% logged"
        for rule, passed in zip(("v1", "v2"), counts, strict=True):
            rows.append(row(label, rule, passed, comparison.REPS, seed))
        print(label, counts, flush=True)
    assert len(rows) == 16 and rows[5][2:5] == (314, 6000, 185903)
    # Previously recorded independent result. Recheck with python -B TQM/stress.py.
    assert (stress.REPS, stress.SEED) == (100000, 481720)
    rows.append(row("20% reduction, 50% logged (repeat)", "v2", 4540,
                    stress.REPS, stress.SEED))
    DEST.parent.mkdir(exist_ok=True)
    with DEST.open("w", encoding="utf-8", newline="") as handle:
        writer = csv.writer(handle, lineterminator="\n")
        writer.writerow(("case", "rule", "passed", "trials", "seed", "p", "low", "high"))
        writer.writerows(rows)
    print(f"Wrote {len(rows)} rows to {DEST}")


if __name__ == "__main__":
    main()
