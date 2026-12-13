"""Paired evaluation for the original and exact 400-unit rules.

Run after the same eligibility and test-design assumptions in METHOD.md.
This is a synthetic development benchmark, never a live test.
"""
from functools import lru_cache
from math import comb
from random import Random

import exact
from benchmark import SEED, REPS, CASES, N, D0
from certify import Record, plan, decide
from power import honest_power


@lru_cache(maxsize=50000)
def schedules(rec):
    # Calibration runs once in main. Compare on common paths.
    return plan(rec), exact.propose(rec)


def paired(d1,both,pct,seed):
    rng = Random(seed)
    passed = [0,0]
    checked = [0,0]
    passing_checked = [0,0]
    gain = loss = 0
    for _ in range(REPS):
        z = rng.getrandbits(both).bit_count()
        x = rng.getrandbits(D0-both).bit_count()
        y = rng.getrandbits(d1-both).bit_count()
        v = rng.getrandbits(N-D0-d1+both).bit_count()
        nt = z+x+y+v
        c, actual_t = D0-z-x,z+y
        t = sum(rng.randrange(100)<pct for _ in range(actual_t))
        rec = Record(N-nt,nt,c,t)
        path = bytearray(b"0"*rec.M)
        for pos in rng.sample(range(rec.M),actual_t-t):
            path[pos] = ord("1")
        outcomes = []
        stream = path.decode()
        for i,sch in enumerate(schedules(rec)):
            status,k,_ = decide(rec.M,sch,stream)
            ok = status=="passes research test"
            if status=="continue audit":
                raise ValueError("Unexpected unfinished census")
            outcomes.append(ok)
            passed[i] += ok
            checked[i] += k
            passing_checked[i] += k*ok
        gain += outcomes==[False,True]
        loss += outcomes==[True,False]
    return passed,checked,passing_checked,gain,loss


def main():
    report=exact.calibrate()
    if not report.valid or N>report.population:
        raise RuntimeError("Calibration failed")
    print("# Comparison of the two guarded rules")
    print()
    print("## Exact power when every defect is reported")
    print()
    print("Each row fixes a 400-unit population with 80 potential defects under control.")
    print("All treated defects persist from control. The audit is allowed to finish.")
    print()
    print("| True reduction | Original | New | Change in percentage points |")
    print("|---|---:|---:|---:|")
    for d1 in (80,64,56,48,40,32,24,16):
        p1 = honest_power(D0,d1)
        p2 = exact.direct(D0-d1,0,d1,lambda c,t:int(exact.wins(c,t)))/2**D0
        print(f"| {100*(D0-d1)/D0:.0f}% | {float(p1)*100:.3f}% | {100*p2:.3f}% | {100*(p2-float(p1)):+.3f} |")
    print()
    print("At 0% or exactly 20% reduction, a pass is a false positive. Higher is worse in these rows.")
    print()
    print("## Same draws, same audit order")
    print()
    print(f"Python simulation with {REPS:,} draws per row. Seed {SEED} plus zero-based row number.")
    print("Each rule uses its own full-data screen. Inspections count additional treated-pass checks.")
    print("Means include rollouts that ended without a pass. Gains and losses are counts of changed decisions.")
    print()
    print("| Scenario | Old pass | New pass | Old mean checks | New mean checks | Gained | Lost |")
    print("|---|---:|---:|---:|---:|---:|---:|")
    for i,(name,d1,both,pct) in enumerate(CASES):
        passed,checked,_,a,b=paired(d1,both,pct,SEED+i)
        print(f"| {name} | {passed[0]/REPS:.2%} | {passed[1]/REPS:.2%} | {checked[0]/REPS:.1f} | {checked[1]/REPS:.1f} | {a} | {b} |",flush=True)
    print()
    print("The mixed case includes 32 persistent defects, 48 beneficiaries, and 32 harmed units.")
    print("Reporting percentages apply to treated defects. Control defects are fully reported.")
    print("Each simulated rate has Monte Carlo standard error at most 0.65 percentage points.")
    print("Development examples informed the rule. The numerical bounds come from exact counting, independent of this simulation.")


if __name__ == "__main__":
    main()
