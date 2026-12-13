"""Independent integer replay of a threshold schedule by surviving-prefix counts.

This checker does not call the planner's first-crossing recurrence, budget
rounding routine or binary search. It checks every hidden population size.
"""
from fractions import Fraction as F
from math import comb
from certify import Design, Record, plan


def replay(M, steps):
    # After processing the cutoff at n, alive[j] counts length-n binary
    # prefixes with j misses which have not yet crossed the threshold.
    if any(type(n) is not int or n < j or n > M for j,n in enumerate(steps)):
        raise ValueError("Invalid threshold")
    if any(x > y for x,y in zip(steps,steps[1:])):
        raise ValueError("Decreasing threshold")
    alive = [1]
    next_stage = 0
    for n in range(M+1):
        if n:
            alive = [alive[0]]+[a+b for a,b in zip(alive,alive[1:])]+[alive[-1]]
        while next_stage < len(steps) and steps[next_stage] == n:
            alive[next_stage] = 0
            next_stage += 1
    return [1-F(survivors,comb(M,h)) for h,survivors in enumerate(alive)]


def check(rec, design, steps, *, split=False):
    rates = replay(rec.M,steps)
    risk = design.alpha
    reserve = design.reserve*risk
    product = (risk-reserve)*design.g**rec.verified_control_defects*design.r**rec.charged_treated_defects
    for h,rate in enumerate(rates):
        if split:
            cap = F(1) if product >= 1 else min(reserve,design.guard)
        else:
            score = reserve+product
            cap = F(1) if score >= 1 else min(score,design.guard)
        if rate > cap:
            raise ValueError(f"Budget exceeded at hidden count {h}")
        product *= design.r
    return rates


def main():
    case = Record(500,500,40,10)
    for key,d in [("Guarded",Design()), ("Unguarded",Design(guard=F(1))),
                  ("Strict",Design(guard=F(0))),
                  ("Blend",Design(guard=F(1),reserve=F(1,2))),
                  ("Split",Design(guard=F(1),reserve=F(1,2)))]:
        steps = plan(case,d,split=(key=="Split"))
        rates = check(case,d,steps,split=(key=="Split"))
        print(f"{key}: checked {len(rates)} hidden totals, "
              f"first restricted h={len(steps)}, pass probability {float(rates[len(steps)]):.8f}.")
    try:
        check(case,Design(),(169,))
    except ValueError as exc:
        print("Deliberately unsafe plan caught:",exc)
    else:
        raise AssertionError("Missed unsafe stopping rule")


if __name__ == "__main__":
    main()
