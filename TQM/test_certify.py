"""Independent checks by enumeration of assignments and audit orderings."""
import itertools
import unittest
from collections import Counter
from fractions import Fraction as F
from math import comb
from certify import Design, Record, plan, decide, boundary
from example import EXAMPLE, oracle, clean_prob, worst_clean
from power import honest_power
from verify import check, replay


def paths(m):
    for bits in itertools.product("01", repeat=m):
        yield "".join(bits)


def rejection_counts(m, schedule):
    # Does not use the implementation's first-crossing recursion.
    return Counter(s.count("1") for s in paths(m)
                   if any(s[:n].count("1") <= j for j,n in enumerate(schedule)))


def cap_list(m, base, r, floor, guard, split):
    caps = []
    for h in range(m+1):
        signal = base*r**h
        if split:
            caps.append(F(1) if signal >= 1 else min(guard,floor))
        else:
            caps.append(F(1) if signal+floor >= 1 else min(signal+floor,guard))
    return caps


def audit_prob(m, schedule, h):
    return F(rejection_counts(m, schedule)[h], comb(m,h))


class TestEvidence(unittest.TestCase):
    def test_planning_against_direct_sum(self):
        des = Design()
        for d0,d1 in [(0,0),(18,0),(30,8),(50,20),(80,40),(80,24)]:
            passing = sum(comb(d1,t)*comb(d0-d1,k)
                          for t in range(d1+1) for k in range(d0-d1+1)
                          if des.alpha*des.g**(d1-t+k)*des.r**t >= 1)
            self.assertEqual(honest_power(d0,d1), F(passing,2**d0))

    def test_fair_calibration(self):
        # Enumerate the entire four-type simplex up to 6 units at several targets.
        for target in (F(1,2), F(4,5), F(1)):
            des = Design(target=target)
            g,r = des.g,des.r
            for x,y,z in itertools.product(range(7), repeat=3):
                if x+y+z>6:
                    continue
                potentials = [(1,0)]*x+[(0,1)]*y+[(1,1)]*z
                value = F(0)
                for s in itertools.product(range(2), repeat=len(potentials)):
                    c = sum(u[0] for u,b in zip(potentials,s) if not b)
                    t = sum(u[1] for u,b in zip(potentials,s) if b)
                    value += g**c*r**t
                value /= 2**len(potentials)
                if y+z >= target*(x+z):
                    self.assertLessEqual(value,1)
                    if y==0 and z == target*(x+z):
                        self.assertEqual(value,1)

    def test_sharp_witness(self):
        for t in (F(4,5), F(1,2), F(2,3), F(1)):
            des = Design(target=t)
            for increase in (0, F(1,10**6)):
                g,r = des.g+increase,des.r
                risk = ((1+g)/2)**(t.denominator-t.numerator)*((g+r)/2)**t.numerator
                self.assertEqual(risk>1, bool(increase))

    def test_exhaustive_caps_and_earliest(self):
        cases = [
            (F(3,2), F(1,2), F(0), F(1), False),
            (F(9,2), F(3,4), F(1,10), F(1), False),
            (F(11,4), F(7,10), F(0), F(1,20), False),
            (F(9,5), F(4,5), F(0), F(0), False),
            (F(11,4), F(7,10), F(1,8), F(1), True),
            (F(9,10), F(3,5), F(1,10), F(1), False),
            (F(4,5), F(2,3), F(0), F(1), False),
        ]
        for m in range(11):
            for base,r,floor,guard,split in cases:
                cap = cap_list(m,base,r,floor,guard,split)
                sch = boundary(m,base,r,floor,split,guard)
                def feasible(steps):
                    counts = rejection_counts(m,steps)
                    return all(counts[h] <= cap[h]*comb(m,h) for h in range(m+1))
                self.assertTrue(feasible(sch))
                observed = rejection_counts(m,sch)
                self.assertEqual(replay(m,sch), [F(observed[h],comb(m,h))
                                                 for h in range(m+1)])
                for j,n in enumerate(sch):
                    earliest = max(j, sch[j-1] if j else 0)
                    if n>earliest:
                        self.assertFalse(feasible(sch[:j]+(n-1,)))
                # A decision at the first hit must agree with the set union.
                for s in paths(m):
                    eligible = [n for j,n in enumerate(sch) if s[:n].count("1")<=j]
                    status,used,_ = decide(m,sch,s)
                    self.assertEqual(bool(eligible),status=="passes research test")
                    if eligible:
                        self.assertEqual(used,min(eligible))
                self.assertEqual(bool(sch),cap[0]==1)
                if sch and sch != (0,):
                    self.assertEqual(len(sch),cap.count(1))

    def test_every_small_joint_game(self):
        # A high alpha and a larger tilt make tiny exhaustive examples nontrivial.
        # For each potential schedule and assignment, give an adversary its best
        # partial report, then integrate over all assignments and audit orders.
        design = Design(target=F(1,2),tilt=F(6,5),alpha=F(3,5),guard=F(1,4))
        cache = {}
        seen = F(0)
        for x,y,z in itertools.product(range(8), repeat=3):
            if x+y+z > 7 or 2*(y+z) < x+z:
                continue
            potential = [(1,0)]*x+[(0,1)]*y+[(1,1)]*z+[(0,0)]*(7-x-y-z)
            total = F(0)
            for bits in itertools.product(range(2), repeat=7):
                nt = sum(bits)
                c = sum(u[0] for u,b in zip(potential,bits) if not b)
                t = sum(u[1] for u,b in zip(potential,bits) if b)
                key = (nt,c,t)
                if key not in cache:
                    worst = F(0)
                    for cc in range(c+1):
                        for tt in range(t+1):
                            rec = Record(7-nt,nt,cc,tt)
                            sch = plan(rec,design)
                            pr = audit_prob(rec.M,sch,t-tt)
                            if design.alpha*design.g**c*design.r**t < 1:
                                self.assertLessEqual(pr,design.guard)
                            worst = max(worst,pr)
                    cache[key] = worst
                total += cache[key]
            self.assertLessEqual(total/128,design.alpha)
            seen = max(seen,total/128)
        self.assertGreater(seen,0)

    def test_oracle_and_example(self):
        self.assertEqual(plan(EXAMPLE),(170,370,457,481,488,489,490))
        self.assertEqual(plan(EXAMPLE,Design(guard=F(0)))[0],484)
        self.assertEqual(oracle(),[466,383,315,269,240,228,250])
        self.assertGreater(clean_prob(490,7,169),F(1,20))
        self.assertLessEqual(clean_prob(490,7,170),F(1,20))
        self.assertGreater(worst_clean(92)[0],1)
        self.assertLessEqual(worst_clean(93)[0],1)
        self.assertEqual(decide(490,plan(EXAMPLE),"0"*169)[0],"continue audit")
        self.assertEqual(decide(490,plan(EXAMPLE),"0"*170)[0],"passes research test")
        self.assertEqual(decide(490,plan(EXAMPLE),"1"*7)[0],"insufficient evidence")

    def test_reporting_guard(self):
        # Same 17 treated defects, seven omitted from the initial report.
        full = Record(500,500,40,17)
        unguarded = Design(guard=F(1))
        self.assertEqual(plan(full),())
        self.assertEqual(plan(full,unguarded),())
        guarded = check(EXAMPLE, Design(), plan(EXAMPLE))
        pure = check(EXAMPLE, unguarded, plan(EXAMPLE,unguarded))
        self.assertTrue(F(4999,100000) < guarded[7] <= F(1,20))
        self.assertTrue(F(7147,10000) < pure[7] < F(7148,10000))
        with self.assertRaises(ValueError):
            check(EXAMPLE, Design(), (169,))

    def test_validation(self):
        for bad in ((1,4,2,1),(4,1,2,2),(-1,2,0,0),(0,0,0,0),(1.5,1,1,1)):
            with self.assertRaises(ValueError):
                Record(*bad)
        for bad in (dict(guard=F(2)),dict(tilt=F(4)),dict(target=0.8),dict(reserve=F(1))):
            with self.assertRaises(ValueError):
                Design(**bad)
        for s in ["2","0111","0 1"]:
            with self.assertRaises(ValueError):
                decide(3,(2,),s)


if __name__ == "__main__":
    unittest.main(verbosity=2)
