"""Independent regressions for the finite-cohort rule. Run with unittest discover."""
from fractions import Fraction
from itertools import product
from math import comb
import unittest
from unittest.mock import patch

from certify import Record, decide
import exact


class ExactRuleTests(unittest.TestCase):
    def setUp(self):
        self.r = Record(200, 200, 40, 10)

    def test_grid_and_witness(self):
        r = exact.calibrate()
        self.assertTrue(r.valid)
        self.assertEqual((r.tested,r.witness),(6974088,(70,0,280)))
        w = exact.direct(*r.witness)
        self.assertEqual(w << 50, r.maximum)
        self.assertEqual(r.scale, 1000 << 400)
        self.assertLess(20*r.maximum,r.scale)

    def test_small_grids_by_direct_count(self):
        for n in (0,1,5,10,13,18):
            values = []
            for x in range(n+1):
                for y in range(n+1-x):
                    for z in range(n+1-x-y):
                        if 5*(y+z) >= 4*(x+z):
                            values.append(exact.direct(x,y,z) << (n-x-y-z))
            r = exact.calibrate(n)
            self.assertEqual((r.tested,r.maximum),(len(values),max(values)))
            for k,(v,triple) in enumerate(r.by_size):
                self.assertEqual(sum(triple), k)
                self.assertEqual(exact.direct(*triple),v)

    def test_lean_constants(self):
        self.assertEqual(exact.direct(40,0,40,lambda c,t:int(exact.wins(c,t))),
                         649327340446148788670608)
        self.assertEqual(exact.direct(16,0,64),57053062776992120971094872)
        self.assertEqual(exact.direct(0,0,80),7055996535693821135974036)
        self.assertEqual(exact.dominates(),28448)

    def test_thresholds_and_rejection(self):
        s = exact.plan(self.r)
        self.assertEqual(s,(81,123,152,168,176,182,185,186,187,188,190))
        rates = exact.validate(self.r,s)
        self.assertEqual(rates[:11],[1]*11)
        self.assertLessEqual(rates[11],Fraction(1,20))
        self.assertLessEqual(max(rates[12:]),Fraction(1,1000))
        for bad in [(80,), (81,122), (81,79), (191,)]:
            with self.assertRaises(ValueError):
                exact.validate(self.r,bad)

    def test_prefixes_and_capacity(self):
        self.assertEqual(exact.evaluate(self.r,"",80)[1:],
                         ("capacity insufficient, skip audit and withhold credit",0,0))
        self.assertEqual(exact.evaluate(self.r,"1"+"0"*99,100)[1],"capacity exhausted, no credit")
        self.assertEqual(exact.evaluate(self.r,"0"*81,81)[1],"passes research test")
        self.assertEqual(exact.evaluate(self.r,"1"+"0"*80,100)[1],"continue audit")
        self.assertEqual(exact.evaluate(self.r,"1"+"0"*122,123)[1],"passes research test")
        self.assertEqual(exact.evaluate(self.r,"1"*11,11)[1:],
                         ("capacity insufficient, skip audit and withhold credit",0,0))
        self.assertEqual(exact.evaluate(self.r,"1"*11,120)[1:],("insufficient evidence",11,11))
        for bits,k in [("00",1),("x",1),("",-1)]:
            with self.assertRaises(ValueError):
                exact.evaluate(self.r,bits,k)

    def test_fail_closed(self):
        for n in (401,-1,4.5,False):
            with self.assertRaises(ValueError):
                exact.calibrate(n)
        for r in (Record(201,200,40,10), Record(100,0,40,0)):
            with self.assertRaises(ValueError):
                exact.evaluate(r,"")
        with patch.object(exact,"calibrate",return_value=exact.Report(400,0,51,1000,())):
            with self.assertRaises(ArithmeticError):
                exact.plan(self.r)

    def test_all_short_paths(self):
        for m,c,t in product(range(8),range(18),range(4)):
            if m+t == 0:
                continue
            r = Record(17,m+t,c,t)
            s = exact.propose(r)
            rates = exact.validate(r,s)
            actual = [0]*(m+1)
            for bits in product("01",repeat=m):
                status,_,_ = decide(m,s,"".join(bits))
                self.assertNotEqual(status,"continue audit")
                actual[bits.count("1")] += status == "passes research test"
            self.assertEqual(rates,[Fraction(a,comb(m,h)) for h,a in enumerate(actual)])
            self.assertEqual(rates[0],int(exact.wins(c,t)))


if __name__=="__main__":
    unittest.main()
