"""Minimum cap for honest credit with the proposed stronger guard.
Exploratory 80-to-40 planning population. See review/model-referee.md.
"""
import csv, io, sys
from itertools import accumulate
from math import isqrt
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[0]/"review"))
from guard_ceiling import cutoff, bounds, population


def min_cap(c,t,L):
    j=min(L,cutoff(c))
    if t>j:
        return 401
    d=L-j
    # Largest hidden tail r with r(r-1) <= d(d-1)/1000.
    tail=(1+isqrt(1+4*(d*(d-1)//1000)))//2
    at_j=max((19*d+19)//20,d-tail)
    return at_j if t==j else min(at_j,(19*(d+1)+19)//20)


def main():
    hist=[0]*401
    for c,t,L,w in population():
        k=min_cap(c,t,L)
        assert k<=400 and t<=bounds(c,L,k)[1]
        if k:
            assert t>bounds(c,L,k-1)[1]
        hist[k]+=w
    rows=list(csv.DictReader((HERE.parent/"figures"/"capacity.csv").open()))
    assert len(rows)==401
    buf=io.StringIO()
    wr=csv.writer(buf,lineterminator="\n")
    wr.writerow(["cap","denominator","v2_count","strong_count","v2","strong"])
    for k,(row,mass) in enumerate(zip(rows,accumulate(hist))):
        n,v=int(row["denominator"]),int(row["accepted2"])
        assert int(row["cap"])==k and 0<=mass<=v<=n
        wr.writerow((k,n,v,mass,v/n,mass/n))
        if k in (127,150,160,170,180,190,200,400):
            print(k,f"{v/n:.8%}",f"{mass/n:.8%}")
    assert mass==v
    dest=HERE/"frontier.csv"
    if "--check" in sys.argv:
        assert dest.read_text()==buf.getvalue()
    else:
        dest.write_text(buf.getvalue(),encoding="utf8",newline="\n")


if __name__=="__main__":
    main()
