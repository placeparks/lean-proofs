"""Post-hoc benchmarks. All checks use the fixed draws' populations only.
Run review/causal_comparator.py separately for the alternative's full calibration.
"""
from functools import cache
from math import comb
from itertools import accumulate
from pathlib import Path
import io, csv, sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[0]/"review"))
from causal_comparator import guarded_score
from guard_ceiling import bounds,cutoff
from benchmark_real import last_m,possible


@cache
def max_t(c):
    return max((t for t in range(c+1) if guarded_score(c,t)),default=-1)


@cache
def max_distance(cap,at_edge):
    # For fixed c,T and arm size L >= T with T <= J(c), clean credit
    # under the stronger rule is monotone as L increases. At the edge,
    # only the first branch J can accept. Otherwise J-1 suffices if K
    # covers 95% of d+1. Compute the largest L-J satisfying either.
    return max(d for d in range(401) if 20*cap>=19*d and
               (1000*comb(max(0,d-cap),2)<=comb(d,2) or
                (not at_edge and 20*cap>=19*(d+1))))


def compare(x,y,z,u):
    # Aggregate neutral assignments without enumerating 2**400 words.
    partial=list(accumulate(comb(u,r) for r in range(u+1)))
    def count(last):
        return partial[min(u,last)] if last>=0 else 0
    ans=[0]*7
    for i in range(x+1):
        for k in range(z+1):
            c=i+k
            f=comb(x,i)*comb(z,k)
            for q in range(y+1):
                t=z-k+q
                w=f*comb(y,q)
                # L = t + (x-i) + neutrals assigned to treatment
                m0=x-i
                j,alt=cutoff(c),max_t(c)
                if alt>=t:
                    ans[0]+=w*2**u
                    ans[1]+=w*count(last_m(alt-t)-m0)
                if t<=j:
                    ans[2]+=w*2**u
                    ans[3]+=w*count(last_m(j-t)-m0)
                    for col,cap in enumerate((127,180,190),4):
                        d=max_distance(cap,t==j)
                        ans[col]+=w*count(j+d-t-m0)
    return ans


def main():
    for cap in (127,180,190):
        for c in range(401):
            j=cutoff(c)
            for L in range(401-c):
                b=bounds(c,L,cap)[1]
                assert b==max((t for t in (min(j,L),min(j,L)-1) if t>=0 and
                               L<=j+max_distance(cap,t==j)),default=-1)
    for j in range(-1,401):
        m0=last_m(j)
        for m in range(401):
            assert possible(m,j)==(m<=m0)
    rows=[("task","case","denominator","guarded_score","guarded_score_127",
           "v2","v2_127","strong_127","strong_180","strong_190")]
    with (HERE/"power.csv").open() as f:
        cases=list(csv.DictReader(f))
    for a in cases+[dict(task="planning",case="change",x=40,y=0,z=40,neutral=320)]:
        vals=compare(*(int(a[k]) for k in ("x","y","z","neutral")))
        if "v2_pass_count" in a:
            assert vals[2:4]==[int(a["v2_pass_count"]),int(a["v2_cap127_pass_count"])]
        assert vals[4]<=vals[3]<=vals[2] and vals[4]<=vals[5]<=vals[6]<=vals[2]
        rows.append((a["task"],a["case"],1<<400,*vals))
        print(a["task"],a["case"],*[f"{n/2**400:.9%}" for n in vals])
    s=io.StringIO()
    csv.writer(s,lineterminator="\n").writerows(rows)
    p=HERE/"sensitivity.csv"
    if "--check" in sys.argv:
        assert p.read_text()==s.getvalue()
    else:
        p.write_text(s.getvalue(),encoding="utf-8",newline="\n")


if __name__=="__main__":
    main()
