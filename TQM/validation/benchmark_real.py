"""Two fixed benchmark tasks. Archived labels, new assignments, simulated omissions.
Run python -B TQM/validation/benchmark_real.py --check from the project root.
This primary calculation uses NumPy and SciPy. replicate.py uses separate integer code.
"""
import argparse, csv, hashlib, io, json, sys, zipfile
from functools import cache
from itertools import accumulate
from math import comb
from pathlib import Path
from fractions import Fraction
import numpy as np
from scipy.spatial.distance import cdist
HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
import exact
from certify import Record, Design
from verify import replay

HASH = {"steel":"cb8eb9859198b63f053e443513036b401746fa517ef58bd17c846c6741c93919",
        "digits":"0d7b054fea010270e9b3f06411c654c5e59547732ad626381980baffe0a23fb0"}
N = 400


def predict(task, folder):
    src = folder / f"uci-{task}.zip"
    assert hashlib.sha256(src.read_bytes()).hexdigest()==HASH[task]
    with zipfile.ZipFile(src) as z:
        if task=="steel":
            allrows = np.loadtxt(io.BytesIO(z.read("Faults.NNA")))
            assert allrows.shape==(1941,34)
            lab = allrows[:,27:]
            assert np.isin(lab,[0,1]).all() and (lab.sum(axis=1)==1).all()
            pool = np.column_stack((allrows[:,:27],lab.argmax(axis=1)))
        else:
            train,pool = [np.loadtxt(io.BytesIO(z.read("optdigits."+ext)),delimiter=",")
                          for ext in ("tra","tes")]
            assert train.shape==(3823,65) and pool.shape==(1797,65)
    ids=sorted(range(len(pool)),key=lambda i:hashlib.sha256(f"{task}/{i+1}".encode()).digest())[:N]
    test=pool[ids]
    if task=="steel":
        train=np.delete(pool,ids,axis=0)
    X,Q=train[:,:-1].copy(),test[:,:-1].copy()
    A,Y=train[:,-1].astype(int),test[:,-1].astype(int)
    assert np.isfinite(np.vstack((train,test))).all()
    assert set(A)==set(Y)==set(range(7 if task=="steel" else 10))
    dup=len(X)+len(Q)-len(np.unique(np.vstack((X,Q)),axis=0))
    if task=="steel":
        mean,sd=X.mean(axis=0),X.std(axis=0)
        sd[sd==0]=1
        X,Q=(X-mean)/sd,(Q-mean)/sd
    centers=np.array([X[A==i].mean(axis=0) for i in range(A.max()+1)])
    control=cdist(Q,centers,"sqeuclidean").argmin(axis=1)
    dist=cdist(Q,X,"sqeuclidean")
    near=np.argsort(dist,axis=1,kind="stable")
    cutoff_ties=sum(dist[i,r[4]]==dist[i,r[5]] for i,r in enumerate(near))
    votes=np.array([np.bincount(A[r[:5]],minlength=len(centers)) for r in near])
    vote_ties=((votes==votes.max(axis=1)[:,None]).sum(axis=1)>1).sum()
    treatment=votes.argmax(axis=1)
    rows=[(i+1,int(y),int(a),int(b)) for i,y,a,b in zip(ids,Y,control,treatment)]
    digest=hashlib.sha256("".join("%d,%d,%d,%d\n"%row for row in rows).encode()).hexdigest()
    print(task, "train",len(X),"duplicate vectors",dup,"distance/vote ties",cutoff_ties,vote_ties,digest)
    return rows


@cache
def possible(m,j):
    # A clean path can reach a v2 threshold by K=127 exactly when its
    # tail fits the allowance at both downward steps of the budget.
    return j>=0 and all(den*comb(max(0,m-127),h)<=comb(m,h)
                        for h,den in ((j+1,20),(j+2,1000)) if h<=m)


@cache
def last_m(j):
    # For fixed h, P(all h after check K) increases with m.
    return max((m for m in range(401) if possible(m,j)),default=-1)


def exact_probabilities(x,y,z):
    """Raw integer counts over all 2**400 assignments including empty arms."""
    d=Design()
    g=[d.alpha*d.g**c for c in range(x+z+1)]
    r=[d.r**t for t in range(y+z+1)]
    neutral=N-x-y-z
    cum=list(accumulate(comb(neutral,n) for n in range(neutral+1)))
    old=new=capped=allowed=0
    cut=[exact.cutoff(c) for c in range(x+z+1)]
    @cache
    def oldpass(c,t):
        return g[c]*r[t]>=1
    for i in range(x+1):
        for k in range(z+1):
            c=i+k
            weight=comb(x,i)*comb(z,k)
            for j in range(y+1):
                t=z-k+j
                w=weight*comb(y,j)
                old+=w*oldpass(c,t)
                allowed+=w*exact.pay(c,t)
                if exact.wins(c,t):
                    new+=w
                    # Treated passes are x-i beneficiaries plus treated neutrals.
                    last=min(neutral,last_m(cut[c]-t)-(x-i))
                    if last>=0:
                        capped+=w*cum[last]
    assert capped<=new<<neutral and old<=new
    if 5*(y+z)>=4*(x+z):
        assert 20*allowed <= 1000 << (x+y+z)
    return (old<<neutral,new<<neutral,capped,allowed<<neutral)


def audit(task,case,truth,settings,log,limit):
    A,L=[list(map(int,f"{int(settings[key],16):0400b}")) for key in ("assignment","logging")]
    order=settings["permutation"]
    assert sorted(order)==list(range(N)) and 0<sum(A)<N
    c=sum(a for i,(a,b) in enumerate(truth) if not A[i])
    T=sum(b for i,(a,b) in enumerate(truth) if A[i])
    charged={i for i,(a,b) in enumerate(truth) if A[i] and b and (log=="full" or L[i])}
    manifest=[i for i in order if A[i] and i not in charged]
    stream="".join(str(int(truth[i][1])) for i in manifest)
    h=stream.count("1")
    assert len(charged)+h==T
    rec=Record(N-sum(A),sum(A),c,len(charged))
    k=rec.M if limit=="all" else int(limit)
    steps,status,n,missed=exact.evaluate(rec,stream[:k],k)
    rates=replay(rec.M,[t for t in steps if t<=k])
    p=rates[h]
    assert 1000*p<=exact.pay(c,T)
    if not exact.wins(c,T):
        assert 20*p<=1
    assert (status=="passes research test")==any(t<=k and stream[:t].count("1")<=j
                                               for j,t in enumerate(steps))
    return (task,case,log,limit,sum(A),c,T,len(charged),rec.M,h,int(exact.wins(c,T)),
            " ".join(map(str,steps)),status,n,missed,p.numerator,p.denominator,float(p))


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--check",action="store_true")
    ap.add_argument("--data",type=Path,default=HERE.parents[1]/"output"/"tqm")
    args=ap.parse_args()
    assert __debug__, "Run verification without -O"
    assert exact.calibrate().valid
    draws=json.loads((HERE/"draws.json").read_text())
    predictions=[("task","source_row","reference","centroid","five_nn")]
    power=[("task","case","x","y","z","neutral","D0","D1","reduction","denominator",
            "v1_pass_count","v2_pass_count","v2_cap127_pass_count","allowance_sum_per_thousand")]
    logs=[("task","case","report","cap","treated","control_errors","treated_errors","charged",
           "M","hidden","true_screen","thresholds","decision","checks","misses_seen",
           "pass_numerator","pass_denominator","conditional_probability")]
    for task in ("steel","digits"):
        rows=predict(task,args.data)
        predictions.extend((task,*row) for row in rows)
        for case in ("change","no_change"):
            truth=[(a!=y,(b if case=="change" else a)!=y) for _,y,a,b in rows]
            x,y,z,u=[truth.count(v) for v in ((1,0),(0,1),(1,1),(0,0))]
            a,b,cap,v=exact_probabilities(x,y,z)
            print(task,case,x,y,z,u,"old/new/capped",a/2**N,b/2**N,cap/2**N)
            power.append((task,case,x,y,z,u,x+z,y+z,(x-y)/(x+z),2**N,a,b,cap,v))
            for log in ("full","stress"):
                for k in (127,"all"):
                    logs.append(audit(task,case,truth,draws[task],log,k))
    for name,table in zip(("predictions","power","audits"),(predictions,power,logs)):
        stream=io.StringIO()
        csv.writer(stream,lineterminator="\n").writerows(table)
        dst=HERE/(name+".csv")
        if args.check:
            assert dst.read_text()==stream.getvalue(),name
        else:
            dst.write_text(stream.getvalue(),encoding="utf-8",newline="\n")
    print("PASS",len(predictions)-1,"paired predictions,",len(logs)-1,"audits")


if __name__=="__main__":
    main()
