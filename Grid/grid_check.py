"""Direct finite grid check. Python 3 with NumPy, no project imports or witness files."""
from itertools import combinations_with_replacement
from math import gcd
import numpy as np

def words(n, w=(0,)):
    if len(w)==n:
        if max(w)==2:
            yield w
        return
    for z in range(min(2,1+max(w))+1):
        yield from words(n,w+(z,))

def check(n):
    w=np.array(list(words(n)),dtype=np.int32)
    assert len(w)==(3**n-3*2**n+3)//6
    m=(w[:,None,:]==np.arange(3)[None,:,None]).astype(np.int32)
    pref=m.cumsum(axis=2)
    orig=np.flatnonzero(np.logical_and.reduce([(pref[:,a]<pref[:,b]).any(axis=1)
                                               for a,b in [(0,1),(0,2),(1,2)]]))
    p=np.repeat(orig,len(w))
    q=np.tile(np.arange(len(w)),len(orig))
    different=p!=q
    p,q=p[different],q[different]
    print('n',n,'partitions',len(w),'originals',len(orig),'pairs',len(p),flush=True)
    if len(p)==0: return
    # Group by maximum item. Skip scalar multiples, which preserve comparisons.
    for k in range(1,41):
        example=(w[p[0]].tolist(),w[q[0]].tolist())
        for tail in combinations_with_replacement(range(1,k+1),n-1):
            x=(k,)+tail[::-1]
            if gcd(*x)>1: continue
            if len(p)>len(w):
                j=np.ptp(m@x,axis=1)
                keep=j[q]<=j[p]
            else:
                keep=np.ptp(m[q]@x,axis=1)<=np.ptp(m[p]@x,axis=1)
            if not keep.all():
                p,q=p[keep],q[keep]
            if not len(p):
                print('least sufficient maximum',k,'survivor at',k-1,example,flush=True)
                return
        print(' maximum',k,'remaining',len(p),flush=True)
    raise RuntimeError('inconclusive')

if __name__=='__main__':
    for n in range(4,11): check(n)
