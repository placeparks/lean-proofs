"""Replay Lean's positive witness rows without running Lean or the discovery search.
Run from the project root with Python 3.10+ and NumPy, assertions enabled.
"""
from pathlib import Path
from ast import literal_eval
import re
import numpy as np

def words(n, w=(0,)):
    if len(w)==n:
        if max(w)==2:
            yield w
        return
    for letter in range(min(2,max(w)+1)+1):
        yield from words(n,w+(letter,))

def check(n, source):
    raw=re.search(r'def tests%d .*?:= (\[.*?\])\s*\n(?=\s*(?:def|theorem|--|/|$))'%n,source,re.S)
    rows=literal_eval(raw.group(1))
    w=np.array(list(words(n)))
    assert len(w)==(3**n-3*2**n+3)//6
    mask=(w[:,None,:]==np.arange(3)[None,:,None]).astype(np.int32)
    c=mask.cumsum(axis=2)
    eligible=np.flatnonzero(np.logical_and.reduce([(c[:,i]<c[:,j]).any(axis=1)
                                                 for i,j in [(0,1),(0,2),(1,2)]]))
    tests=np.array(rows,dtype=np.int64).reshape(-1,n+1)
    assert np.all(tests[:,0]==0)
    x=tests[:,1:]
    assert np.all((x>0)&(x<1000)) and np.all(np.diff(x,axis=1)<=0)
    ranges=np.ptp(mask@x.T,axis=1)
    left=0
    for p in eligible:
        live=np.arange(len(w))
        for r in range(len(x)):
            live=live[ranges[live,r]<=ranges[p,r]]
            if len(live)==1: break
        assert p in live
        left+=len(live)-1
    print(n,len(w),len(eligible),len(eligible)*(len(w)-1),len(rows),left,flush=True)
    assert left==0

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Enable Python assertions')
    print('n words eligible pairs rows survivors')
    for n in range(4,11):
        check(n,Path('ThreeWay.lean').read_text(encoding='utf8'))
