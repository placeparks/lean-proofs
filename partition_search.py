"""Exact search for minimum non-ANN dominated three-way partition."""
from functools import cache
from math import gcd

# Vertices (x/z,y/z), cyclically ordered
hexagon = ((1,0,1),(0,1,1),(-1,1,1),(-1,0,1),(0,-1,1),(1,-1,1))

@cache
def clip(poly, a, b, c):
    """Intersect with ax+by >= c, including point and segment results."""
    out = []
    p = poly[-1]
    u = a*p[0]+b*p[1]-c*p[2]
    for q in poly:
        v = a*q[0]+b*q[1]-c*q[2]
        if u*v < 0:
            r = tuple(abs(v)*i+abs(u)*j for i,j in zip(p,q))
            g = gcd(*r)
            out.append(tuple(i//g for i in r))
        if v >= 0:
            out.append(q)
        p,u = q,v
    return tuple(sorted(set(out))) if len(out)<=3 else tuple(out)

def step(counts, i):
    a,b,c = counts
    return a+(i==0), b+(i==1), c+(i==2)

def mask_after(mask, counts):
    a,b,c = counts
    return mask | (a<b) | ((a<c)<<1) | ((b<c)<<2)

@cache
def possible(counts, mask, left):
    if mask==7:
        return True
    if not left:
        return False
    for i in (1,2):
        new = step(counts,i)
        if possible(new,mask_after(mask,new),left-1):
            return True
    return False

def search(limit):
    zero = (0,0,0)
    states = {(zero,zero,0,False,(hexagon,)*6): ('','')}
    for n in range(1,limit+1):
        new = {}
        for (p,q,m,diff,polys),(s,t) in states.items():
            for i in range(min(3,1+sum(x>0 for x in p))):
                r = step(p,i)
                h = mask_after(m,r)
                if not possible(r,h,limit-n):
                    continue
                a,b = r[0]-r[2],r[1]-r[2]
                for j in range(min(3,1+sum(x>0 for x in q))):
                    w = step(q,j)
                    x,y,z = w
                    cuts = []
                    for poly,c in zip(polys,(x-y,y-z,x-z,y-x,z-y,z-x)):
                        cut = clip(poly,a,b,c)
                        if not cut:
                            break
                        cuts.append(cut)
                    else:
                        pair = s+str(i),t+str(j)
                        different = diff or i!=j
                        if h==7 and different and z:
                            return pair
                        new[(r,w,h,different,tuple(cuts))] = pair
        states = new
        print(n,len(states),flush=True)
    return None

if __name__ == '__main__':
    print(search(11))
