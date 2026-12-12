from partition_search import possible,step,mask_after,cache

def values(p):
    x,y,z=p
    return x-y,y-z,x-z,y-x,z-y,z-x

@cache
def cuts(a,b):
    return tuple(sum(1<<i for i,v in enumerate(a) if v>=u) for u in b)

def search(limit):
    zero=(0,0,0)
    states={(zero,zero,0,False,(63,)*6):('','')}
    for n in range(1,limit+1):
        new={}
        for (p,q,m,diff,polys),(s,t) in states.items():
            for i in range(min(3,1+sum(x>0 for x in p))):
                r=step(p,i)
                h=mask_after(m,r)
                if not possible(r,h,limit-n):continue
                for j in range(min(3,1+sum(x>0 for x in q))):
                    w=step(q,j)
                    f=tuple(a&b for a,b in zip(polys,cuts(values(r),values(w))))
                    if not all(f):continue
                    pair=s+str(i),t+str(j)
                    different=diff or i!=j
                    if h==7 and different and w[2]:return pair,f
                    new[(r,w,h,different,f)]=pair
        states=new
        print(n,len(states),flush=True)
if __name__=='__main__':print(search(16))
