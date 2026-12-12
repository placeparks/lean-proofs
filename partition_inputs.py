"""Independent lower bound by explicit test inputs. No convex geometry needed."""
from itertools import product, combinations_with_replacement

def partitions(n):
    for tail in product('012',repeat=n-1):
        if '1' in tail and '2' in tail and tail.index('1')<tail.index('2'):
            word='0'+''.join(tail)
            yield tuple(tuple(word[:k].count(i) for i in '012') for k in range(1,n+1))

def non_ann(p):
    return all(any(row[i]<row[j] for row in p) for i,j in [(0,1),(0,2),(1,2)])

def check(n):
    parts=list(partitions(n))
    candidates={i:(1<<len(parts))-1-(1<<i) for i,p in enumerate(parts) if non_ann(p)}
    print(n,len(parts),len(candidates),flush=True)
    for size in range(1,10):
        tests=combinations_with_replacement(range(n),size)
        if size>=3:
            pairs=[]
            for i,bits in candidates.items():
                while bits:
                    bit=bits & -bits
                    pairs.append((i,bit.bit_length()-1))
                    bits-=bit
            def score(i):
                x=y=z=0
                for k in ks:
                    a,b,c=parts[i][k]
                    x+=a;y+=b;z+=c
                return max(x,y,z)-min(x,y,z)
            for ks in tests:
                if not pairs:return
                scores={i:score(i) for i in {v for pair in pairs for v in pair}}
                pairs=[(i,j) for i,j in pairs if scores[j]<=scores[i]]
            candidates={}
            for i,j in pairs:
                candidates[i]=candidates.get(i,0)|(1<<j)
            print('size',size,'remaining',len(pairs),flush=True)
            continue
        for ks in tests:
            if not candidates:return
            masks={}
            scores=[]
            for j,q in enumerate(parts):
                x=y=z=0
                for k in ks:
                    a,b,c=q[k]
                    x+=a;y+=b;z+=c
                score=max(x,y,z)-min(x,y,z)
                scores.append(score)
                masks[score]=masks.get(score,0)|(1<<j)
            bad=0
            for score in sorted(masks,reverse=True):
                bad,masks[score]=bad|masks[score],bad
            candidates={i:v for i,m in candidates.items() if (v:=m & ~masks[scores[i]])}
        print('size',size,'remaining',sum(v.bit_count() for v in candidates.values()),flush=True)
    assert not candidates

def witness():
    p,q = ('00122222121','01201210212')
    for k in range(1,12):
        a,b,c = (p[:k].count(i) for i in '012')
        x,y,z = (q[:k].count(i) for i in '012')
        assert y>=z and x-z<=a-b and 2*(y-x)<=a+c-2*b
        assert 2*(y-z)<=a+c-2*b
    assert non_ann([tuple(p[:k].count(i) for i in '012') for k in range(1,12)])

if __name__=='__main__':
    witness()
    for n in range(4,11):
        check(n)
        print('Excluded all pairs at',n)
