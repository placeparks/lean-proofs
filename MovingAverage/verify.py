"""Check the numerical statements of the control-chart note with rational arithmetic.
Use Python 3.10+ without -O. No dependencies, external files or network.
This checks examples. The proofs for arbitrary k and distributions are in the note.
"""
from fractions import Fraction as F
from itertools import product

ONE = F(1)

def brute(w, alphabet, threshold, n):
    """Survival probability by enumerating every word. Weights are oldest first."""
    length = len(w) + n - 1
    def ok(x):
        return all(sum(a*b for a, b in zip(w, x[i:])) <= threshold
                   for i in range(n))
    count = sum(ok(x) for x in product(alphabet, repeat=length))
    return F(count, len(alphabet)**length)

def formulas(m, r, s):
    """B is the conjectured upper bound, U is the classical one."""
    assert m >= 2 and 0 < r < 1 and 0 < s <= 1
    u = r**m
    alpha = (1-r)*u
    def p(n):
        assert 0 <= n <= m+2
        if not n:
            return ONE
        return s**(m+n) * (1-u-(n-1)*alpha+(alpha*u if n == m+2 else 0))
    U = p(m)/(p(m)-p(m+1))
    B = sum(p(j) for j in range(m)) + p(m)*U
    geom = m-1 if s == 1 else (1-s**(m-1))/(1-s)
    G = (1-u*s-alpha*s**2*geom)/(1-s+alpha*s**(m+1))
    mean = 1+s**m*(G-1)
    if s == 1:
        q = 1-r
        assert mean == U == (1-u)/alpha-(m-1)
        assert mean-B == (r-u*(1+(m-1)*q+m*(m-1)//2*q**2))/q
    assert p(m+2)*p(m) > p(m+1)**2
    assert B < mean <= U
    return B, mean, U, p

def suffix_mean(m, r, s):
    """Alternative first-step calculation. L is a large reading with chance 1-s.
    If the m readings before the first test include L, that first test fails.
    Otherwise track the trailing ones among the newest m-1 readings.
    After a pass, the next reading either signals, resets the suffix to length
    zero, or increases its length by one. A suffix of m terminates the process.
    """
    b, a = s*r, s*(1-r)
    K = (1-b**m)/(1-b)
    f0 = K/(1-a*K)
    f = [F(0)]*(m+1)
    for j in range(m-1, -1, -1):
        f[j] = 1+a*f0+b*f[j+1]
    assert f[0] == f0
    initial = [(1-r)*r**j for j in range(m-1)] + [r**(m-1)]
    assert sum(initial) == 1
    return 1-s**m + s**m*sum(v*t for v,t in zip(initial, f))

def tail_certificate(m, r, s, target):
    """Use the run of ones recurrence for a finite lower bound on the mean."""
    b = [ONE, 1-r**m]
    total = ONE
    n = 1
    while n <= 5000:
        total += s**(m+n)*b[n]
        if total > target:
            return n, total
        b.append(b[n]-(1-r)*r**m*b[max(0,n-m)])
        n += 1
    raise ValueError('No certificate within the chosen cutoff')

def main():
    if not __debug__:
        raise RuntimeError('Use Python without -O')
    for k,m in [(2,1),(3,2)]:
        p = [ONE]+[brute([1,1] if k==2 else [1,2,2],(0,1),1 if k==2 else 3,n)
                   for n in range(1,5)]
        assert p[1:] == [F(3,4),F(5,8),F(1,2),F(13,32)]
        B = sum(p[:m]) + p[m]**2/(p[m]-p[m+1])
        assert B == (F(11,2) if k==2 else F(39,8))
        print('Fair binary, k =', k, 'B =', B, 'p1,...,p4 =', *(str(v) for v in p[1:]))
    assert formulas(2,F(1,2),ONE)[1] == 5
    B,mu,U,p = formulas(2,F(1,2),F(2,3))
    assert (mu,B,mu-B) == (F(67,45),F(281,189),F(2,945))
    for n in range(1,5):
        assert p(n) == brute([1,2,2],(0,1,4),F(7,2),n)
    print('Uniform 0,1,4, k = 3. Exact mean',mu,'proposed bound',B)
    for m in (2,3,4):
        for s,alphabet in ((ONE,(0,1)),(F(2,3),(0,1,2*m))):
            *_,p = formulas(m,F(1,2),s)
            for n in range(1, min(5, m+3)):
                assert p(n)==brute([1]+[2]*m,alphabet,2*m-F(1,2),n)
    for m in range(2,13):
        for r,s in product((F(1,5),F(1,2),F(9,10)),(ONE,F(2,3),F(999,1000))):
            B,mu,U,p = formulas(m,r,s)
            assert mu == suffix_mean(m,r,s)
    print('99 exact parameter comparisons passed.')
    print('k      s          proposed      mean       upper      shortfall %')
    for m in [2,5,10,20,50,100,200,500]:
        r = F(m-1,m)
        for s in ((ONE,F(9999,10000)) if m==100 else (ONE,)):
            B,mu,U,p = formulas(m,r,s)
            assert mu == suffix_mean(m,r,s)
            print(f'{m+1:<6} {float(s):.4f} {float(B):12.5f} {float(mu):11.5f} {float(U):11.5f} {float(100*(mu-B)/mu):11.5f}')
            if m == 100 and s < 1:
                assert B < 70 < mu < U
                n,lower = tail_certificate(m,r,s,70)
                print('  Truncation through p_%d already exceeds 70: %.6f' % (n,float(lower)))
                # A continuous, strictly ordered example for the same run rule.
                w = [ONE] + [2+F(j,10000) for j in range(1,m+1)]
                W = sum(w)
                c = W-F(3,2)
                assert W-w[1]+W*F(1,1000) < c < W-w[0] and 202*w[0] > c
    print('All checks passed.')

if __name__ == '__main__':
    main()
