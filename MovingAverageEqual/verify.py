"""Independent finite checks of the equal-weight extension, Python 3.10+.

Hannan Shoukat, research direction. OpenAI Codex, argument and implementation.
The all-length result is proved in the accompanying note.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, prod


def require(value):
    if not value:
        raise ArithmeticError("Certificate failed")


def counts(m, length):
    """Count valid prefixes from the last nonzero label and its distance.

    Zero state means that the past m labels are all zero. Positive state i
    means the most recent nonzero was ordinary, with i steps of exclusion
    left for a high reading. Negative state -i means that it was high,
    excluding any new nonzero for i steps.
    """
    v = {0: 1}
    out = [1]
    for _ in range(length):
        w = defaultdict(int)
        for i, a in v.items():
            w[i - (i > 0) + (i < 0)] += a
            if i >= 0:
                w[m] += 9*a
            if i == 0:
                w[-m] += 10*a
        v = w
        out.append(sum(w.values()))
    return out


def direct(m, length):
    """Literal sum test on full windows, independent of exclusion rules."""
    k = m+1
    mass = {0: 1, 1: 9, k+1: 10}
    return sum(prod(mass[i] for i in w) for w in product(mass, repeat=length)
               if all(sum(w[j:j+k]) <= k+1 for j in range(length-k+1)))


def check_span(m):
    t = F(1, 10)
    a = 1 + 2*sum(t**i for i in range(m, 2*m))
    d = comb(m, 2)*t**(2*m-2)
    e = t**(2*m) + comb(m+1, 2)*t**(2*m-1)
    total = counts(m, 4*m+15)
    # Each of L positions has 20 faces. Normalizing by (1/2)^L leaves 10^L.
    require(F(total[2*m], 10**(2*m)) == a+d)
    require(F(total[2*m+1], 10**(2*m+1)) == a+e)
    rho = (a+e)/(a+d)
    require(0 < d <= t*t and e/d <= F(31, 100))
    require(F(66, 100)*d < 1-rho)
    v = (1-F(32, 100)*d)/2
    require(v > rho/2 + F(17, 100)*d)
    require(t**(2*m)/(1-t)**4/(1-t**m/(1-t)) < F(16, 1000)*d)
    for length in range(2*m+1, len(total)-1):
        require(total[length+1]*total[2*m] > total[length]*total[2*m+1])
        require(total[length+1] > v*20*total[length])
    check_suffix(m, v)
    return len(total)-2*m-2


def check_suffix(m, v):
    """Backward path counts from all 2m+1 possible exclusion states.

    State -b means the last high label forces b further zeros. In state
    b > 0 only high labels are forbidden for b steps. Each transition
    counts one face for zero, nine for one and ten for the high label.
    """
    q = {i: 1 for i in range(-m, m+1)}
    for _ in range(3*m+2):
        prev = q
        q = {0: prev[0]+9*prev[m]+10*prev[-m]}
        for b in range(1, m+1):
            q[b] = prev[b-1]+9*prev[m]
            q[-b] = prev[1-b]
    require(all(q[i] > v*20*prev[i] for i in q))


def crossover(k):
    """First n where the survival sum through p_n exceeds equation (25).

    The terms before m are identical on both sides. Test the remaining
    terms over the common denominator 20^(2*m+j) at index n=m+j.
    """
    if k < 3:
        raise ValueError("This construction starts at span three.")
    m = k-1
    last = 7*m-6
    total = counts(m, 2*m+last+1)
    a, b = total[2*m:2*m+2]
    gap = 20*a-b
    require(0 < b < 20*a)
    partial = 0
    first = None
    for j in range(last+1):
        x, y = total[2*m+j:2*m+j+2]
        if j:
            require(10**(2*m)*(y*a-x*b) > 370*comb(m, 2)*x*a)
        partial = 20*partial+x
        if first is None and partial*gap > 20**(j+1)*a*a:
            first = m+j
    require(first is not None and first <= 8*k-14)
    return first


def placements(m, length, start=0):
    yield ()
    for i in range(start, length):
        for tail in placements(m, length, i+m+1):
            yield (i,) + tail


def gaps(high, length):
    return tuple(b-a-1 for a, b in zip((-1,)+high, high+(length,)))


def check_injection(m, length):
    seen = set()
    loss = F(0)
    weight = F(0)
    for high in placements(m, length):
        if not high:
            weight += 1
            continue
        g = gaps(high, length)
        caps = (m,) + (2*m,)*(len(high)-1) + (m,)
        z = sum(map(min, g, caps))
        weight += F(1, 10**z)
        for i, (size, cap) in enumerate(zip(g, caps)):
            if size >= cap:
                target = g[:i] + (size+1,) + g[i+1:]
                require(target not in seen and sum(map(min, target, caps)) == z)
                seen.add(target)
                break
        else:
            require(len(high) >= 2 and z == length-len(high))
            loss += F(1, 10**z)
    require(weight == F(counts(m, length)[-1], 10**length))
    require(loss < F(32, 100)*comb(m, 2)*F(1, 10**(2*m-2)))


if __name__ == "__main__":
    for k in range(3, 8):
        expected = counts(k-1, 10)
        for length in range(k, 11):
            require(expected[length] == direct(k-1, length))
    print("30 direct weighted enumerations agree with the state counts.")
    for m in range(2, 10):
        for length in range(2*m+1, 2*m+12):
            check_injection(m, length)
    print("88 placement tests passed, including injectivity and discarded weight.")
    checked = sum(check_span(m) for m in range(2, 102))
    print("100 spans from 3 through 102,", checked, "strict ratio checks passed.")
    print(sum(2*m+1 for m in range(2, 102)), "suffix-state inequalities passed.")
    spans = range(3, 103)
    first = {k: crossover(k) for k in spans}
    require(first[3] == 10)
    print(sum(7*(k-1)-6 for k in spans), "quantitative ratio checks passed.")
    print(len(first), "finite mean witnesses through index 8k-14 passed.")
    for k in (3, 4, 5, 10, 102):
        print("Span", k, "first crossover", first[k], "guaranteed by", 8*k-14)
