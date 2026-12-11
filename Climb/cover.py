"""Exact enclosures for Wren's A and A* on the 3-adic units. Requires NumPy."""
from fractions import Fraction

import numpy as np

SCALE = 1 << 24
INF = 1000


def extend(h, times, best):
    """One more odd inverse. Entries of h are upward rounded in units of 1/SCALE."""
    m = len(h)
    q = 3*m
    if q > 3**14:
        raise ValueError("only certified up to depth 14")
    cost = np.full(q, INF, dtype=np.int16)
    score = np.full(q, -100, dtype=np.int16)
    out = np.zeros(q, dtype=np.int64)
    # At a root 2 mod 3, choose O at once or double twice, then reconsider.
    # After 16 rounds, the first allowed gap we omit has length 33.
    for lo in range(0, m, 250_000):
        hi = min(m, lo+250_000)
        x = 3*np.arange(lo, hi, dtype=np.int64)+2
        cur = np.zeros_like(x)
        t = np.full_like(x, INF, dtype=np.int16)
        for i in range(16):
            y = ((2*x-1)//3) % m
            t = np.minimum(t, times[y] + (2*i+1))
            cur += (9*h[y] + (1 << (4*i+2)) - 1) // (1 << (4*i+2))
            x = 4*x % q
        # Sum of exact weights for gaps >=33 <= 3^j / 16^16, j <= 14.
        out[3*lo+2:3*hi+2:3] = cur+1
        cost[3*lo+2:3*hi+2:3] = t
    for lo in range(0, m, 250_000):
        hi = min(m, lo+250_000)
        x = (2*(3*np.arange(lo,hi,dtype=np.int64)+1)) % q
        out[3*lo+1:3*hi+1:3] = (out[x]+3)//4
        cost[3*lo+1:3*hi+1:3] = cost[x]+1
    for i in range(3):
        score[i*m:(i+1)*m] = np.maximum(best, (q.bit_length()-1)-cost[i*m:(i+1)*m])
    return out, cost, score


def branches(limit):
    # Negative fixed-point inverse tree, omitting the initial fixed loops.
    yield 0, 1
    todo = [(1,0)]
    while todo:
        b, used = todo.pop()
        for e in range(2 if b==1 else 0, limit-used+1):
            v = 2*(2**e)*b + 1
            if v % 3 == 0:
                yield used+e, v//3
                todo.append((v//3, used+e))


def bound(h, best, limit):
    q = len(h)
    survivors = risk = 0
    # Residue 2 mod 3 is paid immediately.
    tree = list(branches(limit))
    for lo in range(1,q,3*200000):
        x = np.arange(lo,min(q,lo+3*200000),3,dtype=np.int64)
        x = x[best[x]<0]
        loss = np.zeros_like(x)
        for e,b in tree:
            z = (2**e*(x+1)-b) % q
            keep = best[z]<e
            if not keep.all():
                x, loss, z = x[keep], loss[keep], z[keep]
            loss += (h[z]+4**e-1)//4**e
        survivors += len(x)
        risk += int(np.minimum(loss,SCALE).sum())
    total = 2*(q//3)
    return survivors, total, risk


def enclose():
    h = np.array([SCALE], dtype=np.int64)
    times = np.array([0], dtype=np.int16)
    best = np.array([-100], dtype=np.int16)
    for j in range(1,15):
        h,times,best=extend(h,times,best)
        if int(h.max()) > 2*SCALE*3**j:
            raise ArithmeticError("fixed-point bound exceeded")
    tail = Fraction(3, 2) * (
        sum(Fraction(1, 4**e) for e,b in branches(18) if e > 9)
        + Fraction(1, 2**19))
    for label,limit,extra,lo,hi in [
            ("A", 0, Fraction(0), 29442, 29955),
            ("A*", 9, tail, 28318, 29158)]:
        hits, total, risk = bound(h,best,limit)
        upper = Fraction(hits,total)
        lower = upper - Fraction(risk,SCALE*total) - extra
        print(label, "classes", hits, "of", total, "risk numerator", risk,
              "extra tail", extra, "bounds", lower, upper)
        if not Fraction(lo,100000) < lower <= upper < Fraction(hi,100000):
            raise ArithmeticError("claimed bounds failed")


if __name__ == "__main__":
    enclose()
