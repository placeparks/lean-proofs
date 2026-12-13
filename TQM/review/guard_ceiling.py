"""Independent count for the proposed stronger *capped-decision* guard.

Synthetic, 400 fixed units, 40 prevented, 40 persistent, 320 unaffected.
No call into the study software. Read model-referee.md for quantifiers.
The deterministic upper bound needs a pass of the v2 screen and a 5%
guard against every truthful capped refusal. The sharp count additionally
imposes the original v2 local allowances. Neither describes the current
procedure, which protects refusals of the full-information screen only.
"""
from functools import lru_cache
from math import comb


@lru_cache(None)
def cutoff(c):
    return max((t for t in range(c + 1)
                if max(4*c - 5*t, 0)**2 >= 52*(c+t)+90), default=-1)


def bounds(c, L, K):
    """Largest admissible treated count at each level of restriction."""
    j = min(L, cutoff(c))
    d = L-j
    if j < 0 or 20*K < 19*d:
        return -1, -1
    two_ok = 1000*comb(max(d-K, 0), 2) <= comb(d, 2)
    b = j if two_ok else j-1 if 20*K >= 19*(d+1) else -1
    return j, b


def check_small():
    """Enumerate every all-clean acceptance subset, including noninterval sets.

    For any given subset its most restrictive policy accepts only clean
    prefixes at the cap. Every deterministic rule crediting the same clean
    cases must accept all such prefixes. Compare every possible hidden total.
    """
    for L in range(9):
        for K in range(L+1):
            for c in range(18):
                j = min(L, cutoff(c))
                top = -1
                for mask in range(1 << (j+1)):
                    eligible = True
                    for t in range(j+1):
                        if not (mask >> t & 1):
                            continue
                        m = L-t
                        for h in range(1, m+1):
                            limit = 1000 if t+h <= j else 50 if t+h == j+1 else 1
                            if not (mask >> (t+h) & 1):
                                limit = min(limit, 50)
                            if 1000*comb(max(m-K, 0), h) > limit*comb(m, h):
                                eligible = False
                                break
                    if eligible:
                        top = max(top, mask.bit_length()-1)
                    if mask == (1 << (bounds(c, L, K)[1]+1))-1:
                        assert eligible
                assert top == bounds(c, L, K)[1]
                if c:
                    assert bounds(c-1, L, K)[1] <= top


def first_clean(c, t, L):
    """Direct count of every allowed clean prefix under the paper's v2 limits."""
    j, m = cutoff(c), L-t
    if t > j:
        return None
    for n in range(m+1):
        if all(1000*comb(m-n, h) <= comb(m, h) *
               (1000 if t+h <= j else 50 if t+h == j+1 else 1)
               for h in range(m+1)):
            return n
    return None


def population():
    # u preventable and w persistent assigned control, v neutral assigned treatment.
    # Aggregate over configurations with identical L and observed C,T.
    for u in range(41):
        for w in range(41):
            c, t = u+w, 40-w
            weight = comb(40, u)*comb(40, w)
            if t > cutoff(c):
                continue
            for v in range(321):
                yield c, t, t+40-u+v, weight*comb(320, v)


def product_upper():
    """Enclose the union of all tuned v1 screen successes, using integers.

    On [a/q,(a+1)/q], use g at the right endpoint and r at the left.
    Track the best optimistic control-count threshold for each treated count.
    """
    q = 8000
    need = [81]*41
    for a in range(q, 2*q):
        rn, rd = (a+2*q)*q**4-2*a**5, a*q**4
        if rn < 0:
            break
        gn, gd = 2*(a+1)**4-q**4, q**4
        G, D = [gn**i for i in range(81)], [gd**i for i in range(81)]
        for t in range(41):
            nr, dr = rn**t, 20*rd**t
            while need[t] and G[need[t]-1]*nr >= D[need[t]-1]*dr:
                need[t] -= 1
    assert rn < 0
    return sum(comb(40, u)*comb(40, t) for t in range(41) for u in range(41)
               if u+40-t >= need[t])


def main():
    check_small()
    null_count = sum(max(0, 401-x-z-max(0, (4*x-z+4)//5))
                     for x in range(401) for z in range(401-x))
    assert null_count == 6974088
    print("Null triples", null_count)
    for x, z in [(0, 80), (16, 64), (70, 280)]:
        v = 0
        for u in range(x+1):
            for t in range(z+1):
                j = cutoff(u+z-t)
                a = 1000 if t <= j else 50 if t > 0 and t == j+1 else 1
                v += comb(x, u)*comb(z, t)*a
        print(f"Expected allowance at ({x},0,{z}) = {v/(1000 << (x+z)):.8%}")
    assert first_clean(40, 17, 200) == 136
    assert first_clean(40, 16, 200) == 125
    assert 1000*(comb(57, 6) + 127*comb(57, 5)) > comb(184, 6)
    print("Current procedure, capped-refusal counterexample. Probability 59/184.")
    upper = product_upper()
    print("Optimistic ceiling for the v1 product family", upper, "/ 2^80",
          f"= {upper/(1 << 80):.8%}")
    assert 216*upper < 100*649327340446148788670608
    caps = [120, 127, 150, 160, 171, 180, 190, 200, 400]
    totals = {k: [0, 0] for k in caps}
    for c, t, L, weight in population():
        for k in caps:
            hi, b = bounds(c, L, k)
            totals[k][0] += weight*(t <= hi)
            totals[k][1] += weight*(t <= b)
    # Includes mathematical empty-arm assignments. To require two nonempty
    # arms, subtract one all-control assignment from both counts at each cap.
    assert totals[400][1] == 649327340446148788670608 << 320
    print("K     necessary ceiling     attainable with v2 local ceilings")
    for k, (hi, b) in totals.items():
        assert 0 <= b <= hi <= 1 << 400
        print(f"{k:3}   {hi/(1 << 400):17.8%}    {b/(1 << 400):17.8%}")
    print("K=127 exact numerators over 2^400", *totals[127], sep="\n")


if __name__ == "__main__":
    main()
