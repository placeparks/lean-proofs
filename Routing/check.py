"""Exact digit totals and small tests of the construction. No packages required."""


def lists(n):
    pos, neg = [], []
    i = 0
    while n:
        if n % 2:
            sign = 2 - n % 4
            (pos if sign == 1 else neg).append(i)
            n -= sign
        n //= 2
        i += 1
    return pos, neg


def totals(d):
    # Even, 1 mod 4, 3 mod 4. The last case continues at 1..2^(d-2)
    # instead of 0..2^(d-2)-1, hence one extra positive digit.
    a, b, c, e = 0, 1, 0, 0
    if d == 0:
        return 0, 0
    for i in range(2, d+1):
        a, b, c, e = b, b+2*a+2**(i-2)+1, e, e+2*c+2**(i-2)
    return b, e


def signed(x, d, t, rows):
    width = d*t
    pieces = [[], []]
    for i in range(t):
        for side, digits in enumerate(lists((x >> (i*d)) % (1 << d))):
            pieces[side].extend(i*d+j for j in digits if i*d+j < width)
    for part in pieces:
        assert len(part) < rows <= width
        part.append(width - 1)
        while len(part) < rows:
            j = part.pop()
            assert j > 0
            part.extend([j-1, j-1])
    return pieces


def toy():
    # Four steps per block, two windows of eight bits. Complete and
    # correct the carry with genuine legal blocks, at reduced precision.
    Q, L, n = 3**5, 2*3**4, 120
    P = 3**(n-1)
    z, y = 2, 1
    prefix = 2**(4*n)*z-3**4*y
    logs = {pow(2, i, Q): i for i in range(17, 17+L)}
    assert len(logs) == L

    def translation(top, u, v):
        assert 4*n > top > u > v > 0
        val = prefix - 2**top - 3*2**u - 9*2**v - 27
        assert val % Q == 0
        return val//Q

    def complete(u, v):
        return translation(logs[(prefix-3*2**u-9*2**v-27) % Q], u, v)

    def correction(j):
        offset = j+70
        needed = (prefix-3*2**(j+7)-9*2**(j+4)-27) % Q
        top = offset+1+(logs[needed]-offset-1) % L
        delta = translation(top,j+3,j+1)-translation(top,j+7,j+4)
        assert delta == 2**(j+1)
        return delta

    digits = [signed(x, 4, 2, 6) for x in range(256)]
    masks = [sum(2**i for i in p)-sum(2**i for i in m) for p,m in digits]
    inv9, inv3 = pow(9,-1,256), pow(3,-1,256)
    corrections = [correction(j) for j in range(16, 16+180)]
    codes = set()
    for x in range(2**16):
        low = Q*x*inv9 % 256
        rest = Q*x-9*masks[low]
        assert rest % 256 == 0
        high = (rest//256)*inv3 % 256
        codes.add((low,high))
        vp, vm = digits[low]
        up, um = digits[high]
        diff = sum(complete(9+a,1+b)-complete(9+c,1+d)
                   for a,b,c,d in zip(um,vm,up,vp))
        carry, rem = divmod(diff-2*x,2**17)
        assert rem == 0 and abs(carry).bit_length() <= len(corrections)
        adjust = sum(corrections[i] for i in range(abs(carry).bit_length())
                     if (abs(carry) >> i) & 1)
        diff += adjust if carry < 0 else -adjust
        assert diff == 2*x and diff % P == (2*x) % P
    assert len(codes) == 2**16


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    for d in range(1,15):
        counts = [0,0]
        for n in range(1 << d):
            p,m = lists(n)
            assert sum(2**i for i in p)-sum(2**i for i in m) == n
            counts[0] += len(p)
            counts[1] += len(m)
        assert tuple(counts) == totals(d)
    assert max(totals(8192)) < 1368 * 2**8192
    print("Both sign means below 1368, by exact recurrence at width 8192")
    toy()
    print("All 65536 four-step examples passed, including carry correction")
