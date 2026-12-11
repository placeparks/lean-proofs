"""Generate eight distinct starts with the same exact Collatz stopping time."""

import hashlib
from pathlib import Path

from certify import CASES, generate, verify


K, P, Q, SCALE, SIGN, START, COUNT = CASES["19-lower"]
MODULUS = 3**K
PERIOD = 3726
N = 6 * PERIOD
DEN = 105


def target(i):
    # Measured outwards from 80. Use integer numerators over 105.
    return 35 if N//3 <= i < 2*N//3 else 51


def prefer_even(w, x):
    # A qualifies iff its one possible successor gives enough credit.
    # When it fails, the certificate guarantees the odd option qualifies.
    r = x % MODULUS
    now = int(w[(r-2)//3])
    after = int(w[(4*r % MODULUS - 2)//3])
    return after - 2*P*SCALE >= now + 1


def construct(w, bits):
    x = 80
    t = block = error = free = 0
    due = False
    while t < N:
        if block % PERIOD == 0:
            due = True
        if due and x % 9 != 5:
            even = not ((bits >> free) & 1)
            free += 1
            due = False
        else:
            even = error >= 0 or prefer_even(w, x)
        block += 1
        if even:
            x *= 2
        else:
            if x % 9 not in (2, 8):
                raise ArithmeticError("invalid odd move")
            x = (2*x-1)//3
            error += DEN
        error -= target(t)
        t += 1
        if t < N and x % 3 == 1:
            x *= 2
            error -= target(t)
            t += 1
    return x


def check_forward(x):
    error = low = high = 0
    for i in range(N-1, -1, -1):
        if x == 1:
            raise ArithmeticError("early hit")
        odd = x % 2
        error += DEN*odd - target(i)
        low, high = min(low, error), max(high, error)
        x = (3*x+1)//2 if odd else x//2
    if high - low >= 24*DEN:
        raise ArithmeticError("interval discrepancy")
    for expected in (80, 40, 20, 10, 5, 8, 4, 2, 1):
        if x != expected:
            raise ArithmeticError("incorrect final segment")
        x = (3*x+1)//2 if x % 2 else x//2
    return high - low


def main():
    w = generate(K, P, Q, SCALE, SIGN, START, COUNT, 8)
    print("residuals", verify(w, K, P, Q, SCALE, SIGN), flush=True)
    starts = [construct(w, b) for b in range(8)]
    if len(set(starts)) != 8:
        raise ArithmeticError("duplicate start")
    spread = max(map(check_forward, starts))
    data = "".join(f"{x:x}\n" for x in starts).encode("ascii")
    Path("starts.hex").write_bytes(data)
    print(f"starts={len(starts)} stopping_time={N+8} max_spread={spread}/{DEN}")
    print("starts.hex sha256=" + hashlib.sha256(data).hexdigest())


if __name__ == "__main__":
    main()
