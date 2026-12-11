"""Exhaustive bounded backward-closure check for OEIS A351876 (Python 3)."""
from math import prod

LIMIT = 10**200
BASIN = {1, 125, 512, 8, 54010152, 3176523, 5159780352, 11239424,
         6053445140625, 2744, 42875, 421875, 27, 15625}


def step(x):
    return prod(int(d) for d in str(x) if d != "0") ** 3


def strip(x):
    while x % 10 == 0:
        x //= 10
    return x


def cubes():
    # After stripping trailing zeros, 2 and 5 cannot both divide the root.
    for p in (2, 5):
        a = 1 if p == 2 else 125  # powers of 5 start at exponent one
        while a < LIMIT:
            b = a
            while b < LIMIT:
                c = b
                while c < LIMIT:
                    yield c
                    c *= 7**3
                b *= 3**3
            a *= p**3


def hitting_time(x):
    for t in range(10):
        if x == 1:
            return t
        x = step(x)
    raise ValueError("Basin member took more than nine steps")


def verify():
    times = {x: hitting_time(x) for x in BASIN}
    if max(times.values()) != 9 or hitting_time_predecessor() != 10:
        raise ValueError("Unexpected hitting time")
    count = 0
    seen = set()
    for x in cubes():
        count += 1
        if strip(step(x)) in BASIN:
            if x not in BASIN:
                raise ValueError(f"Missing predecessor {x}")
            seen.add(x)
    if seen != BASIN:
        raise ValueError("Enumeration missed a basin member")
    print(f"Checked {count:,} normalized cubes. Basin size: {len(seen)}.")
    print("Maximum from a basin member: 9 steps. From 55: 10 steps.")


def hitting_time_predecessor():
    return 1 + hitting_time(step(55))


if __name__ == "__main__":
    verify()
