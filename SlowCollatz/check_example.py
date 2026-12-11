"""Fast standalone verification of the eight published examples. Python 3 only."""
from pathlib import Path


def check(x):
    # First and last thirds target 17/35, middle third 1/3.
    # All errors are exact integers in units of 1/105 of an odd step.
    if x <= 0:
        raise ValueError("expected a positive start")
    e = lo = hi = 0
    for j in range(22356):
        if x == 1:
            raise ValueError("hit 1 early")
        e -= 35 if 7452 <= j < 14904 else 51
        if x & 1:
            x = (3*x+1) >> 1
            e += 105
        else:
            x >>= 1
        lo, hi = min(lo, e), max(hi, e)
    if x != 80 or hi-lo >= 24*105:
        raise ValueError("incorrect endpoint or interval error")
    for _ in range(8):
        if x == 1:
            raise ValueError("hit 1 early")
        x = (3*x+1)//2 if x % 2 else x//2
    if x != 1:
        raise ValueError("failed to hit 1")
    return hi-lo


if __name__ == "__main__":
    lines = Path(__file__).with_name("starts.hex").read_text("ascii").splitlines()
    starts = [int(line, 16) for line in lines]
    if len(starts) != 8 or len(set(starts)) != 8:
        raise ValueError("expected eight distinct starts")
    print("8 distinct starts, first hit at 22364, maximum interval error",
          str(max(map(check, starts))) + "/105")
