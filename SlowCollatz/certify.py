"""Build or recheck the integer witnesses for the inverse Collatz game."""

import argparse
import ctypes
import hashlib
import os
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import numpy as np

# digits, numerator, denominator, scale, sign, first iterate, number of iterates
CASES = {
    "17-upper": (17, 14, 29, 32, -1, 80, 160),
    "18-lower": (18, 14, 29, 30,  1, 80, 60),
    "18-upper": (18, 17, 35, 340, -1, 80, 340),
    "19-lower": (19, 17, 35, 10,  1, 80, 80),
}


def generate(k, p, q, scale, sign, start, count, threads):
    lib = Path(__file__).resolve().with_name(
        "generate.dll" if os.name == "nt" else "generate.so")
    step = ctypes.CDLL(str(lib)).advance
    step.argtypes = [ctypes.c_int] * 8 + [ctypes.c_void_p] * 3
    step.restype = None
    if not (4 <= k <= 19 and 0 < p < q and 0 < scale <= 32767
            and sign in (-1, 1) and min(start, count, threads) > 0
            and max(2*p, q-p) * (start + count) <= 32767):
        raise ValueError("parameters outside integer bounds")
    m = 3**(k-2)
    old = np.zeros(3*m, dtype=np.int16)
    new = np.empty_like(old)
    w = np.full(3*m, -sign * 2**30, dtype=np.int32)
    with ThreadPoolExecutor(threads) as pool:
        for t in range(1, start + count):
            jobs = [pool.submit(step, m, i*m//threads, (i+1)*m//threads,
                                p, q, scale, sign, t-start, old.ctypes.data,
                                new.ctypes.data, w.ctypes.data)
                    for i in range(threads)]
            for job in jobs:
                job.result()
            old, new = new, old
    return w


def verify(w, k, p, q, scale, sign):
    """Use the actual residue x and inverse moves, independent of generate.c."""
    modulus = 3**k
    n = modulus // 3
    if w.shape != (n,) or w.dtype != np.int32:
        raise ValueError("wrong potential format")
    low, high = 2**62, -(2**62)
    for lo in range(0, n, 500_000):
        hi = min(n, lo + 500_000)
        x = 3*np.arange(lo, hi, dtype=np.int64) + 2
        even = (4*x) % modulus
        best = w[(even-2)//3].astype(np.int64) - 2*p*scale
        # Odd predecessor, doubled once if it is 1 modulo 3.
        allowed = (x % 9 != 5)
        y = (2*x[allowed] - 1)//3
        forced = (y % 3 == 1)
        y[forced] *= 2
        # Reducing after the division leaves exactly three possible lifts.
        y %= n
        if np.any(y % 3 != 2):
            raise ArithmeticError("non-unit successor")
        worst = np.minimum.reduce([w[(y+h*n-2)//3] for h in range(3)])
        reward = scale*(q - p*(1 + forced.astype(np.int64)))
        best[allowed] = np.maximum(best[allowed], worst + reward)
        diff = best - w[lo:hi]
        low, high = min(low, int(diff.min())), max(high, int(diff.max()))
        if (sign == 1 and low < 1) or (sign == -1 and high > -1):
            raise ArithmeticError(f"failed in [{lo}, {hi}), residuals {low}..{high}")
    return low, high


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases", nargs="*", help="default: all")
    parser.add_argument("--threads", type=int, default=6)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--save", action="store_true", help="keep .npy witnesses")
    mode.add_argument("--read", action="store_true", help="verify saved .npy only")
    args = parser.parse_args()
    for name in args.cases or CASES:
        params = CASES[name]
        path = Path(name + ".npy")
        print(name, params, flush=True)
        w = (np.load(path, mmap_mode="r", allow_pickle=False) if args.read else
             generate(*params, args.threads))
        if args.save:
            np.save(path, w, allow_pickle=False)
        residuals = verify(w, *params[:5])
        digest = hashlib.sha256(w.astype("<i4", copy=False)).hexdigest()
        print(f"states={w.size} potential={int(w.min())}..{int(w.max())} "
              f"residual={residuals[0]}..{residuals[1]} sha256={digest}", flush=True)
        del w


if __name__ == "__main__":
    main()
