"""Independent replay of the largest 3n+1 row in separation.jsonl.

Use division by the entire power of two, with no lookup tables. For all
disagreements, build the two literal paths and find their first shared
deadline without relying on the aligned endpoint theorem.
"""
import json
from pathlib import Path
from random import Random


def through(n, cap):
    """Test whether 1 is reached by the cap, counting ordinary steps."""
    elapsed = 0
    while n > 1 and elapsed < cap:
        if n % 2:
            n = 3*n + 1
            elapsed += 1
        v = (n & -n).bit_length() - 1
        n >>= v
        elapsed += v
    return n == 1 and elapsed <= cap


def path(n, cap):
    """Map each visited integer to its earliest ordinary time."""
    times = {}
    for t in range(cap+1):
        if n in times:
            break
        times[n] = t
        n = n//2 if n % 2 == 0 else 3*n+1
    return times


def replay():
    with Path(__file__).with_name("separation.jsonl").open() as src:
        meta = json.loads(next(src))
        row = max(map(json.loads, src), key=lambda item: item["j"])
    j, limits = row["j"], (8, 10, 12, 16)
    if meta["fields"] != ["disagree"] + [f"Q{n}" for n in limits]:
        raise ValueError("unexpected sample format")
    bits = j+1
    rng = Random((meta["seed"] << 32) + j)
    crossed, counts = 0, [0] * (1 + len(limits))
    print("draw (one-based), first x, first y, least shared deadline", flush=True)
    for i in range(1, row["draws"]+1):
        x = 2**j + rng.getrandbits(j)
        y = x + rng.getrandbits(j//2) + 1
        if y >= 2**bits:
            crossed += 1
            continue
        hits = (through(x, 8*bits), through(y, 8*bits))
        if hits[0] == hits[1]:
            continue
        counts[0] += 1
        a, b = path(x, 16*bits), path(y, 16*bits)
        if hits != tuple(arm.get(1, 16*bits+1) <= 8*bits for arm in (a, b)):
            raise AssertionError(i)
        meet = min((max(a[z], b[z]) for z in a if z in b), default=None)
        for k, limit in enumerate(limits, 1):
            counts[k] += meet is None or meet > limit*bits
        print(i, a.get(1), b.get(1), meet, flush=True)
        del a, b
    if (counts, crossed) != (row["plus"], row["crossed"]):
        raise AssertionError((counts, crossed, row))
    print(bits, "bits,", row["draws"], "pairs verified:", counts)


if __name__ == "__main__":
    replay()
