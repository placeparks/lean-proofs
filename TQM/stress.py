"""Independent repeat prompted by a 314/6000 simulation count at the null boundary.

One fixed seed. Exactly 100,000 replicates. No thresholds are fitted here.
"""
from random import Random
from functools import lru_cache
from math import comb, sqrt
from certify import Record
from exact import propose, direct

SEED = 481720
REPS = 100_000


@lru_cache(maxsize=100000)
def schedule(c,t,m):
    # Control count follows from N=400. M is the number of treated passes.
    return propose(Record(400-m-t,m+t,c,t))


def main():
    rng = Random(SEED)
    approved = 0
    for _ in range(REPS):
        # C = beneficiaries assigned to control plus persistent controls.
        x0 = rng.getrandbits(16).bit_count()
        z1 = rng.getrandbits(64).bit_count()
        neutral_treated = rng.getrandbits(320).bit_count()
        c = x0+64-z1
        t = rng.getrandbits(z1).bit_count()
        misses = z1-t
        m = 16-x0+neutral_treated+misses
        steps = schedule(c,t,m)
        if not steps:
            continue
        # With h hidden defects the unordered set of their locations is
        # uniform. Evaluate the threshold events directly, using 1-based IDs.
        where = sorted(rng.sample(range(1,m+1),misses))
        if any(j >= misses or where[j] > n for j,n in enumerate(steps)):
            approved += 1
    bound = direct(16,0,64)/(1000*2**80)
    print(f"Repeat seed {SEED}, fixed at {REPS} trials")
    print(f"Full rollout and audit passed {approved}/{REPS} ({100*approved/REPS:.4f}%).")
    print(f"Exact population budget bound {100*bound:.8f}%.")
    print(f"Earlier empirical rate {314/6000:.4%}, standard error at the bound {sqrt(bound*(1-bound)/6000):.4%}.")
    print("Neither simulated rate is the type I error guarantee.")


if __name__ == "__main__":
    main()
