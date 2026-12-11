"""Finite consistency checks for PrimeSignature.md. Run with Python 3.9+."""
from math import gcd, isqrt


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def signature(n):
    factors = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            factors[p] = factors.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        factors[n] = 1
    return sorted(factors.values())


def check_forms(p, q):
    # Construct d = d0 + M*t using the congruences in the proof.
    N = p*p - p
    residues = {r: 0 for r in range(2, N+1) if prime(r)}
    residues.update({p: q % p, q: p % q})
    fresh = max(N, q)
    divisors = {}
    for i in range(1, N):
        if i % p == 0:
            divisors[i] = p
        elif i % q == 0:
            divisors[i] = q
        else:
            fresh += 1
            while not prime(fresh):
                fresh += 1
            divisors[i] = fresh
            residues[fresh] = -p*q * pow(i, -1, fresh) % fresh

    d0, M = 0, 1
    for r, residue in residues.items():
        d0 += M * ((residue-d0) * pow(M, -1, r) % r)
        M *= r

    forms = []
    for i, b in divisors.items():
        a, rem = divmod(i*M, b)
        c, rem2 = divmod(p*q + i*d0, b)
        if rem or rem2 or a <= 0 or gcd(a, c) != 1:
            raise ValueError((p, q, i))
        forms.append((a, c))
    # Outside the moduli every slope is invertible and there are fewer
    # forms than residues. For each modulus explicitly find a valid t.
    for r in residues:
        if not any(all((a*t+c) % r for a, c in forms) for t in range(r)):
            raise ValueError((p, q, r))


def check_runs():
    hits = 0
    sig = [signature(i) for i in range(1, 100001)]
    for s in range(4, 201):
        if prime(s):
            continue
        for d in range(1, 501):
            n = s//2 + 1
            if all(sig[s-1+i*d] == sig[s-1] for i in range(1, n)):
                hits += 1
                p = next(i for i in range(2, s) if s % i == 0)
                if sig[s-1] != [1, 1] or n > p*p-p:
                    raise ValueError((s, d, n))
                if s + (p*p-p)*d <= len(sig) and all(
                    sig[s-1+i*d] == [1, 1] for i in range(n, p*p-p+1)
                ):
                    raise ValueError((s, d, p))
    print(f"Long runs found in the small search: {hits}")


if __name__ == "__main__":
    check_runs()
    pairs = [(p, q) for p in range(2, 20) for q in range(p+1, 32)
             if prime(p) and prime(q)]
    for p, q in pairs:
        check_forms(p, q)
    print(f"Verified local admissibility for {len(pairs)} prime pairs.")
