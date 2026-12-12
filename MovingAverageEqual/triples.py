"""Forward survival counts and an independent exact Bellman check."""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Please run Python without -O")

mass = {0: 1, 1: 9, 4: 10}
states = list(product(mass, repeat=2))
D = sum(mass.values())

# Prefix counts by last two readings. This runs forward, unlike the Lean table.
counts = {(a, b): mass[a] * mass[b] for a, b in states}
p = []
for n in range(11):
    p.append(Q(sum(counts.values()), D ** (n + 2)))
    counts = {(b, c): mass[c] * sum(counts[a, b] for a in mass if a + b + c <= 4)
              for b, c in states}

B = p[0] + p[1] + p[2] ** 2 / (p[2] - p[3])
assert p[4] / p[3] > p[3] / p[2] and p[2] > p[3] > 0
assert sum(p[:-1]) < B < sum(p)
assert B == Q(3482097, 2770400)
assert sum(p) == Q(2574330917873, 2048000000000)

# Expected additional windows given the current pair, in row-major order.
# Nonoverlapping triples have fixed positive failure chance, so the expected
# wait is finite. The three-step survival matrix has all row sums < 1.
potential = [408620, 320000, 168800, 324220, 320000, 159789,
             180220, 159789, 159789]
e = {s: Q(v, 159789) for s, v in zip(states, potential)}
for a, b in states:
    assert e[a, b] == 1 + sum(mass[c] * e[b, c] for c in mass
                             if a + b + c <= 4) / D
mu = sum(mass[a] * mass[b] * e[a, b] for a, b in states) / D**2
assert mu == Q(2008943, 1597890)
print("Ratios", p[4] / p[3], ">", p[3] / p[2])
print("Mean", mu, ">", sum(p), ">", B)
print("Gap", mu - B)
