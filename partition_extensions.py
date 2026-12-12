"""Direct checks on the words printed in the paper. Lean proves the unbounded case."""
from itertools import permutations, product

P = "AABCCCCCBCB"
Q = "XYZXYZYXZYZ"


def sums(word, keys, weights):
    assert len(word) == len(weights)
    return tuple(sum(w for c, w in zip(word, weights) if c == key) for key in keys)


def gap(t):
    return max(t) - min(t)


def check_seed():
    tight_x, tight_z = [], []
    for k in range(1, 12):
        a, b, c = sums(P[:k], "ABC", [1] * k)
        x, y, z = sums(Q[:k], "XYZ", [1] * k)
        if 2 * (y - x) == a + c - 2 * b:
            tight_x.append(k)
        if 2 * (y - z) == a + c - 2 * b:
            tight_z.append(k)
    assert tight_x == [3, 11] and tight_z == [2, 3, 5]

    # The corrected single-difference example with strictly positive inputs.
    # Intersect the choices for a single directed difference bounding Y-X.
    bounds = set(permutations(range(3), 2))
    for weights in [[1] * 11, [4] * 3 + [1] * 8]:
        p = sums(P, "ABC", weights)
        x, y, _ = sums(Q, "XYZ", weights)
        assert y - x == 1
        bounds = {(i, j) for i, j in bounds if p[i] - p[j] >= y - x}
    assert not bounds
    for m in [1, 2]:
        assert min(gap(sums(P + "".join(t), "ABC", [1] * (11 + m)))
                   for t in product("ABC", repeat=m)) == 3


def check_continuation(first, later, heavy, repeats=50):
    p = P + first + later * repeats
    q = Q + "XYZ" * (repeats + 1)
    assert len(p) == len(q)
    for n in range(11, len(p) + 1):
        # Each row uses the first n entries with weight one.
        a, b, c = (p[:n].count(ch) for ch in "ABC")
        x, y, z = (q[:n].count(ch) for ch in "XYZ")
        assert y >= z and x - z <= a - b
        assert 2 * max(y - x, y - z) <= a + c - 2 * b
        if n >= 12:
            gaps = (3, 4, 4) if first == "ACB" else (2, 3, 2)
            expected = 3 if n == 12 else gaps[(n - 12) % 3]
            assert gap((a, b, c)) == expected
            assert gap((x, y, z)) == int(n % 3 != 0)
        weights = [heavy] * 11 + [1] * (n - 11)
        u, v, w = sums(p[:n], "ABC", weights)
        assert u < v < w


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions to run these checks.")
    check_seed()
    check_continuation("ACB", "ACB", 2)
    check_continuation("AAB", "ACB", 3)
    print("Tight rows, single-difference example, sharpness and both extensions passed.")
