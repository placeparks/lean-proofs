"""Replay https://rstation.ai/problems/collatz/papers/275 section 5.

At level j the parents are 2**j < n <= 2**(j+1). Their children are
2*n-1 and 2*n. All deadlines count shortcut steps and include time zero.
The target-5 rows are additional comparisons. No convergence assumption.
"""

from typing import NamedTuple


class Counts(NamedTuple):
    parents_pass: int
    children_pass: int
    odd_losses: int
    even_gains: int
    odd_gains: int
    changes: int


def direct(n, target, budget):
    """First hit by the deadline or budget+1, without caching."""
    for i in range(budget + 1):
        if n == target:
            return i
        n = n // 2 if n % 2 == 0 else (3*n + 1) // 2
    return budget + 1


def times(target, limit=2**22, cap=105):
    """One byte per start. Values above cap all have code cap+1."""
    missing = cap + 1
    table = bytearray([missing]) * (limit + 1)
    for n in range(1, target + 1):
        table[n] = direct(n, target, cap)
    for n in range(target + 1, limit + 1):
        # Until the first descent below n, the target is out of reach.
        x, steps = n, 0
        while x >= n and steps < cap:
            x = 3*(x // 2) + 2 if x & 1 else x // 2
            steps += 1
        if x < n and steps + table[x] <= cap:
            table[n] = steps + table[x]
    return table


def count(table, j, parent_deadline, child_deadline):
    passed = children = losses = even_gains = odd_gains = changes = 0
    for n in range(2**j + 1, 2**(j+1) + 1):
        parent = table[n] <= parent_deadline
        even = table[2*n] <= child_deadline
        odd = table[2*n-1] <= child_deadline
        if parent and not even:
            raise AssertionError(("even loss", n))
        passed += parent
        children += even + odd
        losses += parent and not odd
        even_gains += even and not parent
        odd_gains += odd and not parent
        changes += (parent != even) + (parent != odd)

    # Multiplying d_j = U_j + p_{j+1} - p_j by 2**(j+1) clears denominators.
    if changes != 2*losses + children - 2*passed:
        raise AssertionError(("disagreement identity", j))
    if children - 2*passed != even_gains + odd_gains - losses:
        raise AssertionError(("gain/loss identity", j))
    return Counts(passed, children, losses, even_gains, odd_gains, changes)


def test_small(table, target):
    """Enumerate children directly and recover each parent by rounding up."""
    for j in range(1, 10):
        parents = {n for n in range(2**j + 1, 2**(j+1) + 1)
                   if direct(n, target, 5*j) <= 5*j}
        domain = range(2**(j+1) + 1, 2**(j+2) + 1)
        children = {n for n in domain if direct(n, target, 5*j+5) <= 5*j+5}
        inherited = {n for n in domain if (n+1)//2 in parents}
        gains = children - inherited
        expected = Counts(len(parents), len(children), len(inherited - children),
                          sum(n % 2 == 0 for n in gains), sum(n % 2 for n in gains),
                          len(children ^ inherited))
        actual = count(table, j, 5*j, 5*j+5)
        if expected != actual:
            raise AssertionError((target, j, expected, actual))


def replay(target):
    table = times(target)
    test_small(table, target)
    late = {}
    for j in range(17, 21):
        late[j] = count(table, j, 5*j, 5*j+5)
        print(target, j, 5*j, 5*j+5, *late[j])
    central = count(table, 20, 96, 101)
    print(target, 20, 96, 101, *central)

    # T(2*n-1) = 3*n-1. Giving the successor 100 instead of 104
    # shortcut steps means giving the odd child only 101 instead of 105.
    extra = sum(table[n] <= 100 and 101 < table[2*n-1] <= 105
                for n in range(2**20 + 1, 2**21 + 1))
    leaves = sum(table[n] > 100 and table[(n+7)//8] <= 85
                 for n in range(2**20 + 1, 2**21 + 1))
    bound = sum(late[j].odd_losses * 2**(19-j) for j in range(17, 20))
    print(f"target {target}  extra losses {extra}  lost leaves {leaves}  bound {bound}")
    if leaves > bound:
        raise AssertionError(("ancestor inequality", leaves, bound))
    if target == 1:
        results = (late[20].parents_pass, late[20].odd_losses, extra,
                   leaves, bound, *central[:5])
        if results != (587332, 209121, 11722, 199768, 314782,
                       543966, 1102064, 205542, 43366, 176308):
            raise AssertionError(("paper 275", results))


if __name__ == "__main__":
    print("target j D_j D_next", *Counts._fields)
    replay(1)
    replay(5)
