"""Study all repairs which leave at least three original color classes fixed."""

import itertools
from pathlib import Path
import sys
import time
from pysat.solvers import Solver


def var(i, c):
    return 6 * (i - 1) + c


N = 539
tiles = range(1, N + 1)
colors = range(1, 7)


def triples():
    for x in range(1, N // 2 + 1):
        for y in range(x, N + 1 - x):
            yield x, y, x + y


def solve(w, free, allow, limit, solver):
    fixed = set(colors) - free
    # For each destination color that is pinned, remove it from the domain
    # of a free position if using it would immediately exceed the violation
    # budget due only to fixed positions. Keep all other colors available.
    counts = [[0] * 7 for _ in range(N + 1)]
    for x, y, z in triples():
        a, b, c = w[x], w[y], w[z]
        if b == c and b in fixed:
            counts[x][b] += 1
        if x == y:
            if c in fixed and a != c:
                counts[x][c] += 1
        elif a == c and a in fixed:
            counts[y][a] += 1
        if a == b and a in fixed:
            counts[z][a] += 1
    domain = [set()] + [
        ({w[i]} if w[i] in fixed else {c for c in colors if counts[i][c] <= allow})
        for i in tiles
    ]
    # Permute the free color names by first occurrence.
    with Solver(name=solver) as s:
        order = sorted(free)
        prior = {c: [] for c in free}
        for i in tiles:
            options = sorted(domain[i])
            s.add_clause([var(i, k) for k in options])
            for c, d in itertools.combinations(options, 2):
                s.add_clause([-var(i, c), -var(i, d)])
            if w[i] in free:
                for k in range(1, len(order)):
                    s.add_clause([-var(i, order[k]), *prior[order[k - 1]]])
                for c in free:
                    prior[c].append(var(i, c))
        # At most one relaxed pair (x,y). A distinct binary address per
        # unordered sum allows any one to fail, anywhere in the word.
        keys = {}
        for x, y, z in triples():
            for c in domain[x] & domain[y] & domain[z]:
                terms = [-var(i, c) for i in sorted({x, y, z}) if len(domain[i]) > 1]
                if not allow:
                    s.add_clause(terms)
                    continue
                addr = keys.get((x, y))
                if addr is None:
                    addr = keys[x, y] = 3235 + len(keys)
                s.add_clause([*terms, addr])
        if allow:
            top = 3235 + len(keys)
            for i, a in enumerate(keys.values()):
                for j in range(len(keys).bit_length()):
                    s.add_clause([-a, (top + j) if i >> j & 1 else -(top + j)])
        # No assumptions on colors of freed positions beyond symmetry.
        s.conf_budget(limit)
        ans = s.solve_limited()
        if ans:
            model = set(s.get_model())
            return "".join(
                str(next(c for c in domain[i] if var(i, c) in model)) for i in tiles
            )
        return "UNSAT" if ans is False else "UNKNOWN"


def main():
    here = Path(__file__).resolve().parent
    p = here.parent / "near539.word"
    w = [0] + list(map(int, p.read_text().strip()))
    if len(sys.argv) < 4:
        raise SystemExit(
            "Usage: python SchurLab/tests/classes.py 1 180000 glucose4 [126 136 ...]"
        )
    allow = int(sys.argv[1])
    assert allow in (0, 1) and len(w) == 540 and all(c in colors for c in w[1:])
    assert [(x, y, z) for x, y, z in triples() if w[x] == w[y] == w[z]] == [
        (145, 145, 290),
        (145, 290, 435),
    ]
    # Both conflicts use only class 6, so any successful set of <=3
    # original classes is contained in {a,b,6} for some a<b<=5.
    failed = False
    for spec in sys.argv[4:] or [
        "".join(map(str, t)) + "6" for t in itertools.combinations(range(1, 6), 2)
    ]:
        t = time.monotonic()
        status = solve(w, set(map(int, spec)), allow, int(sys.argv[2]), sys.argv[3])
        print(spec, status, round(time.monotonic() - t, 2), flush=True)
        if status == "UNKNOWN":
            failed = True
        if status.isdigit():
            assert (
                sum(
                    status[x - 1] == status[y - 1] == status[z - 1]
                    for x, y, z in triples()
                )
                <= allow
            )
            raise SystemExit(1)
    if failed:
        raise SystemExit(2)


if __name__ == "__main__":
    main()
