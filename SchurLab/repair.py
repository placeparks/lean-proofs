"""Local SAT repair for SchurLab. Run python SchurLab/repair.py --help.

This is an optional offline companion. The website needs no SAT package.
An UNSAT result applies only to the specified restrictions. UNKNOWN means
the solver reached its conflict budget. A SAT word still needs Lean review.
Hannan Shoukat's SchurLab. Algorithm and implementation by OpenAI Codex.
"""

import argparse
from itertools import combinations
from pathlib import Path

from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

HOME = Path(__file__).resolve().parent
POSITIONS = range(1, 540)
COLORS = range(1, 7)


def read(path):
    word = path.read_text(encoding="utf8").strip()
    if len(word) != 539 or not set(word) <= set("123456"):
        raise ValueError("Expected 539 digits in 1 through 6")
    return [0] + list(map(int, word))


def conflicts(w):
    return [
        (x, z - x, z)
        for z in range(2, 540)
        for x in range(1, z // 2 + 1)
        if w[x] == w[z - x] == w[z]
    ]


def v(i, c):
    return 6 * (i - 1) + c


def schur(s, slack):
    for i in POSITIONS:
        s.add_clause([v(i, c) for c in COLORS])
        for a, b in combinations(COLORS, 2):
            s.add_clause([-v(i, a), -v(i, b)])
    top = 3234
    # One violation is identified by the sum z and smaller addend x.
    # No two distinct unordered violations can agree in both.
    if slack:
        top += 539 + 269
        for group in [range(3235, 3774), range(3774, 4043)]:
            card = CardEnc.atmost(
                lits=list(group), bound=1, top_id=top, encoding=EncType.seqcounter
            )
            s.append_formula(card.clauses)
            top = card.nv
    for z in range(2, 540):
        for x in range(1, z // 2 + 1):
            y = z - x
            for c in COLORS:
                clause = (
                    [-v(x, c), -v(z, c)] if x == y else [-v(x, c), -v(y, c), -v(z, c)]
                )
                if slack:
                    s.add_clause(clause + [3234 + z])
                    s.add_clause(clause + [3773 + x])
                else:
                    s.add_clause(clause)
    return top


def packing(w, i, c):
    """Count disjoint groups of old color c blocking the move i -> c."""
    edges = []
    if i % 2 == 0 and w[i // 2] == c:
        edges.append((i // 2, i // 2))
    if 2 * i <= 539 and w[2 * i] == c:
        edges.append((2 * i, 2 * i))
    for x in range(1, (i + 1) // 2):
        if w[x] == w[i - x] == c:
            edges.append((x, i - x))
    for x in range(1, 540 - i):
        if w[x] == w[x + i] == c:
            edges.append((x, x + i))
    seen = set()
    count = 0
    for a, b in edges:
        if a in seen or b in seen:
            continue
        assert a != i and b != i and w[a] == w[b] == c
        assert a + b == i or a + i == b or (a == b == 2 * i)
        seen.update([a, b])
        count += 1
    return count


def merge(s, top, left, right, cap):
    """If at least k inputs are true, force output k, up to cap."""
    size = min(cap, len(left) + len(right))
    out = list(range(top + 1, top + 1 + size))
    for i in range(min(size, len(left)) + 1):
        for j in range(min(size - i, len(right)) + 1):
            if i + j > 0:
                s.add_clause(
                    ([-left[i - 1]] if i else [])
                    + ([-right[j - 1]] if j else [])
                    + [out[i + j - 1]]
                )
    for k, bit in enumerate(out[1:]):
        s.add_clause([-bit, out[k]])
    return top + size, out


def counter(s, top, xs, cap):
    if len(xs) < 2:
        return top, xs
    m = len(xs) // 2
    top, left = counter(s, top, xs[:m], cap)
    top, right = counter(s, top, xs[m:], cap)
    return merge(s, top, left, right, cap)


def distance(s, top, w, cap, slack):
    counts = []
    for c in COLORS:
        top, d = counter(s, top, [-v(i, c) for i in POSITIONS if w[i] == c], cap)
        for i in POSITIONS:
            if w[i] != c:
                # Each untouched group produces a different violation.
                need = min(packing(w, i, c) - slack, cap)
                if need > 0:
                    s.add_clause([-v(i, c), d[need - 1]])
        counts.append(d)
    while len(counts) > 1:
        top, part = merge(s, top, counts.pop(0), counts.pop(0), cap)
        counts.append(part)
    return counts[0]


def run(args):
    w = read(args.word)
    bad = conflicts(w)
    print("Initial conflicts", len(bad), bad[:6], flush=True)
    with Solver(name=args.solver) as s:
        top = schur(s, args.allow)
        if args.free:
            for i in POSITIONS:
                if w[i] not in args.free:
                    s.add_clause([v(i, w[i])])
        # At least one position in the first 1+allow violations must move.
        if len(bad) > args.allow:
            roots = sorted(set().union(*bad[: args.allow + 1]))
            s.add_clause([-v(i, w[i]) for i in roots])
        radii = args.radii or [539]
        outputs = distance(s, top, w, max(radii) + 1, args.allow) if args.radii else []
        s.set_phases(
            [v(i, c) * (1 if w[i] == c else -1) for i in POSITIONS for c in COLORS]
        )
        incomplete = False
        for r in radii:
            s.conf_budget(args.budget)
            status = s.solve_limited(assumptions=[-outputs[r]] if r < 539 else [])
            print(
                "Edits <=",
                r,
                "conflicts <=",
                args.allow,
                "free",
                args.free or "all",
                {None: "UNKNOWN", False: "UNSAT", True: "SAT"}[status],
                flush=True,
            )
            if status is None:
                incomplete = True
                continue
            if status:
                model = set(s.get_model())
                hit = [0] + [
                    next(c for c in COLORS if v(i, c) in model) for i in POSITIONS
                ]
                changed = [i for i in POSITIONS if w[i] != hit[i]]
                assert len(conflicts(hit)) <= args.allow and len(changed) <= r
                assert not args.free or all(w[i] in args.free for i in changed)
                answer = "".join(map(str, hit[1:]))
                print(answer, flush=True)
                if args.save:
                    with args.save.open("x", encoding="ascii") as f:
                        print(answer, file=f)
                return
        if incomplete:
            raise SystemExit(2)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--word", type=Path, default=HOME / "near539.word")
    parser.add_argument("--save", type=Path, help="Write a SAT word to a new file")
    parser.add_argument("--allow", type=int, default=0, choices=(0, 1))
    parser.add_argument(
        "--radii", nargs="+", type=int, help="Maximum edits for each trial, 0 to 539"
    )
    parser.add_argument(
        "--free",
        nargs="+",
        type=int,
        choices=COLORS,
        help="Allow edits only in these original color classes",
    )
    parser.add_argument(
        "--budget", type=int, default=350000, help="SAT conflicts per trial"
    )
    parser.add_argument(
        "--solver", choices=("glucose4", "cadical195"), default="glucose4"
    )
    args = parser.parse_args()
    if args.budget < 1 or any(not 0 <= r <= 539 for r in args.radii or []):
        parser.error("Use a positive budget and valid radii")
    run(args)
