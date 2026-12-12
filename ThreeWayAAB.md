# A sharp group-size bound from item 12 onward

Hannan Shoukat · Supplement to the [version 4 preprint](ThreeWay.md) · [Lean proof](ThreeWayAAB.lean)

This refines the [ACB continuation](ThreeWayACB.md) of the eleven-item example. Independent review and priority are open.

## Statement

Use the following two assignments, stopping after any $n\ge 12$ items.

```
P   A A B C C C C C B C B | A A B | A C B | A C B | ...
Q   X Y Z X Y Z Y X Z Y Z | X Y Z | X Y Z | X Y Z | ...
```

The two partitions are distinct. On every positive, nonincreasing list of weights, the spread of the three sums for $Q$ is at most the spread for $P$. The original partition $P$ remains non-ANN. Its largest and smallest **group sizes** differ by at most three, and those of $Q$ by at most one. Three is the smallest uniform bound possible for $P$ from item 12 onward when its first eleven assignments are fixed as above.

## One change preserves the proof

Hannan proposed giving A both items 12 and 13, giving B item 14, then repeating ACB. At item 13 the original counts are $(4,3,6)$, with $U=1$ and $V=2$. Adding B makes them $(4,4,6)$, with $U=0$ and $V=1$.

Relative to repeating ACB from the beginning, only item 13 changes. It moves from C to A. For any input of length at least 13, write $w=x_{13}$. The old sums $(A,B,C)$ become $(A+w,B,C-w)$. Thus

$$
U'=A+w-B=U+w,\qquad
V'=\frac{(A+w)+(C-w)}{2}-B=V.
$$

The competitor is unchanged. All four inequalities from the ACB proof still hold, since $Y\ge Z$, $X-Z\le U\le U'$, $Y-X\le V'$ and $Y-Z\le V'$. These bound the competitor's spread by the new original spread. At length 12 nothing has changed.

For a single input witnessing all three reversals, give the first eleven items weight three and every later item weight one. The original sums at lengths 12, 13 and 14 are respectively $(7,9,18)$, $(8,9,18)$ and $(8,10,18)$. Each complete ACB adds one to every sum. A partial cycle adds $(1,0,0)$ or $(1,0,1)$. In every case $A<B<C$. The earlier witness with initial weight two gives a tie at length 13 and cannot be reused unchanged.

## Exact group sizes

| Items | P counts | Q counts | P gap | Q gap |
|---:|---|---|---:|---:|
| 12 | 3, 3, 6 | 4, 4, 4 | 3 | 0 |
| 13 | 4, 3, 6 | 4, 5, 4 | 3 | 1 |
| 14 | 4, 4, 6 | 4, 5, 5 | 2 | 1 |
| 15 | 5, 4, 6 | 5, 5, 5 | 2 | 0 |
| 16 | 5, 4, 7 | 5, 6, 5 | 3 | 1 |
| 17 | 5, 5, 7 | 5, 6, 6 | 2 | 1 |

The row at 17 adds one to each count in the row at 14. The gaps from 14 therefore repeat as $2,2,3$ for $P$ and $1,0,1$ for $Q$.

**Sharpness for this starting partition.** The first eleven assignments put six items in C and five in A and B combined. At 12 or 13 items, C still has at least six and A and B together have at most seven. One of A and B therefore has at most three. The gap is at least three regardless of the next choices, even before requiring domination.

## Lean and authorship

[ThreeWayAAB.lean](ThreeWayAAB.lean) proves the transfer inequality in `moveToA`, the exact counts and spreads in `counts` and `prefixChecks`, domination and non-ANN in `allSizes`, and the fixed-start lower bound in `sharp`. The formal proof checks the prefixes directly. It uses the integer definitions and the project's [binary representation](ThreeWayReal.lean) for real inputs. The proof above works directly for ordinary real weights.

Hannan Shoukat proposed AAB followed by repeated ACB, calculated the values at item 13 and identified the improved counts at item 14. OpenAI Codex posed the bound-three question, supplied the general proof and lower bound, checked the reversal witness, and wrote this note and Lean formalization. The seed and four inequalities come from the earlier AI-assisted project.

To reproduce with Lean 4.19.0, run the following from the repository root in PowerShell.

```powershell
New-Item -ItemType Directory -Force -Path tmp/aab-check | Out-Null
$env:LEAN_PATH = (Resolve-Path -LiteralPath tmp/aab-check).Path
foreach ($stem in 'ThreeWay','ThreeWayReal','ThreeWayACB','ThreeWayAAB') {
    lean -DwarningAsError=true -o "tmp/aab-check/$stem.olean" "$stem.lean"
    if ($LASTEXITCODE -ne 0) { throw "Lean check failed for $stem" }
}
```
