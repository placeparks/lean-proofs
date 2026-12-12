# A balanced continuation for the eleven-item example

Hannan Shoukat · Supplement to the [version 4 preprint](ThreeWay.md) · [Sharper continuation](ThreeWayAAB.md)

This extends the [version 2 construction](https://github.com/placeparks/lean-proofs/blob/three-way-v2/ThreeWay.md) for [F. Cameron’s question](https://math.stackexchange.com/questions/5137610/a-conjecture-concerning-three-way-number-partitioning). Priority and independent review are open.

## Claim

For each $n\ge 11$, take the first $n$ letters of these two infinite words.

```
P   A A B C C C C C B C B | A C B | A C B | ...
Q   X Y Z X Y Z Y X Z Y Z | X Y Z | X Y Z | ...
```

For every positive, nonincreasing input, the spread of the three sums for $Q$ is at most that for $P$. The original partition $P$ remains non-ANN. In addition, **the largest and smallest group sizes differ by at most four in $P$ and by at most one in $Q$**, uniformly in $n$. These last two bounds concern numbers of items. The earlier ACC continuation gives no additional items to B, so its group-size gap grows without bound.

## Why ACB works

Use each letter for the corresponding group sum. Set $U=A-B$ and $V=(A+C)/2-B$. The four tests in the [original proof](ThreeWay.md) are

$$
Y\ge Z,\quad X-Z\le U,\quad Y-X\le V,\quad Y-Z\le V.
$$

On a prefix indicator, the sums are simply counts. The first eleven rows are unchanged. Hannan’s calculation concerns row 13. After A, adding B would decrease $U$ from zero to $-1$ and $V$ from $3/2$ to $1/2$. Adding C keeps $U=0$ and raises $V$ to $2$.

| Items | P counts | Q counts | U | V | X−Z | Y−X | Y−Z |
|---:|---|---|---:|---:|---:|---:|---:|
| 11 | 2, 3, 6 | 3, 4, 4 | −1 | 1 | −1 | 1 | 0 |
| 12 | 3, 3, 6 | 4, 4, 4 | 0 | 3/2 | 0 | 0 | 0 |
| 13 | 3, 3, 7 | 4, 5, 4 | 0 | 2 | 0 | 1 | 1 |
| 14 | 3, 4, 7 | 4, 5, 5 | −1 | 1 | −1 | 1 | 0 |

Each complete triple adds one to every count. This preserves all differences, including $V$, since $(1+1)/2-1=0$. Every later row therefore repeats the tests of row 11, 12 or 13. Reading the spreads of the count triples gives the repeating sequences $4,3,4$ and $1,0,1$.

For arbitrary weights, let $e_k$ be one on the first $k$ positions and zero elsewhere. With $x_{n+1}=0$, write $x=\sum_{k=1}^n(x_k-x_{k+1})e_k$. Each of the four tests is linear and each coefficient is nonnegative, so all the tests hold on $x$. Because $Y\ge Z$, the spread for $Q$ is $\max(X-Z,Y-X,Y-Z)$. Each term is bounded by the spread for $P$, since $U$ is a signed difference and $V$ is the average of $A-B$ and $C-B$.

For a positive witness to the three reversals, take the first eleven weights equal to two and the rest equal to one. The first eleven give $(4,6,12)$. Every complete triple adds one to each entry. A partial triple adds either $(1,0,0)$ or $(1,0,1)$. In every case $A<B<C$.

## Verification and contributions

[ThreeWayACB.lean](ThreeWayACB.lean) proves the exact count spreads in `ThreeWay.ACB.prefixCounts` and the all-length result in `ThreeWay.ACB.allSizes`. It uses the integer definition and the project's binary representation from [ThreeWayReal.lean](ThreeWayReal.lean). The argument above covers usual real weights directly. Both new theorems report only `propext`, `Classical.choice` and `Quot.sound`. The earlier exclusion below 11 is a separate result using native evaluation.

Hannan Shoukat suggested giving A the next item, initially tried ABC, and computed the two alternatives for the next step. After a guided comparison, he proposed ACB. OpenAI Codex proposed the one-of-each research question, supplied the ABC counterexample and prompts, and wrote the general proof, Lean code and this note. The eleven-item seed and the four inequalities come from the earlier AI-assisted work.

To check locally with Lean 4.19.0, run these commands from the repository root in PowerShell.

```powershell
New-Item -ItemType Directory -Force -Path tmp/acb-check | Out-Null
$env:LEAN_PATH = (Resolve-Path -LiteralPath tmp/acb-check).Path
lean -DwarningAsError=true -o tmp/acb-check/ThreeWay.olean ThreeWay.lean
lean -DwarningAsError=true -o tmp/acb-check/ThreeWayReal.olean ThreeWayReal.lean
lean -DwarningAsError=true -o tmp/acb-check/ThreeWayACB.olean ThreeWayACB.lean
```
