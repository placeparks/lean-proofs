# Two prefixes suffice to check the three-way exclusion through ten items

[Hannan Shoukat](https://orcid.org/0009-0007-8885-691X) · Computational supplement, 12 December 2026 · [CC BY 4.0 for the text](https://creativecommons.org/licenses/by/4.0/)

For each size $5\le n\le10$, take every non-ANN partition $P$ and every distinct three-block competitor $Q$. Let $J$ be the largest block sum minus the smallest. The least integer $K$ for which **every such pair** has a nonincreasing **nonnegative** integer input $u$ with $u_1\le K$ and $J(Q,u)>J(P,u)$ is

$$
K_0(n)=n-3.
$$

The witness can depend on the pair. For **strictly positive** integer inputs the [separate grid computation](README.md) gives $K_+(n)=2n-7$. At size ten the two bounds are 7 and 13. At size four there is no eligible $P$. From eleven onward the [dominated example](https://doi.org/10.5281/zenodo.25132088) precludes a universal exclusion test even when zeros are allowed, by continuity.

## Why the bound is necessary

Use the [last pair from the positive grid](README.md#why-the-last-pair-survives). Put $m=n-4$ and take $P=ABC^mCB$ and $Q=ABC^mBC$, where the power means repetition. On all ones, $A$ is smaller than both other sums in $P$. The inequality $B<C$ also holds except when $n=5$, where $(2,2,2,2,1)$ witnesses it.

Write the input as $(a,b,x_3,\ldots,x_{n-2},c,t)$ and the middle sum as $d=x_3+\cdots+x_{n-2}$. The sums are $(a,b+t,d+c)$ and $(a,b+c,d+t)$. In both triples the last two entries have the same midpoint $h$. At half-distance $s$ from $h$, the spread is $s+\max(s,|a-h|)$, strictly increasing in $s$. The change in the squared distance between the last two sums is

$$
(b-d+c-t)^2-(b-d-c+t)^2=4(b-d)(c-t).
$$

Thus a violation requires $c>t$ and $b>d$. Since $t\ge0$ and the weights are integral, $c\ge1$ and $a\ge b\ge d+1\ge m+1=n-3$. Equality is attained for this pair by taking $a=b=m+1$, then $m+1$ ones and a final zero. The two spreads are 0 and 2.

## Why the bound suffices

Label blocks in order of first appearance. For each pair of labels $i<j$, a reversal means some positive ordered input makes block $i$ smaller than $j$. This happens exactly when a prefix contains fewer copies of $i$ than $j$. Indeed, ordered inputs are nonnegative combinations of prefix indicators $e_r$ with coefficients $x_r-x_{r+1}$, taking $x_{n+1}=0$. A reversed prefix gives a positive witness $(n+1)e_r+\mathbf{1}$. Test all three pairs separately to identify the eligible originals.

The [audit program](prefix_audit.py) enumerates all ternary words, retaining only canonical assignments using all three labels. For every eligible original it keeps a bit for every other assignment, including ANN competitors. It tests the following family.

- At $k=0$, test each $e_i$.
- For $1\le k\le n-4$, test $e_i+k e_j$ for distinct $i,j$ from 1 to $n$. At $k=1$ take only $i<j$ to avoid duplicates.

Every input has maximum at most $n-3$. For each input, the program adds prefix counts to obtain the three sums and groups words by spread. The cumulative union through spread $r$ contains exactly the competitors with spread at most $r$. Intersect each original's bitset with the union through its own spread. A missing bit therefore certifies a strict violation on some test. Empty bitsets prove sufficiency for these sizes.

Run `python -B Grid/prefix_audit.py` from the repository root with Python 3.10 or later. Only the standard library is needed.

| $n$ | Eligible pairs | Tests | Remaining pairs after each $k$, starting at 0 |
|---:|---:|---:|---|
| 5 | 24 | 15 | 5, 0 |
| 6 | 534 | 51 | 108, 11, 0 |
| 7 | 7,500 | 112 | 1,007, 98, 8, 0 |
| 8 | 96,500 | 204 | 10,180, 1,056, 113, 9, 0 |
| 9 | 1,118,880 | 333 | 101,060, 8,542, 774, 95, 10, 0 |
| 10 | 12,025,081 | 505 | 874,935, 74,899, 8,259, 1,022, 109, 11, 0 |

At $n=10$, the 8,259 here differs from the 8,251 in the paper because its third round also tests sums of three distinct prefixes.

## Scope of the check

To recover positive witnesses for the original threshold, use $x=21u+\mathbf{1}$. Each spread changes from its scaled value by at most $n$, so the integer gap remains at least $21-2n\ge1$. This conversion does not establish the sharp positive bound.

OpenAI Codex found the two-prefix family, adapted the lower bound, wrote the program and note, and ran the checks. This implementation reads no Lean witness tables or discovery code. The new finite bound relies on computation and is outside the published Lean theorem. Independent human review and priority assessment remain open.
