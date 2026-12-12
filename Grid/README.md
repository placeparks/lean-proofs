# How large must integer test inputs be?

[Hannan Shoukat](https://orcid.org/0009-0007-8885-691X) | Computational note for review, 12 December 2026 | [CC BY 4.0 for the text](https://creativecommons.org/licenses/by/4.0/)

OpenAI Codex derived this result, wrote the note and program, and ran the computation after the [version 4 preprint](https://doi.org/10.5281/zenodo.25130381). No claim of priority or independent peer review.

## Claim

For each n from 5 to 10, consider every canonical non-ANN original P and every distinct canonical competitor Q. Use the preprint's unrestricted definition of non-ANN. Let K(n) be the least integer K such that every such pair has a positive nonincreasing integer input with largest entry at most K and J(Q) > J(P). Here J is the range of the three sums. Then K(n) = 2n - 7.

| n | Eligible ordered pairs | K(n) | Pairs left at K(n)-1 | Pairs left at K(n) |
|---|---:|---:|---:|---:|
| 5 | 24 | 3 | 1 | 0 |
| 6 | 534 | 5 | 1 | 0 |
| 7 | 7,500 | 7 | 1 | 0 |
| 8 | 96,500 | 9 | 1 | 0 |
| 9 | 1,118,880 | 11 | 1 | 0 |
| 10 | 12,025,081 | 13 | 1 | 0 |

At n=4 there are no eligible originals. From n=11 onward a genuine dominated example prevents any finite K from eliminating all pairs.

If weights may be zero, the minimum drops to $n-3$ for $5\le n\le10$. A separate [two-prefix audit](PrefixAudit.md) proves necessity using the same last pair below and checks sufficiency in [standard Python](prefix_audit.py) without using the Lean witness tables.

## Why the last pair survives

For any n >= 5 set m = n - 4. Write the input as (a,b, x_3,...,x_{n-2}, c,t) and let d be the sum of the m middle entries. The common initial assignments are A, B, then m copies of C. Finish P with C,B and Q with B,C. Thus

- P has sums (a,b+t,d+c).
- Q has sums (a,b+c,d+t).

P is non-ANN. The all-ones input reverses A versus B and A versus C. For B versus C, use (2,2,2,2,1) when n=5 and all ones for n>=6.

The last two sums have a common midpoint h in both partitions. If their half-distance is s, the three-sum range is s + max(s, |a-h|), strictly increasing in s. This is the same midpoint calculation used in Hannan Shoukat's transfer argument. The difference between the squares of the two full distances, Q minus P, is

    ((b-d)+(c-t))^2 - ((b-d)-(c-t))^2 = 4(b-d)(c-t).

Consequently Q is strictly worse exactly when b>d and c>t. On positive integer inputs this requires c>=2, d>=2m, and a>=b>=2m+1. Conversely take a=b=2m+1, all entries from position 3 through n-1 equal to 2, and t=1. Writing k=2m+1, P has sums (k,k+1,k) and Q has (k,k+2,k-1). Their ranges are 1 and 3. The least maximum entry exposing this particular pair is therefore 2m+1 = 2n-7 for every n>=5.

For n=10 the explicit input is (13,13,2,2,2,2,2,2,2,1). For n>=11 the pair-specific statement still holds, even though the all-pairs statement fails.

## Computational upper bound

In this directory run [`python grid_check.py`](grid_check.py) with Python 3.10+ and NumPy. Compare with [`grid_log.txt`](grid_log.txt). The program has no project imports and reads no witness tables. It builds restricted growth words starting at zero, introducing only the next unused block name. Each three-block partition occurs once. The checked count is (3^n - 3*2^n + 3)/6 by inclusion-exclusion.

For each earlier/later block pair, a prefix with a smaller earlier count is necessary and sufficient for a reversal. Necessity follows by writing a decreasing input as a nonnegative combination of prefix indicators. Sufficiency follows by multiplying the prefix indicator by n+1 and adding one everywhere. The three witnesses may differ.

For each maximum k the program enumerates sorted positive integer tails with entries at most k. Inputs with common divisor greater than one are redundant by homogeneity. Each test directly computes the block sums and discards only pairs for which the competitor has strictly greater range. Termination at zero survivors proves the upper bound. All sums are at most 400 within the program's search cap. The program stops as soon as the last pair is eliminated and need not finish the final grid.

This finite upper bound relies on the attached Python/NumPy computation. The preprint's Lean theorem concerns the original threshold and does not certify this sharper grid claim.
