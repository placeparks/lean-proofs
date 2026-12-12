# The smallest dominated non-ANN three-way partition has 11 items

[@placeparks](https://github.com/placeparks) · 12 December 2026 · Version 1 · [PDF](output/pdf/ThreeWay.pdf) · [Verification code](partition_inputs.py)

Unrefereed research note. OpenAI Codex found the construction, developed the proof, wrote the programs and drafted the text. The computational lower bound has not been formalized in Lean. Independent checks and corrections are welcome through [GitHub Issues](https://github.com/placeparks/lean-proofs/issues).

**We solve the smaller-size problem raised in [F Cameron’s follow-up on 18 August 2026](https://math.stackexchange.com/questions/5137610#comment11112913_5137610).** Counterexamples exist for all four sizes 13, 14, 15 and 16. More generally they exist exactly when $n\ge11$ in the stated domain $n\ge4$.

[The original conjecture](https://math.stackexchange.com/questions/5137610) already had [vengy’s 17-item counterexample](https://math.stackexchange.com/questions/5137610#comment11110453_5137610). The question reports checks through 12. We found no prior solution for the smaller sizes in the thread or in web searches by title, question ID, author and terminology. Priority remains subject to review.

## Statement

For $x_1\ge\cdots\ge x_n>0$, split the indices into three nonempty blocks ordered by first appearance. Write $J$ for the largest block sum minus the smallest. A partition is non-ANN if, for each earlier and later block, some allowed input makes the earlier sum smaller. A distinct partition dominates it if its $J$ is at most the original $J$ on every allowed input.

## Proof of existence

Each letter assigns the next item to a block. Use the same letters for block sums.

| Partition | Assignment |
|---|---|
| Original | A A B C C C C C B C B |
| Dominating | X Y Z X Y Z Y X Z Y Z |

Every ordered input is a nonnegative combination of prefix indicators, with coefficients $x_k-x_{k+1}$ where $x_{n+1}=0$. Thus linear inequalities can be checked on prefixes. Strict violations on a prefix persist after adding a sufficiently small positive constant to every entry.

The original is non-ANN since its final counts are $(2,3,6)$. Define $U=A-B$ and $V=(A+C)/2-B$. Both are at most the original $J$, since $V$ averages two signed differences. Here is the entire check on prefix indicators.

| Prefix length | U | 2V | X−Z | Y−X | Y−Z |
|---:|---:|---:|---:|---:|---:|
|1|1|1|1|0|0|
|2|2|2|1|0|1|
|3|1|0|0|0|0|
|4|1|1|1|0|0|
|5|1|2|1|0|1|
|6|1|3|0|0|0|
|7|1|4|0|1|1|
|8|1|5|1|0|1|
|9|0|3|0|0|0|
|10|0|4|0|1|1|
|11|−1|2|−1|1|0|

Consequently $Y\ge Z$, $X-Z\le U$, $Y-X\le V$ and $Y-Z\le V$. Since $Y\ge Z$, the new range is exactly $\max(X-Z,Y-X,Y-Z)$. This proves domination for every input. On all ones the range falls from 4 to 1.

**Extension to every larger size.** Append repeated ACC to the first word and repeated XYZ to the second, stopping at any length. After the first appended letter $U\ge0$ forever and $V$ increases by $1/2$ per letter. On the new prefixes the triples $(X-Z,Y-X,Y-Z)$ cycle through $(0,0,0),(0,1,1),(-1,1,0)$. All inequalities persist. The prefix of length 11 still witnesses all three reversals.

## Why smaller sizes are impossible

Run [`python partition_inputs.py`](partition_inputs.py) with Python 3.10 or later and assertions enabled. The program enumerates every word starting in 0 with 1 appearing before 2 and all three symbols present. It keeps each original having a strict reversal for every pair on some prefix. The prefix decomposition proves this filter exact.

For each original it starts with every distinct competitor and discards a competitor whenever its range is strictly larger on a sum of prefix indicators. These are integer test vectors. To remove trailing zeros multiply the vector by $2n+1$ and add one to every coordinate. Each range then differs from its scaled value by at most $n$, preserving the strict violation.

| Size | All partitions | Non-ANN originals | Surviving pairs |
|---:|---:|---:|---:|
|4|6|0|0|
|5|25|1|0|
|6|90|6|0|
|7|301|25|0|
|8|966|100|0|
|9|3025|370|0|
|10|9330|1289|0|

At size 10 the survivor counts after sums of one through seven prefixes are 874935, 74899, 8251, 1022, 109, 11 and 0. Only explicit violations are used. No assumption that these tests suffice in general is needed.

## Why the distinction matters

The question also gives a sufficient test that bounds each directed difference by a single fixed original directed difference. Averaging allows more possibilities. For instance, to bound $Y-X$ on prefix 11 only $C-A$ or $C-B$ could work, but they fail on prefixes 1 and 2 respectively.

The optional `python partition_masks.py` checks the single-difference test through size 16. It maintains six sets of possible bounds, intersecting them with those valid at each new prefix. Identical count triples, reversal flags, distinctness flag and sets have identical possible futures. The pruning routine ignores future additions to the first block when testing whether all missing reversals are attainable, since deleting such additions can only help those reversals. The test finds no example through 16.

The independent discovery script `python partition_search.py` allows convex combinations of signed differences. It clips the hexagon of coefficients of $(A-C,B-C)$ against each prefix inequality using integer homogeneous coordinates. The elementary upper bound and finite lower bound above do not depend on this search.
