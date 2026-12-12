# The smallest dominated non-ANN three-way partition has 11 items

[Hannan Shoukat](https://orcid.org/0009-0007-8885-691X) · [@placeparks](https://github.com/placeparks) · 12 December 2026 · Version 3 · [PDF](output/pdf/ThreeWay.pdf) · [BibTeX](ThreeWay.bib) · [Midpoint proof](ThreeWayMidpoint.lean) · [Code and data](https://github.com/placeparks/lean-proofs/tree/three-way-v3)

Unrefereed research note. OpenAI Codex found the original construction and wrote the original proof, programs and paper. The midpoint section details Hannan Shoukat’s contributions to this revision. Independent checks and corrections are welcome through [the review thread](https://github.com/placeparks/lean-proofs/issues/2).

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

Run [`python partition_inputs.py`](https://github.com/placeparks/lean-proofs/blob/three-way-v3/partition_inputs.py) with Python 3.10 or later and assertions enabled. The program enumerates every word starting in 0 with 1 appearing before 2 and all three symbols present. It keeps each original having a strict reversal for every pair on some prefix. The prefix decomposition proves this filter exact.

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

The question also gives a sufficient test that bounds each directed difference by a single fixed original directed difference. Averaging allows more possibilities. On prefix 11, $Y-X=1$ and the only original differences at least 1 are $B-A$, $C-A$ and $C-B$. On prefix 3 these are respectively -1, -2 and -1, while $Y-X=0$. Thus no single original difference can bound $Y-X$ on all inputs.

The optional `python partition_masks.py` checks the single-difference test through size 16. It maintains six sets of possible bounds, intersecting them with those valid at each new prefix. Identical count triples, reversal flags, distinctness flag and sets have identical possible futures. The pruning routine ignores future additions to the first block when testing whether all missing reversals are attainable, since deleting such additions can only help those reversals. The test finds no example through 16.

The independent discovery script `python partition_search.py` allows convex combinations of signed differences. It clips the hexagon of coefficients of $(A-C,B-C)$ against each prefix inequality using integer homogeneous coordinates. The elementary upper bound and finite lower bound above do not depend on this search.
## Why the midpoint is forced

Write $V(λ)=λA+(1-λ)C-B$. We seek a single weight in $[0,1]$ such that both $Y-X$ and $Y-Z$ are bounded above by $V(λ)$ on every prefix of the eleven-item construction. The table on page 1 proves sufficiency at $λ=1/2$.

**Proposition 1 (Hannan Shoukat).** The only such weight is $1/2$.

On prefix 2 the original counts are $(2,0,0)$ and $Y-Z=1$. Hence $1≤2λ$. Prefix 3 gives the same lower bound since the original counts are $(2,1,0)$ and both new differences vanish. On prefix 11 the counts are $(2,3,6)$ and $Y-X=1$, giving $1≤3-4λ$. Together these force $λ=1/2$.

At the midpoint, equality holds for $Y-X$ precisely on prefixes 3 and 11, and for $Y-Z$ precisely on prefixes 2, 3 and 5. Prefix 5 has $A=C=2$ and $B=1$, so its equality holds for every weight. There is no room to vary the weight, although many rows have strict slack.

## A stronger statement for linear bounds

**Proposition 2.** Let $F(A,B,C)=aA+bB+cC$ be a fixed linear form bounded above by the range of every nonnegative triple. If $Y-X≤F$ on all eleven prefixes, then $F=(A+C)/2-B$. Conversely, this form works for both differences.

**Proof.** Prefix 3 gives $F(2,1,0)≥0$. Prefix 11 gives $F(2,3,6)≥1$. Combining the two yields

$$1≤2F(2,1,0)+F(2,3,6)=F(6,5,6)≤1.$$

The last bound is the range of $(6,5,6)$. Thus $F(2,1,0)=0$ and $F(6,5,6)=1$. Now decompose $(6,5,6)$ as five copies of $(1,1,1)$ plus $(1,0,1)$. Their respective ranges are 0 and 1. Equality in the sum forces $F(1,1,1)=0$ and $F(1,0,1)=1$.

It follows that $a+c=1$, $b=-1$ and $2a+b=0$, so $a=c=1/2$. The converse follows from the prefix table and the fact that the midpoint form averages $A-B$ and $C-B$. This argument also covers every convex combination of the six signed differences. It establishes uniqueness of the resulting linear form under the stated universal range bound.

## Interpretation and verification

For ordered outer sums $A≥B≥C$, transferring $t$ from A to C gives range $s+\max(s,e)$, where $s=|(A-C)/2-t|$ and $e=|B-(A+C)/2|$. The moved values lie at distance $s$ on either side of their midpoint. Hence the minimum is $e$ at $t=(A-C)/2$. This continuous observation motivates the certificate. The discrete proof never assumes the block sums stay ordered.

**Contributions.** Hannan Shoukat supplied the continuous-transfer argument and the proof of Proposition 1 in response to a question and prefix data from OpenAI Codex. Codex derived Proposition 2, checked all equality cases and prepared the formalization and revised text. Priority has not been established.

**Lean 4.19.0.** ThreeWayMidpoint.lean checks the exact equality rows, Proposition 1 for rational weights and the necessity in Proposition 2 for rational coefficients. The arguments above apply to real coefficients. These additional checks use no native evaluation.

## Lean 4 verification

[Version 1](https://github.com/placeparks/lean-proofs/tree/three-way-v1) contains the initial note and Python checks. [Version 2](https://github.com/placeparks/lean-proofs/tree/three-way-v2) added author identification, a citation and the Lean proofs. Version 3 adds the midpoint results and corrects the single-difference example using prefixes 11 and 3. The threshold proof is unchanged. [Continuous verification](https://github.com/placeparks/lean-proofs/actions/workflows/three-way.yml) runs the Python checks and both Lean files.

- [ThreeWay.lean](https://github.com/placeparks/lean-proofs/blob/three-way-v3/ThreeWay.lean) proves `ThreeWay.threshold` for every natural size. Words are stored in reverse so adding the last item is a list constructor. The order of first occurrences fixes block names. A counterexample requires distinct partitions, three reversals and domination on every positive decreasing or tied integer input.
- `ThreeWay.upper` proves existence by induction, using the linear certificate on all prefixes. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`.
- For the lower bound, `rev_ok` proves that a reversal requires a reversed prefix count. The checker enumerates all words of the specified length, filters by validity, and tests competing ranges on explicit positive ordered inputs. The tables retain useful tests from the Python enumeration, scaled by 21 with 1 added to each item. Each row starts with an unused zero for one-based indexing. Lean checks input validity and coverage. The finite evaluation uses `native_decide`, so the threshold theorems also depend on `Lean.ofReduceBool` and trust Lean's compiler.
- [ThreeWayReal.lean](https://github.com/placeparks/lean-proofs/blob/three-way-v3/ThreeWayReal.lean) proves `ThreeWay.realThreshold` using a project-specific representation of positive real inputs. It does not import Mathlib. The bridge to ordinary real notation is explained below.

### Interpreting the binary representation

At precision $m$, an item with numerator $d$ lies in the closed interval $[d/2^m,(d+1)/2^m]$. The next numerator is $2d$ or $2d+1$. These nested intervals determine a unique limit. The numerators are weakly decreasing across items and eventually positive for every item. Conversely every positive ordered real input has such a representation by taking floors after multiplying by $2^m$.

In units of $2^{-m}$ each block sum has error at most $n$, so a range has error at most $2n$. Equal limiting quantities have bounded difference in these units. A positive limiting difference eventually exceeds every fixed error budget. This explains `strict` for block sums and ranges, including ties and the two expansions of dyadic numbers. Lean proves that a strict violation has an integer witness by taking a sufficiently fine precision. In the other direction multiplying integers by $2^m$ gives an exact binary representation. The nested-interval interpretation is a written argument. The formal theorem quantifies directly over the digit sequences.

### Reproduction

From the repository root with Lean 4.19.0 on the path, run the following in a POSIX shell.

```sh
export LEAN_PATH=.
lean -DwarningAsError=true -o ThreeWay.olean ThreeWay.lean
lean -DwarningAsError=true ThreeWayReal.lean
lean -DwarningAsError=true ThreeWayMidpoint.lean
python3 partition_inputs.py
```

In PowerShell set `$env:LEAN_PATH='.'` in place of the export and use `python` for the last command.
