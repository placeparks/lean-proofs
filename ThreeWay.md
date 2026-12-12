# The smallest dominated non-ANN three-way partition has 11 items

**Version 5** · [DOI 10.5281/zenodo.25132088](https://doi.org/10.5281/zenodo.25132088) · [Revised manuscript](output/pdf/ThreeWay-v5.pdf) · [Response to the aiXiv agent report and verification instructions](ThreeWayV5/README.md) · [Citation](ThreeWayV5/ThreeWay-v5.bib)

The revision explains the finite exclusion, adds worked examples and separates the integer and encoded-real results. The proofs are unchanged. The earlier DOI below identifies version 4.

[Hannan Shoukat](https://orcid.org/0009-0007-8885-691X) · 12 December 2026 · Version 4 · [DOI 10.5281/zenodo.25130381](https://doi.org/10.5281/zenodo.25130381) · [PDF](output/pdf/ThreeWay.pdf) · [BibTeX](ThreeWay.bib) · [Code](https://github.com/placeparks/lean-proofs/tree/three-way-v4) · [Review thread](https://github.com/placeparks/lean-proofs/issues/2)

Unrefereed preprint. Shoukat proved that the midpoint weight is forced and proposed two ways to extend the eleven-item example while controlling group sizes. OpenAI Codex found the original example and helped derive, write and formalize the proofs. [Contributions and scope](#contributions-and-scope) · [PDF license](https://creativecommons.org/licenses/by/4.0/)

**Result.** A dominated non-ANN partition exists exactly when $n\ge11$ in the domain $n\ge4$. This includes sizes 13 to 16, asked about in [F. Cameron’s follow-up](https://math.stackexchange.com/questions/5137610#comment11112913_5137610). For the specific starting partition below, [one continuation](ThreeWayAAB.md) attains the least possible uniform gap in group sizes from item 12 onward.

[The original conjecture](https://math.stackexchange.com/questions/5137610) already had [vengy’s 17-item counterexample](https://math.stackexchange.com/questions/5137610#comment11110453_5137610). The question reports computational checks through 12. We use the definition by range comparison over all inputs. The single-difference test discussed there is sufficient and can miss examples. Our competitor is ANN because $Y\ge Z$ throughout.

[Zenodo](https://zenodo.org/records/25130381) · [Diderot revision](https://projectdiderot.com/papers/45efd82f-8987-4756-af73-68af215a6869) · [aiXiv review](https://aixiv.science/abs/aixiv.261212.000003) · [GitHub release](https://github.com/placeparks/lean-proofs/releases/tag/three-way-v4)

The expanded finite-exclusion guide below explains the checks behind §4 of the archived manuscript. A separate [post-publication note](Grid/README.md) studies how large the integer test inputs must be. Its computational bound is outside the Lean theorem.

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

These audit details expand §4 of version 4. The theorem, computations and published PDF are unchanged. For each ordered pair $(P,Q)$ that could satisfy the definition, it suffices to exhibit **one** positive ordered input $x$ with $J(Q,x)>J(P,x)$. Different pairs may use different inputs.

### Which pairs must be tested?

Label blocks $0,1,2$ in order of first appearance. Every partition has exactly one such word. It starts with $0$, contains both $1$ and $2$, and the first $1$ precedes the first $2$. As a count check, inclusion–exclusion gives $M_n=(3^n-3\cdot 2^n+3)/6$ words. The numerator counts assignments using every label and each partition has six labelings.

Let $c_i(P,k)$ count occurrences of $i$ among the first $k$ letters. The difference between the sums of blocks $i$ and $j$ is

$$
\sum_{k=1}^n (x_k-x_{k+1})\big(c_i(P,k)-c_j(P,k)\big),\qquad x_{n+1}=0.
$$

A negative difference requires $c_i(P,k)<c_j(P,k)$ for some $k$. Conversely, let $e_k$ have ones in positions $1$ through $k$ and zeros elsewhere. On $(n+1)e_k+\mathbf{1}$ the difference is at most $-(n+1)+n<0$. Retain $P$ if this prefix test succeeds for **each** of $(0,1),(0,2),(1,2)$, possibly at different prefixes. If $E_n$ originals pass, the initial list contains $E_n(M_n-1)$ ordered pairs. The competitor $Q$ can be **any** other canonical word, including an ANN partition.

### How a pair is excluded

For $r=1,\ldots,9$ take the nondecreasing tuples $1\le k_1\le\cdots\le k_r\le n$, allowing repetitions. There are $\binom{n+r-1}{r}$ such tuples. For $u=e_{k_1}+\cdots+e_{k_r}$ the three block sums of a word $W$ are $s_i(W)=\sum_{t=1}^r c_i(W,k_t)$. Write $R(W)=\max_i s_i(W)-\min_i s_i(W)$. Keep exactly those remaining pairs with $R(Q)\le R(P)$, including ties.

If a pair is removed, the integer gap $R(Q)-R(P)$ is at least one. The paper scales $u$ by $2n+1$ and adds one to each entry to obtain strictly positive weights. The Lean tables use the common factor $21\ge 2n+1$ throughout. For $x=21u+\mathbf{1}$ every block sum increases over its scaled value by the block size, between $0$ and $n$. Both the maximum and the minimum therefore increase by amounts in $[0,n]$. Thus $|J(W,x)-21R(W)|\le n$ and

$$
J(Q,x)-J(P,x)\ge 21-2n\ge 1 \qquad (4\le n\le10).
$$

**Example at size five.** Only $P=01221$ passes the reversal test. Of its 24 competitors, five survive all single prefixes. The input $e_2+e_4=(2,2,1,1,0)$ gives $P$ three sums of 2 and gives each of $01201,01202,01210,01212$ range 2. For the last competitor $01220$, use $e_1+e_5=(2,1,1,1,1)$. Its sums are $(3,1,2)$ against $(2,2,2)$ for $P$. The scaling above works for both inputs.

### Reproducing the counts

Run [`python partition_inputs.py`](partition_inputs.py) with Python 3.10 or later and assertions enabled. For $r=1,2$ each original stores its remaining competitors as a bit mask. The program groups words by range and removes the union of groups with strictly larger range than the original. From $r=3$ it lists the remaining pairs explicitly and performs the same comparison. A run can stop as soon as no pair remains.

| Size $n$ | Words $M_n$ | Originals $E_n$ | Initial pairs | Test rows in Lean | Surviving pairs |
|---:|---:|---:|---:|---:|---:|
| 4 | 6 | 0 | 0 | 0 | 0 |
| 5 | 25 | 1 | 24 | 6 | 0 |
| 6 | 90 | 6 | 534 | 16 | 0 |
| 7 | 301 | 25 | 7,500 | 31 | 0 |
| 8 | 966 | 100 | 96,500 | 63 | 0 |
| 9 | 3,025 | 370 | 1,118,880 | 106 | 0 |
| 10 | 9,330 | 1,289 | 12,025,081 | 181 | 0 |

At size 10 the numbers remaining after sums of one through seven prefixes are 874,935, 74,899, 8,251, 1,022, 109, 11 and 0. The script prints `Excluded all pairs at 10` when it empties the list during the last round. A surviving pair would be inconclusive. The argument succeeds because every pair has an explicit violation.

For a shorter replay, [ThreeWay.lean](ThreeWay.lean) provides the positive test rows directly in `tests4` through `tests10`. Ignore the leading zero reserved for index 0. For each valid word compute its vector of ranges on these rows. The `check` function verifies for every eligible $P$ and every valid $Q$ that either the words coincide or at least one coordinate of the vector for $Q$ is strictly greater than the corresponding coordinate for $P$. The theorem `exclude` uses coverage of the word list, necessity of the reversal tests and validity of the retained inputs to rule out domination. This replay needs no assumption about how the rows were selected. The [Lean verification notes](#lean-4-verification) describe the use of native evaluation.

## Why the distinction matters

The question also gives a sufficient test that bounds each directed difference by a single fixed original directed difference. Averaging allows more possibilities. On prefix 11, $Y-X=1$ and the only original differences at least 1 are $B-A$, $C-A$ and $C-B$. On prefix 3 these are respectively -1, -2 and -1, while $Y-X=0$. Thus no single original difference can bound $Y-X$ on all inputs.

Equivalently, give the first three items weight 4 and the rest weight 1. The three candidate differences become $-2,-2,0$ while $Y-X=1$. This positive input and the all-ones input suffice to rule out all six choices.

The optional `python partition_masks.py` checks the single-difference test through size 16. It maintains six sets of possible bounds, intersecting them with those valid at each new prefix. Identical count triples, reversal flags, distinctness flag and sets have identical possible futures. The pruning routine ignores future additions to the first block when testing whether all missing reversals are attainable, since deleting such additions can only help those reversals. The test finds no example through 16.

The independent discovery script `python partition_search.py` allows convex combinations of signed differences. It clips the hexagon of coefficients of $(A-C,B-C)$ against each prefix inequality using integer homogeneous coordinates. The elementary upper bound and finite lower bound above do not depend on this search.

## Why the midpoint is forced

Write $V(λ)=λA+(1-λ)C-B$. We seek a single weight in $[0,1]$ such that both $Y-X$ and $Y-Z$ are bounded above by $V(λ)$ on every prefix of the eleven-item construction. The eleven-row table proves sufficiency at $λ=1/2$.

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

**Lean 4.19.0.** [ThreeWayMidpoint.lean](ThreeWayMidpoint.lean) checks the exact equality rows, Proposition 1 for rational weights and the necessity in Proposition 2 for rational coefficients. The arguments above apply to real coefficients. These additional checks use no native evaluation.

## Balanced continuations

**Proposition 3.** Keep the eleven assignments above and append XYZ repeatedly to the competitor. In the original, append AAB once, then repeat ACB. At every length $n\ge12$ the original remains non-ANN and dominated. Its group sizes differ by at most three, and the competitor's by at most one. Three is the best uniform bound from item 12 onward for this fixed starting partition.

**Proof.** First consider [repeating ACB immediately](ThreeWayACB.md). At lengths 12 and 13 the values of $(U,V)$ on prefixes are $(0,3/2)$ and $(0,2)$. The corresponding triples $(X-Z,Y-X,Y-Z)$ are $(0,0,0)$ and $(0,1,1)$. All four tests pass. Each full triple adds one to every count, so the tests repeat with period three.

Shoukat's [AAB opening](ThreeWayAAB.md) changes only item 13, moving weight $w=x_{13}$ from C to A whenever that item is present. This increases $U$ by $w$ and preserves $V$ because $A+C$ is unchanged. The competitor is unchanged, so all four inequalities survive.

| Length | Original counts | Competitor counts | Original gap | Competitor gap |
|---:|---|---|---:|---:|
| 12 | 3, 3, 6 | 4, 4, 4 | 3 | 0 |
| 13 | 4, 3, 6 | 4, 5, 4 | 3 | 1 |
| 14 | 4, 4, 6 | 4, 5, 5 | 2 | 1 |
| 15 | 5, 4, 6 | 5, 5, 5 | 2 | 0 |
| 16 | 5, 4, 7 | 5, 6, 5 | 3 | 1 |
| 17 | 5, 5, 7 | 5, 6, 6 | 2 | 1 |

The gaps repeat from row 14. For all three reversals, give the first eleven items weight 3 and the rest weight 1. At lengths 12, 13 and 14 the sums are $(7,9,18)$, $(8,9,18)$ and $(8,10,18)$. Each complete ACB adds one to every sum. Either partial triple preserves $A<B<C$ as well.

For any extension of this starting assignment, C already contains six items. At length 12 or 13, A and B contain at most seven between them. One has at most three items, proving the lower bound. This optimality concerns group sizes with the first eleven assignments fixed. The comparison of weighted spreads still holds for every admissible input.

## Contributions and scope

Hannan Shoukat supplied the continuous-transfer argument and the proof of Proposition 1 in response to questions and prefix data from OpenAI Codex. He compared alternatives for item 13, proposed repeating ACB and then proposed AAB followed by ACB, computing the improved counts at lengths 13 and 14. Codex found the eleven-item example, developed the threshold proof, suggested the balance questions, derived Proposition 2 and the general proof and lower bound for Proposition 3, and wrote the programs, Lean files and manuscript.

**Prior work.** [Zhang, Mouratidis and Pang (2011)](https://ijcai.org/proceedings/2011/122) study balancing given numbers by cardinality and sum. [Epstein et al. (2022)](https://arxiv.org/abs/2201.05113) study scheduling with cardinality limits and a makespan objective. Here the assignments must compare in spread simultaneously for every ordered input. A search on 12 December 2026 of the original thread, indexed web and arXiv by title, non-ANN terminology, assignments and related scheduling terms found no earlier match for this continuation or the exact midpoint argument. Priority is unconfirmed.

## Lean 4 verification

[Version 1](https://github.com/placeparks/lean-proofs/tree/three-way-v1) contains the initial note and Python checks. [Version 2](https://github.com/placeparks/lean-proofs/tree/three-way-v2) added Lean proofs. [Version 3](https://github.com/placeparks/lean-proofs/tree/three-way-v3) added the midpoint results and corrected the single-difference example using prefixes 11 and 3. Version 4 adds both balanced continuations. The threshold proof is unchanged. [Continuous verification](https://github.com/placeparks/lean-proofs/actions/workflows/three-way.yml) runs the Python checks and all five Lean files.

- [ThreeWayACB.lean](ThreeWayACB.lean) checks the periodic ACB construction. [ThreeWayAAB.lean](ThreeWayAAB.lean) checks the exact spreads in `prefixChecks`, the result at all lengths in `allSizes`, and optimality for this start in `sharp`. These proofs do not use native evaluation.

- [ThreeWay.lean](ThreeWay.lean) proves `ThreeWay.threshold` for every natural size. Words are stored in reverse so adding the last item is a list constructor. The order of first occurrences fixes block names. A counterexample requires distinct partitions, three reversals and domination on every positive decreasing or tied integer input.
- `ThreeWay.upper` proves existence by induction, using the linear certificate on all prefixes. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`.
- For the lower bound, `rev_ok` proves that a reversal requires a reversed prefix count. The checker enumerates all words of the specified length, filters by validity, and tests competing ranges on explicit positive ordered inputs. The tables retain useful tests from the Python enumeration, scaled by 21 with 1 added to each item. Each row starts with an unused zero for one-based indexing. Lean checks input validity and coverage. The finite evaluation uses `native_decide`, so the threshold theorems also depend on `Lean.ofReduceBool` and trust Lean's compiler.
- [ThreeWayReal.lean](ThreeWayReal.lean) proves `ThreeWay.realThreshold` using a project-specific representation of positive real inputs. It does not import Mathlib. The bridge to ordinary real notation is explained below.

### Interpreting the binary representation

At precision $m$, an item with numerator $d$ lies in the closed interval $[d/2^m,(d+1)/2^m]$. The next numerator is $2d$ or $2d+1$. These nested intervals determine a unique limit. The numerators are weakly decreasing across items and eventually positive for every item. Conversely every positive ordered real input has such a representation by taking floors after multiplying by $2^m$.

In units of $2^{-m}$ each block sum has error at most $n$, so a range has error at most $2n$. Equal limiting quantities have bounded difference in these units. A positive limiting difference eventually exceeds every fixed error budget. This explains `strict` for block sums and ranges, including ties and the two expansions of dyadic numbers. Lean proves that a strict violation has an integer witness by taking a sufficiently fine precision. In the other direction multiplying integers by $2^m$ gives an exact binary representation. The nested-interval interpretation is a written argument. The formal theorem quantifies directly over the digit sequences.

### Reproduction

From the repository root with Lean 4.19.0 on the path, run the following in a POSIX shell.

```sh
export LEAN_PATH=.
lean -DwarningAsError=true -o ThreeWay.olean ThreeWay.lean
lean -DwarningAsError=true -o ThreeWayReal.olean ThreeWayReal.lean
lean -DwarningAsError=true ThreeWayMidpoint.lean
lean -DwarningAsError=true -o ThreeWayACB.olean ThreeWayACB.lean
lean -DwarningAsError=true ThreeWayAAB.lean
python3 partition_inputs.py
python3 partition_extensions.py
```

In PowerShell set `$env:LEAN_PATH='.'` in place of the export and use `python` for both Python commands.
