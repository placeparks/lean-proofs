# How long do nearby Collatz paths stay apart?

Research notes by [Hannan Shoukat](https://orcid.org/0009-0007-8885-691X) with OpenAI Codex assistance · 12 December 2026

[Research supplement, v1](Supplement.md) · [Reproduction](Supplement.md#reproduction) · [AI disclosure and CC BY 4.0 for prose](Supplement.md#authorship-and-reuse)

**At 4,097 bits, four of the 2,500 sampled pairs disagreed on the 32,776-step test. Three of those pairs still had disjoint paths at the deadline. By 33,433 steps all four pairs had shared a value.** These are finite observations. The experiment does not decide whether all positive integers reach 1.

## What was counted

Use ordinary steps, halving even integers and sending odd integers to $3n+1$. Time zero includes the starting value. At level $j$ choose $x$ uniformly from $[2^j,2^{j+1})$ and independently choose $h$ uniformly from $1$ through $2^{\lfloor j/2\rfloor}$. Set $y=x+h$ and $b=j+1$. A pair crossing the upper boundary contributes zero to every count and remains in the denominator.

* **Disagree** means exactly one path has visited 1 by $B=8b$.
* **$Q_L$** counts the disagreeing pairs whose paths have no common value through $T=Lb$ steps on each path. They can visit a common value at different times. Equivalently, at least one hits by $B$ and they stay apart through $T$, since two hits would give a meeting at 1.

[The analytic draft, §6](SiblingLoss.md#6-a-bound-for-pairs-that-remain-separated) uses the interval $(2^j,2^{j+1}]$ instead. Moving one endpoint changes the probability by $O(2^{-j})$. That draft proposes an upper bound in terms of the two individual rates of success by $B$ and failure by $T$. It leaves open how quickly $Q_L$ decays.

## Observations

Counts in [the recorded sample](separation.jsonl), with a total of 70,500 draws. Only the 19-bit row had any crossings, eight in total. The last column changes the odd step to $3n-1$ on exactly the same inputs as a comparison. No claim about infinite paths follows for either map.

| Bits | Draws | Disagree | $Q_8$ | $Q_{10}$ | $Q_{12}$ | $Q_{16}$ | $3n-1$ comparison $Q_{16}$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 19 | 10,000 | 4,412 | 3,282 | 1,331 | 437 | 33 | 3,780 |
| 33 | 10,000 | 3,943 | 2,946 | 916 | 264 | 19 | 3,398 |
| 65 | 10,000 | 3,622 | 2,950 | 563 | 73 | 0 | 3,104 |
| 129 | 10,000 | 3,326 | 2,816 | 212 | 7 | 0 | 2,930 |
| 257 | 10,000 | 2,512 | 2,205 | 35 | 0 | 0 | 2,857 |
| 513 | 8,000 | 1,272 | 1,152 | 1 | 0 | 0 | 2,338 |
| 1,025 | 6,000 | 356 | 323 | 0 | 0 | 0 | 1,728 |
| 2,049 | 4,000 | 58 | 51 | 0 | 0 | 0 | 1,175 |
| 4,097 | 2,500 | 4 | 3 | 0 | 0 | 0 | 656 |

For a small-scale benchmark, [exhaustive counting](check_meetings.py) at 19 bits gives 134,086,400 pairs in the same interval. Of these, 59,154,772 disagree and 44,166,457 stay apart through 152 steps. Including crossings at zero weight gives $44{,}166{,}457/134{,}217{,}728$, about 32.91%, compared with 32.82% in the sample.

## Replaying the four disagreements

The [independent replay](check_sample.py) tests all 5,000 starts of the largest $3n+1$ sample using division by the complete power of two. It builds literal paths for the four disagreements and minimizes the larger of the two first visit times over their common values. This is the least shared deadline, even when the visits are at different times.

| Draw, starting at 1 | First 1 from $x$ | First 1 from $y$ | Least shared deadline |
|---:|---:|---:|---:|
| 733 | 29,789 | 32,904 | 32,896 |
| 1,200 | 28,737 | 33,452 | 33,433 |
| 1,381 | 31,539 | 32,958 | 32,947 |
| 2,160 | 32,849 | 28,483 | 32,744 |

Draw 2,160 illustrates the distinction. One start missed the test by 73 steps, yet the two paths had already shared a value 32 steps before the deadline.

## Why the fast test works

Swap the names if needed so $x\ge4$ first hits 1 at $a\le B$ and $y$ misses by $B$. Let $C$ denote the ordinary map. If $y$ also hits by $T$, both paths contain 1. Otherwise any meeting forces $C^T(y)$ to be on the prefix of $x$ before its first 1. Following both paths forward proves this unless the continuation is already in the cycle. Even then $x$ visited 4 and 2 before its first 1, and $C^T(y)$ cannot be 1.

If $y$ first hits at $c>T$, the only possible position on that prefix must have $c-T$ steps left. Thus they meet by $T$ on each path exactly when

$$
 c-T\le a \qquad\text{and}\qquad C^{a-(c-T)}(x)=C^T(y).
$$

A path still missing at $T+a$ cannot have met the successful path. This makes a search through $24b$ steps sufficient for every reported cutoff, including if a first visit never occurs. [Deadline.lean](Deadline.lean) proves these three rules for ordinary $3n+1$ in `endpoint_rule`, `aligned_rule` and `cutoff_rule`. The comparison map has cycle $1,2$ and needs only the previous visit to 2. The Lean result covers $3n+1$ only.

## Reproduction

From the repository root using Lean 4.19 and Python 3.13, run

    lean -DwarningAsError=true Climb/Deadline.lean
    python Climb/check_meetings.py 18
    python Climb/sample_separation.py
    python Climb/check_sample.py

[The sampler](sample_separation.py) uses a fresh Python random generator at each level, seeded with $20261212\cdot2^{32}+j$. Its 12-step lookup table tracks the number of ordinary steps exactly. During a first-hit search it takes a whole block only above $2^{12}$, where 12 halvings cannot reach 1. Before sampling, 960 small cases across both signs are checked against explicit set intersections. Passing a level such as 4096 on the command line restricts the sampler to that row.

The scripts verify finite computations. They do not certify the external analytic estimates or the asymptotic argument. The remaining problem is an upper estimate that applies across arbitrarily large levels and suffices for the weighted sum in [the window criterion](Windows.md#result).
