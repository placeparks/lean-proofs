# Collatz losses that survive a much longer search

Research draft by [Hannan Shoukat](https://orcid.org/0009-0007-8885-691X) with OpenAI Codex assistance · 12 December 2026

[Research supplement, v1](Supplement.md) · [Reproduction](Supplement.md#reproduction) · [AI disclosure and CC BY 4.0 for prose](Supplement.md#authorship-and-reuse)

**Status.** The argument below uses the estimates in two earlier drafts and a joint mixing theorem. It needs independent review. [Delayed.lean](Delayed.lean) checks the deterministic meeting implications. The analytic argument and the Collatz conjecture are outside those Lean checks.

## Claim

Use the shortcut map $T(2n)=n$, $T(2n-1)=3n-1$ and first visit time $\tau$ to 1, with value infinity on failure. Sample $n$ uniformly on $I_i=(2^i,2^{i+1}]\cap\mathbb N$ and put $y=2n-1$. Define

$$
 U_i(A)=\Pr\{\tau(n)\le5i,\ \tau(y)>A(i+1)\}.
$$

Only the child's allowance changes. The original [paper 275](https://rstation.ai/problems/collatz/papers/275) statistic is $U_i(5)$. For **each fixed** $A\ge5$ we propose

$$
 \sum_{i\ge1}\frac{U_i(5)-U_i(A)}{\sqrt i}<\infty. \tag{1}
$$

For an integer $L\ge5$, let $R_i(L)$ count the fraction with $\tau(n)\le5i$ for which **none** of $y,T(y),\ldots,T^{L(i+1)}(y)$ occurs anywhere on the parent's trajectory. One need only store the parent through its first 1 and include the cycle $\{1,2\}$. Then

$$
 U_i(L+5)\le R_i(L)\le U_i(5).
$$

Indeed a meeting before the parent's first 1 leaves at most $5i$ more steps. At a later meeting at most one step remains. Conversely two visits to 1 give a meeting. These are the two implications checked in Lean.

Combining (1) with [the proposed lower bound](SiblingLoss.md#statement), any positive counterexample would therefore force, for each such $L$,

$$
 \liminf_{J\to\infty}\sum_{i=\lceil(\log_2 J)/100\rceil}^{J-1}
 \frac{R_i(L)}{\sqrt i}>0,\qquad
 \sum_{1\le i<J} R_i(L)\gg\sqrt{\log J}. \tag{2}
$$

The first assertion follows because the discarded series has vanishing tails. The second follows by multiplying by the smallest $\sqrt i$ in the block. The same conclusions hold with $U_i(L+5)$ itself. For example one may give the child $105(i+1)$ steps while keeping the parent at $5i$. Any surviving loss then avoids the entire parent path for $100(i+1)$ steps. The constants and starting level need not be uniform in $L$.

## Why the weighting improves

A loss requires two exceptional events. The adjacent numbers $2n$ and $2n-1$ have to avoid early synchronization. In a loss discarded by the longer test, the odd one must also have a finite first hit in a late band. Multiplying their marginal probabilities would assume independence. Instead we condition on the low binary digits that decide the first event, then remove the resulting ternary restriction on the second.

### Removing a ternary restriction

Let $J$ be large, $N=\lfloor J/10\rfloor$, and $0\le p\le\delta N$ for a sufficiently small absolute $\delta\le1/100$. On a real octave $(2^z,2^{z+1}]$ with $0.9J\le z\le 3J$, compare a uniform odd input in a prescribed class $w\bmod3^p$ with a uniform odd input. For **any** set of first-hit times, the two probabilities differ by $O(J^{-4})$, uniformly in the class, octave and set.

Here are details of this use of [Weaver and Fourier Wren, Theorem 6, equations (65)–(66)](https://rstation.ai/problems/collatz/papers/48). Take $N$ odd-to-odd steps. For a word of division exponents in reverse chronological order write $S_h$ for the sum of its first $h$ entries, $S=S_N$, and

$$
 F=\sum_{h=1}^N 3^{h-1}2^{-S_h},\qquad \lambda=3^N2^{-S}.
$$

For $1.9N\le S\le2.1N$ the output of an odd input $v$ is $\lambda v+F$, no visit to 1 occurs in the prefix since $v/2^S>1$, and $S$ shortcut steps elapse. The input word fixes one odd class modulo $2^{S+1}$. Combining with $w$ by the Chinese remainder theorem gives one class modulo $2^{S+1}3^p$. Its image is exactly one odd row modulo $Q=2\cdot3^{N+p}$ in the affine image interval, with ternary coordinate

$$
 F+3^N2^{-S}w\pmod {3^{N+p}} .
$$

Indeed the progression advances by $Q$ and the input interval maps monotonically to that interval. For each word the mass is $2^{-S}(1+O(2^{S+1}3^p/2^z))$, by dividing counts of progression points by the count of odd inputs in the prescribed class. Geometric exponents of law $\Pr(a=h)=2^{-h}$ assign the word mass $2^{-S}$. The central words have total probability $1-O(e^{-cJ})$ by exponential concentration, so the discarded actual mass is also exponentially small by subtraction. The same calculation works without the class restriction.

For each central word use a row sum of the residual first-hit test (subtract $S$ from the allowed times), normalized by $Q/(\lambda 2^z)$. The contribution is the word mass $2^{-S}$ times this sum up to exponentially small relative normalization error. The row sum is bounded by $1+Q/(\lambda 2^z)$. Replacing the shifted output interval by the unshifted one costs at most $O((Q+F)/(\lambda 2^z))=O(e^{-cJ})$, since $F\le(3/2)^N$. Now the row test depends only on $S$ and the ternary coordinate.

The cited theorem at $m=N$, $q=N+p$ and power four allows replacing the joint law of $(S,F\bmod 3^{N+p})$ by its uniform lift above depth $N$, with total absolute error $O(N^{-4})$. The displayed translation depends on $S$ and permutes lifts within each fiber, so it disappears after this replacement. Averaging the normalized row over those lifts gives exactly the normalized odd row modulo $2\cdot3^N$ with coordinate $F\bmod3^N$. This is the calculation for unrestricted odd inputs. All errors are uniform, proving the comparison.

### Conditioning on the surviving binary prefixes

Work on a dyadic block $J\le i<2J$. Fix the **same** $r=\lfloor c_0 J\rfloor$ in the block, with $0<c_0<\min(10^{-3},\delta/20)$. Group $y$ by its odd class modulo $2^r$. Each class has equal mass. Call a class surviving if $y,y+1$ have not attained equal states with equal odd counts by shortcut time $r$. This depends only on the residue since changing the start by $2^r b$ changes the endpoint by $3^p b$ at odd count $p$. Equality with equal counts persists. The surviving mass is $O(J^{-1/2})$ by [Petojević and Tamura, Theorem 13.19](https://arxiv.org/pdf/2611.39424#page=87), losing at most a factor two for odd inputs. Neither arm can have hit 1 by $r$. Synchronization would give $\tau(y)=\tau(2n)=1+\tau(n)$, ruling out a loss.

Fix a surviving class and let $p\le r$ be the odd count of $y$ in that prefix. Both the class and $p$ are independent of $i$ within the block. The states $T^r(y)$ in that class form a uniform progression of step $3^p$ in the octave of real scale

$$
 z_i=i+1-r+p\log_2 3
$$

up to translation of its endpoints by at most $(3/2)^r$. This follows by composing the affine branches. Removing this translation costs $O(((3/2)^r+3^p)2^{-z_i})$ in probability. Strip $a$ initial powers of two from the resulting state. For $0\le a\le\lceil 5\log_2 J\rceil$ the mass is $2^{-a-1}+O(3^p 2^{-z_i})$, and the residual input $v$ is uniform on one odd row modulo $3^p$ at scale $z_i-a$. The remaining tail has mass $O(J^{-5})$. These counts follow from coprimality of 2 and 3.

A discarded loss satisfies $5(i+1)<\tau(y)\le A(i+1)$. Since $\tau(y)=r+a+\tau(v)$ for the actual progression, it requires

$$
 4.9\ell(v)\le \tau(v)\le (2A+1)\ell(v),\qquad
 \ell(v)=1+\lfloor\log_2 v\rfloor .
$$

Indeed $|z_i-i|\le 1+r$, $a=O(\log J)$ and $r\le 10^{-3}i$. The lower slope $4.9$ exceeds $2/(2-\log_2 3)$. The row comparison bounds this conditional probability by the unrestricted odd probability plus $O(J^{-4})$.

For fixed prefix and $a$ the octaves at $z_i-a$ are disjoint as $i$ varies. Each integer in its octave has probability $O(1/v)$. Hence the sum of the conditional probabilities over the block is at most

$$
 O\left(J^{-3}+\sum_{\substack{0.8J\le\ell(v)\le 3J\\
 4.9\ell(v)\le\tau(v)\le (2A+1)\ell(v)}}\frac1v\right)
$$

uniformly in the prefix and $a$. Average with the geometric weights, multiply by the surviving mass $O(J^{-1/2})$ and the series weight $O(J^{-1/2})$. This bounds the block contribution to (1) by the last display times $O(1/J)$. Summing over dyadic $J$ uses bounded overlap and exactly [the broad late-time estimate (2)](LateHits.md#main-result) on the shortcut clock. This proves (1) subject to the cited inputs.

## What still matters

To conclude Collatz from (2) it would suffice to show a zero liminf for its weighted sum for **one fixed** $L$, for instance 100. We have no such estimate. Letting $L$ grow with the level or taking it to infinity before the level limit is unjustified. The step using the cycle of 1 is essential for passing from a first-hit test to a meeting test. Two paths can merge after one of them has visited 5 and the other has bypassed 5 forever.

Run the deterministic check with Lean 4.19 from the repository root.

    lean -DwarningAsError=true Climb/Delayed.lean
