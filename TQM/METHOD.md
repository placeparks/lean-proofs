# When can a corrective action earn credit for preventing defects?

**Research note · 13 December 2026 · Draft for falsification**

Hannan Shoukat initiated and directed this work on total quality management. OpenAI Codex developed the mathematical formulation, proofs, software, experiments and draft. The method awaits independent review. [Novelty assessment](PRIOR.md) · [Computations](RESULTS.md) · [Proposed pilot](PILOT.md)

## 1. Decision and scope

A team sees an unusual defect count. It proposes a change to reduce recurrence. The question is whether adopting this change would reduce the number of defective opportunities **by more than 20%** across a fixed, eligible cohort. The trigger may be selected after a bad month. Only fresh assignments and their subsequent outcomes contribute evidence. A quiet month after the spike earns no credit by itself.

The motivating case is a low-risk quality intervention, such as a validation rule on noncritical incoming forms. Each form either has a predefined error at first submission or does not. An independent reviewer can reconstruct that fact later from a preserved snapshot. The design does not cover postponement of required corrections, changes that spread across units, or a historical comparison without a randomized rollout.

**Two distinct errors matter.**

* When the improvement is at most 20%, how often does the whole experiment give credit?
* For a given completed assignment that would fail the full-information test, how often could incomplete logging turn it into a pass?

An unconditional statistical guarantee can leave substantial room for the second error. The default design bounds both probabilities at 5%, under the conditions below. Neither figure is a posterior probability or the fraction of wrong decisions among approvals.

## 2. What the design requires

1. Freeze the eligible roster, outcome definition, observation horizon, intervention, comparison, test constants and analysis before assignment. A previous alarm may determine eligibility. All statements condition on that history.
2. Give each unit an independent fair coin. Do not force equal arm sizes, randomize within pairs, replace dropouts, or stop enrollment after looking at outcomes. The unit has two fixed binary potential outcomes. Its outcome depends only on its own assignment. Individual effects may have either sign. No distributional model for defects is required.
3. Count defects on an intention-to-treat basis. Preserve all opportunities. Every credited control defect must be genuine. An unverified control is counted as zero. A treated opportunity must either be charged as defective or enter the treated-pass manifest. Treat an unassessable treated case as defective. Lock these counts and the manifest before drawing the audit order.
4. Draw a fresh uniform permutation of the treated-pass manifest without replacement. Inspect in that order. A blinded reference check must identify every hidden defect among sampled passes. When uncertain, classify the item adversely using a prespecified rule. The proof permits a fixed conservative label for each item. It does not justify a fallible reference test that can silently miss defects.
5. Apply a single precomputed rule. An early halt for lack of resources returns insufficient evidence. Do not choose a new order, a more favorable endpoint, a different multiplier, or a new cohort after a failed attempt. Portfolio-wide repetitions require additional error control.

## 3. Sharp calibration for the rollout

For unit $i$, let $Y_i(0),Y_i(1)$ denote defect indicators under the existing and changed processes. Write $D_b=\sum_iY_i(b)$. For a rational target $\rho=p/(p+k)$ with integers $p>0,k\ge0$, the null is

$$
H_0:\quad D_1\ge \rho D_0 .
$$

Using totals avoids a division by zero. When $D_0=0$ the null always holds. The default is $p=4,k=1$. Let $C_*,T_*$ be the complete counts actually observed under control and treatment in a fair assignment. For $g\ge1$ and $0<r\le1$, use the nonnegative evidence statistic

$$
E_*=g^{C_*} r^{T_*},\qquad
a=(1+g)/2,\quad b=(1+r)/2,\quad d=(g+r)/2.
$$

**Proposition 1.** The expectation of $E_*$ over the independent fair assignments is at most one for every finite null population if and only if

$$
a^k d^p \le 1.
$$

**Proof.** Let $x,y,z$ count units defective under control only, treatment only and both. Neither-defective units multiply the expectation by one. Independence of assignment yields $a^xb^yd^z$. Since $d-ab=(g-1)(1-r)/4\ge0$, replacing a control-only and a treatment-only unit by a both-defective unit and a neither-defective unit preserves both margins and weakly increases the expectation. Repeat until $x=0$ or $y=0$. The condition implies $d\le1$. If $x=0$, the remaining factors are at most one. If $y=0$, the null gives $px\le kz$. Raising the resulting expectation to $p$ bounds it by $(a^k d^p)^z\le1$. For necessity, use $k$ control-only and $p$ both-defective units. The null holds at equality and the expectation equals the proposed bound. This witness can be padded with neutral units. ∎

Sharpness concerns **these fixed multipliers over all finite populations**. It does not assert optimal power among arbitrary tests, or that the type I error reaches 5%. The parameterization

$$
g=2s^p-1,\qquad r=1+2(s^{-k}-s^p)
$$

attains the boundary whenever $s>1$ and $r>0$. We chose $s=103/100$ for development, giving $g=1.25101762$ and $r\approx0.69072995$. The choice is illustrative. Specify it before a real pilot.

### Extension for bounded losses

For fixed outcomes in $[0,1]$, replace the counts by sums of losses and keep the same assignment. The same condition is sharp. The function $\log[(g^u+r^v)/2]$ is convex in $(u,v)$, as follows from convexity of log-sum-exp. It is bounded at the four corners by the affine function $(u-v/\rho)\log a$. At $(1,1)$ this is the calibration condition. At $(0,1)$ use $b\le d/a\le a^{-1/\rho}$. The other corners are equalities. Convex interpolation gives the bound on the square. Sum over the roster and apply the null. Binary witnesses give necessity. This is a written extension of the **complete-data** result. The audit software and Lean proofs implement binary outcomes only.

## 4. Reporting and the second probability bound

Let $C$ be the verified control count, $T$ the charged treated count, $M$ the number of treated passes, and $H$ the actual hidden defect count in that manifest. We require $C\le C_*$ and $T+H\ge T_*$. Omissions can depend on the complete assignment and all its outcomes. They cannot depend on the future random audit order. Define a reserve share $0\le\tau<1$ and a guard $0\le\gamma\le1$.

$$
A_h=\alpha\{\tau+(1-\tau)g^C r^{T+h}\},\qquad
B_h=\begin{cases}
1 & A_h\ge1,\\
\min(\gamma,A_h) & A_h<1 .
\end{cases}
$$

We require the probability that the audit **ever** passes, given the frozen record and $H=h$, to be at most $B_h$ for every possible $h$. This is checked using exact integer counts below. The primary design takes $\alpha=\gamma=1/20$ and $\tau=0$.

**Proposition 2.** This requirement implies both guarantees in Section 1.

* At the actual hidden count, $B_H\le A_H\le\alpha\{\tau+(1-\tau)E_*\}$. Average over the assignment and use Proposition 1. This proves the unconditional error limit $\alpha$ under the null. Any reporting randomness can be conditioned on for the first inequality, then integrated out.
* Hold the entire assignment and outcomes fixed. If the full-data screen $\alpha\{\tau+(1-\tau)E_*\}\ge1$ fails, then $A_H<1$. Hence the chance of passing after omissions is at most $\gamma$, even outside the causal null. An honest manifest with perfect reference labels has no hidden defects, so the algorithm below attains its full-data screen whenever the audit is completed.

The second result concerns the chance of changing a particular failed decision. It does not deter all dishonesty. It assumes no fabricated control positives, tampering with the roster, advance knowledge of the permutation or corrupted reference checks. A reserve alone does not guarantee this protection.

## 5. The exact cost of a clean audit

Consider deterministic rules using only the binary history in the random audit order, conditional on the frozen counts. Let $J$ be the largest $h$ with $A_h\ge1$. If there is none, the all-clean path cannot qualify under its cap. We then abstain. If $J=M$, the screen survives every completion and the rule passes immediately.

For $0\le J<M$, the probability of seeing zero missed defects in the first $n$ inspections when there are $h$ hidden defects is

$$
P_h(n)=\frac{\binom{M-n}{h}}{\binom Mh}.
$$

**Proposition 3.** The earliest possible clean-path stop for rules obeying these local caps is

$$
n_0=\min\{n:\,P_h(n)\le B_h\text{ for every }h>J\}.
$$

Indeed, a deterministic acceptance after $n$ zeros accepts every ordering with that prefix. Counting the possible placements of the hidden defects gives the necessary inequalities. A rule that accepts only on this event meets them. Further stops are possible if their first-crossing mass fits the remaining allowances.

Equivalently $n_0$ is the maximum of the earliest clean stop with no guard and the first $n$ with $P_{J+1}(n)\le\gamma$. The guard part needs only $J+1$ because $P_h(n)$ decreases with $h$. The evidence part can bind at an interior $h$. For $\gamma=0$ the clean stop is exactly $M-J$. With zero tolerance for turning a full-data failure into a pass, the entire uninspected remainder must fit inside the allowable hidden count. This cost cannot be removed by checking more frequently. These statements do not cover randomized decisions or rules that use the identities in the permutation to select lucky paths.

## 6. Continuing after a miss

Let $X_n$ be the number of hidden defects in the first $n$ records. Set nondecreasing inspection thresholds $n_0,\ldots,n_J$. Pass if $X_{n_j}\le j$ at any stage. Stop for insufficient evidence as soon as misses exceed $J$. For a first crossing at stage $j$, exactly $j$ defects have appeared, since a smaller count would have passed at the preceding stage. The number of first-crossing prefixes of length $n_j$ is

$$
L_j=\binom{n_j}j-\sum_{i<j}L_i\binom{n_j-n_i}{j-i}.
$$

Each subtracted prefix extends to a distinct family of strings. First crossings are disjoint. Thus the necessary and sufficient budget check is

$$
\sum_{i\le j} L_i\binom{M-n_i}{h-i}\le
\left\lfloor B_h\binom Mh\right\rfloor\quad\text{for each }h>J .
$$

Use zero for out-of-range binomial coefficients. Start with no spending. At each stage choose the smallest $n_j\ge\max(j,n_{j-1})$ satisfying all the checks. Feasibility is monotone in the candidate length because the union of the earlier crossings and the new event can only shrink as that length increases. A census is always feasible for $j\le J$. Exact binary search therefore suffices. The resulting sequence is lexicographically earliest among nondecreasing lower-count schedules using these caps. A feasible prefix always extends by setting the remaining thresholds to $M$. No minimum expected audit size is claimed. An early threshold can consume budget that would be more valuable after a miss.

The Python implementation uses rational numbers and integer floors. Its separate-budget comparator sets a rollout allowance $\alpha_R$ and an audit allowance $\delta=\alpha-\alpha_R$. It allows probability one for $h$ with $\alpha_R g^C r^{T+h}\ge1$ and at most $\delta$ otherwise. Applying Markov's inequality to the complete evidence and adding the audit allowance gives the same overall error ceiling.

## 7. A deliberately strong comparator

For a clean stop at $n$, let $j$ be the largest hidden count that passes the separate rollout screen. A split design must use at least $1/E(j)$ of the error allowance for that screen and at least $P_{j+1}(n)$ for the independent audit limit. Hence

$$
1/E(j)+P_{j+1}(n)\le\alpha.
$$

For the example $C=40,T=10,M=490$, [example.py](example.py) even lets this comparator optimize the multiplier separately for **each** candidate $j$. It maximizes $E(j)=g(s)^{40}r(s)^{10+j}$ on the sharp curve. Increasing $r$ at fixed $g$ is favorable, so the curve suffices. The logs of $2s^4-1$ and $1+2/s-2s^4$ are strictly concave on the valid domain $s\ge1$. For the latter, the second derivative of the inner function is $4/s^3-24s^2<0$. For the former, differentiating twice gives $-8s^2(2s^4+3)/(2s^4-1)^2$. A rational bisection brackets each maximum by the derivative sign. Monotonicity of the two factors then gives upper and lower rational bounds that imply the same integer audit minimum. The search stops when the maximum evidence drops below $1/\alpha$, as subsequent maxima can only decrease.

This yields an optimistic lower bound for a class of split-budget tests. Picking a test after observing the record would generally invalidate the actual error guarantee. The result is not a comparison against all possible causal estimators, exact randomization tests, sampling designs or audit objectives.

## 8. Verification boundary

[Evidence.lean](Evidence.lean) checks Proposition 1, the parameterization and Proposition 2 assuming the stated conditional cap, with the default exact calibration. [Clean.lean](Clean.lean) proves the clean-prefix count, feasibility under any integer budgets and the strict-guard minimum. Translating counts into probabilities uses the uniform random order assumption.

[Stages.lean](Stages.lean), [Plan.lean](Plan.lean) and [Permutation.lean](Permutation.lean) now cover the multistage count, greedy planner, online decision and uniform permutation of distinct record IDs. [Legacy.lean](Legacy.lean) checks the two bounds for the original default product budgets. [The 400-unit study](UPGRADE.md) describes a separate, calibrated rule and its full verification, including capacity limits. The Python code, human measurements, optimal split-budget comparator calculation and broader bounded-loss extension remain outside the formal proof.
