# Technical referee report on the 400-unit quality audit

**13 December 2026 · Separate OpenAI Codex reviewer · Internal technical review**

This report comes from a separate model session with access to the study and its development context. The same model family helped develop the method. No external statistician, quality engineer or human peer reviewer has signed off. The review subsequently added [a Lean proof](Refusal.lean) of the necessary inspection condition, its two-miss obstruction and the numerical inspection minima. The constructive attainment, product-family bound and population power calculations remain written arguments with integer checks.

**Recommendation — Major revisions before a field-effectiveness or anti-manipulation claim.** I found no counterexample to the two stated mathematical bounds under their hypotheses. I did find a consequential distinction between an honest failure of the complete-outcome screen and an honest refusal caused by limited inspection capacity. A one-defect omission can reverse the latter with probability **32.07%**. A stronger guarantee covering every capped refusal has a severe power cost for the procedures studied here.

## 1. What the formalization establishes

I traced the decision and risk definitions in [Release](../Release.lean), [EndToEnd](../EndToEnd.lean), [Program](../Program.lean), [Capacity](../Capacity.lean) and [Effort](../Effort.lean). The relevant antecedent in the second conjunct of both_guarantees, both_limited and both_fast is failure of Power.pass on complete counts. Each theorem bounds an actual probability of approval averaged over audit permutations. Truncation or skipping an impossible audit can remove successes. Neither step changes the antecedent.

All 18 Lean files inspected matched the SHA-256 digests in the supplied [build log](../lean-checks.txt). That log contains 71 reported axiom dependencies and no sorryAx. I reviewed the existing build record and source statements without rebuilding Lean independently. The fail-closed guarantee survives calibration failure. The successful 400-unit check in [Replay](../Replay.lean) is a runtime result. The clean power theorem for the actual procedure in Program assumes a successful check.

An independent standard-library calculation in [guard_ceiling.py](guard_ceiling.py) confirms 6,974,088 eligible null triples. Direct binomial sums at $(0,0,80)$, $(16,0,64)$ and $(70,0,280)$ give respective expected allowances of 0.58365835%, 4.71931874% and 4.95187803%. The third check verifies the value at the reported maximizer. It does not independently establish that no other triple exceeds it. These quantities bound the probability of credit. The 400-unit unrestricted clean count agrees exactly with the numerator in [Power](../Power.lean) after accounting for the 320 neutral assignments.

## 2. Major finding — A capped refusal can be reversed

Consider one possible assignment with 200 units per arm, a fixed inspection cap $K=127$, and true defect counts $C=40,T=17$. This example conditions on an assignment obtainable by fair coins. It does not require the experimenter to enforce equal arm sizes. The v2 screen passes since the largest passing treated count at $C=40$ is 20.

| Report | Charged treated defects | Manifest size | First clean threshold | Probability of credit by 127 |
|---|---:|---:|---:|---:|
| Truthful | 17 | 183 | 136 | 0 |
| One defect concealed | 16 | 184 | 125 | $59/184$ |

With a truthful report, even a clean audit cannot reach the first threshold within 127 checks. Concealing one defect produces a clean prefix of length 125 precisely when that defect occurs later in the random order. Its probability is $59/184=32.0652\%$. A second threshold allowing one miss by check 127 would already spend more than the budget at six hidden defects, since

$$
\frac{\binom{57}{6}+127\binom{57}{5}}{\binom{184}{6}}
=0.01144393\ldots >0.001.
$$

This establishes the exact probability for the study's threshold procedure. The script recomputes the clean thresholds by checking every possible hidden total. The truthful v2 screen passes. The theorem on honest screen failures therefore makes no assertion about this case. The effect comes from the cap itself and persists if the team spends its whole allowance on infeasible audits.

**Required wording.** Specify a 5% limit on approval after an honest *full-information screen failure*. Resource-limited inconclusive decisions are a distinct category. Avoid claiming that omitted defects can reverse *any* truthful denial with probability at most 5%. Use the same distinction on the homepage, in captions and in any abstract. A claim about all capped denials would require a different rule.

## 3. Proposed result — A ceiling under the stronger requirement

Fix a roster size, treated-arm size $L$, true control count $C$ and hard cap $K$. Assume a deterministic rule using verified arm counts and only the binary audit sequence in uniformly random order. An honest report has all true counts and all its reported passes are clean. No decisions depend on the order of IDs except through the observed binary labels. The procedure cannot observe uninspected outcomes. Require that every honest credit pass the v2 screen. The **stronger guard** bounds the chance of credit after omissions by 5% whenever the *same capped procedure* would withhold on truthful records. Require this uniformly over all possible true count configurations. These assumptions exclude randomized approval, side information about risk and a weaker guarantee averaged across assignments.

Let $J=J(C,L)$ be the largest $t$ between 0 and $L$ passing the v2 screen, or $-1$ if none passes. Put $d=L-J$. A negative $J$ forces universal abstention at these counts.

**Necessary condition.** If any truthful report earns credit, then $20K\ge19d$.

**Proof.** Fix $C,L$ and let $t_*$ be the largest honestly credited treated count. If $t_*=L$, then $d=0$. Otherwise the truthful report at $t_*+1$ must be refused. Hiding a single defect makes the initial report indistinguishable from the credited one at $t_*$. If its clean path accepts after $n\le K$ checks, that path occurs with probability $1-n/(L-t_*)$. The stronger guard forces $20K\ge19(L-t_*)\ge19d$. This proof permits gaps in the accepted set. It uses only the fact that the rule must protect the neighboring truthful refusal. $\square$

For example, with $L=200,C=40$ the cutoff is 20, so no such deterministic procedure can credit any truthful report below 171 available inspections. This is a necessary condition for the stronger requirement even without the study's additional local error allowances.

### Sharp clean-data result with the existing local allowances

Add the requirement that, at every report and hidden total $h$, the approval probability respect the full v2 allowance $a(c,t+h)/1000$ of [Release](../Release.lean). Keep $L$ fixed and externally verified. Assume conservative counts $c\le C$, $T\le t+h$ and a pass manifest of length $L-t$. Under these assumptions the largest attainable clean credit set at fixed $C,L,K$ is exactly $0\le t\le b$, where

$$
b=\begin{cases}
-1 & J<0,\\
J & 20K\ge19d\ \text{and}\ 1000\binom{(d-K)_+}{2}\le\binom d2,\\
J-1 & \text{otherwise if }20K\ge19(d+1),\\
-1 & \text{otherwise}.
\end{cases}
$$

Here $(v)_+=\max(v,0)$, and a binomial coefficient is zero when its upper index is smaller than its lower index.

**Necessity.** The one-defect argument applies to $t_*$. For $t_*=J$ and $d\ge2$, the local allowance at two concealed defects is 0.001. The probability that both lie beyond the inspection cap is $\binom{(d-K)_+}{2}/\binom d2$. Both tests in the second branch are thus necessary. For $d<2$ the second test is automatic. If $t_*<J$, the one-defect argument gives $20K\ge19(d+1)$.

**Attainment.** At a reported $c$ compute $b=b(c,L,K)$. Require $t\le b$ and a completely clean prefix through $\min(K,L-t)$ inspections. Withhold on any miss. This credits every honest $t\le b$. The function $b$ is nondecreasing in $c$. Indeed $J$ is nondecreasing, and increasing $J$ by one decreases $d$ by one. Whenever $J$ was attainable, the one-defect condition makes at least the old $J$ attainable at the next cutoff. The branch $J-1$ has the same monotonicity.

For a fixed corrected total $q=t+h> b$, the clean-prefix probability when $K\le L-t$ is

$$
\frac{\binom{L-q}{K}}{\binom{L-t}{K}} .
$$

It is zero if the cap exceeds the manifest and $h>0$. For $t\le b$ and $q\ge b+1$ the largest probability occurs at $t=b,q=b+1$ or is zero throughout. The one-defect condition bounds this by 5%. In particular a truthful refusal gives $q\ge T>b(C,L,K)\ge b(c,L,K)$. This proves the stronger guard even with conservative control counts.

For $q\ge J(c,L)+2$ the probability is largest at $t=b,q=J(c,L)+2$, when that total is possible. For $b=J$ the two-defect condition bounds it by 0.001. For $b=J-1$ at least three hidden defects must all avoid the inspected prefix at that maximizing point. Sampling without replacement gives a bound of $0.05^3<0.001$. For $q=J+1$ the 5% result suffices, and for $q\le J$ the allowed probability is one. If $b=-1$ there is no credit. This verifies all local caps. Thus the construction also retains the assignment-averaged causal guarantee by the original transfer argument. $\square$

The sharper result concerns the largest clean acceptance set under these exact restrictions. It makes no claim to minimize the number of checks or to optimize power under partial reporting. The construction is a proposed separate procedure. Current v2 does not implement it.

### Numerical consequence for the planning example

Let $u,w$ be the counts assigned to control among the 40 preventable and 40 persistent units, respectively. Let $v$ be the number of the 320 neutral units assigned to treatment. Then $C=u+w$, $T=40-w$ and $L=T+40-u+v$. The integer weight of each configuration is $\binom{40}{u}\binom{40}{w}\binom{320}{v}$ with denominator $2^{400}$. The first numerical column sums configurations meeting $T\le J$ and the necessary one-defect condition. The second uses $T\le b$. All entries are **percentages**, including the very small values.

| Maximum checks | Necessary ceiling with stronger guard | Achievable maximum with stronger guard and original local allowances |
|---:|---:|---:|
| 120 | 0.00019385% | 0.00012680% |
| 127 | 0.00305990% | 0.00210957% |
| 150 | 2.55651989% | 2.08639163% |
| 160 | 14.18944737% | 12.35099187% |
| 171 | 37.72714141% | 35.26823650% |
| 180 | 49.53933644% | 48.26380896% |
| 190 | 53.40170959% | 53.14921665% |
| 400 | 53.71109872% | 53.71109872% |

The existing 27.3212% result at 127 checks uses the narrower screen-failure guard. These columns answer a different question. The calculation includes mathematical empty-arm assignments, as the paper does. Requiring two nonempty arms removes one all-control assignment from each numerator. The code also checks all subsets of credited honest counts for $L\le8$, $0\le C\le17$ and every integer cap from zero through $L$.

## 4. Major comparison issue — Give the baseline the benefit of tuning

Comparing one chosen v1 tilt against the tuned v2 threshold invites an objection. For instance, the v1 tilt 1.035 yields 24.8091% clean power in the planning example, above the paper's 23.5362% at 1.03. A conservative comparison can address the entire original product family.

For the globally expectation-calibrated product family of [Method, Section 3](../METHOD.md), a boundary parameter $s\ge1$ gives $g=2s^4-1$ and $r=1+2/s-2s^4\ge0$. The cutoff is $g^C r^T\ge20$. For a given $g$, the boundary gives the largest admissible $r$. On each interval $[a/8000,(a+1)/8000]$ the right endpoint maximizes $g$ and the left endpoint maximizes $r$. Multiplying those separate maxima can only overstate product evidence. Iterate from $a=8000$ until the left value of $r$ becomes negative. The endpoints are rational, so all threshold comparisons use integers.

Taking the union of the optimistic pass sets over all those intervals yields the bound

$$
\frac{300226946569726131479562}{2^{80}}=24.83419096\%\quad\text{after rounding}.
$$

Even the hypothetical union permits less than half of v2's unrestricted 53.7111% power here. A fixed convex mixture of these product scores cannot exceed their pointwise maximum. The argument covers that family with the same evidence cutoff. Selecting a favorable tilt after observing the outcomes is generally invalid. V1 offers calibration over all finite rosters while v2 has a finite horizon. This comparison establishes no superiority over other finite-population tests or external methods.

## 5. Field evidence required before a validation claim

* **Major.** Document independent 1/2 assignment of the intervention for a frozen roster, complete denominators and a fixed horizon. A public dataset with historical labels or a different assignment design can test computation, workload or variable definitions. It cannot by itself validate the causal guarantee.
* **Major.** Reconstruct an independent reference for every control positive and every treated opportunity. Preserve the pre-audit report, IDs, arm sizes, lock time, random order and subsequent adjudication. Explain any missing verdicts, shared operators or cross-unit learning. A false-negative reference check can invalidate $T\le t+h$.
* **Major.** Report separately the complete-screen verdict, truthful capped verdict, reported capped verdict and reason for withholding. On frozen duplicate records, test omission strategies that move a case across the cap. Preserve the original log. Report workload, unresolved cases and all reversals, including those outside the theorem.
* **Moderate.** Prespecify the endpoint and cap on new cohorts and compare against serious competing procedures. Validate routine logging quality and report measurement disagreement. Repeated random orders on one dataset characterize sensitivity to shuffling. They do not create independent field replications or reveal both potential outcomes for each unit.
* **Moderate.** Seek a human statistician to assess this proposed ceiling, the assignment design and competing methods. Seek a quality engineer to assess the operational definition of truthful refusal and reference measurement. Neither recognition nor historical priority has been established by this review.

To reproduce the separate counts from the project root, run `python -B TQM/review/guard_ceiling.py`. Use ordinary Python 3 with assertions enabled and the standard library. This review used no external data, private operational logs or public posting.
