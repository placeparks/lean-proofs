# More power for a randomized quality audit

**Hannan Shoukat · Research prototype · 13 December 2026**

[Operating characteristics](figures/figure-1-power.pdf) · [Inspection capacity](figures/figure-2-capacity.pdf) · [Error bounds](figures/figure-3-error.pdf) · [Lean theorem](EndToEnd.lean) · [Build record](lean-checks.txt)

## Technical review update

The [closer comparison](review/causal-literature.md) gives 53.49% unrestricted power for an adapted score benchmark against 53.71% for the proposed rule. The [real-data study](validation/README.md) finds no consistent ranking. An [audit counterexample](review/model-referee.md) shows that a budget refusal can be reversed with probability 32.07% even though the reporting theorem holds. A [separate proof](review/Refusal.lean) establishes a minimum inspection capacity under a stronger requirement.

## Finding

In a constructed 400-unit cohort, 40 defects would be prevented by the intervention, 40 would persist and the remaining 320 units would stay clean. With complete reporting and enough inspection capacity, the probability of recognizing that improvement increases from **23.5362% to 53.7111%**. The gain is 30.1749 percentage points. The new procedure can still miss almost half of these genuine improvements.

The most useful comparison for a quality manager may be the one with comparable mean effort. Skipping inspections when no threshold is reachable allows the new procedure to detect **27.3212%** of improvements with **26.6996** inspections per rollout on average. The original procedure with unlimited capacity detects **23.5362%** with **26.7419**. This comparison uses a maximum of 127 checks for the new rule, selected on the planning example. With both procedures limited to 80 checks the original wins. [Exact workload calculations](CAPACITY.md) cover every limit from 0 through 400.

![Exact rates of credit over 81 possible reductions, including an enlargement at and below the null boundary](figures/figure-1-power.png)

## What stays fixed

Freeze an eligible roster of **at most 400** opportunities before assignment. Fix a binary outcome, a deadline, the intervention, the analysis version and an inspection cap. Follow the [full design requirements](METHOD.md#2-what-the-design-requires). Each unit has two fixed potential outcomes, determined solely by its own assignment. Use an independent fair coin for each unit. A forced split, retrospective comparison, shared learning or repeatedly trying new cohorts can invalidate the result.

Write $D_0,D_1$ for the total defects if all eligible units used the original or changed process. The null is $5D_1\ge4D_0$, including equality and $D_0=0$. The two error criteria are distinct.

1. **False credit for the intervention.** Under the null, averaged over assignment and random audit order, the probability of credit is at most 5%. This includes populations where some units benefit and others are harmed.
2. **False credit from incomplete logs.** For every fixed assignment whose complete outcomes would fail the prespecified full-information test, the chance of credit over the fresh audit permutation is at most 5%. This holds even if the intervention really works and the incomplete log depends on the entire assignment.

These are two bounds on different probabilities. Do not add them or read them as a posterior probability of error among approvals.

## What changes

The original product rule, v1, was conservative in this cohort. Version 2 uses an exact check over the finite set of possible populations and **changes the full-information test**. The 5% reporting limit refers to a failure under the version specified in advance. A v1 failure may become an honest v2 pass. For example, at $C=40,T=17$ the old product fails and the new test passes. The original [1,000-unit illustration](RESULTS.md) stays with v1.

This distinction is mathematically necessary for a gain of this size. If a procedure could earn credit with probability at most 5% on *every v1 failure even with complete reporting*, its overall power could be no greater than $p+0.05(1-p)$ where $p$ is v1's complete-data pass probability. In the 80-to-40 scenario that ceiling is about 27.36%. Organizations required to retain the original screen should keep v1. Never choose between tests after seeing the data.

For complete counts $C,T$ of observed control and treated defects, the new screen passes if

$$
  \big(\max(4C-5T,0)\big)^2 \ge 52(C+T)+90 .
$$

The positive part prevents credit in the wrong direction. Define an integer allowance $a(C,T)$ equal to 1000 for a pass, 50 for a failure that would pass with one fewer treated defect, and 1 for every other failure. At zero treated defects use zero again in that second check. The actual budget is $a/1000$. The constants came from exploration of synthetic planning scenarios and candidate thresholds. They are fixed for this design. No optimality or historical priority is claimed.

The new screen contains every pass of the default v1 complete-data screen by [Dominance.lean](Dominance.lean). This includes null populations. In particular, under complete reporting in the example with exactly 20% improvement, false credit rises from 0.731% to 4.545%. **The error ceiling stays fixed while actual rates can increase.** The inclusion need not survive omissions or a binding capacity cap.

## How the probability bounds are obtained

### 1. Assignment calibration

Let $x$ count control-only defects, $y$ treatment-only defects and $z$ defects in both potential states. The other units have no effect on complete counts. Sum the allowances across the $2^{x+y+z}$ assignments of active units. If $i,j,k$ count control-only units assigned to control, treatment-only units assigned to treatment and persistent units assigned to control, respectively, then

$$
F(x,y,z)=\sum_{i=0}^x\sum_{j=0}^y\sum_{k=0}^z
{x\choose i}{y\choose j}{z\choose k}\,a(i+k,j+z-k).
$$

A persistent unit contributes either a control or a treatment defect. Adding one unit of each single-arm type in separate sums counts the unchanged term twice. Subtracting those copies gives

$$
 F(x,y,z+1)=F(x+1,y,z)+F(x,y+1,z)-2F(x,y,z).
$$

Starting with binomial transforms at $z=0$, the checker visits every triple satisfying $x+y+z\le400$ and $5(y+z)\ge4(x+z)$. It demands $20F\le1000\cdot 2^{x+y+z}$ at each such triple. On failure the rule awards no credit. The [Lean recurrence](Assignment.lean) and [checker equivalence](RolloutDP.lean) cover arbitrary nonnegative integer scores. The [separate Python scan](exact.py) packs rows into large integers and independently sums the maximizing triple.

Across **6,974,088** null triples the maximum expected allowance is **4.95187803%**, at $(70,0,280)$. This bounds false credit. The actual audit may be more conservative. The [source table](figures/envelope.csv) gives the exact numerator, denominator and maximizing triple for every active size.

### 2. A locked audit

Before drawing the audit order, fix verified control positives $c\le C$, charged treated defects $t$ and a manifest of $m$ treated passes. Every treated unit must be accounted for. Unassessable treated cases are charged as defective. Assume each pass has a fixed reference label and $T\le t+h$ where $h$ is the unknown number of adverse labels. Draw a fresh uniform permutation of those distinct IDs. The inspector must reliably recover the reference labels.

For every possible $h$, the number of accepting binary orders may be at most

$$
 B_h=\left\lfloor {m\choose h} a(c,t+h)/1000\right\rfloor .
$$

A schedule specifies a threshold for each cumulative number of missed defects. The planner selects the earliest feasible next threshold after fixing previous ones. Counting includes all earlier opportunities to pass. The validator checks the **whole** schedule against every $B_h$. A failed validation yields an empty schedule. Use the one random order throughout. Stop when a threshold is met or none remains.

Uniform permutations give equal weight to all binary orders containing $h$ adverse labels. Thus the pass probability at that assignment is bounded by $a(c,t+h)/1000\le a(C,T)/1000$ by monotonicity. For a complete-data failure the latter is at most 5%. Under the causal null, averaging this inequality over assignment and using step 1 gives the other 5% bound.

### 3. Limited staff time

Truncating the same order and withholding credit if the test has not passed can only remove successes. If **every** threshold exceeds the limit, skip the audit. The shortcut makes exactly the same decision for every possible sequence of findings. At a 120-check limit it reduces mean checks from 58.23 to 22.63 in the planning scenario without changing the 24.0463% power. There is no assertion that 120 or 127 is best for another site. The cap limits treated-pass checks only. Control verification, setup and data preservation also have a cost.

![Exact power for equal inspection limits and for a comparable mean workload](figures/figure-2-capacity.png)

## Evidence and scope of verification

| Question | Evidence |
|---|---|
| Are the population sum, recurrence and complete scan correct? | [Assignment](Assignment.lean), [RolloutDP](RolloutDP.lean) |
| Does uniform shuffling of real IDs induce uniform binary words? | [Permutation](Permutation.lean), [Clean](Clean.lean) |
| Are early stops, schedule construction and online readings covered? | [Stages](Stages.lean), [Plan](Plan.lean), [Audit](Audit.lean) |
| Do both risk bounds hold for the gated rule? | [Release.guarantees](Release.lean), [Final.both_guarantees](EndToEnd.lean) |
| Do a hard cap and skipping impossible audits preserve the guarantees? | [Capacity.both_limited](Capacity.lean), [Effort.same_decision and both_fast](Effort.lean) |
| Is the original rule also covered? | [Evidence](Evidence.lean), [Legacy.checked_guarantees](Legacy.lean) |
| Which numerical results have kernel proofs? | [Power.power_comparison](Power.lean), [BoundaryRisk](BoundaryRisk.lean) |
| How do clean audits realize that power? | [Program.power_gain](Program.lean) given a successful calibration, [Dominance](Dominance.lean) for the screen inclusion |
| What executed successfully? | [Replay](Replay.lean) executes the actual 400-unit calibration, a schedule for 190 passes and decision checks. [Lean log](lean-checks.txt) |

**Proof boundary.** The two risk theorems cover the complete Lean decision procedure even if calibration fails. Lean proves the checker correct. Its positive outcome at 400 is a runtime result, separate from the kernel proofs. The unrestricted 80-to-40 screen probabilities are kernel-checked exact fractions. The other curves, workload table and maximizing triple are reproducible computations. Python, compilers, actual random draws, human inspections, organizational assumptions and the broader extensions of the original note are outside the formal proof. An empty arm triggers operational abstention in the CLI. The planning tables include every mathematical assignment. This affects the clean 400-unit comparison by at most $2^{-400}$ per rule, since an all-treated assignment cannot pass.

![Exact null bounds and pointwise Wilson intervals on four simulated false-credit rates](figures/figure-3-error.png)

A development run produced **314/6,000** passes at the null boundary with half of treated defects logged. The independent-seed repeat gave **4,540/100,000** with the same rule. Both estimates are reported in [COMPARISON.md](COMPARISON.md). The [population-specific theorem](BoundaryRisk.lean) gives an upper bound of 4.71931874%. The intervals show Monte Carlo uncertainty only. They provide no field validation or simultaneous guarantee across scenarios.

Hannan Shoukat initiated and directed the research. OpenAI Codex devised the rule, formalized the proofs, implemented and ran the computations, prepared the figures and drafted this note. No independent peer review or deployment is claimed.
