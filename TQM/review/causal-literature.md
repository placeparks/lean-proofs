# Causal inference literature and stronger comparator tests

**13 December 2026 · Technical review by a separate OpenAI Codex agent · Research direction by Hannan Shoukat**

This is an adversarial literature and computation check of the [finite-cohort proposal](../UPGRADE.md). It has no standing as external peer review. Calculations use the study's existing assignment scanner. The review tests different screens, without changing the study's decision rule.

## Assessment

The headline doubling of power compares two in-house procedures. A stronger comparator nearly erases that advantage. An ordinary rate-ratio score with a small-count safeguard, **recalibrated here under the study's design**, reaches 53.49345% versus 53.71110% for v2. At 127 inspections the difference falls to 0.00102 percentage points. The tiny difference is a deterministic result in one hypothetical population. There is no general ranking.

The credible claim is narrower. An implementable procedure combines a fixed-roster causal threshold, incomplete reports selected after assignment, a per-assignment guarantee against erroneous credit, and a finite randomized audit. The assurance depends on the complete-data test selected before the experiment. The selected papers below already cover substantial portions separately. I found no verified source establishing priority for this combination or showing that it is new. The question for a specialist is whether existing conditional error theory and sequential audit software already give an equivalent construction as a routine application.

## Why a conventional score comes so close

Gu, Ng, Tang and Schucany compared exact conditional and asymptotic methods for ratios of two independent Poisson rates in [Biometrical Journal, 2008](https://pubmed.ncbi.nlm.nih.gov/18311854/). The [statsmodels implementation of the two-rate test](https://www.statsmodels.org/stable/_modules/statsmodels/stats/rates.html#test_poisson_2indep) gives the score, exact conditional test and midpoint variant in the ratio branch of `test_poisson_2indep`. Use that family as a source of **decision regions only**. In the study, sample counts need not be independent Poisson variates, arm sizes are random, and the finite-population null even covers zero baseline risk.

With equal nominal exposure, put treated count $T$ first, control count $C$ second and null ratio $4/5$. Conditional on $n=C+T$ the auxiliary Poisson model has treated count distributed as $\mathrm{Binomial}(n,4/9)$. The direction of benefit is the lower tail. The favorable standardized score for $n>0$ is

$$
Z=\frac{4n/9-T}{\sqrt{20n/81}}=\frac{4C-5T}{\sqrt{20n}}.
$$

A one-sided normal cutoff near 1.64485 gives the quadratic test $(4C-5T)_+^2\ge54.11087n$. The study uses $52n+90$, equivalent to a count-dependent score cutoff. The score family predates this work. The verification of the score under the actual randomization law and the extra allowance for reporting errors are separate design decisions.

These distributions genuinely differ. With $x=1,y=0,z=4$ there are four persistent defects and one preventable defect. Conditional on four observed defects, the preventable unit must have received treatment. The treated defect total then has a $\mathrm{Binomial}(4,1/2)$ law. The auxiliary model's $4/9$ success probability would give the wrong conditional law.

## Computational challenge

For every screen, including v2, apply the study's identical three-level allowance. For complete counts give allowance 1 to a pass, 0.05 to a failure that passes after decreasing $T$ by one, and 0.001 otherwise. Verify the allowance over all 6,974,088 eligible null triples under independent fair assignment up to 400 opportunities. Use the same inspection rule, infeasibility skip and clean reporting. The power column refers to the planning population with 40 preventable defects, 40 persistent, none induced and 320 clean under both policies.

| Screen | Largest expected allowance | Maximizer $(x,y,z)$ | Unrestricted power | Mean checks | Power at 127 | Mean checks at 127 |
|---|---:|---|---:|---:|---:|---:|
| Exact conditional binomial | 4.190599% | (75, 0, 300) | 48.832445% | 62.5981 | 23.630723% | 23.3562 |
| Raw normal score | **6.956250%** | (1, 0, 4) | Ineligible | – | – | – |
| Score requiring $C\ge5$ | 4.926560% | (6, 0, 24) | 53.493450% | 67.3820 | 27.320175% | 26.6983 |
| Conditional mid-P requiring $C\ge5$ | 4.915256% | (3, 0, 12) | 53.493450% | 67.3820 | 27.320175% | 26.6983 |
| Study v2 | 4.951878% | (70, 0, 280) | 53.711099% | 67.7566 | 27.321199% | 26.6996 |

The largest expected allowance bounds the audit risk. The raw score fails even under complete reporting. At $(1,0,4)$, all four persistent defects land in control with probability $1/16$. Both possible assignments of the preventable unit pass the raw screen. A full 400-unit roster can include 395 inert units. The operational empty-arm abstention removes at most $2^{-400}$ from this counterexample. A cap-free audit with a complete log would still give false credit more often than 5%.

The $C\ge5$ safeguard was introduced in this review **after** identifying the small-count failure. It is an exploratory adaptation, as is combining standard screens with this audit and conducting a fresh calibration. Gu et al. did not propose that hybrid. Mid-P here is the strict lower-tail probability plus half the probability at the observed count. The rounded score uses the exact rational coefficient 54111/1000. Its decisions agree with the floating normal threshold on the full observed count triangle. The two safeguarded tests coincide to the precision shown in the table but have different decision regions.

On the 80,601 count pairs $C+T\le400$, v2 alone passes 62 pairs relative to the safeguarded score. The score alone passes $(18,7)$. Thus neither region contains the other. At $(36,18)$ v2 passes while the score fails. At 120 inspections power is 24.046308% for v2 versus 24.045968% for the safeguarded score. The gain against the original product test is specific to that conservative comparator. Avoid attributing the entire improvement to the audit or its software.

Run `python -B TQM/review/causal_comparator.py` from the workspace root. The [script](causal_comparator.py) replaces the screening function temporarily in its own process and clears the cached scan around each comparison. It checks monotonicity on the count triangle, verifies the maximizing witness by direct binomial summation, and uses the study's [capacity method](../CAPACITY.md). The clean power calculations average all mathematical assignments. No third-party package is needed. This code has no Lean certificate for the adapted screens. All comparator gains and checks are conditioned on the stated design and population.

## Primary studies and their implications

| Source | Overlap and boundary |
|---|---|
| [Fogarty, Shi, Mikkelsen and Small, JASA 2017](https://dspace.mit.edu/entities/publication/b1e21f65-acd7-4b00-94f9-4c133a4a68c2), [author manuscript, §3.1](https://www.mit.edu/~cfogarty/compositebinary_all_singlespace.pdf#page=7) | Defines the same causal risk ratio when its denominator is positive. Develops composite-null sensitivity analysis for matched observational studies with a normal-approximation argument. A fair-coin relative threshold and its locked audit need separate justification. |
| [Aronow, Chang and Lopatto, Journal of Econometrics 2025](https://arxiv.org/abs/2305.09906) | Exact binary average-effect confidence sets by inverting permutation tests. This is part of the earlier Rigdon–Hudgens and Li–Ding line of work. Fixed arm sizes and additive effects differ from this design. The [author-hosted model-assisted audit](https://pmaronow.github.io/llm-audit/works/P003/) flags a missing-outcome issue in Proposition 6.2. That audit is a lead to check, with no reliance here on its correctness. |
| [Zhang, preprint dated 25 February 2026, Theorems 1.1 and 1.3, §§2–3](https://arxiv.org/pdf/2602.20498#page=6) | Particularly close on balanced Bernoulli assignment, potential-outcome counts, a least favorable compatible population and exact binary average-effect inference. The study checks a fixed monotone allowance for a relative threshold over all null triples before data arrive. No computational-speed claim follows from comparing these different tasks. |
| [Sudijono, Dobriban and Tchetgen Tchetgen, November 2026 preprint, Theorem 2.2](https://arxiv.org/pdf/2611.24821#page=4) | Valid Fisher inference for a weak binary effect null under fair independent assignments using the centered Horvitz–Thompson statistic. Zero average difference and a one-sided relative improvement beyond 20% impose different restrictions on potential counts. Avoid claiming the first exact Bernoulli weak-null result. |
| [Reiczigel, Singer and Lang, Epidemiology and Infection 2017](https://pubmed.ncbi.nlm.nih.gov/27608542/) | Exact unconditional inference for risk ratios with an imperfect diagnostic test, including differential error. Uses sensitivity and specificity. The study instead assumes fixed audit labels and imposes conservative coverage of unverified records. A fallible reference test can destroy that coverage. |
| [Heng and Shaw, January 2025 manuscript, Definition 1](https://arxiv.org/pdf/2201.03111#page=11), [journal article](https://doi.org/10.1080/10618600.2025.2461222) | Computes how much binary outcome misclassification can overturn randomization-test conclusions, addressing sharp and weak nulls. This is a close conceptual precedent for reporting reversals. A minimum corruption threshold differs from a probability of reversal under a second, randomized inspection stage. |
| [Brannath and Fischer, June 2026 preprint, equations (3) and (4), Remark 2](https://arxiv.org/pdf/2606.00878#page=3) | Averaging a conditional allowance and respecting it at the next stage already gives level control. The possibility of distribution-specific allowances is explicit. Here complete counts can be hidden from the auditor. The executable rule must satisfy all compatible latent-count budgets simultaneously, with a further fixed-assignment bound even outside the causal null. |
| [Kato and Nakagawa, August 2026 preprint version, §4 and Algorithm 1](https://arxiv.org/pdf/2604.06116#page=7) | Sequential finite audits, state recursion, cumulative error spending and stopping thresholds are established. The study assigns an entire vector of permitted probabilities from a causal design. |
| [Hu, Zhou, Zhu and Liang, Mathematics, 21 September 2026, §§2–3](https://doi.org/10.3390/math14183427) | Exact evaluation of a finite industrial inspection policy for every adverse total in a frozen candidate set. Their target concerns releasing a remainder with excessive defects. The proposed target concerns credit for a causal improvement under a two-stage randomization. |

## What to ask the human referees

1. Can one derive the exact simultaneous hidden-count budgets and the per-assignment promise, including alternatives to the causal null, directly from existing conditional-error or risk-limiting audit constructions? If so, present this work as an implementation or application.
2. Compare the method with a maximized randomization tail over all potential populations compatible with the observed data under the relative null. Before allowing incomplete logs, check monotonicity and allocate room for inspection error. A conventional test and a second 5% audit do not automatically give 5% overall risk.
3. Predefine independent evaluation populations with newly induced defects, rare baselines, heterogeneous operational costs and arm-dependent reporting. Include the guarded score and midpoint controls, an entirely verified comparison, and matched mean workload. Report cases of poorer performance as prominently as gains.
4. Ask whether enforcing all previously failed *v1* assignments as protected is a firm requirement. The new screen protects failures of *its own* full-information test. Changing decisions under complete records changes the set of protected assignments.

## Search record and limitations

Targeted web search on 13 December 2026. I followed bibliographic records, linked author manuscripts, journal pages and arXiv versions. The principal query families included the following combinations.

* “causal risk ratio” with “randomization inference”, “composite null”, “potential outcomes”, “exact” and “matched”.
* “binary outcomes” with “weak causal null”, “Bernoulli”, “exact confidence intervals”, “randomization tests” and “finite population”.
* “exact unconditional” with “relative risk”, “ratio of proportions”, “nuisance parameter” and “imperfect diagnostic”.
* “randomization tests” with “outcome misclassification”, “integer programming”, “sensitivity”, “missing outcomes” and “audit”.
* “Poisson rate ratio” with “exact conditional”, “score test” and “binomial”. I checked the equations against public reference code and derived the equal-exposure form above.
* “weak null” with “e-values”, “randomization”, “conditional error”, “sequential sampling”, “risk limiting” and “finite population”.

The search used concept-level queries without uploading study files or sharing unpublished coefficients. Several full-text hosts were inaccessible. In such cases I restricted the assessment to accessible author versions or indexed abstracts. Recent preprints can change. This was a targeted challenge, without a systematic review protocol, complete citation graph, subscription database sweep, patent search or independent assessment of priority. The implementation study does not establish that any employer should deploy the rule.
