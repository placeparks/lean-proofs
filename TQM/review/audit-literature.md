# Could existing audit methods already explain these results?

**Technical literature review, 13 December 2026.** Conducted by a separate OpenAI Codex agent for Hannan Shoukat. This is an internal search and calculation. Independent human review is outstanding.

## Assessment

The case for a new general audit principle is weak. There is clear prior work on **both layers of error control in the same test**, conditional error functions, finite-population first crossings, and stopping when further inspection cannot change the result. These are material precedents for [the revised study](../UPGRADE.md). The original [novelty screen](../PRIOR.md) missed the first of these.

A defensible description is *a finite-cohort implementation of conditional error control, with a one-sided safeguard against false credit from incomplete reporting, a calibrated binary intervention test and a Lean verification*. I did not locate that exact implementation or combination in the sources below. This limited negative search result establishes no priority. It also leaves open whether a sufficiently direct specialization of earlier theory would be considered a substantive contribution.

**Most important practical finding.** A simpler comparator using the same full-data test and a constant risk allowance matches the entire 53.7111% unrestricted power and the example's 81-inspection clean threshold. The variable allowance improves workload in the planning scenario, with smaller gains under comparable staffing. Claims about the source of the power gain should distinguish the new screen from the new inspection policy.

## Closest prior results

### Both unconditional and conditional protection

1. **Stoepker and Castro (2024), [Inference with Sequential Monte-Carlo Computation of p-values](https://arxiv.org/pdf/2409.18908#page=10), §§2.1–2.2, Definitions 1–5, Lemmas 1–2 and [Theorem 1](https://arxiv.org/pdf/2409.18908#page=21).** They distinguish type I error over the original data and secondary randomness from a conditional probability of a wrong decision for fixed data. In particular, their one-sided conditional guarantee controls an estimated p-value falling below the exact p-value. If the exact p-value exceeds a fixed cutoff, a false rejection implies such an underestimation. Alongside unconditional validity this gives the same logical pair of protections in a different observation model. Their method samples a Monte Carlo reference distribution. Here one draws actual records without replacement from a possibly incomplete log and makes a binary decision. The underlying proof goals cannot be claimed as new.
2. **Gandy (2009), [Sequential Implementation of Monte Carlo Tests With Uniformly Bounded Resampling Risk](https://doi.org/10.1198/jasa.2009.tm08368), [accessible manuscript](https://arxiv.org/pdf/math/0612488#page=1).** The discrepancy between exact and estimated tests can be controlled uniformly over possible underlying p-values. That includes both directions of disagreement. The present safeguard only controls erroneous approval and allows arbitrary refusal. The second layer of randomness and the guarantees attached to it have a long history.
3. **Brannath and Fischer (2026 preprint), [Anytime-valid testing with e-values and confirmatory adaptive designs](https://arxiv.org/pdf/2606.00878#page=3), equations (3)–(4) and Remark 2.** This gives the key transfer argument directly. Choose a conditional allowance between zero and one with null expectation at most the overall significance level. Require the conditional rejection probability to respect the allowance. The tower property gives overall control. Their remark also addresses allowances indexed by the null distribution. In our case the complete counts are latent, and the auditor respects their allowance by checking every admissible hidden count. Proving that implementation and calibrating its allowances is the narrower contribution. A fixed allowance divided by the overall error rate also yields an e-value whenever its null expectation meets the stated constraint.

### Finite inspection and stopping boundaries

4. **Kato and Nakagawa (2026 preprint, v2), [Sequential Audit Sampling for Finite Populations](https://arxiv.org/pdf/2604.06116#page=6), §§3–4.1, [Algorithm 1 and equation (14)](https://arxiv.org/pdf/2604.06116#page=7).** A finite binary audit propagates only paths that have survived earlier looks, charges disjoint first stops and selects aggressive feasible boundaries. Monotonicity reduces composite checks to boundary populations. Their two decision risks concern deviation counts in one population. Our two risks arise at different randomization levels. The calculations are closely related, as the reduction below shows.
5. **Hu, Zhou, Zhu and Liang (2026), [Exact Finite-Population Sequential Auditing for Selective Release from Model-Proposed Candidate Sets](https://www.mdpi.com/2227-7390/14/18/3427), §§2–3 and Theorem 1.** This industrial application freezes a candidate set, samples uniformly without replacement, verifies the entire stopping policy across possible defect counts and evaluates verification demand. Their unsafe event concerns the released remainder. The TQM study concerns approval of a change in a randomized population. A claim that industrial sequential review of preselected records with exact risk control is new would be untenable.
6. **Ignatova, Deutsch and Edwards (2012), [Closed Sequential and Multistage Inference on Binary Responses With or Without Replacement](https://doi.org/10.1080/00031305.2012.722901), [indexed abstract](https://econpapers.repec.org/article/tafamstat/v_3a66_3ay_3a2012_3ai_3a3_3ap_3a163-172.htm).** Closed binary inspection of a finite lot with defective units is established. I checked the abstract only. The open [NIST handbook on multiple sampling](https://www.itl.nist.gov/div898/handbook/pmc/section2/pmc253.htm), [sequential sampling](https://www.itl.nist.gov/div898/handbook/pmc/section2/pmc254.htm) and [average sample number](https://www.itl.nist.gov/div898/handbook/pmc/section2/pmc252.htm) also documents the conventional methods and workload metric.
7. **Callaghan and Müller-Hansen (2020), [Statistical stopping criteria for automated screening in systematic reviews](https://link.springer.com/article/10.1186/s13643-020-01521-4), random sampling subsection.** Random review of previously unseen items and hypergeometric testing at a critical remaining count already support a recall target. The clean-prefix calculation in our setting has the same finite-sampling structure. Repeated opportunities to pass must still be charged jointly.
8. **Law, Grayling and Mander (2021), [A stochastically curtailed two-arm randomised phase II trial design for binary outcomes](https://onlinelibrary.wiley.com/doi/full/10.1002/pst.2067), introduction.** They distinguish stopping when a decision has become certain from probabilistic early termination. The present pre-audit skip is an example of *non-stochastic curtailment*. Its implementation proof is useful. The underlying idea is familiar.

### Risk-limiting audits and double sampling

9. **Lindeman and Stark (2012), [A Gentle Introduction to Risk-Limiting Audits](https://www.nist.gov/system/files/documents/2025/03/31/A_Gentle_Introduction_to_Risk-Limiting_Audits.pdf#page=2), pp. 42–43.** A risk limit bounds failure to correct an incorrect reported outcome over the random audit. This is close to our fixed-assignment reporting guarantee. The election procedure can establish the correct outcome by a full count. Withholding approval at a cap leaves a quality decision unresolved, and audited outcomes alone cannot reveal the missing counterfactuals.
10. **Karov and Naor (2023), [New Algorithms and Applications for Risk-Limiting Audits](https://drops.dagstuhl.de/storage/00lipics/lipics-vol256-forc2023/LIPIcs.FORC.2023.2/LIPIcs.FORC.2023.2.pdf), abstract and census application.** They use a post-enumeration survey in checking seat allocation from census records. Transferring a risk-limiting approach beyond elections has prior examples.
11. **Levis et al. (2022 preprint, revised 2023), [Double sampling for informatively missing data in electronic health record-based comparative effectiveness research](https://arxiv.org/abs/2204.02432), [published article](https://doi.org/10.1002/sim.10298).** This work uses supplementary sampling to address informative missing outcomes and identify causal effects under explicit assumptions. The TQM design has a different goal, a finite-cohort decision under conservative recording inequalities. In industrial acceptance sampling a second sample is often a conditional extension of a first inspection. In missing-data research a second phase can recover selected incomplete outcomes. These two uses of *double sampling* should be distinguished.
12. **[US8069012B2, Sampling sufficiency testing](https://patents.google.com/patent/US8069012B2/en).** A targeted patent search found an example of computerized pass/fail sampling and a decision on whether to test more items. I read the description for conceptual overlap. No claim chart or assessment of patent scope was performed.

## Two useful checks before a novelty claim

### The v2 audit reduces to at most two nontrivial hidden populations

Let $S$ be a fixed nondecreasing inspection schedule. Couple the hidden sets of size $h$ and $h+1$ by taking the first $h$ and first $h+1$ positions of a uniform permutation of the $m$ audit positions. Each set is uniform at its size. Adding a hidden defect can only increase the number found in each prefix. A schedule accepts if some look at $n_j$ has at most $j$ missed defects. Thus the acceptance probability $r_S(h)$ decreases weakly in $h$. This applies to **all looks together** and to the same schedule stopped at a predeclared cap. See [the crossing event](../Stages.lean) and [the correspondence with the online rule](../Plan.lean).

For a report that passes the v2 screen, let $k$ be the first hypothetical hidden count that reverses the screen. The only nontrivial constraints are

$$
r_S(k)\le 0.05,\qquad r_S(k+1)\le 0.001
$$

when those counts exist. All larger counts follow by monotonicity. If the initial report fails, the default planner abstains. For an arbitrary proposal use the simultaneous crossing event as a conservative envelope for online decisions. Its monotonicity holds even without sorted thresholds. The integer floor on each budget is equivalent to the real probability bound because the accepted word count is integral. This is a mathematical observation in this review, outside the current Lean certificate. Retain the full verifier as a cross-check.

In the example $m=190,c=40,t=10$, the first failing count is 11. The first threshold for a clean audit would be 45 if only the 5% limit at 11 applied. The 0.1% limit at 12 requires 81. Replaying the complete planned schedule with [the independent path counter](../verify.py) gives $r_S(11)=0.00490894$ and $r_S(12)=0.000999991$. The second constraint is practically binding for this record.

### A stronger comparator separates the screen from the audit

Hold the **same v2 screen** fixed. Let $q$ be the maximum null probability of a full-data pass. Give each full-data failure the same conditional allowance $\gamma$. For a null population with honest pass probability $p\le q$, the audited pass probability is bounded by

$$
p+(1-p)\gamma\le q+(1-q)\gamma.
$$

Consequently $\gamma=(0.05-q)/(1-q)$ works whenever $q\le0.05$. This is the largest constant allowed by that bound. An audit can spend less. This also satisfies the one-sided 5% reporting constraint.

I recomputed the 6,974,088 null cases with a pass indicator in place of the three-valued allowance. The largest honest pass probability was **4.82170053%**, again at $(70,0,280)$. The corresponding constant is **0.18733207%**. I separately checked the maximizing triple by direct binomial summation. This exploratory scan reused the project's integer engine. It is neither an independent implementation of the full scan nor a Lean theorem.

For the 400-unit, 80-to-40 complete-log scenario, use an audit that requires a clean prefix with the exact hypergeometric probability at $k$ no greater than $\gamma$. After a miss it may fall back to a census if capacity permits, otherwise withhold credit. A census accepts only if the screen passes on the completed conservative counts. Hence the fallback introduces no extra acceptance on a full-data failure. Both procedures skip infeasible audits. These calculations compare clean paths only.

| Inspection policy | Constant allowance power | v2 power | Constant mean checks | v2 mean checks |
|---|---:|---:|---:|---:|
| Cap 60 | 0.9431% | 0.8025% | 0.5150 | 0.4417 |
| Cap 120 | 21.4501% | 24.0463% | 19.9282 | 22.6325 |
| Cap 127 | 24.3767% | 27.3212% | 23.5530 | 26.6996 |
| Largest integer cap below original mean budget | 26.5107% | 27.3212% | 26.3280 | 26.6996 |
| Unrestricted | 53.7111% | 53.7111% | 70.7389 | 67.7566 |

Under the original mean budget of about 26.7419, the constant rule uses cap 132 and v2 uses 127. Cap 133 for the constant rule costs 26.7462 checks at 26.8251% power. Thus integer rounding matters. The mean workloads differ, so avoid claiming a comparison at exactly equal cost. With unrestricted checks, v2 saves about 2.98 inspections per rollout versus this alternative. The entire change in unrestricted clean-report power comes from the complete-data test. In the example with 190 treated passes the constant approach also needs 81 clean checks. A constant allowance is a useful benchmark, not a best possible audit.

#### Reproduce the comparator

For the full null scan, use a scratch copy of [exact.py](../exact.py). In the initialization of the packed table inside `calibrate`, set `v = 0` and replace the `v +=` expression with `v = 1000*cum[y][min(j+1,y+1)]` inside the `j >= 0` branch. This counts 1000 times each full pass and zero for all failures. Read the result using `r = calibrate()` and `r.maximum / r.scale` with `r.witness`. The original command-line witness check expects the original score. The following runs from the unmodified TQM directory and reproduces the witness value and constant-rule table. Compare with [the existing capacity study](../CAPACITY.md).

```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import comb
from exact import cutoff, direct, wins

q = F(direct(70,0,280,lambda c,t:int(wins(c,t))), 2**350)
gamma = (F(1,20)-q)/(1-q)
@lru_cache(None)
def n_min(m,k):
    lo, hi = -1, m
    while hi-lo>1:
        n = (hi+lo)//2
        if comb(m-n,k)*gamma.denominator <= comb(m,k)*gamma.numerator:
            hi=n
        else:
            lo=n
    return hi

hist = Counter()
neutrals = [comb(320,v) for v in range(321)]
for u in range(41):
    for w in range(41):
        k = cutoff(u+w)-(40-w)+1
        if k<=0:
            continue
        weight = comb(40,u)*comb(40,w)
        for v,z in enumerate(neutrals):
            hist[n_min(40-u+v,k)] += weight*z
for B in [60,80,100,120,127,132,133,150,400]:
    p = sum(z for n,z in hist.items() if n<=B)
    effort = sum(n*z for n,z in hist.items() if n<=B)
    print(B, p/2**400, effort/2**400)
```

## Search record and limits

I reviewed the earlier screen and the revised method, then used publicly indexed web searches, primary publications, accessible author manuscripts, and targeted Google Patents results on 13 December 2026. Representative search strings follow. They omit unpublished constants and internal identifiers.

| Search family | Selected queries |
|---|---|
| Joint guarantees | `resampling risk type I error sequential Monte Carlo unconditional conditional validity`, `risk of overestimated significance`, `conditional error two-stage tests nuisance parameters adaptive design` |
| Sampling and stopping | `finite population double sampling acceptance sampling hypergeometric exact probability`, `closed sequential multistage inference binary without replacement`, `non-stochastic curtailment decision binary outcomes`, `operating characteristic multiple points acceptance sampling` |
| Risk-limiting audits | `risk limiting audits census apportionment`, `stopping boundary sampling without replacement Minerva hypergeometric risk spending`, `audit exact finite populations selective release`, `random screening target recall hypergeometric` |
| Missing outcomes | `double sampling informatively missing comparative effectiveness`, `outcome adjudication validation subsampling randomized trials`, `causal inference design-based double sampling attrition` |
| Broader overlap | `audit principal agent performance manipulation errors`, `site:patents.google.com statistical sequential quality control acceptance sampling audit`, `site:patents.google.com audit hypergeometric stopping rule` |

The search focused on English-language material. Related claims may use different terminology. Several paywalled or inaccessible full texts were screened via indexed abstracts or alternative manuscripts. I did not run a systematic database review, comprehensive forward and backward citation search, standards comparison, patent clearance or independent historical-priority determination. Preprints are marked where used. The primary causal randomization literature merits its own separate evaluation. The project needs independent statisticians to judge novelty and an external process team to test measurement and staffing assumptions.
