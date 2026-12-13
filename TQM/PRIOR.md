# Novelty screen

[Updated review, stronger alternatives and search log](review/README.md) · This screen concerns the original proposal. The [finite-cohort upgrade](UPGRADE.md) has no established priority claim. Its comparative power result concerns the original product benchmark only.

**13 December 2026 · Targeted search, provisional conclusions**

## Verdict

The broad problem is established. Corrective-action follow-up, comparisons against untreated sites, allowance for regression to the mean, randomized tests, conditional error budgets and exact sequential audits have substantial prior art. A percentage-drop example is a useful warning, insufficient to support a new-method claim.

The narrower candidate is a **sharp calibration for fixed product evidence on a finite causal risk ratio, coupled to an audit that bounds both wrong credit and the chance that omissions reverse a failed decision**. The clean audit size follows exactly under the specified local budgets. I did not find the combination or an identical calibration in the sources screened. It may be a specialization of more general theory. The most valuable independent review would try to derive it directly from prior work.

## Closest overlaps

| Source | What it already covers | Consequence for this project |
|---|---|---|
| [MDIC, Make CAPA Cool, pp. 47–51](https://mdic.org/wp-content/uploads/2023/05/2022-MDIC-Make-CAPA-Cool-Whitepaper_v16.pdf#page=48) | Ongoing effectiveness checks, recurrence and escalation | Do not claim that follow-up after closing a corrective action is new. |
| [Sacchi and Sayed, 2015](https://pubmed.ncbi.nlm.nih.gov/25779983/) | A no-treatment evaluation using fictitious interventions at ordinary and high-count sites | Placebo fixes at sites selected after a spike are a benchmark. |
| [Khan and Olivier, 2018](https://pubmed.ncbi.nlm.nih.gov/29943382/) | Regression to the mean for Poisson before-and-after observations | Replacing a bad-month baseline is established statistical practice. |
| [Turner and Grünwald, 2023](https://proceedings.mlr.press/v206/turner23a.html) and [Lindon and Kallus, 2024](https://arxiv.org/abs/2410.09282) | E-variables for stratified counts and time-uniform inference for Poisson arrivals | This design fixes enrollment. Only the subsequent audit has multiple inspection opportunities. |
| [Zampieri, sequential randomization tests](https://arxiv.org/abs/2512.04366) and [Zhang, binary randomized experiments](https://arxiv.org/abs/2602.20498) | Randomization-based evidence and finite-sample inference for binary causal effects | Compare the exact estimand, assignment mechanism and multiplier class. Testing a specified relative reduction differs from testing no effect on any unit. |
| [Randomization Inference with Sample Attrition](https://arxiv.org/abs/2507.00795) and [Csillag et al., Prediction-Powered E-Values](https://arxiv.org/abs/2502.04294) | Worst-case treatment inference with incomplete outcomes and evidence using limited verified labels | Incomplete observations alone do not establish originality. Here all opportunities remain identifiable for an audit. |
| [Brannath and Fischer, Remark 2 and §2](https://arxiv.org/pdf/2606.00878#page=3) | Conditional error allowances indexed by a nuisance distribution and conversion from e-values | The general argument for passing a budget from one stage to another already exists. |
| [Waudby-Smith and Ramdas](https://arxiv.org/abs/2006.04347) | Time-uniform inference under sampling without replacement | The audit sampling design is established. |
| [Kato and Nakagawa, Algorithm 1](https://arxiv.org/pdf/2604.06116#page=7) | Sequential audit thresholds using cumulative first-stopping probabilities | The greedy construction and early acceptance idea have close precedents. |
| [Hu et al., 2026, §§2–3](https://www.mdpi.com/2227-7390/14/18/3427) | Finite-population industrial audits, exact risks across hidden totals and candidate sets proposed by a model | Particularly close. Their outcome concerns the unreviewed items released. Our outcome is a finite-cohort causal reduction and our allowed crossing probability varies with each possible hidden count. |

## How to challenge novelty

1. Look for the inequality $((1+g)/2)^k((g+r)/2)^p\le1$ in studies of finite-population relative risks, safe tests for weak nulls and optimal betting. Equivalent log, likelihood, convex dual or randomization forms count as matches.
2. Look for an audit that explicitly caps the probability of reversing an honest failure for **each fixed assignment**, while retaining unconditional control for a composite causal null. Include risk-limiting elections, verification bias, principal-agent models, financial audit sampling and manufacturing inspection.
3. Test whether the clean-path comparison has a simpler derivation in a prior conditional-error framework. An equivalent theorem would reduce the case for mathematical novelty even if the application to corrective action were useful.
4. Seek an external statistician and a quality engineer to check the estimand and practical assumptions separately. Report the closest stronger method even if it reduces the claimed contribution.

This was a web and primary-source screen across the topics above, including current preprints. It was not a systematic review, exhaustive citation-chain search, patent search or independent priority determination. The field study is [Wang et al., 2024](https://doi.org/10.1021/acs.est.3c09147). The underlying observations and randomized experiment are theirs. Our [reanalysis](field/README.md) checks a different descriptive question.
