# Equal-weight priority screen

**13 December 2026 · Hannan Shoukat, research direction · OpenAI Codex, literature screen**

We found no earlier proof in the sources screened that both inequalities in Section 3 of Zhang et al. hold at span two for ordinary equal-weight charts and admit counterexamples at every larger span. This statement records the search outcome. Historical priority and independent review remain open.

## How to compare a candidate source

Count completed windows until the first failure, starting at one. If a source counts individual readings, subtract k − 1 from the run length. Write p(n) for survival of n windows and m = k − 1. To refute equation (24) it suffices that p(n+1)/p(n) exceed p(m+1)/p(m) once at n ≥ k. To refute (25) the true mean must exceed the sum of p(0) through p(m−1) plus p(m)²/[p(m)−p(m+1)]. The sign of this error matters.

In this companion preprint, the conditional reversal occurs at every stated index. At each span k ≥ 3 a single three-component Gaussian mixture works throughout an explicit interval of weights containing one. We have no conclusion for a single normal input law.

## What was examined

- [Zhang, Lai, Govindaraju and Bebbington (2004)](https://doi.org/10.1515/EQC.2004.23), [full-text copy](https://www.researchgate.net/publication/238725129_A_Note_on_Average_Run_Lengths_of_Moving_Average_Control_Charts), Sections 2–3. Their equal-weight pair example rejects an equality. The resulting true mean of 5 is below 5.5, consistent with their proposed upper bound. Equations (24) and (25) are distinct conjectures.
- [Kar, Mehrotra and Varshney (2009)](https://arxiv.org/pdf/0908.2954), equations (3)–(4), the numerical discussion and Table 1. Geometric extrapolation, oscillating survival ratios and approximation errors have precedents. An underestimate at a different extrapolation order does not settle the specified ratio or upper bound.
- [Glaz, Naus and Wang (2012)](https://doi.org/10.1007/s11009-011-9251-x), [accessible text](https://www.academia.edu/25303782/Approximations_and_Inequalities_for_Moving_Sums), Theorem 1 and Section 3. Their survival bound uses a difference of probabilities indexed by reading count. The Markov approximation is a separate expression. The bound in this theorem differs from the proposed geometric ratio in (24).
- [Ross (1999)](https://www.cambridge.org/core/journals/probability-in-the-engineering-and-informational-sciences/article/abs/average-run-lengths-for-moving-average-control-charts/602718175AAC7532C86FC1CD8DFBA93F). Abstract only. Work on bounds for equal-weight charts predates the conjectures.
- [Our first preprint](https://github.com/placeparks/lean-proofs/releases/tag/arl-boundary-v1), pp. 2–3 and 6. The span-two proof is reused. The construction at larger spans required a strict weight increase. The earlier [search log and citation ledgers](https://github.com/placeparks/lean-proofs/blob/arl-boundary-v1/MovingAverage/Priority.md) give context and identify partly accessible leads.

Web searches combined the original title, authors, “moving sum”, “equal weights”, “moving average control chart”, “upper bound”, “average run length”, “conjecture”, “counterexample” and the equation numbers. Some searches returned only titles or abstracts. The earlier citation ledger was consulted as background. Its counts are not a fresh full-text survey for this paper.

Search coverage is incomplete. Older results may use scan-statistic notation, different time origins, other languages or different extrapolation orders. There is no claim to the first use of Gaussian mixtures, moving-sum bounds, or oscillating conditional ratios. An earlier example for any single span would be relevant even without the all-span theorem. Please provide a page or theorem number, the indexing convention and a dated source in the [review thread](https://github.com/placeparks/lean-proofs/issues/4).
