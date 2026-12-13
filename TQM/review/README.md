# Technical review and novelty assessment

**13 December 2026 · Hannan Shoukat · Unrefereed**

[Two-page brief](../validation/TQM-review.pdf) · [Research archive](../ARCHIVE.md) · [Benchmark evaluation](../validation/README.md)

## Decision

Archive the research, including negative findings. Defer any claim of a TQM breakthrough, independent peer acceptance or demonstrated workplace impact. One natural reading of the reporting claim extends beyond the proved comparison. The strongest candidate for further investigation is the **necessary inspection capacity for protecting every truthful capped refusal**, together with the attainable clean credit set under the stated error allowances.

These are internal technical reviews and replications by separate sessions of OpenAI Codex, the same model family that developed the proposal. Two private invitations for human review were sent. No external assessment or endorsement is claimed. Do not identify invitees as reviewers without their consent.

## What changed on scrutiny

| Candidate claim | Evidence and present assessment |
|---|---|
| The new rule doubles power | Accurate only against the original product rule in the specified unrestricted example. An adapted conventional score with the same audit gives 53.49345% against 53.71110%. With a 127-check cap it gives 27.3202% against 27.3212%. The score safeguard is an exploratory adaptation developed in review. It is not the published test applied unchanged. [Methods, exact scan and prior studies](causal-literature.md) |
| Two simultaneous safeguards are new | This general principle has close precedents. [Stoepker and Castro](https://arxiv.org/pdf/2409.18908#page=13) address unconditional validity and an additional conditional bound relative to the ideal test in a Monte Carlo setting. The present sampling and causal model differs. [Audit search](audit-literature.md) |
| An exact multistage finite audit is new | [Kato and Nakagawa](https://arxiv.org/abs/2604.06116) and [Hu et al.](https://www.mdpi.com/2227-7390/14/18/3427) already cover closely related sequential sampling and exact count recursions. The latter verifies a complete policy for every candidate defect count. No generic algorithmic priority claim survives. |
| A 5% reporting risk covers any honest refusal | False for v2. At 200 treated cases, 40 control defects, 17 treated defects and a 127-check limit, one omission changes the pass probability from zero to 59/184. [Reproducible counterexample](model-referee.md#2-major-finding--a-capped-refusal-can-be-reversed) |
| A bound on capacity follows under the stronger requirement | [Formal necessary condition](Refusal.lean) and [written extension](model-referee.md#3-proposed-result--a-ceiling-under-the-stronger-requirement). Exact counts substantiate a major tradeoff. The proof is short and rests on elementary finite sampling. Independent priority is unresolved. |
| The rule improves quality in a working organization | Unestablished. [Two retrospective tasks](../validation/README.md) evaluate the ability to recognize classifier improvements. The stored assignment missed the real steel classification improvement. In the digit task the improved model passed with 105 checks on complete logs but needed 157 with simulated omissions. |

## What is proved about the stronger guard

Fix the treated-arm size $L$, a control count and an inspection limit $K$. Consider deterministic procedures using only reported counts and binary findings on a uniform ordering of treated passes. Suppose every truthful credit requires a full-information pass with treated count at most $J$. Require the probability that even **one** omission reverses a truthful refusal of that same capped procedure to be at most 5% at every neighboring count.

If any truthful report can receive credit then

$$20K\ge19(L-J).$$

Take the largest honestly accepted treated count $t_*$. Unless all treated units can be defective at a pass, the next count is refused. Concealing one defect can imitate a clean accepted prefix whenever it lies beyond the cap. Its chance of doing so is at least $1-K/(L-t_*)$. Bounding this by 5% gives the result. This argument allows gaps in the set of accepted counts. It excludes randomized credit rules and procedures with side information about individual risk.

For $L=200$ and 40 control defects the screen cutoff is $J=20$. A 127-check policy cannot award **any** truthful credit in that slice under the stronger guard. At least 171 checks must be available. Adding the separate 0.1% two-omission limit at the boundary raises the necessary limit to 172 for any truthful credit and to 174 for credit at $t=20$. These are conditional results for the indicated counts. They do not require 172 checks for all populations and are not requirements of v2 itself.

[Refusal.lean](Refusal.lean) proves the count obstruction and the numerical corollaries with [eight axiom reports](refusal-checks.txt). It assumes a uniform distribution on hidden subsets. The [original permutation proof](../Permutation.lean) treats the binary word representation separately. The stronger construction's attainment, the oracle product-family bound, and the numerical power tables remain written proofs and computational checks. No silent change was made to the existing decision program.

## Additional novelty checks

Alongside the [causal review](causal-literature.md), [audit review](audit-literature.md) and [original TQM screen](../PRIOR.md), we looked for earlier analogues of the neighboring-refusal bound. Each source below covers part of the argument or motivation.

- [Acceptance sampling for attributes via hypothesis testing and the hypergeometric distribution](https://link.springer.com/article/10.1007/s40092-017-0231-9) treats exact finite lots. The chance that all hidden defects evade a clean inspection is elementary hypergeometric sampling. Neither that formula nor the special case that a uniform single defect requires 95% coverage supports priority.
- [Incentivizing Truthfulness Through Audits in Strategic Classification](https://andrewestornell.github.io/assets/pdfs/Audits2021.pdf) and [Incentivizing Recourse through Auditing](https://www.ijcai.org/proceedings/2023/45) consider strategic reporting and verification budgets. They study incentives and utility. Our object is the worst chance of reversing a deterministic refusal under a one-way count error.
- [Checkoway, Sarwate and Shacham](https://www.usenix.org/events/evtwote10/tech/full_papers/Checkoway.pdf) use sequential evidence against incorrect election outcomes. [Lindeman and Stark](https://www.nist.gov/system/files/documents/2025/03/31/A_Gentle_Introduction_to_Risk-Limiting_Audits.pdf) explain the significance of margins and escalating inspection. Our procedure withholds credit at exhaustion. The question here is how the benchmark refusal itself depends on capacity.
- [Audit-based correction in trials](https://pubmed.ncbi.nlm.nih.gov/22848072/) uses verification data in estimation. [Heng and Shaw](https://arxiv.org/abs/2201.03111) study sensitivity of binary randomization tests to classification error. These make a broad claim about combining audits with experimental evidence untenable.
- [Causalean's experimentation library](https://causalsmith.org/library/Experimentation/) illustrates prior Lean work on experimentation. No priority claim about formalizing statistical inference is justified.

Additional queries included “strategic classification truthfulness audit budget”, “finite lot one defective minimum sample zero acceptance”, “risk limiting audit lower bound one vote margin”, “misclassification randomization tests audit”, “Lean formalization randomization inference”, and searches restricted to Google Patents for corrective-action sampling. The patent screen was limited to accessible results and some abstracts. The two linked reviews record further search terms, sources, precise comparisons and access limitations. Recent preprints can change. No systematic citation census, paywalled index sweep, patent clearance, independent priority search or journal review was completed.

The most specific open literature question is whether the **largest truthful credit set under both the cap-relative guard and this three-level allowance** is an immediate special case of an existing acceptance-sampling or verification theorem. Failure to find an identical statement in this search is weak evidence. A useful publication should show the reduction if there is one.

## Reproduce the extra checks

From the repository root, use the Python standard library, with assertions enabled. The score comparisons can take a few minutes.

```sh
python -B TQM/review/guard_ceiling.py
python -B TQM/review/causal_comparator.py
python -B TQM/validation/cross_check.py
cd TQM
lake env lean -DwarningAsError=true review/Refusal.lean
```

The cross-check uses the [two public input archives](../validation/README.md#data-and-reproduction). The Lean command assumes the [pinned environment](../README.md#reproduce-locally). The original proof suite and this standalone extension have separate logs. Source data, empirical assumptions, field measurement and external judgments are outside those proofs.
