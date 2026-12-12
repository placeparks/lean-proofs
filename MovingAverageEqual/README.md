# Equal-weight counterexamples to two moving-average control chart conjectures

**[Hannan Shoukat](https://orcid.org/0009-0007-8885-691X) · 13 December 2026 · Unrefereed preprint · Release 1**

[Read the paper](EqualWeights.pdf) · [Research page](https://placeparks.github.io/lean-proofs/equal-weights.html) · [Download the complete package](https://github.com/placeparks/lean-proofs/releases/download/arl-equal-v1/EqualWeights-v1.zip) · [BibTeX](EqualWeights.bib) · [Evidence and limits](Priority.md)

Public editions of the same preprint appear on [alphaXiv AI Track](https://www.alphaxiv.org/abs/2612.equal-weight-control-chart-counterexamples), [Diderot](https://projectdiderot.com/papers/1636b4e4-68aa-4886-8adc-649d13b66fd3) and [aiXiv](https://aixiv.science/abs/aixiv.261212.000009).

For a chart using the ordinary average of the last k independent, identically distributed readings, both conjectures in [Zhang et al. (2004), Section 3](https://doi.org/10.1515/EQC.2004.23) hold at k = 2. For each k ≥ 3 there is a distribution for which (24) reverses at every stated index and (25) strictly underestimates the mean waiting time in windows. Every reading can affect a decision. The [earlier construction](https://github.com/placeparks/lean-proofs/releases/tag/arl-boundary-v1) required a strict difference between the two oldest weights.

**The same counterexample at each span works for all fixed weights within 1/[8(k+1)] of one.** The input law is a mixture of three Gaussian distributions with a common positive variance. Its density is positive everywhere and real analytic. The proof gives explicit limits on the variance and a positive margin uniform over the conditioning indices. The distribution depends on k. A single Gaussian input law remains unresolved here. These synthetic examples do not measure industrial error rates.

Our [literature screen](Priority.md) found no earlier proof of the exact equal-weight boundary for both conjectures. We welcome earlier sources and independent human review.

## Check the smallest counterexample

Use a fair 20-sided die for each reading. One face gives 0, nine faces give 1 and ten faces give 4. Signal if the sum of three consecutive readings exceeds 4.5. If p(n) is the probability that the first n windows all pass, then

- p(4)/p(3) = 5114/10251 is greater than p(3)/p(2) = 3417/6880.
- The sum from p(0) to p(10) is 2574330917873/2048000000000. This already exceeds the conjectured upper bound 3482097/2770400.
- The exact mean 2008943/1597890 exceeds the bound by 156771187/442679445600.

Run from the folder containing this file with Python 3.10+ and Lean 4.19.0. The checks need no external packages. Compare with [the recorded output](checks.txt).

```sh
python -B triples.py
python -B verify.py
lean -j2 -DwarningAsError=true Equal.lean
lean -j2 -DwarningAsError=true Margins.lean
```

[Equal.lean](Equal.lean) proves the nine-state table agrees with the recursive face count and checks the two finite inequalities by integer arithmetic. [Margins.lean](Margins.lean) proves the denominator-cleared weight and noise margins for every span from three onward. Both files use Lean's kernel without native evaluation. The probabilistic interpretation, tail-sum identity and general argument are written mathematics. [triples.py](triples.py) counts forward and verifies a rational solution to all nine first-step equations. Uniqueness follows because each successive disjoint block of three new readings has positive probability of an alarm, independently of the past.

[verify.py](verify.py) directly enumerates small strings using the sum threshold, compares them with a separate recurrence and checks the injection on finite cases. It tests 11,700 ratios and 10,400 possible initial states for the final segment of the history across spans 3 through 102. These are exact arithmetic tests of the label process used in the proof on pages 2–6.

The optional [PDF builder](build_note.py) uses ReportLab and Windows Cambria and Segoe UI fonts. It writes `EqualWeights.pdf` next to the source.

## Questions for a reviewer

1. Do the pass-event definitions and the index n ≥ k implement equations (24) and (25) with the same convention for the alarm window?
2. In the proof on page 3, can two distinct high-label placements have the same image after lengthening the first qualifying gap?
3. Does the geometric estimate cover all placements that the injection leaves out?
4. Does the conditioning argument on page 5 handle arbitrarily long histories uniformly?
5. Is there an earlier published answer for equal weights that addresses the upper bound in equation (25)?

Please submit feedback to the [research review thread](https://github.com/placeparks/lean-proofs/issues/4), indicating which paper and page you checked.

Hannan Shoukat initiated and directed the research. OpenAI Codex developed the construction, proof, verification software, Lean certificates, literature screen and manuscript. The paper's text and figures are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). This license grant covers the paper's text and figures only.
