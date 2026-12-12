# Equal-weight counterexamples to two moving-average control chart conjectures

**[Hannan Shoukat](https://orcid.org/0009-0007-8885-691X) · 13 December 2026 · Unrefereed preprint · Release 1**

[Read the paper](EqualWeights.pdf) · [Research page](https://placeparks.github.io/lean-proofs/equal-weights.html) · [Original release package](https://github.com/placeparks/lean-proofs/releases/download/arl-equal-v1/EqualWeights-v1.zip) · [BibTeX](EqualWeights.bib) · [Evidence and limits](Priority.md)

Public editions of the same preprint appear on [alphaXiv AI Track](https://www.alphaxiv.org/abs/2612.equal-weight-control-chart-counterexamples), [Diderot](https://projectdiderot.com/papers/1636b4e4-68aa-4886-8adc-649d13b66fd3) and [aiXiv](https://aixiv.science/abs/aixiv.261212.000009).

For a chart using the ordinary average of the last k independent, identically distributed readings, both conjectures in [Zhang et al. (2004), Section 3](https://doi.org/10.1515/EQC.2004.23) hold at k = 2. For each k ≥ 3 there is a distribution for which (24) reverses at every stated index and (25) strictly underestimates the mean waiting time in windows. Every reading can affect a decision. The [earlier construction](https://github.com/placeparks/lean-proofs/releases/tag/arl-boundary-v1) required a strict difference between the two oldest weights.

**The same counterexample at each span works for all fixed weights within 1/[8(k+1)] of one.** The input law is a mixture of three Gaussian distributions with a common positive variance. Its density is positive everywhere and real analytic. The proof gives explicit limits on the variance and a positive margin uniform over the conditioning indices. The distribution depends on k. A single Gaussian input law remains unresolved here. These synthetic examples do not measure industrial error rates.

Our [literature screen](Priority.md) found no earlier proof of the exact equal-weight boundary for both conjectures. We welcome earlier sources and independent human review.

## What Lean proves

**The two inequalities hold at span two and both can fail at every larger span.** Start with [`EqualSmooth.boundary`](Boundary.lean). It uses finite product probabilities for independent readings. The preprint and archived release predate this formalization.

| Span | Input and chart | Checked conclusion |
|---|---|---|
| $k=2$ | Any probability law on the real line, including atoms, and any sum limit with $0<p_1<1$ | Both ceilings hold. [RealPairs](RealPairs.lean) also proves the ratio ceiling whenever $p_1>0$ and the tail-sum ceiling whenever $p_2<p_1$. |
| $k\ge3$ | One three-component Gaussian mixture for each span, with positive variance and a strictly positive real-analytic density | For **every** choice of fixed weights within $1/[8(k+1)]$ of one, every required later ratio exceeds the reference, and the finite mean waiting time exceeds the proposed ceiling. |
| $k\ge3$ | The three discrete labels plus independent uniform noise on $[0,1/(4k)]$ | The resulting law is atomless. All survival probabilities agree with the discrete example. |

Set $m=k-1$, let $p_n$ be the probability of passing the first $n$ complete windows, and write $D=\binom m2 10^{2-2m}$. For the Gaussian mixture, [RealMean](RealMean.lean) defines the conclusions in `Reverses`. For every $n\ge k$ the ratio $p_{n+1}/p_n$ exceeds $p_{m+1}/p_m$ by **more than $0.085D$**. The expected number of complete windows through the first alarm exceeds the proposed ceiling by **more than $0.085D\,p_{m+1}$**. All finite survival probabilities are positive. The alarm masses sum to one and their first moment converges.

### How the real-valued proof works

1. [Product](Product.lean) identifies both survival recursions with product measures on actual samples. [Alarm](Alarm.lean) proves that $p_n-p_{n+1}$ counts a first exceedance at window $n+1$. [RealTail](RealTail.lean) proves the tail-sum identity and the strict comparison for the mean.
2. [RealWeights](RealWeights.lean) bounds changes in the window decision. [Coordinates](Coordinates.lean) verifies the normalized chart. [Pivotal](Pivotal.lean) proves that changing any chosen reading can switch a pass to a failure on a set of positive probability.
3. [Memory](Memory.lean), [Constants](Constants.lean) and [Good](Good.lean) turn discrete counts into bounds after a run of small errors. [Uniform](Uniform.lean) treats bounded noise. [Noise](Noise.lean) and [NoiseLaw](NoiseLaw.lean) establish the Gaussian mixture, its density, the tail estimate and the integral comparisons.
4. [Evolution](Evolution.lean) integrates one new draw at a time. [Forget](Forget.lean) and [Split](Split.lean) bound the effect of cutting the history at one reading. [Comparison](Comparison.lean) replaces at most $4m+1$ recent draws by draws restricted to small errors. This limits the loss independently of the total history length. [Reversal](Reversal.lean) transfers the gap to the noisy chart.
5. [GaussianChart](GaussianChart.lean) supplies an explicit variance budget and proves that a positive variance satisfying it exists. It works for all the weights at that span, including the ordinary average. [Boundary](Boundary.lean) puts the two sides of the result together.

The formal proof uses a recurrence for the discrete counts and a direct comparison of integrals for the noise estimate. These arguments replace parts of the placement and association arguments in the PDF. The theorem checks the mathematical conclusions. Independent human review and historical priority remain open.

### Stronger discrete estimates

**For every integer span $k\ge3$, the same discrete example violates both equations at that span.** Draw independently from twenty equally likely faces. One reads 0, nine read 1 and ten read $k+1$. Signal on a sum greater than $k+3/2$. Start counting at the first complete window. Set $m=k-1$ and let $p_n$ be the probability of passing all of the first $n$ windows, with $p_0=1$.

[Conclusion.lean](Conclusion.lean) contains `EqualProcess.equal_weight_counterexamples`. Its only hypothesis on the span is $3\le k$. Two quantitative conclusions extend the checks in the original PDF.

1. For every $n\ge k$ the ratio $p_{n+1}/p_n$ exceeds $p_{m+1}/p_m$ by more than $0.185D$, where $D=\binom m2 10^{2-2m}$. The paper used $0.17D$ for this discrete step.
2. A **finite** sum already exceeds the proposed bound. The theorem `finite_witness` proves

$$
\sum_{n=0}^{8k-14}p_n >
\sum_{n=0}^{m-1}p_n+\frac{p_m^2}{p_m-p_{m+1}}.
$$

The cutoff is sufficient at every span. At span three, `preceding_fails` checks that stopping one term earlier fails. Larger spans can cross earlier. These sample first crossings come from exact forward counts in [verify.py](verify.py).

| Span | First index with a strict excess | Guaranteed index |
|---|---:|---:|
| 3 | 10 | 10 |
| 4 | 16 | 18 |
| 5 | 22 | 26 |
| 10 | 58 | 66 |
| 102 | 754 | 802 |

The formal model counts finite face strings and encodes limits using rational inequalities. `MeanExceeds` checks that the first-alarm probabilities sum to one, the first-moment partial sums are nondecreasing and Cauchy, and all sufficiently late partial sums strictly exceed the proposed bound. A single such partial sum gives a positive lower bound on the excess thereafter.

[Pairs.lean](Pairs.lean) also gives a standalone span-two proof for a nonempty list of natural-number faces sampled uniformly with replacement. Repeated readings are allowed.

## Reproduce the checks

Use Python 3.10+ and Lean 4.19.0 from the [pinned toolchain](../lean-toolchain). For the full verification, run these commands from this directory with Lean and Lake on the path. The [Lake configuration](lakefile.toml) pins Mathlib to v4.19.0.

```sh
lake update
lake exe cache get
lake env python -B check_lean.py --mathlib
```

For the discrete proof alone, Lean's standard library suffices. The last two commands run independent exact arithmetic checks.

```sh
python -B check_lean.py
python -B triples.py
python -B verify.py
```

The [driver](check_lean.py) compiles the sources in dependency order into a fresh temporary directory with warnings treated as errors. It checks the reported axioms against `propext`, `Classical.choice` and `Quot.sound`. It accepts `--lean /path/to/lean`. The [recorded output](checks.txt) includes the Python tests and the full Lean log. The [archived release](https://github.com/placeparks/lean-proofs/tree/arl-equal-v1/MovingAverageEqual) retains the original, narrower checks described in the PDF.

### Discrete proof guide

| Question | Source and statement |
|---|---|
| Is the sum test literal? | [Windows](Windows.lean) proves the equivalence with pair exclusion. [Words](Words.lean) proves `literal_eq` for complete windows. [Survival](Survival.lean) checks $p_0$ separately. |
| Do the ratios reverse at every index? | [Process](Process.lean) defines the state counts. [Early](Early.lean) proves the reference formula. [Loss](Loss.lean) proves the delayed recurrence, gap and suffix bounds. [Chart](Chart.lean) restores the original indices. |
| Can the mean be checked finitely? | [Tail](Tail.lean) bounds two-step survival. [ShortTail](ShortTail.lean) telescopes the first strict excess. [Conclusion](Conclusion.lean) proves the cutoff and the first-moment comparison. |
| Are the alarm probabilities correct? | [FirstAlarm](FirstAlarm.lean) equates `alarm` with passing every earlier window and exceeding the limit on the last. [Convergence](Convergence.lean) proves normalization, the tail-sum identity and explicit Cauchy bounds. |
| Which parts of the paper's other proof are checked? | [Injection](Injection.lean) proves the gap map has a left inverse and preserves the count of forced zeros. [Margins](Margins.lean) checks the two algebraic margins after clearing denominators. |
| What happens at the two smallest spans? | [Pairs](Pairs.lean) covers finite face lists at two. [Equal](Equal.lean) and [Mean](Mean.lean) verify the three-reading example and exact infinite first moment with a nine-state calculation. |

### Why a recurrence works

Let $N_L$ count strings of length $L$ satisfying the pair restriction, with face multiplicities. Write $H=k+1$. Every label within distance $m$ of an $H$ must be zero. At $L\ge k$, any such pair occurs together in a full window, so $p_n=N_{m+n}/20^{m+n}$ for $n\ge1$. At shorter lengths use the pair restriction only inside the recurrence. In particular $N_m/20^m$ need not equal $p_0$.

A high label at the start forces the next $m$ labels to zero. Let $h_i$ count the remaining strings of length $i$ with this restriction, so $h_i=1$ for $i\le m$ and $h_i=N_{i-m}$ otherwise. Compare the count after one more draw with the ten ordinary faces by putting $X_L=10N_L-N_{L+1}$. The theorem `delay` gives

$$
X_{m+i+1}=X_{m+i}+10X_i-90h_i.
$$

The initial count identities give $X_{2m}=900\binom m2-100m-10$. An induction bounds $X_{m+i}$ above by $100m\,10^i$. With $m\le2\binom m2$, the next induction bounds $X_{2m+i}$ by $290\binom m2 10^i$ for $i\ge1$. Because $N_L\ge10^L$, the later ratios are at least $(1-0.29D)/2$. The reference ratio is strictly below $(1-0.66D)/2$. Subtraction gives the stated $0.185D$ margin.

To check the cutoff, set $A=N_{2m}$ and $B=N_{2m+1}$. The first discrepancy $A N_{2m+2}-B^2$ exceeds $11100 A$ when $m\ge3$. This follows from the gap above, $\binom m2\ge3$ and $B\ge10^{2m+1}$. Each step of `weighted_slack` multiplies the accumulated excess by at least twenty. The residual is controlled by $N_L\le(6/5)(10.1)^L$ for $L\ge2$, using $N_{L+3}\le10N_{L+2}+10N_L$. At the claimed cutoff the residual is smaller than the accumulated excess. Span three is checked directly.

## Check the smallest counterexample

At $k=3$ the high label is 4. Signal when three readings sum to more than 4.5.

- $p_4/p_3=5114/10251 > 3417/6880=p_3/p_2$.
- The sum through $p_{10}$ is $2574330917873/2048000000000$, above the ceiling $3482097/2770400$.
- The exact mean is $2008943/1597890$, an excess of $156771187/442679445600$.

[triples.py](triples.py) counts forward and verifies a rational solution to all nine first-step equations. [verify.py](verify.py) compares literal sums with the recurrence, checks 88 gap-injection cases, tests 11,700 survival ratios and 10,400 suffix states, and checks the stronger margin in 35,450 comparisons across spans 3 through 102.

## Additional details for reviewers

The [automated aiXiv review](https://aixiv.science/abs/aixiv.261212.000009) asked for the derivations below. The recurrence above proves the discrete result without relying on the paper's omitted-weight estimates.

**Page 2.** Each high label and each unrestricted ordinary label has total probability $s=1/2$. A forced zero has probability $st$ with $t=1/10$. Dividing by $s^L$ leaves $t^z$ for a placement with $z$ forced zeros. The no-high placement contributes one. At lengths $2m$ and $2m+1$, the common term in the paper counts the empty placement and all single highs within the first or last $m$ positions. The shorter length adds the two-high term $D$. The longer adds a central single high and its own two-high term.

**Page 3.** For a nonempty placement, scan the gaps in order. Use cap $m$ at each end and $2m$ internally. Extend the first gap at least as large as its cap. It becomes the first gap strictly larger than its cap, since all earlier gaps were strictly below theirs. Shortening that gap recovers the source. The minimum of the selected gap and its cap is unchanged, and so is every other summand in $z$. This is an injection onto its image. The empty placement maps separately to the empty placement. The first high never moves earlier.

For two highs the upper estimate $U_L=\binom{L-m}2 t^{L-2}$ has successive ratio $t(L-m+1)/(L-m-1)\le0.2$ for $L\ge2m+1$. At the first length $U_{2m+1}/D=t(m+1)/(m-1)\le0.30$. For $j\ge3$ highs, first allocate $m$ required zeros to each of $j-1$ internal gaps. Give each of the $j+1$ gaps an arbitrary nonnegative number of extra zeros. Every omitted placement appears with its correct weight, since all its ordinary positions are forced. Summing over all lengths and then over $j$ bounds their weight by

$$
\frac{t^{2m}}{(1-t)^4(1-t^m/(1-t))}
\le \frac{1000}{64881}D < 0.016D.
$$

**Page 5.** The suffix needs $m$ readings to set its state and $3m+1$ new readings. An initial high can consume up to $m$ of these, leaving at least $2m+1$ fresh positions for the free bound. Thus $R=4m+1$. The good-reading tolerance $1/(4k)$ gives bad probability $\epsilon\le16k^2\sigma^2$ by Chebyshev. The first restriction $\epsilon\le1/(4k)$ keeps the probability of all-good readings among at most $2k-1$ positions above one half. Together with no high labels and association, this bounds the conditional bad probability of one past reading by $2^{2k}\epsilon$. The fresh draw costs only $\epsilon$. The second restriction makes the total loss $(1+R2^{2k})\epsilon$ at most $\delta/4$ per ratio, leaving more than $\delta/2$ after comparing two ratios. The posterior weights must condition on both survival and goodness.

**Interpretation.** A universal ceiling must hold even for this deliberately chosen input law. The example shows why that ceiling alone cannot certify an alarm rate. We have no evidence here that the formula was used for a specific industrial decision. The [literature screen](Priority.md) compares the exact window convention and tail factor with other bounds and approximations. Historical priority remains unconfirmed.

The optional [PDF builder](build_note.py) uses ReportLab and Windows Cambria and Segoe UI fonts. It writes `EqualWeights.pdf` next to the source.

## Questions for a reviewer

1. Do the pass-event definitions and the index n ≥ k implement equations (24) and (25) with the same convention for the alarm window?
2. Does the formal count of first exceedances match the waiting-time convention, including at the very first window?
3. Can you reproduce the recurrence, the stronger ratio margin and the finite cutoff directly from the twenty-face model?
4. Does the conditioning argument on page 5 handle arbitrarily long histories uniformly?
5. Is there an earlier published answer for equal weights that addresses the upper bound in equation (25)?

Please submit feedback to the [research review thread](https://github.com/placeparks/lean-proofs/issues/4), indicating which paper and page you checked.

Hannan Shoukat initiated and directed the research. OpenAI Codex developed the construction, proof, verification software, Lean certificates, literature screen and manuscript. The paper's text and figures are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). This license grant covers the paper's text and figures only.
