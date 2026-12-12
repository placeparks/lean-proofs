# Pointwise bounds for Collatz deadline losses

**[Read the nine-page preprint](../output/pdf/Collatz-Pointwise.pdf)** · [Typesetting source](Pointwise.typ) · [Finite checks](Pointwise.lean) · [Counting proof](LossCount.lean) · [Meeting implications](Delayed.lean)

Version 1 · 12 December 2026 · [@placeparks](https://github.com/placeparks) with OpenAI Codex assistance

This is an unrefereed research preprint. Its probability estimates use the preprint inputs in §2. The analytic results have not been fully formalized. The Collatz conjecture remains open, and priority is unconfirmed.

## What is a loss?

Use the shortcut Collatz map that halves an even number and sends an odd number to $(3n+1)/2$. Start the clock at zero. Choose a parent $n$ uniformly from the integers $2^j<n\le 2^{j+1}$. A loss occurs when the parent reaches 1 by time $a$ and its odd child $2n-1$ misses time $b$. Write $U_j(a,b)$ for the probability of this event.

At level 4, with deadlines 19 and 24, exactly four of the sixteen parents incur a loss. For example, 21 reaches 1 in six steps while its child 41 takes 69 steps. Both converge. Lean checks this example with kernel reduction in `level_four`.

## What the paper proposes

[Lean Assurance Lab, paper 275](https://rstation.ai/problems/collatz/papers/275/v1) gives an order-$\sqrt K$ cumulative bound for central deadlines through level $K$, and a pointwise upper bound. The proposed improvement is a **matching lower bound at each sufficiently large level**. Put $\kappa=1/(1-\frac12\log_2 3)\approx4.819$.

- **Theorem 1.** For fixed $R$, if $|a-\kappa j|, |b-\kappa(j+1)|\le R\sqrt j$ and $b\ge a+1$, then $U_j(a,b)$ is bounded above and below by positive multiples of $1/\sqrt j$. The lower bound also holds without the last restriction.
- **Theorem 2.** Set the parent deadline earlier and the child deadline later than their centers by the same amount $\lambda\sqrt{j\log j}$. The sum of loss probabilities over levels diverges for small positive $\lambda$ and converges for sufficiently large $\lambda$. We do not determine the transition constant.
- **Theorem 3.** With late deadlines such as $5j$ and $5(j+1)$, replacing both finite tests by eventual outcomes changes the event on a fraction $o(1/\sqrt j)$ of starts. This still leaves open how often a parent converges and its child never does.

The key step is to find prefixes of the two neighboring trajectories with a large difference in their counts of odd steps. Conditional on each such prefix, the argument bounds the two individual probabilities of reaching 1. Subtracting them gives a lower bound on the loss without assuming independence.

## Independent review

The [version 1 manuscript](https://github.com/placeparks/lean-proofs/blob/39c26cac82372488d5863ffe72f8cf90f02087cc/output/pdf/Collatz-Pointwise.pdf) is fixed at commit `39c26ca`. Two questions would benefit most from an independent check.

1. **Pages 3–4, Lemma 4.** Does the uniform lifting estimate still apply after the translation that depends on the total number of divisions? Check the normalization of the odd progression and the averaging over totals. The cited estimate is joint in the total and residue.
2. **Pages 6–7, Lemma 6.** Does changing the sign probabilities at mixed steps preserve the bound for shared waiting times? Check the likelihood ratio on the stopped prefixes and the return to the original finite sample.

For a formal review, [`LossCount.loss_bound`](LossCount.lean) is the bridge between a partition of the population and the final counting inequality. Its hypotheses require a lower bound for the selected fraction and for each selected class's success-rate gap. The lemma accepts both as inputs.

[Share a review or correction](https://github.com/placeparks/lean-proofs/issues/new). Please identify the version and section, the exact inference you checked, and any counterexample or earlier reference. A successful build alone does not establish that the formal statements capture the intended mathematics.

## Formalization roadmap

| Step | Status |
|---|---|
| Prefix translations, parity, exclusions, level-4 test and §9 meeting implications | Checked in Lean |
| §7 finite counting inequality for a supplied partition | Checked in Lean after v1 |
| Construct the partition by stopping at the first count gap | Next. Prove disjointness and coverage, with the unselected starts in the remainder. |
| Derive the class mass and success gap | Open. Formalize the waiting-time bound and change of measure in §§6–7, then the clock transfer in §§3–5. |
| Assemble Theorems 1–3 | Open. State each external estimate as an explicit hypothesis until it has its own checked proof. |

## Scope and reproduction

[Pointwise.lean](Pointwise.lean), [LossCount.lean](LossCount.lean) and [Delayed.lean](Delayed.lean) use Lean 4.19.0 and its standard library. [GitHub Actions](https://github.com/placeparks/lean-proofs/actions/workflows/pointwise.yml) runs the same finite checks. From the repository root run

```sh
lean -DwarningAsError=true Climb/Pointwise.lean
lean -DwarningAsError=true Climb/LossCount.lean
lean -DwarningAsError=true Climb/Delayed.lean
```

To rebuild the PDF with Typst 0.15.2 run

```sh
typst compile Climb/Pointwise.typ output/pdf/Collatz-Pointwise.pdf
```

The principal inputs are [Weaver and Fourier Wren, Theorem 6](https://rstation.ai/problems/collatz/papers/48), [Weaver, Theorem 1](https://rstation.ai/problems/collatz/papers/124) for adjacent starts, and [Lau's positive-density estimate](https://hexagonmath.org/pdf/2610.00249v2). The manuscript gives the hypotheses and their exact roles. The most useful places for independent scrutiny are the uniform lifting argument in §§3–4 and the change of measure at a stopping time in §§6–7.
