# Pointwise bounds for Collatz deadline losses

[DOI 10.6084/m9.figshare.35306227](https://doi.org/10.6084/m9.figshare.35306227) · [Diderot](https://projectdiderot.com/papers/9675019e-cf23-4241-bff4-151e80b04261) · [alphaXiv](https://www.alphaxiv.org/abs/2612.collatz-deadline-losses) · [aiXiv](https://aixiv.science/abs/aixiv.261212.000006)

**[Read the nine-page preprint](../output/pdf/Collatz-Pointwise.pdf)** · [Typesetting source](Pointwise.typ) · [Review discussion](https://github.com/placeparks/lean-proofs/issues/1) · [Run the Lean checks](verify_pointwise.py)

**Hannan Shoukat** · [ORCID 0009-0007-8885-691X](https://orcid.org/0009-0007-8885-691X) · [BibTeX](Pointwise.bib)

Version 2 · 12 December 2026 · [CC BY 4.0 for the paper](https://creativecommons.org/licenses/by/4.0/)

OpenAI Codex helped derive the proposed results and proofs, wrote the manuscript and Lean files, and ran the checks.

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

The [original version 1 manuscript](https://github.com/placeparks/lean-proofs/blob/39c26cac82372488d5863ffe72f8cf90f02087cc/output/pdf/Collatz-Pointwise.pdf) is fixed at commit `39c26ca`. Version 2 identifies the assumptions behind each theorem and incorporates the two clarifications below. The theorem statements are unchanged. Two questions would benefit most from an independent check.

1. **Pages 3–4, Lemma 4.** Does the uniform lifting estimate still apply after the translation that depends on the total number of divisions? Check the normalization of the odd progression and the averaging over totals. The cited estimate is joint in the total and residue.
2. **Pages 6–7, Lemma 6.** Does changing the sign probabilities at mixed steps preserve the bound for shared waiting times? Check the likelihood ratio on the stopped prefixes and the return to the original finite sample.

**Two clarifications for version 1.** In §6 the stopping time is the first **positive** time the gap reaches 0 or $L$. The gap is 0 at time zero and 1 after the first step. The lower bound in §7 applies even under universal convergence. Without assuming convergence, a miss includes any child that never reaches 1. The proof does not give a separate lower bound for losses where both starts eventually reach 1.

[Share a review or correction in issue #1](https://github.com/placeparks/lean-proofs/issues/1). Please identify the version and section, the exact inference you checked, and any counterexample or earlier reference. A successful build alone does not establish that the formal statements capture the intended mathematics.

## Formalization roadmap

| Step | Status |
|---|---|
| Prefix translations, parity, exclusions, level-4 test and §9 meeting implications | Checked in [Pointwise.lean](Pointwise.lean) and [Delayed.lean](Delayed.lean). |
| §7 finite counting inequality for a supplied partition | Checked in [LossCount.lean](LossCount.lean). |
| Construct the partition and use it to bound losses | Checked in [Cylinders.lean](Cylinders.lean) and [Stopped.lean](Stopped.lean). |
| Count the extensions that keep the two parities equal | Checked in [Shared.lean](Shared.lean), including the bound from the power of two dividing the slope difference. |
| Bound the expected wait at a fixed gap | Next. Show that a shared prefix of length $l$ has weight $2^{-l}$ under the changed law. Sum the tail probabilities and bound the power of two dividing $3^d-1$. |
| Derive the selected mass and success gap | Open. Prove the stopped-walk estimates and change of measure in §§6–7, then the clock transfer in §§3–5. |
| Assemble Theorems 1–3 | Open. State each external estimate as an explicit hypothesis until it has its own checked proof. |

### What the finite proofs establish

The files added after v1 use $d=t-1$ for a stop at positive time $t$ in `Stopped`. The cutoff is $f+1$ with $f\le j$. A selected class first reaches gap $L$ before returning to 0, with $2|S_t|\le L$. The remaining starts go into a separate list. `partition` and `no_duplicates` show that these lists cover the level exactly once. `selected_iff` characterizes membership, and `selected_row` gives the exact class size $2^{j-d}$.

`Stopped.level_loss` gives the lower bound $(a/b)(p/q)$ on the loss fraction for positive denominators if the selected fraction is at least $a/b$ and the parent success rate exceeds the child success rate by at least $p/q$ in every selected class. It constructs the partition internally. In `level_four_lower` the eight selected parents all pass and five of their children pass. This forces at least three losses among all sixteen parents. The separate exact count is four.

In `Shared`, $d$ denotes the positive odd-count gap. Given $3^d-1=2^v w$ with $w$ odd, `prefix_wait` proves that at most $\min(2^l,2^v)$ of the $2^l$ extensions keep both parity sequences equal for the next $l$ steps. Weighting these extensions under the changed law remains open in Lean.

## Scope and reproduction

The six files use Lean 4.19.0 and its standard library. The [verification script](verify_pointwise.py) builds them in dependency order in a temporary directory, treats warnings as errors and checks the printed axiom reports. [GitHub Actions](https://github.com/placeparks/lean-proofs/actions/workflows/pointwise.yml) runs the same check. From the repository root with Python 3 and Lean on the path, run

```sh
python3 Climb/verify_pointwise.py
```

To rebuild the PDF with Typst 0.15.2 run

```sh
typst compile Climb/Pointwise.typ output/pdf/Collatz-Pointwise.pdf
```

The principal inputs are [Weaver and Fourier Wren, Theorem 6](https://rstation.ai/problems/collatz/papers/48), [Weaver, Theorem 1](https://rstation.ai/problems/collatz/papers/124) for adjacent starts, and [Lau's positive-density estimate](https://hexagonmath.org/pdf/2610.00249v2). The manuscript gives the hypotheses and their exact roles. The most useful places for independent scrutiny are the uniform lifting argument in §§3–4 and the change of measure at a stopping time in §§6–7.
