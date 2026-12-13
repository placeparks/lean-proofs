# Lean proofs and Collatz research

**Hannan Shoukat** · [ORCID 0009-0007-8885-691X](https://orcid.org/0009-0007-8885-691X) · [GitHub @placeparks](https://github.com/placeparks) · [Research papers](https://placeparks.github.io/lean-proofs/)

Research and formalization with OpenAI Codex assistance. [Cite this repository](CITATION.cff) · [Request a correction or share a review](https://github.com/placeparks/lean-proofs/issues/new)

This repository contains Lean proofs, computational checks and research preprints. **The Collatz conjecture remains open.** The table distinguishes the results Lean has checked from the arguments that still need mathematical review.

| Result | Verification status |
|---|---|
| [Randomized quality audits](TQM/README.md) · [Two-page findings](TQM/validation/TQM-review.pdf) · [Review and prior work](TQM/review/README.md) · [Archive](https://github.com/placeparks/lean-proofs/releases/tag/tqm-archive-v0.2) | Unrefereed. Lean checks two error bounds and a separate [necessary inspection limit](TQM/review/Refusal.lean). Two implementations matched 800 archived cases. The reporting bound protects full-data screen failures. A refusal caused by limited inspection time can still be reversed. |
| [Equal-weight moving averages](https://placeparks.github.io/lean-proofs/equal-weights.html) · [PDF](MovingAverageEqual/EqualWeights.pdf) · [Release](https://github.com/placeparks/lean-proofs/releases/tag/arl-equal-v1) · [Proof guide](MovingAverageEqual/README.md) · [Priority screen](MovingAverageEqual/Priority.md) · [Lean theorem](MovingAverageEqual/Boundary.lean) | Unrefereed. Lean proves both ceilings at span two for arbitrary real input laws where defined. At every span k ≥ 3 one Gaussian mixture reverses both inequalities for all weights within 1/[8(k+1)] of one. The [discrete example](MovingAverageEqual/Conclusion.lean) crosses the mean bound by index 8k − 14. |
| [Moving-average charts](MovingAverage/README.md) · [Six-page paper](MovingAverage/Boundary.pdf) · [Priority search](MovingAverage/Priority.md) · [Code](MovingAverage/verify.py) · [Coin lesson](https://placeparks.github.io/lean-proofs/moving-average-lesson.html) · [Review](https://github.com/placeparks/lean-proofs/issues/4) | Hannan Shoukat, research direction. Unrefereed. Two 2004 conjectures hold at span two and admit counterexamples at every larger span. Written proofs with exact Python checks of examples. AI contributions and limits on priority are disclosed. |
| [SchurLab v1.1](https://hannanshoukat.com/schur) · [The two-conflict barrier](https://hannanshoukat.com/schur#barrier) · [Reproduction guide](SchurLab/README.md) | Unrefereed. Explore 60 boards. For the original 539 example, Lean verifies [exactly two conflicts](SchurLab/Lean/Exact.lean) and [at least 45 edits to reach zero, 34 for at most one](SchurLab/Lean/Near.lean). Finite checks use native evaluation. [Stronger SAT results](SchurLab/tests/solver-results.txt) await independent certificate verification. Lean also rechecks McKenna’s 538 coloring and [51 forced changes](SchurLab/Lean/Stronger.lean) from that separate reference. No solution at 539. |
| [Three-way partitioning, v5](ThreeWay.md) · [Zenodo](https://zenodo.org/records/25132088) · [PDF](output/pdf/ThreeWay-v5.pdf) · [Cite](ThreeWayV5/ThreeWay-v5.bib) · [Review](https://github.com/placeparks/lean-proofs/issues/2) | Hannan Shoukat, unrefereed. Lean checks the threshold 11 for [integers](ThreeWay.lean) and [binary representations of reals](ThreeWayReal.lean), [midpoint uniqueness](ThreeWayMidpoint.lean) for rational weights and both continuations. Only the finite exclusion uses native evaluation. |
| [Pointwise bounds for Collatz deadline losses](output/pdf/Collatz-Pointwise.pdf) · [Cite](Climb/Pointwise.bib) · [Review thread](https://github.com/placeparks/lean-proofs/issues/1) | Unrefereed preprint. Lean checks the finite partition, waiting and loss counts, and examples. The three asymptotic theorems await formalization. |
| [Localized Collatz density, exponent 360](Routing/Diagonal.md) · [Cite](Routing/Diagonal.bib) · [Review](https://github.com/placeparks/lean-proofs/issues/3) · [Earlier exponent 870](Routing/README.md) | [Lean build and kernel replay passed](Routing/Verification.md) for the diagonal construction. Banthia reports a stronger [exponent-32 bound](https://github.com/anotb/collatz-density-local/blob/0571e7e7dc36bbb10bb3e2e3b3dd17a5909dc60a/Level/Five/Audit.lean#L38-L45). |
| [Meeting a smaller orbit](Climb/README.md) | [Lean](Climb/Merge.lean) checks the meeting criterion and an obstruction. The frequency estimates use written arguments and computation. |
| [Prescribing odd steps](SlowCollatz/README.md) | [Lean lemmas](SlowCollatz/Bounds.lean), integer certificates and a written proof. |
| [Initial odd runs](Collatz.lean) | Lean checks the known characterization and its extension to arbitrary run lengths. |
| [Covering digits](DigitCover.md) · [Digit cubes](DigitCubes.lean) · [Prime signatures](PrimeSignature.md) | Written and computational results with selected Lean proofs. The digit-cube and progression questions remain open. |

## Published editions

| Manuscript | Edition and files | Public records |
|---|---|---|
| [Equal-weight counterexamples to two moving-average control chart conjectures](https://placeparks.github.io/lean-proofs/equal-weights.html) | [PDF](MovingAverageEqual/EqualWeights.pdf) · [BibTeX](MovingAverageEqual/EqualWeights.bib) · [Verification](MovingAverageEqual/README.md) | [GitHub release](https://github.com/placeparks/lean-proofs/releases/tag/arl-equal-v1) · [Diderot](https://projectdiderot.com/papers/1636b4e4-68aa-4886-8adc-649d13b66fd3) · [alphaXiv](https://www.alphaxiv.org/abs/2612.equal-weight-control-chart-counterexamples) · [aiXiv](https://aixiv.science/abs/aixiv.261212.000009) |
| [When an upper bound falls short: Two moving-average conjectures and the three-reading boundary](https://placeparks.github.io/lean-proofs/moving-average.html) | [PDF](MovingAverage/Boundary.pdf) · [BibTeX](MovingAverage/Boundary.bib) · [Student worksheet](https://placeparks.github.io/lean-proofs/MovingAverage-Worksheet.pdf) · [Instructor key](https://placeparks.github.io/lean-proofs/MovingAverage-Instructor.pdf) | [GitHub release](https://github.com/placeparks/lean-proofs/releases/tag/arl-boundary-v1) · [Diderot](https://projectdiderot.com/papers/d40f94e1-9363-4744-8e28-9b64163ea3dd) · [alphaXiv](https://www.alphaxiv.org/abs/2612.moving-average-conjectures-boundary) · [aiXiv automated review](https://aixiv.science/abs/aixiv.261212.000008) |
| [The Smallest Dominated Non-ANN Three-Way Partition Has 11 Items](https://placeparks.github.io/lean-proofs/three-way.html) | [v5 PDF](output/pdf/ThreeWay-v5.pdf) · [BibTeX](ThreeWayV5/ThreeWay-v5.bib) | [Zenodo](https://doi.org/10.5281/zenodo.25132088) · [Diderot](https://projectdiderot.com/papers/026eba85-ae91-47ce-b845-631fdf9e4ae5) · [alphaXiv](https://www.alphaxiv.org/abs/2612.dominated-non-ann-three-way-partition) · [aiXiv automated review](https://aixiv.science/abs/aixiv.261212.000003) |
| [An exponent of 360 for localized Collatz density](https://placeparks.github.io/lean-proofs/collatz-density.html) | [v2 PDF](output/pdf/Collatz-Diagonal.pdf) · [Source](Routing/Diagonal.typ) · [BibTeX](Routing/Diagonal.bib) | [Figshare](https://doi.org/10.6084/m9.figshare.35306224) · [Diderot](https://projectdiderot.com/papers/893335af-8749-4790-93db-7da743098100) · [alphaXiv](https://www.alphaxiv.org/abs/2612.diagonal-routing-collatz-density) · [aiXiv](https://aixiv.science/abs/aixiv.261212.000005) |
| [Pointwise bounds for Collatz deadline losses](https://placeparks.github.io/lean-proofs/collatz-deadlines.html) | [v2 PDF](output/pdf/Collatz-Pointwise.pdf) · [Source](Climb/Pointwise.typ) · [BibTeX](Climb/Pointwise.bib) | [Figshare](https://doi.org/10.6084/m9.figshare.35306227) · [Diderot](https://projectdiderot.com/papers/9675019e-cf23-4241-bff4-151e80b04261) · [alphaXiv](https://www.alphaxiv.org/abs/2612.collatz-deadline-losses) · [aiXiv](https://aixiv.science/abs/aixiv.261212.000006) |
| [Odd runs, digit maps and prime signatures](https://placeparks.github.io/lean-proofs/research-notes.html) | [v1 PDF](output/pdf/ResearchNotes.pdf) · [Source](ResearchNotes.typ) · [BibTeX](ResearchNotes.bib) | [Figshare](https://doi.org/10.6084/m9.figshare.35306230) · [Diderot](https://projectdiderot.com/papers/26fb5c23-e86b-4704-bdd9-1c396a607a80) · [alphaXiv](https://www.alphaxiv.org/abs/2612.collatz-odd-runs-digit-maps) · [aiXiv](https://aixiv.science/abs/aixiv.261212.000007) |

[Download the two Collatz papers and the six-note digest](https://github.com/placeparks/lean-proofs/releases/tag/collatz-papers-2026-12) · [Partition paper and review materials](https://github.com/placeparks/lean-proofs/releases/tag/three-way-v5)

The papers are unrefereed and carry [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Each describes the work done by OpenAI Codex. Code retains its existing terms and [upstream notices](Routing/NOTICE). Version numbers above refer to the manuscripts. Individual platforms may number their uploads differently. On aiXiv, the two Collatz papers and the digest use revision 1.1 to correct the corresponding human to Hannan Shoukat. OpenAI Codex remains the AI author on that platform. The PDFs are unchanged.

## Three-way partitioning

**Version 5** · [DOI 10.5281/zenodo.25132088](https://doi.org/10.5281/zenodo.25132088) · [Revised manuscript](output/pdf/ThreeWay-v5.pdf) · [Response to the aiXiv agent report and verification instructions](ThreeWayV5/README.md) · [Citation](ThreeWayV5/ThreeWay-v5.bib)

The revision explains the finite exclusion, adds worked examples and separates the integer and encoded-real results. The proofs are unchanged. The earlier DOI below identifies version 4.

**The Smallest Dominated Non-ANN Three-Way Partition Has 11 Items**

Hannan Shoukat · [Earlier unrefereed PDF, version 4](output/pdf/ThreeWay.pdf) · 12 December 2026 · [DOI 10.5281/zenodo.25130381](https://doi.org/10.5281/zenodo.25130381) · [PDF license, CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) · [Code for this version](https://github.com/placeparks/lean-proofs/tree/three-way-v4)

For a list of weights sorted from largest to smallest, can a second assignment to three groups always do at least as well as the first? This paper compares the difference between the largest and smallest sums for **every** allowed list. Eleven items suffice for the first assignment to allow all three order reversals and still be dominated.

Version 4 adds Hannan Shoukat’s two continuations. The [repeated ACB pattern](ThreeWayACB.md) keeps the difference in group sizes at most four. [Starting with AAB and then repeating ACB](ThreeWayAAB.md) improves the bound to **three from item 12 onward**, the best possible uniform bound with these first eleven assignments fixed. Both refinements are unrefereed. [Lean checks for ACB](ThreeWayACB.lean) · [Lean checks for AAB](ThreeWayAAB.lean) · [Verification workflow](https://github.com/placeparks/lean-proofs/actions/workflows/three-way.yml)

The [finite exclusion guide](ThreeWay.md#why-smaller-sizes-are-impossible) explains how Lean checks the candidates. Two separate computations ask how small the largest test weight can be while still excluding every eligible pair at sizes $5\le n\le10$. The minimum is $2n-7$ for [positive integer weights](Grid/README.md) and $n-3$ for [nonnegative integer weights](Grid/PrefixAudit.md). At size ten, [505 tests using at most two prefixes each](Grid/prefix_audit.py) exclude all 12,025,081 pairs without reading Lean’s witness tables. Both sharp bounds are unrefereed computational results outside the version 5 Lean proof.

## Pointwise bounds for Collatz deadline losses

[Read version 2](output/pdf/Collatz-Pointwise.pdf) · [Original version 1](https://github.com/placeparks/lean-proofs/tree/39c26cac82372488d5863ffe72f8cf90f02087cc) · [Typst source](Climb/Pointwise.typ) · [Reproduce the checks](Climb/Pointwise.md#scope-and-reproduction)

How often does a number reach 1 on time while its odd child misses the next deadline? For example, 21 reaches 1 after six shortcut steps. Its child 41 takes 69. With deadlines of 19 and 24 steps, this pair counts as a loss even though both numbers converge.

[Paper 275](https://rstation.ai/problems/collatz/papers/275/v1) gives a cumulative lower bound near the typical arrival time. Our proposed lower bound applies at **each sufficiently large binary level** $j$. Together with the upper bound, it gives a loss rate of order $1/\sqrt{j}$ under the deadline conditions in [Theorem 1](Climb/Pointwise.md#what-the-paper-proposes).

The [research supplement](Climb/Supplement.md) collects five unrefereed notes on [nearby paths](Climb/Separation.md), [local disagreement](Climb/Windows.md), [late first hits](Climb/LateHits.md), [cumulative losses](Climb/SiblingLoss.md) and [delayed meetings](Climb/Delayed.md). It gives reproduction commands for the sample and distinguishes finite checks from conditional arguments.

### What Lean checks

[![README and finite Lean checks](https://github.com/placeparks/lean-proofs/actions/workflows/pointwise.yml/badge.svg?branch=main)](https://github.com/placeparks/lean-proofs/actions/workflows/pointwise.yml)

- [Pointwise.lean](Climb/Pointwise.lean) proves the binary shift and parity identities, early meeting exclusions and the exact four losses among sixteen parents at level 4.
- [Shared.lean](Climb/Shared.lean) bounds how many choices of the next bits keep both paths on the same parity sequence in §6.
- [Cylinders.lean](Climb/Cylinders.lean) and [Stopped.lean](Climb/Stopped.lean) partition the parents by the first qualifying gap in odd counts. Lean checks coverage, no duplicates, and the exact size of each selected class.
- [LossCount.lean](Climb/LossCount.lean) supplies the counting inequality used by `Stopped.level_loss`. The selected fraction and each class's success-rate gap remain explicit hypotheses.
- [Delayed.lean](Climb/Delayed.lean) proves the finite meeting implications in §9.

**Next formal milestone.** Turn the finite count in `Shared.prefix_wait` into a bound on the expected waiting time under the changed sign probabilities in Lemma 6. See the [formalization roadmap](Climb/Pointwise.md#formalization-roadmap) for the remaining estimates.

**Independent review requested.** [Join the discussion of Lemmas 4 and 6](https://github.com/placeparks/lean-proofs/issues/1). Version 2 clarifies the stopping rule, the external assumptions and the meaning of a missed deadline. The [review guide](Climb/Pointwise.md#independent-review) identifies the steps to check.

## Diagonal routing for localized Collatz density

[Diagonal routing](Routing/Diagonal.md) gives exponent **360** using [Rahil Banthia’s earlier counting theorem](https://github.com/anotb/collatz-density-local/tree/0f1a66dc3d2ceb5f80d608447a8b6fc637759502), whose original application gave 2560. For every natural number $N$, at least $\lfloor N/2^{2^{360}}\rfloor$ odd integers $s$ in $N/5<s<N$ reach 1 within both $\lfloor10.42818\ln s\rfloor$ ordinary steps and $\lfloor3.47606\ln s\rfloor$ Syracuse steps.

Banthia’s [exponent-32 theorem](https://github.com/anotb/collatz-density-local/blob/0571e7e7dc36bbb10bb3e2e3b3dd17a5909dc60a/Level/Five/Audit.lean#L38-L45) implies this numerical bound. It counts starts in the smaller interval $(N/3,N)$ under the same time limits and gives a lower bound at least as large. We compared the statements without replaying that proof. [Review the diagonal construction and its seed theorem](https://github.com/placeparks/lean-proofs/issues/3).

The [full Lean build and kernel replay](https://github.com/placeparks/lean-proofs/actions/runs/48899139280) passed on 12 December 2026. Read the [exact checked statement](https://github.com/placeparks/lean-proofs/blob/309627d58a47ebb898aa228a8f8cc8146973b37f/Routing/Check360.lean), [density proof](Routing/Density360.lean) or [reproduction instructions](Routing/Verification.md). The bound is zero below $2^{2^{360}}$. The Collatz conjecture remains open. Independent review and priority assessment are outstanding.

## When can a Collatz trajectory meet a smaller one?

[Smaller Collatz sources during a long odd run](Climb/README.md) narrows two probabilities from [rStation paper 100](https://rstation.ai/problems/collatz/papers/100). It also counts actual integer and prime starts whose initial rise is missed by every smaller orbit, even when those orbits have unlimited time. Two independent integer calculations check the numerical bounds. Lean verifies that allowing meetings at any time on both sides gives an equivalent formulation of the full conjecture.

## Can we prescribe the odd steps of a Collatz trajectory?

[Prescribing odd steps in inverse Collatz paths](SlowCollatz/README.md) constructs families of positive integers that first reach 1 at a chosen time. On every interval before a fixed eight-step ending, their odd counts stay within 24 of a prescribed profile. The note also proves sharp observation thresholds of 18 and 19 base-three digits for two rates in a worst-case backward search.

The proof combines exhaustive integer checks with a written argument. Lean checks the inverse arithmetic and the passage from local inequalities to path bounds. The full Collatz conjecture remains open.

## How many multiples cover every digit?

[A proposed answer to MathOverflow 510456](DigitCover.md) gives a single formula for every base and positive multiplier. It uses a fixed number of operations on large integers. The [Python implementation](digit_cover.py) and [independent checks](test_digit_cover.py) accompany the written proof. The general formula has not been formalized in Lean.

## How long does a Collatz orbit stay odd?

[Collatz.lean](Collatz.lean) independently formalizes the known result [A004767 on Left to Solve](https://lefttosolve.com/p/oeis-a004767) using only Lean’s standard library.

For odd inputs, take the shortened step T(m) = (3m + 1) / 2. The theorem `Collatz.main` says that T(m) is odd and larger than m precisely when m = 4n + 3 for some natural number n.

More generally, `Collatz.oddRun_iff` says the first r values, counting m itself, are all odd exactly when 2^r divides m + 1. The key identity for odd m is

    2(T(m) + 1) = 3(m + 1).

Each odd step removes exactly one factor of two from the value plus one. For example, 7 + 1 = 8 has three factors of two, so 7 → 11 → 17 → 26 starts with exactly three odd terms. This describes the initial run only. The full Collatz conjecture remains open.

### Check the odd-run proof locally

With Lean 4.19.0 or Elan installed, run the following in the repository directory.

    lean Collatz.lean

The file prints the axioms used by both theorems. No Mathlib download is needed.

## How late can a digit cube first reach 1?

[Left to Solve A351876](https://lefttosolve.com/p/oeis-a351876) asks whether every positive start that reaches 1 within 30 steps already reaches it within 10. The [OEIS definition](https://oeis.org/A351876) takes the product of all nonzero decimal digits and cubes it at each step. Call this map F.

**Sharpness, checked in Lean.** Run `lean DigitCubes.lean` to check [the proof](DigitCubes.lean) that 55 first reaches 1 at step 10. The 48-digit calculation used there is proved equal to the unrestricted recursion for this orbit.

    55 → 15625 → 27000000 → 2744 → 11239424 → 5159780352
       → 54010152000000000 → 8000000 → 512 → 1000 → 1

**Partial result, checked by exhaustive computation in Python.** Any trajectory that first reaches 1 after more than 10 steps must have a value **after the start and before that hit** with at least 201 digits even after deleting trailing zeros. This leaves the full conjecture open. The bound concerns intermediate values. A small starting value alone does not guarantee it.

### Why the finite check works

Write R(x) for x stripped of trailing decimal zeros. For positive x we have F(R(x)) = F(x). Every R(F(x)) is a cube whose root has no prime factors outside 2, 3, 5 and 7, because each digit factors over those primes. Removing tens from the cube removes triples of factors of ten. The remaining root cannot contain both 2 and 5.

Run `python digit_cubes.py` to reproduce the [finite check](digit_cubes.py). It enumerates all 599,536 such positive cubes below 10^200, using roots of the form 2^a 3^b 7^c or 5^a 3^b 7^c (a positive in the second family). It checks the following two facts about the 14 numbers in BASIN, a set containing 1.

1. Every enumerated x with R(F(x)) in BASIN is itself in BASIN.
2. Every member of BASIN reaches **literal** 1 within nine applications of F, without stripping zeros.

Suppose a trajectory reaches 1 and all its normalized values from step one through that hit are below 10^200. Work backward from 1 using fact 1. The normalized first value must belong to BASIN. Fact 2 and F(R(x)) = F(x) then give an actual hit by step ten. This also works when the normalized first value is 1 but the actual value is a higher power of ten, since the next actual step gives 1.

The two families follow the split in [reduction R1 by @baenregod](https://lefttosolve.com/p/oeis-a351876). No claim of priority is made for the bound.

## Which composite numbers can start long progressions?

[The research note on A113459](PrimeSignature.md) proves a restriction on progressions with a fixed multiset of prime exponents. If the length exceeds half the composite starting value, that value must be a product of two distinct primes. The note also derives a prime-interval criterion under Dickson’s conjecture. The original problem remains open.

Run `lean PrimeSignature.lean` to check the arithmetic lemmas and `python prime_signature.py` for finite tests of the construction.

## Keeping this index current

Link each new research note or PDF here when publishing it. Update the verification status when a proof changes. The [repository check](.github/workflows/pointwise.yml) flags missing publication links and broken local file links in this index and the preprint guide. It also runs the [finite proof checks](Climb/verify_pointwise.py) with Lean 4.19.0. The [exponent-360 build](Routing/Verification.md) uses a separate toolchain and workflow.
