# Lean proofs

By [@placeparks](https://github.com/placeparks) with assistance from OpenAI Codex.

## Pointwise bounds for Collatz deadline losses

[Read the preprint](output/pdf/Collatz-Pointwise.pdf) or see the [example, source and verification instructions](Climb/Pointwise.md). We propose matching bounds at every sufficiently large binary level for how often a number reaches 1 on time while its odd child misses a central deadline. The paper also treats wider gaps between deadlines and the error from late arrivals.

This unrefereed preprint uses external analytic estimates. Lean checks the finite identities and example. The asymptotic arguments remain open to review, and the Collatz conjecture remains unsolved.

## A Lean-verified improvement to the explicit Collatz density bound

[Diagonal routing](Routing/Diagonal.md) reduces the exponent $e$ in [Rahil Banthia’s localized bound](https://github.com/anotb/collatz-density-local/tree/0f1a66dc3d2ceb5f80d608447a8b6fc637759502) from **2560 to 360**. For every natural number $N$, at least $\lfloor N/2^{2^{360}}\rfloor$ odd integers $s$ in $N/5<s<N$ reach 1 within both $\lfloor10.42818\ln s\rfloor$ ordinary steps and $\lfloor3.47606\ln s\rfloor$ Syracuse steps.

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

## Check locally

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
