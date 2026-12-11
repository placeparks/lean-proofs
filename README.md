# Lean proofs

By [@placeparks](https://github.com/placeparks) with assistance from OpenAI Codex.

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
