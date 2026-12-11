# Checking the routing lemmas

The five files below use Lean 4.35.0-rc2. The first four need only Std. [Growth.lean](Growth.lean) uses the Mathlib revision pinned in [Banthia’s project](https://github.com/anotb/collatz-density-local/tree/0f1a66dc3d2ceb5f80d608447a8b6fc637759502). None depends on a compiled Collatz theorem. These instructions use Bash, Git and elan.

## Signed windows, diagonal placement and reduction modulo an odd number

From this directory, run

```sh
set -eu
version=leanprover/lean4:v4.35.0-rc2
elan toolchain install "$version"
out=$(mktemp -d)
for module in Window Pack Weave Project
do
  LEAN_PATH="$out" lean +"$version" -DwarningAsError=true -o "$out/$module.olean" "$module.lean"
done
```

* [Window.window](Window.lean) bounds the number of residues without the required equal-length signed expansion. The proof works for every integer $t\ge64$.
* [Window.pack_bound](Pack.lean) counts failures for an arbitrary number of successive windows, with any odd multiplier and any incoming carry. Every step constructs both lists and passes the actual integer quotient to the remaining windows.
* [Window.all_windows](Pack.lean) specializes to $Q=3^{67}$, $D=65536$, $t\ge2^{87}$. At most a fraction $2^{-57}$ of binary inputs fail. This is a bound before block completion and before reduction to the ternary group.
* [Window.diagonal_count](Weave.lean) proves the same bound for pairs of exponent arrays. `Ordered` requires strict descent, positivity and the upper bound on every middle exponent. `weave_packed` proves the integer identity for the sum after diagonal placement.
* [Window.projected](Project.lean) bounds the missing fraction by $2^{-56}$ modulo every odd $p\le2^M$. Each represented class has a witness $0\le x<2^M$ with the ordered arrays above and $2^{64}x$ in that class.

**What remains between the two parts** is to construct the leading exponents, prove that the blocks are legal, and repair the binary carry with the allowed number of extra pairs. This would turn the witnesses of `Window.projected` into members of the difference set needed for growth. The iteration on fibers and the final connection to the counting theorem also remain open in this formalization.

## Growth

Keep the shell variables above and run

```sh
src="$PWD"
git clone https://github.com/anotb/collatz-density-local.git "$out/local"
cd "$out/local"
git checkout --detach 0f1a66dc3d2ceb5f80d608447a8b6fc637759502
lake exe cache get Mathlib.Combinatorics.Additive.PluenneckeRuzsa Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Tactic.Linarith
lake env lean -DwarningAsError=true -R "$src" -o "$out/Growth.olean" "$src/Growth.lean"
```

[DiagonalGrowth.growth](Growth.lean) proves the one-step inequality whenever the difference set has size at least $100P/101$. The corollary `DiagonalGrowth.both` accepts the exact hypothesis of Section 2 and covers both signs of the translation set. The proof uses Mathlib's Plünnecke–Ruzsa theorem. Applying it to Collatz requires proving the cardinality hypothesis for the actual set of translations.

Each file prints the axioms of its main result. Expect only `propext`, `Classical.choice` and `Quot.sound`. The compiled modules were also replayed with the corresponding Lean toolchain’s `leanchecker`. Independent mathematical review is still outstanding.

The original [parameter checks](Diagonal.lean) use Lean 4.19.0. See the [research note](Diagonal.md) for the proof and remaining gaps.
