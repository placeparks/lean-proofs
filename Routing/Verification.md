# Checking the routing lemmas

The three files below use Lean 4.35.0-rc2. The first two need only Std. [Growth.lean](Growth.lean) uses the Mathlib revision pinned in [Banthia’s project](https://github.com/anotb/collatz-density-local/tree/0f1a66dc3d2ceb5f80d608447a8b6fc637759502). None depends on a compiled Collatz theorem. These instructions use Bash, Git and elan.

## Signed windows and carries

From this directory, run

```sh
set -eu
version=leanprover/lean4:v4.35.0-rc2
elan toolchain install "$version"
out=$(mktemp -d)
lean +"$version" -DwarningAsError=true -o "$out/Window.olean" Window.lean
LEAN_PATH="$out" lean +"$version" -DwarningAsError=true -o "$out/Pack.olean" Pack.lean
```

* [Window.window](Window.lean) bounds the number of residues without the required equal-length signed expansion. The proof works for every integer $t\ge64$.
* [Window.pack_bound](Pack.lean) counts failures for an arbitrary number of successive windows, with any odd multiplier and any incoming carry. Every step constructs both lists and passes the actual integer quotient to the remaining windows.
* [Window.all_windows](Pack.lean) specializes to $Q=3^{67}$, $D=65536$, $t\ge2^{87}$. At most a fraction $2^{-57}$ of binary inputs fail. This is a bound before block completion and before reduction to the ternary group.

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
