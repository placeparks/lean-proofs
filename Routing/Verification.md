# Verifying the localized Collatz result

**Passed on 12 December 2026 (UTC+5).** [GitHub Actions run 48899139280](https://github.com/placeparks/lean-proofs/actions/runs/48899139280) checked [commit `309627d`](https://github.com/placeparks/lean-proofs/tree/309627d58a47ebb898aa228a8f8cc8146973b37f/Routing) from a clean Linux checkout. The build compiled the seed, applied the localized counting theorem and checked the result against a separate statement with both maps written out. Kernel replay passed for the three final modules.

The formal target is [Check360.statement](Check360.lean). It writes out the ordinary and accelerated maps and the two bounded existential quantifiers. It requires both time bounds for each counted odd start. Its only input is a natural number $N$. The theorem gives no conclusion about an individual start outside this counted set.

## Reproduce the check

Use Git, Python 3.10 or newer, and Lean with Lake at `leanprover/lean4:v4.35.0-rc2` on the executable path. The main repository's older toolchain is for other notes. The [Linux workflow](../.github/workflows/verify-360.yml) installs the pinned Lean release in a clean environment. From the repository root, with a fresh scratch path outside the checkout, run

```sh
python3 Routing/verify360.py /tmp/lean-density360
```

The [driver](verify360.py) checks out [Banthia’s pinned source](https://github.com/anotb/collatz-density-local/tree/0f1a66dc3d2ceb5f80d608447a8b6fc637759502), gets the Mathlib cache for the imports, builds the upstream counting theorem and Row B certificate, then compiles the local proof modules in order. The full build includes more than a thousand upstream source files. The optional flag `--no-cache` skips fetching the Mathlib cache. The shorter `--seed-only` build stops at `Route360.all_seeds` and does not verify density.

The driver requires axiom reports for `Route360.all_seeds`, `Route360.density` and `Check360.statement` in the full build. It rejects any reported axiom outside `propext`, `Classical.choice` and `Quot.sound`, including `sorryAx`. It then runs Lean’s kernel replay tool on the three final modules. The [job log](https://github.com/placeparks/lean-proofs/actions/runs/48899139280/job/150385337051) contains warnings about large powers in the bridge. Lean left those expressions symbolic and checked the proofs. Kernel replay uses Lean itself. Independent review and priority assessment are separate questions.

<details>
<summary>Selected lines from the successful build, with timestamps omitted</summary>

```text
Lean (version 4.35.0-rc2, x86_64-unknown-linux-gnu, commit 11acb17ec6b07a8f9e9173e6845197929540936b, Release)
Build completed successfully (4440 jobs).
'Window.window' depends on axioms: [propext, Classical.choice, Quot.sound]
'Window.all_windows' depends on axioms: [propext, Classical.choice, Quot.sound]
'Window.weave_packed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Window.diagonal_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Window.projected' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiagonalGrowth.growth' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiagonalGrowth.both' depends on axioms: [propext, Classical.choice, Quot.sound]
'Route360.lead_word' depends on axioms: [propext, Classical.choice, Quot.sound]
'Route360.correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Route360.carry_mod' depends on axioms: [propext, Classical.choice, Quot.sound]
'Route360.cover_from_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'Route360.covers' depends on axioms: [propext, Classical.choice, Quot.sound]
'Route360.all_at' depends on axioms: [propext, Classical.choice, Quot.sound]
'Route360.block' depends on axioms: [propext, Classical.choice, Quot.sound]
'Route360.route_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Route360.seed_of_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'Route360.all_seeds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Route360.density' depends on axioms: [propext, Classical.choice, Quot.sound]
'Check360.statement' depends on axioms: [propext, Classical.choice, Quot.sound]
replaying Seed360
replaying Density360
replaying Check360
Verified Check360
```

</details>

## How the proof fits together

| Component | Mathematical role |
|---|---|
| [Core360](Core360.lean) | Parameters, legal blocks, translation sets, target paths and precision bounds |
| [Window](Window.lean), [Pack](Pack.lean), [Weave](Weave.lean), [Project](Project.lean) | Count signed expansions, place them diagonally and project the count to an odd modulus |
| [Repair360](Repair360.lean) | Lift the leading power modulo $3^{67}$ and correct the high binary carry |
| [Rows360](Rows360.lean), [Cover360](Cover360.lean) | Combine legal pairs and prove the difference-set size bound |
| [Growth](Growth.lean), [Iterate360](Iterate360.lean) | Bound the decrease of the logarithmic deficit and exclude missing routes |
| [Bridge360](Bridge360.lean), [Seed360](Seed360.lean) | Lift residue paths to actual odd integers using [the upstream map](https://github.com/anotb/collatz-density-local/blob/0f1a66dc3d2ceb5f80d608447a8b6fc637759502/CollatzPosDens/Definitions.lean) and prove a bounded seed in every required class |
| [Density360](Density360.lean), [Check360](Check360.lean) | Supply the seed to the localized counting theorem, then check the statement with the maps written out |

See the [upstream attribution](NOTICE), [original notice](NOTICE-upstream) and [license for the adapted sources](LICENSE-APACHE-2.0). The [research note](Diagonal.md) explains the argument.

## Checking individual routing lemmas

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

The connection to the difference set uses `Repair360`, `Rows360` and `Cover360` in the main build above.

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
