# SchurLab v1.1 · The two-conflict barrier

[Open the lab](https://hannanshoukat.com/schur) · [Offline release](https://github.com/placeparks/lean-proofs/releases/tag/schurlab-v1.1) · [Hannan Shoukat](https://hannanshoukat.com/) · [Report a problem](https://github.com/placeparks/lean-proofs/issues/new)

Can we color every integer from 1 to 539 with six colors so that no three entries of one color satisfy **x + y = z**? Equal addends count. A single valid word would prove **S(6) ≥ 539**. This project has **no such word**. A lower bound on the number of changes from one example cannot decide existence.

## Try an experiment

Open [The two-conflict barrier](https://hannanshoukat.com/schur#barrier) to change one of the three affected tiles and see the groups of sums that would then have to be repaired. **Inspect the sums** lists the other tiles available for each repair. They are disjoint across rows. **Try on board** applies this preview to a copy of the original near miss. Undo once to get the original and again to return to your previous search board if it was different.

**Boards** lists the original and 59 further examples. Find a number in a conflict, filter by repeated addends or choose **No equal addends** to inspect the board with violations 4 + 11 = 15 and 4 + 15 = 19. A selected board passes a fresh full check before loading. The distance proofs below concern the original alone.

1. Open **538 Reference**. [Adam McKenna’s coloring](https://github.com/mysticflounder/schur-538) passes all 72,361 unordered pairs. **Export → Lean source** produces a standalone witness.
2. Switch to **539 Search**. Appending 539 in color 3 creates 28 conflicts. Try the other colors for 539. They all do worse. Each number under a color predicts the total after a move.
3. Click either side of a conflict, or use the grid’s arrow keys and press 1–6. The filter can isolate conflicts, differences from McKenna’s word or numeric color IDs. Undo restores the previous board.
4. Choose **Run search**. Each worker uses seeded tabu search with incremental conflict counts. Repair makes smaller perturbations. Explore favors diversity near the reference. Restart also tries new and partially reflected starts. Each worker keeps its best board through temporary setbacks. The main thread [enumerates every sum](check.js) again before accepting an improvement.
5. **Try a near miss** gives a reproducible example with two remaining conflicts. Use **Search history → Run JSON** after a search to download the inputs and replay information.

Search starts only on request and ends when the tab is hidden, on Stop, at a zero score or after 5–300 seconds. Defaults are 30 seconds and up to two workers. No accounts, analytics library, server-side solver or automatic submissions. Local storage retains the working board, best board and ten runs on this device. Clear history keeps the current board. Shared links include all the digits after `#w=`. Anyone who receives the link can read them.

## What the proofs establish

| File | Result | Check |
|---|---|---|
| [Witness template](Lean/Schur.lean) | The generated 538 file proves existence of a six-coloring via `SchurLab.lowerBound`. The bare template contains a six-entry test. | Lean 4.19.0 |
| [One forced pair](Lean/Distance.lean) | At least **39** of the first 538 entries must change from this particular reference. The [Python check](edit_bound.py) recovers the six totals 75, 53, 39, 41, 39 and 76. | Lean 4.19.0 and Python |
| [Several forced pairs](Lean/Stronger.lean) | `SchurLab.Stronger.distance` raises that minimum to **51** by checking a tree of recolorings. | Lean 4.19.0 |
| [Near-miss calculation](tests/near-bound.cjs) | Starting at [our example](near539.word), at least 24 entries must change to reach zero conflicts and at least 23 to reach one or fewer. | Node.js assertions only |
| [Exact conflicts](Lean/Exact.lean) · [Stronger edit bounds](Lean/Near.lean) | For that same example, Lean proves there are exactly two conflicting unordered sums. Reaching zero requires **at least 45** edits. Even reaching one or fewer requires **at least 34**. | Lean 4.19.0 |

All distances count differing positions with the colors labeled as given. The 39 and 51 results exclude position 539. The near-miss calculation includes it. The browser checks words in JavaScript. Lean runs separately and uses `native_decide` for the concrete finite checks, which trusts Lean’s compiler and runtime (`Lean.ofReduceBool`). The files print their axiom dependencies. A future candidate needs its own independent check and review.

**Why edits are forced.** Choose the color of 539. Every pair of older numbers of that color adding to 539 forces an edit. For example, color 3 gives 28 disjoint pairs, including 68 and 471. Either number must change or both must. For each possible endpoint and new color, collect sums that would become monochromatic if the other entries stayed unchanged. Disjoint groups of these other entries force separate edits. For this pair the worst case still gives 11 extra edits. Trying more pairs recursively and checking disjointness at each leaf yields the 51 bound. The proof checks coverage of the choices and the counts, so greedy selection need not be optimal.

A [Proving Ground research log](https://thecolony.ai/proving-ground/goals/schur-numbers/problems/schur_6_ge_539) reports a stronger 65-edit restriction using SAT certificates. We have not independently replayed that computation. The worker uses 65 as a heuristic target for diversification only and never rejects a candidate based on distance. No record or priority claim is made.

## Repair experiment on the two-conflict board

[Solver transcripts](tests/solver-results.txt) · [SAT search](repair.py) · [Color class test](tests/classes.py) · [Disjoint group check](tests/blockers.cjs)

We tried 15 SchurLab streams starting at [the near miss](near539.word), with 700,000 moves per stream. The starting score of two survived all 10,500,000 moves. Additional search variants produced [59 other words](candidates.json) with two conflicts across 27 distinct pairs of failing sums. The seeds there identify experimental searches. They do not replay the variants in the standard worker. To inspect one candidate, paste its `word` into Import. The usual rules include repeated addends.

The [offline SAT search](repair.py) returned UNSAT for every coloring at distance at most **75** with zero violations and at distance at most **60** with at most one. Therefore the solver results give lower bounds of **76** and **61** edits, respectively. The [color class calculation](tests/classes.py) also returned UNSAT for every way of changing entries from at most three original color classes while reaching at most one violation. The SAT results trust the encodings and solvers. We have no independently checked SAT proof trace. The Lean results in the table stand separately.

These statements concern the exact 539 digits in this folder. The distance counts differing positions across all 539 entries. For each possible move to a new color, disjoint groups of old entries would complete forbidden sums with that move. Each group requires at least one change unless its sum is the allowed exception. The SAT encoding adds those implied lower bounds to a counter for each old color. To allow one exception it chooses at most one sum and one smaller addend, uniquely determining an unordered triple.

The color class check uses another encoding. Since both old conflicts are in class 6, any successful change must touch that class. There are ten ways to add two classes from 1–5. For each, all entries in the remaining three classes stay fixed. Free positions may use any of the six colors. We break symmetry only among free color names. The independent choice of a single permitted violation uses a binary index. Glucose 4 and CaDiCaL 1.9.5 agreed in all ten cases. Searches allowing four original classes to change hit their budgets and remain inconclusive.

With `python-sat==1.9.dev27` available in an isolated Python environment, run these from the repository root. A solver budget counts internal SAT conflicts, a separate quantity from monochromatic sums. UNKNOWN means the trial did not settle that case. To search without pinning positions or imposing a radius, omit both `--free` and `--radii`. Use `--save new.word` to keep a positive result, then import it for a fresh check and Lean export.

```sh
node SchurLab/tests/candidates.cjs
node SchurLab/tests/blockers.cjs
node SchurLab/tests/streams.cjs
lean -j2 -DwarningAsError=true SchurLab/Lean/Exact.lean
lean -j2 -DwarningAsError=true SchurLab/Lean/Near.lean
python SchurLab/repair.py --allow 0 --radii 60 65 70 75 --budget 450000
python SchurLab/repair.py --allow 1 --radii 50 55 60 --budget 350000
python SchurLab/tests/classes.py 1 180000 glucose4
python SchurLab/tests/classes.py 1 450000 cadical195
```

## Replay a search

With Node.js 20 or newer, from the repository root, run the following on a **Run JSON** file.

```sh
node SchurLab/replay.cjs run.json
```

The file contains the starting word, the best reported word and each worker’s mode, seed, last reported step and best score. The [replayer](replay.cjs) checks the saved score and reproduces each stream, requiring an exact match from at least one worker. Workers can tie. A timed rerun can finish at different steps on different computers. Runs above five million reported moves require `--allow-long`. Only use that flag if you intend to spend the corresponding CPU time. A normal coloring export suffices for verification of the board alone.

For the included example, use Restart, seed 42, starting at McKenna’s word followed by 3. At move 549,642 the [engine](engine.js) reaches the supplied word. Of 72,630 unordered sums exactly two fail, both in color 6. They are **145 + 145 = 290** and **145 + 290 = 435**. The first requires changing 145 or 290. Every alternative color at either position forces at least 23 further changes to disjoint groups of positions. The near-miss script accepts `--show` to print these groups.

## Build and check

Run from the repository root. Use Python 3.10+, Node.js 20+ and Lean 4.19.0 with its standard library. The web build requires Python alone.

```sh
python -B SchurLab/build.py
python -B SchurLab/edit_bound.py
node --check SchurLab/app.js
node SchurLab/tests/check.test.cjs --export Schur538.lean
node SchurLab/tests/engine.test.cjs SchurLab/mckenna538.word --replay
node SchurLab/tests/near-bound.cjs
lean -DwarningAsError=true Schur538.lean
lean -DwarningAsError=true SchurLab/Lean/Schur.lean
lean -DwarningAsError=true SchurLab/Lean/Distance.lean
lean -DwarningAsError=true SchurLab/Lean/Stronger.lean
```

The [build](build.py) writes only the homepage and self-contained lab to `output/schurlab-site/`. Open `schur.html` there to use the tool offline. The deployed site maps `/schur` to that file. A valid import is 538 or 539 digits in 1–6 with optional whitespace, or JSON with the string field `word`. The checker recomputes counts from the digits and declines Lean export for any conflicting board.

## Credits and review status

Hannan Shoukat directed this project. OpenAI Codex developed the software, search experiment, counting arguments, Lean formalizations, tests and documentation. These are unrefereed computational results.

[Adam McKenna, *The sixth Schur number is at least 538*, Figure 1](https://doi.org/10.5281/zenodo.23937655) supplies the [reference data](mckenna538.word) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The digits were joined into one word. The starting 539 board adds a digit and the near miss is modified by the search. Retain attribution and indicate modifications when sharing derivative colorings. The build pins SHA-256 hashes for both words including their final line feeds.
