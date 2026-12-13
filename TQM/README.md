# Can omitted defects turn a failed quality assessment into a pass?

**Total Quality Management · Hannan Shoukat · Research prototype · 13 December 2026**

[Version history and limitations](ARCHIVE.md) · **Scope of the 5% reporting bound.** It applies when the complete-data screen fails. Incomplete logging can reverse a capacity-related refusal with probability above 5%, even under this design. See the [32.07% example](ARCHIVE.md#qualification-identified-in-technical-review).

## Review and benchmark results

[Two-page brief](validation/TQM-review.pdf) · [Real-data evaluation](validation/README.md) · [Technical review and prior work](review/README.md) · [Additional Lean proof](review/Refusal.lean) · [Research archive v0.2](https://github.com/placeparks/lean-proofs/releases/tag/tqm-archive-v0.2)

Two implementations matched the paired predictions on 800 archived cases. The stored assignment missed the steel classification improvement. The digit task passed with full logs. Simulated omissions increased its inspection requirement from 105 to 157. A recalibrated conventional score almost matched the main design in the original synthetic study and led in one capped benchmark. These results do not establish a workplace benefit or methodological priority. External human review is pending.

A quality team should be able to ask two different questions about a corrective action.

1. When the change prevents too few defects, how often would our experiment still give it credit?
2. Holding the actual assignment and outcomes fixed, how often can incomplete reporting turn a failed assessment into a pass?

The answer to the first question can be reassuring while the answer to the second is unacceptable. Our proposed rule limits both probabilities for a prespecified randomized rollout, followed by a random audit of records marked as passes.

## 400-unit study

The [new study](UPGRADE.md) replaces the original complete-data screen with a calibrated test for a fixed roster of at most 400 opportunities. Both 5% probability limits hold for the prespecified new rule. The reporting limit applies to failures under that rule. Freeze the version before assignment.

| Planning comparison with a true 50% reduction | Power | Mean inspections |
|---|---:|---:|
| Original, unlimited | 23.54% | 26.74 |
| New, 127 maximum with infeasible audits skipped | 27.32% | 26.70 |
| New, unlimited | 53.71% | 67.76 |

These are exact calculations with 80 potential control defects, 40 persistent defects, no new harms and complete reporting. The original rule wins at an 80-check limit. No live trial has taken place. See the [cost study](CAPACITY.md) and [simulation checks](COMPARISON.md).

[Figure 1 · Power and the null boundary](figures/figure-1-power.pdf) · [Figure 2 · Inspection limits](figures/figure-2-capacity.pdf) · [Figure 3 · Error and uncertainty](figures/figure-3-error.pdf) · [Source tables](figures/README.md)

Lean checks the multistage audit, random ID permutation, rollout calibration algorithm, online decision, two error guarantees, hard inspection limits and exact shortcut. Start at [EndToEnd.lean](EndToEnd.lean) and [Effort.lean](Effort.lean). See the [verification scope](UPGRADE.md#evidence-and-scope-of-verification), [axiom reports](lean-checks.txt) and [Python tests](python-checks.txt).

## Original product method and 1,000-unit illustration

**One constructed example.** Among 500 treated opportunities, 17 are defective. The team reports 10. The control group has 40 verified defects in 500 opportunities. If all 17 treated defects had been reported, the full-information test would withhold credit. With seven left out, the audit could still pass **71.47%** of the time under a rule controlling only the overall statistical error. The proposed guard lowers that chance to **at most 5%** while retaining the overall 5% limit. Both methods are our constructions. The percentages come from exact path counts, not observations of a company's behavior.

A clean audit in the same initial record can stop at 170 inspections. A conventional separation of the error allowance between the randomized experiment and the audit needs at least 228 within the comparison class. Requiring absolutely no gain from hidden defects raises the minimum to 484. The savings depend on the record, design and audit path.

**Power of the original rule.** In a particular 400-unit scenario, even a real halving of defects had only a 23.54% chance of earning credit. Under the same assumptions the figure rises to 85.70% at 2,000 units. The test should be planned around the number of potential defects, and cannot be applied retrospectively to an ordinary before-and-after comparison.

| Start here | What it contains |
|---|---|
| [Method and proof](METHOD.md) | Decision rule, assumptions, sharp multiplier condition, reporting guard and inspection schedule |
| [Novelty assessment](PRIOR.md) | Closest papers, direct overlaps and challenges to the originality claim |
| [Results](RESULTS.md) | Exact comparison, 48,000 synthetic rollouts and prospective power |
| [Red Deer field analysis](field/README.md) | Real data illustrating how denominators and outcome choice affect quality claims |
| [Pilot protocol](PILOT.md) | A proposed shadow trial for a low-risk process change, with reasons to stop |
| [Evidence.lean](Evidence.lean) and [Clean.lean](Clean.lean) | Formal checks of the statistical core and clean-path minimum, with [axiom reports](lean-checks.txt) |

The candidate contribution is a specific way to link a randomized improvement claim to a limit on the benefit of omitted failures, and to compute its inspection cost. Historical priority is unresolved. The example does not show that existing industry rules have a 71% failure rate. The field analysis cannot validate this new method.

## Reproduce locally

From this directory, use Python 3.10 or later. No third-party Python packages are needed. The benchmark is the slowest step. The stored results used Python 3.13.

```sh
python -B -m unittest discover -v
python -B example.py
python -B verify.py
python -B power.py
python -B benchmark.py
```

For the calibrated study, run the following from this directory. The first command scans every eligible null population. The last command is a synthetic example with 40 verified control defects, 10 charged treated defects and 190 treated passes. At a cap of 120, a completely clean audit earns credit at check 81. One miss pushes the next threshold to 123, beyond that cap.

```sh
python -B exact.py
python -B capacity.py
python -B comparison.py
python -B stress.py
python -B exact.py --controls 200 --treated 200 --verified-control-defects 40 --charged-treated-defects 10 --audit 0000000000 --capacity 120 --design-confirmed
```

Review [all requirements](UPGRADE.md#what-stays-fixed) before using the confirmation flag. Do not divide a larger roster into smaller experiments to fit. The original method remains available for separately planned studies.

To see the first step of the **original synthetic design** with 500 units per arm, run the following command. These counts happen to be equal under independent fair coins. The method is invalid for a forced 500/500 allocation. The confirmation flag refers to the assumptions in the method.

```sh
python -B certify.py --controls 500 --treated 500 --verified-control-defects 40 --charged-treated-defects 10 --audit 0000000000 --design-confirmed
```

Supply the cumulative prefix in the original random order. Use 0 for clean and 1 for a missed defect. The prototype does not randomize units, lock a manifest, manage audit identities or authenticate observations. Its example outputs are research decisions only. For the real data, see the [separate workbook instructions](field/README.md#reproduce).

The Lean files require Lean 4.19.0 and Mathlib v4.19.0. With elan and Lake installed, run the following commands here. An existing matching Mathlib environment also works.

```sh
lake update
lake exe cache get
lake env python -B check_lean.py
```

The script builds the proof modules in a fresh temporary directory with warnings as errors and checks the reported axioms. It runs [Replay.lean](Replay.lean) separately from the mathematical proofs. That runtime test checks the integer calibration for 400 units, the example schedule, rejection of an unsafe schedule and two audit paths. Use `--jobs 1` to reduce memory use. The local build used an existing Lean 4.19.0 and Mathlib v4.19.0 installation with the same script.

**Contributions and status.** Hannan Shoukat initiated the TQM project and directed its goals. OpenAI Codex devised this prototype, carried out the targeted literature screen, developed the proofs and software, ran the experiments and drafted these notes. The authors of the field study collected the underlying data. No external validation, independent review or human-subject trial is claimed.
