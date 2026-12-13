# Comparison of the two guarded rules

## Exact power when every defect is reported

Each row fixes a 400-unit population with 80 potential defects under control.
All treated defects persist from control. The audit is allowed to finish.

| True reduction | Original | New | Change in percentage points |
|---|---:|---:|---:|
| 0% | 0.053% | 0.484% | +0.432 |
| 20% | 0.731% | 4.545% | +3.814 |
| 30% | 2.633% | 12.273% | +9.640 |
| 40% | 8.733% | 28.291% | +19.557 |
| 50% | 23.536% | 53.711% | +30.175 |
| 60% | 50.866% | 81.625% | +30.758 |
| 70% | 81.700% | 96.771% | +15.071 |
| 80% | 97.878% | 99.892% | +2.014 |

At 0% or exactly 20% reduction, a pass is a false positive. Higher is worse in these rows.

## Same draws, same audit order

Python simulation with 6,000 draws per row. Seed 185901 plus zero-based row number.
Each rule uses its own full-data screen. Inspections count additional treated-pass checks.
Means include rollouts that ended without a pass. Gains and losses are counts of changed decisions.

| Scenario | Old pass | New pass | Old mean checks | New mean checks | Gained | Lost |
|---|---:|---:|---:|---:|---:|---:|
| Unchanged, complete logs | 0.08% | 0.37% | 0.1 | 0.5 | 17 | 0 |
| Unchanged, half logged | 0.07% | 0.70% | 9.2 | 27.1 | 39 | 1 |
| Exactly 20% reduction, half logged | 0.92% | 5.23% | 28.2 | 62.0 | 260 | 1 |
| Exactly 20% reduction, mixed effects | 0.33% | 2.90% | 25.1 | 60.7 | 157 | 3 |
| 50% reduction, complete logs | 23.22% | 53.23% | 26.2 | 67.2 | 1801 | 0 |
| 70% reduction, complete logs | 81.65% | 97.02% | 71.9 | 94.0 | 922 | 0 |
| 70% reduction, 90% logged | 82.13% | 96.75% | 90.3 | 109.3 | 877 | 0 |
| 70% reduction, half logged | 82.27% | 97.17% | 134.0 | 149.8 | 895 | 1 |

The mixed case includes 32 persistent defects, 48 beneficiaries, and 32 harmed units.
Reporting percentages apply to treated defects. Control defects are fully reported.
Each simulated rate has Monte Carlo standard error at most 0.65 percentage points.
Development examples informed the rule. The numerical bounds come from exact counting, independent of this simulation.

## Repeat of the high null estimate

When 16 units benefit, 64 remain defective and 320 stay clean, the actual reduction equals 20%. Half of the observed treated defects were logged at random. In the development run 314 of 6,000 trials passed (5.2333%). We retained this row, froze the rule and repeated this scenario with a different implementation of the sampling logic. It passed 4,540 times in 100,000 trials (4.5400%, seed 481720). Both runs simulate assignments and audits. See [stress.py](stress.py) and the [pointwise Wilson intervals](figures/simulations.csv).

The fixed population has an exact upper bound of 4.71931874% on the probability of awarding credit, including reporting omissions. [BoundaryRisk.lean](BoundaryRisk.lean) proves that inequality. A simulated fraction can exceed either the population probability or a bound on it. No simulation is used to establish error control.

These benchmarks allow all planned checks. The [capacity study](CAPACITY.md) counts both the benefit and the workload under binding limits. The [upgrade note](UPGRADE.md) defines both error criteria.
