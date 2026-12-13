# Results and limits

These results use the original product rule. The [400-unit upgrade](UPGRADE.md) has separate [comparison tables](COMPARISON.md) and an [inspection-cap analysis](CAPACITY.md).

Research prototype · 13 December 2026 · All numbers here are constructed or simulated. See the separate [Red Deer data analysis](field/results.md) for observational comparisons using real measurements.

## How much auditing is needed?

Suppose 1,000 independent fair assignments happened to yield 500 units per arm. Forty control units have verified defects. Ten treated units are charged as defective. The other 490 treated units are available for a random audit. A false claim would give credit for a reduction greater than 20% when the true reduction was at most 20%.

**The primary method requires 170 consecutive clean inspections on this record.** If even one missed defect turns up before the decision, the team needs at least 370 inspections. At seven misses the team must stop for insufficient evidence. Allowing no chance at all of converting a full-data failure into a pass takes 484 clean inspections. This quantifies the price of stronger protection.

Even an optimistic separate-budget comparator needs 228 clean inspections in this example. It is allowed to choose its best split and sharp product factors with knowledge of this record. The 25.44% improvement is specific to this record, the all-clean path and that comparison class. It is neither a universal saving nor a field estimate. The example was selected during development.

[Reproduce the exact calculation](example.py) · [See the comparison proof](METHOD.md#7-a-deliberately-strong-comparator)

```text
Constructed example: 500 control, 500 treated. C=40, T=10, M=490.
Inspection thresholds in order of cumulative misses from zero
  Primary guarded method: (170, 370, 457, 481, 488, 489, 490)
  No benefit of hiding (guard 0): (484, 485, 486, 487, 488, 489, 490)
  Blended, unguarded: (93, 221, 331, 400, 444)
  Equal split:             (255, 444, 484, 489, 490)
  Unblended, unguarded:   (131, 158, 201, 274, 328, 385, 471)
  Blend at n=92, worst clean-path probability/budget = 1.00587525 at h=13.
  Blend at n=93, worst clean-path probability/budget = 0.97302003 at h=13.
  Guard at n=169, probability of no miss if h=7: 0.05061190
  Guard at n=170, probability of no miss if h=7: 0.04950821
Best split by cutoff j starting at zero, optimizing the factor too: [466, 383, 315, 269, 240, 228, 250]
Oracle split minimum: 228
Fewer clean inspections with guard vs oracle split: 25.44%.
Checking h=5 alone would stop at 24, overspending the h=19 budget by a factor of 12.93.
```

## Why keep a second limit?

Hold the same assignment fixed. Suppose there are **17 actual treated defects**. Reporting all 17 makes the product screen fail. If seven are omitted, the log shows 10 and the random auditor faces 490 treated passes, seven of them defective.

| Audit rule | Probability of passing after the seven omissions |
|---|---:|
| Same product, no guard | 71.471004% |
| Same product, 5% guard | 4.999997% |
| Same product, zero tolerance for reversals | 0% |

These are exact combinatorial probabilities rounded for display. They include **every** allowed stop, including stops after the auditor finds a miss. The [second implementation](verify.py) verified all 491 possible hidden counts and detected a deliberately premature stop at 169. Both product rules meet the same overall statistical error guarantee. The difference above concerns one fixed assignment that failed its full-data screen, conditional on which records are omitted. It is not a measured organizational fraud rate.

The tempting 93-check result uses a different unguarded blend. At five hidden defects, its own full-data screen fails, yet its full schedule passes with probability 64.76%. Each screen should be compared with its own full-data rule.

## How often does the method recognize genuine improvement?

The [power calculation](power.py) is exact under a specified scenario. Of D0 opportunities that would be defective under control, D1 remain defective under treatment and the rest improve. No opportunity is harmed. Reporting is complete and audit resources are sufficient. Independent fair coins determine the allocation. Given the treated count among persistent defects, the number of beneficiaries in control is independently binomial. The script sums the exact assignment probabilities over both counts. Neutral units drop out. Power can be much lower under other assumptions.

Illustrative fixed cohorts with 20% potential defects under control
Exact probabilities rounded to 3 decimals in percent
| Opportunities | D0 | 50% reduction | 70% reduction |
|---:|---:|---:|---:|
| 400 | 80 | 23.536 | 81.700 |
| 500 | 100 | 31.610 | 91.976 |
| 800 | 160 | 51.560 | 99.479 |
| 1000 | 200 | 61.457 | 99.916 |
| 1500 | 300 | 76.885 | 99.999 |
| 2000 | 400 | 85.701 | 100.000 |
| 2500 | 500 | 90.982 | 100.000 |

Displayed 100.000 values are rounded. These planning calculations illustrate the cost of low prevalence. Even halving the defect count can be hard to demonstrate if few units could have failed.

## Stress tests on 48,000 synthetic rollouts

[Reproduce with benchmark.py](benchmark.py). Each row fixes all potential outcomes. Each replicate redraws independent assignments, routine reporting and a random audit order. The baseline defect count under control is 80 of 400. The mixed case has 32 persistent defects, 48 that benefit and 32 new harms. The remaining rows assume the treated defects are a subset of control defects. All controls are fully reported. “Half logged” means each true treated defect is independently recorded with probability one half. The error guarantee itself does not require independent omissions.

* **Raw target** compares the two recorded arm rates against a 20% reduction with no uncertainty adjustment.
* **Logs only** applies the full product screen to imperfect routine counts. It illustrates the effect of trusting the logs.
* **Full data** uses the same product factors and 5% threshold with all defects known.
* **Split** gives 2.5% to each of the rollout and the audit, with the same factors as the primary method.
* **Pure** uses the full product with no guard. **Blend** reserves half of the evidence weight for a constant and has no guard.
* **Guard** is the proposed default. It uses the pure product, with a second 5% cap whenever the completed screen would fail.

Seed 185901, 6,000 replications per row, 400 opportunities, D0=80.
Entries are percentages of rollouts passing each rule.

| Scenario | Raw target | Logs only | Full data | Split | Pure | Blend | Guard |
|---|---:|---:|---:|---:|---:|---:|---:|
| Unchanged, complete logs | 13.35 | 0.08 | 0.08 | 0.00 | 0.08 | 0.00 | 0.08 |
| Unchanged, half logged | 97.53 | 24.63 | 0.05 | 0.02 | 0.35 | 0.30 | 0.07 |
| Exactly 20% reduction, half logged | 99.62 | 50.40 | 0.87 | 0.27 | 3.58 | 1.97 | 0.92 |
| Exactly 20% reduction, mixed effects | 99.92 | 51.18 | 0.23 | 0.12 | 1.93 | 1.45 | 0.33 |
| 50% reduction, complete logs | 98.38 | 23.22 | 23.22 | 14.67 | 23.22 | 14.67 | 23.22 |
| 70% reduction, complete logs | 100.00 | 81.65 | 81.65 | 69.35 | 81.65 | 69.35 | 81.65 |
| 70% reduction, 90% logged | 100.00 | 87.90 | 81.88 | 69.43 | 85.72 | 75.25 | 82.13 |
| 70% reduction, half logged | 100.00 | 99.37 | 81.77 | 69.15 | 90.77 | 80.42 | 82.27 |

Mean additional treated-pass inspections per rollout / per passing rollout

| Scenario | Split | Pure | Blend | Guard |
|---|---:|---:|---:|---:|
| Unchanged, complete logs | 0.0 / n/a | 0.0 / 46.4 | 0.0 / n/a | 0.1 / 142.0 |
| Unchanged, half logged | 5.4 / 169.0 | 9.1 / 80.6 | 5.3 / 38.8 | 9.2 / 139.2 |
| Exactly 20% reduction, half logged | 18.6 / 143.0 | 26.1 / 80.5 | 17.4 / 50.7 | 28.2 / 155.1 |
| Exactly 20% reduction, mixed effects | 15.7 / 158.9 | 24.1 / 70.9 | 15.0 / 44.8 | 25.1 / 126.3 |
| 50% reduction, complete logs | 19.1 / 129.9 | 11.0 / 47.4 | 5.8 / 39.2 | 26.2 / 113.0 |
| 70% reduction, complete logs | 76.1 / 109.8 | 38.2 / 46.7 | 25.2 / 36.3 | 71.9 / 88.0 |
| 70% reduction, 90% logged | 95.4 / 124.7 | 45.4 / 51.8 | 34.9 / 44.3 | 90.3 / 103.0 |
| 70% reduction, half logged | 144.3 / 156.4 | 70.1 / 67.3 | 77.9 / 74.0 | 134.0 / 135.1 |

Maximum Monte Carlo standard error for an individual rate: 0.65 percentage points.
Zero observed is not zero risk. These runs do not estimate performance at real sites.

**Interpretation.** In the unchanged scenario with poor logging, a test trusting the logs passed about one quarter of trials. The guard passed fewer than one in a thousand in this simulation. When the real reduction was 50% and reporting was complete, the primary method recognized fewer than one in four improvements. It also required more work per passing rollout than the split rule in the mixed-effects row. Cost depends on how many trials reach the audit and which pass. These simulations motivated the guard and are development evidence, not held-out validation.

The workload counts only additional treated-pass checks. Planning, verifying control positives, retention, sampling, independent reference labels and the full validation census are separate costs. The 5% mathematical guarantee applies to one prespecified claim under the design. Reusing these comparisons to pick the most favorable rule on live data would invalidate it.
