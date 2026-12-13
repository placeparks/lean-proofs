# Retrospective validation using two public datasets

[Two-page research brief](TQM-review.pdf) · [Initial analysis plan](https://github.com/placeparks/lean-proofs/blob/454c8cd8f9ee82b025315252f548455d91be97a5/TQM/validation/protocol.md) · [Fixed assignments and permutations](draws.json) · [Replication](replication.md) · [Technical assessment](../review/README.md)

**What was tested.** Can the procedure recognize better classification on a finite set of records where both algorithms can be run on every case? This gives known paired outcomes and a useful check for missed improvements. It is a retrospective computational benchmark. No workplace was randomized and no team was observed hiding defects.

Hannan Shoukat directed this work. OpenAI Codex specified the protocol, ran the analyses, and prepared the code, figures and text. A separate session of the same model family implemented an integer-arithmetic replication from the archived protocol without reading the primary analysis program or output. Its developer had access to the earlier research. External human review remains outstanding.

## What we found

![Paired errors and exact assignment probabilities, including the competitive score](review-1.png)

In each 400-case roster we compared a nearest-centroid rule with five-neighbor plurality voting. The original source label is the reference. A failure means a wrong category. We counted errors under **both** policies on the same held-out records. The probabilities below average all $2^{400}$ fair assignments for the fixed roster with complete logs. The cap is a limit on checks of treated passes.

| Benchmark | Errors before and after | Prevented / introduced / persistent | v1 unrestricted | v2 unrestricted | v2 at 127 |
|---|---:|---:|---:|---:|---:|
| Steel fault type | 162 to 96 | 95 / 29 / 67 | 17.7420% | 51.1493% | 40.7000% |
| Digit transcription | 45 to 5 | 41 / 1 / 4 | 88.5766% | 99.8581% | 77.5827% |
| Steel, no change | 162 to 162 | 0 / 0 / 162 | 0.0053% | 0.1043% | 0.1043% |
| Digits, no change | 45 to 45 | 0 / 0 / 45 | 0.0412% | 0.8047% | 0.1150% |

In the last two rows credit is a false positive. Their rates describe only these two null populations. The separate [global error proof](../EndToEnd.lean) is what protects the composite null. As in the planning study, theoretical averages include the two empty-arm assignments. Operationally withholding credit when an arm is empty changes each figure by at most $2^{-400}$.

**Recorded outcomes.** We kept one assignment per benchmark, together with an independent permutation and a logging coin per case. No unfavorable draw was discarded. The same draws are paired across variants. With complete reporting, the steel case failed the screen with 81 control and 54 treated errors despite the true 40.74% reduction over the whole roster. The digit case passed after 105 checks with 25 control and four treated errors. Both negative controls received no credit in every recorded replay.

**Stress condition.** We concealed treated errors when their pre-generated logging coin was zero. With 23 steel errors concealed, the audit withheld credit after 124 checks. The exact conditional chance of passing at cap 127 was about 0.01765%. With three digit errors concealed, the recorded audit failed to pass at 127 checks and passed at 157 without the cap. The exact pass chance over audit order at cap 127 was $8740/47369$, about 18.45%. This is outside the reporting guard because the truthful digit screen passes. We skip audits with no reachable threshold at entry. We do not introduce a new mid-audit cost-saving rule after seeing a miss.

**Exploratory analyses added after the protocol.** The cap-specific assignment averages, score comparison, and stronger-guard calculations extend the original analysis. At 127 checks the [adapted conventional score](../review/causal-literature.md) gave 40.1391% on steel and 78.5837% on digits. Its ranking against v2 changes by task. The original v1 comparison by itself substantially overstates the advantage over a competitive alternative.

![Why the stronger guard can force much higher inspection limits](review-2.png)

## What can be reproduced

- [Predictions](predictions.csv) contain only task, one-based source row, reference and two derived category indices. All categories are zero-based. The two implementations agree on every prediction, including 30 steel vote ties and 12 digit ties at the distance cutoff. No exact feature duplicates were found in either training and evaluation set combined. Correlated records from a common writer, process or lot could limit generalization.
- [Exact assignment probabilities](power.csv) give integer numerators and denominators. Divide the allowance sum by an additional 1,000. [Audit replays](audits.csv) include all 16 cases, the stopping thresholds and conditional probabilities as exact fractions. Store large integers as text if importing into a spreadsheet.
- [Sensitivity](sensitivity.csv) compares v2 with the calibrated score and a proposed stronger reporting guard. [Frontier](frontier.csv) computes the stronger guard's clean ceiling in the synthetic planning population. The [review](../review/model-referee.md) gives the proof and assumptions. The stronger method is separate from the v2 program.
- [Cross-check](cross_check.py) compares the stored predictions and full-report credit fractions with the separate implementation. For all 16 audit rows it compares the reachable thresholds, decision, inspection count and exact conditional probability. [Replication notes](replication.md) describe the different counting and distance calculations. Agreement does not validate field assumptions.

For a clean report and given control and treatment counts, let $j$ be the largest passing treated count minus the observed treated count. A negative $j$ precludes credit. The probability of a clean prefix when $h$ adverse labels are hidden among $m$ records is $\binom{(m-K)_+}{h}/\binom mh$ at capacity $K$. It decreases with $h$ and increases with $m$ for fixed eligible $h$. Thus one tests the two first binding totals $j+1$ and $j+2$ if they exist. To average exactly over assignments, sum over control-only defects assigned to control, treatment-only defects assigned to treatment and persistent defects assigned to control. The remaining treated passes consist of beneficiaries assigned to treatment plus neutral units assigned to treatment. The latter have binomial weights, so a cumulative sum through the largest feasible manifest size completes the count. This is duplicated by the sensitivity code for the same screen. The full audit replay uses all hidden totals.

## Data and reproduction

The original data are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) from UCI. These derived tables change the row order, subset cases, recode classes and add predictions, assignment and audit results. The original authors did not participate in or endorse this analysis. No raw data archives are bundled.

1. Buscema, M., Terzi, S. & Tastle, W. (2010). [Steel Plates Faults](https://doi.org/10.24432/C5J88N). The reference has seven types. We trained on 1,541 rows and evaluated 400. Every row describes a fault. These data cannot show that fewer defective steel plates were produced.
2. Alpaydin, E. & Kaynak, C. (1998). [Optical Recognition of Handwritten Digits](https://doi.org/10.24432/C50P49). We used the published 3,823 training examples and selected 400 of 1,797 test cases. Both learning rules were fixed before evaluation.

Use Python 3.10+ from the project root. For the primary analysis we used NumPy 1.26.4 and SciPy 1.17.0 in the existing environment. The separate replication and cross-check use the standard library alone. The figure script uses ReportLab and PyMuPDF. Run without Python optimization flags. The replication verifies published source hashes. The scripts never reshuffle or retune on the result.

```powershell
New-Item -ItemType Directory -Force output/tqm | Out-Null
Invoke-WebRequest 'https://archive.ics.uci.edu/static/public/198/steel+plates+faults.zip' -OutFile output/tqm/uci-steel.zip
Invoke-WebRequest 'https://archive.ics.uci.edu/static/public/80/optical+recognition+of+handwritten+digits.zip' -OutFile output/tqm/uci-digits.zip
python -B TQM/validation/replicate.py
python -B TQM/validation/cross_check.py
python -B TQM/validation/benchmark_real.py --check
python -B TQM/validation/sensitivity.py --check
python -B TQM/validation/frontier.py --check
python -B TQM/validation/brief.py
```

The hexadecimal coin strings are unpacked from the most significant bit, padded to 400 bits. One means treatment or reporting. Permutation entries index the 400 selected cases in ascending hash order, starting at zero. Those conventions clarify the plan. The power calculations use no simulated draws. The simulated omissions and one stored rollout per task cannot estimate workplace underreporting. A live pilot still needs the locked roster, assignment records, measurement validation and inspection cost records described in the [pilot requirements](../PILOT.md).

## What would qualify as a workplace test

A prospective evaluation of **v2** requires a separate plan from the larger original product-rule pilot. For a low-risk task such as noncritical form transcription, freeze one cohort of up to 400 cases, one endpoint and deadline, both classifier versions, independent assignment coins, and the affordable inspection cap. Record the exact code version. Conduct this in shadow mode with all existing production checks retained. Do not use the 127-check illustration as a default or treat a failed run as a reason to try a different cap.

Have an independent custodian retain immutable input snapshots and reconstruct the outcome under both frozen algorithms on every case where replay is possible. Preserve the true arm counts, routine reporting decisions and time-stamped frozen pass list. Draw the audit permutation privately **after** locking the log. Never use the public demonstration draws at a workplace. Keep nonpublic identifiers and raw workplace records out of the repository.

Measure routine missed defects against adjudicated labels, independent reviewer disagreement, time and cost of all verification steps, early refusals and unresolved cases. Separately count reversals of a full-information screen failure and reversals of a capacity-based refusal. Stop on missing IDs, cross-unit effects, broken blinding, indeterminate reference labels or a mismatch between the decision code and the independent replay. A single pilot can test feasibility and expose failures. It cannot establish a universal 5% guarantee by observed frequencies.
