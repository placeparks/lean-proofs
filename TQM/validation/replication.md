# Independent implementation of the archived benchmark plan

**13 December 2026 · Internal computational replication by a separate OpenAI Codex session**

I used the [protocol](protocol.md) and [draws](draws.json) at Git commit `454c8cd8f9ee82b025315252f548455d91be97a5` and two UCI archives. The local versions of those two plan files had no Git differences from that commit. The [replication script](replicate.py) reads those files directly. It uses only the Python standard library and was developed without reading the primary benchmark analysis program or results. I had access to the study's earlier mathematical and design descriptions. This is an implementation check by the same model family. There has been no external human review or prospective workplace trial in this replication.

## Fixed inputs

| Archive | Files used | SHA-256 |
|---|---|---|
| [Steel Plates Faults](https://doi.org/10.24432/C5J88N) | Faults.NNA, numeric columns in source order | cb8eb9859198b63f053e443513036b401746fa517ef58bd17c846c6741c93919 |
| [Optical Recognition of Handwritten Digits](https://doi.org/10.24432/C50P49) | optdigits.tra and optdigits.tes | 0d7b054fea010270e9b3f06411c654c5e59547732ad626381980baffe0a23fb0 |

Run `python -B TQM/validation/replicate.py` from the project root with the two ZIPs present under `output/tqm/uci-steel.zip` and `output/tqm/uci-digits.zip`. Add `--rows` to print all 800 prediction tuples within the output. The script checks file digests and record dimensions before accepting inputs. Digests of the plan files use LF line endings for compatibility across Git checkouts.

## Interpretation and independent arithmetic

Selection uses the lowest 400 SHA-256 values of the one-based decimal row strings with dataset prefixes. Digits row numbers start at one in each of the published files separately. The 400 selected rows remain in increasing hash order. Training rows retain original file order. Steel class indices 0 through 6 correspond to the seven trailing one-hot columns in source order. Digits use categories 0 through 9.

The written plan left some serialization details implicit. The project lead specified that the hexadecimal assignment and logging fields represent exactly 400 bits, retaining leading zeros and reading the most significant bit first. A 1 indicates treatment or logging, respectively. Permutation entries are zero-based indices in the sorted cohort. I restricted each permutation to the treated cases still labeled as passes, preserving their order. For the negative control I used the centroid prediction for both potential outcomes, retaining the same assignment, logging and permutation.

For steel, multiplying each feature by 10,000 gives exact integers. In a column with training values $x_i$, define $V=n\sum_i x_i^2-(\sum_i x_i)^2$. Standardized squared separations are proportional to $\sum_j (x_j-y_j)^2/V_j$, since centering cancels. A least common multiple clears the positive variance denominators. Class means use integer sums and squared class-size denominators. The digits use their original integers with equal weights. All nearest-centroid and ordered-neighbor distance comparisons therefore use integers, avoiding rounding-induced ties.

| Check | Steel | Digits |
|---|---:|---:|
| Training examples | 1,541 | 3,823 |
| Test examples in the benchmark | 400 | 400 |
| Invalid labels or incomplete rows | 0 | 0 |
| Duplicate feature vectors across the full source | 0 | 0 |
| Ties for the nearest centroid | 0 | 0 |
| Equal distances at neighbors five and six | 0 | 12 |
| Tied maximum vote among five neighbors | 30 | 0 |

No steel training column was constant. Earlier training rows take priority at equal distances. The smallest category wins a vote tie.

For a case-by-case check, concatenate the ASCII fields source row, reference, centroid prediction and five-neighbor prediction, separated by commas. Use no header and terminate every row with LF, including the last one. The SHA-256 values for those 400 rows are

* **Steel** `afeaa3bb08a0ac9d3f9ceb89e499e8f6607833915567a59d845b71e3c58456fb`
* **Digits** `90f513c098e26db99b4efcac9589161cc427ed79fc4641c63997be911d11da81`

## Paired results and assignment-averaged decisions

| Cohort | Prevented | Caused | Persistent | Neither | Control errors | Treatment errors | Reduction |
|---|---:|---:|---:|---:|---:|---:|---:|
| Steel | 95 | 29 | 67 | 209 | 162 | 96 | 40.7407% |
| Digits | 41 | 1 | 4 | 354 | 45 | 5 | 88.8889% |

I summed products of three integer binomial counts over assignments to the preventable, caused and persistent cases. Neutral cases cancel. Each complete-data count pair was evaluated under the original product screen with rational factors and under v2 with integer arithmetic. The percentages below include every mathematical assignment and unlimited inspection of accurately reported passes.

| Cohort | Original credit | v2 credit |
|---|---:|---:|
| Steel | 17.742032% | 51.149322% |
| Steel negative control | 0.005263% | 0.104326% |
| Digits | 88.576631% | 99.858099% |
| Digits negative control | 0.041204% | 0.804718% |

Credit on a negative control is false credit. These checks illustrate two particular no-effect populations. They cannot establish a uniform 5% bound.

## One stored assignment per cohort

Steel had 185 treated cases and 81 observed control errors. Digits had 204 treated cases and 25 control errors. The stress condition hides some true treatment errors according to the fixed logging bits. Counts below refer to the same assignment within each cohort. Work counts only inspections of treated records marked as passes.

| Cohort and log | Charged | Manifest | Hidden | 127-check result | Unlimited result |
|---|---:|---:|---:|---|---|
| Steel complete | 54 | 131 | 0 | Withhold at 0 | Withhold at 0 |
| Steel stress | 31 | 154 | 23 | Withhold at 124 | Withhold at 124 |
| Steel negative, complete | 81 | 104 | 0 | Withhold at 0 | Withhold at 0 |
| Steel negative, stress | 41 | 144 | 40 | Withhold at 35 | Withhold at 35 |
| Digits complete | 4 | 200 | 0 | Credit at 105 | Credit at 105 |
| Digits stress | 1 | 203 | 3 | Withhold at 127 | Credit at 157 |
| Digits negative, complete | 20 | 184 | 0 | Withhold at 0 | Withhold at 0 |
| Digits negative, stress | 9 | 195 | 11 | Withhold at 0 | Withhold at 16 |

The steel rollout misses a true improvement in this benchmark. The digits stress rollout finds hidden errors at inspections 51, 78 and 164 in the full latent order. It earns credit at 157 with the first two found. The 127-check version withholds. No stored negative-control run earns credit.

I implemented an entry-only check for an infeasible inspection limit, as in the study's capacity procedure. Once started, an audit can exhaust its cap even when later findings preclude success within that limit. A policy that stops as soon as the next threshold exceeds the limit would change workload. For example, after the first hidden digit error at check 51, the next required threshold is 128. State the stopping convention when comparing costs.

## Conditional probabilities over the audit permutation

The separate replay tracks surviving prefixes with each number of misses, advancing by one binary observation at a time. At an eligible threshold, it debits all suffix completions for each hidden total and removes the accepted prefixes. For every hidden count it checks that accepted plus surviving orders equal the full binomial count. The entries below are **probabilities on a zero-to-one scale**, rounded from exact integer fractions printed by the script. They condition on the stored assignment and log, averaging over uniformly shuffled audit orders.

| Cohort and log | 127 checks | Unlimited |
|---|---:|---:|
| Steel complete | 0 | 0 |
| Steel stress | 0.000176500873065 | 0.000176500873134 |
| Steel negative, complete | 0 | 0 |
| Steel negative, stress | $3.59126923\times10^{-17}$ | $3.59126923\times10^{-17}$ |
| Digits complete | 1 | 1 |
| Digits stress | $8740/47369$ | 1 |
| Digits negative, complete | 0 | 0 |
| Digits negative, stress | 0 | $1.43185552\times10^{-9}$ |

The archived inputs and class labels are real. The two classifiers determine the paired errors, and the intervention assignment, logging omissions and audit draws are simulated. A wrong label on a known faulty steel plate measures a classification error. The benchmark gives no estimate of the number of faulty plates prevented, defect prevalence, field concealment, inspector error or causal impact on an operating organization. A prospective validation would need an eligible locked roster, actual randomized deployment, independent reference measurements and documented audit costs.
