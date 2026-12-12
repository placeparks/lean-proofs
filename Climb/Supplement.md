# Collatz deadline losses and meetings

[Hannan Shoukat](https://orcid.org/0009-0007-8885-691X) · Research supplement, version 1 · 12 December 2026 · [Authorship and reuse](#authorship-and-reuse)

**Five unrefereed research notes accompany [Pointwise bounds for Collatz deadline losses](Pointwise.md).** A missed deadline leaves open whether the trajectory will reach its target later. The analytic arguments assume the estimates cited in each note. The finite checks below do not establish those estimates, the asymptotic conclusions or the Collatz conjecture. Priority remains unconfirmed.

## What a missed deadline can mean

Among 2,500 sampled pairs of 4,097-bit starts, four pairs disagreed on reaching 1 by step 32,776. One pair had already met by that deadline. All four had met by step 33,433. In a meeting the two paths share a value, possibly at different times. These observations concern a seeded sample of nearby starts. The parent and odd child in the main preprint form a different pair.

## Reading guide

| Question | Note and scope |
|---|---|
| What happened in the sample? | [How long do nearby Collatz paths stay apart?](Separation.md) reports exact small counts and a reproducible experiment for both $3n+1$ and a $3n-1$ comparison. |
| How much disagreement would a counterexample force? | [Local disagreement in finite Collatz tests](Windows.md) proposes a weighted lower bound for nearby starts. At target 1 the argument assumes a counterexample. Target 5 provides a comparison without that assumption. |
| How much can extra time change a test? | [First hits near a late Collatz deadline](LateHits.md) proposes summability estimates for first visits above the critical slope. Its broad interval estimate is used in the following two notes. |
| How often would a parent pass and its odd child miss? | [A square-root logarithmic lower bound for Collatz deadline losses](SiblingLoss.md) proposes a cumulative bound under a counterexample. Its main argument in §§1–5 stands separately from the comparison of nearby starts in §6. |
| Would those losses persist in a longer search? | [Collatz losses that survive a much longer search](Delayed.md) combines the preceding estimates with a residue comparison. The extension factor is fixed before taking the limit. No bound uniform in that factor is claimed. |

The main preprint studies the loss **at each level** near a central deadline, and compares finite and eventual outcomes at late deadlines. The proposed **weighted sums** in these notes require separate arguments. Even an error of order $o(1/\sqrt j)$ at level $j$ need not be summable after multiplying by $1/\sqrt j$.

### Clocks and endpoints

All first-visit tests include time zero. An ordinary step takes an odd input to $3n+1$. A shortcut step takes it to $(3n+1)/2$. Both maps halve an even input. The nearby-start experiment uses ordinary time. The main parent-child comparison uses shortcut time.

The main preprint and the parent-child notes take $2^j<n\le 2^{j+1}$. The nearby-start experiment and the window criterion take $2^j\le n<2^{j+1}$. The experiment gives pairs crossing the upper boundary zero weight in the numerator and retains all draws in the denominator. The window criterion tests both starts using their own bit lengths, even across a boundary. The finite fractions can therefore differ.

## Reproduction

Run the commands from the repository root with Lean 4.19.0 and Python 3.13. Only their standard libraries are needed. The checks were run with Python 3.13.7. Each Lean file prints the axioms of selected theorems.

~~~sh
lean -DwarningAsError=true Climb/Siblings.lean
lean -DwarningAsError=true Climb/Deadline.lean
lean -DwarningAsError=true Climb/Concentration.lean
lean -DwarningAsError=true Climb/Delayed.lean
~~~

| File | What Lean checks |
|---|---|
| [Siblings.lean](Siblings.lean) | The integer identity for parent and child counts and the first odd step of the child. |
| [Deadline.lean](Deadline.lean) | Deterministic meeting rules, clock comparisons, bounds from specified step counts and the example involving 5 and 85. |
| [Concentration.lean](Concentration.lean) | A separate criterion for convergence in terms of orbit meetings, with a density estimate as an explicit hypothesis. |
| [Delayed.lean](Delayed.lean) | The two meeting implications used to compare the original and extended searches. This file is shared with the main preprint. |

~~~sh
python Climb/check_siblings.py
python Climb/check_half.py
python Climb/check_transfer.py
python Climb/check_meetings.py 18
python Climb/test_windows.py --max-j 18
python Climb/check_sample.py
~~~

| Check | Reference output |
|---|---|
| [Parent-child counts](check_siblings.py) | At level 20 with target 1 and deadlines 100 and 105, there are 209,121 odd losses. |
| [Half-length test](check_half.py) | Two methods through level 6 give $V_6\approx0.2310233331$. |
| [Transfer of words](check_transfer.py) | 26,364 word and interval combinations pass. |
| [Exhaustive meetings](check_meetings.py) | At level 18 with width 512, 44,166,457 same-interval pairs disagree and have no meeting by the deadline. |
| [Window rates](test_windows.py) | At level 18 with width 512 and target 1, including boundary crossings gives disagreement rate $59{,}215{,}545/134{,}217{,}728$. |
| [Replay of the largest sample](check_sample.py) | The separate calculation for $3n+1$ gives counts of 4, 3, 0, 0, 0 for disagreement and separation through the four cutoffs. |

### Regenerating the sample

[sample_separation.py](sample_separation.py) uses seed 20261212 and tests its fast method against 960 small cases before sampling. It draws the same pairs for both maps at nine levels. Run the following command to print the metadata and nine rows. Compare the JSON values with [separation.jsonl](separation.jsonl). All 70,500 draws across the nine levels were replayed for this release and the rows matched for both maps.

~~~sh
python Climb/sample_separation.py
~~~

## Authorship and reuse

Hannan Shoukat · [ORCID 0009-0007-8885-691X](https://orcid.org/0009-0007-8885-691X). OpenAI Codex developed the proposed arguments, wrote the notes, Lean proofs and Python programs, and ran the automated checks. Replaying the sample checks reproducibility. Independent mathematical review is still needed.

The original prose in this guide and the five linked notes is available under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). This grant covers only that prose. It leaves code, data, cited works and other repository files under their existing terms.
