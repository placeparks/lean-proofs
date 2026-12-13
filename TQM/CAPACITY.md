# How much inspection capacity does the power gain require?

**With a 127-check cap and a feasibility check, v2 gains 3.7850 percentage
points of power over unrestricted v1 at slightly lower mean effort.**
In this synthetic cohort, v2 reaches 27.3212% power at 26.6996 checks per
rollout on average. Unrestricted v1 reaches 23.5362% at 26.7419 checks.
The result depends on available capacity. At a common cap of 80 checks,
v1 has higher power.

The [technical review](review/README.md) examines what happens when a reporter conceals an error after a truthful log would exceed the cap. The existing reporting guarantee covers only failures of the complete-data statistical screen. See also the [comparison against a recalibrated score](review/causal-literature.md).

## Exact comparison

Forty units benefit, 40 would have a defect under either process, 320
would have none, and no units are harmed. This is an 80-to-40 reduction
in potential defects. All observed defects are recorded correctly.
The design still requires auditing treated passes, since the reviewer does
not know the logs are clean in advance.

The cap limits additional inspections **on each rollout**. A failed
screen costs zero. With clean logs a successful screen earns credit if its
first threshold is reached by the cap, including equality. Means include
every rollout, including those earning no credit. There is no restarting
or pooling of capacity. Percentages and means are rounded independently.

## Skip infeasible audits

Before inspecting any records, compare the first threshold with the
precommitted cap. If the threshold exceeds the cap, withhold credit
immediately. Every later threshold is at least as high, so no audit
order could earn credit within that cap, even with hidden defects.
At 120 checks this reduces v2's mean effort from 58.23 to 22.63 with
exactly the same decisions.

| Cap | v1 power | v2 power | v1 mean | v2 mean |
|---|---:|---:|---:|---:|
| 60 | 2.6066% | 0.8025% | 1.3067 | 0.4417 |
| 80 | 6.2320% | 5.5776% | 3.8774 | 3.8861 |
| 100 | 10.0139% | 14.1527% | 7.3042 | 11.6868 |
| 120 | 13.5606% | 24.0463% | 11.2544 | 22.6325 |
| 127 | 14.1102% | 27.3212% | 11.9366 | 26.6996 |
| 128 | 14.1796% | 27.6793% | 12.0255 | 27.1579 |
| 150 | 18.0726% | 38.0607% | 17.4492 | 41.6121 |
| Unlimited | 23.5362% | 53.7111% | 26.7419 | 67.7566 |

For clean logs, a passing screen with first threshold $n$ contributes
$n$ checks if $n\le B$ and zero otherwise at cap $B$. Thus mean work
increases weakly with $B$. The program counts all integer caps from 0
through 400. **127 is the largest v2 cap within the unrestricted v1 mean
workload**, since 128 already averages 27.1579 checks. This compares
average inspections across two different cap policies. With the same cap
of 127, v2 spends more on average than v1. The choice of 127 comes from
this planning population and should be fixed before any live assignments.

## Unoptimized audits

Here every successful screen starts the audit, even if the first threshold
exceeds the cap. In that case, the auditor uses the full allowance and
withholds credit. Gained and lost are unconditional fractions of
the same assignments changing from failure to credit or vice versa under v2.
A displayed zero can hide a tiny tail.

| Cap | v1 power | v2 power | Change (pp) | v1 mean | v2 mean | Gained | Lost |
|---|---:|---:|---:|---:|---:|---:|---:|
| 60 | 2.6066% | 0.8025% | -1.8041 | 13.86 | 32.19 | 0.0000% | 1.8041% |
| 80 | 6.2320% | 5.5776% | -0.6545 | 17.72 | 42.39 | 0.1670% | 0.8215% |
| 100 | 10.0139% | 14.1527% | +4.1388 | 20.83 | 51.25 | 4.1572% | 0.0184% |
| 120 | 13.5606% | 24.0463% | +10.4857 | 23.23 | 58.23 | 10.4857% | 0.0000% |
| 150 | 18.0726% | 38.0607% | +19.9881 | 25.64 | 65.09 | 19.9881% | 0.0000% |
| Unlimited | 23.5362% | 53.7111% | +30.1749 | 26.74 | 67.76 | 30.1749% | 0.0000% |

## Reproduction and counting argument

Run `python -B TQM/capacity.py` from the repository root. The calculation
uses integer counts, with rounding only for display. There is no sampling
error or seed. The program checks unrestricted totals against the two
[Lean counts](Power.lean) and compares representative first thresholds with
the full schedule generators. The capped calculation itself is Python.

Let $u,w$ count beneficiaries and persistent cases assigned to control,
respectively, and $v$ count neutral cases assigned to treatment. Among
$2^{400}$ equiprobable assignments the cell has multiplicity
$\binom{40}{u}\binom{40}{w}\binom{320}{v}$. The recorded control and
treated defects are $c=u+w$ and $t=40-w$. The treated-pass manifest has
$m=40-u+v$ entries. We use the mathematical screen on all assignments
as in the Lean totals. Withholding credit for empty arms as in the
operational CLI would remove the single all-control assignment from
both numerators. The all-treatment assignment already fails.

Only the first threshold can be reached with clean logs. At hypothetical
hidden total $h$, the probability of a clean prefix of length $n$ is
$q_h(n)=\binom{m-n}{h}/\binom{m}{h}$, zero when $h>m-n$. For each
passing screen, let $k$ be the first hidden count that would reverse it.
If $k>m$ no checks are needed. Otherwise search for the smallest $n$
meeting these conditions, each monotone in $n$.

* **v2** requires $q_k(n)\le 1/20$ and, if $k+1\le m$,
  $q_{k+1}(n)\le 1/1000$. All larger hidden counts follow because
  $q_h(n)$ decreases weakly in $h$.
* **v1** requires $q_k(n)\le 1/20$ and
  $q_h(n)/r^h\le g^c r^t/20$ for all $k\le h\le m$, using the
  original [product constants](Legacy.lean). Consecutive nonzero terms
  on the left have ratio $(m-n-h)/(r(m-h))$. This drops below one
  after $h=m-n/(1-r)$, so it suffices to check the maximum at
  $\max(k,m-\lfloor n/(1-r)\rfloor)$.

The cap only withholds credit, hence cannot increase either error
probability under the [design assumptions](METHOD.md). These power
numbers depend on this cohort and clean reporting. Other populations and
concealed defects can change both workload and power. Costs here count
inspections only, excluding setup time and any differences in cost per check.

Research direction by Hannan Shoukat. Analysis and code by OpenAI Codex.
