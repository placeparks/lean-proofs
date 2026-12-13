# Proposed pilot for a quality team

This is the original product-rule protocol. The separate [400-unit design](UPGRADE.md) requires a fresh preregistration, including its own screen and audit cap. Use only one primary rule.

**Draft for preregistration. No organization has adopted this protocol and no live experiment has started.**

## Decision

Test whether an automated check on a noncritical intake form reduces first-submission errors by more than 20% relative to the current process. For example, check consistency between a product identifier and its unit of measure. Run the trial on a sandboxed workflow where both options are acceptable. Keep every existing production check in place. Correct all detected errors before downstream use.

The intervention checks a known type of error. The primary outcome must detect the actual error independently of whether the check fired. A warning count could rise simply because the new rule sees more problems.

## Before assignment

1. Pick one unit of work, one defect definition, one severity threshold and a fixed observation deadline. Preserve the source record, the first submission and an independent reference. Define how blanks, cancellations and unavailable snapshots will be counted.
2. Confirm that the intervention on one unit cannot teach, delay or influence another. A shared operator learning from warnings could invalidate row-level randomization. A first pilot could use an automated batch transformation isolated per record. If team learning is essential, develop a cluster design before testing.
3. Freeze all eligible IDs and a hash of the roster. Use real operational prevalence estimates from an independent planning period. At 20% potential defects under control and a true halving with no harmed units, the planning example needs about 2,000 opportunities for roughly 86% power. At 2% prevalence the same number of potential control defects would require roughly 20,000. These are scenario calculations.
4. Record the primary endpoint, who can label it, the measurement rubric and process safeguards. Record the test constants before seeing results. The default is an independent fair coin per unit, target 4/5, tilt 103/100, alpha 1/20, reserve zero and guard 1/20. Freeze the code version and endpoint definitions. Prohibit reassigning units to force equal groups.
5. Prespecify secondary measures such as rework minutes, abandoned submissions, downstream defects and queue time. Use them to flag harm. Do not choose a different primary outcome when results arrive.

## Shadow evaluation

An independent custodian retains the complete adjudicated outcomes. The analyst receives a copy containing only routine findings. Keep reviewers blind to arm and routine decision where possible. The custodian verifies every credited control positive and checks that all treated opportunities are accounted for. The analyst locks the pass manifest before the custodian draws a fresh random permutation of its IDs.

Run the audit without changing operational decisions. For validation, have the independent team adjudicate the **entire** cohort, including untreated negatives. This costs more during the pilot. It allows evaluation of the reference process, the audit result and workload. If the team cannot reproduce the endpoint independently, stop and redesign measurement.

Use only the primary plan for the prespecified decision. Run the following analyses as diagnostics on offline copies.

* Replay identical assigned data with 10%, 30% and 50% of treated defects hidden. Include targeted omissions concentrated in a business unit, as well as random omissions. Never alter the real log.
* Compare raw targets, full-information inference, separate budgets and the guarded audit on matched records and common audit orders. Report both workload and the rate of inconclusive decisions.
* Replay a no-change process with frozen ground truth and random dummy assignments. In fully simulated records, include new harms, reduced logging, seasonality in eligibility and different baseline frequencies. Rerandomizing one frozen dataset evaluates calibration on that dataset. It does not create independent field replications.

## What could disqualify the method?

- Any exact counterexample to the advertised error bounds or a disagreement between the audit software and independent path counting blocks a release.
- Missing IDs, post-assignment selection, nonreconstructible defects or shared effects across units make this test unsuitable for that site.
- If audit effort plus verification of controls and setup costs exceeds the value of saved review, report the unfavorable result. The comparison must include cost per decision and time to a decision, not only the shortest clean audit.
- If few plausible improvements can be detected at an affordable cohort size, improve power before asking teams to adopt it.

A pass supports the fixed cohort and endpoint under the design. A second cohort at another time or site is needed to study persistence or transfer. An inconclusive result establishes neither ineffectiveness nor safety. The method cannot certify a management system, release a product, close a mandatory corrective action or authorize any safety-critical change.
