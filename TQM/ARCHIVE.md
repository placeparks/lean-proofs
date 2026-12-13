# TQM research archive

Hannan Shoukat · [ORCID 0009-0007-8885-691X](https://orcid.org/0009-0007-8885-691X) · 13 December 2026

This is an unrefereed research record. The release publication times document public disclosure on GitHub. Local creation times, hashes and commit dates cannot establish historical priority. No claim of priority, outside endorsement or field effectiveness is made. OpenAI Codex provided the mathematical development, code, analysis and writing under Hannan Shoukat's research direction.

## [Benchmark and review supplement](https://github.com/placeparks/lean-proofs/releases/tag/tqm-archive-v0.2)

This revision adds the [internal referee report](review/model-referee.md), [prior-art assessment](review/README.md), [inspection-limit proof](review/Refusal.lean), [benchmark analysis](validation/README.md), [replication](validation/replication.md) and [two-page brief](validation/TQM-review.pdf). The decision rules and fixed draws are unchanged. The term review in the filenames describes technical checks by Codex. No external human reviewer is credited. Check the release record for the server publication time and the downloadable files for checksums.

## [Initial disclosure](https://github.com/placeparks/lean-proofs/releases/tag/tqm-archive-v0.1)

GitHub recorded publication of v0.1 at 11:45:38 UTC on 13 December 2026, or 16:45:38 in Pakistan. The two attached ZIP files are the unchanged local snapshots from before the follow-up technical review. Both are disclosed together. The repository also includes a dated warning and a local [analysis plan](validation/protocol.md) with fixed draws. The plan was written before fetching the data. The initial release followed the download and preceded evaluating the outcomes. This is an exploratory study.

| File | SHA-256 |
|---|---|
| TQM-corrective-action-prototype.zip | `70404f81e7808bb8b144f664fc5e15dca5d64e3132c588c91720cfc60a17aa6d` |
| TQM-verified-power.zip | `e5a1b177d32966e7f9d52a40cf6b106189cf4be55cce0530b1b70d3e8858dbce` |

## Qualification identified in technical review

The 5% reporting bound protects **full-information screen failures**. Withholding credit for lack of inspection capacity is different. For example, suppose 200 controls and 200 treated units have 40 and 17 true defects respectively. The complete screen passes. With a 127-inspection cap the truthful log needs 136 clean checks, so the audit cannot give credit. Omitting one treated defect leaves 184 recorded passes and lowers the first threshold to 125. When the hidden defect is after position 125 the audit passes, an event with probability 59/184 or 32.07%. The next threshold is beyond the cap. This does not contradict the two theorems. It rules out a broader interpretation of the second one.

Separate Codex checks are internal technical reviews. Human peer review remains outstanding. Closely related work exists on risk-ratio inference, sequential audits and conditional error control. The 30.17 percentage point improvement in one example is relative to the original product rule. It does not establish superiority to existing methods.
