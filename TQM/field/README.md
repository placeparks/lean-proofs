# Can a site hit a target without receiving the study feedback?

**Yes.** In this exploratory reanalysis, 15 of 21 baseline-positive control sites met a hypothetical target of halving their detected methane leak rate. Six of those 15 missed the same target for the number of recorded leaks. Among the 16 controls with no leak detected at baseline, eight had a detection in the final survey. A dashboard restricted to previous trouble spots would omit all eight.

The [computed tables](results.md) examine the outcome, the denominator and the treatment of non-detections. We chose the 50% target for illustration. We have no evidence that operators used this target to declare an individual corrective action effective. **These fractions cannot estimate the false-credit rate.** Routine maintenance, real improvement, changes in exposure, measurement variation and selection on a positive first observation could all contribute.

## Source and design

[Wang et al. (2024)](https://doi.org/10.1021/acs.est.3c09147) investigated leak detection and repair at oil and gas sites near Red Deer, Alberta. Their [study description](https://eartharxiv.org/repository/object/2935/download/5929/#page=6) describes a fall 2018 baseline and fall 2019 follow-up. Operators in the control group did not receive survey results and could perform normal maintenance. Other groups received feedback at different survey frequencies. The primary study and this descriptive reanalysis ask different questions.

The [Harvard Dataverse replication dataset](https://doi.org/10.7910/DVN/OX4QOA), version 1.0, file 5617292, provides the [original workbook](https://dataverse.harvard.edu/api/access/datafile/5617292?format=original) called `Wang_FEMPEA_SI_vf.xlsx`. The default tabular download omits the necessary sheets. The script checks the original file's SHA-256 before opening it.

## Reproduce

Use Python 3.10+ from the repository root. If you already have the original workbook, skip the download and give its path to the script. The commands below use PowerShell.

```powershell
New-Item -ItemType Directory -Force -Path output/tqm | Out-Null
if (-not (Test-Path output/tqm/RedDeer-5617292.xlsx)) {
    Invoke-WebRequest 'https://dataverse.harvard.edu/api/access/datafile/5617292?format=original' -OutFile output/tqm/RedDeer-5617292.xlsx
}
python -B TQM/field/red_deer.py --check
python -B TQM/field/red_deer.py
```

The [script](red_deer.py) uses only the Python standard library. It reads a local workbook, verifies the cohort and compares its output with the checked-in report when `--check` is present. Reading an existing file on any platform works with `python -B TQM/field/red_deer.py /path/to/original.xlsx --check`.

## Decisions and checks

1. Pair each site with **itself** across Surveys 1 and 5. The site table contains 148 distinct sites present at both times, including 37 controls. Keep each arm separate. Ignore intervening rounds, which differ by survey schedule. Verify one site record per site and survey, a stable treatment group, and agreement of site type and operator within each site-survey. Some operator labels change between surveys, so they do not form a stable matching key.
2. Sum all recorded component rates by site and round to reconcile the 389 site totals within 0.000001 kg/day. For the two targets, keep only rows marked `Leak` and exclude vents. Use the sum of `Emission (kg/d)` as a daily mass rate and the number of leak rows as a separate count. Row counts do not distinguish persistent leaks from newly detected ones. The two snapshots cannot measure cumulative annual emissions.
3. A surveyed site with no recorded leak row has zero **detected** leak mass in the primary calculation. A missing survey would invalidate the calculation. A zero baseline does not support a relative drop, so report transitions from zero separately. Count a baseline-positive site as hitting the target if the final reading is at most half its baseline. Give sites equal weight. The sensitivity requiring two positive surveys selects on the outcome.
4. Six large facilities appear only in the component table. Control site 106 has 17 baseline leak rows and 22 follow-up leak rows. One sensitivity includes it. The separate `Repaired_Analysis` table omits control site 104 and can repeat treatment sites across repair categories. A sensitivity restricts the control cohort to its unique site IDs. The tag sheet lacks a site ID.

## What an intervention test still needs

The workbook can stress-test the definitions of improvement. The published experiment concerned survey schedules and feedback. It cannot validate the proposed fair-coin assignment of an intervention to individual opportunities followed by random reinspection of treated passes. There is no documented pre-intervention alarm rule or sequence of corrective-action decisions here. The arm percentages in the report are descriptive and should not be ranked as causal estimates. A prospective test needs a roster of eligible units, the randomization log, a common audit protocol, exposure and follow-up records, and a prespecified outcome.

Hannan Shoukat directed this exploratory project. OpenAI Codex developed and ran this reanalysis. Wang and colleagues conducted the original experiment and published the data.
