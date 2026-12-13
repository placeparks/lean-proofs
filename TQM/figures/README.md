# Figure sources and interpretation

The three figures are available as individual vector PDFs, SVGs with outlined labels and 300 dpi PNGs. The combined report is in `output/pdf/TQM-power-and-error.pdf` relative to the project root. Figures refer to a theoretical fixed roster with independent fair assignments. No observations from the field study enter these figures.

Use [plate 1](plate-1.pdf), [plate 2](plate-2.pdf) and [plate 3](plate-3.pdf) to insert vector panels into a manuscript with its own captions. Keep the corresponding assumptions and source credits with the panels.

| Figure | Data and units | Interpretation |
|---|---|---|
| [1. Power](figure-1-power.pdf) | [power.csv](power.csv) has 81 rows. Reduction and both credit probabilities are proportions. Integer counts use the common denominator of 2 to the power 80. | With 80 potential control defects and no new harms, vary the number that would persist from 80 to zero. The right panel enlarges the null region. Each line connects adjacent feasible values. |
| [2. Capacity](figure-2-capacity.pdf) | [capacity.csv](capacity.csv) gives the integer totals for each cap over 2 to the power 400 assignments. Mean checks are per rollout. | The first panel shows caps through 220, beyond which both curves have nearly reached their unrestricted values. The workload panel focuses on the original method's range. Feasibility screening is applied to both rules. |
| [3. Error](figure-3-error.pdf) | [envelope.csv](envelope.csv) gives the maximizing triple and exact allowance fraction by active size. [simulations.csv](simulations.csv) gives raw counts, seeds and pointwise 95% Wilson intervals as proportions. | The top panel shows maxima of upper bounds. The bottom panel reports all v2 null scenarios with 50% logging and the follow-up run. It includes the development estimate that exceeded 5%. |

The source CSVs retain long integer fields as decimal strings. Use an arbitrary-precision integer reader when checking the identities. A spreadsheet may round or display large counts in scientific notation. Exact curves have no sampling error under the model. Wilson intervals in Figure 3 measure Monte Carlo uncertainty for the individual runs. They are not intervals for paired differences, guarantees across scenarios or uncertainty about a real workplace.

## Reproduce

Run these commands from the TQM directory with Python 3.10 or later. The data scripts use the standard library. The figure renderer used ReportLab 4.4.10 and PyMuPDF 1.27.2 with Arial and Georgia on Windows. Other systems use PDF base fonts when those fonts are unavailable.

```sh
python -B figure_data.py
python -B stress.py
python -B figure_sim.py
python -B figures.py
```

[figure_data.py](../figure_data.py) computes the exact tables. [figure_sim.py](../figure_sim.py) reruns eight paired scenarios and includes the stored 4,540 repeat passes. Verify that count separately with [stress.py](../stress.py). [figures.py](../figures.py) draws the panels directly from the CSVs. The [study note](../UPGRADE.md) explains the exact risk and proof boundaries.

Research direction by Hannan Shoukat. Calculations, artwork and text by OpenAI Codex.
