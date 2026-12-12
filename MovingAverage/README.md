# When an upper bound falls short
## Two moving-average conjectures and the three-reading boundary

**[Hannan Shoukat](https://orcid.org/0009-0007-8885-691X)** · Independent researcher · 13 December 2026 (Pakistan time) · Unrefereed research note

[Paper](Boundary.pdf) · [Evidence for priority](Priority.md) · [Verification](verify.py) · [Download package](https://github.com/placeparks/lean-proofs/releases/download/arl-boundary-v1/MovingAverage-v1.zip) · [BibTeX](Boundary.bib)

[Research page](https://placeparks.github.io/lean-proofs/moving-average.html) · [GitHub release](https://github.com/placeparks/lean-proofs/releases/tag/arl-boundary-v1) · [Diderot](https://projectdiderot.com/papers/d40f94e1-9363-4744-8e28-9b64163ea3dd) · [alphaXiv](https://www.alphaxiv.org/abs/2612.moving-average-conjectures-boundary) · [aiXiv automated review](https://aixiv.science/abs/aixiv.261212.000008)

[Interactive lesson](https://placeparks.github.io/lean-proofs/moving-average-lesson.html) · [Worksheet](https://placeparks.github.io/lean-proofs/MovingAverage-Worksheet.pdf) · [Instructor key](https://placeparks.github.io/lean-proofs/MovingAverage-Instructor.pdf) · [Independent review request](https://github.com/placeparks/lean-proofs/issues/4)

**Five windows. An upper bound of 4.875.** Toss a fair coin until two consecutive heads appear. Counting completed pairs, the mean wait is five. Now examine triples with weights 1, 2 and 2, and signal on a sum above 3. The last two tosses decide the alarm. The run-length distribution in windows is exactly the same, yet a proposed upper bound changes from 5.5 to 4.875. The paper shows how to keep the failure even when every reading affects the alarm.

### Follow-up on equal weights

The [companion preprint](../MovingAverageEqual/README.md) answers the equal-weight question left on page 6. For each span of at least three, one mixture of three normal distributions violates both conjectures throughout a specified interval of weights around one. The case of a single normal distribution remains open in this project. [Paper](../MovingAverageEqual/EqualWeights.pdf) · [Dated release](https://github.com/placeparks/lean-proofs/releases/tag/arl-equal-v1)

### What is claimed

To the best of our knowledge, this is the first proof that **both** [Zhang, Lai, Govindaraju and Bebbington (2004)](https://doi.org/10.1515/EQC.2004.23) conjectures in equations (24) and (25) hold at span two and admit counterexamples at every larger span. The search found no earlier counterexample to either inequality. The original authors already disproved an equality. Our result concerns their proposed one-sided inequalities.

For each span of at least three the examples allow a continuous input law and strictly increasing weights in time order. The theorem does not say every chart fails. A search cannot prove the absence of prior work. The [search log](Priority.md) links the [direct citations](direct-citations.csv) and [broader title screen](adjacent-search.csv). Earlier sources or corrections are welcome, especially with a page or theorem number and a public date.

### Try the quality decision

Open **Explore.html** in a browser after extracting the package. Start with the 70-window target, then switch between the two fair-coin charts. In the synthetic 101-reading example a team relying on the proposed expression would accept a rule with a mean wait of 72.72 windows against a ceiling of 70. The paper compares a valid classical upper bound using the same inputs. These are mathematical test cases. Field decisions need process-specific validation.

### Reproduction

From this directory run **python verify.py** with Python 3.10 or later, without optimization. It needs no external packages. Compare the result with [checks.txt](checks.txt). It enumerates small cases, checks exact rational identities, compares a recurrence with a generating function for 99 parameter settings, and verifies the 70-window result via a finite sum. The general results are written mathematical proofs. No Lean verification or independent human review is claimed.

[Boundary.tex](Boundary.tex) is the standalone LaTeX source. Build it with **tectonic Boundary.tex**. The diagrams are vector drawings. The interactive page uses the same formulas with floating-point arithmetic. Use the Python program for exact checks.

### Research direction and credit

Hannan Shoukat initiated this search out of curiosity about unresolved conjectures in his own fields. His background combines oil and gas engineering studies at the University of Engineering and Technology, Lahore, master's studies in Total Quality Management at the University of the Punjab, and work across infrastructure supply chains, healthcare and software quality assurance. His earlier [three-way partition work](https://doi.org/10.5281/zenodo.25132088) included a proof of midpoint uniqueness. He directed this project toward practical consequences for decisions about process quality.

> value creation is an art and continuous process
>
> Hannan Shoukat

At his direction, OpenAI Codex identified the conjectures, developed the counterexamples and proofs, conducted the literature screen, drafted the text and wrote and ran the verification code. The paper and search record are open to correction. The [GitHub release](https://github.com/placeparks/lean-proofs/releases/tag/arl-boundary-v1) records a public disclosure date for this version.
