# Priority search · 13 December 2026

**Subject** — Hannan Shoukat's project on two conjectures in one-sided moving-average control charts. OpenAI Codex conducted the search and drafted this record. The findings below are a record of what was located, with explicit limits on coverage.

## Claim and scope

**To the best of our knowledge, this is the first proof that both conjectures in Zhang, Lai, Govindaraju and Bebbington (2004), Eqs. (24) and (25), hold at span two and admit counterexamples at every larger span.** The search also turned up no earlier explicit counterexample to either statement. An earlier isolated counterexample would change that latter finding, even if it left the across-span theorem intact. The search does not establish that the problem remained open everywhere.

The claim concerns the original model with independent, identically distributed real readings and positive weights that do not decrease from oldest to newest. At each span starting at three, the construction works for every such weight list with a strict increase after the oldest weight, with a suitable input law and control limit. At the same time, there are weight lists and distributions for which the conjectures may hold. We do not claim failure for all charts of those spans.

## What must be compared

Start with [the original publication](https://doi.org/10.1515/EQC.2004.23) and the [accessible text](https://www.academia.edu/57014722/A_Note_on_Average_Run_Lengths_of_Moving_Average_Control_Charts). In Section 3 the authors explicitly put forward the conditional inequality (24) and deduce the proposed mean bound (25). Equation (18) checks the square in the numerator numerically. The earlier result about an **equality** in their Section 2 is distinct.

Let p(j) denote j consecutive passes, interpreted as a probability, with p(0) = 1. Write m = k − 1. Use window count throughout. Subtract k − 1 if a source counts observations through the first alarm.

- A single case with p(n+1)/p(n) > p(m+1)/p(m) for n > m would refute (24). Oscillating ratios alone do not suffice.
- For (25), look for a true mean above the sum of p(0), ..., p(m−1) plus p(m)²/[p(m)−p(m+1)]. Showing only that the formula misses the true mean leaves the direction undecided.
- For the full boundary theorem, look for a universal result at k = 2 and a family of failures for every k ≥ 3, under the same weighting rules. The construction in this draft additionally permits absolutely continuous inputs with every reading affecting the decision.

## Close precedents

| Work | What it supplies | How it bears on priority |
|---|---|---|
| [Zhang et al., 2004](https://doi.org/10.1515/EQC.2004.23), pp. 23–27 | Fair binary example at span two. Exact mean 5 and approximation 5.5. | The equality had already been rejected. The earlier example is consistent with the conjectured upper bound. |
| [Kar, Mehrotra and Varshney, 2009](https://arxiv.org/pdf/0908.2954), Eqs. (1), (3), (4) and discussion of Figure 1 | Geometric extrapolation, oscillations and classical bounds. | At extrapolation order k, their expression minus k − 1 is algebraically B in the note. They present it as an approximation. We found no explicit refutation of (24) or (25) there. |
| [Kar et al., 2010](https://surface.syr.edu/eecs/1/), abstract | Two special cases of span-two moving sums. | The abstract does not state the general two-reading inequality. |
| [Hadjicostas, 2021](https://math.colgate.edu/~integers/v11/v11.pdf), introduction and run-length discussion | Bernoulli run distributions, generating functions and starting-index conventions. | Waiting for consecutive ones is classical. The use here is to test the formula at one span longer than the effective run length, then restore dependence on the oldest reading. |
| [Knoth et al., preprint 2021](https://arxiv.org/pdf/2110.10680), p. 4 | Discusses the proposed upper bound in a survey of monitoring methods. | This passage gives no proof or refutation. The wording in the original Section 3 determines the conjecture tested here. |
| [Maghsoodloo and Barnes](https://doi.org/10.1002/qre.2992), sections 5–6 | Normal-model conditional run lengths and different orders of conditioning. | A comparison for selected conditioning orders does not itself settle the universal claim. |
| [Lai, 1974](https://doi.org/10.1214/aos/1176342619) and [Böhm and Hackl, 1990](https://doi.org/10.1214/aos/1176347887) | Classical upper and lower bounds, also displayed by Kar et al., Eq. (4). | The valid upper bound U on page 5 is established background. Its expression here uses the window-count convention. |

## Direct citation checks

Counts describe the index responses obtained during this search. Indexes have different coverage, record types and update dates. They overlap.

| Source | Result and use |
|---|---|
| [Crossref](https://api.crossref.org/works/10.1515/eqc.2004.23) | DOI, authors, references and cited-by count of 9. No citing list inferred from this count. |
| [OpenAlex](https://api.openalex.org/works?filter=cites:W2133980976&per_page=100) | 14 records. All titles and available abstracts screened for relevance, selected passages consulted. |
| [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/DOI:10.1515/eqc.2004.23?fields=title,citationCount,citations.title,citations.year,citations.externalIds) | 10 records. Eight matched OpenAlex by DOI. One points to Hadjicostas. One has no identifier and may duplicate Khoo and Wong. |
| [OpenCitations](https://api.opencitations.net/index/v2/citations/doi:10.1515/eqc.2004.23) | Nine citing DOIs, all represented in the OpenAlex list. |

[Direct citation ledger](direct-citations.csv) preserves 16 leads including uncertain matches. The OpenAlex Zeckendorf title and its authorship data conflict with the Bernoulli-Fibonacci citation in Semantic Scholar. Both entries are preserved pending disambiguation. The ledger distinguishes reading a passage, screening an abstract and inspecting a title. These are not 16 fully read papers.

## Searches beyond direct citations

The table gives the exact OpenAlex searches. For rows 1–6 pass the string as the search parameter of the [Works API](https://api.openalex.org/works), with per_page=100. For row 7 use the listed filter. The [title ledger](adjacent-search.csv) contains the 108 distinct OpenAlex IDs returned across the seven searches. These were screened primarily by title, with selected leads investigated further. The count includes the original paper, overlaps with direct citations and many irrelevant results.

| ID | Query | Rows |
|---|---|---:|
| 1 | "moving average control charts" AND "upper bound" AND "Zhang" | 72 |
| 2 | "moving average" AND "Wetherill" AND "conjecture" AND "run length" | 7 |
| 3 | "moving sum" AND "conditional survival probabilities" AND "average run length" | 1 |
| 4 | "moving average control chart" AND "Bebbington" AND "conjecture" | 1 |
| 5 | "conditional survival probability" AND "MOSUM" | 1 |
| 6 | "weighted sums" AND "Böhm" AND "Hackl" AND "average run length" | 6 |
| 7 | filter=cites:W2043232525&#124;W2044539781&#124;W2168922774&#124;W54824247 | 31 |

The last filter takes citing records for Böhm–Hackl (1990), Ross (1999), Kar et al. (2009) and the two-span report (2010). Web and arXiv searches included the article title, author combinations, Wetherill and Brown, moving-sum and moving-average terminology, conditional survival probabilities, Bernoulli runs, upper bounds, counterexamples, and the numerical pair 4.875 and 39/8. Additional searches followed spelling variations and German and Greek thesis titles. No earlier explicit counterexample was found in those results.

## What could change the claim

The highest-value remaining checks are the complete texts of the partially screened papers, the German dissertation by Gegg, the 2026 MA(w) preprint, other-language sources, and databases such as MathSciNet, zbMATH, Scopus and Web of Science. No exhaustive subscription-database or author-correspondence search is claimed. Search systems can miss equivalent theorems under different notation, recent records and unpublished work.

A reader with an earlier source can help by supplying the exact theorem, page, weight order, alarm convention, and public date. Record the date of the first verifiable public posting separately from the search date. A public release or timestamp establishes disclosure by that date. It cannot exclude an earlier discovery. Neither the code checks nor the literature screen constitute independent peer review.
