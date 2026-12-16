# Constant Algebraic Rank Bounds for Simple Minimal Σ^kΠΣΠ^d Identities in Characteristic Zero

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.25264245](https://doi.org/10.5281/zenodo.25264245)  
**Source Problem:** [arXiv:2504.14729](https://arxiv.org/abs/2504.14729)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf)

## Quick Idea (Overview)

[![Research Overview](OVERVIEW.png)](OVERVIEW.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/garg-oliveira-sengupta-shalmon-shpilka-2504-14729-spsp43/raw/main/OVERVIEW.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/garg-oliveira-sengupta-shalmon-shpilka-2504-14729-spsp43/raw/main/RESEARCH_NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.25264245)

We resolve the open problem posed in the conclusions of Garg, Oliveira, and Sengupta (FOCS 2025, arXiv:2504.14729) and Garg, Oliveira, Sengupta, Shalmon, and Shpilka (CCC 2026, LIPIcs.CCC.2026.17), settling the qualitative characteristic-zero case of Conjecture 28 of Beecken, Mittmann, and Saxena (2013): there exists a function R(k, d) such that over every field K of characteristic zero and in any number of variables, every simple and minimal depth-4 identity sum_{i=1}^k prod_{j=1}^{m_i} P_{i,j} = 0 with deg(P_{i,j}) <= d satisfies trdeg_K({P_{i,j}}) <= R(k, d) and dim_K span_K({P_{i,j}}) <= C(R(k, d) + d, d). In particular R(4, 3) < infinity, and combined with Theorem 2 of Beecken, Mittmann, and Saxena this yields deterministic polynomial-time black-box polynomial identity testing for Sigma^k Pi Sigma Pi^d circuits for every fixed (k, d) in characteristic zero. Conversely, we give elementary infinite families refuting Gupta's colored radical Sylvester-Gallai conjectures (ECCC TR14-130, Conjectures 1, 30, 31, 32) even at c = 1, both for forms of exact degree d whenever k >= 4 and d >= 2, and for forms of degree at most d whenever k >= 3 and d >= 3 (including the degree <= d non-linear Edelstein-Kelly conjecture at k = 3, d >= 3), explaining why the induction must track the vanishing circuit identity across quotients rather than radical incidence alone. The proof proceeds by self-contained lexicographic induction on (d, k) from the base case k = 2 inside Ananyan-Hochster strong quotient rings, combining an outer priority-core and strong-span reduction with a terminating bounded-strength frozen-block construction, separated-sum anchor extraction, prime-height peeling, pre-quotient hull transfer, and an explicit cubic bound C_IB(d) = d(d+1)(d-2)/2 on disjoint-block non-primality.

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Notes

- **AI assistance.** The proof search, computational verification, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_garg_oliveira_sengupta_shalmon_shpilka_2504_14729_spsp43,
  author       = {Linh V. H. Le},
  title        = {Constant Algebraic Rank Bounds for Simple Minimal Σ^kΠΣΠ^d Identities in Characteristic Zero},
  year         = {2026},
  doi          = {10.5281/zenodo.25264245},
  url          = {https://doi.org/10.5281/zenodo.25264245}
}
```
