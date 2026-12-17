# Constant Algebraic Rank Bounds for Simple Minimal Σ^kΠΣΠ^d Identities in Characteristic Zero

[![Palomar Mechanical Preflight](https://github.com/linh-math-proofs/garg-oliveira-sengupta-shalmon-shpilka-2504-14729-spsp43/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/linh-math-proofs/garg-oliveira-sengupta-shalmon-shpilka-2504-14729-spsp43/actions/workflows/palomar-preflight.yml)

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.25264245](https://doi.org/10.5281/zenodo.25264245)  
**Source Problem:** [arXiv:2504.14729](https://arxiv.org/abs/2504.14729)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

## Quick Idea (Overview)

[![Research Overview](OVERVIEW.png)](OVERVIEW.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/garg-oliveira-sengupta-shalmon-shpilka-2504-14729-spsp43/raw/main/OVERVIEW.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/garg-oliveira-sengupta-shalmon-shpilka-2504-14729-spsp43/raw/main/RESEARCH_NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.25264245)

We resolve the open problem posed in the conclusion of Garg, Oliveira, and Sengupta (FOCS 2025, arXiv:2504.14729) and the open-questions discussion of Garg, Oliveira, Sengupta, Shalmon, and Shpilka (CCC 2026, LIPIcs.CCC.2026.17), settling the qualitative characteristic-zero case of Conjecture 28 of Beecken, Mittmann, and Saxena (2013): there exists a function R(k, d) such that over every field K of characteristic zero and in any number of variables, every simple and minimal depth-4 identity sum_{i=1}^k prod_{j=1}^{m_i} P_{i,j} = 0 with deg(P_{i,j}) <= d satisfies trdeg_K({P_{i,j}}) <= R(k, d) and dim_K span_K({P_{i,j}}) <= C(R(k, d) + d, d). In particular R(4, 3) < infinity, and combined with Theorem 2 of Beecken, Mittmann, and Saxena this yields deterministic polynomial-time black-box polynomial identity testing for Sigma^k Pi Sigma Pi^d circuits for every fixed (k, d) in characteristic zero. Conversely, we give elementary constant-sparsity infinite families refuting Gupta's colored radical Sylvester-Gallai conjectures (ECCC TR14-130, Conjectures 1, 30, 31, 32, and Section 6) even at c = 1 across every (k, d) outside d = 1 and (3, 2): in exact degree d for all k >= 4 and d >= 2, in mixed degrees <= d for all k >= 3 and d >= 3 (refuting the abstract degree <= d non-linear Edelstein-Kelly theorem as stated in FOCS 2025), and for all exact-degree triples 1 <= d_1 <= d_2, d_3 >= d_1 + d_2 + 1 at k = 3. The proof proceeds by self-contained lexicographic induction on (d, k) from the base case k = 2 inside Ananyan-Hochster strong quotient rings, combining an outer priority-core and pseudo-distance covering reduction with a terminating disjoint-block frozen output, unconditional bounded-dimension factorial closure, a disjoint-block Jacobian collapse bound, and a unified cubic disjoint-block non-primality bound C*_IB(d) = (d - 1)(d + 1)(d + 2)/2 valid across all degrees 1 <= m <= d.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.36.0` (`leanprover/lean4:v4.36.0`) and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- **Size.** 23 Lean modules (47,782 lines total), including the 652-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (652 lines, SHA-256 `235bc3ca9091fe75…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `Depth4RankBound.answer` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `Depth4RankBound.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `Depth4RankBound.Depth4Circuit` | Depth-4 algebraic circuit Phi = sum_{i=1}^k prod_{j=1}^{m_i} P_{i,j} of bottom degree <= d |
| `Depth4RankBound.HasRankBound` | Existence of a universal algebraic rank bound R(k, d) in Theorem 1.1 |
| `Depth4RankBound.answer` | Boolean truth value (true) resolving the (k, d) = (4, 3) rank-bound frontier |
| `Depth4RankBound.main_target` | Theorem 1.1 at the first open frontier (k, d) = (4, 3), conditional on AH20Theorem, OS24Theorem, GOSTheorem |
| `Depth4RankBound.mainQuotBound_le_three` | Theorem 3.1 (T(k, d)) for all 1 <= d <= 3, k >= 2, and e >= d |
| `Depth4RankBound.MainQuotBound` | Inductive quotient-ring rank-bound statement T(k, d) at parameters (k, d, e) (Theorem 3.1) |
| `Depth4RankBound.BoundedStrengthBound` | Bounded-strength inductive statement BS(k, d) at parameters (k, d, e, s_0) |
| `Depth4RankBound.AH20Theorem` | Ananyan-Hochster (2020) Theorem A / (I1) strong-subspace package |
| `Depth4RankBound.OS24Theorem` | Oliveira-Sengupta (2024) robust linear SG, strengthening, and graded-quotient package |
| `Depth4RankBound.GOSTheorem` | Garg-Oliveira-Sengupta (2025, SoCG/ECCC TR25-037 and FOCS/arXiv:2504.14729) graded-quotient absolute irreducibility and prerequisite package |
| `Depth4RankBound.reduce_to_algClosed` | Section 1.1 reduction of Theorem 1.1 to algebraically closed fields of characteristic zero |
| `Depth4RankBound.homogenize_circuit` | Proposition 1.4 (Homogenization and irreducible refinement) |
| `Depth4RankBound.gcd_simplify_circuit` | Lemma 1.5(a)-(b) (GCD simplification) |
| `Depth4RankBound.multiplicity_transfer` | Lemma 1.5(c) (Multiplicity transfer across graded homomorphisms) |
| `Depth4RankBound.exists_regPair` | Lemma 2.1 (Regularization via Konig's lemma) |
| `Depth4RankBound.prime_extension_and_factorial_closure` | Lemmas 2.2(1) and 2.5 (Graded freeness, factorial closure, and prime extension) |
| `Depth4RankBound.eval_lifting_general` | Lemma 2.3(i) (Evaluation lifting over affine space) |
| `Depth4RankBound.eval_lifting_hypersurface` | Lemma 2.3(ii) (Evaluation lifting over an irreducible hypersurface Z(H)) |
| `Depth4RankBound.badSet_antitone` | Lemma 2.4(2) (Subalgebra monotonicity B(V_2, C) subseteq B(V_1, C)) |
| `Depth4RankBound.bounded_dim_factorial_closure` | Lemma 2.6 (Bounded-dimension factorial closure A_F in B-strong quotient rings) |
| `Depth4RankBound.mainQuotBound_two` | Section 3 base case T(2, d) |
| `Depth4RankBound.projective_psDist_covering` | Proposition 3.2 (Projective pseudo-distance covering) |
| `Depth4RankBound.pointwise_criterion` | Section 3.2 pointwise monotonicity reduction for ascending thresholds |
| `Depth4RankBound.general_quotient_merge` | Lemma 3.3(i),(iii) (General-quotient gate merging) |
| `Depth4RankBound.surviving_minimal_subcircuit` | Lemma 3.4 (Surviving minimal sub-circuit extraction) |
| `Depth4RankBound.priority_core_dichotomy` | Theorem 4.1 (Priority-core and far-isolated dichotomy) |
| `Depth4RankBound.outer_reduction` | Theorem 4.2 (Outer reduction from T(k, d) to BS(k, d), closing d = 1 directly) |
| `Depth4RankBound.disjoint_block_collapse_bound` | Lemma 5.1 (Disjoint-block collapse bound) |
| `Depth4RankBound.frozen_output_termination` | Proposition 5.2 (Termination and frozen output with beta disjoint blocks) |
| `Depth4RankBound.targeted_quotient_survival` | Theorem 6.1 (Targeted-quotient factor survival on Z(H)) |
| `Depth4RankBound.lifted_strength_transfer` | Lemma 6.2 (Lifted-strength transfer across psi_{Y*, theta}) |
| `Depth4RankBound.disjoint_block_field_intersection` | Lemma 6.4 (Disjoint-block algebraic field intersection) |
| `Depth4RankBound.disjoint_block_nonprime_bound` | Theorem 6.5 (Disjoint-block non-primality bound, d <= 3 with explicit cIB(d) = 20 d^2) |
| `Depth4RankBound.unified_pairwise_dichotomy` | Theorem 6.6 (Unified pairwise dichotomy in R'_theta) |
| `Depth4RankBound.bounded_strength_theorem` | Proof of BS(k, d) via Branches A, B, and C (Section 6.3, d <= 3) |

**Scope:** Mechanized in 22 sorry-free Lean modules and independently verified in Lean using only the three standard axioms (propext, Quot.sound, Classical.choice; zero custom axioms): Depth4RankBound.mainQuotBound_le_three proves Theorem 3.1 (T(k, d)) for all 1 <= d <= 3, k >= 2, and e >= d, and Depth4RankBound.main_target (answer := true) proves Theorem 1.1 at the first open frontier (k, d) = (4, 3) (HasRankBound 4 3), explicitly conditioned on the three published prerequisite packages AH20Theorem (Ananyan-Hochster 2020 Theorem A), OS24Theorem (Oliveira-Sengupta 2024), and GOSTheorem (Garg-Oliveira-Sengupta 2025, SoCG 2025 / ECCC TR25-037 and FOCS 2025 / arXiv:2504.14729). The analytic proof of Theorem 1.1 for arbitrary d >= 4, Corollary 1.2 (PIT via BMS13), and Proposition 1.3 (counterexamples to Gupta's colored radical SG conjectures) are proved in RESEARCH_NOTE.pdf and not formalized in Lean.

**Mechanization boundary:** Independently verified in Lean (22 sorry-free modules, using only the three standard axioms propext, Quot.sound, Classical.choice) for Theorem 3.1 across all 1 <= d <= 3, k >= 2 and Theorem 1.1 at the frontier (k, d) = (4, 3), conditional on explicit theorem hypotheses AH20Theorem, OS24Theorem, and GOSTheorem. Arbitrary degree d >= 4 (via Busé-Chèze-Najib Noether forms and the general Jacobian criterion), Corollary 1.2 (black-box PIT via BMS13), and Proposition 1.3 (counterexamples to Gupta's colored radical Sylvester-Gallai conjectures) are proved analytically in RESEARCH_NOTE.pdf.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=23 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `235bc3ca9091fe75…`, `Defs.lean` `5297b26f9c98cc86…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).

```bash
git clone https://github.com/linh-math-proofs/garg-oliveira-sengupta-shalmon-shpilka-2504-14729-spsp43
cd garg-oliveira-sengupta-shalmon-shpilka-2504-14729-spsp43
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms Depth4RankBound.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) / [`OVERVIEW.tex`](OVERVIEW.tex) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`BoundedStrength.lean`](BoundedStrength.lean), [`BoundedStrengthCaseB.lean`](BoundedStrengthCaseB.lean), [`BoundedStrengthClosure.lean`](BoundedStrengthClosure.lean), [`Common.lean`](Common.lean), [`CubicBertini.lean`](CubicBertini.lean), [`CubicIrred.lean`](CubicIrred.lean), +14 more | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.36.0` kernel;
- Mathlib (`fc4f59e577fe`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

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
