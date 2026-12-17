# Review guide: Constant Algebraic Rank Bounds for Simple Minimal Σ^kΠΣΠ^d Identities in Characteristic Zero

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf).

- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.25264245](https://doi.org/10.5281/zenodo.25264245)
- **Source problem:** [arXiv:2504.14729](https://arxiv.org/abs/2504.14729)
- **Pinned toolchain:** `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577fe`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 652 | `235bc3ca9091fe751bd02334b06ddd35aa8ad22819c3d7e6f43440b94238d7fc` |
| [`Defs.lean`](Defs.lean) | 605 | `5297b26f9c98cc867aa54564619420c9d963628c1e9f48cdbd8319ad60fb7f95` |
| [`comparator.json`](comparator.json) | 15 | `0e0807008088588f3d329b89ffa64c6cf5403432f9e407a2f0866cb0ace1b9ce` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `Depth4RankBound.main_target`
- **Exported answer/definition(s):** `Depth4RankBound.answer`
- **Permitted axioms:** `propext, Quot.sound, Classical.choice`

See [`Challenge.lean`](Challenge.lean) (652 lines).

## 2. Dictionary to the paper and mechanization boundary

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

- **Formalized scope:** Mechanized in 22 sorry-free Lean modules and independently verified in Lean using only the three standard axioms (propext, Quot.sound, Classical.choice; zero custom axioms): Depth4RankBound.mainQuotBound_le_three proves Theorem 3.1 (T(k, d)) for all 1 <= d <= 3, k >= 2, and e >= d, and Depth4RankBound.main_target (answer := true) proves Theorem 1.1 at the first open frontier (k, d) = (4, 3) (HasRankBound 4 3), explicitly conditioned on the three published prerequisite packages AH20Theorem (Ananyan-Hochster 2020 Theorem A), OS24Theorem (Oliveira-Sengupta 2024), and GOSTheorem (Garg-Oliveira-Sengupta 2025, SoCG 2025 / ECCC TR25-037 and FOCS 2025 / arXiv:2504.14729). The analytic proof of Theorem 1.1 for arbitrary d >= 4, Corollary 1.2 (PIT via BMS13), and Proposition 1.3 (counterexamples to Gupta's colored radical SG conjectures) are proved in RESEARCH_NOTE.pdf and not formalized in Lean.
- **Mechanization boundary:** Independently verified in Lean (22 sorry-free modules, using only the three standard axioms propext, Quot.sound, Classical.choice) for Theorem 3.1 across all 1 <= d <= 3, k >= 2 and Theorem 1.1 at the frontier (k, d) = (4, 3), conditional on explicit theorem hypotheses AH20Theorem, OS24Theorem, and GOSTheorem. Arbitrary degree d >= 4 (via Busé-Chèze-Najib Noether forms and the general Jacobian criterion), Corollary 1.2 (black-box PIT via BMS13), and Proposition 1.3 (counterexamples to Gupta's colored radical Sylvester-Gallai conjectures) are proved analytically in RESEARCH_NOTE.pdf.
- **Statement divergences from source paper:** Three scoped differences between the Lean formalization and RESEARCH_NOTE.pdf: (1) Lean formalizes Theorem 3.1 for 1 <= d <= 3 and k >= 2 and Theorem 1.1 at the frontier (k, d) = (4, 3), whereas RESEARCH_NOTE.pdf proves Theorem 1.1 for all k, d in N (as well as Corollary 1.2 and Proposition 1.3). (2) Rather than formalizing Ananyan-Hochster (2020), Oliveira-Sengupta (2024), and Garg-Oliveira-Sengupta (2025) from scratch, the Lean formalization states AH20Theorem, OS24Theorem, and GOSTheorem as explicit theorem hypotheses. (3) In Theorem 6.5 (disjoint-block non-primality) for 2 <= d <= 3, Lean avoids general Busé-Chèze-Najib Noether forms and proves an explicit specialization bound cIB(d) = 20 d^2 via elementary quadratic 3x3 symmetric minors, cubic hyperplane Bertini (CubicBertini.lean), and Ruppert 8x8 Euler-reduced ternary cubic minors (CubicIrred.lean, CubicSpec.lean); similarly, Lemma 5.1 (DisjointCollapse.lean) is proved directly from AH20Theorem without external Jacobian-criterion machinery.

## 3. Proof architecture and module map

Section 1 states Theorem 1.1, Corollary 1.2, and Proposition 1.3 (constant-sparsity counterexamples to Gupta's colored radical SG conjectures and the mixed-degree FOCS 2025 abstract EK statement), reduces Theorem 1.1 from an arbitrary characteristic-zero field to homogeneous identities over C, and proves homogenization and multiplicity transfer. Section 2 establishes Ananyan-Hochster lifted strength, a self-contained regularization lemma producing lifted-strong hulls via Konig's lemma, graded-quotient freeness, evaluation lifting, prime extension, and unconditional bounded-dimension factorial closure in B-strong quotient rings (Lemma 2.6). Section 3 states the quotient-ring inductive theorem T(k, d) (lexicographic induction on (d, k) from the trivial base case k = 2), proves two-step projective pseudo-distance covering via fractional Sylvester-Gallai (Proposition 3.2), and packages unified circuit-reduction lemmas (Lemmas 3.3 and 3.4). Section 4 proves the outer priority-core and far-isolated dichotomy and outer reduction from T(k, d) to the bounded-strength statement BS(k, d) (closing d = 1 directly). Section 5 proves the disjoint-block Jacobian collapse bound and builds the terminating lexicographic descent producing either Branch A or a frozen output with beta disjoint lifted-strong blocks over Y* (Proposition 5.2). Section 6 proves targeted-quotient factor survival, lifted-strength transfer into R'_theta, the pure-algebraic disjoint-block field-intersection lemma (Lemma 6.4), the unified cubic disjoint-block non-primality bound C*_IB(d) = (d - 1)(d + 1)(d + 2)/2 across all degrees 1 <= m <= d (Theorem 6.5), and the unified pairwise dichotomy in R'_theta (Theorem 6.6) closing BS(k, d), Theorem 3.1, and Theorem 1.1.

Total Lean source: **23 modules** (**47,782 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`BoundedStrength.lean`](BoundedStrength.lean) | 2417 | BoundedStrength: Theorem 6.7 Pairwise Dichotomy & `ℬ𝒮(k, d)` Assembly (`§5.2`, `§6.3`) — `bs_bot_isLiftedStrong` (L40), `bs_isStrong_of_isLiftedStrong` (L85), `bs_quotHomogComp_mul` (L103), `bs_quotHomogComp_of_isQuotForm` (L141), `bs_isQuotForm_add` (L150), `bs_isQuotForm_sub` (L157), +20 more |
| [`BoundedStrengthCaseB.lean`](BoundedStrengthCaseB.lean) | 610 | BoundedStrengthCaseB: Theorem 6.7 Case B & Unified Pairwise Dichotomy Assembly — `unified_dichotomy_caseB` (L136), `unified_pairwise_dichotomy` (L488) |
| [`BoundedStrengthClosure.lean`](BoundedStrengthClosure.lean) | 1205 | BoundedStrengthClosure: Branches A, B, C & Bounded-Strength Theorem `ℬ𝒮(k, d)` (`§5.2`, `§6.3`) — `bounded_strength_theorem` (L721) |
| [`Challenge.lean`](Challenge.lean) | 652 | Constant Algebraic Rank Bounds for Simple Minimal `Σ^4 Π Σ Π^3` Identities (Conditional Palomar Spec) — `Depth4Circuit` (L86), `Depth4Circuit.term` (L95), `Depth4Circuit.eval` (L100), `Depth4Circuit.bottomPolys` (L105), `Depth4Circuit.IsSimple` (L111), `Depth4Circuit.IsMinimal` (L117), +43 more |
| [`Common.lean`](Common.lean) | 556 | Common: Shared Definitions and Basic Lemmas for `Σ^k Π Σ Π^d` Rank Bounds — `vecLe` (L40), `vecAdd` (L44), `vecMax` (L48), `vecNorm` (L52), `degBasisVec` (L56), `vecLeDeg` (L60), +50 more |
| [`CubicBertini.lean`](CubicBertini.lean) | 2319 | CubicBertini: Elementary Hyperplane Bertini for Irreducible Homogeneous Cubics — `cubic_hyperplane_bertini_impl` (L2190) |
| [`CubicIrred.lean`](CubicIrred.lean) | 3459 | CubicIrred: Elementary Absolute Irreducibility Specialization Bounds for Degrees 2 and 3 — `card_le_totalDegree_of_dvd` (L55), `homogMonom` (L286), `homogPoly` (L315), `totalDegree_det_le` (L353), `homogPoly_isHomogeneous` (L369), `map_homogPoly` (L382), +23 more |
| [`CubicSpec.lean`](CubicSpec.lean) | 1173 | CubicSpec: Elementary Degree-3 Absolute Irreducibility Specialization Bound — `cubic_specialization_bound` (L949) |
| [`Defs.lean`](Defs.lean) | 605 | Shared Definitions for `Σ^4 Π Σ Π^3` Conditional Algebraic Rank Bounds — `Depth4Circuit` (L56), `Depth4Circuit.term` (L65), `Depth4Circuit.eval` (L70), `Depth4Circuit.bottomPolys` (L75), `Depth4Circuit.IsSimple` (L81), `Depth4Circuit.IsMinimal` (L87), +41 more |
| [`DisjointBlocks.lean`](DisjointBlocks.lean) | 2458 | DisjointBlocks: Tensor Domains, Disjoint-Block Collapse Bound, Anchor Primality, and Field Intersection — `isDomain_tensorProduct_isAlgClosed` (L168), `disjoint_anchor_ideal_prime` (L710), `disjoint_block_field_intersection` (L2414) |
| [`DisjointCollapse.lean`](DisjointCollapse.lean) | 1267 | DisjointCollapse: Lemma 5.1 (`disjoint_block_collapse_bound`) — `disjoint_block_collapse_bound` (L771) |
| [`DisjointNonPrime.lean`](DisjointNonPrime.lean) | 3598 | DisjointNonPrime: Foundations for Theorem 6.6 (`disjoint_block_nonprime_bound`) — `mvPoly_isUnit_iff_eq_C` (L36), `coeff_mul_eq_zero_of_isWeightedHomog` (L54), `isWeightedHomogeneous_of_dvd` (L72), `weight_pos_of_not_isUnit` (L208), `card_factors_le_weight` (L240), `mem_vars_of_mem_support` (L273), +25 more |
| [`DisjointNonPrimeSI.lean`](DisjointNonPrimeSI.lean) | 2267 | DisjointNonPrimeSI: Theorem 6.6 `S_I` Bound & Assembly (`2 ≤ d ≤ 3`) — `disjoint_block_nonprime_SI` (L1984), `disjoint_block_nonprime_bound` (L2223) |
| [`DisjointNonPrimeSII.lean`](DisjointNonPrimeSII.lean) | 3716 | DisjointNonPrimeSII: Theorem 6.6 `S_II` Bound (Leading-Coefficient Zerodivisors, `2 ≤ d ≤ 3`) — `disjoint_block_nonprime_SII` (L3449) |
| [`EvalLiftingHyp.lean`](EvalLiftingHyp.lean) | 1902 | EvalLiftingHyp: Lemma 2.4(ii) (`eval_lifting_hypersurface`) — `eval_lifting_hypersurface` (L1588) |
| [`FrozenAndClosure.lean`](FrozenAndClosure.lean) | 3641 | FrozenAndClosure: Frozen Output Construction, Lifted-Strength Transfer, Pairwise Dichotomy, and `ℬ𝒮(k, d)` — `double_counting_bad_anchors` (L349), `finrank_span_products_le` (L473), `exists_irred_finset_reps` (L552), `forGeneral_gradedQuotMap_ne_zero` (L729), `quotSupFamily` (L1054), `truncVec` (L1066), +14 more |
| [`NonPrimeBound.lean`](NonPrimeBound.lean) | 2401 | NonPrimeBound: Targeted-Quotient Factor Survival and Disjoint-Block Non-Prime Bound (`d ≤ 3`) — `cIB` (L33), `targeted_quotient_survival` (L2186) |
| [`OuterReduction.lean`](OuterReduction.lean) | 2595 | OuterReduction: Priority-Core Dichotomy and Reduction from `𝒯(k, d)` to `ℬ𝒮(k, d)` — `GradedSubspace.adjoinForm` (L31), `GradedSubspace.adjoinFormMap` (L49), `priority_core_dichotomy` (L1739), `outer_reduction` (L2214) |
| [`PseudoDistance.lean`](PseudoDistance.lean) | 4993 | PseudoDistance: Base Case `k = 2`, Projective Covering, and Circuit-Reduction Lemmas — `mainQuotBound_two` (L149), `psDistLt_add` (L175), `psDistLt_mono_subalgebra` (L235), `psDistLt_of_collapse` (L243), `coverSize` (L255), `projective_psDist_covering` (L1506), +4 more |
| [`Reduction.lean`](Reduction.lean) | 1508 | Reduction: Characteristic-Zero Algebraic Closure Reduction, Homogenization, and Multiplicity Transfer — `reduce_to_algClosed` (L378), `homogenize_circuit` (L824), `gcd_simplify_circuit` (L1181), `multiplicity_transfer` (L1321) |
| [`Regularization.lean`](Regularization.lean) | 1296 | Regularization: Ananyan–Hochster Hull Regularization, Single-Lift Transfer, and Pointwise Criterion — `revLexLt` (L33), `wellFounded_revLexLt` (L37), `QuotGradedSubspace.Disjoint` (L77), `QuotGradedSubspace.sup` (L82), `QuotGradedSubspace.bot` (L93), `IsRegPair` (L514), +8 more |
| [`Solution.lean`](Solution.lean) | 70 | Solution: Constant Algebraic Rank Bounds for Simple Minimal `Σ^4 Π Σ Π^3` Identities — `answer` (L33), `mainQuotBound_le_three` (L37), `main_target` (L60) |
| [`StrongQuotients.lean`](StrongQuotients.lean) | 3074 | StrongQuotients: Prime Extension, Factorial Closure, Evaluation Lifting, and Absolute Irreducibility — `isQuotForm_of_dvd` (L131), `isUnit_quotRing_iff` (L266), `exists_basisLift` (L343), `prime_extension_and_factorial_closure` (L929), `factorial_closure_gradedQuot` (L1075), `bounded_dim_factorial_closure` (L1679), +3 more |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=23 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`fc4f59e577`), `plausible` (`054b228ce0`), `LeanSearchClient` (`4fb58e749e`), `importGraph` (`8370c640af`), `proofwidgets` (`2f0f3520da`), `aesop` (`66ff77cf0c`), `Qq` (`ff055a2fcc`), `batteries` (`b4b25a3886`), `Cli` (`50810f72af`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.36.0` kernel.
- Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms Depth4RankBound.main_target'
```
