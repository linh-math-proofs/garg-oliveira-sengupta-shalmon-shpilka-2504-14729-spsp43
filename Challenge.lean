module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Constant Algebraic Rank Bounds for Simple Minimal `Σ^4 Π Σ Π^3` Identities (Conditional Palomar Spec)

Target open problem from:
- Abhibhav Garg, Rafael Oliveira, Akash Kumar Sengupta,
  *"Rank Bounds and PIT for `Σ^3 Π Σ Π^d` circuits via a non-linear Edelstein-Kelly theorem"*,
  FOCS 2025 (`arXiv:2504.14729`), Conclusion (`conclusion.tex`).
- Abhibhav Garg, Rafael Oliveira, Akash Kumar Sengupta, Nir Shalmon, Amir Shpilka,
  *"Rank Bounds and Polynomial-Time PIT for `Σ^k Π Σ Π^2` Circuits"*,
  CCC 2026 (`LIPIcs.CCC.2026.17`), Section 7 (Conclusion).
- Originating conjecture: Malte Beecken, Johannes Mittmann, Nitin Saxena,
  *"Algebraic Independence and Blackbox Identity Testing"*,
  Information and Computation 222 (2013), 2–19 (`arXiv:1102.2789`), Conjecture 28;
  Ankit Gupta, ECCC TR14-130 (2014), Conjecture 1.

Explicit external prerequisite hypotheses (Option 8A conditional Palomar formulation):
1. `AH20Theorem`: Tigran Ananyan and Melvin Hochster,
   *"Small subalgebras of polynomial rings and Stillman's conjecture"* (JAMS 2020) and
   *"Strength conditions, small subalgebras, and Stillman bounds in degree ≤ 4"* (TAMS 2020, `AH20`),
   Theorem A / Corollary 5.9 of `OS24` (strong graded subspaces yield algebraic independence,
   UFD quotients, prime ideal extension, and ideal contraction).
2. `OS24Theorem`: Rafael Oliveira and Akash Kumar Sengupta,
   *"Strong Algebras and Radical Sylvester-Gallai Configurations"* (STOC 2024, `OS24`),
   Proposition 3.5 (robust linear Sylvester–Gallai), Lemma 5.15 & Corollary 5.17
   (strengthening of algebras and lifted-strong robustness), and Propositions 6.3, 6.6, 6.9
   (graded quotient UFDs, coprime gcd / squarefreeness, and lifting rank from general quotients).
3. `GOSTheorem`: Abhibhav Garg, Rafael Oliveira, and Akash Kumar Sengupta,
   *"Uniform Bounds on Product Sylvester-Gallai Configurations"* (ECCC TR25-037 / SoCG 2025, `GOS24`)
   and *"Rank Bounds and PIT for `Σ^3 Π Σ Π^d` circuits via a non-linear Edelstein-Kelly theorem"*
   (FOCS 2025, `arXiv:2504.14729`, `GOS25`):
   Theorem 4.16 of `GOS24` (prime ideal bound), Proposition 2.3 of `GOS25` (pencil absolute-reducibility
   bound), Proposition 6.5 of `GOS24` (general graded quotients and absolute irreducibility),
   Proposition 3.4 of `GOS25` (partial linear Edelstein–Kelly), Main Theorem of `GOS24`
   (Product Sylvester–Gallai rank bound), and Corollary 1.4 of `GOS25` (`Σ^3 Π Σ Π^d` rank bound).

## Notation Dictionary
- `Depth4Circuit K n k d`: A depth-4 `Σ^k Π Σ Π^d` circuit
  `Φ(x_1, ..., x_n) = ∑_{i=1}^k ∏_{j=1}^{m_i} P_{i,j}` over a field `K` with nonzero bottom
  polynomials `P_{i,j} ∈ K[x_1, ..., x_n]` of total degree `≤ d`.
- `Depth4Circuit.IsSimple Φ`, `Depth4Circuit.IsMinimal Φ`, `Depth4Circuit.HasAlgRankLe Φ R`:
  Simplicity (`gcd(T_1, ..., T_k) = 1`), minimality (no proper nonempty subsum vanishes),
  and algebraic rank `trdeg_K {P_{i,j}} ≤ R`.
- `HasRankBound k d`: Existence of a universal constant `R : ℕ` bounding the algebraic rank of
  every simple minimal `Σ^k Π Σ Π^d` identity over any characteristic-zero field `K` and `n ≥ 1`.
- `HasCollapse`, `IsStrongSubspace`, `GradedSubspace`, `QuotGradedSubspace`, `BasisLift`,
  `gradedQuotSpace`, `gradedQuotMap`, `ForGeneral`, `IsZariskiDense`, `IsAbsIrreducible`:
  Standard strong-algebra and graded-quotient definitions following `OS24` and `arXiv:2504.14729`.
- `AH20Theorem`, `OS24Theorem`, `GOSTheorem`: The three published prerequisite theorem packages.
- `Depth4RankBound.answer`: Boolean truth value resolving the open question at `(k, d) = (4, 3)`.
- `Depth4RankBound.main_target`: Conditional theorem
  `AH20Theorem → OS24Theorem → GOSTheorem → if answer then HasRankBound 4 3 else ¬ HasRankBound 4 3`.
-/

@[expose] public section

namespace Depth4RankBound

/-! ### 1. Depth-4 Circuits (`Σ^k Π Σ Π^d`) and Algebraic Rank -/

/-- A depth-4 `Σ^k Π Σ Π^d` algebraic circuit `Φ = ∑_{i=1}^k ∏_{j=1}^{m_i} P_{i,j}`
in `n` variables over a field `K`, where each bottom polynomial `P_{i,j}` is nonzero
and has total degree at most `d`. -/
structure Depth4Circuit (K : Type) [Field K] (n k d : ℕ) where
  /-- The list of nonzero bottom polynomials `P_{i,j}` in the `i`-th product gate `T_i`. -/
  factors : Fin k → List (MvPolynomial (Fin n) K)
  /-- Every bottom polynomial `P_{i,j}` is nonzero. -/
  factor_ne_zero : ∀ i p, p ∈ factors i → p ≠ 0
  /-- Every bottom polynomial `P_{i,j}` has total degree at most `d`. -/
  factor_degree_le : ∀ i p, p ∈ factors i → p.totalDegree ≤ d

/-- The `i`-th multiplication gate `T_i = ∏_j P_{i,j}` of a depth-4 circuit `Φ`. -/
noncomputable def Depth4Circuit.term {K : Type} [Field K] {n k d : ℕ}
    (Φ : Depth4Circuit K n k d) (i : Fin k) : MvPolynomial (Fin n) K :=
  (Φ.factors i).prod

/-- The polynomial `∑_i T_i ∈ K[x_1, ..., x_n]` computed by a depth-4 circuit `Φ`. -/
noncomputable def Depth4Circuit.eval {K : Type} [Field K] {n k d : ℕ}
    (Φ : Depth4Circuit K n k d) : MvPolynomial (Fin n) K :=
  ∑ i : Fin k, Φ.term i

/-- The set `{P_{i,j} | 1 ≤ i ≤ k, 1 ≤ j ≤ m_i}` of all bottom polynomials appearing in `Φ`. -/
def Depth4Circuit.bottomPolys {K : Type} [Field K] {n k d : ℕ}
    (Φ : Depth4Circuit K n k d) : Set (MvPolynomial (Fin n) K) :=
  { p | ∃ i : Fin k, p ∈ Φ.factors i }

/-- A depth-4 circuit `Φ` is *simple* if `gcd(T_1, ..., T_k) = 1` in `K[x_1, ..., x_n]`,
equivalently every common divisor of all `k` multiplication gates is a unit (nonzero constant). -/
def Depth4Circuit.IsSimple {K : Type} [Field K] {n k d : ℕ}
    (Φ : Depth4Circuit K n k d) : Prop :=
  ∀ g : MvPolynomial (Fin n) K, (∀ i : Fin k, g ∣ Φ.term i) → IsUnit g

/-- A depth-4 circuit `Φ` is *minimal* if no nonempty proper subset of its multiplication
gates sums to the zero polynomial. -/
def Depth4Circuit.IsMinimal {K : Type} [Field K] {n k d : ℕ}
    (Φ : Depth4Circuit K n k d) : Prop :=
  ∀ S : Finset (Fin k), S.Nonempty → S ≠ Finset.univ → ∑ i ∈ S, Φ.term i ≠ 0

/-- `Φ.HasAlgRankLe R` asserts that the algebraic rank `trdeg_K {P_{i,j}}` of `Φ` is at most `R`,
meaning every `K`-algebraically independent tuple of polynomials from `Φ.bottomPolys`
has length at most `R`. -/
def Depth4Circuit.HasAlgRankLe {K : Type} [Field K] {n k d : ℕ}
    (Φ : Depth4Circuit K n k d) (R : ℕ) : Prop :=
  ∀ (r : ℕ) (f : Fin r → MvPolynomial (Fin n) K),
    (∀ j : Fin r, f j ∈ Φ.bottomPolys) →
    AlgebraicIndependent K f →
    r ≤ R

/-- `HasRankBound k d` asserts that there exists a finite constant `R` (depending only on
`k` and `d`, independent of the characteristic-zero field `K` and number of variables `n ≥ 1`)
such that every simple minimal `Σ^k Π Σ Π^d` identity over `K` has algebraic rank at most `R`. -/
def HasRankBound (k d : ℕ) : Prop :=
  ∃ R : ℕ, ∀ (K : Type) [Field K] [CharZero K] (n : ℕ), 1 ≤ n →
    ∀ Φ : Depth4Circuit K n k d,
      Φ.IsSimple → Φ.IsMinimal → Φ.eval = 0 → Φ.HasAlgRankLe R

/-! ### 2. Collapse, Strength, Graded Subspaces, and Graded Quotients -/

/-- A strength threshold function `B : ℕ^e → ℕ^e` (`arXiv:2504.14729`, Section 4.2). -/
abbrev StrengthFn (e : ℕ) := (Fin e → ℕ) → (Fin e → ℕ)

/-- Coordinatewise monotonicity (ascending property) of a strength function `B : ℕ^e → ℕ^e`. -/
def IsAscending {e : ℕ} (B : StrengthFn e) : Prop :=
  ∀ δ₁ δ₂ : Fin e → ℕ, (∀ i, δ₁ i ≤ δ₂ i) → ∀ i, B δ₁ i ≤ B δ₂ i

/-- Coordinatewise translation `t_k(δ)_i = δ_i + k` (`arXiv:2504.14729`, Section 4.4). -/
def translateFn {e : ℕ} (k : ℕ) (δ : Fin e → ℕ) : Fin e → ℕ :=
  fun i => δ i + k

/-- Coordinatewise doubling `(2B)(δ)_i = 2 * B(δ)_i` (`arXiv:2504.14729`, Corollary 4.9). -/
def doubleFn {e : ℕ} (B : StrengthFn e) : StrengthFn e :=
  fun δ i => 2 * B δ i

/-- A form `F` of degree `d` in `K[x_1, ..., x_N]` has a `k`-collapse if there exist `k`
homogeneous forms `G_1, ..., G_k` with `1 ≤ deg(G_j) < d` such that `F ∈ (G_1, ..., G_k)`
(`arXiv:2504.14729`, Definition 4.1). -/
def HasCollapse {K : Type} [Field K] {N : ℕ} (d k : ℕ) (F : MvPolynomial (Fin N) K) : Prop :=
  ∃ (G : Fin k → MvPolynomial (Fin N) K) (degG : Fin k → ℕ),
    (∀ j, 1 ≤ degG j ∧ degG j < d ∧ (G j).IsHomogeneous (degG j)) ∧
    F ∈ Ideal.span (Set.range G)

/-- A subspace `V` of degree-`d` homogeneous forms in `K[x_1, ..., x_N]` is `t`-strong
(`s_min(V) ≥ t`) if every nonzero form in `V` has no `t`-collapse. In particular, the zero
subspace is `t`-strong for every `t`, and any subspace of linear forms (`d = 1`) is `t`-strong
for every `t` (`arXiv:2504.14729`, Definitions 4.2 and 4.4). -/
def IsStrongSubspace {K : Type} [Field K] {N : ℕ} (d t : ℕ)
    (V : Submodule K (MvPolynomial (Fin N) K)) : Prop :=
  (∀ F ∈ V, F.IsHomogeneous d) ∧ ∀ F ∈ V, F ≠ 0 → ¬ HasCollapse d t F

/-- A graded vector subspace `U = ⊕_{i=1}^e U_i ⊆ K[x_1, ..., x_N]` of degree at most `e`,
where `piece i` holds the homogeneous piece of degree `i.val + 1 ∈ {1, ..., e}`. -/
structure GradedSubspace (K : Type) [Field K] (N e : ℕ) where
  /-- Degree-`(i.val + 1)` homogeneous subspace `U_{i+1} ⊆ S_{i+1}`. -/
  piece : Fin e → Submodule K (MvPolynomial (Fin N) K)
  /-- Every element of `piece i` is homogeneous of degree `i.val + 1`. -/
  isHomogeneous : ∀ i, ∀ F ∈ piece i, F.IsHomogeneous (i.val + 1)

/-- The dimension sequence `δ_i = dim_K U_{i+1}` of a graded subspace `U`. -/
noncomputable def GradedSubspace.dimSeq {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) : Fin e → ℕ :=
  fun i => Module.finrank K (U.piece i)

/-- The total dimension `∑_{i=1}^e dim_K U_i` of a graded subspace `U`. -/
noncomputable def GradedSubspace.totalDim {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) : ℕ :=
  ∑ i : Fin e, U.dimSeq i

/-- The underlying `K`-subspace `⊕_{i=1}^e U_i ⊆ K[x_1, ..., x_N]`. -/
noncomputable def GradedSubspace.toSubmodule {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) : Submodule K (MvPolynomial (Fin N) K) :=
  ⨆ i : Fin e, U.piece i

/-- The homogeneous ideal `⟨U⟩ ⊆ K[x_1, ..., x_N]` generated by `U`. -/
noncomputable def GradedSubspace.ideal {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) : Ideal (MvPolynomial (Fin N) K) :=
  Ideal.span (U.toSubmodule : Set (MvPolynomial (Fin N) K))

/-- The `K`-subalgebra `K[U] ⊆ K[x_1, ..., x_N]` generated by `U`. -/
noncomputable def GradedSubspace.subalgebra {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) : Subalgebra K (MvPolynomial (Fin N) K) :=
  Algebra.adjoin K (U.toSubmodule : Set (MvPolynomial (Fin N) K))

/-- The quotient ring `R = S / ⟨U⟩` associated with a graded subspace `U`. -/
abbrev GradedSubspace.quotRing {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) : Type :=
  MvPolynomial (Fin N) K ⧸ U.ideal

/-- The canonical quotient `K`-algebra map `S →ₐ[K] S / ⟨U⟩`. -/
noncomputable def GradedSubspace.quotMap {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) : MvPolynomial (Fin N) K →ₐ[K] U.quotRing :=
  Ideal.Quotient.mkₐ K U.ideal

/-- Componentwise inclusion `U ≤ W` of graded subspaces. -/
def GradedSubspace.Le {K : Type} [Field K] {N e : ℕ}
    (U W : GradedSubspace K N e) : Prop :=
  ∀ i : Fin e, U.piece i ≤ W.piece i

/-- Componentwise sum `U ⊔ W` of graded subspaces. -/
noncomputable def GradedSubspace.sup {K : Type} [Field K] {N e : ℕ}
    (U W : GradedSubspace K N e) : GradedSubspace K N e where
  piece i := U.piece i ⊔ W.piece i
  isHomogeneous i F hF := by
    have hle : U.piece i ⊔ W.piece i ≤ MvPolynomial.homogeneousSubmodule (Fin N) K (i.val + 1) :=
      sup_le (fun p hp => U.isHomogeneous i p hp) (fun p hp => W.isHomogeneous i p hp)
    exact hle hF

/-- `U` is a `B`-strong Ananyan–Hochster graded vector space if each `U_{i+1}` is
`B(δ)_i`-strong, where `δ` is the dimension sequence of `U` (`arXiv:2504.14729`, Definition 4.5). -/
def GradedSubspace.IsStrong {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) (B : StrengthFn e) : Prop :=
  ∀ i : Fin e, IsStrongSubspace (i.val + 1) (B U.dimSeq i) (U.piece i)

/-- An element `r ∈ R = S / ⟨U⟩` is a homogeneous form of degree `d` if it is the image of
a homogeneous degree-`d` polynomial in `S`. -/
def IsQuotForm {K : Type} [Field K] {N e : ℕ} (U : GradedSubspace K N e) (d : ℕ)
    (r : U.quotRing) : Prop :=
  ∃ F : MvPolynomial (Fin N) K, F.IsHomogeneous d ∧ U.quotMap F = r

/-- A graded vector subspace `V = ⊕_{i=1}^e V_i ⊆ R = S / ⟨U⟩` of degree at most `e`. -/
structure QuotGradedSubspace {K : Type} [Field K] {N e : ℕ} (U : GradedSubspace K N e) where
  /-- Degree-`(i.val + 1)` piece `V_{i+1} ⊆ R_{i+1}`. -/
  piece : Fin e → Submodule K U.quotRing
  /-- Every element of `piece i` is a homogeneous form of degree `i.val + 1` in `R`. -/
  isQuotForm : ∀ i, ∀ r ∈ piece i, IsQuotForm U (i.val + 1) r

/-- The dimension sequence `δ_i = dim_K V_{i+1}` of a graded subspace `V ⊆ R`. -/
noncomputable def QuotGradedSubspace.dimSeq {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} (V : QuotGradedSubspace U) : Fin e → ℕ :=
  fun i => Module.finrank K (V.piece i)

/-- The underlying `K`-subspace `⊕_{i=1}^e V_i ⊆ R`. -/
noncomputable def QuotGradedSubspace.toSubmodule {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} (V : QuotGradedSubspace U) : Submodule K U.quotRing :=
  ⨆ i : Fin e, V.piece i

/-- The `K`-subalgebra `K[V] ⊆ R` generated by `V`. -/
noncomputable def QuotGradedSubspace.subalgebra {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} (V : QuotGradedSubspace U) : Subalgebra K U.quotRing :=
  Algebra.adjoin K (V.toSubmodule : Set U.quotRing)

/-- The ideal `(V) ⊆ R` generated by `V`. -/
noncomputable def QuotGradedSubspace.ideal {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} (V : QuotGradedSubspace U) : Ideal U.quotRing :=
  Ideal.span (V.toSubmodule : Set U.quotRing)

/-- Componentwise inclusion `V ≤ W` of graded subspaces of `R = S / ⟨U⟩`. -/
def QuotGradedSubspace.Le {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} (V W : QuotGradedSubspace U) : Prop :=
  ∀ i : Fin e, V.piece i ≤ W.piece i

/-- `V ⊆ R = S / ⟨U⟩` is `B`-lifted strong with respect to `U` if for every graded lift
`L ⊆ S` mapping onto `V` with matching piece dimensions, `U ⊔ L` is `B`-strong in `S`
(`arXiv:2504.14729`, Definition 4.6). -/
def QuotGradedSubspace.IsLiftedStrong {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} (V : QuotGradedSubspace U) (B : StrengthFn e) : Prop :=
  ∀ L : GradedSubspace K N e,
    (∀ i, Submodule.map U.quotMap.toLinearMap (L.piece i) = V.piece i) →
    (∀ i, Module.finrank K (L.piece i) = Module.finrank K (V.piece i)) →
    (U.sup L).IsStrong B

/-- A homogeneous basis lift of `V ⊆ R = S / ⟨U⟩` of size `m`: homogeneous forms
`L_1, ..., L_m ∈ S` of degrees `1 ≤ degL j ≤ e` whose images form a `K`-basis of `V`. -/
structure BasisLift {K : Type} [Field K] {N e : ℕ} {U : GradedSubspace K N e}
    (V : QuotGradedSubspace U) (m : ℕ) where
  /-- Homogeneous polynomial lifts `L_j ∈ S`. -/
  poly : Fin m → MvPolynomial (Fin N) K
  /-- Degree index `deg j : Fin e`, representing degree `(deg j).val + 1`. -/
  deg : Fin m → Fin e
  /-- Each lift `poly j` is homogeneous of degree `(deg j).val + 1`. -/
  isHomogeneous : ∀ j, (poly j).IsHomogeneous ((deg j).val + 1)
  /-- Each quotient image lies in the matching graded piece of `V`. -/
  mem_piece : ∀ j, U.quotMap (poly j) ∈ V.piece (deg j)
  /-- The quotient images are `K`-linearly independent in `R`. -/
  linIndep : LinearIndependent K (fun j => U.quotMap (poly j))
  /-- The quotient images span `V.toSubmodule`. -/
  span_eq : Submodule.span K (Set.range (fun j => U.quotMap (poly j))) = V.toSubmodule

/-- The graded subspace `U + I_α ⊆ K[x_1, ..., x_N, z]` defining the graded quotient
`R[z] / I_α ≃ S[z] / ⟨U + I_α⟩`, where `z = X (Fin.last N)` is the adjoined variable and
`I_α` is generated by `L_j - α_j z^{deg(L_j)}` (`arXiv:2504.14729`, Definition 5.1). -/
noncomputable def gradedQuotSpace {K : Type} [Field K] {N e m : ℕ}
    (U : GradedSubspace K N e) {V : QuotGradedSubspace U} (b : BasisLift V m)
    (α : Fin m → K) : GradedSubspace K (N + 1) e where
  piece i :=
    (U.piece i).map (MvPolynomial.rename (R := K) Fin.castSucc).toLinearMap ⊔
    Submodule.span K { F | ∃ j : Fin m, b.deg j = i ∧
      F = MvPolynomial.rename Fin.castSucc (b.poly j) -
          MvPolynomial.C (α j) * (MvPolynomial.X (Fin.last N)) ^ (i.val + 1) }
  isHomogeneous i F hF := by
    have hle :
        (U.piece i).map (MvPolynomial.rename (R := K) Fin.castSucc).toLinearMap ⊔
        Submodule.span K { G | ∃ j : Fin m, b.deg j = i ∧
          G = MvPolynomial.rename Fin.castSucc (b.poly j) -
              MvPolynomial.C (α j) * (MvPolynomial.X (Fin.last N)) ^ (i.val + 1) } ≤
        MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K (i.val + 1) := by
      refine sup_le ?_ ?_
      · rintro _ ⟨p, hp, rfl⟩
        exact MvPolynomial.IsHomogeneous.rename_isHomogeneous (U.isHomogeneous i p hp)
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨j, hj, rfl⟩
        have h1 : (MvPolynomial.rename Fin.castSucc (b.poly j)).IsHomogeneous (i.val + 1) :=
          MvPolynomial.IsHomogeneous.rename_isHomogeneous (hj ▸ b.isHomogeneous j)
        have h2 : (MvPolynomial.C (α j) *
            (MvPolynomial.X (Fin.last N) : MvPolynomial (Fin (N + 1)) K) ^ (i.val + 1)).IsHomogeneous
            (i.val + 1) := by
          have hC := MvPolynomial.isHomogeneous_C (Fin (N + 1)) (α j)
          have hX := (MvPolynomial.isHomogeneous_X K (Fin.last N)).pow (i.val + 1)
          simpa using hC.mul hX
        exact h1.sub h2
    exact hle hF

/-- The graded quotient `K`-algebra homomorphism `φ_{V, α} : R →ₐ[K] R[z] / I_α`
(`arXiv:2504.14729`, Definition 5.1). -/
noncomputable def gradedQuotMap {K : Type} [Field K] {N e m : ℕ}
    (U : GradedSubspace K N e) {V : QuotGradedSubspace U} (b : BasisLift V m)
    (α : Fin m → K) : U.quotRing →ₐ[K] (gradedQuotSpace U b α).quotRing :=
  Ideal.Quotient.liftₐ U.ideal
    ((gradedQuotSpace U b α).quotMap.comp (MvPolynomial.rename (R := K) Fin.castSucc))
    (by
      intro a ha
      change (gradedQuotSpace U b α).quotMap (MvPolynomial.rename Fin.castSucc a) = 0
      rw [GradedSubspace.quotMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      have hsub : U.ideal ≤ Ideal.comap (MvPolynomial.rename (R := K) Fin.castSucc).toRingHom
          (gradedQuotSpace U b α).ideal := by
        rw [GradedSubspace.ideal, Ideal.span_le]
        intro p hp
        change MvPolynomial.rename Fin.castSucc p ∈ (gradedQuotSpace U b α).ideal
        have hmem : p ∈ (⨆ i : Fin e, U.piece i) := hp
        have hle : (⨆ i : Fin e, U.piece i) ≤
            Submodule.comap (MvPolynomial.rename (R := K) Fin.castSucc).toLinearMap
              ((gradedQuotSpace U b α).ideal.restrictScalars K) := by
          refine iSup_le fun i q hq => ?_
          change MvPolynomial.rename Fin.castSucc q ∈ (gradedQuotSpace U b α).ideal
          refine Ideal.subset_span ?_
          change MvPolynomial.rename Fin.castSucc q ∈ (⨆ k : Fin e, (gradedQuotSpace U b α).piece k)
          refine Submodule.mem_iSup_of_mem i ?_
          exact Submodule.mem_sup_left ⟨q, hq, rfl⟩
        exact hle hmem
      exact hsub ha)

/-- The image of the new homogenizing variable `z` in the graded quotient `R[z] / I_α`. -/
noncomputable def gradedQuotVar {K : Type} [Field K] {N e m : ℕ}
    (U : GradedSubspace K N e) {V : QuotGradedSubspace U} (b : BasisLift V m)
    (α : Fin m → K) : (gradedQuotSpace U b α).quotRing :=
  (gradedQuotSpace U b α).quotMap (MvPolynomial.X (Fin.last N))

/-- A predicate `P` on `K^m` holds for a *Zariski-general* `α ∈ K^m` if there is a nonzero
polynomial `g ∈ K[t_1, ..., t_m]` such that `P α` holds whenever `g(α) ≠ 0`
(`arXiv:2504.14729`, Section 5). -/
def ForGeneral (K : Type) [Field K] (m : ℕ) (P : (Fin m → K) → Prop) : Prop :=
  ∃ g : MvPolynomial (Fin m) K, g ≠ 0 ∧ ∀ α : Fin m → K, MvPolynomial.eval α g ≠ 0 → P α

/-- A subset `𝒮 ⊆ K^m` is *Zariski-dense* if every nonzero polynomial `g ∈ K[t_1, ..., t_m]`
is nonvanishing at some point `α ∈ 𝒮`. -/
def IsZariskiDense (K : Type) [Field K] (m : ℕ) (𝒮 : Set (Fin m → K)) : Prop :=
  ∀ g : MvPolynomial (Fin m) K, g ≠ 0 → ∃ α ∈ 𝒮, MvPolynomial.eval α g ≠ 0

/-- A polynomial `P ∈ F[y_1, ..., y_m]` over a field `F` is *absolutely irreducible* if it
remains irreducible over `AlgebraicClosure F` (`arXiv:2504.14729`, Definition 2.1). -/
def IsAbsIrreducible {F : Type} [Field F] {m : ℕ} (P : MvPolynomial (Fin m) F) : Prop :=
  Irreducible (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) P)

/-- Canonical ring homomorphism viewing `P ∈ K[x_1, ..., x_n, y_1, ..., y_m]` as a polynomial
in `F[y_1, ..., y_m]` along a ring map `f : K[x_1, ..., x_n] →+* F` into a field `F`. -/
noncomputable def toFieldPoly {K F : Type} [Field K] [Field F] {n m : ℕ}
    (f : MvPolynomial (Fin n) K →+* F) :
    MvPolynomial (Fin n ⊕ Fin m) K →+* MvPolynomial (Fin m) F :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.C.comp (f.comp MvPolynomial.C))
    (fun s => match s with
      | Sum.inl i => MvPolynomial.C (f (MvPolynomial.X i))
      | Sum.inr j => MvPolynomial.X j)

/-- A polynomial `P ∈ K[x_1, ..., x_n, y_1, ..., y_m]` is *absolutely irreducible over `K(x)`*
if its image in `K(x_1, ..., x_n)[y_1, ..., y_m]` is absolutely irreducible
(`arXiv:2504.14729`, Section 2.1). -/
def IsAbsIrredOverFrac {K : Type} [Field K] {n m : ℕ}
    (P : MvPolynomial (Fin n ⊕ Fin m) K) : Prop :=
  IsAbsIrreducible
    (toFieldPoly (F := FractionRing (MvPolynomial (Fin n) K))
      (algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))) P)

/-- A `(d, z, R)`-Product Sylvester–Gallai configuration `ℱ ⊆ R = S / ⟨U⟩` (`GOS24`). -/
def IsProductSGConfig {K : Type} [Field K] {N e : ℕ} (U : GradedSubspace K N e)
    (d : ℕ) (z : U.quotRing) (ℱ : Finset U.quotRing) : Prop :=
  IsQuotForm U 1 z ∧ z ≠ 0 ∧ Irreducible z ∧ z ∉ ℱ ∧
  (∀ F ∈ ℱ, Irreducible F ∧ ∃ dF, 1 ≤ dF ∧ dF ≤ d ∧ IsQuotForm U dF F) ∧
  (∀ F ∈ ℱ, ¬ Associated F z) ∧
  (∀ F ∈ ℱ, ∀ G ∈ ℱ, F ≠ G → ¬ Associated F G) ∧
  (∀ F ∈ ℱ, ∀ G ∈ ℱ, F ≠ G →
    ∀ S : Finset U.quotRing, (∀ H, H ∈ S ↔ H ∈ ℱ ∧ H ≠ F ∧ H ≠ G) →
      z * ∏ H ∈ S, H ∈ (Ideal.span ({F, G} : Set U.quotRing)).radical)

/-! ### 3. The Three Published External Prerequisite Packages -/

/-- A strength function `B : ℕ^e → ℕ^e` is *AH-sufficient* if it is ascending and every
`B`-strong graded subspace `V ⊆ K[x_1, ..., x_N]` of degree `≤ e` over any algebraically closed
field `K` of characteristic `0` (`N ≥ 1`) satisfies the Ananyan–Hochster Theorem A properties:
1. Every `K`-linearly independent family of homogeneous forms in `V` is algebraically independent.
2. `S / ⟨V⟩` is an integral domain and a unique factorization domain.
3. Every prime ideal of `K[V]` extends to a prime ideal of `S` and contracts back to itself.
4. Every ideal of `K[V]` contracts back to itself from `S`. -/
def IsAHSufficient (e : ℕ) (B : StrengthFn e) : Prop :=
  IsAscending B ∧
  ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (N : ℕ), 1 ≤ N →
    ∀ V : GradedSubspace K N e,
      V.IsStrong B →
      (∀ (r : ℕ) (f : Fin r → MvPolynomial (Fin N) K) (degf : Fin r → Fin e),
        (∀ j, f j ∈ V.piece (degf j)) → LinearIndependent K f → AlgebraicIndependent K f) ∧
      IsDomain V.quotRing ∧
      UniqueFactorizationMonoid V.quotRing ∧
      (∀ p : Ideal V.subalgebra, p.IsPrime →
        (p.map V.subalgebra.val).IsPrime ∧ (p.map V.subalgebra.val).comap V.subalgebra.val = p) ∧
      (∀ I : Ideal V.subalgebra, (I.map V.subalgebra.val).comap V.subalgebra.val = I)

/-- **External Prerequisite 1 (`AH20`)**: Ananyan–Hochster (JAMS / TAMS 2020), Theorem A
(`OS24`, Corollary 5.9; `arXiv:2504.14729`, Corollary 4.5). For every degree bound `e ≥ 1`,
there exists an AH-sufficient ascending strength function `B : ℕ^e → ℕ^e`. -/
def AH20Theorem : Prop :=
  ∀ e : ℕ, 1 ≤ e → ∃ B : StrengthFn e, IsAHSufficient e B

/-- **External Prerequisite 2 (`OS24`)**: Oliveira–Sengupta (STOC 2024), combining:
1. Robust linear Sylvester–Gallai (`OS24`, Proposition 3.5; `arXiv:2504.14729`, Proposition 3.2).
2. Strengthening of algebras and lifted-strong practical robustness (`OS24`, Lemma 5.15 and
   Corollary 5.17; `arXiv:2504.14729`, Lemma 4.7 and Corollary 4.9).
3. Graded quotient UFDs, coprime gcd, and squarefreeness away from `z` (`OS24`, Propositions 6.3
   and 6.6; `arXiv:2504.14729`, Propositions 5.2 and 5.4).
4. Lifting linear dimension bounds from Zariski-dense graded quotients (`OS24`, Proposition 6.9;
   `arXiv:2504.14729`, Proposition 5.5). -/
def OS24Theorem : Prop :=
  -- (1) Robust linear Sylvester–Gallai (OS24, Proposition 3.5)
  (∀ (K : Type) [Field K] [CharZero K] (V : Type) [AddCommGroup V] [Module K V]
      (r δ_num δ_den : ℕ), 1 ≤ δ_num → δ_num ≤ δ_den →
      ∀ (U : Submodule K V) [FiniteDimensional K U], Module.finrank K U ≤ r →
      ∀ (F : Finset V),
        (∀ v ∈ F, v ≠ 0) →
        (∀ u ∈ F, ∀ v ∈ F, u ≠ v → LinearIndependent K ![u, v]) →
        (∀ v ∈ F, v ∉ U →
          ∃ S : Finset V, S ⊆ F ∧
            δ_num * (F.card - 1) ≤ δ_den * S.card ∧
            ∀ w ∈ S, w ≠ v ∧ w ∉ U ∧
              ((∃ x ∈ F, x ≠ v ∧ x ≠ w ∧ x ∈ Submodule.span K ({v, w} : Set V)) ∨
               (∃ u ∈ U, u ≠ 0 ∧ u ∈ Submodule.span K ({v, w} : Set V)))) →
        Module.finrank K (Submodule.span K (F : Set V)) ≤ r + (12 * δ_den) / δ_num) ∧
  -- (2)–(4) Strengthening & Graded Quotient Machinery (OS24, Lemma 5.15, Cor 5.17, Props 6.3, 6.6, 6.9)
  (∃ (C h : ∀ (e : ℕ), StrengthFn e → StrengthFn e),
    (∀ e B, IsAscending B → IsAscending (C e B) ∧ IsAscending (h e B)) ∧
    -- (2a) Strengthening of Algebras (OS24, Lemma 5.15)
    (∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (N e : ℕ), 1 ≤ N → 1 ≤ e →
      ∀ (B : StrengthFn e), IsAscending B →
      ∀ (H U : GradedSubspace K N e),
        H.Le U →
        (∀ i, IsStrongSubspace (i.val + 1) (h e B U.dimSeq i) (H.piece i)) →
        ∃ V : GradedSubspace K N e,
          V.IsStrong B ∧ U.subalgebra ≤ V.subalgebra ∧ H.Le V ∧
          ∀ i, V.dimSeq i ≤ C e B U.dimSeq i) ∧
    -- (2b) Practical Robustness for Lifted-Strong Subspaces (OS24, Corollary 5.17)
    (∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (N e k : ℕ), 1 ≤ N → 1 ≤ e →
      ∀ (B : StrengthFn e), IsAscending B →
      ∀ (U : GradedSubspace K N e) (V : QuotGradedSubspace U)
        (P : Fin k → U.quotRing) (degP : Fin k → Fin e),
        (∀ j, IsQuotForm U ((degP j).val + 1) (P j)) →
        V.IsLiftedStrong (fun δ i => h e (doubleFn B) (translateFn k δ) i) →
        ∃ V' : QuotGradedSubspace U,
          V'.IsLiftedStrong B ∧
          (∀ j, P j ∈ V'.subalgebra) ∧
          V.Le V' ∧
          ∀ i, V'.dimSeq i + U.dimSeq i ≤
            C e (doubleFn B) (translateFn k (fun j => U.dimSeq j + V.dimSeq j)) i) ∧
    -- (3a) Graded Quotient Strength, Dimension, Prime Variable, and K[z]-Injectivity (OS24, Prop 6.3)
    (∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (N e m : ℕ), 1 ≤ N → 1 ≤ e →
      ∀ (B : StrengthFn e), IsAHSufficient e B →
      ∀ (U : GradedSubspace K N e) (V : QuotGradedSubspace U) (b : BasisLift V m),
        V.IsLiftedStrong B →
        ∀ α : Fin m → K,
          (gradedQuotSpace U b α).IsStrong B ∧
          (∀ i, (gradedQuotSpace U b α).dimSeq i = U.dimSeq i + V.dimSeq i) ∧
          Prime (gradedQuotVar U b α) ∧
          Function.Injective (Polynomial.aeval (R := K) (gradedQuotVar U b α))) ∧
    -- (3b) Coprime GCD and Squarefreeness after General Quotient (OS24, Prop 6.6)
    (∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (N e m : ℕ), 1 ≤ N → 1 ≤ e →
      ∀ (B : StrengthFn e), IsAHSufficient e B →
      ∀ (U : GradedSubspace K N e) (V : QuotGradedSubspace U) (b : BasisLift V m),
        V.IsLiftedStrong (fun δ i => h e B (translateFn 2 δ) i) →
        ∀ (d₁ d₂ : ℕ), 1 ≤ d₁ → d₁ ≤ e → 1 ≤ d₂ → d₂ ≤ e →
        ∀ (F₁ F₂ : U.quotRing),
          IsQuotForm U d₁ F₁ → IsQuotForm U d₂ F₂ → F₁ ≠ 0 → F₂ ≠ 0 →
          ((∀ p, p ∣ F₁ → p ∣ F₂ → IsUnit p) →
            ForGeneral K m fun α =>
              (∀ q, Irreducible q →
                q ∣ gradedQuotMap U b α F₁ → q ∣ gradedQuotMap U b α F₂ →
                Associated q (gradedQuotVar U b α)) ∧
              (F₁ ∉ V.subalgebra → F₂ ∉ V.subalgebra →
                LinearIndependent K ![gradedQuotMap U b α F₁, gradedQuotMap U b α F₂])) ∧
          (Squarefree F₁ →
            ForGeneral K m fun α =>
              ∀ q, Irreducible q → q ^ 2 ∣ gradedQuotMap U b α F₁ →
                Associated q (gradedQuotVar U b α))) ∧
    -- (4) Lifting Dimension Bounds from General Quotients (OS24, Prop 6.9)
    (∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (N d e m D : ℕ),
      1 ≤ N → 1 ≤ d → d ≤ e →
      ∀ (B : StrengthFn e), IsAHSufficient e B →
      ∀ (U : GradedSubspace K N e) (V : QuotGradedSubspace U) (b : BasisLift V m),
        V.IsLiftedStrong B →
        ∀ (ℱ : Finset U.quotRing) (𝒮 : Set (Fin m → K)),
          (∀ F ∈ ℱ, ∃ dF, dF ≤ d ∧ IsQuotForm U dF F) →
          IsZariskiDense K m 𝒮 →
          (∀ α ∈ 𝒮,
            Module.finrank K
              (Submodule.span K ((gradedQuotMap U b α) '' (ℱ : Set U.quotRing))) ≤ D) →
          Module.finrank K (Submodule.span K (ℱ : Set U.quotRing)) ≤
            d ^ 2 * (1 + d) ^ (2 * m + 2) * D *
              (∏ i : Fin e, (i.val + 1) ^ (U.dimSeq i)) *
              (∏ j : Fin m, ((b.deg j).val + 1))))

/-- **External Prerequisite 3 (`GOS24 / GOS25`)**: Garg–Oliveira–Sengupta (ECCC TR25-037 /
SoCG 2025 `GOS24`, and FOCS 2025 `arXiv:2504.14729` `GOS25`), combining:
1. Prime ideal bound (`GOS24`, Theorem 4.16; `arXiv:2504.14729`, Theorem 2.2).
2. Pencil absolute-reducibility bound (`GOS25`, Proposition 2.3).
3. General graded quotients and absolute irreducibility (`GOS24`, Proposition 6.5;
   `arXiv:2504.14729`, Proposition 5.3).
4. Partial linear Edelstein–Kelly bound (`GOS25`, Proposition 3.4, with `F₂.Nonempty`).
5. Product Sylvester–Gallai rank bound over strong quotients (`GOS24`, Main Theorem).
6. Rank bound for simple minimal `Σ^3 Π Σ Π^d` identities (`GOS25`, Corollary 1.4). -/
def GOSTheorem : Prop :=
  -- (1) Prime ideal bound (GOS24, Theorem 4.16)
  (∃ C₁ : ℕ → ℕ,
    ∀ (K : Type) [Field K] [CharZero K] (n m d : ℕ) (w : Fin n ⊕ Fin m → ℕ),
      (∀ s, 1 ≤ w s) → 1 ≤ d →
      ∀ P : MvPolynomial (Fin n ⊕ Fin m) K,
        P.IsWeightedHomogeneous w d →
        P ∉ Ideal.span (Set.range (fun i : Fin n => MvPolynomial.X (Sum.inl i))) →
        IsAbsIrredOverFrac P →
        ∀ Q : Finset (MvPolynomial (Fin n) K),
          (∀ q ∈ Q, Irreducible q ∧ ∃ dq, 1 ≤ dq ∧ q.IsWeightedHomogeneous (w ∘ Sum.inl) dq) →
          (∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → ¬ Associated q₁ q₂) →
          (∀ q ∈ Q, ¬ (Ideal.span
            ({P, MvPolynomial.rename Sum.inl q} : Set (MvPolynomial (Fin n ⊕ Fin m) K))).IsPrime) →
          Q.card ≤ C₁ d) ∧
  -- (2) Pencil absolute-reducibility bound (GOS25, Proposition 2.3)
  (∃ C₂ : ℕ → ℕ,
    ∀ (K : Type) [Field K] [CharZero K] (n m d : ℕ) (w : Fin n ⊕ Fin m → ℕ),
      (∀ s, 1 ≤ w s) → 1 ≤ d →
      ∀ P : MvPolynomial (Fin n ⊕ Fin m) K,
        P.IsWeightedHomogeneous w d →
        P ∉ Ideal.span (Set.range (fun i : Fin n => MvPolynomial.X (Sum.inl i))) →
        IsAbsIrredOverFrac P →
        ∀ Q : Finset (MvPolynomial (Fin n) K),
          (∀ q ∈ Q, ¬ IsAbsIrredOverFrac (P + MvPolynomial.rename Sum.inl q)) →
          Q.card ≤ C₂ d) ∧
  -- (3) General graded quotients preserve nonzero, non-algebra, non-ideal, and abs. irred. (GOS24, Prop 6.5)
  (∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (N e m d : ℕ),
    1 ≤ N → 1 ≤ e → 1 ≤ d → d ≤ e →
    ∀ (B : StrengthFn e), IsAHSufficient e B →
    ∀ (U : GradedSubspace K N e) (V : QuotGradedSubspace U) (b : BasisLift V m),
      V.IsLiftedStrong B →
      ∀ F : U.quotRing, IsQuotForm U d F →
        (F ≠ 0 → ForGeneral K m fun α => gradedQuotMap U b α F ≠ 0) ∧
        (F ∉ V.subalgebra →
          ForGeneral K m fun α =>
            gradedQuotMap U b α F ∉ Algebra.adjoin K ({gradedQuotVar U b α} : Set _)) ∧
        (F ∉ V.ideal →
          ∀ α : Fin m → K, ¬ (gradedQuotVar U b α ∣ gradedQuotMap U b α F)) ∧
        (∀ (V' : QuotGradedSubspace U) (m' : ℕ) (y : Fin m' → U.quotRing) (degy : Fin m' → Fin e)
            (P_rep : MvPolynomial (Fin m ⊕ Fin m') K),
          V.Le V' → V'.IsLiftedStrong B →
          (∀ j, y j ∈ V'.piece (degy j)) →
          LinearIndependent K (Sum.elim (fun i => U.quotMap (b.poly i)) y) →
          Submodule.span K (Set.range (Sum.elim (fun i => U.quotMap (b.poly i)) y)) =
            V'.toSubmodule →
          MvPolynomial.aeval (Sum.elim (fun i => U.quotMap (b.poly i)) y) P_rep = F →
          (F ∉ V.subalgebra → ¬ IsAbsIrredOverFrac P_rep →
            ForGeneral K m fun α => ¬ Irreducible (gradedQuotMap U b α F)) ∧
          (F ∉ V.ideal → IsAbsIrredOverFrac P_rep →
            ForGeneral K m fun α => Irreducible (gradedQuotMap U b α F)))) ∧
  -- (4) Partial linear Edelstein–Kelly bound (GOS25, Proposition 3.4)
  (∃ f_lek : ℕ → ℕ → ℕ,
    ∀ (K : Type) [Field K] [CharZero K] (V : Type) [AddCommGroup V] [Module K V]
      (r δ_num δ_den : ℕ), 1 ≤ δ_num → δ_num ≤ δ_den →
      ∀ (F₁ F₂ F₃ G : Finset V),
        Disjoint F₁ F₂ → Disjoint F₁ F₃ → Disjoint F₂ F₃ →
        Disjoint G F₁ → Disjoint G F₂ → Disjoint G F₃ →
        G.card ≤ r → F₂.Nonempty → F₂.card ≤ F₁.card → F₃.card ≤ F₂.card →
        (∀ v ∈ (F₁ : Set V) ∪ (F₂ : Set V) ∪ (F₃ : Set V) ∪ (G : Set V), v ≠ 0) →
        (∀ u ∈ (F₁ : Set V) ∪ (F₂ : Set V) ∪ (F₃ : Set V) ∪ (G : Set V),
          ∀ v ∈ (F₁ : Set V) ∪ (F₂ : Set V) ∪ (F₃ : Set V) ∪ (G : Set V),
            u ≠ v → LinearIndependent K ![u, v]) →
        (∀ v ∈ F₁, ∃ S : Finset V, S ⊆ F₂ ∧ δ_num * F₂.card ≤ δ_den * S.card ∧
          ∀ u ∈ S, ∃ w ∈ (F₃ : Set V) ∪ (G : Set V), w ∈ Submodule.span K ({v, u} : Set V)) →
        (∀ v ∈ F₂, ∃ S : Finset V, S ⊆ F₁ ∧ δ_num * F₁.card ≤ δ_den * S.card ∧
          ∀ u ∈ S, ∃ w ∈ (F₃ : Set V) ∪ (G : Set V), w ∈ Submodule.span K ({v, u} : Set V)) →
        (∀ v ∈ F₃, ∃ S : Finset V, S ⊆ F₁ ∧ δ_num * F₁.card ≤ δ_den * S.card ∧
          ∀ u ∈ S, ∃ w ∈ (F₂ : Set V) ∪ (G : Set V), w ∈ Submodule.span K ({v, u} : Set V)) →
        Module.finrank K
          (Submodule.span K ((F₁ : Set V) ∪ (F₂ : Set V) ∪ (F₃ : Set V) ∪ (G : Set V))) ≤
          r + f_lek δ_num δ_den) ∧
  -- (5) Product Sylvester–Gallai rank bound over strong quotients (GOS24, Main Theorem)
  (∀ d e : ℕ, 1 ≤ d → 2 ≤ e → d ≤ e →
    ∃ (Λ : StrengthFn e) (f_psg : ℕ → ℕ),
      IsAscending Λ ∧
      ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (N : ℕ), 1 ≤ N →
        ∀ (U : GradedSubspace K N e) (z : U.quotRing) (ℱ : Finset U.quotRing),
          U.IsStrong Λ →
          IsProductSGConfig U d z ℱ →
          Module.finrank K (Submodule.span K (ℱ : Set U.quotRing)) ≤ f_psg U.totalDim) ∧
  -- (6) Rank bound for simple minimal Σ^3 Π Σ Π^d identities (GOS25, Corollary 1.4)
  (∀ d : ℕ, 1 ≤ d →
    ∃ ρ : ℕ, ∀ (K : Type) [Field K] [CharZero K] (n : ℕ), 1 ≤ n →
      ∀ Φ : Depth4Circuit K n 3 d,
        Φ.IsSimple → Φ.IsMinimal → Φ.eval = 0 →
        Module.finrank K (Submodule.span K Φ.bottomPolys) ≤ ρ ∧ Φ.HasAlgRankLe ρ)

/-! ### 4. Main Target (`Σ^4 Π Σ Π^3` Frontier) -/

/-- Boolean resolution of whether simple minimal `Σ^4 Π Σ Π^3` identities over
characteristic-zero fields admit a constant algebraic rank bound `R(4, 3)`. -/
def answer : Bool := sorry

/-- Main target: resolves Beecken–Mittmann–Saxena Conjecture 28 / Gupta Conjecture 1
at the first open frontier `(k, d) = (4, 3)` (`arXiv:2504.14729`, `conclusion.tex`;
`LIPIcs.CCC.2026.17`, Section 7), conditional on the published prerequisite theorems
`AH20`, `OS24`, and `GOS24/GOS25`. -/
theorem main_target
    (hAH20 : AH20Theorem)
    (hOS24 : OS24Theorem)
    (hGOS : GOSTheorem) :
    if answer then HasRankBound 4 3 else ¬ HasRankBound 4 3 := by
  sorry

end Depth4RankBound
