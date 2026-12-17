module

public import Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.List.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Tactic

/-!
# Common: Shared Definitions and Basic Lemmas for `Σ^k Π Σ Π^d` Rank Bounds

This module defines the shared vocabulary across all formalization layers of the paper:
1. Coordinatewise order, arithmetic, basis vectors, and ascending strength functions (`§2.1`).
2. Homogeneous quotient-ring circuits (`QuotCircuit`), simplicity, minimality, irreducible factor
   sets, pairwise symmetric differences (`§1.2`, `§3`), and the main inductive statements
   `MainQuotBound` (`T(k, d, e)`) and `BoundedStrengthBound` (`BS(k, d, e, s0)`).
3. Quotient-ring collapse/strength (`HasQuotCollapse`), degree-`d` pseudo-distance (`psDist`, `§3.2`),
   absolute irreducibility over lifted-strong subspaces (`IsAbsIrredOver`, `badSet`, `§2.2`), and
   Zariski-general predicates on irreducible hypersurfaces (`ForGeneralOn`, `§6.1`).
4. Positive `ℕ`-grading of `U.quotRing = S / ⟨U⟩` via `quotHomogComp`, ensuring degree uniqueness,
   `R_0 = K`, homogeneity of divisors, and `IsUnit` characterization.
-/

@[expose] public section

namespace Depth4RankBound

/-! ## 1. Vector Operations and Strength Function Combinators (`§2.1`) -/

/-- Coordinatewise `≤` on dimension vectors `Fin e → ℕ`. -/
def vecLe {e : ℕ} (δ₁ δ₂ : Fin e → ℕ) : Prop :=
  ∀ i : Fin e, δ₁ i ≤ δ₂ i

/-- Coordinatewise sum `δ₁ + δ₂`. -/
def vecAdd {e : ℕ} (δ₁ δ₂ : Fin e → ℕ) : Fin e → ℕ :=
  fun i => δ₁ i + δ₂ i

/-- Coordinatewise maximum `max(δ₁, δ₂)`. -/
def vecMax {e : ℕ} (δ₁ δ₂ : Fin e → ℕ) : Fin e → ℕ :=
  fun i => max (δ₁ i) (δ₂ i)

/-- The `ℓ¹`-norm `‖δ‖₁ = ∑ i, δ i`. -/
def vecNorm {e : ℕ} (δ : Fin e → ℕ) : ℕ :=
  ∑ i : Fin e, δ i

/-- Standard basis vector `e_r` for degree `r` (`1 ≤ r ≤ e`), zero if out of range. -/
def degBasisVec (e r : ℕ) : Fin e → ℕ :=
  fun i => if i.val + 1 = r then 1 else 0

/-- Indicator vector `c · 1_{≤ r}` supported on degrees `1 ≤ i + 1 ≤ r`. -/
def vecLeDeg (e r c : ℕ) : Fin e → ℕ :=
  fun i => if i.val + 1 ≤ r then c else 0

/-- Indicator vector `c · 1_{< r}` supported on degrees `1 ≤ i + 1 < r`. -/
def vecLtDeg (e r c : ℕ) : Fin e → ℕ :=
  fun i => if i.val + 1 < r then c else 0

/-- Coordinatewise maximum of two strength functions. -/
def strengthMax {e : ℕ} (B₁ B₂ : StrengthFn e) : StrengthFn e :=
  fun δ i => max (B₁ δ i) (B₂ δ i)

/-- Translation of a strength function by a fixed vector `μ`: `(B ∘ t_μ)(δ) = B(δ + μ)`. -/
def strengthTrans {e : ℕ} (B : StrengthFn e) (μ : Fin e → ℕ) : StrengthFn e :=
  fun δ => B (vecAdd δ μ)

/-- Strength function shifted up by `‖δ‖₁` (and doubled if desired) for single-lift transfer
(`OS24`, Prop. 5.14(3)). -/
def strengthPlusNorm {e : ℕ} (B : StrengthFn e) : StrengthFn e :=
  fun δ i => B δ i + vecNorm δ

/-- Pointwise dominance `B₁ ≤ B₂` of strength functions. -/
def strengthLe {e : ℕ} (B₁ B₂ : StrengthFn e) : Prop :=
  ∀ δ i, B₁ δ i ≤ B₂ δ i

/-- Coordinatewise non-decreasing property for a scalar rank function `ξ : (Fin e → ℕ) → ℕ`. -/
def IsMonotoneRank {e : ℕ} (ξ : (Fin e → ℕ) → ℕ) : Prop :=
  ∀ δ₁ δ₂ : Fin e → ℕ, vecLe δ₁ δ₂ → ξ δ₁ ≤ ξ δ₂

lemma vecLe_refl {e : ℕ} (δ : Fin e → ℕ) : vecLe δ δ := fun _ => le_rfl

lemma vecLe_trans {e : ℕ} {δ₁ δ₂ δ₃ : Fin e → ℕ}
    (h12 : vecLe δ₁ δ₂) (h23 : vecLe δ₂ δ₃) : vecLe δ₁ δ₃ :=
  fun i => le_trans (h12 i) (h23 i)

lemma vecLe_add_left {e : ℕ} (δ₁ δ₂ : Fin e → ℕ) : vecLe δ₁ (vecAdd δ₁ δ₂) :=
  fun _ => Nat.le_add_right _ _

lemma vecLe_add_right {e : ℕ} (δ₁ δ₂ : Fin e → ℕ) : vecLe δ₂ (vecAdd δ₁ δ₂) :=
  fun _ => Nat.le_add_left _ _

lemma vecAdd_mono {e : ℕ} {δ₁ δ₂ μ₁ μ₂ : Fin e → ℕ}
    (h₁ : vecLe δ₁ δ₂) (h₂ : vecLe μ₁ μ₂) : vecLe (vecAdd δ₁ μ₁) (vecAdd δ₂ μ₂) :=
  fun i => Nat.add_le_add (h₁ i) (h₂ i)

lemma vecNorm_mono {e : ℕ} {δ₁ δ₂ : Fin e → ℕ} (h : vecLe δ₁ δ₂) :
    vecNorm δ₁ ≤ vecNorm δ₂ :=
  Finset.sum_le_sum fun i _ => h i

lemma isAscending_strengthMax {e : ℕ} {B₁ B₂ : StrengthFn e}
    (h₁ : IsAscending B₁) (h₂ : IsAscending B₂) : IsAscending (strengthMax B₁ B₂) :=
  fun _ _ hle i => max_le_max (h₁ _ _ hle i) (h₂ _ _ hle i)

lemma isAscending_strengthTrans {e : ℕ} {B : StrengthFn e} (h : IsAscending B) (μ : Fin e → ℕ) :
    IsAscending (strengthTrans B μ) :=
  fun _ _ hle i => h _ _ (fun j => Nat.add_le_add_right (hle j) _) i

lemma isAscending_strengthPlusNorm {e : ℕ} {B : StrengthFn e} (h : IsAscending B) :
    IsAscending (strengthPlusNorm B) :=
  fun _ _ hle i => Nat.add_le_add (h _ _ hle i) (vecNorm_mono hle)

lemma isAscending_doubleFn {e : ℕ} {B : StrengthFn e} (h : IsAscending B) :
    IsAscending (doubleFn B) :=
  fun _ _ hle i => Nat.mul_le_mul_left 2 (h _ _ hle i)

/-- Monotonicity of `IsStrongSubspace` in the threshold `t`. -/
lemma isStrongSubspace_mono {K : Type} [Field K] {N d t₁ t₂ : ℕ}
    {V : Submodule K (MvPolynomial (Fin N) K)}
    (ht : t₁ ≤ t₂) (h : IsStrongSubspace d t₂ V) : IsStrongSubspace d t₁ V := by
  refine ⟨h.1, fun F hF hne hcol => h.2 F hF hne ?_⟩
  rcases hcol with ⟨G, degG, hdeg, hmem⟩
  -- Pad or restrict: since `t₁ ≤ t₂`, embed `Fin t₁` into `Fin t₂`.
  by_cases ht1 : t₁ = 0
  · subst ht1
    have hr : Set.range G = ∅ := Set.range_eq_empty G
    rw [hr, Ideal.span_empty, Ideal.mem_bot] at hmem
    exact absurd hmem hne
  · have hpos : 0 < t₁ := Nat.pos_of_ne_zero ht1
    let idx : Fin t₂ → Fin t₁ := fun j =>
      if hj : j.val < t₁ then ⟨j.val, hj⟩ else ⟨0, hpos⟩
    refine ⟨fun j => G (idx j), fun j => degG (idx j), fun j => hdeg (idx j), ?_⟩
    refine Ideal.span_mono ?_ hmem
    rintro _ ⟨j, rfl⟩
    refine ⟨⟨j.val, lt_of_lt_of_le j.isLt ht⟩, ?_⟩
    simp [idx, j.isLt]

/-- Monotonicity of `GradedSubspace.IsStrong` in the strength function `B`. -/
lemma gradedSubspace_isStrong_mono {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} {B₁ B₂ : StrengthFn e}
    (hle : strengthLe B₁ B₂) (h : U.IsStrong B₂) : U.IsStrong B₁ :=
  fun i => isStrongSubspace_mono (hle U.dimSeq i) (h i)

/-- Monotonicity of `QuotGradedSubspace.IsLiftedStrong` in the strength function `B`. -/
lemma quotGradedSubspace_isLiftedStrong_mono {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} {V : QuotGradedSubspace U} {B₁ B₂ : StrengthFn e}
    (hle : strengthLe B₁ B₂) (h : V.IsLiftedStrong B₂) : V.IsLiftedStrong B₁ :=
  fun L hmap hdim => gradedSubspace_isStrong_mono hle (h L hmap hdim)

/-- Any ascending strength function `B'` dominating an AH-sufficient `B` is AH-sufficient. -/
lemma isAHSufficient_of_le {e : ℕ} {B B' : StrengthFn e}
    (hB : IsAHSufficient e B) (hAsc : IsAscending B') (hle : strengthLe B B') :
    IsAHSufficient e B' :=
  ⟨hAsc, fun K _ _ _ N hN V hV => hB.2 K N hN V (gradedSubspace_isStrong_mono hle hV)⟩

/-! ## 2. Homogeneous Quotient-Ring Circuits and Rank Statements (`§1.2`, `§3`) -/

/-- A homogeneous `Σ^k Π Σ Π^d` circuit in the graded quotient ring `R = S / ⟨U⟩`. -/
structure QuotCircuit {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) (k d : ℕ) where
  /-- Lists of nonzero homogeneous bottom factors of degree `≤ d` for each gate. -/
  factors : Fin k → List U.quotRing
  /-- Every factor is nonzero. -/
  factor_ne_zero : ∀ i p, p ∈ factors i → p ≠ 0
  /-- Every factor is homogeneous of some degree `≤ d`. -/
  factor_homog : ∀ i p, p ∈ factors i → ∃ dp, dp ≤ d ∧ IsQuotForm U dp p

/-- The `i`-th multiplication gate `T_i = ∏_j P_{i,j}` of a quotient-ring circuit. -/
noncomputable def QuotCircuit.term {K : Type} [Field K] {N e k d : ℕ}
    {U : GradedSubspace K N e} (C : QuotCircuit U k d) (i : Fin k) : U.quotRing :=
  (C.factors i).prod

/-- The sum `∑_i T_i` computed by a quotient-ring circuit. -/
noncomputable def QuotCircuit.eval {K : Type} [Field K] {N e k d : ℕ}
    {U : GradedSubspace K N e} (C : QuotCircuit U k d) : U.quotRing :=
  ∑ i : Fin k, C.term i

/-- Simplicity: every common divisor of all `k` gates is a unit. -/
def QuotCircuit.IsSimple {K : Type} [Field K] {N e k d : ℕ}
    {U : GradedSubspace K N e} (C : QuotCircuit U k d) : Prop :=
  ∀ g : U.quotRing, (∀ i : Fin k, g ∣ C.term i) → IsUnit g

/-- Minimality: no proper nonempty subset of gates sums to `0`. -/
def QuotCircuit.IsMinimal {K : Type} [Field K] {N e k d : ℕ}
    {U : GradedSubspace K N e} (C : QuotCircuit U k d) : Prop :=
  ∀ S : Finset (Fin k), S.Nonempty → S ≠ Finset.univ → ∑ i ∈ S, C.term i ≠ 0

/-- The canonical set of all irreducible elements dividing at least one gate `T_i`.
Because units in `U.quotRing` are nonzero scalars `K*`, `Submodule.span K C.irredSet` equals
`Submodule.span K ℐ(C)` for any choice of pairwise non-associate representatives `ℐ(C)`. -/
def QuotCircuit.irredSet {K : Type} [Field K] {N e k d : ℕ}
    {U : GradedSubspace K N e} (C : QuotCircuit U k d) : Set U.quotRing :=
  { q | Irreducible q ∧ ∃ i : Fin k, q ∣ C.term i }

/-- The canonical pairwise symmetric difference `T₁ △ T₂`: all irreducibles `q` having
unequal multiplicities in `T₁` and `T₂`. -/
def symmDiffSet {R : Type*} [CommMonoid R] (T₁ T₂ : R) : Set R :=
  { q | Irreducible q ∧ ∃ n : ℕ, ¬ (q ^ n ∣ T₁ ↔ q ^ n ∣ T₂) }

/-- Quotient-ring `t`-collapse of a degree-`d` form `F ∈ R_d` (`§2.1`). -/
def HasQuotCollapse {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) (d t : ℕ) (F : U.quotRing) : Prop :=
  ∃ (G : Fin t → U.quotRing) (degG : Fin t → ℕ),
    (∀ j, 1 ≤ degG j ∧ degG j < d ∧ IsQuotForm U (degG j) (G j)) ∧
    F ∈ Ideal.span (Set.range G)

/-- Main quotient-ring theorem `𝒯(k, d)` at ambient degree bound `e ≥ d` (`Theorem 3.1`):
there exist an ascending strength threshold `μ` and a monotone rank bound `ξ` (independent of `K`
and `N`) bounding `dim_K span_K ℐ(C) ≤ ξ(δ_U)` for all simple minimal homogeneous `Σ^k Π Σ Π^d`
identities over `μ`-strong `U`. -/
def MainQuotBound (k d e : ℕ) : Prop :=
  ∃ (μ : StrengthFn e) (ξ : (Fin e → ℕ) → ℕ),
    IsAscending μ ∧ IsMonotoneRank ξ ∧
    ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (N : ℕ), 1 ≤ N →
      ∀ (U : GradedSubspace K N e) (C : QuotCircuit U k d),
        U.IsStrong μ →
        C.IsSimple → C.IsMinimal → C.eval = 0 →
        FiniteDimensional K (Submodule.span K C.irredSet) ∧
        Module.finrank K (Submodule.span K C.irredSet) ≤ ξ U.dimSeq

/-- Bounded-strength statement `ℬ𝒮(k, d)` at ambient degree bound `e ≥ d` and collapse bound
`s0 ≥ 1` (`§3`): same conclusion as `MainQuotBound` when every degree-`d` irreducible factor
`F ∈ ℐ(C) ∩ R_d` admits an `s0`-collapse in `R = S / ⟨U⟩`. -/
def BoundedStrengthBound (k d e s0 : ℕ) : Prop :=
  ∃ (μ : StrengthFn e) (ξ : (Fin e → ℕ) → ℕ),
    IsAscending μ ∧ IsMonotoneRank ξ ∧
    ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (N : ℕ), 1 ≤ N →
      ∀ (U : GradedSubspace K N e) (C : QuotCircuit U k d),
        U.IsStrong μ →
        C.IsSimple → C.IsMinimal → C.eval = 0 →
        (∀ F ∈ C.irredSet, IsQuotForm U d F → HasQuotCollapse U d s0 F) →
        FiniteDimensional K (Submodule.span K C.irredSet) ∧
        Module.finrank K (Submodule.span K C.irredSet) ≤ ξ U.dimSeq

/-- Rank bound restricted to algebraically closed characteristic-zero fields. -/
def HasRankBoundAlgClosed (k d : ℕ) : Prop :=
  ∃ R : ℕ, ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (n : ℕ), 1 ≤ n →
    ∀ Φ : Depth4Circuit K n k d,
      Φ.IsSimple → Φ.IsMinimal → Φ.eval = 0 → Φ.HasAlgRankLe R

/-! ## 3. Pseudo-Distance, Absolute Irreducibility, and Zariski-General Predicates -/

/-- Degree-`d` pseudo-distance `ps-dist_d(F, V) < s` (`§3.2`): `F` differs from some degree-`d`
element of `K[V]` by a form having an `(s - 1)`-collapse (or `F ∈ K[V]` when `s ≥ 1`). -/
def PsDistLt {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} (d s : ℕ) (F : U.quotRing) (V : QuotGradedSubspace U) : Prop :=
  1 ≤ s ∧ ∃ Q : U.quotRing, Q ∈ V.subalgebra ∧ IsQuotForm U d Q ∧
    (F = Q ∨ HasQuotCollapse U d (s - 1) (F - Q))

/-- Absolute irreducibility of a form `F ∈ R \ (V)R` over a `B`-lifted-strong subspace `V` (`§2.2`),
defined canonically via general graded quotients: for every `BasisLift` `b` of `V`,
`φ_{V, α}(F)` is irreducible for Zariski-general `α`. -/
def IsAbsIrredOver {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} (V : QuotGradedSubspace U) (F : U.quotRing) : Prop :=
  F ∉ V.ideal ∧
  ∀ (m : ℕ) (b : BasisLift V m), ForGeneral K m fun α => Irreducible (gradedQuotMap U b α F)

/-- The set `B(Y, C)` of degree-`d` irreducible factors of `C` outside `(Y)R` that are
absolutely irreducible over `Y` (`§2.2`). -/
def badSet {K : Type} [Field K] {N e k d : ℕ}
    {U : GradedSubspace K N e} (Y : QuotGradedSubspace U) (C : QuotCircuit U k d) :
    Set U.quotRing :=
  { F | F ∈ C.irredSet ∧ IsQuotForm U d F ∧ IsAbsIrredOver Y F }

/-- A predicate `P` holds for *Zariski-general* `γ` on the hypersurface `Z(H) ⊆ K^m`
(`H ∈ K[t_1, ..., t_m]` irreducible) if there is `g ∉ (H)` such that `P γ` holds whenever
`H(γ) = 0` and `g(γ) ≠ 0` (`§2.2`, `§6.1`). -/
def ForGeneralOn (K : Type) [Field K] {m : ℕ} (H : MvPolynomial (Fin m) K)
    (P : (Fin m → K) → Prop) : Prop :=
  ∃ g : MvPolynomial (Fin m) K, g ∉ Ideal.span ({H} : Set (MvPolynomial (Fin m) K)) ∧
    ∀ γ : Fin m → K, MvPolynomial.eval γ H = 0 → MvPolynomial.eval γ g ≠ 0 → P γ

/-- Intersection of two Zariski-general predicates on `K^m`. -/
lemma forGeneral_and {K : Type} [Field K] {m : ℕ} {P Q : (Fin m → K) → Prop}
    (hP : ForGeneral K m P) (hQ : ForGeneral K m Q) :
    ForGeneral K m (fun α => P α ∧ Q α) := by
  rcases hP with ⟨g₁, hg₁, h₁⟩
  rcases hQ with ⟨g₂, hg₂, h₂⟩
  refine ⟨g₁ * g₂, mul_ne_zero hg₁ hg₂, fun α hα => ?_⟩
  rw [map_mul] at hα
  exact ⟨h₁ α (left_ne_zero_of_mul hα), h₂ α (right_ne_zero_of_mul hα)⟩

/-- Finite intersection of Zariski-general predicates on `K^m`. -/
lemma forGeneral_finset_all {K : Type} [Field K] {m : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → (Fin m → K) → Prop) (hP : ∀ i ∈ s, ForGeneral K m (P i)) :
    ForGeneral K m (fun α => ∀ i ∈ s, P i α) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun _ _ _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert a t ha ih =>
    have h1 := hP a (Finset.mem_insert_self a t)
    have h2 := ih (fun i hi => hP i (Finset.mem_insert_of_mem hi))
    rcases forGeneral_and h1 h2 with ⟨g, hg, h⟩
    refine ⟨g, hg, fun α hα i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hit
    · exact (h α hα).1
    · exact (h α hα).2 i hit

/-- Intersection of two Zariski-general predicates on an irreducible hypersurface `Z(H)`. -/
lemma forGeneralOn_and {K : Type} [Field K] {m : ℕ} {H : MvPolynomial (Fin m) K}
    (hH : Irreducible H) {P Q : (Fin m → K) → Prop}
    (hP : ForGeneralOn K H P) (hQ : ForGeneralOn K H Q) :
    ForGeneralOn K H (fun γ => P γ ∧ Q γ) := by
  rcases hP with ⟨g₁, hg₁, h₁⟩
  rcases hQ with ⟨g₂, hg₂, h₂⟩
  have hPrime : (Ideal.span ({H} : Set (MvPolynomial (Fin m) K))).IsPrime :=
    (Ideal.span_singleton_prime hH.ne_zero).mpr hH.prime
  refine ⟨g₁ * g₂, fun hmem => ?_, fun γ hγ0 hγ => ?_⟩
  · rcases hPrime.mem_or_mem hmem with h | h
    · exact hg₁ h
    · exact hg₂ h
  · rw [map_mul] at hγ
    exact ⟨h₁ γ hγ0 (left_ne_zero_of_mul hγ), h₂ γ hγ0 (right_ne_zero_of_mul hγ)⟩

/-- Finite intersection of Zariski-general predicates on an irreducible hypersurface `Z(H)`. -/
lemma forGeneralOn_finset_all {K : Type} [Field K] {m : ℕ} {H : MvPolynomial (Fin m) K}
    (hH : Irreducible H) {ι : Type*} (s : Finset ι)
    (P : ι → (Fin m → K) → Prop) (hP : ∀ i ∈ s, ForGeneralOn K H (P i)) :
    ForGeneralOn K H (fun γ => ∀ i ∈ s, P i γ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, ?_, fun _ _ _ _ h => absurd h (Finset.notMem_empty _)⟩
    intro h1
    rw [Ideal.mem_span_singleton] at h1
    exact hH.not_isUnit (isUnit_of_dvd_one h1)
  | @insert a t ha ih =>
    have h1 := hP a (Finset.mem_insert_self a t)
    have h2 := ih (fun i hi => hP i (Finset.mem_insert_of_mem hi))
    rcases forGeneralOn_and hH h1 h2 with ⟨g, hg, h⟩
    refine ⟨g, hg, fun γ hγ0 hγ i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hit
    · exact (h γ hγ0 hγ).1
    · exact (h γ hγ0 hγ).2 i hit

/-- Any Zariski-general predicate over an infinite field holds at some point. -/
lemma forGeneral_exists {K : Type} [Field K] [Infinite K] {m : ℕ} {P : (Fin m → K) → Prop}
    (hP : ForGeneral K m P) : ∃ α : Fin m → K, P α := by
  rcases hP with ⟨g, hg, h⟩
  have hne : ∃ α : Fin m → K, MvPolynomial.eval α g ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hg (MvPolynomial.funext fun α => by simpa using hall α)
  rcases hne with ⟨α, hα⟩
  exact ⟨α, h α hα⟩

/-- Any Zariski-general predicate on an irreducible hypersurface `Z(H)` over an algebraically
closed field holds at some point `γ ∈ Z(H)`. -/
lemma forGeneralOn_exists {K : Type} [Field K] [IsAlgClosed K] {m : ℕ}
    {H : MvPolynomial (Fin m) K} (hH : Irreducible H) {P : (Fin m → K) → Prop}
    (hP : ForGeneralOn K H P) : ∃ γ : Fin m → K, MvPolynomial.eval γ H = 0 ∧ P γ := by
  rcases hP with ⟨g, hg, h⟩
  have hPrime : (Ideal.span ({H} : Set (MvPolynomial (Fin m) K))).IsPrime :=
    (Ideal.span_singleton_prime hH.ne_zero).mpr hH.prime
  have hvan : MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K
      (Ideal.span ({H} : Set (MvPolynomial (Fin m) K)))) =
      Ideal.span ({H} : Set (MvPolynomial (Fin m) K)) :=
    MvPolynomial.IsPrime.vanishingIdeal_zeroLocus _
  have hnotmem : g ∉ MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K
      (Ideal.span ({H} : Set (MvPolynomial (Fin m) K)))) := by
    rwa [hvan]
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hnotmem
  push Not at hnotmem
  rcases hnotmem with ⟨γ, hγZ, hγg⟩
  have hγH : MvPolynomial.eval γ H = 0 := by
    have := hγZ H (Ideal.subset_span (Set.mem_singleton H))
    simpa [MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using this
  have hγg' : MvPolynomial.eval γ g ≠ 0 := by
    simpa [MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using hγg
  exact ⟨γ, hγH, h γ hγH hγg'⟩

/-- Every Zariski-general subset of `K^m` is Zariski-dense over an infinite field. -/
lemma forGeneral_isZariskiDense {K : Type} [Field K] [Infinite K] {m : ℕ}
    {P : (Fin m → K) → Prop} (hP : ForGeneral K m P) :
    IsZariskiDense K m { α | P α } := by
  intro f hf
  rcases hP with ⟨g, hg, h⟩
  have hne : f * g ≠ 0 := mul_ne_zero hf hg
  have hex : ∃ α : Fin m → K, MvPolynomial.eval α (f * g) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (MvPolynomial.funext fun α => by simpa using hall α)
  rcases hex with ⟨α, hα⟩
  rw [map_mul] at hα
  exact ⟨α, h α (right_ne_zero_of_mul hα), left_ne_zero_of_mul hα⟩

/-! ## 4. Positive `ℕ`-Grading of `U.quotRing = S / ⟨U⟩` -/

/-- `U.ideal` is closed under `MvPolynomial.homogeneousComponent m`. -/
lemma gradedSubspace_ideal_homogeneousComponent {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) (m : ℕ) {p : MvPolynomial (Fin N) K}
    (hp : p ∈ U.ideal) : MvPolynomial.homogeneousComponent m p ∈ U.ideal := by
  have hall : ∀ q ∈ U.ideal, ∀ k : ℕ, MvPolynomial.homogeneousComponent k q ∈ U.ideal := by
    intro q hq
    rw [GradedSubspace.ideal] at hq
    refine Submodule.span_induction (p := fun q _ => ∀ k : ℕ,
      MvPolynomial.homogeneousComponent k q ∈ U.ideal) ?_ ?_ ?_ ?_ hq
    · intro x hx k
      change x ∈ U.toSubmodule at hx
      rw [GradedSubspace.toSubmodule] at hx
      refine Submodule.iSup_induction (motive := fun y =>
        MvPolynomial.homogeneousComponent k y ∈ U.ideal) (p := U.piece) hx ?_ ?_ ?_
      · intro i y hy
        have hhom : y ∈ MvPolynomial.homogeneousSubmodule (Fin N) K (i.val + 1) :=
          U.isHomogeneous i y hy
        rw [MvPolynomial.homogeneousComponent_of_mem hhom]
        split_ifs
        · exact Ideal.subset_span (Submodule.mem_iSup_of_mem i hy)
        · exact Ideal.zero_mem _
      · simp
      · intro a b ha hb
        rw [map_add]
        exact Ideal.add_mem _ ha hb
    · intro k; simp
    · intro a b _ _ ha hb k
      rw [map_add]
      exact Ideal.add_mem _ (ha k) (hb k)
    · intro a b _ hb k
      have ha_sum : a = ∑ j ∈ Finset.range (a.totalDegree + 1),
          MvPolynomial.homogeneousComponent j a :=
        (MvPolynomial.sum_homogeneousComponent a).symm
      have hb_sum : b = ∑ j ∈ Finset.range (b.totalDegree + 1),
          MvPolynomial.homogeneousComponent j b :=
        (MvPolynomial.sum_homogeneousComponent b).symm
      have heq : MvPolynomial.homogeneousComponent k (a • b) =
          ∑ i ∈ Finset.range (a.totalDegree + 1), ∑ j ∈ Finset.range (b.totalDegree + 1),
            MvPolynomial.homogeneousComponent k
              (MvPolynomial.homogeneousComponent i a * MvPolynomial.homogeneousComponent j b) := by
        calc MvPolynomial.homogeneousComponent k (a • b)
            = MvPolynomial.homogeneousComponent k
                ((∑ i ∈ Finset.range (a.totalDegree + 1), MvPolynomial.homogeneousComponent i a) *
                 (∑ j ∈ Finset.range (b.totalDegree + 1), MvPolynomial.homogeneousComponent j b)) := by
              rw [smul_eq_mul, ← ha_sum, ← hb_sum]
          _ = ∑ i ∈ Finset.range (a.totalDegree + 1), ∑ j ∈ Finset.range (b.totalDegree + 1),
                MvPolynomial.homogeneousComponent k
                  (MvPolynomial.homogeneousComponent i a * MvPolynomial.homogeneousComponent j b) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
      rw [heq]
      refine Ideal.sum_mem _ fun i _ => Ideal.sum_mem _ fun j _ => ?_
      have hhom : (MvPolynomial.homogeneousComponent i a *
          MvPolynomial.homogeneousComponent j b).IsHomogeneous (i + j) :=
        (MvPolynomial.homogeneousComponent_isHomogeneous i a).mul
          (MvPolynomial.homogeneousComponent_isHomogeneous j b)
      rw [MvPolynomial.homogeneousComponent_of_mem hhom]
      split_ifs
      · exact Ideal.mul_mem_left _ _ (hb j)
      · exact Ideal.zero_mem _
  exact hall p hp m

/-- Every element of `U.ideal` has zero degree-`0` homogeneous component (since `U` is
generated in degrees `≥ 1`). -/
lemma gradedSubspace_ideal_homogeneousComponent_zero {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) {p : MvPolynomial (Fin N) K}
    (hp : p ∈ U.ideal) : MvPolynomial.homogeneousComponent 0 p = 0 := by
  rw [GradedSubspace.ideal] at hp
  refine Submodule.span_induction (p := fun q _ =>
    MvPolynomial.homogeneousComponent 0 q = 0) ?_ ?_ ?_ ?_ hp
  · intro x hx
    change x ∈ U.toSubmodule at hx
    rw [GradedSubspace.toSubmodule] at hx
    refine Submodule.iSup_induction (motive := fun y =>
      MvPolynomial.homogeneousComponent 0 y = 0) (p := U.piece) hx ?_ ?_ ?_
    · intro i y hy
      have hhom : y ∈ MvPolynomial.homogeneousSubmodule (Fin N) K (i.val + 1) :=
        U.isHomogeneous i y hy
      rw [MvPolynomial.homogeneousComponent_of_mem hhom]
      simp
    · simp
    · intro a b ha hb; rw [map_add, ha, hb, add_zero]
  · simp
  · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
  · intro a b _ hb
    rw [smul_eq_mul, MvPolynomial.homogeneousComponent_zero]
    rw [MvPolynomial.homogeneousComponent_zero] at hb
    have hb0 : MvPolynomial.constantCoeff b = 0 := by
      have := congrArg MvPolynomial.constantCoeff hb
      simpa [MvPolynomial.constantCoeff_eq] using this
    rw [← MvPolynomial.constantCoeff_eq, map_mul, hb0, mul_zero, map_zero]

/-- The degree-`m` homogeneous projection `U.quotRing →ₗ[K] U.quotRing`. -/
noncomputable def quotHomogComp {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) (m : ℕ) : U.quotRing →ₗ[K] U.quotRing :=
  Submodule.liftQ (U.ideal.restrictScalars K)
    (U.quotMap.toLinearMap.comp (MvPolynomial.homogeneousComponent m))
    (by
      intro p hp
      change U.quotMap (MvPolynomial.homogeneousComponent m p) = 0
      rw [GradedSubspace.quotMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact gradedSubspace_ideal_homogeneousComponent U m hp)

lemma quotHomogComp_quotMap {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) (m : ℕ) (p : MvPolynomial (Fin N) K) :
    quotHomogComp U m (U.quotMap p) = U.quotMap (MvPolynomial.homogeneousComponent m p) := rfl

lemma isQuotForm_iff_quotHomogComp {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) (m : ℕ) (r : U.quotRing) :
    IsQuotForm U m r ↔ quotHomogComp U m r = r := by
  constructor
  · rintro ⟨F, hF, rfl⟩
    rw [quotHomogComp_quotMap, MvPolynomial.homogeneousComponent_of_mem hF, if_pos rfl]
  · intro hr
    rcases Ideal.Quotient.mk_surjective r with ⟨F, rfl⟩
    refine ⟨MvPolynomial.homogeneousComponent m F,
      MvPolynomial.homogeneousComponent_isHomogeneous m F, ?_⟩
    exact hr

lemma isQuotForm_eq_zero_of_ne {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) {m n : ℕ} (hmn : m ≠ n) {r : U.quotRing}
    (hm : IsQuotForm U m r) (hn : IsQuotForm U n r) : r = 0 := by
  rcases hm with ⟨F, hF, rfl⟩
  have h1 := (isQuotForm_iff_quotHomogComp U n (U.quotMap F)).mp hn
  rw [quotHomogComp_quotMap, MvPolynomial.homogeneousComponent_of_mem hF,
    ite_eq_right (fun h => absurd h.symm hmn), map_zero] at h1
  exact h1.symm

lemma isQuotForm_zero_iff {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) (r : U.quotRing) :
    IsQuotForm U 0 r ↔ ∃ c : K, algebraMap K U.quotRing c = r := by
  constructor
  · rintro ⟨F, hF, rfl⟩
    refine ⟨MvPolynomial.constantCoeff F, ?_⟩
    have hF0 : MvPolynomial.homogeneousComponent 0 F = F := by
      rw [MvPolynomial.homogeneousComponent_of_mem hF]
      simp
    have hFC : MvPolynomial.C (MvPolynomial.constantCoeff F) = F := by
      rw [MvPolynomial.constantCoeff_eq, ← MvPolynomial.homogeneousComponent_zero, hF0]
    conv_rhs => rw [← hFC]
    rfl
  · rintro ⟨c, rfl⟩
    exact ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin N) c, rfl⟩

lemma algebraMap_quotRing_injective {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) : Function.Injective (algebraMap K U.quotRing) := by
  intro a b hab
  have hsub : MvPolynomial.C (a - b) ∈ U.ideal := by
    have h0 : U.quotMap (MvPolynomial.C (a - b)) = 0 := by
      change algebraMap K U.quotRing (a - b) = 0
      rw [map_sub, sub_eq_zero]
      exact hab
    rw [GradedSubspace.quotMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at h0
    exact h0
  have hzero := gradedSubspace_ideal_homogeneousComponent_zero U hsub
  rw [MvPolynomial.homogeneousComponent_zero, MvPolynomial.coeff_zero_C] at hzero
  have hC : a - b = 0 := by
    have := congrArg MvPolynomial.constantCoeff hzero
    simpa using this
  exact sub_eq_zero.mp hC

end Depth4RankBound
