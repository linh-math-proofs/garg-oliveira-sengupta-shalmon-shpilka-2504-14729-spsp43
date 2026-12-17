module

public import Defs
public import Common
public import Regularization
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# StrongQuotients: Prime Extension, Factorial Closure, Evaluation Lifting, and Absolute Irreducibility

Formalizes Section 2.2 of the paper (Lemmas 2.3–2.7) directly from `AH20Theorem`,
`OS24Theorem`, and `GOSTheorem` (without Cohen–Macaulay or module-freeness axioms):
- Grading/UFD basics on `U.quotRing`: `isUnit_quotRing_iff`, `isQuotForm_of_dvd`, `exists_basisLift`.
- `prime_extension_and_contraction` (`Lemma 2.6`): prime extension & ideal contraction for `K[V] ⊆ R`
  from `AH20Theorem (4)–(5)`.
- `factorial_closure_subalgebra` (`Lemma 2.3(1)`) and `factorial_closure_gradedQuot` (`Lemma 2.3(2)`):
  polynomial-ring structure and factorial closure of `K[V]` in `R` and `K[y, v̄]` in `R[y]/I_{W, γ}`
  directly from `AH20Theorem (1)–(4)` and `OS24Theorem (3a)`.
- `bounded_dim_factorial_closure` (`Lemma 2.7`): bounded-dimension factorially closed subalgebra
  `A_ℱ ⊆ R` via positive grading (`deg p ≤ d_min`), avoiding module freeness.
- `eval_lifting_general` (`Lemma 2.4(i)`, via `OS24Theorem (4)`) and `eval_lifting_hypersurface`
  (`Lemma 2.4(ii)`, via finite-dimensional degree-`j` linear algebra, single-form hulls, and
  Hilbert's Nullstellensatz on `Z(H)`).
- `isAbsIrredOver_iff_hull` and `badSet_antitone` (`Lemma 2.5(1)–(2)`, via `GOSTheorem (3)`).
-/

@[expose] public section

namespace Depth4RankBound

/-! ## 1. Positive Grading, Units, Homogeneous Divisors, and Basis Lifts -/

private lemma quotHomogComp_mul {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) (k : ℕ) (x y : U.quotRing) :
    quotHomogComp U k (x * y) =
      ∑ ij ∈ Finset.antidiagonal k, quotHomogComp U ij.1 x * quotHomogComp U ij.2 y := by
  rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
  rcases Ideal.Quotient.mk_surjective y with ⟨q, rfl⟩
  change quotHomogComp U k (U.quotMap (p * q)) =
    ∑ ij ∈ Finset.antidiagonal k,
      quotHomogComp U ij.1 (U.quotMap p) * quotHomogComp U ij.2 (U.quotMap q)
  simp_rw [quotHomogComp_quotMap, ← map_mul, ← map_sum]
  congr 1
  have hp : p = ∑ i ∈ Finset.range (p.totalDegree + 1), MvPolynomial.homogeneousComponent i p :=
    (MvPolynomial.sum_homogeneousComponent p).symm
  have hq : q = ∑ j ∈ Finset.range (q.totalDegree + 1), MvPolynomial.homogeneousComponent j q :=
    (MvPolynomial.sum_homogeneousComponent q).symm
  have hmul : MvPolynomial.homogeneousComponent k (p * q) =
      ∑ i ∈ Finset.range (p.totalDegree + 1), ∑ j ∈ Finset.range (q.totalDegree + 1),
        if i + j = k then
          MvPolynomial.homogeneousComponent i p * MvPolynomial.homogeneousComponent j q
        else 0 := by
    conv_lhs => rw [hp, hq]
    simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous i p).mul
      (MvPolynomial.homogeneousComponent_isHomogeneous j q)
    rw [MvPolynomial.homogeneousComponent_of_mem hhom]
    simp [eq_comm]
  rw [hmul]
  -- Match both sums by showing terms outside `range (totalDegree + 1)` are zero
  have hzero_p : ∀ i, p.totalDegree + 1 ≤ i → MvPolynomial.homogeneousComponent i p = 0 := by
    intro i hi
    exact MvPolynomial.homogeneousComponent_eq_zero i p (Nat.lt_of_succ_le hi)
  have hzero_q : ∀ j, q.totalDegree + 1 ≤ j → MvPolynomial.homogeneousComponent j q = 0 := by
    intro j hj
    exact MvPolynomial.homogeneousComponent_eq_zero j q (Nat.lt_of_succ_le hj)
  let M := max (p.totalDegree + 1) (max (q.totalDegree + 1) (k + 1))
  have h1 : (∑ i ∈ Finset.range (p.totalDegree + 1), ∑ j ∈ Finset.range (q.totalDegree + 1),
      if i + j = k then
        MvPolynomial.homogeneousComponent i p * MvPolynomial.homogeneousComponent j q
      else 0) =
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
        if i + j = k then
          MvPolynomial.homogeneousComponent i p * MvPolynomial.homogeneousComponent j q
        else 0 := by
    rw [Finset.sum_subset (Finset.range_mono (le_max_left _ _))]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_subset (Finset.range_mono (le_trans (le_max_left _ _) (le_max_right _ _)))]
      intro j _ hj
      simp only [Finset.mem_range, not_lt] at hj
      simp [hzero_q j hj]
    · intro i _ hi
      simp only [Finset.mem_range, not_lt] at hi
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hzero_p i hi]
  rw [h1, ← Finset.sum_product']
  symm
  trans (∑ ij ∈ Finset.antidiagonal k,
      if ij.1 + ij.2 = k then
        MvPolynomial.homogeneousComponent ij.1 p * MvPolynomial.homogeneousComponent ij.2 q
      else 0)
  · refine Finset.sum_congr rfl fun ij hij => ?_
    rw [Finset.mem_antidiagonal] at hij
    simp [hij]
  · refine Finset.sum_subset ?_ ?_
    · intro ij hij
      rw [Finset.mem_antidiagonal] at hij
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      have hk : k + 1 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
      exact ⟨by omega, by omega⟩
    · intro ij _ hij
      rw [Finset.mem_antidiagonal] at hij
      simp [hij]

private lemma exists_homog_bound {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) (x : U.quotRing) :
    ∃ D : ℕ, (∀ i, D < i → quotHomogComp U i x = 0) ∧
      x = ∑ i ∈ Finset.range (D + 1), quotHomogComp U i x := by
  rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
  refine ⟨p.totalDegree, fun i hi => ?_, ?_⟩
  · change U.quotMap (MvPolynomial.homogeneousComponent i p) = 0
    rw [MvPolynomial.homogeneousComponent_eq_zero i p hi, map_zero]
  · change U.quotMap p = ∑ i ∈ Finset.range (p.totalDegree + 1),
      U.quotMap (MvPolynomial.homogeneousComponent i p)
    rw [← map_sum, MvPolynomial.sum_homogeneousComponent]

private lemma quotHomogComp_of_isQuotForm {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) {d k : ℕ} {x : U.quotRing} (hx : IsQuotForm U d x) :
    quotHomogComp U k x = if d = k then x else 0 := by
  rcases hx with ⟨p, hp, rfl⟩
  rw [quotHomogComp_quotMap, MvPolynomial.homogeneousComponent_of_mem hp]
  by_cases h : d = k
  · subst h; simp
  · rw [ite_eq_right (fun h' => absurd h'.symm h), ite_eq_right (fun h' => absurd h' h), map_zero]

/-- In a domain `U.quotRing`, any divisor of a nonzero homogeneous form of degree `d` is
homogeneous of some degree `dq ≤ d`. -/
theorem isQuotForm_of_dvd {K : Type} [Field K] {N e d : ℕ}
    (U : GradedSubspace K N e) [IsDomain U.quotRing]
    {F q : U.quotRing} (hF : IsQuotForm U d F) (hF0 : F ≠ 0) (hdvd : q ∣ F) :
    ∃ dq, dq ≤ d ∧ IsQuotForm U dq q := by
  classical
  rcases hdvd with ⟨r, hqr⟩
  have hq0 : q ≠ 0 := fun h => hF0 (by rw [hqr, h, zero_mul])
  have hr0 : r ≠ 0 := fun h => hF0 (by rw [hqr, h, mul_zero])
  rcases exists_homog_bound U q with ⟨Dq, hDq_zero, hDq_sum⟩
  rcases exists_homog_bound U r with ⟨Dr, hDr_zero, hDr_sum⟩
  let Sq := (Finset.range (Dq + 1)).filter (fun i => quotHomogComp U i q ≠ 0)
  let Sr := (Finset.range (Dr + 1)).filter (fun i => quotHomogComp U i r ≠ 0)
  have hSq_ne : Sq.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hq0
    rw [hDq_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    by_contra hne
    have : i ∈ Sq := Finset.mem_filter.mpr ⟨hi, hne⟩
    rw [h] at this
    exact Finset.notMem_empty _ this
  have hSr_ne : Sr.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hr0
    rw [hDr_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    by_contra hne
    have : i ∈ Sr := Finset.mem_filter.mpr ⟨hi, hne⟩
    rw [h] at this
    exact Finset.notMem_empty _ this
  obtain ⟨q_max, hq_max_def⟩ : ∃ m, m = Sq.max' hSq_ne := ⟨_, rfl⟩
  obtain ⟨q_min, hq_min_def⟩ : ∃ m, m = Sq.min' hSq_ne := ⟨_, rfl⟩
  obtain ⟨r_max, hr_max_def⟩ : ∃ m, m = Sr.max' hSr_ne := ⟨_, rfl⟩
  obtain ⟨r_min, hr_min_def⟩ : ∃ m, m = Sr.min' hSr_ne := ⟨_, rfl⟩
  have hq_max_mem : q_max ∈ Sq := hq_max_def ▸ Sq.max'_mem hSq_ne
  have hq_min_mem : q_min ∈ Sq := hq_min_def ▸ Sq.min'_mem hSq_ne
  have hr_max_mem : r_max ∈ Sr := hr_max_def ▸ Sr.max'_mem hSr_ne
  have hr_min_mem : r_min ∈ Sr := hr_min_def ▸ Sr.min'_mem hSr_ne
  have hq_max_ne : quotHomogComp U q_max q ≠ 0 := (Finset.mem_filter.mp hq_max_mem).2
  have hq_min_ne : quotHomogComp U q_min q ≠ 0 := (Finset.mem_filter.mp hq_min_mem).2
  have hr_max_ne : quotHomogComp U r_max r ≠ 0 := (Finset.mem_filter.mp hr_max_mem).2
  have hr_min_ne : quotHomogComp U r_min r ≠ 0 := (Finset.mem_filter.mp hr_min_mem).2
  have hq_gt : ∀ i, q_max < i → quotHomogComp U i q = 0 := by
    intro i hi
    by_cases hle : i ≤ Dq
    · by_contra hne
      have hmem : i ∈ Sq := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
      have hle' : i ≤ q_max := hq_max_def ▸ Sq.le_max' i hmem
      omega
    · exact hDq_zero i (by omega)
  have hr_gt : ∀ j, r_max < j → quotHomogComp U j r = 0 := by
    intro j hj
    by_cases hle : j ≤ Dr
    · by_contra hne
      have hmem : j ∈ Sr := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
      have hle' : j ≤ r_max := hr_max_def ▸ Sr.le_max' j hmem
      omega
    · exact hDr_zero j (by omega)
  have hq_lt : ∀ i, i < q_min → quotHomogComp U i q = 0 := by
    intro i hi
    by_cases hle : i ≤ Dq
    · by_contra hne
      have hmem : i ∈ Sq := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
      have hle' : q_min ≤ i := hq_min_def ▸ Sq.min'_le i hmem
      omega
    · exact hDq_zero i (by omega)
  have hr_lt : ∀ j, j < r_min → quotHomogComp U j r = 0 := by
    intro j hj
    by_cases hle : j ≤ Dr
    · by_contra hne
      have hmem : j ∈ Sr := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
      have hle' : r_min ≤ j := hr_min_def ▸ Sr.min'_le j hmem
      omega
    · exact hDr_zero j (by omega)
  have htop_ne : quotHomogComp U (q_max + r_max) F ≠ 0 := by
    rw [hqr, quotHomogComp_mul]
    rw [Finset.sum_eq_single (q_max, r_max)]
    · exact mul_ne_zero hq_max_ne hr_max_ne
    · intro ij hij hne
      rw [Finset.mem_antidiagonal] at hij
      rcases ij with ⟨a, b⟩
      by_cases h1 : q_max < a
      · rw [hq_gt a h1, zero_mul]
      · have h2 : r_max < b := by
          have : a ≠ q_max ∨ b ≠ r_max := by
            by_contra h
            push Not at h
            exact hne (Prod.ext h.1 h.2)
          omega
        rw [hr_gt b h2, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (rfl : q_max + r_max = q_max + r_max)) hnot
  have hbot_ne : quotHomogComp U (q_min + r_min) F ≠ 0 := by
    rw [hqr, quotHomogComp_mul]
    rw [Finset.sum_eq_single (q_min, r_min)]
    · exact mul_ne_zero hq_min_ne hr_min_ne
    · intro ij hij hne
      rw [Finset.mem_antidiagonal] at hij
      rcases ij with ⟨a, b⟩
      by_cases h1 : a < q_min
      · rw [hq_lt a h1, zero_mul]
      · have h2 : b < r_min := by
          have : a ≠ q_min ∨ b ≠ r_min := by
            by_contra h
            push Not at h
            exact hne (Prod.ext h.1 h.2)
          omega
        rw [hr_lt b h2, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (rfl : q_min + r_min = q_min + r_min)) hnot
  have htop_eq : q_max + r_max = d := by
    by_contra hne
    rw [quotHomogComp_of_isQuotForm U hF, ite_eq_right (fun h => absurd h.symm hne)] at htop_ne
    exact htop_ne rfl
  have hbot_eq : q_min + r_min = d := by
    by_contra hne
    rw [quotHomogComp_of_isQuotForm U hF, ite_eq_right (fun h => absurd h.symm hne)] at hbot_ne
    exact hbot_ne rfl
  have hq_le : q_min ≤ q_max := hq_min_def ▸ Sq.min'_le q_max hq_max_mem
  have hr_le : r_min ≤ r_max := hr_min_def ▸ Sr.min'_le r_max hr_max_mem
  have hq_eq : q_min = q_max := by omega
  refine ⟨q_min, by omega, ?_⟩
  rw [isQuotForm_iff_quotHomogComp]
  conv_rhs => rw [hDq_sum]
  rw [Finset.sum_eq_single q_min]
  · intro i _ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hq_lt i hlt
    · exact hq_gt i (hq_eq ▸ hgt)
  · intro hnot
    exact absurd (Finset.mem_filter.mp hq_min_mem).1 hnot

/-- In a domain `U.quotRing`, units are precisely nonzero scalars in `K`. -/
theorem isUnit_quotRing_iff {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) [IsDomain U.quotRing] (u : U.quotRing) :
    IsUnit u ↔ ∃ c : K, c ≠ 0 ∧ algebraMap K U.quotRing c = u := by
  constructor
  · intro hu
    have hdvd : u ∣ (1 : U.quotRing) := hu.dvd
    have h1 : IsQuotForm U 0 (1 : U.quotRing) :=
      (isQuotForm_zero_iff U 1).mpr ⟨1, map_one _⟩
    rcases isQuotForm_of_dvd U h1 one_ne_zero hdvd with ⟨dq, hdq, hu_hom⟩
    have hdq0 : dq = 0 := Nat.eq_zero_of_le_zero hdq
    subst hdq0
    rcases (isQuotForm_zero_iff U u).mp hu_hom with ⟨c, rfl⟩
    refine ⟨c, ?_, rfl⟩
    intro hc
    subst hc
    rw [map_zero] at hu
    exact not_isUnit_zero hu
  · rintro ⟨c, hc, rfl⟩
    exact (IsUnit.mk0 c hc).map (algebraMap K U.quotRing)

private lemma finiteDimensional_homogeneousSubmodule {K : Type} [Field K] (N d : ℕ) :
    FiniteDimensional K (MvPolynomial.homogeneousSubmodule (Fin N) K d) := by
  classical
  -- Span by the finite set of degree-d monomials
  let S : Finset (Fin N →₀ ℕ) :=
    (Finset.univ.pi fun _ : Fin N => Finset.range (d + 1)).image
      (fun f => Finsupp.equivFunOnFinite.symm fun i => f i (Finset.mem_univ i))
  let T : Finset (MvPolynomial (Fin N) K) :=
    (S.filter (fun m => m.sum (fun _ k => k) = d)).image (fun m => MvPolynomial.monomial m (1 : K))
  have hle : MvPolynomial.homogeneousSubmodule (Fin N) K d ≤ Submodule.span K (T : Set _) := by
    intro p hp
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hdeg : m.sum (fun _ k => k) = d := by
      have := hp (MvPolynomial.mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply, Finsupp.sum] using this
    have hm_le : ∀ i : Fin N, m i < d + 1 := fun i => by
      have h1 : m i ≤ m.sum (fun _ k => k) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hm_S : m ∈ S := by
      rw [Finset.mem_image]
      refine ⟨fun i _ => m i, ?_, ?_⟩
      · rw [Finset.mem_pi]
        intro i _
        exact Finset.mem_range.mpr (hm_le i)
      · ext i; simp
    have hmon : MvPolynomial.monomial m (1 : K) ∈ (T : Set _) := by
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨m, Finset.mem_filter.mpr ⟨hm_S, hdeg⟩, rfl⟩
    have heq : MvPolynomial.monomial m (p.coeff m) =
        p.coeff m • MvPolynomial.monomial m (1 : K) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hmon)
  have hfd : FiniteDimensional K (Submodule.span K (T : Set (MvPolynomial (Fin N) K))) :=
    FiniteDimensional.span_of_finite K T.finite_toSet
  exact Submodule.finiteDimensional_of_le hle

private lemma finiteDimensional_quotGradedSubspace_piece {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) (V : QuotGradedSubspace U) (i : Fin e) :
    FiniteDimensional K (V.piece i) := by
  have hle : V.piece i ≤
      (MvPolynomial.homogeneousSubmodule (Fin N) K (i.val + 1)).map U.quotMap.toLinearMap := by
    intro r hr
    rcases V.isQuotForm i r hr with ⟨p, hp, rfl⟩
    exact ⟨p, hp, rfl⟩
  have : FiniteDimensional K (MvPolynomial.homogeneousSubmodule (Fin N) K (i.val + 1)) :=
    finiteDimensional_homogeneousSubmodule N (i.val + 1)
  have : FiniteDimensional K
      ((MvPolynomial.homogeneousSubmodule (Fin N) K (i.val + 1)).map U.quotMap.toLinearMap) :=
    Module.Finite.map _ _
  exact Submodule.finiteDimensional_of_le hle

/-- Every `V : QuotGradedSubspace U` has finite-dimensional graded pieces and admits a `BasisLift`
of size `∑ i, V.dimSeq i`. -/
theorem exists_basisLift {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) (V : QuotGradedSubspace U) :
    ∃ (m : ℕ) (b : BasisLift V m), m = vecNorm V.dimSeq := by
  classical
  have : ∀ i : Fin e, FiniteDimensional K (V.piece i) :=
    finiteDimensional_quotGradedSubspace_piece U V
  let bPiece : ∀ i : Fin e, Module.Basis (Fin (V.dimSeq i)) K (V.piece i) :=
    fun i => Module.finBasis K (V.piece i)
  let liftPoly : ∀ (i : Fin e), Fin (V.dimSeq i) → MvPolynomial (Fin N) K :=
    fun i k => (V.isQuotForm i (bPiece i k).val (bPiece i k).property).choose
  have hlift_hom : ∀ (i : Fin e) (k : Fin (V.dimSeq i)),
      (liftPoly i k).IsHomogeneous (i.val + 1) :=
    fun i k => (V.isQuotForm i (bPiece i k).val (bPiece i k).property).choose_spec.1
  have hlift_map : ∀ (i : Fin e) (k : Fin (V.dimSeq i)),
      U.quotMap (liftPoly i k) = (bPiece i k).val :=
    fun i k => (V.isQuotForm i (bPiece i k).val (bPiece i k).property).choose_spec.2
  let eqv : (Σ i : Fin e, Fin (V.dimSeq i)) ≃ Fin (vecNorm V.dimSeq) :=
    (Fintype.equivFin (Σ i : Fin e, Fin (V.dimSeq i))).trans
      (finCongr (by simp [vecNorm, Fintype.card_sigma]))
  refine ⟨vecNorm V.dimSeq, {
    poly := fun j => liftPoly (eqv.symm j).1 (eqv.symm j).2
    deg := fun j => (eqv.symm j).1
    isHomogeneous := fun j => hlift_hom (eqv.symm j).1 (eqv.symm j).2
    mem_piece := fun j => by
      rw [hlift_map]
      exact (bPiece (eqv.symm j).1 (eqv.symm j).2).property
    linIndep := by
      rw [Fintype.linearIndependent_iff]
      intro g hg j
      have h0 : quotHomogComp U ((eqv.symm j).1.val + 1)
          (∑ l : Fin (vecNorm V.dimSeq), g l • U.quotMap (liftPoly (eqv.symm l).1 (eqv.symm l).2)) = 0 := by
        rw [hg, map_zero]
      rw [map_sum] at h0
      have hterm : ∀ l : Fin (vecNorm V.dimSeq),
          quotHomogComp U ((eqv.symm j).1.val + 1)
            (g l • U.quotMap (liftPoly (eqv.symm l).1 (eqv.symm l).2)) =
          if (eqv.symm l).1 = (eqv.symm j).1 then
            g l • U.quotMap (liftPoly (eqv.symm l).1 (eqv.symm l).2)
          else 0 := by
        intro l
        rw [map_smul, quotHomogComp_of_isQuotForm U
          ⟨liftPoly (eqv.symm l).1 (eqv.symm l).2, hlift_hom _ _, rfl⟩]
        by_cases heq : (eqv.symm l).1 = (eqv.symm j).1
        · simp [heq]
        · have hne : (eqv.symm l).1.val ≠ (eqv.symm j).1.val := fun h => heq (Fin.ext h)
          simp [heq, hne]
      simp_rw [hterm] at h0
      -- Reindex sum over `Fin (V.dimSeq i₀)` where `i₀ = (eqv.symm j).1`
      let i₀ := (eqv.symm j).1
      have hsum_eq : ∑ l : Fin (vecNorm V.dimSeq),
          (if (eqv.symm l).1 = i₀ then g l • U.quotMap (liftPoly (eqv.symm l).1 (eqv.symm l).2) else 0) =
          ∑ k : Fin (V.dimSeq i₀), g (eqv ⟨i₀, k⟩) • (bPiece i₀ k).val := by
        rw [← Equiv.sum_comp eqv]
        rw [Fintype.sum_sigma]
        rw [Finset.sum_eq_single i₀]
        · refine Finset.sum_congr rfl fun k _ => ?_
          have hpair : eqv.symm (eqv ⟨i₀, k⟩) = ⟨i₀, k⟩ := eqv.symm_apply_apply ⟨i₀, k⟩
          rw [hpair]
          simp [hlift_map]
        · intro i _ hi
          exact Finset.sum_eq_zero fun k _ => by simp only [Equiv.symm_apply_apply, hi, ↓reduceIte]
        · intro hnot
          exact absurd (Finset.mem_univ i₀) hnot
      rw [hsum_eq] at h0
      have hsub : (∑ k : Fin (V.dimSeq i₀), g (eqv ⟨i₀, k⟩) • bPiece i₀ k) = (0 : V.piece i₀) := by
        apply Subtype.ext
        simpa using h0
      have hli := (Fintype.linearIndependent_iff.mp (bPiece i₀).linearIndependent)
        (fun k => g (eqv ⟨i₀, k⟩)) hsub (eqv.symm j).2
      simpa [i₀] using hli
    span_eq := by
      apply le_antisymm
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨j, rfl⟩
        change U.quotMap (liftPoly (eqv.symm j).1 (eqv.symm j).2) ∈ V.toSubmodule
        rw [hlift_map]
        exact Submodule.mem_iSup_of_mem (eqv.symm j).1 (bPiece _ _).property
      · refine iSup_le fun i x hx => ?_
        have hmem : (⟨x, hx⟩ : V.piece i) ∈ Submodule.span K (Set.range (bPiece i)) := by
          rw [(bPiece i).span_eq]
          trivial
        have hmap := Submodule.apply_mem_span_image_of_mem_span (V.piece i).subtype hmem
        refine Submodule.span_mono ?_ hmap
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        refine ⟨eqv ⟨i, k⟩, ?_⟩
        change U.quotMap (liftPoly (eqv.symm (eqv ⟨i, k⟩)).1 (eqv.symm (eqv ⟨i, k⟩)).2) = (bPiece i k).val
        rw [Equiv.symm_apply_apply, hlift_map]
  }, rfl⟩

/-! ## 2. Prime Extension, Ideal Contraction, and Factorial Closure (`Lemmas 2.3 & 2.6`) -/

private lemma finiteDimensional_gradedSubspace_piece {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) (i : Fin e) :
    FiniteDimensional K (U.piece i) := by
  have hle : U.piece i ≤ MvPolynomial.homogeneousSubmodule (Fin N) K (i.val + 1) :=
    fun p hp => U.isHomogeneous i p hp
  have : FiniteDimensional K (MvPolynomial.homogeneousSubmodule (Fin N) K (i.val + 1)) :=
    finiteDimensional_homogeneousSubmodule N (i.val + 1)
  exact Submodule.finiteDimensional_of_le hle

private lemma exists_gradedSubspace_basis {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) :
    ∃ (nU : ℕ) (u : Fin nU → MvPolynomial (Fin N) K) (degu : Fin nU → Fin e),
      nU = vecNorm U.dimSeq ∧
      (∀ a, u a ∈ U.piece (degu a)) ∧
      LinearIndependent K u ∧
      Submodule.span K (Set.range u) = U.toSubmodule := by
  classical
  have : ∀ i : Fin e, FiniteDimensional K (U.piece i) :=
    finiteDimensional_gradedSubspace_piece U
  let bPiece : ∀ i : Fin e, Module.Basis (Fin (U.dimSeq i)) K (U.piece i) :=
    fun i => Module.finBasis K (U.piece i)
  let eqv : (Σ i : Fin e, Fin (U.dimSeq i)) ≃ Fin (vecNorm U.dimSeq) :=
    (Fintype.equivFin (Σ i : Fin e, Fin (U.dimSeq i))).trans
      (finCongr (by simp [vecNorm, Fintype.card_sigma]))
  refine ⟨vecNorm U.dimSeq,
    fun a => (bPiece (eqv.symm a).1 (eqv.symm a).2).val,
    fun a => (eqv.symm a).1,
    rfl,
    fun a => (bPiece (eqv.symm a).1 (eqv.symm a).2).property, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg a
    have h0 : MvPolynomial.homogeneousComponent ((eqv.symm a).1.val + 1)
        (∑ l : Fin (vecNorm U.dimSeq), g l • (bPiece (eqv.symm l).1 (eqv.symm l).2).val) = 0 := by
      rw [hg, map_zero]
    rw [map_sum] at h0
    set i₀ := (eqv.symm a).1
    have hterm : ∀ l : Fin (vecNorm U.dimSeq),
        MvPolynomial.homogeneousComponent (i₀.val + 1)
          (g l • (bPiece (eqv.symm l).1 (eqv.symm l).2).val) =
        if (eqv.symm l).1 = i₀ then g l • (bPiece (eqv.symm l).1 (eqv.symm l).2).val else 0 := by
      intro l
      rw [map_smul]
      have hhom := U.isHomogeneous (eqv.symm l).1 _ (bPiece (eqv.symm l).1 (eqv.symm l).2).property
      rw [MvPolynomial.homogeneousComponent_of_mem hhom]
      by_cases heq : (eqv.symm l).1 = i₀
      · simp only [heq, ↓reduceIte]
      · have hne : i₀.val + 1 ≠ (eqv.symm l).1.val + 1 := fun h => heq (Fin.ext (by omega))
        rw [ite_eq_right (fun h => absurd h hne), ite_eq_right (fun h => absurd h heq), smul_zero]
    simp_rw [hterm] at h0
    have hsum_eq : ∑ l : Fin (vecNorm U.dimSeq),
        (if (eqv.symm l).1 = i₀ then g l • (bPiece (eqv.symm l).1 (eqv.symm l).2).val else 0) =
        ∑ k : Fin (U.dimSeq i₀), g (eqv ⟨i₀, k⟩) • (bPiece i₀ k).val := by
      rw [← Equiv.sum_comp eqv, Fintype.sum_sigma, Finset.sum_eq_single i₀]
      · refine Finset.sum_congr rfl fun k _ => ?_
        have hpair : eqv.symm (eqv ⟨i₀, k⟩) = ⟨i₀, k⟩ := eqv.symm_apply_apply ⟨i₀, k⟩
        rw [hpair]
        simp
      · intro i _ hi
        exact Finset.sum_eq_zero fun k _ => by simp only [Equiv.symm_apply_apply, hi, ↓reduceIte]
      · intro hnot
        exact absurd (Finset.mem_univ i₀) hnot
    rw [hsum_eq] at h0
    have hsub : (∑ k : Fin (U.dimSeq i₀), g (eqv ⟨i₀, k⟩) • bPiece i₀ k) = (0 : U.piece i₀) := by
      apply Subtype.ext
      simpa using h0
    have hli := (Fintype.linearIndependent_iff.mp (bPiece i₀).linearIndependent)
      (fun k => g (eqv ⟨i₀, k⟩)) hsub (eqv.symm a).2
    simpa [i₀] using hli
  · apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, rfl⟩
      exact Submodule.mem_iSup_of_mem (eqv.symm a).1 (bPiece _ _).property
    · refine iSup_le fun i x hx => ?_
      have hmem : (⟨x, hx⟩ : U.piece i) ∈ Submodule.span K (Set.range (bPiece i)) := by
        rw [(bPiece i).span_eq]
        trivial
      have hmap := Submodule.apply_mem_span_image_of_mem_span (U.piece i).subtype hmem
      refine Submodule.span_mono ?_ hmap
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      refine ⟨eqv ⟨i, k⟩, ?_⟩
      change (bPiece (eqv.symm (eqv ⟨i, k⟩)).1 (eqv.symm (eqv ⟨i, k⟩)).2).val = (bPiece i k).val
      rw [Equiv.symm_apply_apply]

private lemma gradedSubspace_isStrong_of_le {K : Type} [Field K] {N e : ℕ}
    {U W : GradedSubspace K N e} {B : StrengthFn e}
    (hAsc : IsAscending B) (hle : U.Le W) (hW : W.IsStrong B) : U.IsStrong B := by
  intro i
  have : ∀ j, FiniteDimensional K (W.piece j) := finiteDimensional_gradedSubspace_piece W
  have hdim : ∀ j, U.dimSeq j ≤ W.dimSeq j := fun j => Submodule.finrank_mono (hle j)
  have hBi : B U.dimSeq i ≤ B W.dimSeq i := hAsc U.dimSeq W.dimSeq hdim i
  have hWi := isStrongSubspace_mono hBi (hW i)
  exact ⟨fun F hF => U.isHomogeneous i F hF, fun F hF hne => hWi.2 F (hle i hF) hne⟩

private lemma algebra_adjoin_span_eq {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (s : Set R) : Algebra.adjoin K (Submodule.span K s : Set R) = Algebra.adjoin K s := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    intro x hx
    change x ∈ (Algebra.adjoin K s).toSubmodule
    have hle : Submodule.span K s ≤ (Algebra.adjoin K s).toSubmodule :=
      Submodule.span_le.mpr Algebra.subset_adjoin
    exact hle hx
  · exact Algebra.adjoin_mono Submodule.subset_span

private lemma strong_lift_properties {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e m : ℕ} (hN : 1 ≤ N)
    {B : StrengthFn e} (hB : IsAHSufficient e B)
    (U L : GradedSubspace K N e)
    (f : Fin m → MvPolynomial (Fin N) K) (degf : Fin m → Fin e)
    (hf_mem : ∀ j, f j ∈ L.piece (degf j))
    (hf_span : Submodule.span K (Set.range f) = L.toSubmodule)
    (hf_li : LinearIndependent K f)
    (hDisj : U.toSubmodule ⊓ L.toSubmodule = ⊥)
    (hStrong : (U.sup L).IsStrong B) :
    let A : Subalgebra K U.quotRing := Algebra.adjoin K (Set.range (fun j => U.quotMap (f j)))
    AlgebraicIndependent K (fun j => U.quotMap (f j)) ∧
    (∀ p : Ideal A, p.IsPrime →
      (p.map A.val).IsPrime ∧ (p.map A.val).comap A.val = p) ∧
    (∀ I : Ideal A, (I.map A.val).comap A.val = I) ∧
    (∀ F P Q : U.quotRing, F ∈ A → F ≠ 0 → F = P * Q → P ∈ A ∧ Q ∈ A) := by
  classical
  let W := U.sup L
  have hU_strong : U.IsStrong B :=
    gradedSubspace_isStrong_of_le hB.1 (fun i => le_sup_left) hStrong
  obtain ⟨_, hU_dom, hU_ufd, _, _⟩ := hB.2 K N hN U hU_strong
  obtain ⟨hW_algIndep, _, _, hW_prime, hW_contr⟩ := hB.2 K N hN W hStrong
  -- Get a homogeneous basis `u` of `U`
  rcases exists_gradedSubspace_basis U with ⟨nU, u, degu, _, hu_mem, hu_li, hu_span⟩
  -- Combined family `g : Fin (nU + m) → S`
  let eqv := finSumFinEquiv (m := nU) (n := m)
  let g_sum : Fin nU ⊕ Fin m → MvPolynomial (Fin N) K := Sum.elim u f
  let deg_sum : Fin nU ⊕ Fin m → Fin e := Sum.elim degu degf
  have hg_mem : ∀ s, g_sum s ∈ W.piece (deg_sum s) := by
    rintro (a | j)
    · exact Submodule.mem_sup_left (hu_mem a)
    · exact Submodule.mem_sup_right (hf_mem j)
  have hg_li : LinearIndependent K g_sum := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.sum_sum_type] at hc
    simp only [g_sum, Sum.elim_inl, Sum.elim_inr] at hc
    have hsumU : ∑ a : Fin nU, c (Sum.inl a) • u a ∈ U.toSubmodule :=
      Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (degu a) (hu_mem a))
    have hsumL : ∑ j : Fin m, c (Sum.inr j) • f j ∈ L.toSubmodule :=
      Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (degf j) (hf_mem j))
    have heq_neg : ∑ a : Fin nU, c (Sum.inl a) • u a = -(∑ j : Fin m, c (Sum.inr j) • f j) :=
      eq_neg_of_add_eq_zero_left hc
    have hmem_bot : ∑ a : Fin nU, c (Sum.inl a) • u a ∈ U.toSubmodule ⊓ L.toSubmodule :=
      ⟨hsumU, heq_neg ▸ Submodule.neg_mem _ hsumL⟩
    rw [hDisj, Submodule.mem_bot] at hmem_bot
    have hsumL0 : ∑ j : Fin m, c (Sum.inr j) • f j = 0 := by
      rw [hmem_bot, zero_add] at hc
      exact hc
    rintro (a | j)
    · exact Fintype.linearIndependent_iff.mp hu_li _ hmem_bot a
    · exact Fintype.linearIndependent_iff.mp hf_li _ hsumL0 j
  have hg_alg : AlgebraicIndependent K g_sum := by
    have h1 := hW_algIndep (nU + m) (g_sum ∘ eqv.symm) (deg_sum ∘ eqv.symm)
      (fun k => hg_mem (eqv.symm k)) (hg_li.comp eqv.symm eqv.symm.injective)
    have hcomp : (g_sum ∘ eqv.symm) ∘ eqv = g_sum := by ext s; simp
    simpa [hcomp] using h1.comp eqv eqv.injective
  have hW_sub_eq : W.subalgebra = Algebra.adjoin K (Set.range g_sum) := by
    have htoSub : W.toSubmodule = U.toSubmodule ⊔ L.toSubmodule := by
      simp only [GradedSubspace.toSubmodule, W, GradedSubspace.sup, iSup_sup_eq]
    rw [GradedSubspace.subalgebra, htoSub, ← hu_span, ← hf_span, ← Submodule.span_union,
      algebra_adjoin_span_eq]
    congr 1
    ext x
    simp [g_sum, Set.mem_range]
  -- Define `A` and the surjective restriction `π : W.subalgebra →ₐ[K] A`
  let A : Subalgebra K U.quotRing := Algebra.adjoin K (Set.range (fun j => U.quotMap (f j)))
  have hW_maps_to_A : ∀ x ∈ W.subalgebra, U.quotMap x ∈ A := by
    intro x hx
    rw [hW_sub_eq] at hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a | j, rfl⟩
      · change U.quotMap (u a) ∈ A
        have hu0 : U.quotMap (u a) = 0 := by
          rw [GradedSubspace.quotMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span (Submodule.mem_iSup_of_mem (degu a) (hu_mem a))
        rw [hu0]
        exact A.zero_mem
      · exact Algebra.subset_adjoin ⟨j, rfl⟩
    · intro r
      rw [AlgHom.commutes]
      exact A.algebraMap_mem r
    · intro x y _ _ hx hy
      rw [map_add]
      exact A.add_mem hx hy
    · intro x y _ _ hx hy
      rw [map_mul]
      exact A.mul_mem hx hy
  let π : W.subalgebra →ₐ[K] A :=
    (U.quotMap.comp W.subalgebra.val).codRestrict A (fun x => hW_maps_to_A x.val x.property)
  have hπ_surj : Function.Surjective π := by
    rintro ⟨y, hy⟩
    refine Algebra.adjoin_induction (p := fun y hy => ∃ x : W.subalgebra, π x = ⟨y, hy⟩)
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨j, rfl⟩
      have hfj : f j ∈ W.subalgebra := by
        rw [hW_sub_eq]
        exact Algebra.subset_adjoin ⟨Sum.inr j, rfl⟩
      exact ⟨⟨f j, hfj⟩, Subtype.ext rfl⟩
    · intro r
      exact ⟨algebraMap K W.subalgebra r, Subtype.ext (AlgHom.commutes U.quotMap r)⟩
    · rintro _ _ _ _ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
      exact ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂]; rfl⟩
    · rintro _ _ _ _ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
      exact ⟨x₁ * x₂, by rw [map_mul, hx₁, hx₂]; rfl⟩
  -- Ideal `J_U` in `W.subalgebra` generated by `u` extends to `U.ideal`
  let u_sub : Fin nU → W.subalgebra := fun a =>
    ⟨u a, by rw [hW_sub_eq]; exact Algebra.subset_adjoin ⟨Sum.inl a, rfl⟩⟩
  let J_U : Ideal W.subalgebra := Ideal.span (Set.range u_sub)
  have hJU_map : J_U.map W.subalgebra.val = U.ideal := by
    rw [Ideal.map_span]
    have hrange : W.subalgebra.val '' Set.range u_sub = Set.range u := by
      ext x; simp [u_sub]
    rw [hrange, GradedSubspace.ideal, ← hu_span]
    apply le_antisymm
    · exact Ideal.span_mono Submodule.subset_span
    · rw [Ideal.span_le]
      intro x hx
      refine Submodule.span_induction (p := fun y _ => y ∈ Ideal.span (Set.range u))
        (fun y hy => Ideal.subset_span hy) (Ideal.zero_mem _)
        (fun _ _ _ _ ha hb => Ideal.add_mem _ ha hb)
        (fun c y _ hy => by
          rw [MvPolynomial.smul_eq_C_mul]
          exact Ideal.mul_mem_left _ _ hy) hx
  have hker_π : RingHom.ker π.toRingHom = J_U := by
    have h1 : RingHom.ker π.toRingHom = U.ideal.comap W.subalgebra.val := by
      ext x
      change π x = 0 ↔ x.val ∈ U.ideal
      rw [Subtype.ext_iff]
      change U.quotMap x.val = 0 ↔ x.val ∈ U.ideal
      rw [GradedSubspace.quotMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    rw [h1, ← hJU_map, hW_contr J_U]
  -- Build `e_W : MvPolynomial (Fin nU ⊕ Fin m) K ≃ₐ[K] W.subalgebra`
  let g_sub : Fin nU ⊕ Fin m → W.subalgebra := fun s =>
    ⟨g_sum s, by rw [hW_sub_eq]; exact Algebra.subset_adjoin ⟨s, rfl⟩⟩
  let φ_W : MvPolynomial (Fin nU ⊕ Fin m) K →ₐ[K] W.subalgebra := MvPolynomial.aeval g_sub
  have hφW_val : W.subalgebra.val.comp φ_W = MvPolynomial.aeval g_sum := by
    apply MvPolynomial.algHom_ext
    intro s
    simp [φ_W, g_sub]
  have hφW_inj : Function.Injective φ_W := by
    intro p₁ p₂ hp
    have h1 : MvPolynomial.aeval g_sum p₁ = MvPolynomial.aeval g_sum p₂ := by
      have := congrArg W.subalgebra.val hp
      simpa [← AlgHom.comp_apply, hφW_val] using this
    exact (algebraicIndependent_iff_injective_aeval.mp hg_alg) h1
  have hφW_surj : Function.Surjective φ_W := by
    rintro ⟨y, hy⟩
    have hy' : y ∈ Algebra.adjoin K (Set.range g_sum) := hW_sub_eq ▸ hy
    suffices ∃ p : MvPolynomial (Fin nU ⊕ Fin m) K, (φ_W p).val = y by
      rcases this with ⟨p, hp⟩
      exact ⟨p, Subtype.ext hp⟩
    refine Algebra.adjoin_induction
      (p := fun y _ => ∃ p : MvPolynomial (Fin nU ⊕ Fin m) K, (φ_W p).val = y)
      ?_ ?_ ?_ ?_ hy'
    · rintro _ ⟨s, rfl⟩
      exact ⟨MvPolynomial.X s, by simp [φ_W, g_sub]⟩
    · intro r
      exact ⟨MvPolynomial.C r, by simp [φ_W]⟩
    · rintro _ _ _ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
      exact ⟨p₁ + p₂, by simp [map_add, hp₁, hp₂]⟩
    · rintro _ _ _ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
      exact ⟨p₁ * p₂, by simp [map_mul, hp₁, hp₂]⟩
  let e_W : MvPolynomial (Fin nU ⊕ Fin m) K ≃ₐ[K] W.subalgebra :=
    AlgEquiv.ofBijective φ_W ⟨hφW_inj, hφW_surj⟩
  -- (1) Algebraic independence of `U.quotMap ∘ f`
  have h_algIndep : AlgebraicIndependent K (fun j => U.quotMap (f j)) := by
    rw [algebraicIndependent_iff]
    intro P hP
    let Q : MvPolynomial (Fin nU ⊕ Fin m) K := MvPolynomial.rename Sum.inr P
    have hπQ : π (e_W Q) = 0 := by
      apply Subtype.ext
      change U.quotMap (W.subalgebra.val (φ_W Q)) = 0
      have hW_eq : W.subalgebra.val (φ_W Q) = MvPolynomial.aeval g_sum Q :=
        AlgHom.congr_fun hφW_val Q
      rw [hW_eq]
      have hQ_eval : MvPolynomial.aeval g_sum Q = MvPolynomial.aeval f P := by
        have hcomp : (MvPolynomial.aeval g_sum).comp (MvPolynomial.rename (R := K) Sum.inr) =
            MvPolynomial.aeval f := by
          apply MvPolynomial.algHom_ext; intro j; simp [g_sum]
        exact AlgHom.congr_fun hcomp P
      rw [hQ_eval]
      have hcomp : U.quotMap.comp (MvPolynomial.aeval f) =
          MvPolynomial.aeval (fun j => U.quotMap (f j)) := by
        apply MvPolynomial.algHom_ext; intro j; simp
      rw [← AlgHom.comp_apply, hcomp, hP]
    have hQ_in_JU : e_W Q ∈ J_U := by
      rw [← hker_π]
      exact hπQ
    have hJU_eq : J_U = (Ideal.span (Set.range (fun a : Fin nU =>
        (MvPolynomial.X (Sum.inl a) : MvPolynomial (Fin nU ⊕ Fin m) K)))).map
          e_W.toAlgHom.toRingHom := by
      dsimp only [J_U]
      rw [Ideal.map_span]
      congr 1
      ext x
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
      constructor
      · rintro ⟨a, rfl⟩
        refine ⟨a, Subtype.ext ?_⟩
        change (φ_W (MvPolynomial.X (Sum.inl a))).val = u a
        simp [φ_W, g_sub, g_sum]
      · rintro ⟨a, rfl⟩
        refine ⟨a, Subtype.ext ?_⟩
        change u a = (φ_W (MvPolynomial.X (Sum.inl a))).val
        simp [φ_W, g_sub, g_sum]
    rw [hJU_eq] at hQ_in_JU
    have hQ_in_I : Q ∈ Ideal.span (Set.range (fun a : Fin nU =>
        (MvPolynomial.X (Sum.inl a) : MvPolynomial (Fin nU ⊕ Fin m) K))) := by
      have hcomap : Ideal.comap e_W.toAlgHom.toRingHom
          ((Ideal.span (Set.range (fun a : Fin nU =>
            (MvPolynomial.X (Sum.inl a) : MvPolynomial (Fin nU ⊕ Fin m) K)))).map
              e_W.toAlgHom.toRingHom) =
          Ideal.span (Set.range (fun a : Fin nU =>
            (MvPolynomial.X (Sum.inl a) : MvPolynomial (Fin nU ⊕ Fin m) K))) :=
        Ideal.comap_map_of_bijective e_W.toAlgHom.toRingHom e_W.bijective
      rw [← hcomap]
      exact hQ_in_JU
    let killU : MvPolynomial (Fin nU ⊕ Fin m) K →ₐ[K] MvPolynomial (Fin m) K :=
      MvPolynomial.aeval (Sum.elim (fun _ => (0 : MvPolynomial (Fin m) K)) MvPolynomial.X)
    have hkill_Q : killU Q = P := by
      have hcomp : killU.comp (MvPolynomial.rename (R := K) Sum.inr) = AlgHom.id K _ := by
        apply MvPolynomial.algHom_ext; intro j; simp [killU]
      exact AlgHom.congr_fun hcomp P
    have hkill_I : ∀ p ∈ Ideal.span (Set.range (fun a : Fin nU =>
        (MvPolynomial.X (Sum.inl a) : MvPolynomial (Fin nU ⊕ Fin m) K))), killU p = 0 := by
      intro p hp
      refine Submodule.span_induction (p := fun p _ => killU p = 0) ?_ (map_zero _)
        (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun r x _ hx => by rw [smul_eq_mul, map_mul, hx, mul_zero]) hp
      rintro _ ⟨a, rfl⟩
      simp [killU]
    rw [← hkill_Q]
    exact hkill_I Q hQ_in_I
  -- Helper: for any `I : Ideal A`, `(I.comap π).map W.val` contains `U.ideal` and maps to `I.map A.val`
  have h_lift_ideal : ∀ I : Ideal A,
      let I_tilde := I.comap π.toRingHom
      U.ideal ≤ I_tilde.map W.subalgebra.val ∧
      (I_tilde.map W.subalgebra.val).map U.quotMap.toRingHom = I.map A.val := by
    intro I
    dsimp only
    constructor
    · calc U.ideal = J_U.map W.subalgebra.val := hJU_map.symm
        _ ≤ (I.comap π.toRingHom).map W.subalgebra.val := by
          refine Ideal.map_mono ?_
          rw [← hker_π]
          intro x hx
          change π x ∈ I
          have h0 : π x = 0 := RingHom.mem_ker.mp hx
          rw [h0]
          exact I.zero_mem
    · have hcomm : U.quotMap.toRingHom.comp W.subalgebra.val.toRingHom =
          A.val.toRingHom.comp π.toRingHom := by
        ext x; rfl
      change ((I.comap π.toRingHom).map W.subalgebra.val.toRingHom).map U.quotMap.toRingHom = _
      rw [Ideal.map_map, hcomm, ← Ideal.map_map, Ideal.map_comap_of_surjective π.toRingHom hπ_surj]
      rfl
  -- (2) Prime extension & contraction
  have h_contr : ∀ I : Ideal A, (I.map A.val).comap A.val = I := by
    intro I
    rcases h_lift_ideal I with ⟨hU_le, hmap_eq⟩
    apply le_antisymm
    · intro x hx
      rcases hπ_surj x with ⟨y, rfl⟩
      change π y ∈ I
      have hy_img : U.quotMap y.val ∈ ((I.comap π.toRingHom).map W.subalgebra.val).map
          U.quotMap.toRingHom := by
        rw [hmap_eq]
        exact hx
      have hkerU : Ideal.comap U.quotMap.toRingHom ⊥ ≤
          (I.comap π.toRingHom).map W.subalgebra.val := by
        intro z hz
        apply hU_le
        change U.quotMap z = 0 at hz
        rwa [GradedSubspace.quotMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hz
      have hy_mem : y.val ∈ (I.comap π.toRingHom).map W.subalgebra.val := by
        have hcom := Ideal.comap_map_of_surjective U.quotMap.toRingHom Ideal.Quotient.mk_surjective
          ((I.comap π.toRingHom).map W.subalgebra.val)
        have hsup : ((I.comap π.toRingHom).map W.subalgebra.val) ⊔
            Ideal.comap U.quotMap.toRingHom ⊥ =
            (I.comap π.toRingHom).map W.subalgebra.val := sup_of_le_left hkerU
        rw [hsup] at hcom
        rw [← hcom]
        exact hy_img
      have hy_tilde : y ∈ ((I.comap π.toRingHom).map W.subalgebra.val).comap W.subalgebra.val :=
        hy_mem
      rw [hW_contr] at hy_tilde
      exact hy_tilde
    · exact Ideal.le_comap_map
  have h_prime : ∀ p : Ideal A, p.IsPrime →
      (p.map A.val).IsPrime ∧ (p.map A.val).comap A.val = p := by
    intro p hp
    refine ⟨?_, h_contr p⟩
    rcases h_lift_ideal p with ⟨hU_le, hmap_eq⟩
    have hp_tilde : (p.comap π.toRingHom).IsPrime := Ideal.IsPrime.comap π.toRingHom
    have hp_S : ((p.comap π.toRingHom).map W.subalgebra.val).IsPrime :=
      (hW_prime _ hp_tilde).1
    rw [← hmap_eq]
    have hkerU : RingHom.ker U.quotMap.toRingHom ≤
        (p.comap π.toRingHom).map W.subalgebra.val := by
      intro z hz
      apply hU_le
      change U.quotMap z = 0 at hz
      rwa [GradedSubspace.quotMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hz
    exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hkerU
  -- (3) Factorial closure of `A` in `U.quotRing`
  have h_fact : ∀ F P Q : U.quotRing, F ∈ A → F ≠ 0 → F = P * Q → P ∈ A ∧ Q ∈ A := by
    let f_sub : Fin m → A := fun j => ⟨U.quotMap (f j), Algebra.subset_adjoin ⟨j, rfl⟩⟩
    let φ_A : MvPolynomial (Fin m) K →ₐ[K] A := MvPolynomial.aeval f_sub
    have hφA_val : A.val.comp φ_A = MvPolynomial.aeval (fun j => U.quotMap (f j)) := by
      apply MvPolynomial.algHom_ext; intro j; simp [φ_A, f_sub]
    have hφA_inj : Function.Injective φ_A := by
      intro p₁ p₂ hp
      have h1 : MvPolynomial.aeval (fun j => U.quotMap (f j)) p₁ =
          MvPolynomial.aeval (fun j => U.quotMap (f j)) p₂ := by
        have := congrArg A.val hp
        simpa [← AlgHom.comp_apply, hφA_val] using this
      exact (algebraicIndependent_iff_injective_aeval.mp h_algIndep) h1
    have hφA_surj : Function.Surjective φ_A := by
      rintro ⟨y, hy⟩
      suffices ∃ p : MvPolynomial (Fin m) K, (φ_A p).val = y by
        rcases this with ⟨p, hp⟩
        exact ⟨p, Subtype.ext hp⟩
      refine Algebra.adjoin_induction
        (p := fun y _ => ∃ p : MvPolynomial (Fin m) K, (φ_A p).val = y)
        ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨j, rfl⟩
        exact ⟨MvPolynomial.X j, by simp [φ_A, f_sub]⟩
      · intro r
        exact ⟨MvPolynomial.C r, by simp [φ_A]⟩
      · rintro _ _ _ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
        exact ⟨p₁ + p₂, by simp [map_add, hp₁, hp₂]⟩
      · rintro _ _ _ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
        exact ⟨p₁ * p₂, by simp [map_mul, hp₁, hp₂]⟩
    let e_A : MvPolynomial (Fin m) K ≃ₐ[K] A := AlgEquiv.ofBijective φ_A ⟨hφA_inj, hφA_surj⟩
    have h_ind : ∀ p_poly : MvPolynomial (Fin m) K, p_poly ≠ 0 →
        ∀ P Q : U.quotRing, (e_A p_poly).val = P * Q → P ∈ A ∧ Q ∈ A := by
      intro p_poly
      refine UniqueFactorizationMonoid.induction_on_prime p_poly
        (fun h => absurd rfl h) ?_ ?_
      · intro u hu _ P Q hPQ
        have hu_R : IsUnit (e_A u).val := (hu.map e_A.toRingHom).map A.val.toRingHom
        have hP_unit : IsUnit P := isUnit_of_mul_isUnit_left (hPQ ▸ hu_R)
        have hQ_unit : IsUnit Q := isUnit_of_mul_isUnit_right (hPQ ▸ hu_R)
        rcases (isUnit_quotRing_iff U P).mp hP_unit with ⟨cP, _, rfl⟩
        rcases (isUnit_quotRing_iff U Q).mp hQ_unit with ⟨cQ, _, rfl⟩
        exact ⟨A.algebraMap_mem cP, A.algebraMap_mem cQ⟩
      · intro a b ha0 hb ih _ P Q hPQ
        have hb_A : Prime (e_A b) := (MulEquiv.prime_iff e_A.toMulEquiv).mpr hb
        have hb_ideal : (Ideal.span ({e_A b} : Set A)).IsPrime :=
          (Ideal.span_singleton_prime hb_A.ne_zero).mpr hb_A
        have hb_ext : ((Ideal.span ({e_A b} : Set A)).map A.val).IsPrime :=
          (h_prime _ hb_ideal).1
        rw [Ideal.map_span, Set.image_singleton] at hb_ext
        have hb_R_ne : (e_A b).val ≠ 0 := fun h => hb_A.ne_zero (Subtype.ext h)
        have hb_R : Prime (e_A b).val := (Ideal.span_singleton_prime hb_R_ne).mp hb_ext
        have hprod : (e_A b).val * (e_A a).val = P * Q := by
          simpa [map_mul] using hPQ
        have hdvd : (e_A b).val ∣ P * Q := ⟨(e_A a).val, hprod.symm⟩
        rcases hb_R.dvd_or_dvd hdvd with ⟨P', hP'⟩ | ⟨Q', hQ'⟩
        · have hcancel : (e_A a).val = P' * Q := by
            apply mul_left_cancel₀ hb_R_ne
            calc (e_A b).val * (e_A a).val = P * Q := hprod
              _ = (e_A b).val * (P' * Q) := by rw [hP', mul_assoc]
          rcases ih ha0 P' Q hcancel with ⟨hP'A, hQA⟩
          exact ⟨hP' ▸ A.mul_mem (e_A b).property hP'A, hQA⟩
        · have hcancel : (e_A a).val = P * Q' := by
            apply mul_left_cancel₀ hb_R_ne
            calc (e_A b).val * (e_A a).val = P * Q := hprod
              _ = (e_A b).val * (P * Q') := by rw [hQ', mul_left_comm]
          rcases ih ha0 P Q' hcancel with ⟨hPA, hQ'A⟩
          exact ⟨hPA, hQ' ▸ A.mul_mem (e_A b).property hQ'A⟩
    intro F P Q hFA hF0 hPQ
    let p_poly := e_A.symm ⟨F, hFA⟩
    have hp0 : p_poly ≠ 0 := by
      intro h0
      apply hF0
      have : (⟨F, hFA⟩ : A) = 0 := by
        simpa [p_poly] using congrArg e_A h0
      exact congrArg Subtype.val this
    have hp_val : (e_A p_poly).val = P * Q := by
      simpa [p_poly] using hPQ
    exact h_ind p_poly hp0 P Q hp_val
  exact ⟨h_algIndep, h_prime, h_contr, h_fact⟩

/-- **Lemma 2.3(1) & Lemma 2.6**: For `B`-lifted-strong `V ⊆ R = S / ⟨U⟩` (`B` AH-sufficient),
homogeneous basis elements of `V` are `K`-algebraically independent in `R`, prime ideals of
`K[V]` extend to prime ideals of `R` and contract back, every ideal of `K[V]` contracts back,
and `K[V]` is factorially closed in `R`. -/
theorem prime_extension_and_factorial_closure {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e m : ℕ} (hN : 1 ≤ N) (he : 1 ≤ e)
    {B : StrengthFn e} (hB : IsAHSufficient e B)
    {U : GradedSubspace K N e} {V : QuotGradedSubspace U} (b : BasisLift V m)
    (hV : V.IsLiftedStrong B) :
    AlgebraicIndependent K (fun j => U.quotMap (b.poly j)) ∧
    (∀ p : Ideal V.subalgebra, p.IsPrime →
      (p.map V.subalgebra.val).IsPrime ∧ (p.map V.subalgebra.val).comap V.subalgebra.val = p) ∧
    (∀ I : Ideal V.subalgebra, (I.map V.subalgebra.val).comap V.subalgebra.val = I) ∧
    (∀ F P Q : U.quotRing, F ∈ V.subalgebra → F ≠ 0 → F = P * Q →
      (∃ dF, IsQuotForm U dF F) → P ∈ V.subalgebra ∧ Q ∈ V.subalgebra) := by
  classical
  let L : GradedSubspace K N e := {
    piece := fun i => Submodule.span K { F | ∃ j : Fin m, b.deg j = i ∧ F = b.poly j }
    isHomogeneous := fun i F hF => by
      have hle : Submodule.span K { G | ∃ j : Fin m, b.deg j = i ∧ G = b.poly j } ≤
          MvPolynomial.homogeneousSubmodule (Fin N) K (i.val + 1) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨j, hj, rfl⟩
        exact hj ▸ b.isHomogeneous j
      exact hle hF
  }
  have hL_span : Submodule.span K (Set.range b.poly) = L.toSubmodule := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      exact Submodule.mem_iSup_of_mem (b.deg j) (Submodule.subset_span ⟨j, rfl, rfl⟩)
    · refine iSup_le fun i => Submodule.span_le.mpr ?_
      rintro _ ⟨j, _, rfl⟩
      exact Submodule.subset_span ⟨j, rfl⟩
  have hL_li : LinearIndependent K b.poly :=
    LinearIndependent.of_comp U.quotMap.toLinearMap b.linIndep
  have hL_inj : ∀ x ∈ L.toSubmodule, U.quotMap x = 0 → x = 0 := by
    intro x hx h0
    rw [← hL_span, Finsupp.mem_span_range_iff_exists_finsupp] at hx
    rcases hx with ⟨c, rfl⟩
    have hc0 : c.sum (fun j r => r • U.quotMap (b.poly j)) = 0 := by
      simpa [Finsupp.sum, map_sum, map_smul] using h0
    have hc : c = 0 := (linearIndependent_iff.mp b.linIndep) c hc0
    simp [hc]
  have hL_map : ∀ i, Submodule.map U.quotMap.toLinearMap (L.piece i) = V.piece i := by
    intro i
    apply le_antisymm
    · rintro _ ⟨p, hp, rfl⟩
      have hle : L.piece i ≤ Submodule.comap U.quotMap.toLinearMap (V.piece i) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨j, hj, rfl⟩
        exact hj ▸ b.mem_piece j
      exact hle hp
    · intro x hx
      have hxV : x ∈ V.toSubmodule := Submodule.mem_iSup_of_mem i hx
      rw [← b.span_eq, Finsupp.mem_span_range_iff_exists_finsupp] at hxV
      rcases hxV with ⟨c, rfl⟩
      have hcomp := (isQuotForm_iff_quotHomogComp U (i.val + 1) _).mp (V.isQuotForm i _ hx)
      rw [Finsupp.sum, map_sum] at hcomp
      let p : MvPolynomial (Fin N) K :=
        ∑ j ∈ c.support.filter (fun j => b.deg j = i), c j • b.poly j
      refine ⟨p, ?_, ?_⟩
      · refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span ⟨j, (Finset.mem_filter.mp hj).2, rfl⟩
      · change U.quotMap p = ∑ a ∈ c.support, c a • U.quotMap (b.poly a)
        rw [← hcomp]
        simp only [p, map_sum, map_smul]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [quotHomogComp_of_isQuotForm U ⟨b.poly j, b.isHomogeneous j, rfl⟩]
        by_cases hj : b.deg j = i
        · simp [hj]
        · have hne : (b.deg j).val ≠ i.val := fun h => hj (Fin.ext h)
          simp [hj, hne]
  have hL_dim : ∀ i, Module.finrank K (L.piece i) = Module.finrank K (V.piece i) := by
    intro i
    rw [← hL_map i]
    have hinj : Function.Injective (U.quotMap.toLinearMap.domRestrict (L.piece i)) := by
      intro x y hxy
      apply Subtype.ext
      have h0 : U.quotMap (x.val - y.val) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact hxy
      have hmem : x.val - y.val ∈ L.toSubmodule :=
        Submodule.mem_iSup_of_mem i (Submodule.sub_mem _ x.property y.property)
      exact sub_eq_zero.mp (hL_inj _ hmem h0)
    have hrange : LinearMap.range (U.quotMap.toLinearMap.domRestrict (L.piece i)) =
        Submodule.map U.quotMap.toLinearMap (L.piece i) := by
      ext r; simp [Submodule.mem_map]
    rw [← hrange]
    exact (LinearEquiv.ofInjective _ hinj).finrank_eq
  have hDisj : U.toSubmodule ⊓ L.toSubmodule = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxU, hxL⟩
    rw [Submodule.mem_bot]
    apply hL_inj x hxL
    rw [GradedSubspace.quotMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span hxU
  have hStrong : (U.sup L).IsStrong B := hV L hL_map hL_dim
  have hA_eq : Algebra.adjoin K (Set.range (fun j => U.quotMap (b.poly j))) = V.subalgebra := by
    rw [QuotGradedSubspace.subalgebra, ← b.span_eq, algebra_adjoin_span_eq]
  have hres := strong_lift_properties hN hB U L b.poly b.deg
    (fun j => Submodule.subset_span ⟨j, rfl, rfl⟩) hL_span hL_li hDisj hStrong
  rw [hA_eq] at hres
  exact ⟨hres.1, hres.2.1, hres.2.2.1, fun F P Q hF hF0 hPQ _ => hres.2.2.2 F P Q hF hF0 hPQ⟩

private lemma evalLastZero_isHomogeneous {K : Type} [Field K] {N d : ℕ}
    {p : MvPolynomial (Fin (N + 1)) K} (hp : p.IsHomogeneous d) :
    (MvPolynomial.aeval (Fin.lastCases (0 : MvPolynomial (Fin N) K) MvPolynomial.X) p).IsHomogeneous d := by
  classical
  let ev0 : MvPolynomial (Fin (N + 1)) K →ₐ[K] MvPolynomial (Fin N) K :=
    MvPolynomial.aeval (Fin.lastCases (0 : MvPolynomial (Fin N) K) MvPolynomial.X)
  change (ev0 p).IsHomogeneous d
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem (MvPolynomial.homogeneousSubmodule (Fin N) K d) fun m hm => ?_
  have hdeg : m.sum (fun _ k => k) = d := by
    have := hp (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  have hmon : ev0 (MvPolynomial.monomial m (p.coeff m)) =
      MvPolynomial.C (p.coeff m) * ∏ k : Fin (N + 1), (Fin.lastCases (0 : MvPolynomial (Fin N) K) MvPolynomial.X k) ^ (m k) := by
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_finsuppProd]
    congr 1
    rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => by simp)]
    refine Finset.prod_congr rfl fun k _ => by simp [ev0]
  rw [hmon]
  by_cases hlast : m (Fin.last N) = 0
  · have hprod : (∏ k : Fin (N + 1),
        (Fin.lastCases (0 : MvPolynomial (Fin N) K) MvPolynomial.X k) ^ (m k)) =
        ∏ k : Fin N, (MvPolynomial.X k : MvPolynomial (Fin N) K) ^ (m (Fin.castSucc k)) := by
      rw [Fin.prod_univ_castSucc, Fin.lastCases_last, hlast, pow_zero, mul_one]
      refine Finset.prod_congr rfl fun k _ => by simp
    rw [hprod]
    have hsum_cast : ∑ k : Fin N, m (Fin.castSucc k) = d := by
      rw [← hdeg, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_castSucc, hlast, add_zero]
    have hhom_prod : (∏ k : Fin N, (MvPolynomial.X k : MvPolynomial (Fin N) K) ^ (m (Fin.castSucc k))).IsHomogeneous d := by
      rw [← hsum_cast]
      exact MvPolynomial.IsHomogeneous.prod _ _ _ fun k _ => by
        simpa using (MvPolynomial.isHomogeneous_X K k).pow (m (Fin.castSucc k))
    simpa using (MvPolynomial.isHomogeneous_C (Fin N) (p.coeff m)).mul hhom_prod
  · have hzero : (∏ k : Fin (N + 1),
        (Fin.lastCases (motive := fun _ => MvPolynomial (Fin N) K) 0 MvPolynomial.X k) ^ (m k)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (Fin.last N)) ?_
      rw [Fin.lastCases_last, zero_pow hlast]
    rw [hzero, mul_zero]
    exact MvPolynomial.isHomogeneous_zero _ _ _

/-- **Lemma 2.3(2)**: For `W ⊆ V` with `V` `(strengthTrans B (degBasisVec e 1))`-lifted strong over
`U` (`B` AH-sufficient), `b` a `BasisLift` of `W`, and any `γ : Fin a → K`, in
`R''_γ = (gradedQuotSpace U b γ).quotRing`, the images of `z` and a complementary basis of `V`
are `K`-algebraically independent, and `K[z, v̄]` is factorially closed in `R''_γ`. -/
theorem factorial_closure_gradedQuot {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e a b_len : ℕ} (hN : 1 ≤ N) (he : 1 ≤ e)
    {B : StrengthFn e} (hB : IsAHSufficient e B)
    {U : GradedSubspace K N e} {W V : QuotGradedSubspace U}
    (bW : BasisLift W a) (hLe : W.Le V)
    (v : Fin b_len → U.quotRing) (degv : Fin b_len → Fin e)
    (hv_mem : ∀ j, v j ∈ V.piece (degv j))
    (hv_li : LinearIndependent K (Sum.elim (fun i => U.quotMap (bW.poly i)) v))
    (hv_span : Submodule.span K (Set.range (Sum.elim (fun i => U.quotMap (bW.poly i)) v)) =
      V.toSubmodule)
    (hV : V.IsLiftedStrong (strengthTrans B (degBasisVec e 1)))
    (γ : Fin a → K) :
    let φ := gradedQuotMap U bW γ
    let z := gradedQuotVar U bW γ
    let gens : Option (Fin b_len) → (gradedQuotSpace U bW γ).quotRing :=
      Option.elim' z (fun j => φ (v j))
    AlgebraicIndependent K gens ∧
    (∀ F P Q : (gradedQuotSpace U bW γ).quotRing,
      F ∈ Algebra.adjoin K (Set.range gens) → F ≠ 0 → F = P * Q →
      (∃ dF, IsQuotForm (gradedQuotSpace U bW γ) dF F) →
      P ∈ Algebra.adjoin K (Set.range gens) ∧ Q ∈ Algebra.adjoin K (Set.range gens)) := by
  classical
  -- Lift each `v j` to a homogeneous polynomial `lv j ∈ S`
  let lv : Fin b_len → MvPolynomial (Fin N) K :=
    fun j => (V.isQuotForm (degv j) (v j) (hv_mem j)).choose
  have hlv_hom : ∀ j, (lv j).IsHomogeneous ((degv j).val + 1) :=
    fun j => (V.isQuotForm (degv j) (v j) (hv_mem j)).choose_spec.1
  have hlv_map : ∀ j, U.quotMap (lv j) = v j :=
    fun j => (V.isQuotForm (degv j) (v j) (hv_mem j)).choose_spec.2
  -- Build a `BasisLift V (a + b_len)` from `bW.poly` and `lv`
  let eqvAB : Fin a ⊕ Fin b_len ≃ Fin (a + b_len) := finSumFinEquiv
  let bV : BasisLift V (a + b_len) := {
    poly := Sum.elim bW.poly lv ∘ eqvAB.symm
    deg := Sum.elim bW.deg degv ∘ eqvAB.symm
    isHomogeneous := fun k => by
      cases h : eqvAB.symm k with
      | inl i => simpa [h] using bW.isHomogeneous i
      | inr j => simpa [h] using hlv_hom j
    mem_piece := fun k => by
      cases h : eqvAB.symm k with
      | inl i => simpa [h] using hLe (bW.deg i) (bW.mem_piece i)
      | inr j => simpa [h, hlv_map] using hv_mem j
    linIndep := by
      have hfun : (fun k => U.quotMap ((Sum.elim bW.poly lv ∘ eqvAB.symm) k)) =
          Sum.elim (fun i => U.quotMap (bW.poly i)) v ∘ eqvAB.symm := by
        ext k; cases h : eqvAB.symm k with
        | inl i => simp [h]
        | inr j => simp [h, hlv_map]
      rw [hfun]
      exact hv_li.comp eqvAB.symm eqvAB.symm.injective
    span_eq := by
      have hfun : (fun k => U.quotMap ((Sum.elim bW.poly lv ∘ eqvAB.symm) k)) =
          Sum.elim (fun i => U.quotMap (bW.poly i)) v ∘ eqvAB.symm := by
        ext k; cases h : eqvAB.symm k with
        | inl i => simp [h]
        | inr j => simp [h, hlv_map]
      rw [hfun, Set.range_comp, Equiv.range_eq_univ, Set.image_univ, hv_span]
  }
  -- Graded lift `L_V` of `V` from `bV`
  let L_V : GradedSubspace K N e := {
    piece := fun i => Submodule.span K { F | ∃ k : Fin (a + b_len), bV.deg k = i ∧ F = bV.poly k }
    isHomogeneous := fun i F hF => by
      have hle : Submodule.span K { G | ∃ k : Fin (a + b_len), bV.deg k = i ∧ G = bV.poly k } ≤
          MvPolynomial.homogeneousSubmodule (Fin N) K (i.val + 1) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨k, hk, rfl⟩
        exact hk ▸ bV.isHomogeneous k
      exact hle hF
  }
  have hLV_span : Submodule.span K (Set.range bV.poly) = L_V.toSubmodule := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      exact Submodule.mem_iSup_of_mem (bV.deg k) (Submodule.subset_span ⟨k, rfl, rfl⟩)
    · refine iSup_le fun i => Submodule.span_le.mpr ?_
      rintro _ ⟨k, _, rfl⟩
      exact Submodule.subset_span ⟨k, rfl⟩
  have hLV_inj : ∀ x ∈ L_V.toSubmodule, U.quotMap x = 0 → x = 0 := by
    intro x hx h0
    rw [← hLV_span, Finsupp.mem_span_range_iff_exists_finsupp] at hx
    rcases hx with ⟨c, rfl⟩
    have hc0 : c.sum (fun k r => r • U.quotMap (bV.poly k)) = 0 := by
      simpa [Finsupp.sum, map_sum, map_smul] using h0
    have hc : c = 0 := (linearIndependent_iff.mp bV.linIndep) c hc0
    simp [hc]
  have hLV_map : ∀ i, Submodule.map U.quotMap.toLinearMap (L_V.piece i) = V.piece i := by
    intro i
    apply le_antisymm
    · rintro _ ⟨p, hp, rfl⟩
      have hle : L_V.piece i ≤ Submodule.comap U.quotMap.toLinearMap (V.piece i) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨k, hk, rfl⟩
        exact hk ▸ bV.mem_piece k
      exact hle hp
    · intro x hx
      have hxV : x ∈ V.toSubmodule := Submodule.mem_iSup_of_mem i hx
      rw [← bV.span_eq, Finsupp.mem_span_range_iff_exists_finsupp] at hxV
      rcases hxV with ⟨c, rfl⟩
      have hcomp := (isQuotForm_iff_quotHomogComp U (i.val + 1) _).mp (V.isQuotForm i _ hx)
      rw [Finsupp.sum, map_sum] at hcomp
      let p : MvPolynomial (Fin N) K :=
        ∑ k ∈ c.support.filter (fun k => bV.deg k = i), c k • bV.poly k
      refine ⟨p, ?_, ?_⟩
      · refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span ⟨k, (Finset.mem_filter.mp hk).2, rfl⟩
      · change U.quotMap p = ∑ k ∈ c.support, c k • U.quotMap (bV.poly k)
        rw [← hcomp]
        simp only [p, map_sum, map_smul]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [quotHomogComp_of_isQuotForm U ⟨bV.poly k, bV.isHomogeneous k, rfl⟩]
        by_cases hk : bV.deg k = i
        · simp [hk]
        · have hne : (bV.deg k).val ≠ i.val := fun h => hk (Fin.ext h)
          simp [hk, hne]
  have hLV_dim : ∀ i, Module.finrank K (L_V.piece i) = Module.finrank K (V.piece i) := by
    intro i
    rw [← hLV_map i]
    have hinj : Function.Injective (U.quotMap.toLinearMap.domRestrict (L_V.piece i)) := by
      intro x y hxy
      apply Subtype.ext
      have h0 : U.quotMap (x.val - y.val) = 0 := by rw [map_sub, sub_eq_zero]; exact hxy
      exact sub_eq_zero.mp (hLV_inj _ (Submodule.mem_iSup_of_mem i (Submodule.sub_mem _ x.property y.property)) h0)
    have hrange : LinearMap.range (U.quotMap.toLinearMap.domRestrict (L_V.piece i)) =
        Submodule.map U.quotMap.toLinearMap (L_V.piece i) := by
      ext r; simp [Submodule.mem_map]
    rw [← hrange]
    exact (LinearEquiv.ofInjective _ hinj).finrank_eq
  have hULV_strong : (U.sup L_V).IsStrong (strengthTrans B (degBasisVec e 1)) :=
    hV L_V hLV_map hLV_dim
  -- Now work in `S' = MvPolynomial (Fin (N + 1)) K` with `U' = gradedQuotSpace U bW γ`
  let U' := gradedQuotSpace U bW γ
  let eqvOpt : Option (Fin b_len) ≃ Fin (b_len + 1) :=
    (Equiv.optionEquivSumPUnit.{0, 0} (Fin b_len)).trans
      ((Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique PUnit.{1} (Fin 1))).trans finSumFinEquiv)
  let f'_opt : Option (Fin b_len) → MvPolynomial (Fin (N + 1)) K :=
    Option.elim' (MvPolynomial.X (Fin.last N)) (fun j => MvPolynomial.rename Fin.castSucc (lv j))
  let degf'_opt : Option (Fin b_len) → Fin e :=
    Option.elim' ⟨0, he⟩ degv
  let f' : Fin (b_len + 1) → MvPolynomial (Fin (N + 1)) K := f'_opt ∘ eqvOpt.symm
  let degf' : Fin (b_len + 1) → Fin e := degf'_opt ∘ eqvOpt.symm
  have hf'_hom : ∀ k, (f' k).IsHomogeneous ((degf' k).val + 1) := by
    intro k
    cases h : eqvOpt.symm k with
    | none =>
      simpa [f', degf', f'_opt, degf'_opt, h] using MvPolynomial.isHomogeneous_X K (Fin.last N)
    | some j =>
      simpa [f', degf', f'_opt, degf'_opt, h] using
        MvPolynomial.IsHomogeneous.rename_isHomogeneous (hlv_hom j)
  let L' : GradedSubspace K (N + 1) e := {
    piece := fun i => Submodule.span K { F | ∃ k : Fin (b_len + 1), degf' k = i ∧ F = f' k }
    isHomogeneous := fun i F hF => by
      have hle : Submodule.span K { G | ∃ k : Fin (b_len + 1), degf' k = i ∧ G = f' k } ≤
          MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K (i.val + 1) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨k, hk, rfl⟩
        exact hk ▸ hf'_hom k
      exact hle hF
  }
  have hL'_span : Submodule.span K (Set.range f') = L'.toSubmodule := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      exact Submodule.mem_iSup_of_mem (degf' k) (Submodule.subset_span ⟨k, rfl, rfl⟩)
    · refine iSup_le fun i => Submodule.span_le.mpr ?_
      rintro _ ⟨k, _, rfl⟩
      exact Submodule.subset_span ⟨k, rfl⟩
  -- Define specialization `ev0 : S' →ₐ[K] S` setting `z = X (Fin.last N) ↦ 0`
  let ev0 : MvPolynomial (Fin (N + 1)) K →ₐ[K] MvPolynomial (Fin N) K :=
    MvPolynomial.aeval (Fin.lastCases (0 : MvPolynomial (Fin N) K) MvPolynomial.X)
  have hev0_rename : ∀ p : MvPolynomial (Fin N) K, ev0 (MvPolynomial.rename Fin.castSucc p) = p := by
    have hcomp : ev0.comp (MvPolynomial.rename (R := K) Fin.castSucc) = AlgHom.id K _ := by
      apply MvPolynomial.algHom_ext; intro k; simp [ev0]
    exact AlgHom.congr_fun hcomp
  have hev0_last : ev0 (MvPolynomial.X (Fin.last N)) = 0 := by simp [ev0]
  -- Key kernel characterization: if `p ∈ (U'.sup L').toSubmodule` and `ev0 p = 0`,
  -- then `p ∈ K · z` (and if `p ∈ (U'.sup L').piece i` for `i.val ≠ 0`, then `p = 0`).
  -- First show `ev0` maps `(U'.sup L').piece i` into `(U.sup L_V).piece i`.
  have hev0_maps_piece : ∀ i : Fin e, ∀ p ∈ (U'.sup L').piece i, ev0 p ∈ (U.sup L_V).piece i := by
    intro i p hp
    have hle : (U'.sup L').piece i ≤ Submodule.comap ev0.toLinearMap ((U.sup L_V).piece i) := by
      refine sup_le (sup_le ?_ ?_) ?_
      · rintro _ ⟨u, hu, rfl⟩
        change ev0 (MvPolynomial.rename Fin.castSucc u) ∈ (U.sup L_V).piece i
        rw [hev0_rename]
        exact Submodule.mem_sup_left hu
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨k, hk, rfl⟩
        change ev0 (MvPolynomial.rename Fin.castSucc (bW.poly k) -
          MvPolynomial.C (γ k) * (MvPolynomial.X (Fin.last N)) ^ (i.val + 1)) ∈ (U.sup L_V).piece i
        rw [map_sub, hev0_rename, map_mul, map_pow, hev0_last, zero_pow (Nat.succ_ne_zero _),
          mul_zero, sub_zero]
        refine Submodule.mem_sup_right (Submodule.subset_span ⟨eqvAB (Sum.inl k), ?_, ?_⟩)
        · simp [bV, hk]
        · simp [bV]
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨k, hk, rfl⟩
        change ev0 (f'_opt (eqvOpt.symm k)) ∈ (U.sup L_V).piece i
        cases hopt : eqvOpt.symm k with
        | none =>
          simp only [f'_opt, Option.elim'_none, hev0_last]
          exact Submodule.zero_mem _
        | some j =>
          simp only [f'_opt, Option.elim'_some, hev0_rename]
          have hdegj : degv j = i := by simpa [degf', degf'_opt, hopt] using hk
          refine Submodule.mem_sup_right (Submodule.subset_span ⟨eqvAB (Sum.inr j), ?_, ?_⟩)
          · simp [bV, hdegj]
          · simp [bV]
    exact hle hp
  -- Show any `p ∈ U'.toSubmodule` with `ev0 p = 0` is `0`, and any `q ∈ L'.toSubmodule` with `ev0 q = 0` is a multiple of `z`.
  have h_decomp_U' : ∀ p ∈ U'.toSubmodule, ∃ (u : MvPolynomial (Fin N) K) (c : Fin a → K),
      u ∈ U.toSubmodule ∧
      p = MvPolynomial.rename Fin.castSucc u +
        ∑ k : Fin a, c k • (MvPolynomial.rename Fin.castSucc (bW.poly k) -
          MvPolynomial.C (γ k) * (MvPolynomial.X (Fin.last N)) ^ ((bW.deg k).val + 1)) := by
    intro p hp
    let M : Submodule K (MvPolynomial (Fin (N + 1)) K) :=
      U.toSubmodule.map (MvPolynomial.rename (R := K) Fin.castSucc).toLinearMap ⊔
      Submodule.span K (Set.range fun k : Fin a =>
        MvPolynomial.rename Fin.castSucc (bW.poly k) -
          MvPolynomial.C (γ k) * (MvPolynomial.X (Fin.last N)) ^ ((bW.deg k).val + 1))
    have hle : U'.toSubmodule ≤ M := by
      refine iSup_le fun i => sup_le ?_ ?_
      · rintro _ ⟨u, hu, rfl⟩
        exact Submodule.mem_sup_left ⟨u, Submodule.mem_iSup_of_mem i hu, rfl⟩
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨k, hk, rfl⟩
        exact Submodule.mem_sup_right (Submodule.subset_span ⟨k, by dsimp only; rw [hk]⟩)
    rcases Submodule.mem_sup.mp (hle hp) with ⟨_, ⟨u, hu, rfl⟩, q, hq, rfl⟩
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hq
    rcases hq with ⟨c, rfl⟩
    refine ⟨u, fun k => c k, hu, ?_⟩
    congr 1
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  have h_decomp_L' : ∀ q ∈ L'.toSubmodule, ∃ (c0 : K) (d : Fin b_len → K),
      q = c0 • MvPolynomial.X (Fin.last N) +
        ∑ j : Fin b_len, d j • MvPolynomial.rename Fin.castSucc (lv j) := by
    intro q hq
    rw [← hL'_span, Finsupp.mem_span_range_iff_exists_finsupp] at hq
    rcases hq with ⟨c, rfl⟩
    refine ⟨c (eqvOpt none), fun j => c (eqvOpt (some j)), ?_⟩
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    rw [← Equiv.sum_comp eqvOpt, Fintype.sum_option]
    simp [f', f'_opt]
  have h_ker_ev0 : ∀ p ∈ U'.toSubmodule, ∀ q ∈ L'.toSubmodule,
      ev0 (p + q) = 0 → p = 0 ∧ ∃ c0 : K, q = c0 • MvPolynomial.X (Fin.last N) := by
    intro p hp q hq h0
    rcases h_decomp_U' p hp with ⟨u, c, hu, rfl⟩
    rcases h_decomp_L' q hq with ⟨c0, d, rfl⟩
    have hev : u + ∑ k : Fin a, c k • bW.poly k + ∑ j : Fin b_len, d j • lv j = 0 := by
      have h1 : ev0 (MvPolynomial.rename Fin.castSucc u +
          ∑ k : Fin a, c k • (MvPolynomial.rename Fin.castSucc (bW.poly k) -
            MvPolynomial.C (γ k) * (MvPolynomial.X (Fin.last N)) ^ ((bW.deg k).val + 1)) +
          (c0 • MvPolynomial.X (Fin.last N) +
            ∑ j : Fin b_len, d j • MvPolynomial.rename Fin.castSucc (lv j))) =
          u + ∑ k : Fin a, c k • bW.poly k + ∑ j : Fin b_len, d j • lv j := by
        simp only [map_add, map_sum, map_smul, map_sub, map_mul, map_pow,
          hev0_rename, hev0_last, zero_pow (Nat.succ_ne_zero _), mul_zero, sub_zero, smul_zero,
          zero_add]
      rw [← h1, h0]
    have hq0 : ∑ k : Fin a, c k • U.quotMap (bW.poly k) + ∑ j : Fin b_len, d j • v j = 0 := by
      have hu0 : U.quotMap u = 0 := by
        rw [GradedSubspace.quotMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span hu
      have := congrArg U.quotMap hev
      simp only [map_add, map_sum, map_smul, map_zero, hu0, zero_add, hlv_map] at this
      exact this
    have hsum_li : ∑ s : Fin a ⊕ Fin b_len,
        Sum.elim c d s • Sum.elim (fun i => U.quotMap (bW.poly i)) v s = 0 := by
      rw [Fintype.sum_sum_type]
      simpa using hq0
    have hc : ∀ k, c k = 0 := fun k =>
      Fintype.linearIndependent_iff.mp hv_li _ hsum_li (Sum.inl k)
    have hd : ∀ j, d j = 0 := fun j =>
      Fintype.linearIndependent_iff.mp hv_li _ hsum_li (Sum.inr j)
    have hu_zero : u = 0 := by
      simpa [hc, hd] using hev
    exact ⟨by simp [hu_zero, hc], ⟨c0, by simp [hd]⟩⟩
  have hf'_li : LinearIndependent K f' := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have hmemL : ∑ l : Fin (b_len + 1), g l • f' l ∈ L'.toSubmodule := by
      rw [← hL'_span]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    have hev0_sum : ev0 (∑ l : Fin (b_len + 1), g l • f' l) = 0 := by rw [hg, map_zero]
    have hsum_eq : ∑ l : Fin (b_len + 1), g l • f' l =
        g (eqvOpt none) • MvPolynomial.X (Fin.last N) +
        ∑ j : Fin b_len, g (eqvOpt (some j)) • MvPolynomial.rename Fin.castSucc (lv j) := by
      rw [← Equiv.sum_comp eqvOpt, Fintype.sum_option]
      simp [f', f'_opt]
    rw [hsum_eq] at hev0_sum hg
    have hev_lv : ∑ j : Fin b_len, g (eqvOpt (some j)) • lv j = 0 := by
      simpa [map_add, map_sum, map_smul, hev0_last, hev0_rename] using hev0_sum
    have hgv : ∀ j : Fin b_len, g (eqvOpt (some j)) = 0 := by
      intro j
      have hv_li_only : LinearIndependent K v := hv_li.comp Sum.inr Sum.inr_injective
      have h0 : ∑ j : Fin b_len, g (eqvOpt (some j)) • v j = 0 := by
        have := congrArg U.quotMap hev_lv
        simpa [map_sum, map_smul, hlv_map] using this
      exact Fintype.linearIndependent_iff.mp hv_li_only _ h0 j
    have hg0 : g (eqvOpt none) = 0 := by
      simp only [hgv, zero_smul, Finset.sum_const_zero, add_zero] at hg
      have hXne : (MvPolynomial.X (Fin.last N) : MvPolynomial (Fin (N + 1)) K) ≠ 0 :=
        MvPolynomial.X_ne_zero _
      exact (smul_eq_zero.mp hg).resolve_right hXne
    cases h : eqvOpt.symm k with
    | none =>
      have hk : k = eqvOpt none := by rw [← h, Equiv.apply_symm_apply]
      rw [hk]; exact hg0
    | some j =>
      have hk : k = eqvOpt (some j) := by rw [← h, Equiv.apply_symm_apply]
      rw [hk]; exact hgv j
  have hDisj' : U'.toSubmodule ⊓ L'.toSubmodule = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxU', hxL'⟩
    rw [Submodule.mem_bot]
    have h0 : ev0 (x + (-x)) = 0 := by simp
    exact (h_ker_ev0 x hxU' (-x) (Submodule.neg_mem _ hxL') h0).1
  -- Dimension bound `(U'.sup L').dimSeq i ≤ (U.sup L_V).dimSeq i + degBasisVec e 1 i`
  have hker_piece : ∀ i : Fin e, ∀ F ∈ (U'.sup L').piece i, ev0 F = 0 →
      (i.val ≠ 0 → F = 0) ∧ ∃ c0 : K, F = c0 • MvPolynomial.X (Fin.last N) := by
    intro i F hF h0
    rcases Submodule.mem_sup.mp hF with ⟨p, hp, q, hq, rfl⟩
    rcases h_ker_ev0 p (Submodule.mem_iSup_of_mem i hp) q (Submodule.mem_iSup_of_mem i hq) h0 with
      ⟨rfl, c0, rfl⟩
    rw [zero_add] at hF ⊢
    refine ⟨fun hi0 => ?_, c0, rfl⟩
    by_contra hne
    have hhom1 : c0 • (MvPolynomial.X (Fin.last N) : MvPolynomial (Fin (N + 1)) K) ∈
        MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K 1 :=
      Submodule.smul_mem _ c0 (MvPolynomial.isHomogeneous_X K (Fin.last N))
    have hhom_i : c0 • (MvPolynomial.X (Fin.last N) : MvPolynomial (Fin (N + 1)) K) ∈
        MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K (i.val + 1) :=
      (U'.sup L').isHomogeneous i _ hF
    have hcomp := MvPolynomial.homogeneousComponent_of_mem (m := i.val + 1) hhom1
    have hcomp' := MvPolynomial.homogeneousComponent_of_mem (m := i.val + 1) hhom_i
    have hneq : i.val + 1 ≠ 1 := by omega
    rw [ite_eq_right (fun h => absurd h hneq)] at hcomp
    simp only [↓reduceIte] at hcomp'
    exact hne (hcomp'.symm.trans hcomp)
  have hdim' : vecLe (U'.sup L').dimSeq (vecAdd (U.sup L_V).dimSeq (degBasisVec e 1)) := by
    intro i
    have : FiniteDimensional K ((U'.sup L').piece i) :=
      finiteDimensional_gradedSubspace_piece (U'.sup L') i
    have : FiniteDimensional K ((U.sup L_V).piece i) :=
      finiteDimensional_gradedSubspace_piece (U.sup L_V) i
    let f_lin : (U'.sup L').piece i →ₗ[K] (U.sup L_V).piece i :=
      (ev0.toLinearMap.domRestrict ((U'.sup L').piece i)).codRestrict ((U.sup L_V).piece i)
        (fun x => hev0_maps_piece i x.val x.property)
    have hrank := LinearMap.finrank_range_add_finrank_ker f_lin
    have hrange_le : Module.finrank K (LinearMap.range f_lin) ≤ (U.sup L_V).dimSeq i :=
      Submodule.finrank_le (LinearMap.range f_lin)
    by_cases hi0 : i.val = 0
    · have hker_le : Module.finrank K (LinearMap.ker f_lin) ≤ 1 := by
        by_cases hbot : LinearMap.ker f_lin = ⊥
        · rw [hbot, finrank_bot]; exact Nat.zero_le 1
        · obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
          have hker_le_span : LinearMap.ker f_lin ≤ Submodule.span K ({x} : Set _) := by
            intro y hy
            have hx0 : ev0 x.val = 0 := congrArg Subtype.val hx_mem
            have hy0 : ev0 y.val = 0 := congrArg Subtype.val hy
            rcases (hker_piece i x.val x.property hx0).2 with ⟨cx, hcx⟩
            rcases (hker_piece i y.val y.property hy0).2 with ⟨cy, hcy⟩
            have hcx_ne : cx ≠ 0 := fun h => hx_ne (Subtype.ext (by simp [hcx, h]))
            have hy_eq : y = (cy * cx⁻¹) • x := by
              apply Subtype.ext
              change y.val = (cy * cx⁻¹) • x.val
              rw [hcy, hcx, smul_smul, mul_assoc, inv_mul_cancel₀ hcx_ne, mul_one]
            rw [hy_eq]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton x))
          calc Module.finrank K (LinearMap.ker f_lin)
              ≤ Module.finrank K (Submodule.span K ({x} : Set _)) := Submodule.finrank_mono hker_le_span
            _ = 1 := finrank_span_singleton hx_ne
            _ ≤ 1 := le_rfl
      have hdeg1 : degBasisVec e 1 i = 1 := by simp [degBasisVec, hi0]
      change Module.finrank K ((U'.sup L').piece i) ≤ (U.sup L_V).dimSeq i + degBasisVec e 1 i
      rw [hdeg1, ← hrank]
      omega
    · have hker_bot : LinearMap.ker f_lin = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        rw [Submodule.mem_bot]
        apply Subtype.ext
        exact (hker_piece i x.val x.property (congrArg Subtype.val hx)).1 hi0
      have hker0 : Module.finrank K (LinearMap.ker f_lin) = 0 := by rw [hker_bot, finrank_bot]
      change Module.finrank K ((U'.sup L').piece i) ≤ (U.sup L_V).dimSeq i + degBasisVec e 1 i
      rw [← hrank, hker0, add_zero]
      exact le_trans hrange_le (Nat.le_add_right _ _)
  -- Prove `(U'.sup L').IsStrong B`
  have hStrong' : (U'.sup L').IsStrong B := by
    intro i
    refine ⟨fun F hF => (U'.sup L').isHomogeneous i F hF, fun F hF hF0 hcol => ?_⟩
    rcases hcol with ⟨G, degG, hdegG, hmemG⟩
    by_cases hi0 : i.val = 0
    · by_cases ht0 : B (U'.sup L').dimSeq i = 0
      · have hr : Set.range G = ∅ := by
          ext x; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
          intro j; have hlt := j.isLt; omega
        rw [hr, Ideal.span_empty, Ideal.mem_bot] at hmemG
        exact hF0 hmemG
      · have h0 := hdegG ⟨0, Nat.pos_of_ne_zero ht0⟩
        omega
    · have hevF0 : ev0 F ≠ 0 := fun h => hF0 ((hker_piece i F hF h).1 hi0)
      have hevF_mem : ev0 F ∈ (U.sup L_V).piece i := hev0_maps_piece i F hF
      have hcol_ev : HasCollapse (i.val + 1) (B (U'.sup L').dimSeq i) (ev0 F) := by
        refine ⟨fun j => ev0 (G j), degG, fun j => ?_, ?_⟩
        · exact ⟨(hdegG j).1, (hdegG j).2.1, evalLastZero_isHomogeneous (hdegG j).2.2⟩
        · have hmap := Ideal.mem_map_of_mem ev0.toRingHom hmemG
          rw [Ideal.map_span] at hmap
          have himg : (ev0.toRingHom '' Set.range G) = Set.range (fun j => ev0 (G j)) := by
            ext x; simp [Set.mem_image, Set.mem_range]
          rwa [himg] at hmap
      have hB_le : B (U'.sup L').dimSeq i ≤ strengthTrans B (degBasisVec e 1) (U.sup L_V).dimSeq i :=
        hB.1 _ _ hdim' i
      exact (isStrongSubspace_mono hB_le (hULV_strong i)).2 (ev0 F) hevF_mem hevF0 hcol_ev
  -- Apply `strong_lift_properties` to `U', L', f', degf'`
  have hres := strong_lift_properties (Nat.le_succ_of_le hN) hB U' L' f' degf'
    (fun k => Submodule.subset_span ⟨k, rfl, rfl⟩) hL'_span hf'_li hDisj' hStrong'
  dsimp only
  have hgens_eq : (fun k => U'.quotMap (f' k)) =
      (Option.elim' (gradedQuotVar U bW γ) (fun j => gradedQuotMap U bW γ (v j))) ∘ eqvOpt.symm := by
    ext k
    cases h : eqvOpt.symm k with
    | none =>
      simp [f', f'_opt, h, U', gradedQuotVar]
    | some j =>
      simp only [Function.comp_apply, f', f'_opt, h, Option.elim'_some]
      rw [← hlv_map j]
      rfl
  have hrange_eq : Set.range (fun k => U'.quotMap (f' k)) =
      Set.range (Option.elim' (gradedQuotVar U bW γ) (fun j => gradedQuotMap U bW γ (v j))) := by
    rw [hgens_eq, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  refine ⟨?_, ?_⟩
  · have h1 := hres.1
    rw [hgens_eq] at h1
    have h2 := h1.comp eqvOpt eqvOpt.injective
    have hcomp : ((Option.elim' (gradedQuotVar U bW γ) (fun j => gradedQuotMap U bW γ (v j))) ∘
        eqvOpt.symm) ∘ eqvOpt =
        Option.elim' (gradedQuotVar U bW γ) (fun j => gradedQuotMap U bW γ (v j)) := by
      ext s; simp
    simpa [hcomp] using h2
  · intro F P Q hFA hF0 hPQ _
    rw [← hrange_eq] at hFA ⊢
    exact hres.2.2.2 F P Q hFA hF0 hPQ

/-! ## 3. Bounded-Dimension Factorial Closure (`Lemma 2.7`) -/

private noncomputable def finSumLeFinset (n r : ℕ) : Finset (Fin n → ℕ) :=
  (Finset.univ.pi fun _ : Fin n => Finset.range (r + 1)).image
    (fun f i => f i (Finset.mem_univ i)) |>.filter (fun f => ∑ i : Fin n, f i ≤ r)

private lemma mem_finSumLeFinset {n r : ℕ} {f : Fin n → ℕ} :
    f ∈ finSumLeFinset n r ↔ ∑ i : Fin n, f i ≤ r := by
  classical
  simp only [finSumLeFinset, Finset.mem_filter, Finset.mem_image, Finset.mem_pi,
    Finset.mem_univ, Finset.mem_range, and_iff_right_iff_imp]
  intro hsum
  refine ⟨fun i _ => f i, fun i _ => ?_, rfl⟩
  have hi : f i ≤ ∑ j : Fin n, f j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact Nat.lt_succ_of_le (le_trans hi hsum)

private lemma card_finSumLeFinset (n r : ℕ) : (finSumLeFinset n r).card = (n + r).choose r := by
  classical
  induction n generalizing r with
  | zero =>
    have h1 : finSumLeFinset 0 r = {Fin.elim0} := by
      ext f
      simp only [mem_finSumLeFinset, Finset.mem_singleton]
      constructor
      · intro _; ext i; exact Fin.elim0 i
      · rintro rfl; simp
    rw [h1, Finset.card_singleton, zero_add, Nat.choose_self]
  | succ n ihn =>
    induction r with
    | zero =>
      have h1 : finSumLeFinset (n + 1) 0 = {fun _ => 0} := by
        ext f
        simp only [mem_finSumLeFinset, Finset.mem_singleton, Nat.le_zero,
          Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies]
        constructor
        · intro h; ext i; exact h i
        · rintro rfl _; rfl
      rw [h1, Finset.card_singleton, Nat.choose_zero_right]
    | succ r ihr =>
      let S0 := (finSumLeFinset (n + 1) (r + 1)).filter (fun f => f 0 = 0)
      let S1 := (finSumLeFinset (n + 1) (r + 1)).filter (fun f => f 0 ≠ 0)
      have hpart : (finSumLeFinset (n + 1) (r + 1)).card = S0.card + S1.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
        congr 1; ext f; simp only [S0, S1, Finset.mem_union, Finset.mem_filter]; tauto
      have hS0 : S0.card = (finSumLeFinset n (r + 1)).card := by
        refine Finset.card_bij (fun f _ => fun i : Fin n => f i.succ) ?_ ?_ ?_
        · intro f hf
          rw [Finset.mem_filter, mem_finSumLeFinset] at hf
          rw [mem_finSumLeFinset]
          have hs := Fin.sum_univ_succ f
          omega
        · intro f₁ hf₁ f₂ hf₂ heq
          rw [Finset.mem_filter] at hf₁ hf₂
          ext i
          refine Fin.cases ?_ (fun j => congrFun heq j) i
          rw [hf₁.2, hf₂.2]
        · intro g hg
          rw [mem_finSumLeFinset] at hg
          refine ⟨Fin.cons 0 g, ?_, by ext j; simp⟩
          rw [Finset.mem_filter, mem_finSumLeFinset, Fin.sum_univ_succ]
          exact ⟨by simpa using hg, by simp⟩
      have hS1 : S1.card = (finSumLeFinset (n + 1) r).card := by
        refine Finset.card_bij (fun f _ => Fin.cons (f 0 - 1) (fun i => f i.succ)) ?_ ?_ ?_
        · intro f hf
          rw [Finset.mem_filter, mem_finSumLeFinset] at hf
          rw [mem_finSumLeFinset, Fin.sum_univ_succ]
          have hs := Fin.sum_univ_succ f
          have hpos : 1 ≤ f 0 := Nat.pos_of_ne_zero hf.2
          simp only [Fin.cons_zero, Fin.cons_succ]
          omega
        · intro f₁ hf₁ f₂ hf₂ heq
          rw [Finset.mem_filter] at hf₁ hf₂
          ext i
          refine Fin.cases ?_ (fun j => ?_) i
          · have h0 := congrFun heq 0
            simp only [Fin.cons_zero] at h0
            have h1 : 1 ≤ f₁ 0 := Nat.pos_of_ne_zero hf₁.2
            have h2 : 1 ≤ f₂ 0 := Nat.pos_of_ne_zero hf₂.2
            omega
          · simpa using congrFun heq j.succ
        · intro g hg
          rw [mem_finSumLeFinset] at hg
          refine ⟨Fin.cons (g 0 + 1) (fun i => g i.succ), ?_, ?_⟩
          · rw [Finset.mem_filter, mem_finSumLeFinset, Fin.sum_univ_succ]
            have hs := Fin.sum_univ_succ g
            simp only [Fin.cons_zero, Fin.cons_succ]
            exact ⟨by omega, Nat.succ_ne_zero _⟩
          · ext i; refine Fin.cases (by simp) (fun j => by simp) i
      rw [hpart, hS0, hS1, ihn (r + 1), ihr]
      have h1 : n + 1 + (r + 1) = (n + r + 1) + 1 := by omega
      have h2 : n + (r + 1) = n + r + 1 := by omega
      have h3 : n + 1 + r = n + r + 1 := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ (n + r + 1) r, add_comm]

private lemma quotHomogComp_dvd_of_homog {K : Type} [Field K] {N e dp : ℕ}
    (U : GradedSubspace K N e) {p x : U.quotRing} (hp : IsQuotForm U dp p)
    (hdvd : p ∣ x) (k : ℕ) : p ∣ quotHomogComp U k x := by
  rcases hdvd with ⟨r, rfl⟩
  rw [quotHomogComp_mul]
  refine Finset.dvd_sum fun ij _ => ?_
  rw [quotHomogComp_of_isQuotForm U hp]
  split_ifs
  · exact dvd_mul_right p _
  · simp

private lemma gradedSubspace_subalgebra_homogComp {K : Type} [Field K] {N e : ℕ}
    (Z : GradedSubspace K N e) (k : ℕ) {p : MvPolynomial (Fin N) K}
    (hp : p ∈ Z.subalgebra) : MvPolynomial.homogeneousComponent k p ∈ Z.subalgebra := by
  have hall : ∀ q ∈ Z.subalgebra, ∀ m : ℕ, MvPolynomial.homogeneousComponent m q ∈ Z.subalgebra := by
    intro q hq
    refine Algebra.adjoin_induction (p := fun q _ => ∀ m : ℕ,
      MvPolynomial.homogeneousComponent m q ∈ Z.subalgebra) ?_ ?_ ?_ ?_ hq
    · intro x hx m
      change x ∈ Z.toSubmodule at hx
      rw [GradedSubspace.toSubmodule] at hx
      refine Submodule.iSup_induction (motive := fun y =>
        MvPolynomial.homogeneousComponent m y ∈ Z.subalgebra) (p := Z.piece) hx ?_ ?_ ?_
      · intro i y hy
        rw [MvPolynomial.homogeneousComponent_of_mem (Z.isHomogeneous i y hy)]
        split_ifs
        · exact Algebra.subset_adjoin (Submodule.mem_iSup_of_mem i hy)
        · exact Z.subalgebra.zero_mem
      · simp [Z.subalgebra.zero_mem]
      · intro a b ha hb; rw [map_add]; exact Z.subalgebra.add_mem ha hb
    · intro r m
      change MvPolynomial.homogeneousComponent m (MvPolynomial.C r) ∈ Z.subalgebra
      rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C (Fin N) r)]
      split_ifs
      · exact Z.subalgebra.algebraMap_mem r
      · exact Z.subalgebra.zero_mem
    · intro a b _ _ ha hb m
      rw [map_add]; exact Z.subalgebra.add_mem (ha m) (hb m)
    · intro a b _ _ ha hb m
      have ha_sum := (MvPolynomial.sum_homogeneousComponent a).symm
      have hb_sum := (MvPolynomial.sum_homogeneousComponent b).symm
      have heq : MvPolynomial.homogeneousComponent m (a * b) =
          ∑ i ∈ Finset.range (a.totalDegree + 1), ∑ j ∈ Finset.range (b.totalDegree + 1),
            if i + j = m then
              MvPolynomial.homogeneousComponent i a * MvPolynomial.homogeneousComponent j b
            else 0 := by
        conv_lhs => rw [ha_sum, hb_sum]
        simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hhom := (MvPolynomial.homogeneousComponent_isHomogeneous i a).mul
          (MvPolynomial.homogeneousComponent_isHomogeneous j b)
        rw [MvPolynomial.homogeneousComponent_of_mem hhom]
        simp [eq_comm]
      rw [heq]
      refine Subalgebra.sum_mem _ fun i _ => Subalgebra.sum_mem _ fun j _ => ?_
      split_ifs
      · exact Z.subalgebra.mul_mem (ha i) (hb j)
      · exact Z.subalgebra.zero_mem
  exact hall p hp k

/-- **Lemma 2.7 (Bounded-Dimension Factorial Closure in `B`-Strong Quotient Rings)**: Any set
`ℱ ⊆ R_{≤ d}` with `dim_K span_K ℱ ≤ m` lies in a graded factorially closed subalgebra `A_ℱ ⊆ R`
whose degree-`≤ r` part has dimension `≤ (D + r).choose r`, where
`D = vecNorm (regC B (vecAdd U.dimSeq (vecLeDeg e d m)) 0)`. -/
theorem bounded_dim_factorial_closure {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e d m : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d) (hde : d ≤ e)
    {B : StrengthFn e} (hB : IsAHSufficient e B)
    {U : GradedSubspace K N e} (hU : U.IsStrong B)
    (ℱ : Set U.quotRing)
    (hℱ_hom : ∀ F ∈ ℱ, ∃ dF, dF ≤ d ∧ IsQuotForm U dF F)
    (hℱ_fd : FiniteDimensional K (Submodule.span K ℱ))
    (hℱ_dim : Module.finrank K (Submodule.span K ℱ) ≤ m) :
    let D := vecNorm (regC B (vecAdd U.dimSeq (vecLeDeg e d m)) (fun _ => 0))
    ∃ A : Subalgebra K U.quotRing,
      ℱ ⊆ (A : Set U.quotRing) ∧
      (∀ F P Q : U.quotRing, F ∈ A → F ≠ 0 → F = P * Q →
        (∃ dF, IsQuotForm U dF F) → P ∈ A ∧ Q ∈ A) ∧
      (∀ r : ℕ,
        let A_r : Submodule K U.quotRing :=
          A.toSubmodule ⊓ Submodule.span K { F : U.quotRing | ∃ dF, dF ≤ r ∧ IsQuotForm U dF F }
        FiniteDimensional K A_r ∧ Module.finrank K A_r ≤ (D + r).choose r) := by
  classical
  intro D
  -- Step 1: Build `W_quot` from homogeneous slices of `span K ℱ` in degrees `1 .. d`
  let W_quot : QuotGradedSubspace U := {
    piece := fun i =>
      if i.val + 1 ≤ d then
        Submodule.span K ℱ ⊓
          Submodule.map U.quotMap.toLinearMap
            (MvPolynomial.homogeneousSubmodule (Fin N) K (i.val + 1))
      else ⊥
    isQuotForm := fun i F hF => by
      split_ifs at hF with hle
      · rcases hF.2 with ⟨p, hp, rfl⟩
        exact ⟨p, hp, rfl⟩
      · rw [Submodule.mem_bot] at hF
        exact hF ▸ ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, map_zero _⟩
  }
  have hW_quot_dim : vecLe W_quot.dimSeq (vecLeDeg e d m) := by
    intro i
    by_cases hle : i.val + 1 ≤ d
    · have hp : W_quot.piece i = Submodule.span K ℱ ⊓
          Submodule.map U.quotMap.toLinearMap
            (MvPolynomial.homogeneousSubmodule (Fin N) K (i.val + 1)) := if_pos hle
      rw [QuotGradedSubspace.dimSeq, hp, vecLeDeg, if_pos hle]
      exact le_trans (Submodule.finrank_mono inf_le_left) hℱ_dim
    · have hp : W_quot.piece i = ⊥ := if_neg hle
      rw [QuotGradedSubspace.dimSeq, hp, vecLeDeg, if_neg hle, finrank_bot]
  -- Step 2: Lift `W_quot` piece-by-piece to `W_tilde : GradedSubspace K N e`
  have hW_fd : ∀ i : Fin e, FiniteDimensional K (W_quot.piece i) :=
    finiteDimensional_quotGradedSubspace_piece U W_quot
  let bW : ∀ i : Fin e, Module.Basis (Fin (W_quot.dimSeq i)) K (W_quot.piece i) :=
    fun i => Module.finBasis K (W_quot.piece i)
  let liftW : ∀ i : Fin e, Fin (W_quot.dimSeq i) → MvPolynomial (Fin N) K :=
    fun i k => (W_quot.isQuotForm i (bW i k).val (bW i k).property).choose
  have hliftW_hom : ∀ (i : Fin e) (k : Fin (W_quot.dimSeq i)),
      (liftW i k).IsHomogeneous (i.val + 1) :=
    fun i k => (W_quot.isQuotForm i (bW i k).val (bW i k).property).choose_spec.1
  have hliftW_map : ∀ (i : Fin e) (k : Fin (W_quot.dimSeq i)),
      U.quotMap (liftW i k) = (bW i k).val :=
    fun i k => (W_quot.isQuotForm i (bW i k).val (bW i k).property).choose_spec.2
  let W_tilde : GradedSubspace K N e := {
    piece := fun i => Submodule.span K (Set.range (liftW i))
    isHomogeneous := fun i F hF => by
      have hle : Submodule.span K (Set.range (liftW i)) ≤
          MvPolynomial.homogeneousSubmodule (Fin N) K (i.val + 1) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨k, rfl⟩
        exact hliftW_hom i k
      exact hle hF
  }
  have hW_tilde_dim : vecLe W_tilde.dimSeq (vecLeDeg e d m) := by
    intro i
    have h1 : W_tilde.dimSeq i ≤ W_quot.dimSeq i := by
      change Module.finrank K (Submodule.span K (Set.range (liftW i))) ≤ W_quot.dimSeq i
      have hcard : (Set.range (liftW i)).toFinset.card ≤ W_quot.dimSeq i := by
        simpa [Set.toFinset_range] using Finset.card_image_le (f := liftW i) (s := Finset.univ)
      exact le_trans (by simpa using finrank_span_le_card (Set.range (liftW i))) hcard
    exact le_trans h1 (hW_quot_dim i)
  have hW_tilde_map : ∀ i : Fin e,
      Submodule.map U.quotMap.toLinearMap (W_tilde.piece i) = W_quot.piece i := by
    intro i
    apply le_antisymm
    · rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨p, ⟨k, rfl⟩, rfl⟩
      change U.quotMap (liftW i k) ∈ W_quot.piece i
      rw [hliftW_map i k]
      exact (bW i k).property
    · intro x hx
      have hrepr := (bW i).sum_repr ⟨x, hx⟩
      have hx_eq : x = ∑ k : Fin (W_quot.dimSeq i), ((bW i).repr ⟨x, hx⟩) k • (bW i k).val := by
        have hval := congrArg (W_quot.piece i).subtype hrepr
        rw [map_sum] at hval
        simpa using hval.symm
      refine ⟨∑ k : Fin (W_quot.dimSeq i), ((bW i).repr ⟨x, hx⟩) k • liftW i k, ?_, ?_⟩
      · refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span ⟨k, rfl⟩
      · change U.quotMap _ = x
        rw [map_sum]
        conv_rhs => rw [hx_eq]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, hliftW_map i k]
  -- Step 3: Regularize `X_S := U.sup W_tilde` over `U0 := ⊥` via `regPair_spec`
  let X_S : GradedSubspace K N e := U.sup W_tilde
  have hX_S_dim : vecLe X_S.dimSeq (vecAdd U.dimSeq (vecLeDeg e d m)) := by
    intro i
    have : FiniteDimensional K (U.piece i) := finiteDimensional_gradedSubspace_piece U i
    have : FiniteDimensional K (W_tilde.piece i) := finiteDimensional_gradedSubspace_piece W_tilde i
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (U.piece i) (W_tilde.piece i)
    have h1 : Module.finrank K (X_S.piece i) ≤ U.dimSeq i + W_tilde.dimSeq i := by
      change Module.finrank K ↥(U.piece i ⊔ W_tilde.piece i) ≤
        Module.finrank K (U.piece i) + Module.finrank K (W_tilde.piece i)
      omega
    exact le_trans h1 (Nat.add_le_add_left (hW_tilde_dim i) _)
  let U0 : GradedSubspace K N e := {
    piece := fun _ => ⊥
    isHomogeneous := fun i F hF => by
      rw [Submodule.mem_bot] at hF
      exact hF ▸ MvPolynomial.isHomogeneous_zero _ _ _
  }
  have hU0_ideal : U0.ideal = ⊥ := by
    rw [GradedSubspace.ideal, GradedSubspace.toSubmodule]
    have hbot : (⨆ i : Fin e, U0.piece i) = ⊥ := by simp [U0]
    rw [hbot, Submodule.bot_coe, Ideal.span_singleton_eq_bot]
  have hU0_inj : Function.Injective U0.quotMap := by
    intro p q hpq
    have hsub : U0.quotMap (p - q) = 0 := by rw [map_sub, hpq, sub_self]
    rw [GradedSubspace.quotMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
      hU0_ideal, Ideal.mem_bot] at hsub
    exact sub_eq_zero.mp hsub
  let eU0 : MvPolynomial (Fin N) K ≃ₐ[K] U0.quotRing :=
    AlgEquiv.ofBijective U0.quotMap ⟨hU0_inj, Ideal.Quotient.mk_surjective⟩
  let V0 : QuotGradedSubspace U0 := QuotGradedSubspace.bot U0
  let μ := vecAdd U.dimSeq (vecLeDeg e d m)
  have hV0_strong : V0.IsLiftedStrong (regH B μ) := by
    intro L _ hdim i
    haveI : FiniteDimensional K (L.piece i) := finiteDimensional_gradedSubspace_piece L i
    have hLbot : L.piece i = ⊥ := by
      have h0 : Module.finrank K (L.piece i) = 0 := by
        rw [hdim i]
        change Module.finrank K (⊥ : Submodule K U0.quotRing) = 0
        exact finrank_bot K U0.quotRing
      exact Submodule.finrank_eq_zero.mp h0
    refine ⟨(U0.sup L).isHomogeneous i, fun F hF hF0 => ?_⟩
    have hbot : (U0.sup L).piece i = ⊥ := by
      change U0.piece i ⊔ L.piece i = ⊥
      simp [U0, hLbot]
    rw [hbot, Submodule.mem_bot] at hF
    exact absurd hF hF0
  let X_0 : QuotGradedSubspace U0 := {
    piece := fun i => (X_S.piece i).map U0.quotMap.toLinearMap
    isQuotForm := fun i r hr => by
      rcases hr with ⟨p, hp, rfl⟩
      exact ⟨p, X_S.isHomogeneous i p hp, rfl⟩
  }
  have hX_0_dim : vecLe X_0.dimSeq μ := by
    intro i
    have heq : Module.finrank K (X_0.piece i) = Module.finrank K (X_S.piece i) :=
      LinearEquiv.finrank_map_eq eU0.toLinearEquiv (X_S.piece i)
    change Module.finrank K (X_0.piece i) ≤ μ i
    rw [heq]
    exact hX_S_dim i
  rcases (regPair_spec hB.1 μ).2.2.2.2 K N hN U0 V0 X_0 hV0_strong hX_0_dim with
    ⟨Z_0, _, hZ0_strong, hZ0_sub, hZ0_dim, _, _⟩
  let Z_hat : GradedSubspace K N e := {
    piece := fun i => (Z_0.piece i).map eU0.symm.toLinearMap
    isHomogeneous := fun i p hp => by
      rcases hp with ⟨r, hr, rfl⟩
      rcases Z_0.isQuotForm i r hr with ⟨q, hq, hqr⟩
      have hqp : eU0.symm r = q := by
        apply hU0_inj
        change eU0 (eU0.symm r) = U0.quotMap q
        rw [eU0.apply_symm_apply, hqr]
      exact hqp ▸ hq
  }
  have hZ_hat_map : ∀ i : Fin e,
      Submodule.map U0.quotMap.toLinearMap (Z_hat.piece i) = (V0.sup Z_0).piece i := by
    intro i
    change Submodule.map eU0.toLinearMap ((Z_0.piece i).map eU0.symm.toLinearMap) =
      ⊥ ⊔ Z_0.piece i
    rw [bot_sup_eq, ← Submodule.map_comp]
    ext r
    simp [Submodule.mem_map]
  have hZ_hat_dim_eq : ∀ i : Fin e,
      Module.finrank K (Z_hat.piece i) = Module.finrank K ((V0.sup Z_0).piece i) := by
    intro i
    have h1 : Module.finrank K (Z_hat.piece i) = Module.finrank K (Z_0.piece i) :=
      LinearEquiv.finrank_map_eq eU0.symm.toLinearEquiv (Z_0.piece i)
    have h2 : (V0.sup Z_0).piece i = Z_0.piece i := by
      change ⊥ ⊔ Z_0.piece i = Z_0.piece i; simp
    rw [h1, h2]
  have hZ_hat_strong : Z_hat.IsStrong B := by
    have h1 := hZ0_strong Z_hat hZ_hat_map hZ_hat_dim_eq
    have heq : U0.sup Z_hat = Z_hat := by
      cases Z_hat; simp [GradedSubspace.sup, U0]
    exact heq ▸ h1
  have hZ_hat_norm : vecNorm Z_hat.dimSeq ≤ D := by
    have h0 : vecAdd U0.dimSeq V0.dimSeq = fun _ => 0 := by
      funext i
      change Module.finrank K (⊥ : Submodule K (MvPolynomial (Fin N) K)) +
        Module.finrank K (⊥ : Submodule K U0.quotRing) = 0
      rw [finrank_bot, finrank_bot]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : Z_hat.dimSeq i = Z_0.dimSeq i := by
      change Module.finrank K (Z_hat.piece i) = Module.finrank K (Z_0.piece i)
      exact LinearEquiv.finrank_map_eq eU0.symm.toLinearEquiv (Z_0.piece i)
    rw [h1]
    have h2 := hZ0_dim i
    rw [h0] at h2
    exact h2
  have hX_S_le_Z : X_S.subalgebra ≤ Z_hat.subalgebra := by
    intro p hp
    have hp0 : eU0 p ∈ (V0.sup X_0).subalgebra := by
      have hmap : X_S.subalgebra.map eU0.toAlgHom ≤ (V0.sup X_0).subalgebra := by
        rw [GradedSubspace.subalgebra, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
        rintro _ ⟨q, hq, rfl⟩
        refine Algebra.subset_adjoin ?_
        change eU0 q ∈ (⨆ i : Fin e, (V0.sup X_0).piece i)
        refine Submodule.iSup_induction (motive := fun y => eU0 y ∈ ⨆ i : Fin e, (V0.sup X_0).piece i)
          (p := X_S.piece) hq ?_ (by simp) (fun _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
        intro i y hy
        exact Submodule.mem_iSup_of_mem i (Submodule.mem_sup_right ⟨y, hy, rfl⟩)
      exact hmap ⟨p, hp, rfl⟩
    have hpZ0 : eU0 p ∈ (V0.sup Z_0).subalgebra := hZ0_sub hp0
    have hpull : (V0.sup Z_0).subalgebra.map eU0.symm.toAlgHom ≤ Z_hat.subalgebra := by
      rw [QuotGradedSubspace.subalgebra, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
      rintro _ ⟨r, hr, rfl⟩
      refine Algebra.subset_adjoin ?_
      change eU0.symm r ∈ (⨆ i : Fin e, Z_hat.piece i)
      refine Submodule.iSup_induction (motive := fun y => eU0.symm y ∈ ⨆ i : Fin e, Z_hat.piece i)
        (p := (V0.sup Z_0).piece) hr ?_ (by simp)
        (fun _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
      intro i y hy
      have hy' : y ∈ Z_0.piece i := by
        change y ∈ ⊥ ⊔ Z_0.piece i at hy; simpa using hy
      exact Submodule.mem_iSup_of_mem i ⟨y, hy', rfl⟩
    have hmem : eU0.symm (eU0 p) ∈ Z_hat.subalgebra := hpull ⟨eU0 p, hpZ0, rfl⟩
    simpa using hmem
  -- Step 4: Define `A := Z_hat.subalgebra.map U.quotMap` and prove the 3 properties
  let A : Subalgebra K U.quotRing := Z_hat.subalgebra.map U.quotMap
  refine ⟨A, ?_, ?_, ?_⟩
  · -- (a) `ℱ ⊆ A`
    intro F hF
    rcases hℱ_hom F hF with ⟨dF, hdF_le, hF_hom⟩
    by_cases hdF0 : dF = 0
    · subst hdF0
      rcases (isQuotForm_zero_iff U F).mp hF_hom with ⟨c, rfl⟩
      exact A.algebraMap_mem c
    · let i : Fin e := ⟨dF - 1, by omega⟩
      have hi_eq : i.val + 1 = dF := by simp [i]; omega
      have hF_W : F ∈ W_quot.piece i := by
        change F ∈ if i.val + 1 ≤ d then _ else _
        rw [if_pos (by omega)]
        refine ⟨Submodule.subset_span hF, ?_⟩
        rcases hF_hom with ⟨p, hp, rfl⟩
        exact ⟨p, hi_eq.symm ▸ hp, rfl⟩
      rw [← hW_tilde_map i] at hF_W
      rcases hF_W with ⟨p, hp, rfl⟩
      refine ⟨p, hX_S_le_Z (Algebra.subset_adjoin (Submodule.mem_iSup_of_mem i
        (Submodule.mem_sup_right hp))), rfl⟩
  · -- (b) Factorial closure of homogeneous elements of `A` in `U.quotRing`
    have hU_props := hB.2 K N hN U hU
    haveI : IsDomain U.quotRing := hU_props.2.1
    haveI : UniqueFactorizationMonoid U.quotRing := hU_props.2.2.1
    have hZ_prime := (hB.2 K N hN Z_hat hZ_hat_strong).2.2.2.1
    let π : Z_hat.subalgebra →ₐ[K] A := {
      toFun := fun x => ⟨U.quotMap x.val, ⟨x.val, x.property, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _)
      commutes' := fun c => Subtype.ext (AlgHom.commutes U.quotMap c)
    }
    have hπ_surj : Function.Surjective π := by
      rintro ⟨_, ⟨x, hx, rfl⟩⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    have hA_prime : ∀ q : Ideal A, q.IsPrime → (q.map A.val).IsPrime := by
      intro q hq
      have hP_prime : (q.comap π.toRingHom).IsPrime := Ideal.IsPrime.comap π.toRingHom
      have hPS_prime : ((q.comap π.toRingHom).map Z_hat.subalgebra.val).IsPrime :=
        (hZ_prime _ hP_prime).1
      have hkerU : RingHom.ker U.quotMap.toRingHom ≤
          (q.comap π.toRingHom).map Z_hat.subalgebra.val := by
        intro z hz
        change U.quotMap z = 0 at hz
        rw [GradedSubspace.quotMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hz
        have hU_le : U.ideal ≤ (q.comap π.toRingHom).map Z_hat.subalgebra.val := by
          change Ideal.span (U.toSubmodule : Set (MvPolynomial (Fin N) K)) ≤ _
          rw [Ideal.span_le]
          intro u hu
          have hu_Z : u ∈ Z_hat.subalgebra := by
            refine hX_S_le_Z (Algebra.subset_adjoin ?_)
            change u ∈ ⨆ i : Fin e, X_S.piece i
            refine Submodule.iSup_induction (motive := fun y => y ∈ ⨆ i : Fin e, X_S.piece i)
              (p := U.piece) hu ?_ (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
            intro i y hy
            exact Submodule.mem_iSup_of_mem i (Submodule.mem_sup_left hy)
          have hu_zero : π ⟨u, hu_Z⟩ = 0 := by
            apply Subtype.ext
            change U.quotMap u = 0
            rw [GradedSubspace.quotMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.subset_span hu
          exact Ideal.mem_map_of_mem Z_hat.subalgebra.val.toRingHom
            (I := q.comap π.toRingHom) (x := ⟨u, hu_Z⟩)
            (by change π ⟨u, hu_Z⟩ ∈ q; rw [hu_zero]; exact q.zero_mem)
        exact hU_le hz
      have hmap_eq : ((q.comap π.toRingHom).map Z_hat.subalgebra.val.toRingHom).map U.quotMap.toRingHom =
          q.map A.val.toRingHom := by
        have hcomm : U.quotMap.toRingHom.comp Z_hat.subalgebra.val.toRingHom =
            A.val.toRingHom.comp π.toRingHom := by ext x; rfl
        rw [Ideal.map_map, hcomm, ← Ideal.map_map, Ideal.map_comap_of_surjective π.toRingHom hπ_surj]
      haveI : ((q.comap π.toRingHom).map Z_hat.subalgebra.val.toRingHom).IsPrime := hPS_prime
      change (q.map A.val.toRingHom).IsPrime
      rw [← hmap_eq]
      exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hkerU
    have hA_homog : ∀ k : ℕ, ∀ a ∈ A, quotHomogComp U k a ∈ A := by
      rintro k _ ⟨f, hf, rfl⟩
      change quotHomogComp U k (U.quotMap f) ∈ A
      rw [quotHomogComp_quotMap]
      exact ⟨MvPolynomial.homogeneousComponent k f,
        gradedSubspace_subalgebra_homogComp Z_hat k hf, rfl⟩
    have h_irred_mem : ∀ p : U.quotRing, Irreducible p → ∀ dp, IsQuotForm U dp p →
        ∀ F ∈ A, F ≠ 0 → (∃ dF, IsQuotForm U dF F) → p ∣ F → p ∈ A := by
      intro p hp_irr dp hp_hom F hFA hF0 ⟨dF, hF_hom⟩ hpF
      have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
      have hdp_pos : 1 ≤ dp := by
        by_contra h0
        have hd0 : dp = 0 := by omega
        subst hd0
        rcases (isQuotForm_zero_iff U p).mp hp_hom with ⟨c, rfl⟩
        have hc0 : c ≠ 0 := fun hc => hp_irr.ne_zero (by simp [hc])
        exact hp_irr.not_isUnit ((isUnit_quotRing_iff U _).mpr ⟨c, hc0, rfl⟩)
      let Ip : Ideal U.quotRing := Ideal.span ({p} : Set U.quotRing)
      have hIp_prime : Ip.IsPrime := (Ideal.span_singleton_prime hp_irr.ne_zero).mpr hp_prime
      let q : Ideal A := Ip.comap A.val.toRingHom
      have hq_prime : q.IsPrime := Ideal.IsPrime.comap A.val.toRingHom
      let J : Ideal U.quotRing := q.map A.val.toRingHom
      have hJ_prime : J.IsPrime := hA_prime q hq_prime
      have hJ_le : J ≤ Ip := Ideal.map_comap_le
      have hF_J : F ∈ J := by
        have hFq : (⟨F, hFA⟩ : A) ∈ q := Ideal.mem_span_singleton.mpr hpF
        exact Ideal.mem_map_of_mem A.val.toRingHom hFq
      have hp_J : p ∈ J := by
        by_contra hp_nJ
        have hno : ∀ dx : ℕ, ∀ x : U.quotRing, IsQuotForm U dx x → x ≠ 0 → x ∈ J → False := by
          intro dx
          refine Nat.strongRecOn dx fun dx ih x hx_hom hx0 hxJ => ?_
          have hpx : p ∣ x := Ideal.mem_span_singleton.mp (hJ_le hxJ)
          rcases hpx with ⟨y, rfl⟩
          have hy0 : y ≠ 0 := right_ne_zero_of_mul hx0
          rcases isQuotForm_of_dvd U hx_hom hx0 ⟨p, mul_comm p y⟩ with ⟨dy, _, hy_hom⟩
          have hdeg : dp + dy = dx := by
            have h1 := (isQuotForm_iff_quotHomogComp U dx (p * y)).mp hx_hom
            have h2 : IsQuotForm U (dp + dy) (p * y) := by
              rcases hp_hom with ⟨fp, hfp, hfp_eq⟩
              rcases hy_hom with ⟨fy, hfy, hfy_eq⟩
              exact ⟨fp * fy, hfp.mul hfy, by rw [map_mul, hfp_eq, hfy_eq]⟩
            by_contra hne
            exact hx0 (isQuotForm_eq_zero_of_ne U hne h2 hx_hom)
          have hyJ : y ∈ J := (hJ_prime.mem_or_mem hxJ).resolve_left hp_nJ
          exact ih dy (by omega) y hy_hom hy0 hyJ
        exact hno dF F hF_hom hF0 hF_J
      have hJ_prop : ∀ y ∈ J, (∀ k < dp, quotHomogComp U k y = 0) ∧ quotHomogComp U dp y ∈ A := by
        intro y hy
        change y ∈ Ideal.span (A.val.toRingHom '' (q : Set A)) at hy
        refine Submodule.span_induction
          (p := fun y _ => (∀ k < dp, quotHomogComp U k y = 0) ∧ quotHomogComp U dp y ∈ A)
          ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨a, ha, rfl⟩
          have hdvd : p ∣ a.val := Ideal.mem_span_singleton.mp ha
          refine ⟨fun k hk => ?_, hA_homog dp a.val a.property⟩
          by_contra hk0
          have hdvd_k : p ∣ quotHomogComp U k a.val := quotHomogComp_dvd_of_homog U hp_hom hdvd k
          rcases hdvd_k with ⟨r, hr⟩
          have hk_hom : IsQuotForm U k (quotHomogComp U k a.val) :=
            (isQuotForm_iff_quotHomogComp U k _).mpr (by
              rcases Ideal.Quotient.mk_surjective a.val with ⟨f, hf⟩
              change quotHomogComp U k (quotHomogComp U k a.val) = quotHomogComp U k a.val
              rw [← hf]
              change quotHomogComp U k (quotHomogComp U k (U.quotMap f)) = quotHomogComp U k (U.quotMap f)
              rw [quotHomogComp_quotMap, quotHomogComp_quotMap,
                MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.homogeneousComponent_isHomogeneous k f),
                if_pos rfl])
          rcases isQuotForm_of_dvd U hk_hom hk0 ⟨p, hr.trans (mul_comm p r)⟩ with ⟨dr, _, hr_hom⟩
          have hpr_hom : IsQuotForm U (dp + dr) (p * r) := by
            rcases hp_hom with ⟨fp, hfp, hfp_eq⟩
            rcases hr_hom with ⟨fr, hfr, hfr_eq⟩
            exact ⟨fp * fr, hfp.mul hfr, by rw [map_mul, hfp_eq, hfr_eq]⟩
          have hne : dp + dr ≠ k := by omega
          exact hk0 (hr ▸ isQuotForm_eq_zero_of_ne U hne hpr_hom (hr ▸ hk_hom))
        · exact ⟨fun k _ => map_zero _, by rw [map_zero]; exact A.zero_mem⟩
        · rintro x₁ x₂ _ _ ⟨h1lt, h1eq⟩ ⟨h2lt, h2eq⟩
          exact ⟨fun k hk => by rw [map_add, h1lt k hk, h2lt k hk, add_zero],
            by rw [map_add]; exact A.add_mem h1eq h2eq⟩
        · rintro r x _ ⟨hxlt, hxeq⟩
          refine ⟨fun k hk => ?_, ?_⟩
          · rw [smul_eq_mul, quotHomogComp_mul]
            refine Finset.sum_eq_zero fun ij hij => ?_
            rw [Finset.mem_antidiagonal] at hij
            rw [hxlt ij.2 (by omega), mul_zero]
          · rw [smul_eq_mul, quotHomogComp_mul]
            have hsum : ∑ ij ∈ Finset.antidiagonal dp,
                quotHomogComp U ij.1 r * quotHomogComp U ij.2 x =
                quotHomogComp U 0 r * quotHomogComp U dp x := by
              rw [Finset.sum_eq_single (0, dp)]
              · intro ij hij hne
                rw [Finset.mem_antidiagonal] at hij
                have hlt : ij.2 < dp := by
                  by_contra hge
                  have heq2 : ij.2 = dp := by omega
                  have heq1 : ij.1 = 0 := by omega
                  exact hne (Prod.ext heq1 heq2)
                rw [hxlt ij.2 hlt, mul_zero]
              · intro hnot
                exact absurd (Finset.mem_antidiagonal.mpr (zero_add dp)) hnot
            rw [hsum]
            have hr0 : IsQuotForm U 0 (quotHomogComp U 0 r) := by
              rcases Ideal.Quotient.mk_surjective r with ⟨f, rfl⟩
              exact ⟨MvPolynomial.homogeneousComponent 0 f,
                MvPolynomial.homogeneousComponent_isHomogeneous 0 f, rfl⟩
            rcases (isQuotForm_zero_iff U _).mp hr0 with ⟨c, hc⟩
            rw [← hc]
            exact A.mul_mem (A.algebraMap_mem c) hxeq
      have hp_comp := (hJ_prop p hp_J).2
      rwa [(isQuotForm_iff_quotHomogComp U dp p).mp hp_hom] at hp_comp
    have h_dvd_mem : ∀ F ∈ A, F ≠ 0 → (∃ dF, IsQuotForm U dF F) →
        ∀ P : U.quotRing, P ≠ 0 → (∃ dP, IsQuotForm U dP P) → P ∣ F → P ∈ A := by
      intro F hFA hF0 hF_hom P
      refine UniqueFactorizationMonoid.induction_on_prime P
        (fun h => absurd rfl h) ?_ ?_
      · intro u hu _ _ _
        rcases (isUnit_quotRing_iff U u).mp hu with ⟨c, _, rfl⟩
        exact A.algebraMap_mem c
      · intro a b ha0 hb ih hba0 ⟨d_ba, hba_hom⟩ hdvd
        rcases isQuotForm_of_dvd U hba_hom hba0 ⟨a, rfl⟩ with ⟨db, _, hb_hom⟩
        rcases isQuotForm_of_dvd U hba_hom hba0 ⟨b, mul_comm b a⟩ with ⟨da, _, ha_hom⟩
        have hbA : b ∈ A :=
          h_irred_mem b hb.irreducible db hb_hom F hFA hF0 hF_hom (dvd_trans (dvd_mul_right b a) hdvd)
        have haA : a ∈ A :=
          ih ha0 ⟨da, ha_hom⟩ (dvd_trans (dvd_mul_left a b) hdvd)
        exact A.mul_mem hbA haA
    intro F P Q hFA hF0 hPQ ⟨dF, hF_hom⟩
    have hP0 : P ≠ 0 := left_ne_zero_of_mul (hPQ ▸ hF0)
    have hQ0 : Q ≠ 0 := right_ne_zero_of_mul (hPQ ▸ hF0)
    rcases isQuotForm_of_dvd U hF_hom hF0 ⟨Q, hPQ⟩ with ⟨dP, _, hP_hom⟩
    rcases isQuotForm_of_dvd U hF_hom hF0 ⟨P, hPQ.trans (mul_comm P Q)⟩ with ⟨dQ, _, hQ_hom⟩
    exact ⟨h_dvd_mem F hFA hF0 ⟨dF, hF_hom⟩ P hP0 ⟨dP, hP_hom⟩ ⟨Q, hPQ⟩,
      h_dvd_mem F hFA hF0 ⟨dF, hF_hom⟩ Q hQ0 ⟨dQ, hQ_hom⟩ ⟨P, hPQ.trans (mul_comm P Q)⟩⟩
  · -- (c) Dimension bound on `A_r`: `finrank K A_r ≤ (D + r).choose r`
    intro r A_r
    obtain ⟨nZ, z, degz, hnZ, hz_mem, _, hz_span⟩ := exists_gradedSubspace_basis Z_hat
    have hnZ_le : nZ ≤ D := hnZ ▸ hZ_hat_norm
    let S_r : Finset U.quotRing :=
      (finSumLeFinset nZ r).image (fun α => ∏ j : Fin nZ, U.quotMap (z j) ^ α j)
    have hA_r_le : A_r ≤ Submodule.span K (S_r : Set U.quotRing) := by
      intro x hx
      rcases hx with ⟨hxA, hx_deg⟩
      have hx_sum : x = ∑ k ∈ Finset.range (r + 1), quotHomogComp U k x := by
        refine Submodule.span_induction
          (p := fun y _ => y = ∑ k ∈ Finset.range (r + 1), quotHomogComp U k y)
          ?_ (by simp)
          (fun a b _ _ ha hb => by simp_rw [map_add, Finset.sum_add_distrib]; rw [← ha, ← hb])
          (fun c a _ ha => by simp_rw [map_smul, ← Finset.smul_sum]; rw [← ha]) hx_deg
        rintro F ⟨dF, hdF_le, hF_hom⟩
        rw [Finset.sum_eq_single dF]
        · exact ((isQuotForm_iff_quotHomogComp U dF F).mp hF_hom).symm
        · intro k _ hne
          rw [quotHomogComp_of_isQuotForm U hF_hom, if_neg (Ne.symm hne)]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hdF_le)) hnot
      rw [hx_sum]
      refine Submodule.sum_mem _ fun k hk => ?_
      have hk_le : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rcases hxA with ⟨f, hfZ, rfl⟩
      change quotHomogComp U k (U.quotMap f) ∈ Submodule.span K (S_r : Set U.quotRing)
      rw [quotHomogComp_quotMap]
      have hZ_alg : Z_hat.subalgebra = Algebra.adjoin K (Set.range z) := by
        rw [GradedSubspace.subalgebra, ← hz_span, algebra_adjoin_span_eq]
      rw [hZ_alg, Algebra.adjoin_range_eq_range_aeval] at hfZ
      rcases hfZ with ⟨P, rfl⟩
      rw [P.as_sum, map_sum, map_sum, map_sum]
      refine Submodule.sum_mem _ fun α _ => ?_
      rw [MvPolynomial.monomial_eq, map_mul]
      change U.quotMap (MvPolynomial.homogeneousComponent k
        (MvPolynomial.aeval z (MvPolynomial.C (P.coeff α)) *
          MvPolynomial.aeval z (α.prod fun n e => MvPolynomial.X n ^ e))) ∈ _
      rw [MvPolynomial.aeval_C, Finsupp.prod, map_prod]
      have hprod_hom : (∏ j ∈ α.support,
          MvPolynomial.aeval z ((MvPolynomial.X j : MvPolynomial (Fin nZ) K) ^ α j)).IsHomogeneous
          (∑ j ∈ α.support, α j * ((degz j).val + 1)) := by
        have hterm : ∀ j ∈ α.support,
            (MvPolynomial.aeval z ((MvPolynomial.X j : MvPolynomial (Fin nZ) K) ^ α j)).IsHomogeneous
              (α j * ((degz j).val + 1)) := by
          intro j _
          rw [map_pow, MvPolynomial.aeval_X]
          simpa [Nat.mul_comm] using (Z_hat.isHomogeneous (degz j) (z j) (hz_mem j)).pow (α j)
        exact MvPolynomial.IsHomogeneous.prod α.support
          (fun j => MvPolynomial.aeval z ((MvPolynomial.X j : MvPolynomial (Fin nZ) K) ^ α j))
          (fun j => α j * ((degz j).val + 1)) hterm
      have hterm_hom : (algebraMap K (MvPolynomial (Fin N) K) (P.coeff α) *
          ∏ j ∈ α.support, MvPolynomial.aeval z ((MvPolynomial.X j : MvPolynomial (Fin nZ) K) ^ α j)).IsHomogeneous
          (∑ j ∈ α.support, α j * ((degz j).val + 1)) := by
        simpa using (MvPolynomial.isHomogeneous_C (Fin N) (P.coeff α)).mul hprod_hom
      rw [MvPolynomial.homogeneousComponent_of_mem hterm_hom]
      split_ifs with hdeg
      · rw [map_mul, AlgHom.commutes, ← Algebra.smul_def]
        refine Submodule.smul_mem _ _ ?_
        have hprod_eq : U.quotMap (∏ j ∈ α.support,
            MvPolynomial.aeval z ((MvPolynomial.X j : MvPolynomial (Fin nZ) K) ^ α j)) =
            ∏ j : Fin nZ, U.quotMap (z j) ^ α j := by
          rw [map_prod]
          calc ∏ j ∈ α.support, U.quotMap (MvPolynomial.aeval z ((MvPolynomial.X j : MvPolynomial (Fin nZ) K) ^ α j))
              = ∏ j ∈ α.support, U.quotMap (z j) ^ α j :=
                Finset.prod_congr rfl fun j _ => by rw [map_pow, MvPolynomial.aeval_X, map_pow]
            _ = ∏ j : Fin nZ, U.quotMap (z j) ^ α j :=
                Finset.prod_subset (Finset.subset_univ α.support) fun j _ hj => by
                  rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
        rw [hprod_eq]
        refine Submodule.subset_span ?_
        rw [Finset.mem_coe]
        refine Finset.mem_image.mpr ⟨fun j => α j, ?_, rfl⟩
        rw [mem_finSumLeFinset]
        have hle_sum : ∑ j : Fin nZ, α j ≤ ∑ j ∈ α.support, α j * ((degz j).val + 1) := by
          rw [← Finset.sum_subset (Finset.subset_univ α.support)
            (fun j _ hj => Finsupp.notMem_support_iff.mp hj)]
          exact Finset.sum_le_sum fun j _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        omega
      · rw [map_zero]; exact Submodule.zero_mem _
    haveI hS_fd : FiniteDimensional K (Submodule.span K (S_r : Set U.quotRing)) :=
      FiniteDimensional.span_of_finite K (Finset.finite_toSet S_r)
    have hA_r_fd : FiniteDimensional K A_r :=
      FiniteDimensional.of_injective (Submodule.inclusion hA_r_le)
        (Submodule.inclusion_injective hA_r_le)
    refine ⟨hA_r_fd, ?_⟩
    calc Module.finrank K A_r
        ≤ Module.finrank K (Submodule.span K (S_r : Set U.quotRing)) :=
          Submodule.finrank_mono hA_r_le
      _ ≤ S_r.card := by
          simpa using finrank_span_le_card (S_r : Set U.quotRing)
      _ ≤ (finSumLeFinset nZ r).card := Finset.card_image_le
      _ = (nZ + r).choose r := card_finSumLeFinset nZ r
      _ ≤ (D + r).choose r := Nat.choose_le_choose r (Nat.add_le_add_right hnZ_le r)

/-- **Lemma 2.4(i) (General Evaluation Lifting)**: Wrapper around `OS24Theorem (4)` lifting
dimension bounds from Zariski-dense graded quotients. -/
theorem eval_lifting_general {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N d e m D : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d) (hde : d ≤ e)
    (hOS24 : OS24Theorem) {B : StrengthFn e} (hB : IsAHSufficient e B)
    {U : GradedSubspace K N e} {V : QuotGradedSubspace U} (b : BasisLift V m)
    (hV : V.IsLiftedStrong B)
    (ℱ : Finset U.quotRing) (𝒮 : Set (Fin m → K))
    (hℱ : ∀ F ∈ ℱ, ∃ dF, dF ≤ d ∧ IsQuotForm U dF F)
    (hDense : IsZariskiDense K m 𝒮)
    (hBound : ∀ α ∈ 𝒮,
      Module.finrank K (Submodule.span K ((gradedQuotMap U b α) '' (ℱ : Set U.quotRing))) ≤ D) :
    Module.finrank K (Submodule.span K (ℱ : Set U.quotRing)) ≤
      d ^ 2 * (1 + d) ^ (2 * m + 2) * D *
        (∏ i : Fin e, (i.val + 1) ^ (U.dimSeq i)) *
        (∏ j : Fin m, ((b.deg j).val + 1)) := by
  rcases hOS24.2 with ⟨_, _, _, _, _, _, _, hLift⟩
  exact hLift K N d e m D hN hd hde B hB U V b hV ℱ 𝒮 hℱ hDense hBound

/-! ## 5. Absolute Irreducibility and Subalgebra Monotonicity (`Lemma 2.5`) -/

private lemma quotHomogComp_zero_of_mem_ideal {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} {V : QuotGradedSubspace U} {r : U.quotRing}
    (hr : r ∈ V.ideal) : quotHomogComp U 0 r = 0 := by
  rw [QuotGradedSubspace.ideal] at hr
  refine Submodule.span_induction (p := fun x _ => quotHomogComp U 0 x = 0) ?_ (map_zero _)
    (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
    (fun a x _ hx => by
      rw [smul_eq_mul, quotHomogComp_mul]
      simp [hx]) hr
  intro x hx
  change x ∈ ⨆ i : Fin e, V.piece i at hx
  refine Submodule.iSup_induction (motive := fun y => quotHomogComp U 0 y = 0)
    (p := V.piece) hx ?_ (map_zero _)
    (fun _ _ ha hb => by rw [map_add, ha, hb, add_zero])
  intro i y hy
  rw [quotHomogComp_of_isQuotForm U (V.isQuotForm i y hy)]
  simp

private lemma subalgebra_decompose_ideal {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} {V : QuotGradedSubspace U} {x : U.quotRing}
    (hx : x ∈ V.subalgebra) : ∃ c : K, x - algebraMap K U.quotRing c ∈ V.ideal := by
  refine Algebra.adjoin_induction
    (p := fun y _ => ∃ c : K, y - algebraMap K U.quotRing c ∈ V.ideal) ?_ ?_ ?_ ?_ hx
  · intro y hy
    refine ⟨0, ?_⟩
    rw [map_zero, sub_zero]
    exact Ideal.subset_span hy
  · intro c
    exact ⟨c, by rw [sub_self]; exact Ideal.zero_mem _⟩
  · rintro a b _ _ ⟨ca, ha⟩ ⟨cb, hb⟩
    refine ⟨ca + cb, ?_⟩
    have heq : a + b - algebraMap K U.quotRing (ca + cb) =
        (a - algebraMap K U.quotRing ca) + (b - algebraMap K U.quotRing cb) := by
      rw [map_add]; ring
    rw [heq]
    exact Ideal.add_mem _ ha hb
  · rintro a b _ _ ⟨ca, ha⟩ ⟨cb, hb⟩
    refine ⟨ca * cb, ?_⟩
    have heq : a * b - algebraMap K U.quotRing (ca * cb) =
        (a - algebraMap K U.quotRing ca) * b +
        algebraMap K U.quotRing ca * (b - algebraMap K U.quotRing cb) := by
      rw [map_mul]; ring
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_left _ _ hb)

private lemma mem_ideal_of_mem_subalgebra_of_pos_deg {K : Type} [Field K] {N e d : ℕ}
    {U : GradedSubspace K N e} {V : QuotGradedSubspace U} {F : U.quotRing}
    (hd : 1 ≤ d) (hF : IsQuotForm U d F) (hsub : F ∈ V.subalgebra) : F ∈ V.ideal := by
  rcases subalgebra_decompose_ideal hsub with ⟨c, hc⟩
  have h0 := quotHomogComp_zero_of_mem_ideal hc
  rw [map_sub, quotHomogComp_of_isQuotForm U hF, ite_eq_right (fun h => by omega)] at h0
  have hc0 : quotHomogComp U 0 (algebraMap K U.quotRing c) = algebraMap K U.quotRing c :=
    (isQuotForm_iff_quotHomogComp U 0 _).mp ((isQuotForm_zero_iff U _).mpr ⟨c, rfl⟩)
  rw [hc0, zero_sub, neg_eq_zero] at h0
  rwa [h0, sub_zero] at hc

private lemma isAbsIrredOverFrac_of_baseEquiv {K : Type} [Field K] {m m₁ m' : ℕ}
    (e_base : MvPolynomial (Fin m) K ≃ₐ[K] MvPolynomial (Fin m₁) K)
    (P : MvPolynomial (Fin m ⊕ Fin m') K) :
    let e_ext : MvPolynomial (Fin m ⊕ Fin m') K ≃ₐ[K] MvPolynomial (Fin m₁ ⊕ Fin m') K :=
      AlgEquiv.ofAlgHom
        (MvPolynomial.aeval (Sum.elim (fun i => MvPolynomial.rename Sum.inl (e_base (MvPolynomial.X i)))
          (fun j => MvPolynomial.X (Sum.inr j))))
        (MvPolynomial.aeval (Sum.elim (fun i => MvPolynomial.rename Sum.inl (e_base.symm (MvPolynomial.X i)))
          (fun j => MvPolynomial.X (Sum.inr j))))
        (by
          apply MvPolynomial.algHom_ext
          rintro (i | j)
          · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Sum.elim_inl, AlgHom.id_apply]
            have hcomp : (MvPolynomial.aeval (Sum.elim
                (fun i => MvPolynomial.rename Sum.inl (e_base (MvPolynomial.X i)))
                (fun j : Fin m' => MvPolynomial.X (Sum.inr j)))).comp
                (MvPolynomial.rename (R := K) Sum.inl) =
                (MvPolynomial.rename (R := K) Sum.inl).comp e_base.toAlgHom := by
              apply MvPolynomial.algHom_ext; intro k; simp
            rw [← AlgHom.comp_apply, hcomp]
            simp
          · simp)
        (by
          apply MvPolynomial.algHom_ext
          rintro (i | j)
          · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Sum.elim_inl, AlgHom.id_apply]
            have hcomp : (MvPolynomial.aeval (Sum.elim
                (fun i => MvPolynomial.rename Sum.inl (e_base.symm (MvPolynomial.X i)))
                (fun j : Fin m' => MvPolynomial.X (Sum.inr j)))).comp
                (MvPolynomial.rename (R := K) Sum.inl) =
                (MvPolynomial.rename (R := K) Sum.inl).comp e_base.symm.toAlgHom := by
              apply MvPolynomial.algHom_ext; intro k; simp
            rw [← AlgHom.comp_apply, hcomp]
            simp
          · simp)
    IsAbsIrredOverFrac P → IsAbsIrredOverFrac (e_ext P) := by
  intro e_ext hP
  let F := FractionRing (MvPolynomial (Fin m) K)
  let F₁ := FractionRing (MvPolynomial (Fin m₁) K)
  let e_frac : F ≃+* F₁ := IsFractionRing.ringEquivOfRingEquiv e_base.toRingEquiv
  let e_ac : AlgebraicClosure F ≃+* AlgebraicClosure F₁ :=
    IsAlgClosure.equivOfEquiv (AlgebraicClosure F) (AlgebraicClosure F₁) e_frac
  let e_poly : MvPolynomial (Fin m') (AlgebraicClosure F) ≃+*
      MvPolynomial (Fin m') (AlgebraicClosure F₁) :=
    MvPolynomial.mapEquiv (Fin m') e_ac
  have hcomm : ∀ Q : MvPolynomial (Fin m ⊕ Fin m') K,
      e_poly (MvPolynomial.map (algebraMap F (AlgebraicClosure F))
        (toFieldPoly (algebraMap (MvPolynomial (Fin m) K) F) Q)) =
      MvPolynomial.map (algebraMap F₁ (AlgebraicClosure F₁))
        (toFieldPoly (algebraMap (MvPolynomial (Fin m₁) K) F₁) (e_ext Q)) := by
    intro Q
    let φ₁ : MvPolynomial (Fin m ⊕ Fin m') K →+* MvPolynomial (Fin m') (AlgebraicClosure F₁) :=
      e_poly.toRingHom.comp ((MvPolynomial.map (algebraMap F (AlgebraicClosure F))).comp
        (toFieldPoly (algebraMap (MvPolynomial (Fin m) K) F)))
    let φ₂ : MvPolynomial (Fin m ⊕ Fin m') K →+* MvPolynomial (Fin m') (AlgebraicClosure F₁) :=
      ((MvPolynomial.map (algebraMap F₁ (AlgebraicClosure F₁))).comp
        (toFieldPoly (algebraMap (MvPolynomial (Fin m₁) K) F₁))).comp e_ext.toRingHom
    change φ₁ Q = φ₂ Q
    have hEq : φ₁ = φ₂ := by
      apply MvPolynomial.ringHom_ext
      · intro c
        have hc : e_ext (MvPolynomial.C c) = MvPolynomial.C c := AlgEquiv.commutes e_ext c
        have h1 : e_ac (algebraMap F (AlgebraicClosure F)
            (algebraMap (MvPolynomial (Fin m) K) F (MvPolynomial.C c))) =
            algebraMap F₁ (AlgebraicClosure F₁)
            (e_frac (algebraMap (MvPolynomial (Fin m) K) F (MvPolynomial.C c))) :=
          IsAlgClosure.equivOfEquiv_algebraMap _ _ e_frac _
        have h2 : e_frac (algebraMap (MvPolynomial (Fin m) K) F (MvPolynomial.C c)) =
            algebraMap (MvPolynomial (Fin m₁) K) F₁ (e_base (MvPolynomial.C c)) :=
          IsLocalization.ringEquivOfRingEquiv_eq _ _
        simp only [φ₁, φ₂, RingHom.comp_apply, e_poly, MvPolynomial.mapEquiv_apply,
          RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, toFieldPoly, MvPolynomial.eval₂Hom_C,
          MvPolynomial.map_C]
        change MvPolynomial.C (e_ac (algebraMap F (AlgebraicClosure F)
            (algebraMap (MvPolynomial (Fin m) K) F (MvPolynomial.C c)))) =
          MvPolynomial.map (algebraMap F₁ (AlgebraicClosure F₁))
            (toFieldPoly (algebraMap (MvPolynomial (Fin m₁) K) F₁) (e_ext (MvPolynomial.C c)))
        rw [hc, h1, h2]
        simp [toFieldPoly]
        exact AlgEquiv.commutes e_base c
      · rintro (i | j)
        · have h1 : e_ac (algebraMap F (AlgebraicClosure F)
              (algebraMap (MvPolynomial (Fin m) K) F (MvPolynomial.X i))) =
              algebraMap F₁ (AlgebraicClosure F₁)
              (e_frac (algebraMap (MvPolynomial (Fin m) K) F (MvPolynomial.X i))) :=
            IsAlgClosure.equivOfEquiv_algebraMap _ _ e_frac _
          have h2 : e_frac (algebraMap (MvPolynomial (Fin m) K) F (MvPolynomial.X i)) =
              algebraMap (MvPolynomial (Fin m₁) K) F₁ (e_base (MvPolynomial.X i)) :=
            IsLocalization.ringEquivOfRingEquiv_eq _ _
          have h3 : (MvPolynomial.map (algebraMap F₁ (AlgebraicClosure F₁))).comp
              ((toFieldPoly (m := m') (algebraMap (MvPolynomial (Fin m₁) K) F₁)).comp
                (MvPolynomial.rename (R := K) (Sum.inl : Fin m₁ → Fin m₁ ⊕ Fin m')).toRingHom) =
              MvPolynomial.C.comp ((algebraMap F₁ (AlgebraicClosure F₁)).comp
                (algebraMap (MvPolynomial (Fin m₁) K) F₁)) := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp [toFieldPoly]
            · intro k; simp [toFieldPoly]
          have h4 := RingHom.congr_fun h3 (e_base (MvPolynomial.X i))
          have hLHS : φ₁ (MvPolynomial.X (Sum.inl i)) =
              MvPolynomial.C (e_ac (algebraMap F (AlgebraicClosure F)
                (algebraMap (MvPolynomial (Fin m) K) F (MvPolynomial.X i)))) := by
            simp [φ₁, e_poly, toFieldPoly]
          have hRHS : φ₂ (MvPolynomial.X (Sum.inl i)) =
              MvPolynomial.map (algebraMap F₁ (AlgebraicClosure F₁))
                (toFieldPoly (algebraMap (MvPolynomial (Fin m₁) K) F₁)
                  (MvPolynomial.rename Sum.inl (e_base (MvPolynomial.X i)))) := by
            simp [φ₂, e_ext]
          rw [hLHS, hRHS, h1, h2]
          simpa using h4.symm
        · simp [φ₁, φ₂, toFieldPoly, e_poly, e_ext]
    exact RingHom.congr_fun hEq Q
  change Irreducible (MvPolynomial.map (algebraMap F₁ (AlgebraicClosure F₁))
    (toFieldPoly (algebraMap (MvPolynomial (Fin m₁) K) F₁) (e_ext P)))
  rw [← hcomm P]
  exact (MulEquiv.irreducible_iff e_poly.toMulEquiv).mpr hP

/-- **Lemma 2.5(1)**: Characterization of `IsAbsIrredOver V F` via any `B`-hull `V' = V ⊕ X`
containing `F` (from `GOSTheorem (3)`). -/
theorem isAbsIrredOver_iff_hull {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e d m m' : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d) (hde : d ≤ e)
    (hGOS : GOSTheorem) {B : StrengthFn e} (hB : IsAHSufficient e B)
    {U : GradedSubspace K N e} {V V' : QuotGradedSubspace U} (b : BasisLift V m)
    (hLe : V.Le V') (hV' : V'.IsLiftedStrong B)
    (y : Fin m' → U.quotRing) (degy : Fin m' → Fin e)
    (hy_mem : ∀ j, y j ∈ V'.piece (degy j))
    (hy_li : LinearIndependent K (Sum.elim (fun i => U.quotMap (b.poly i)) y))
    (hy_span : Submodule.span K (Set.range (Sum.elim (fun i => U.quotMap (b.poly i)) y)) =
      V'.toSubmodule)
    {F : U.quotRing} (hF_hom : IsQuotForm U d F) (hF_nid : F ∉ V.ideal)
    (P_rep : MvPolynomial (Fin m ⊕ Fin m') K)
    (hP_rep : MvPolynomial.aeval (Sum.elim (fun i => U.quotMap (b.poly i)) y) P_rep = F) :
    IsAbsIrredOver V F ↔ IsAbsIrredOverFrac P_rep := by
  classical
  have hV : V.IsLiftedStrong B := isLiftedStrong_of_le hB.1 hLe hV'
  have hF_nsub : F ∉ V.subalgebra := fun hsub =>
    hF_nid (mem_ideal_of_mem_subalgebra_of_pos_deg hd hF_hom hsub)
  constructor
  · intro hAbs
    by_contra hNot
    have hGOS3 := (hGOS.2.2.1 K N e m d hN (le_trans hd hde) hd hde B hB U V b hV F hF_hom).2.2.2
      V' m' y degy P_rep hLe hV' hy_mem hy_li hy_span hP_rep
    have hRed := hGOS3.1 hF_nsub hNot
    have hIrr := hAbs.2 m b
    rcases forGeneral_exists (forGeneral_and hIrr hRed) with ⟨α, h1, h2⟩
    exact h2 h1
  · intro hIrrFrac
    refine ⟨hF_nid, fun m₁ b₁ => ?_⟩
    let v : Fin m → U.quotRing := fun i => U.quotMap (b.poly i)
    let v₁ : Fin m₁ → U.quotRing := fun k => U.quotMap (b₁.poly k)
    let vSub : Fin m → V.toSubmodule :=
      fun i => ⟨v i, Submodule.mem_iSup_of_mem (b.deg i) (b.mem_piece i)⟩
    let v₁Sub : Fin m₁ → V.toSubmodule :=
      fun k => ⟨v₁ k, Submodule.mem_iSup_of_mem (b₁.deg k) (b₁.mem_piece k)⟩
    have hv_li : LinearIndependent K vSub :=
      LinearIndependent.of_comp V.toSubmodule.subtype b.linIndep
    have hv₁_li : LinearIndependent K v₁Sub :=
      LinearIndependent.of_comp V.toSubmodule.subtype b₁.linIndep
    have hv_sp : ⊤ ≤ Submodule.span K (Set.range vSub) := by
      intro x _
      have hx : (x : U.quotRing) ∈ Submodule.span K (Set.range v) := by
        rw [b.span_eq]; exact x.property
      have hmap : Submodule.map V.toSubmodule.subtype (Submodule.span K (Set.range vSub)) =
          Submodule.span K (Set.range v) := by
        rw [Submodule.map_span, ← Set.range_comp]; rfl
      rw [← hmap] at hx
      rcases hx with ⟨z, hz, hzx⟩
      have : z = x := Subtype.ext hzx
      exact this ▸ hz
    have hv₁_sp : ⊤ ≤ Submodule.span K (Set.range v₁Sub) := by
      intro x _
      have hx : (x : U.quotRing) ∈ Submodule.span K (Set.range v₁) := by
        rw [b₁.span_eq]; exact x.property
      have hmap : Submodule.map V.toSubmodule.subtype (Submodule.span K (Set.range v₁Sub)) =
          Submodule.span K (Set.range v₁) := by
        rw [Submodule.map_span, ← Set.range_comp]; rfl
      rw [← hmap] at hx
      rcases hx with ⟨z, hz, hzx⟩
      have : z = x := Subtype.ext hzx
      exact this ▸ hz
    let B0 : Module.Basis (Fin m) K V.toSubmodule := Module.Basis.mk hv_li hv_sp
    let B1 : Module.Basis (Fin m₁) K V.toSubmodule := Module.Basis.mk hv₁_li hv₁_sp
    have hB0_eq : ∀ i, B0 i = vSub i := fun i => Module.Basis.mk_apply hv_li hv_sp i
    have hB1_eq : ∀ k, B1 k = v₁Sub k := fun k => Module.Basis.mk_apply hv₁_li hv₁_sp k
    have hv_in_v₁ : ∀ i : Fin m,
        v i = ∑ k : Fin m₁, (B1.repr (B0 i)) k • v₁ k := by
      intro i
      have h1 := (B1.sum_repr (B0 i)).symm
      have h2 := congrArg Subtype.val h1
      simpa [hB0_eq, hB1_eq, vSub, v₁Sub] using h2
    have hv₁_in_v : ∀ k : Fin m₁,
        v₁ k = ∑ i : Fin m, (B0.repr (B1 k)) i • v i := by
      intro k
      have h1 := (B0.sum_repr (B1 k)).symm
      have h2 := congrArg Subtype.val h1
      simpa [hB0_eq, hB1_eq, vSub, v₁Sub] using h2
    let f_fwd : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m₁) K :=
      MvPolynomial.aeval fun i =>
        ∑ k : Fin m₁, MvPolynomial.C ((B1.repr (B0 i)) k) * MvPolynomial.X k
    let f_bwd : MvPolynomial (Fin m₁) K →ₐ[K] MvPolynomial (Fin m) K :=
      MvPolynomial.aeval fun k =>
        ∑ i : Fin m, MvPolynomial.C ((B0.repr (B1 k)) i) * MvPolynomial.X i
    have h_bwd_fwd : f_bwd.comp f_fwd = AlgHom.id K _ := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, AlgHom.id_apply, f_fwd, f_bwd, MvPolynomial.aeval_X,
        map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hcoef : ∀ j : Fin m,
          ∑ k : Fin m₁, (B1.repr (B0 i)) k * (B0.repr (B1 k)) j =
            if i = j then 1 else 0 := by
        intro j
        have hsum : B0.repr (B0 i) =
            ∑ k : Fin m₁, (B1.repr (B0 i)) k • B0.repr (B1 k) := by
          conv_lhs => rw [← B1.sum_repr (B0 i)]
          exact (map_sum B0.repr.toLinearMap _ _).trans
            (Finset.sum_congr rfl fun k _ => map_smul B0.repr.toLinearMap _ _)
        have happ := congrArg (Finsupp.applyAddHom j) hsum
        rw [map_sum] at happ
        change (B0.repr (B0 i)) j =
            ∑ k : Fin m₁, ((B1.repr (B0 i)) k • B0.repr (B1 k)) j at happ
        rw [B0.repr_self, Finsupp.single_apply] at happ
        simpa [Finsupp.smul_apply, smul_eq_mul] using happ.symm
      have hsimp : ∀ j : Fin m,
          ∑ k : Fin m₁, MvPolynomial.C ((B1.repr (B0 i)) k) *
            (MvPolynomial.C ((B0.repr (B1 k)) j) * MvPolynomial.X j) =
          if i = j then MvPolynomial.X j else 0 := by
        intro j
        have h1 : ∑ k : Fin m₁, MvPolynomial.C ((B1.repr (B0 i)) k) *
            (MvPolynomial.C ((B0.repr (B1 k)) j) * MvPolynomial.X j) =
            MvPolynomial.C (∑ k : Fin m₁, (B1.repr (B0 i)) k * (B0.repr (B1 k)) j) *
              MvPolynomial.X j := by
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by rw [map_mul, mul_assoc]
        rw [h1, hcoef j]
        split_ifs <;> simp
      simp_rw [hsimp]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    have h_fwd_bwd : f_fwd.comp f_bwd = AlgHom.id K _ := by
      apply MvPolynomial.algHom_ext
      intro k
      simp only [AlgHom.comp_apply, AlgHom.id_apply, f_bwd, f_fwd, MvPolynomial.aeval_X,
        map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hcoef : ∀ l : Fin m₁,
          ∑ i : Fin m, (B0.repr (B1 k)) i * (B1.repr (B0 i)) l =
            if k = l then 1 else 0 := by
        intro l
        have hsum : B1.repr (B1 k) =
            ∑ i : Fin m, (B0.repr (B1 k)) i • B1.repr (B0 i) := by
          conv_lhs => rw [← B0.sum_repr (B1 k)]
          exact (map_sum B1.repr.toLinearMap _ _).trans
            (Finset.sum_congr rfl fun i _ => map_smul B1.repr.toLinearMap _ _)
        have happ := congrArg (Finsupp.applyAddHom l) hsum
        rw [map_sum] at happ
        change (B1.repr (B1 k)) l =
            ∑ i : Fin m, ((B0.repr (B1 k)) i • B1.repr (B0 i)) l at happ
        rw [B1.repr_self, Finsupp.single_apply] at happ
        simpa [Finsupp.smul_apply, smul_eq_mul] using happ.symm
      have hsimp : ∀ l : Fin m₁,
          ∑ i : Fin m, MvPolynomial.C ((B0.repr (B1 k)) i) *
            (MvPolynomial.C ((B1.repr (B0 i)) l) * MvPolynomial.X l) =
          if k = l then MvPolynomial.X l else 0 := by
        intro l
        have h1 : ∑ i : Fin m, MvPolynomial.C ((B0.repr (B1 k)) i) *
            (MvPolynomial.C ((B1.repr (B0 i)) l) * MvPolynomial.X l) =
            MvPolynomial.C (∑ i : Fin m, (B0.repr (B1 k)) i * (B1.repr (B0 i)) l) *
              MvPolynomial.X l := by
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_assoc]
        rw [h1, hcoef l]
        split_ifs <;> simp
      simp_rw [hsimp]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    let e_base : MvPolynomial (Fin m) K ≃ₐ[K] MvPolynomial (Fin m₁) K :=
      AlgEquiv.ofAlgHom f_fwd f_bwd h_fwd_bwd h_bwd_fwd
    let e_ext : MvPolynomial (Fin m ⊕ Fin m') K ≃ₐ[K] MvPolynomial (Fin m₁ ⊕ Fin m') K :=
      AlgEquiv.ofAlgHom
        (MvPolynomial.aeval (Sum.elim
          (fun i => MvPolynomial.rename Sum.inl (e_base (MvPolynomial.X i)))
          (fun j => MvPolynomial.X (Sum.inr j))))
        (MvPolynomial.aeval (Sum.elim
          (fun i => MvPolynomial.rename Sum.inl (e_base.symm (MvPolynomial.X i)))
          (fun j => MvPolynomial.X (Sum.inr j))))
        (by
          apply MvPolynomial.algHom_ext
          rintro (i | j)
          · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Sum.elim_inl, AlgHom.id_apply]
            have hcomp : (MvPolynomial.aeval (Sum.elim
                (fun i => MvPolynomial.rename Sum.inl (e_base (MvPolynomial.X i)))
                (fun j : Fin m' => MvPolynomial.X (Sum.inr j)))).comp
                (MvPolynomial.rename (R := K) Sum.inl) =
                (MvPolynomial.rename (R := K) Sum.inl).comp e_base.toAlgHom := by
              apply MvPolynomial.algHom_ext; intro k; simp
            rw [← AlgHom.comp_apply, hcomp]; simp
          · simp)
        (by
          apply MvPolynomial.algHom_ext
          rintro (i | j)
          · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Sum.elim_inl, AlgHom.id_apply]
            have hcomp : (MvPolynomial.aeval (Sum.elim
                (fun i => MvPolynomial.rename Sum.inl (e_base.symm (MvPolynomial.X i)))
                (fun j : Fin m' => MvPolynomial.X (Sum.inr j)))).comp
                (MvPolynomial.rename (R := K) Sum.inl) =
                (MvPolynomial.rename (R := K) Sum.inl).comp e_base.symm.toAlgHom := by
              apply MvPolynomial.algHom_ext; intro k; simp
            rw [← AlgHom.comp_apply, hcomp]; simp
          · simp)
    have hIrrFrac₁ : IsAbsIrredOverFrac (e_ext P_rep) :=
      isAbsIrredOverFrac_of_baseEquiv e_base P_rep hIrrFrac
    have hP_rep₁ : MvPolynomial.aeval (Sum.elim v₁ y) (e_ext P_rep) = F := by
      have hhom : (MvPolynomial.aeval (Sum.elim v₁ y)).comp e_ext.toAlgHom =
          MvPolynomial.aeval (Sum.elim v y) := by
        apply MvPolynomial.algHom_ext
        rintro (i | j)
        · rw [AlgHom.comp_apply, MvPolynomial.aeval_X, Sum.elim_inl]
          have he : e_ext.toAlgHom (MvPolynomial.X (Sum.inl i)) =
              MvPolynomial.rename Sum.inl (e_base (MvPolynomial.X i)) := by
            simp [e_ext]
          have hren : (MvPolynomial.aeval (Sum.elim v₁ y)).comp
              (MvPolynomial.rename (R := K) (Sum.inl : Fin m₁ → Fin m₁ ⊕ Fin m')) =
              MvPolynomial.aeval v₁ := by
            apply MvPolynomial.algHom_ext; intro k; simp
          rw [he, ← AlgHom.comp_apply, hren]
          have hbe : e_base (MvPolynomial.X i) =
              ∑ k : Fin m₁, MvPolynomial.C ((B1.repr (B0 i)) k) * MvPolynomial.X k := by
            simp [e_base, f_fwd]
          rw [hbe, map_sum, hv_in_v₁ i]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, ← Algebra.smul_def]
        · simp [e_ext]
      have happ := AlgHom.congr_fun hhom P_rep
      exact happ.trans hP_rep
    have hy_li₁ : LinearIndependent K (Sum.elim v₁ y) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fintype.sum_sum_type] at hc
      simp only [Sum.elim_inl, Sum.elim_inr] at hc
      have hrewrite : ∑ k : Fin m₁, c (Sum.inl k) • v₁ k =
          ∑ i : Fin m, (∑ k : Fin m₁, c (Sum.inl k) * (B0.repr (B1 k)) i) • v i := by
        simp_rw [hv₁_in_v, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_smul.symm
      rw [hrewrite] at hc
      let c' : Fin m ⊕ Fin m' → K :=
        Sum.elim (fun i => ∑ k : Fin m₁, c (Sum.inl k) * (B0.repr (B1 k)) i)
          (fun j => c (Sum.inr j))
      have hc' : ∑ s : Fin m ⊕ Fin m', c' s • Sum.elim v y s = 0 := by
        rw [Fintype.sum_sum_type]
        simpa [c'] using hc
      have hzero' := Fintype.linearIndependent_iff.mp hy_li c' hc'
      have hy_zero : ∀ j : Fin m', c (Sum.inr j) = 0 := fun j => by
        simpa [c'] using hzero' (Sum.inr j)
      have hv₁_zero : ∑ k : Fin m₁, c (Sum.inl k) • v₁ k = 0 := by
        rw [hrewrite]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hi : c' (Sum.inl i) = 0 := hzero' (Sum.inl i)
        simpa [c'] using congrArg (· • v i) hi
      have hk_zero := Fintype.linearIndependent_iff.mp b₁.linIndep (fun k => c (Sum.inl k)) hv₁_zero
      rintro (k | j)
      · exact hk_zero k
      · exact hy_zero j
    have hy_span₁ : Submodule.span K (Set.range (Sum.elim v₁ y)) = V'.toSubmodule := by
      have h1 : Set.range (Sum.elim v₁ y) = Set.range v₁ ∪ Set.range y := by
        ext x; simp [Sum.exists]
      have h2 : Set.range (Sum.elim v y) = Set.range v ∪ Set.range y := by
        ext x; simp [Sum.exists]
      rw [h1, Submodule.span_union, b₁.span_eq, ← b.span_eq, ← Submodule.span_union, ← h2]
      exact hy_span
    have hGOS3 := (hGOS.2.2.1 K N e m₁ d hN (le_trans hd hde) hd hde B hB U V b₁ hV F hF_hom).2.2.2
      V' m' y degy (e_ext P_rep) hLe hV' hy_mem hy_li₁ hy_span₁ hP_rep₁
    exact hGOS3.2 hF_nid hIrrFrac₁

private lemma exists_weightedHomog_rep {K : Type} [Field K] {N e m₁ m₂ : ℕ}
    {U : GradedSubspace K N e} {V₁ V₂ : QuotGradedSubspace U}
    (b₁ : BasisLift V₁ m₁) (b₂ : BasisLift V₂ m₂)
    (hSub : V₁.subalgebra ≤ V₂.subalgebra) (i : Fin m₁) :
    ∃ q : MvPolynomial (Fin m₂) K,
      q.IsWeightedHomogeneous (fun j => (b₂.deg j).val + 1) ((b₁.deg i).val + 1) ∧
      MvPolynomial.aeval (fun j => U.quotMap (b₂.poly j)) q = U.quotMap (b₁.poly i) := by
  classical
  let v₁ : Fin m₁ → U.quotRing := fun l => U.quotMap (b₁.poly l)
  let v₂ : Fin m₂ → U.quotRing := fun j => U.quotMap (b₂.poly j)
  let w₂ : Fin m₂ → ℕ := fun j => (b₂.deg j).val + 1
  have hv₁_mem : v₁ i ∈ V₂.subalgebra :=
    hSub (Algebra.subset_adjoin (Submodule.mem_iSup_of_mem (b₁.deg i) (b₁.mem_piece i)))
  have hV₂_alg : V₂.subalgebra = Algebra.adjoin K (Set.range v₂) := by
    rw [QuotGradedSubspace.subalgebra, ← b₂.span_eq, algebra_adjoin_span_eq]
  rw [hV₂_alg, Algebra.adjoin_range_eq_range_aeval] at hv₁_mem
  rcases hv₁_mem with ⟨q₀, hq₀⟩
  let d₁ := (b₁.deg i).val + 1
  let q : MvPolynomial (Fin m₂) K :=
    ∑ α ∈ q₀.support.filter (fun α => Finsupp.weight w₂ α = d₁),
      MvPolynomial.monomial α (q₀.coeff α)
  have hmon_hom : ∀ α : Fin m₂ →₀ ℕ,
      IsQuotForm U (Finsupp.weight w₂ α) (MvPolynomial.aeval v₂ (MvPolynomial.monomial α (q₀.coeff α))) := by
    intro α
    refine ⟨MvPolynomial.aeval b₂.poly (MvPolynomial.monomial α (q₀.coeff α)), ?_, ?_⟩
    · rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Finsupp.prod, map_prod]
      have hwt : ∑ j ∈ α.support, α j * ((b₂.deg j).val + 1) = Finsupp.weight w₂ α := by
        simp [Finsupp.weight_apply, Finsupp.sum, w₂, smul_eq_mul]
      have hprod_hom : (∏ j ∈ α.support,
          MvPolynomial.aeval b₂.poly ((MvPolynomial.X j : MvPolynomial (Fin m₂) K) ^ α j)).IsHomogeneous
          (Finsupp.weight w₂ α) := by
        rw [← hwt]
        refine MvPolynomial.IsHomogeneous.prod α.support
          (fun j => MvPolynomial.aeval b₂.poly ((MvPolynomial.X j : MvPolynomial (Fin m₂) K) ^ α j))
          (fun j => α j * ((b₂.deg j).val + 1)) fun j _ => ?_
        rw [map_pow, MvPolynomial.aeval_X]
        simpa [Nat.mul_comm] using (b₂.isHomogeneous j).pow (α j)
      simpa using (MvPolynomial.isHomogeneous_C (Fin N) (q₀.coeff α)).mul hprod_hom
    · have hcomp : U.quotMap.comp (MvPolynomial.aeval b₂.poly) = MvPolynomial.aeval v₂ := by
        apply MvPolynomial.algHom_ext; intro j; simp [v₂]
      exact AlgHom.congr_fun hcomp _
  refine ⟨q, ?_, ?_⟩
  · intro β hβ
    have hcoeff : q.coeff β = ∑ α ∈ q₀.support.filter (fun α => Finsupp.weight w₂ α = d₁),
        (MvPolynomial.monomial α (q₀.coeff α)).coeff β := by
      rw [MvPolynomial.coeff_sum]
    rw [hcoeff] at hβ
    obtain ⟨α, hα_mem, hα_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
    rw [MvPolynomial.coeff_monomial] at hα_ne
    split_ifs at hα_ne with heq
    · subst heq
      exact (Finset.mem_filter.mp hα_mem).2
    · exact absurd rfl hα_ne
  · change MvPolynomial.aeval v₂ q = v₁ i
    have hcomp_eq : quotHomogComp U d₁ (v₁ i) = v₁ i :=
      (isQuotForm_iff_quotHomogComp U d₁ (v₁ i)).mp (V₁.isQuotForm (b₁.deg i) (v₁ i) (b₁.mem_piece i))
    rw [← hcomp_eq, ← hq₀]
    conv_rhs => rw [q₀.as_sum]
    rw [map_sum, map_sum, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun α _ => ?_
    change (if Finsupp.weight w₂ α = d₁ then
      MvPolynomial.aeval v₂ (MvPolynomial.monomial α (q₀.coeff α)) else 0) =
      quotHomogComp U d₁ (MvPolynomial.aeval v₂ (MvPolynomial.monomial α (q₀.coeff α)))
    rw [quotHomogComp_of_isQuotForm U (hmon_hom α)]

private lemma gradedQuot_lift_hom {K : Type} [Field K] {N e m₁ m₂ : ℕ}
    {U : GradedSubspace K N e} {V₁ V₂ : QuotGradedSubspace U}
    (b₁ : BasisLift V₁ m₁) (b₂ : BasisLift V₂ m₂)
    (Q : Fin m₁ → MvPolynomial (Fin m₂) K)
    (hQ_wh : ∀ i, (Q i).IsWeightedHomogeneous (fun j => (b₂.deg j).val + 1) ((b₁.deg i).val + 1))
    (hQ_eval : ∀ i, MvPolynomial.aeval (fun j => U.quotMap (b₂.poly j)) (Q i) = U.quotMap (b₁.poly i))
    (γ : Fin m₂ → K) :
    let α : Fin m₁ → K := fun i => MvPolynomial.eval γ (Q i)
    ∃ Ψ : (gradedQuotSpace U b₁ α).quotRing →ₐ[K] (gradedQuotSpace U b₂ γ).quotRing,
      (∀ x : U.quotRing, Ψ (gradedQuotMap U b₁ α x) = gradedQuotMap U b₂ γ x) ∧
      (∀ (x : (gradedQuotSpace U b₁ α).quotRing) (dx : ℕ),
        IsQuotForm (gradedQuotSpace U b₁ α) dx x → IsQuotForm (gradedQuotSpace U b₂ γ) dx (Ψ x)) := by
  classical
  intro α
  let w₂ : Fin m₂ → ℕ := fun j => (b₂.deg j).val + 1
  let v₂ : Fin m₂ → U.quotRing := fun j => U.quotMap (b₂.poly j)
  have hIdeal_le : (gradedQuotSpace U b₁ α).ideal ≤ (gradedQuotSpace U b₂ γ).ideal := by
    rw [GradedSubspace.ideal, Ideal.span_le]
    intro p hp
    change p ∈ ⨆ i : Fin e, (gradedQuotSpace U b₁ α).piece i at hp
    refine Submodule.iSup_induction (motive := fun q => q ∈ (gradedQuotSpace U b₂ γ).ideal)
      (p := (gradedQuotSpace U b₁ α).piece) hp ?_ (Ideal.zero_mem _) (fun _ _ => Ideal.add_mem _)
    intro i q hq
    rcases Submodule.mem_sup.mp hq with ⟨q₁, hq₁, q₂, hq₂, rfl⟩
    refine Ideal.add_mem _ ?_ ?_
    · refine Ideal.subset_span ?_
      change q₁ ∈ ⨆ l : Fin e, (gradedQuotSpace U b₂ γ).piece l
      exact Submodule.mem_iSup_of_mem i (Submodule.mem_sup_left hq₁)
    · refine Submodule.span_induction
        (p := fun r _ => r ∈ (gradedQuotSpace U b₂ γ).ideal) ?_ (Ideal.zero_mem _)
        (fun _ _ _ _ => Ideal.add_mem _)
        (fun c x _ hx => by rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hx) hq₂
      rintro _ ⟨j, hj, rfl⟩
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change (gradedQuotSpace U b₂ γ).quotMap
        (MvPolynomial.rename Fin.castSucc (b₁.poly j) -
          MvPolynomial.C (α j) * (MvPolynomial.X (Fin.last N)) ^ (i.val + 1)) = 0
      rw [map_sub, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, map_pow]
      have hLHS : (gradedQuotSpace U b₂ γ).quotMap (MvPolynomial.rename Fin.castSucc (b₁.poly j)) =
          gradedQuotMap U b₂ γ (U.quotMap (b₁.poly j)) := rfl
      rw [hLHS, ← hQ_eval j, ← AlgHom.comp_apply]
      have hcomp_eval : (gradedQuotMap U b₂ γ).comp (MvPolynomial.aeval v₂) =
          MvPolynomial.aeval (fun l : Fin m₂ =>
            algebraMap K (gradedQuotSpace U b₂ γ).quotRing (γ l) *
              (gradedQuotVar U b₂ γ) ^ (w₂ l)) := by
        apply MvPolynomial.algHom_ext
        intro l
        simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
        have hrel : MvPolynomial.rename Fin.castSucc (b₂.poly l) -
            MvPolynomial.C (γ l) * (MvPolynomial.X (Fin.last N)) ^ ((b₂.deg l).val + 1) ∈
            (gradedQuotSpace U b₂ γ).ideal := by
          refine Ideal.subset_span ?_
          change _ ∈ ⨆ t : Fin e, (gradedQuotSpace U b₂ γ).piece t
          refine Submodule.mem_iSup_of_mem (b₂.deg l) (Submodule.mem_sup_right ?_)
          exact Submodule.subset_span ⟨l, rfl, rfl⟩
        have hzero : (gradedQuotSpace U b₂ γ).quotMap
            (MvPolynomial.rename Fin.castSucc (b₂.poly l) -
              MvPolynomial.C (γ l) * (MvPolynomial.X (Fin.last N)) ^ ((b₂.deg l).val + 1)) = 0 := by
          rw [GradedSubspace.quotMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
          exact hrel
        rw [map_sub, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, map_pow, sub_eq_zero] at hzero
        exact hzero
      rw [hcomp_eval]
      have hwh_eval : MvPolynomial.aeval (fun l : Fin m₂ =>
          algebraMap K (gradedQuotSpace U b₂ γ).quotRing (γ l) *
            (gradedQuotVar U b₂ γ) ^ (w₂ l)) (Q j) =
          algebraMap K (gradedQuotSpace U b₂ γ).quotRing (MvPolynomial.eval γ (Q j)) *
            (gradedQuotVar U b₂ γ) ^ ((b₁.deg j).val + 1) := by
        let z₂ := gradedQuotVar U b₂ γ
        rw [(Q j).as_sum, map_sum, map_sum, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun β hβ => ?_
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_mul, MvPolynomial.eval_C,
          Finsupp.prod, map_prod, map_prod, map_mul, mul_assoc]
        congr 1
        have hprod : ∏ l ∈ β.support,
            (algebraMap K (gradedQuotSpace U b₂ γ).quotRing (γ l) * z₂ ^ (w₂ l)) ^ β l =
            (∏ l ∈ β.support, algebraMap K (gradedQuotSpace U b₂ γ).quotRing (γ l ^ β l)) *
            z₂ ^ (∑ l ∈ β.support, β l * w₂ l) := by
          simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul, ← map_pow, Finset.prod_pow_eq_pow_sum]
          congr 2
          refine Finset.sum_congr rfl fun l _ => Nat.mul_comm _ _
        have hwt : ∑ l ∈ β.support, β l * w₂ l = (b₁.deg j).val + 1 := by
          have h1 := hQ_wh j (MvPolynomial.mem_support_iff.mp hβ)
          simpa [Finsupp.weight_apply, Finsupp.sum, w₂, smul_eq_mul] using h1
        have hmap_prod : (∏ l ∈ β.support,
            algebraMap K (gradedQuotSpace U b₂ γ).quotRing (γ l ^ β l)) =
            algebraMap K (gradedQuotSpace U b₂ γ).quotRing
              (∏ l ∈ β.support, MvPolynomial.eval γ (MvPolynomial.X l ^ β l)) := by
          rw [map_prod]
          refine Finset.prod_congr rfl fun l _ => by simp
        simp_rw [map_pow, MvPolynomial.aeval_X]
        rw [hprod, hwt, hmap_prod]
        simp [z₂]
      rw [hwh_eval, hj]
      exact sub_self _
  let Ψ : (gradedQuotSpace U b₁ α).quotRing →ₐ[K] (gradedQuotSpace U b₂ γ).quotRing :=
    Ideal.Quotient.liftₐ (gradedQuotSpace U b₁ α).ideal (gradedQuotSpace U b₂ γ).quotMap
      (fun a ha => by
        change (gradedQuotSpace U b₂ γ).quotMap a = 0
        rw [GradedSubspace.quotMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact hIdeal_le ha)
  refine ⟨Ψ, fun x => ?_, fun x dx hx => ?_⟩
  · rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
    rfl
  · rcases hx with ⟨p, hp, rfl⟩
    exact ⟨p, hp, rfl⟩

/-- **Lemma 2.5(2) (Subalgebra Monotonicity)**: If `K[V₁] ≤ K[V₂]` for `B`-lifted-strong
`V₁, V₂ ⊆ R_{≤ d - 1}`, then `badSet V₂ C ⊆ badSet V₁ C`. -/
theorem badSet_antitone {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e k d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d) (hde : d ≤ e)
    (hOS24 : OS24Theorem) (hGOS : GOSTheorem)
    {B : StrengthFn e} (hB : IsAHSufficient e B)
    {U : GradedSubspace K N e} {V₁ V₂ : QuotGradedSubspace U}
    (hV₁ : V₁.IsLiftedStrong (regH B (vecLeDeg e d 1)))
    (hV₂ : V₂.IsLiftedStrong (regH B (vecLeDeg e d 1)))
    (hSub : V₁.subalgebra ≤ V₂.subalgebra)
    (C : QuotCircuit U k d) :
    badSet V₂ C ⊆ badSet V₁ C := by
  classical
  have hB_le_regH : strengthLe B (regH B (vecLeDeg e d 1)) :=
    (regPair_spec hB.1 (vecLeDeg e d 1)).2.2.2.1
  have hV₁_B : V₁.IsLiftedStrong B := fun L hmap hdim i =>
    isStrongSubspace_mono (hB_le_regH _ i) (hV₁ L hmap hdim i)
  have hV₁_le_V₂_ideal : V₁.ideal ≤ V₂.ideal := by
    rw [QuotGradedSubspace.ideal, Ideal.span_le]
    intro x hx
    change x ∈ ⨆ i : Fin e, V₁.piece i at hx
    refine Submodule.iSup_induction (motive := fun y => y ∈ V₂.ideal)
      (p := V₁.piece) hx ?_ (Ideal.zero_mem _) (fun _ _ => Ideal.add_mem _)
    intro i y hy
    exact mem_ideal_of_mem_subalgebra_of_pos_deg (Nat.succ_pos i.val) (V₁.isQuotForm i y hy)
      (hSub (Algebra.subset_adjoin (Submodule.mem_iSup_of_mem i hy)))
  obtain ⟨m₁, b₁, _⟩ := exists_basisLift U V₁
  obtain ⟨m₂, b₂, _⟩ := exists_basisLift U V₂
  let v₁ : Fin m₁ → U.quotRing := fun i => U.quotMap (b₁.poly i)
  let v₂ : Fin m₂ → U.quotRing := fun j => U.quotMap (b₂.poly j)
  let Q : Fin m₁ → MvPolynomial (Fin m₂) K :=
    fun i => (exists_weightedHomog_rep b₁ b₂ hSub i).choose
  have hQ_wh : ∀ i, (Q i).IsWeightedHomogeneous (fun j => (b₂.deg j).val + 1) ((b₁.deg i).val + 1) :=
    fun i => (exists_weightedHomog_rep b₁ b₂ hSub i).choose_spec.1
  have hQ_eval : ∀ i, MvPolynomial.aeval v₂ (Q i) = v₁ i :=
    fun i => (exists_weightedHomog_rep b₁ b₂ hSub i).choose_spec.2
  have hv₁_algIndep : AlgebraicIndependent K v₁ :=
    (prime_extension_and_factorial_closure hN (le_trans hd hde) hB b₁ hV₁_B).1
  rintro F ⟨hFC, hF_hom, hF_nid₂, hF_irr₂⟩
  have hF_nid₁ : F ∉ V₁.ideal := fun h => hF_nid₂ (hV₁_le_V₂_ideal h)
  have hF_nsub₁ : F ∉ V₁.subalgebra := fun h =>
    hF_nid₁ (mem_ideal_of_mem_subalgebra_of_pos_deg hd hF_hom h)
  refine ⟨hFC, hF_hom, ?_⟩
  let X_F : QuotGradedSubspace U := {
    piece := fun i => if i.val + 1 = d then Submodule.span K ({F} : Set U.quotRing) else ⊥
    isQuotForm := fun i r hr => by
      split_ifs at hr with heq
      · rcases Submodule.mem_span_singleton.mp hr with ⟨c, rfl⟩
        rcases hF_hom with ⟨p, hp, rfl⟩
        exact ⟨MvPolynomial.C c * p, heq ▸ by simpa using (MvPolynomial.isHomogeneous_C (Fin N) c).mul hp,
          by rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← Algebra.smul_def]⟩
      · rw [Submodule.mem_bot] at hr
        exact hr ▸ ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, map_zero _⟩
  }
  have hX_F_dim : vecLe X_F.dimSeq (vecLeDeg e d 1) := by
    intro i
    by_cases heq : i.val + 1 = d
    · have hp : X_F.piece i = Submodule.span K ({F} : Set U.quotRing) := if_pos heq
      rw [QuotGradedSubspace.dimSeq, hp, vecLeDeg, if_pos (by omega)]
      simpa using finrank_span_le_card ({F} : Set U.quotRing)
    · have hp : X_F.piece i = ⊥ := if_neg heq
      rw [QuotGradedSubspace.dimSeq, hp, finrank_bot]
      exact Nat.zero_le _
  rcases (regPair_spec hB.1 (vecLeDeg e d 1)).2.2.2.2 K N hN U V₁ X_F hV₁ hX_F_dim with
    ⟨X', hDisj, hV₁'_strong, hSub_F, _, _, _⟩
  let V₁' : QuotGradedSubspace U := V₁.sup X'
  have hLe : V₁.Le V₁' := fun _ => le_sup_left
  obtain ⟨m', bX', _⟩ := exists_basisLift U X'
  let y : Fin m' → U.quotRing := fun j => U.quotMap (bX'.poly j)
  let degy : Fin m' → Fin e := bX'.deg
  have hy_mem : ∀ j, y j ∈ V₁'.piece (degy j) := fun j => Submodule.mem_sup_right (bX'.mem_piece j)
  have hDisj_toSub : V₁.toSubmodule ⊓ X'.toSubmodule = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hx₁, hx'⟩
    have hx_sum : ∀ (W : QuotGradedSubspace U), x ∈ W.toSubmodule →
        x = ∑ i : Fin e, quotHomogComp U (i.val + 1) x ∧
        ∀ i : Fin e, quotHomogComp U (i.val + 1) x ∈ W.piece i := by
      intro W hxW
      change x ∈ ⨆ i : Fin e, W.piece i at hxW
      refine Submodule.iSup_induction
        (motive := fun z => z = ∑ i : Fin e, quotHomogComp U (i.val + 1) z ∧
          ∀ i : Fin e, quotHomogComp U (i.val + 1) z ∈ W.piece i)
        (p := W.piece) hxW ?_ ⟨by simp, fun i => by rw [map_zero]; exact Submodule.zero_mem _⟩
        (fun a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ =>
          ⟨by simp_rw [map_add, Finset.sum_add_distrib]; rw [← ha1, ← hb1],
           fun i => by rw [map_add]; exact Submodule.add_mem _ (ha2 i) (hb2 i)⟩)
      intro j z hz
      refine ⟨?_, fun i => ?_⟩
      · rw [Finset.sum_eq_single j]
        · exact ((isQuotForm_iff_quotHomogComp U (j.val + 1) z).mp (W.isQuotForm j z hz)).symm
        · intro i _ hne
          rw [quotHomogComp_of_isQuotForm U (W.isQuotForm j z hz),
            if_neg (fun h => hne (Fin.ext (Nat.succ.inj h)).symm)]
        · intro hnot; exact absurd (Finset.mem_univ j) hnot
      · by_cases hij : i = j
        · subst hij
          rwa [(isQuotForm_iff_quotHomogComp U (i.val + 1) z).mp (W.isQuotForm i z hz)]
        · rw [quotHomogComp_of_isQuotForm U (W.isQuotForm j z hz),
            if_neg (fun h => hij (Fin.ext (Nat.succ.inj h)).symm)]
          exact Submodule.zero_mem _
    rcases hx_sum V₁ hx₁ with ⟨hsum, hmem₁⟩
    rcases hx_sum X' hx' with ⟨_, hmem'⟩
    rw [Submodule.mem_bot, hsum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : quotHomogComp U (i.val + 1) x ∈ V₁.piece i ⊓ X'.piece i := ⟨hmem₁ i, hmem' i⟩
    rw [hDisj i, Submodule.mem_bot] at hi
    exact hi
  have hy_li : LinearIndependent K (Sum.elim v₁ y) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.sum_sum_type] at hc
    simp only [Sum.elim_inl, Sum.elim_inr] at hc
    have h1_mem : (∑ i : Fin m₁, c (Sum.inl i) • v₁ i) ∈ V₁.toSubmodule :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.mem_iSup_of_mem (b₁.deg i) (b₁.mem_piece i))
    have h2_mem : (∑ j : Fin m', c (Sum.inr j) • y j) ∈ X'.toSubmodule :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.mem_iSup_of_mem (bX'.deg j) (bX'.mem_piece j))
    have heq_neg : (∑ i : Fin m₁, c (Sum.inl i) • v₁ i) = -(∑ j : Fin m', c (Sum.inr j) • y j) :=
      eq_neg_of_add_eq_zero_left hc
    have h1_zero : ∑ i : Fin m₁, c (Sum.inl i) • v₁ i = 0 := by
      have hmem : (∑ i : Fin m₁, c (Sum.inl i) • v₁ i) ∈ V₁.toSubmodule ⊓ X'.toSubmodule :=
        ⟨h1_mem, heq_neg ▸ Submodule.neg_mem _ h2_mem⟩
      rwa [hDisj_toSub, Submodule.mem_bot] at hmem
    have h2_zero : ∑ j : Fin m', c (Sum.inr j) • y j = 0 := by
      simpa [h1_zero] using hc
    rintro (i | j)
    · exact Fintype.linearIndependent_iff.mp b₁.linIndep (fun i => c (Sum.inl i)) h1_zero i
    · exact Fintype.linearIndependent_iff.mp bX'.linIndep (fun j => c (Sum.inr j)) h2_zero j
  have hy_span : Submodule.span K (Set.range (Sum.elim v₁ y)) = V₁'.toSubmodule := by
    have hr : Set.range (Sum.elim v₁ y) = Set.range v₁ ∪ Set.range y := by ext x; simp
    rw [hr, Submodule.span_union, b₁.span_eq, bX'.span_eq]
    change (⨆ i : Fin e, V₁.piece i) ⊔ (⨆ i : Fin e, X'.piece i) = ⨆ i : Fin e, (V₁.piece i ⊔ X'.piece i)
    exact iSup_sup_eq.symm
  have hF_mem_V₁' : F ∈ V₁'.subalgebra := by
    apply hSub_F
    refine Algebra.subset_adjoin ?_
    let i_d : Fin e := ⟨d - 1, by omega⟩
    have hid : i_d.val + 1 = d := by simp [i_d]; omega
    refine Submodule.mem_iSup_of_mem i_d (Submodule.mem_sup_right ?_)
    have hp : X_F.piece i_d = Submodule.span K ({F} : Set U.quotRing) := if_pos hid
    rw [hp]
    exact Submodule.subset_span rfl
  have hV₁'_alg : V₁'.subalgebra = Algebra.adjoin K (Set.range (Sum.elim v₁ y)) := by
    rw [QuotGradedSubspace.subalgebra, ← hy_span, algebra_adjoin_span_eq]
  rw [hV₁'_alg, Algebra.adjoin_range_eq_range_aeval] at hF_mem_V₁'
  rcases hF_mem_V₁' with ⟨P_rep, hP_rep⟩
  rw [isAbsIrredOver_iff_hull hN hd hde hGOS hB b₁ hLe hV₁'_strong y degy hy_mem hy_li hy_span
    hF_hom hF_nid₁ P_rep hP_rep]
  by_contra hNot
  have hGOS3 := (hGOS.2.2.1 K N e m₁ d hN (le_trans hd hde) hd hde B hB U V₁ b₁ hV₁_B F hF_hom).2.2.2
    V₁' m' y degy P_rep hLe hV₁'_strong hy_mem hy_li hy_span hP_rep
  rcases hGOS3.1 hF_nsub₁ hNot with ⟨g₁, hg₁_ne, hg₁⟩
  let g₂ : MvPolynomial (Fin m₂) K := MvPolynomial.bind₁ Q g₁
  have hg₂_ne : g₂ ≠ 0 := by
    intro hg₂0
    have hcomp : MvPolynomial.aeval v₂ (MvPolynomial.bind₁ Q g₁) = MvPolynomial.aeval v₁ g₁ := by
      rw [MvPolynomial.aeval_bind₁]
      congr 2; funext i; exact hQ_eval i
    have h0 : MvPolynomial.aeval v₁ g₁ = 0 := by
      rw [← hcomp]; change MvPolynomial.aeval v₂ g₂ = 0; rw [hg₂0, map_zero]
    exact hg₁_ne ((algebraicIndependent_iff_injective_aeval.mp hv₁_algIndep) (by simpa using h0))
  have hGen : ForGeneral K m₂ fun γ =>
      Irreducible (gradedQuotMap U b₂ γ F) ∧ MvPolynomial.eval γ g₂ ≠ 0 :=
    forGeneral_and (hF_irr₂ m₂ b₂) ⟨g₂, hg₂_ne, fun _ h => h⟩
  rcases forGeneral_exists hGen with ⟨γ, hIrr₂, hg₂_ev⟩
  let α : Fin m₁ → K := fun i => MvPolynomial.eval γ (Q i)
  have hg₁_ev : MvPolynomial.eval α g₁ ≠ 0 := by
    have hev_hom : (MvPolynomial.eval γ).comp (MvPolynomial.bind₁ Q).toRingHom =
        MvPolynomial.eval α := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro i; simp [α]
    have hev : MvPolynomial.eval γ g₂ = MvPolynomial.eval α g₁ :=
      RingHom.congr_fun hev_hom g₁
    rwa [← hev]
  have hRed₁ : ¬ Irreducible (gradedQuotMap U b₁ α F) := hg₁ α hg₁_ev
  rcases gradedQuot_lift_hom b₁ b₂ Q hQ_wh hQ_eval γ with ⟨Ψ, hΨ_comm, hΨ_hom⟩
  have hV₂_B : V₂.IsLiftedStrong B := fun L hmap hdim i =>
    isStrongSubspace_mono (hB_le_regH _ i) (hV₂ L hmap hdim i)
  have hG₁_strong : (gradedQuotSpace U b₁ α).IsStrong B := by
    rcases hOS24.2 with ⟨_, _, _, _, _, h3a, _, _⟩
    exact (h3a K N e m₁ hN (le_trans hd hde) B hB U V₁ b₁ hV₁_B α).1
  have hG₂_strong : (gradedQuotSpace U b₂ γ).IsStrong B := by
    rcases hOS24.2 with ⟨_, _, _, _, _, h3a, _, _⟩
    exact (h3a K N e m₂ hN (le_trans hd hde) B hB U V₂ b₂ hV₂_B γ).1
  have : IsDomain (gradedQuotSpace U b₁ α).quotRing :=
    (hB.2 K (N + 1) (by omega) (gradedQuotSpace U b₁ α) hG₁_strong).2.1
  have : IsDomain (gradedQuotSpace U b₂ γ).quotRing :=
    (hB.2 K (N + 1) (by omega) (gradedQuotSpace U b₂ γ) hG₂_strong).2.1
  let f₁ := gradedQuotMap U b₁ α F
  let f₂ := gradedQuotMap U b₂ γ F
  have hΨf : Ψ f₁ = f₂ := hΨ_comm F
  have hf₁_ne : f₁ ≠ 0 := fun h0 =>
    hIrr₂.ne_zero (show f₂ = 0 by rw [← hΨf, h0, map_zero])
  have hf₁_nu : ¬ IsUnit f₁ := fun hu =>
    hIrr₂.not_isUnit (show IsUnit f₂ by rw [← hΨf]; exact hu.map Ψ.toRingHom)
  have hfac : ∃ a b : (gradedQuotSpace U b₁ α).quotRing, f₁ = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
    by_contra hno
    push Not at hno
    exact hRed₁ ⟨hf₁_nu, fun a b hab => by
      by_cases ha : IsUnit a
      · exact Or.inl ha
      · exact Or.inr (hno a b hab ha)⟩
  rcases hfac with ⟨a, b, hab, ha_nu, hb_nu⟩
  have hf₁_hom : IsQuotForm (gradedQuotSpace U b₁ α) d f₁ := by
    rcases hF_hom with ⟨p, hp, rfl⟩
    exact ⟨MvPolynomial.rename Fin.castSucc p, MvPolynomial.IsHomogeneous.rename_isHomogeneous hp, rfl⟩
  rcases isQuotForm_of_dvd (gradedQuotSpace U b₁ α) hf₁_hom hf₁_ne ⟨b, hab⟩ with ⟨da, _, ha_hom⟩
  rcases isQuotForm_of_dvd (gradedQuotSpace U b₁ α) hf₁_hom hf₁_ne ⟨a, hab.trans (mul_comm a b)⟩ with
    ⟨db, _, hb_hom⟩
  have hpos_of_nu : ∀ (x : (gradedQuotSpace U b₁ α).quotRing) (dx : ℕ),
      x ≠ 0 → ¬ IsUnit x → IsQuotForm (gradedQuotSpace U b₁ α) dx x → 1 ≤ dx := by
    intro x dx hx0 hxnu hxhom
    by_contra h0
    have hd0 : dx = 0 := by omega
    subst hd0
    rcases (isQuotForm_zero_iff (gradedQuotSpace U b₁ α) x).mp hxhom with ⟨c, rfl⟩
    have hc0 : c ≠ 0 := fun hc => hx0 (by simp [hc])
    exact hxnu ((isUnit_quotRing_iff (gradedQuotSpace U b₁ α) _).mpr ⟨c, hc0, rfl⟩)
  have hda_pos : 1 ≤ da := hpos_of_nu a da (left_ne_zero_of_mul (hab ▸ hf₁_ne)) ha_nu ha_hom
  have hdb_pos : 1 ≤ db := hpos_of_nu b db (right_ne_zero_of_mul (hab ▸ hf₁_ne)) hb_nu hb_hom
  have hΨ_not_unit : ∀ (x : (gradedQuotSpace U b₁ α).quotRing) (dx : ℕ),
      1 ≤ dx → IsQuotForm (gradedQuotSpace U b₁ α) dx x → ¬ IsUnit (Ψ x) := by
    intro x dx hdx hxhom hu
    rcases (isUnit_quotRing_iff (gradedQuotSpace U b₂ γ) (Ψ x)).mp hu with ⟨c, _, hc_eq⟩
    have h0_hom : IsQuotForm (gradedQuotSpace U b₂ γ) 0 (Ψ x) :=
      (isQuotForm_zero_iff (gradedQuotSpace U b₂ γ) (Ψ x)).mpr ⟨c, hc_eq⟩
    have hdx_hom : IsQuotForm (gradedQuotSpace U b₂ γ) dx (Ψ x) := hΨ_hom x dx hxhom
    exact hu.ne_zero (isQuotForm_eq_zero_of_ne (gradedQuotSpace U b₂ γ) (by omega) hdx_hom h0_hom)
  have hf₂_eq : f₂ = Ψ a * Ψ b := by rw [← hΨf, hab, map_mul]
  rcases hIrr₂.isUnit_or_isUnit hf₂_eq with ha_u | hb_u
  · exact hΨ_not_unit a da hda_pos ha_hom ha_u
  · exact hΨ_not_unit b db hdb_pos hb_hom hb_u

end Depth4RankBound
