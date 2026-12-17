module

public import Defs
public import Common
public import DisjointBlocks
public import CubicIrred
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex

/-!
# DisjointNonPrime: Foundations for Theorem 6.6 (`disjoint_block_nonprime_bound`)

Formalizes the shared foundations and Step 3 greedy absolute-irreducibility block split for
Theorem 6.6 of the paper (`2 ≤ d ≤ 3`).

## Sections
1. Weighted homogeneity, factor counting, and weighted dehomogenization (`z₁ ↦ 1`).
2. `deglex` leading-coefficient clearing, multivariate Gauss's lemma, and `F_s(z₁) → F_s` specialization.
3. Greedy absolute-irreducibility block split via `DisjointBlocks.disjoint_block_field_intersection`.
4. Part 1 (`S_II` bound): leading-coefficient zerodivisor reduction.
5. Part 2 (`S_I` bound) and assembly of `disjoint_block_nonprime_bound_impl`.
-/

@[expose] public section

namespace Depth4RankBound

/-! ## 1. Weighted Homogeneity, Factor Counting & Weighted Dehomogenization -/

/-- Over a field `K`, a multivariate polynomial is a unit iff it is a nonzero constant. -/
lemma mvPoly_isUnit_iff_eq_C {σ K : Type*} [Field K] {p : MvPolynomial σ K} :
    IsUnit p ↔ ∃ c : K, c ≠ 0 ∧ p = MvPolynomial.C c := by
  constructor
  · intro hu
    rcases hu.exists_right_inv with ⟨q, hpq⟩
    have hp0 : p ≠ 0 := by rintro rfl; simp at hpq
    have hq0 : q ≠ 0 := by rintro rfl; simp at hpq
    have hdeg : p.totalDegree = 0 := by
      have h1 : (p * q).totalDegree = 0 := by rw [hpq, MvPolynomial.totalDegree_one]
      have h2 := MvPolynomial.totalDegree_mul_of_isDomain hp0 hq0
      omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg
    refine ⟨p.coeff 0, ?_, hdeg⟩
    intro hc0; rw [hc0, map_zero] at hdeg; exact hp0 hdeg
  · rintro ⟨c, hc0, rfl⟩
    exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C

/-- If `P` is weighted-homogeneous of weight `d` and `w(e) < d`, then `(Q * P).coeff e = 0`. -/
lemma coeff_mul_eq_zero_of_isWeightedHomog {σ K : Type*} [CommSemiring K]
    {w : σ → ℕ} {d : ℕ} {P Q : MvPolynomial σ K}
    (hP : P.IsWeightedHomogeneous w d) {e : σ →₀ ℕ} (he : Finsupp.weight w e < d) :
    (Q * P).coeff e = 0 := by
  classical
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  by_cases h2 : P.coeff x.2 = 0
  · simp [h2]
  · exfalso
    have hwx2 : Finsupp.weight w x.2 = d := hP h2
    have hadd : Finsupp.weight w x.1 + Finsupp.weight w x.2 = Finsupp.weight w e := by
      rw [← map_add, hx]
    omega

/-- Every divisor of a nonzero weighted-homogeneous polynomial (over a domain) is
weighted-homogeneous, with weight at most the weight of the multiple. -/
lemma isWeightedHomogeneous_of_dvd {σ K : Type*} [CommRing K] [IsDomain K]
    {w : σ → ℕ} {m : ℕ} {P Q : MvPolynomial σ K}
    (hP : P.IsWeightedHomogeneous w m) (hP0 : P ≠ 0) (hQP : Q ∣ P) :
    ∃ mQ ≤ m, Q.IsWeightedHomogeneous w mQ := by
  classical
  rcases hQP with ⟨R, hPR⟩
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hPR; exact hP0 hPR
  have hR0 : R ≠ 0 := by rintro rfl; simp at hPR; exact hP0 hPR
  have hQ_supp : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ0
  have hR_supp : R.support.Nonempty := MvPolynomial.support_nonempty.mpr hR0
  obtain ⟨wQ_min, hwQ_min⟩ : ∃ a, a = (Q.support.image (Finsupp.weight w)).min' (hQ_supp.image _) := ⟨_, rfl⟩
  obtain ⟨wQ_max, hwQ_max⟩ : ∃ a, a = (Q.support.image (Finsupp.weight w)).max' (hQ_supp.image _) := ⟨_, rfl⟩
  obtain ⟨wR_min, hwR_min⟩ : ∃ a, a = (R.support.image (Finsupp.weight w)).min' (hR_supp.image _) := ⟨_, rfl⟩
  obtain ⟨wR_max, hwR_max⟩ : ∃ a, a = (R.support.image (Finsupp.weight w)).max' (hR_supp.image _) := ⟨_, rfl⟩
  have hcomp_ne : ∀ (F : MvPolynomial σ K) (k : ℕ),
      (∃ e ∈ F.support, Finsupp.weight w e = k) →
      MvPolynomial.weightedHomogeneousComponent w k F ≠ 0 := by
    intro F k ⟨e, he, hwe⟩ h0
    have h1 := congr_arg (fun p => p.coeff e) h0
    rw [MvPolynomial.coeff_weightedHomogeneousComponent, if_pos hwe,
      AddMonoidAlgebra.coeff_zero] at h1
    exact (MvPolynomial.mem_support_iff.mp he) h1
  have hQ_min_ne : MvPolynomial.weightedHomogeneousComponent w wQ_min Q ≠ 0 := by
    obtain ⟨e, he, hwe⟩ := Finset.mem_image.mp (hwQ_min ▸ Finset.min'_mem _ (hQ_supp.image _))
    exact hcomp_ne Q wQ_min ⟨e, he, hwe⟩
  have hQ_max_ne : MvPolynomial.weightedHomogeneousComponent w wQ_max Q ≠ 0 := by
    obtain ⟨e, he, hwe⟩ := Finset.mem_image.mp (hwQ_max ▸ Finset.max'_mem _ (hQ_supp.image _))
    exact hcomp_ne Q wQ_max ⟨e, he, hwe⟩
  have hR_min_ne : MvPolynomial.weightedHomogeneousComponent w wR_min R ≠ 0 := by
    obtain ⟨e, he, hwe⟩ := Finset.mem_image.mp (hwR_min ▸ Finset.min'_mem _ (hR_supp.image _))
    exact hcomp_ne R wR_min ⟨e, he, hwe⟩
  have hR_max_ne : MvPolynomial.weightedHomogeneousComponent w wR_max R ≠ 0 := by
    obtain ⟨e, he, hwe⟩ := Finset.mem_image.mp (hwR_max ▸ Finset.max'_mem _ (hR_supp.image _))
    exact hcomp_ne R wR_max ⟨e, he, hwe⟩
  have hprod_min : MvPolynomial.weightedHomogeneousComponent w (wQ_min + wR_min) (Q * R) =
      MvPolynomial.weightedHomogeneousComponent w wQ_min Q *
      MvPolynomial.weightedHomogeneousComponent w wR_min R := by
    ext e
    rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_mul,
      MvPolynomial.coeff_mul]
    split_ifs with hwe
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      rw [MvPolynomial.coeff_weightedHomogeneousComponent,
        MvPolynomial.coeff_weightedHomogeneousComponent]
      by_cases h1 : Q.coeff x.1 = 0
      · simp [h1]
      by_cases h2 : R.coeff x.2 = 0
      · simp [h2]
      have hge1 : wQ_min ≤ Finsupp.weight w x.1 :=
        hwQ_min ▸ Finset.min'_le _ _ (Finset.mem_image.mpr ⟨x.1, MvPolynomial.mem_support_iff.mpr h1, rfl⟩)
      have hge2 : wR_min ≤ Finsupp.weight w x.2 :=
        hwR_min ▸ Finset.min'_le _ _ (Finset.mem_image.mpr ⟨x.2, MvPolynomial.mem_support_iff.mpr h2, rfl⟩)
      have hsum : Finsupp.weight w x.1 + Finsupp.weight w x.2 = wQ_min + wR_min := by
        rw [← map_add, hx, hwe]
      have heq1 : Finsupp.weight w x.1 = wQ_min := by omega
      have heq2 : Finsupp.weight w x.2 = wR_min := by omega
      simp [heq1, heq2]
    · symm
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      rw [MvPolynomial.coeff_weightedHomogeneousComponent,
        MvPolynomial.coeff_weightedHomogeneousComponent]
      split_ifs with h1 h2
      · exfalso; apply hwe; rw [← hx, map_add, h1, h2]
      · simp
      · simp
      · simp
  have hprod_max : MvPolynomial.weightedHomogeneousComponent w (wQ_max + wR_max) (Q * R) =
      MvPolynomial.weightedHomogeneousComponent w wQ_max Q *
      MvPolynomial.weightedHomogeneousComponent w wR_max R := by
    ext e
    rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_mul,
      MvPolynomial.coeff_mul]
    split_ifs with hwe
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      rw [MvPolynomial.coeff_weightedHomogeneousComponent,
        MvPolynomial.coeff_weightedHomogeneousComponent]
      by_cases h1 : Q.coeff x.1 = 0
      · simp [h1]
      by_cases h2 : R.coeff x.2 = 0
      · simp [h2]
      have hle1 : Finsupp.weight w x.1 ≤ wQ_max :=
        hwQ_max ▸ Finset.le_max' _ _ (Finset.mem_image.mpr ⟨x.1, MvPolynomial.mem_support_iff.mpr h1, rfl⟩)
      have hle2 : Finsupp.weight w x.2 ≤ wR_max :=
        hwR_max ▸ Finset.le_max' _ _ (Finset.mem_image.mpr ⟨x.2, MvPolynomial.mem_support_iff.mpr h2, rfl⟩)
      have hsum : Finsupp.weight w x.1 + Finsupp.weight w x.2 = wQ_max + wR_max := by
        rw [← map_add, hx, hwe]
      have heq1 : Finsupp.weight w x.1 = wQ_max := by omega
      have heq2 : Finsupp.weight w x.2 = wR_max := by omega
      simp [heq1, heq2]
    · symm
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      rw [MvPolynomial.coeff_weightedHomogeneousComponent,
        MvPolynomial.coeff_weightedHomogeneousComponent]
      split_ifs with h1 h2
      · exfalso; apply hwe; rw [← hx, map_add, h1, h2]
      · simp
      · simp
      · simp
  have hmin_eq : wQ_min + wR_min = m := by
    by_contra hne
    have h0 : MvPolynomial.weightedHomogeneousComponent w (wQ_min + wR_min) P = 0 := by
      ext e
      rw [MvPolynomial.coeff_weightedHomogeneousComponent, AddMonoidAlgebra.coeff_zero]
      split_ifs with hwe
      · by_contra hc; exact hne (hwe.symm.trans (hP hc))
      · rfl
    rw [hPR, hprod_min] at h0
    exact mul_ne_zero hQ_min_ne hR_min_ne h0
  have hmax_eq : wQ_max + wR_max = m := by
    by_contra hne
    have h0 : MvPolynomial.weightedHomogeneousComponent w (wQ_max + wR_max) P = 0 := by
      ext e
      rw [MvPolynomial.coeff_weightedHomogeneousComponent, AddMonoidAlgebra.coeff_zero]
      split_ifs with hwe
      · by_contra hc; exact hne (hwe.symm.trans (hP hc))
      · rfl
    rw [hPR, hprod_max] at h0
    exact mul_ne_zero hQ_max_ne hR_max_ne h0
  have hQ_le : wQ_min ≤ wQ_max :=
    hwQ_min ▸ hwQ_max ▸ Finset.min'_le _ _ (Finset.max'_mem _ (hQ_supp.image _))
  have hR_le : wR_min ≤ wR_max :=
    hwR_min ▸ hwR_max ▸ Finset.min'_le _ _ (Finset.max'_mem _ (hR_supp.image _))
  have hQ_eq : wQ_min = wQ_max := by omega
  refine ⟨wQ_min, by omega, ?_⟩
  intro e he
  have hge : wQ_min ≤ Finsupp.weight w e :=
    hwQ_min ▸ Finset.min'_le _ _ (Finset.mem_image.mpr ⟨e, MvPolynomial.mem_support_iff.mpr he, rfl⟩)
  have hle : Finsupp.weight w e ≤ wQ_max :=
    hwQ_max ▸ Finset.le_max' _ _ (Finset.mem_image.mpr ⟨e, MvPolynomial.mem_support_iff.mpr he, rfl⟩)
  omega

/-- Every non-unit weighted-homogeneous polynomial with positive variable weights has weight ≥ 1. -/
lemma weight_pos_of_not_isUnit {σ K : Type*} [Field K]
    {w : σ → ℕ} (hw : ∀ v, 1 ≤ w v) {m : ℕ} {P : MvPolynomial σ K}
    (hP : P.IsWeightedHomogeneous w m) (hP0 : P ≠ 0) (hnu : ¬ IsUnit P) :
    1 ≤ m := by
  classical
  by_contra hm
  have hm0 : m = 0 := by omega
  subst hm0
  have hC : P = MvPolynomial.C (P.coeff 0) := by
    ext e
    by_cases he : e = 0
    · subst he; simp [MvPolynomial.coeff_C]
    · rw [MvPolynomial.coeff_C, if_neg (Ne.symm he)]
      by_contra hc
      have hwe := hP hc
      obtain ⟨v, hv⟩ : ∃ v, e v ≠ 0 := by
        by_contra hall; push Not at hall; exact he (Finsupp.ext hall)
      have hpos : 1 ≤ Finsupp.weight w e := by
        have hmem : v ∈ e.support := Finsupp.mem_support_iff.mpr hv
        have := Finset.single_le_sum (f := fun x => e x * w x)
          (fun _ _ => Nat.zero_le _) hmem
        have hwv := hw v
        have : 1 ≤ e v * w v := Nat.mul_pos (Nat.pos_of_ne_zero hv) hwv
        change 1 ≤ ∑ x ∈ e.support, e x * w x
        omega
      omega
  have hc0 : P.coeff 0 ≠ 0 := by
    intro h; rw [h, map_zero] at hC; exact hP0 hC
  exact hnu (hC ▸ (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)

/-- A nonzero weighted-homogeneous polynomial of weight `m` (with positive variable weights) has at
most `m` irreducible factors in any factorization `Associated f.prod P`. -/
lemma card_factors_le_weight {σ K : Type*} [Field K] [DecidableEq σ]
    {w : σ → ℕ} (hw : ∀ v, 1 ≤ w v) {m : ℕ} {P : MvPolynomial σ K}
    (hP : P.IsWeightedHomogeneous w m) (hP0 : P ≠ 0)
    (f : Multiset (MvPolynomial σ K)) (hf_irred : ∀ q ∈ f, Irreducible q)
    (hf_assoc : Associated f.prod P) :
    f.card ≤ m := by
  classical
  induction f using Multiset.induction_on generalizing m P with
  | empty => simp
  | cons q s ih =>
    have hq_irred : Irreducible q := hf_irred q (Multiset.mem_cons_self q s)
    have hs_irred : ∀ r ∈ s, Irreducible r := fun r hr => hf_irred r (Multiset.mem_cons_of_mem hr)
    rw [Multiset.prod_cons] at hf_assoc
    rcases hf_assoc with ⟨u, hu⟩
    have hq_dvd : q ∣ P := ⟨s.prod * u, by rw [← hu]; ring⟩
    have hR0 : s.prod * u ≠ 0 := by
      intro h0; rw [mul_assoc, h0, mul_zero] at hu; exact hP0 hu.symm
    have hPR : P = q * (s.prod * u) := by rw [← hu]; ring
    obtain ⟨wq, _, hq_hom⟩ := isWeightedHomogeneous_of_dvd hP hP0 hq_dvd
    obtain ⟨wR, _, hR_hom⟩ := isWeightedHomogeneous_of_dvd hP hP0 ⟨q, by rw [mul_comm]; exact hPR⟩
    have hq_pos : 1 ≤ wq := weight_pos_of_not_isUnit hw hq_hom hq_irred.ne_zero hq_irred.not_isUnit
    have hsum : wq + wR = m := by
      have hmul := hq_hom.mul hR_hom
      rw [← hPR] at hmul
      obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hP0
      have he' := MvPolynomial.mem_support_iff.mp he
      exact (hmul he').symm.trans (hP he')
    have hs_assoc : Associated s.prod (s.prod * u) := ⟨u, rfl⟩
    have hs_le := ih hR_hom hR0 hs_irred hs_assoc
    rw [Multiset.card_cons]
    omega

/-- If `e ∈ f.support` and `e x ≠ 0`, then `x ∈ f.vars`. -/
lemma mem_vars_of_mem_support {σ K : Type*} [CommSemiring K] [DecidableEq σ]
    {f : MvPolynomial σ K} {e : σ →₀ ℕ} {x : σ} (he : e ∈ f.support) (hx : e x ≠ 0) :
    x ∈ f.vars := by
  rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.degrees_def]
  have hle : e.toMultiset ≤ f.support.sup Finsupp.toMultiset :=
    Finset.le_sup (f := Finsupp.toMultiset) he
  have hpos : 0 < e.toMultiset.count x := by
    rw [Finsupp.count_toMultiset]; exact Nat.pos_of_ne_zero hx
  exact Multiset.count_pos.mp (lt_of_lt_of_le hpos (Multiset.le_iff_count.mp hle x))

/-- Variables of a divisor are a subset of the variables of a nonzero multiple. -/
lemma vars_subset_of_dvd {σ K : Type*} [CommRing K] [IsDomain K] [DecidableEq σ]
    {P Q : MvPolynomial σ K} (hQ0 : Q ≠ 0) (hPQ : P ∣ Q) : P.vars ⊆ Q.vars := by
  classical
  rcases hPQ with ⟨R, rfl⟩
  have hP0 : P ≠ 0 := left_ne_zero_of_mul hQ0
  have hR0 : R ≠ 0 := right_ne_zero_of_mul hQ0
  intro v hv
  let e := (MvPolynomial.optionEquivLeft K {x : σ // x ≠ v}).symm.trans
    (MvPolynomial.renameEquiv K (Equiv.optionSubtypeNe v))
  have heC : ∀ c : MvPolynomial {x : σ // x ≠ v} K, e (Polynomial.C c) = MvPolynomial.rename Subtype.val c := by
    intro c
    induction c using MvPolynomial.induction_on with
    | C a =>
      simp [e, MvPolynomial.optionEquivLeft]
    | add p q hp hq =>
      simp only [map_add, hp, hq]
    | mul_X p x hp =>
      simp only [map_mul, hp]
      congr 1
      simp only [e, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply]
      have h1 : (MvPolynomial.optionEquivLeft K {x : σ // x ≠ v}) (MvPolynomial.X (some x)) =
          Polynomial.C (MvPolynomial.X x) := by
        simp [MvPolynomial.optionEquivLeft]
      rw [← h1, AlgEquiv.symm_apply_apply, MvPolynomial.rename_X, MvPolynomial.rename_X]
      rfl
  have hdeg_pos : ∀ f : MvPolynomial σ K, v ∈ f.vars ↔ 0 < (e.symm f).natDegree := by
    intro f
    constructor
    · intro hvf
      by_contra h0
      have hdeg0 : (e.symm f).natDegree = 0 := by omega
      have hC : e.symm f = Polynomial.C ((e.symm f).coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hf : f = MvPolynomial.rename Subtype.val ((e.symm f).coeff 0) := by
        calc f = e (e.symm f) := (e.apply_symm_apply f).symm
          _ = e (Polynomial.C ((e.symm f).coeff 0)) := congr_arg e hC
          _ = MvPolynomial.rename Subtype.val ((e.symm f).coeff 0) := heC _
      have hnot : v ∉ (MvPolynomial.rename (R := K) (Subtype.val : {x : σ // x ≠ v} → σ)
          ((e.symm f).coeff 0)).vars := by
        intro hv'
        have := MvPolynomial.vars_rename (Subtype.val : {x : σ // x ≠ v} → σ)
          ((e.symm f).coeff 0) hv'
        rcases Finset.mem_image.mp this with ⟨⟨x, hx⟩, _, hxv⟩
        exact hx hxv
      rw [← hf] at hnot
      exact hnot hvf
    · intro hpos
      by_contra hnv
      have hC : ∃ c : MvPolynomial {x : σ // x ≠ v} K, f = MvPolynomial.rename Subtype.val c := by
        refine ⟨MvPolynomial.aeval (fun x : σ => if hx : x = v then 0 else MvPolynomial.X ⟨x, hx⟩) f, ?_⟩
        symm
        conv_rhs => rw [← MvPolynomial.aeval_X_left_apply (R := K) f]
        have hcomp : (MvPolynomial.rename (R := K) (Subtype.val : {x : σ // x ≠ v} → σ)).comp
            (MvPolynomial.aeval (fun x : σ => if hx : x = v then (0 : MvPolynomial {x : σ // x ≠ v} K) else MvPolynomial.X ⟨x, hx⟩)) =
            MvPolynomial.aeval (fun x : σ => if x = v then (0 : MvPolynomial σ K) else MvPolynomial.X x) := by
          ext x; by_cases hx : x = v <;> simp [hx]
        have hcomp_f := AlgHom.congr_fun hcomp f
        simp only [AlgHom.comp_apply] at hcomp_f
        rw [hcomp_f]
        conv_lhs => rw [f.as_sum, map_sum]
        conv_rhs => rw [f.as_sum, map_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        simp only [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_finsuppProd,
          MvPolynomial.aeval_X]
        congr 1
        refine Finset.prod_congr rfl fun x hx => ?_
        have hxv : x ≠ v := by
          intro h; subst h; apply hnv
          exact mem_vars_of_mem_support hd (Finsupp.mem_support_iff.mp hx)
        simp [hxv]
      rcases hC with ⟨c, rfl⟩
      have hec : e.symm (MvPolynomial.rename Subtype.val c) = Polynomial.C c := by
        apply e.injective
        rw [e.apply_symm_apply, heC]
      rw [hec, Polynomial.natDegree_C] at hpos
      omega
  rw [hdeg_pos] at hv ⊢
  rw [map_mul, Polynomial.natDegree_mul ((map_ne_zero_iff e.symm e.symm.injective).mpr hP0)
    ((map_ne_zero_iff e.symm e.symm.injective).mpr hR0)]
  omega

/-- Weighted dehomogenization `z₁ ↦ 1` from `K[Option τ]` to `K[τ]`. -/
noncomputable def dehomog {K : Type} [Field K] {τ : Type} :
    MvPolynomial (Option τ) K →ₐ[K] MvPolynomial τ K :=
  MvPolynomial.aeval (fun v => match v with | none => 1 | some t => MvPolynomial.X t)

/-- Helper: `dehomog` on a single monomial `X^e` is `monomial (e.comapDomain some _) 1`. -/
lemma dehomog_monomial {K : Type} [Field K] {τ : Type} (e : Option τ →₀ ℕ) (c : K) :
    dehomog (MvPolynomial.monomial e c) =
      MvPolynomial.monomial (e.comapDomain some (Option.some_injective τ).injOn) c := by
  classical
  let e' : τ →₀ ℕ := e.comapDomain some (Option.some_injective τ).injOn
  rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul]
  have hC : dehomog (MvPolynomial.C c : MvPolynomial (Option τ) K) = MvPolynomial.C c := by
    simp [dehomog]
  rw [hC]
  congr 1
  rw [map_finsuppProd, Finsupp.prod, Finsupp.prod]
  have hsub : e'.support.image some ⊆ e.support := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
    rw [Finsupp.mem_support_iff] at ht ⊢; simpa [e'] using ht
  rw [← Finset.prod_subset hsub]
  · rw [Finset.prod_image (fun a _ b _ h => Option.some.inj h)]
    refine Finset.prod_congr rfl fun t _ => ?_
    simp [dehomog, e']
  · intro x hx hnx
    cases x with
    | none => simp [dehomog]
    | some t =>
      exfalso; apply hnx
      refine Finset.mem_image.mpr ⟨t, ?_, rfl⟩
      rw [Finsupp.mem_support_iff] at hx ⊢; simpa [e'] using hx

/-- Splitting the weight of `e : Option τ →₀ ℕ` into `e none` plus the weight on `τ` (when `w none = 1`). -/
lemma weight_option_split {τ : Type} {w : Option τ → ℕ} (hw_z : w none = 1)
    (e : Option τ →₀ ℕ) :
    Finsupp.weight w e =
      e none + Finsupp.weight (w ∘ some) (e.comapDomain some (Option.some_injective τ).injOn) := by
  classical
  let e' := e.comapDomain some (Option.some_injective τ).injOn
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  have h1 : ∑ x ∈ e.support, e x * w x = ∑ x ∈ insert none e.support, e x * w x := by
    by_cases h : none ∈ e.support
    · rw [Finset.insert_eq_of_mem h]
    · rw [Finset.sum_insert h, Finsupp.notMem_support_iff.mp h, zero_mul, zero_add]
  rw [h1]
  have heq : insert none e.support = insert none (e'.support.image some) := by
    ext x
    cases x with
    | none => simp
    | some t =>
      simp only [Finset.mem_insert, Option.noConfusion, false_or, Finset.mem_image,
        Finsupp.mem_support_iff, Option.some.injEq, exists_eq_right, e', Finsupp.comapDomain_apply]
  rw [heq, Finset.sum_insert (by simp), hw_z, mul_one,
    Finset.sum_image (fun a _ b _ h => Option.some.inj h)]
  rfl

/-- For a weighted-homogeneous `F` of weight `m` (with `w none = 1`), the coefficient of `dehomog F`
at `e.comapDomain some _` equals `F.coeff e` for every `e ∈ F.support`. -/
lemma coeff_dehomog_of_isWeightedHomog {K : Type} [Field K] {τ : Type}
    {w : Option τ → ℕ} (hw_z : w none = 1) {m : ℕ}
    {F : MvPolynomial (Option τ) K} (hF : F.IsWeightedHomogeneous w m)
    {e : Option τ →₀ ℕ} (he : e ∈ F.support) :
    (dehomog F).coeff (e.comapDomain some (Option.some_injective τ).injOn) = F.coeff e := by
  classical
  have hwe : Finsupp.weight w e = m := hF (MvPolynomial.mem_support_iff.mp he)
  conv_lhs => rw [F.as_sum, map_sum, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single e]
  · rw [dehomog_monomial, MvPolynomial.coeff_monomial, if_pos rfl]
  · intro d hd hde
    rw [dehomog_monomial, MvPolynomial.coeff_monomial, if_neg]
    intro hdd'
    apply hde
    ext x
    cases x with
    | some t =>
      have := DFunLike.congr_fun hdd' t
      simpa using this
    | none =>
      have hwd : Finsupp.weight w d = m := hF (MvPolynomial.mem_support_iff.mp hd)
      have hd_eq := weight_option_split hw_z d
      have he_eq := weight_option_split hw_z e
      rw [hdd', hwd] at hd_eq
      rw [hwe] at he_eq
      omega
  · intro h; exact absurd he h

/-- `dehomog` is injective on weighted-homogeneous polynomials of a fixed weight `m`
(when `w none = 1`). -/
lemma dehomog_eq_zero_iff_of_isWeightedHomog {K : Type} [Field K] {τ : Type}
    {w : Option τ → ℕ} (hw_z : w none = 1) {m : ℕ}
    {F : MvPolynomial (Option τ) K} (hF : F.IsWeightedHomogeneous w m) :
    dehomog F = 0 ↔ F = 0 := by
  classical
  constructor
  · intro h0
    ext e
    rw [AddMonoidAlgebra.coeff_zero]
    by_contra hce
    have hcoeff := coeff_dehomog_of_isWeightedHomog hw_z hF (MvPolynomial.mem_support_iff.mpr hce)
    rw [h0, AddMonoidAlgebra.coeff_zero] at hcoeff
    exact hce hcoeff.symm
  · rintro rfl; exact map_zero _

/-- Weighted homogenization of `f ∈ K[τ]` to `K[Option τ]` using `z₁ = X none` of weight 1. -/
noncomputable def weightedHomog {K : Type} [Field K] {τ : Type}
    (w : Option τ → ℕ) (f : MvPolynomial τ K) : MvPolynomial (Option τ) K :=
  let wdeg : ℕ := f.support.sup (fun e => Finsupp.weight (w ∘ some) e)
  ∑ e ∈ f.support, MvPolynomial.monomial
    (e.mapDomain some + Finsupp.single none (wdeg - Finsupp.weight (w ∘ some) e)) (f.coeff e)

lemma dehomog_weightedHomog {K : Type} [Field K] {τ : Type}
    (w : Option τ → ℕ) (f : MvPolynomial τ K) :
    dehomog (weightedHomog w f) = f := by
  classical
  simp only [weightedHomog, map_sum]
  conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [dehomog_monomial]
  refine congr_arg (fun d₀ => MvPolynomial.monomial d₀ (f.coeff e)) ?_
  ext t
  rw [Finsupp.comapDomain_apply, Finsupp.add_apply,
    Finsupp.single_eq_of_ne (Option.some_ne_none t), add_zero]
  suffices ∀ g : τ →₀ ℕ, (Finsupp.mapDomain some g) (some t) = g t from this e
  intro g
  induction g using Finsupp.induction with
  | zero => simp
  | single_add a b g _ _ ih =>
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply, Finsupp.add_apply, ih]
    congr 1
    by_cases h : a = t
    · subst h; simp
    · rw [Finsupp.single_eq_of_ne (fun h' => h (Option.some.inj h').symm),
        Finsupp.single_eq_of_ne (Ne.symm h)]

lemma weightedHomog_isWeightedHomog {K : Type} [Field K] {τ : Type}
    {w : Option τ → ℕ} (hw_z : w none = 1) (f : MvPolynomial τ K) :
    (weightedHomog w f).IsWeightedHomogeneous w
      (f.support.sup (fun e => Finsupp.weight (w ∘ some) e)) := by
  classical
  let wdeg := f.support.sup (fun e => Finsupp.weight (w ∘ some) e)
  change (∑ e ∈ f.support, MvPolynomial.monomial
    (e.mapDomain some + Finsupp.single none (wdeg - Finsupp.weight (w ∘ some) e)) (f.coeff e)).IsWeightedHomogeneous w wdeg
  refine Finset.sum_induction _ (fun p : MvPolynomial (Option τ) K => p.IsWeightedHomogeneous w wdeg)
    (fun _ _ hp hq => hp.add hq) (MvPolynomial.isWeightedHomogeneous_zero K w wdeg) ?_
  intro e he
  refine MvPolynomial.isWeightedHomogeneous_monomial w _ _ ?_
  rw [map_add (Finsupp.weight w)]
  have h1 : Finsupp.weight w (e.mapDomain some) = Finsupp.weight (w ∘ some) e := by
    suffices ∀ g : τ →₀ ℕ, Finsupp.weight w (g.mapDomain some) = Finsupp.weight (w ∘ some) g from this e
    intro g
    induction g using Finsupp.induction with
    | zero => simp
    | single_add a b g _ _ ih =>
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add (Finsupp.weight w),
        map_add (Finsupp.weight (w ∘ some)), ih]
      congr 1
      simp only [Finsupp.weight_apply]
      rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      rfl
  have h2 : Finsupp.weight w (Finsupp.single none (wdeg - Finsupp.weight (w ∘ some) e)) =
      wdeg - Finsupp.weight (w ∘ some) e := by
    rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), smul_eq_mul, hw_z, mul_one]
  rw [h1, h2]
  have hle : Finsupp.weight (w ∘ some) e ≤ wdeg :=
    Finset.le_sup (f := fun d => Finsupp.weight (w ∘ some) d) he
  omega

/-- Weighted dehomogenization preserves irreducibility of weighted-homogeneous polynomials not
divisible by `X none`. -/
lemma irreducible_dehomog {K : Type} [Field K] {τ : Type}
    {w : Option τ → ℕ} (hw_z : w none = 1) (hw_pos : ∀ v, 1 ≤ w v) {m : ℕ}
    {F : MvPolynomial (Option τ) K}
    (hF_hom : F.IsWeightedHomogeneous w m) (hF_irred : Irreducible F)
    (hF_nz : ¬ MvPolynomial.X none ∣ F) :
    Irreducible (dehomog F) := by
  classical
  have hF0 : F ≠ 0 := hF_irred.ne_zero
  have hd0 : dehomog F ≠ 0 := by
    intro h; exact hF0 ((dehomog_eq_zero_iff_of_isWeightedHomog hw_z hF_hom).mp h)
  have hnu : ¬ IsUnit (dehomog F) := by
    intro hu
    obtain ⟨c, _, hceq⟩ := mvPoly_isUnit_iff_eq_C.mp hu
    have h1 : (MvPolynomial.C c * (MvPolynomial.X none : MvPolynomial (Option τ) K) ^ m).IsWeightedHomogeneous w m := by
      have hX : ((MvPolynomial.X none : MvPolynomial (Option τ) K) ^ m).IsWeightedHomogeneous w m := by
        simpa [hw_z] using (MvPolynomial.isWeightedHomogeneous_X K w none).pow m
      simpa using (MvPolynomial.isWeightedHomogeneous_C w c).mul hX
    have hdiff : (F - MvPolynomial.C c * MvPolynomial.X none ^ m).IsWeightedHomogeneous w m :=
      hF_hom.sub h1
    have hde : dehomog (F - MvPolynomial.C c * MvPolynomial.X none ^ m) = 0 := by
      have hX1 : dehomog (MvPolynomial.X none : MvPolynomial (Option τ) K) = 1 := by simp [dehomog]
      have hCc : dehomog (MvPolynomial.C c : MvPolynomial (Option τ) K) = MvPolynomial.C c := by simp [dehomog]
      rw [map_sub, map_mul, map_pow, hX1, hCc, one_pow, mul_one, hceq, sub_self]
    have hFeq : F = MvPolynomial.C c * MvPolynomial.X none ^ m :=
      sub_eq_zero.mp ((dehomog_eq_zero_iff_of_isWeightedHomog hw_z hdiff).mp hde)
    have hm_pos : 1 ≤ m := weight_pos_of_not_isUnit hw_pos hF_hom hF0 hF_irred.not_isUnit
    have hdvd : MvPolynomial.X none ∣ F := by
      rw [hFeq]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    exact hF_nz hdvd
  refine ⟨hnu, fun a b hab => ?_⟩
  have ha0 : a ≠ 0 := by rintro rfl; simp at hab; exact hd0 hab
  have hb0 : b ≠ 0 := by rintro rfl; simp at hab; exact hd0 hab
  let ha := weightedHomog w a
  let hb := weightedHomog w b
  let da := a.support.sup (fun e => Finsupp.weight (w ∘ some) e)
  let db := b.support.sup (fun e => Finsupp.weight (w ∘ some) e)
  have hha : ha.IsWeightedHomogeneous w da := weightedHomog_isWeightedHomog hw_z a
  have hhb : hb.IsWeightedHomogeneous w db := weightedHomog_isWeightedHomog hw_z b
  have hprod_hom : (ha * hb).IsWeightedHomogeneous w (da + db) := hha.mul hhb
  have hde_prod : dehomog (ha * hb) = dehomog F := by
    rw [map_mul, dehomog_weightedHomog, dehomog_weightedHomog, hab]
  have hF_eq : ∃ k : ℕ, F * MvPolynomial.X none ^ k = ha * hb ∨
      F = ha * hb * MvPolynomial.X none ^ k := by
    by_cases hle : m ≤ da + db
    · refine ⟨da + db - m, Or.inl ?_⟩
      have hX : ((MvPolynomial.X none : MvPolynomial (Option τ) K) ^ (da + db - m)).IsWeightedHomogeneous w (da + db - m) := by
        simpa [hw_z] using (MvPolynomial.isWeightedHomogeneous_X K w none).pow (da + db - m)
      have h1 : (F * MvPolynomial.X none ^ (da + db - m)).IsWeightedHomogeneous w (da + db) := by
        have := hF_hom.mul hX
        rwa [Nat.add_sub_of_le hle] at this
      have hdiff := h1.sub hprod_hom
      have hde : dehomog (F * MvPolynomial.X none ^ (da + db - m) - ha * hb) = 0 := by
        have hX1 : dehomog (MvPolynomial.X none : MvPolynomial (Option τ) K) = 1 := by simp [dehomog]
        rw [map_sub, map_mul, map_pow, hX1, one_pow, mul_one, hde_prod, sub_self]
      exact sub_eq_zero.mp ((dehomog_eq_zero_iff_of_isWeightedHomog hw_z hdiff).mp hde)
    · refine ⟨m - (da + db), Or.inr ?_⟩
      have hX : ((MvPolynomial.X none : MvPolynomial (Option τ) K) ^ (m - (da + db))).IsWeightedHomogeneous w (m - (da + db)) := by
        simpa [hw_z] using (MvPolynomial.isWeightedHomogeneous_X K w none).pow (m - (da + db))
      have h1 : (ha * hb * MvPolynomial.X none ^ (m - (da + db))).IsWeightedHomogeneous w m := by
        have := hprod_hom.mul hX
        rwa [Nat.add_sub_of_le (by omega)] at this
      have hdiff := hF_hom.sub h1
      have hde : dehomog (F - ha * hb * MvPolynomial.X none ^ (m - (da + db))) = 0 := by
        have hX1 : dehomog (MvPolynomial.X none : MvPolynomial (Option τ) K) = 1 := by simp [dehomog]
        rw [map_sub, map_mul, map_pow, hX1, one_pow, mul_one, hde_prod, sub_self]
      exact sub_eq_zero.mp ((dehomog_eq_zero_iff_of_isWeightedHomog hw_z hdiff).mp hde)
  have hF_dvd : F ∣ ha * hb := by
    rcases hF_eq with ⟨k, h1 | h2⟩
    · exact ⟨MvPolynomial.X none ^ k, h1.symm⟩
    · cases k with
      | zero => exact ⟨1, by simpa using h2.symm⟩
      | succ k' =>
        exfalso; apply hF_nz
        rw [h2, pow_succ]
        exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hprime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF_irred
  rcases hprime.dvd_or_dvd hF_dvd with ⟨c, hc⟩ | ⟨c, hc⟩
  · have h1 := congr_arg dehomog hc
    rw [dehomog_weightedHomog, map_mul, hab] at h1
    have hbc : b * dehomog c = 1 := by
      apply mul_left_cancel₀ ha0
      calc a * (b * dehomog c) = a * b * dehomog c := (mul_assoc _ _ _).symm
        _ = a := h1.symm
        _ = a * 1 := (mul_one a).symm
    exact Or.inr (isUnit_iff_exists_inv.mpr ⟨dehomog c, hbc⟩)
  · have h1 := congr_arg dehomog hc
    rw [dehomog_weightedHomog, map_mul, hab] at h1
    have hac : a * dehomog c = 1 := by
      apply mul_left_cancel₀ hb0
      calc b * (a * dehomog c) = a * b * dehomog c := by ring
        _ = b := h1.symm
        _ = b * 1 := (mul_one b).symm
    exact Or.inl (isUnit_iff_exists_inv.mpr ⟨dehomog c, hac⟩)

/-- For a weighted-homogeneous polynomial `H` of weight `d ≥ 2` with `¬ X none ∣ H` and
all variable weights `< d`, its dehomogenization `dehomog H` has `totalDegree ≥ 2`. -/
lemma two_le_totalDegree_dehomog {K : Type} [Field K] {τ : Type} {d : ℕ}
    {w : Option τ → ℕ} (hw_z : w none = 1) (hw_pos : ∀ v, 1 ≤ w v ∧ w v < d)
    (hd : 2 ≤ d) {H : MvPolynomial (Option τ) K}
    (hH_hom : H.IsWeightedHomogeneous w d) (hH0 : H ≠ 0)
    (hH_nz : ¬ MvPolynomial.X none ∣ H) :
    2 ≤ (dehomog H).totalDegree := by
  classical
  have hex : ∃ e ∈ H.support, e none = 0 := by
    by_contra hall
    push Not at hall
    apply hH_nz
    refine ⟨∑ e ∈ H.support, MvPolynomial.monomial (e - Finsupp.single none 1) (H.coeff e), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [H.as_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    refine congr_arg (fun d₀ => MvPolynomial.monomial d₀ (H.coeff e)) ?_
    ext x
    cases x with
    | none =>
      have hpos : 0 < e none := Nat.pos_of_ne_zero (hall e he)
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_eq_same]
      omega
    | some t =>
      simp [Finsupp.single_eq_of_ne (Option.some_ne_none t).symm]
  rcases hex with ⟨e, he, he_none⟩
  let e' : τ →₀ ℕ := e.comapDomain some (Option.some_injective τ).injOn
  have he'_mem : e' ∈ (dehomog H).support := by
    rw [MvPolynomial.mem_support_iff, coeff_dehomog_of_isWeightedHomog hw_z hH_hom he]
    exact MvPolynomial.mem_support_iff.mp he
  have hwe' : Finsupp.weight (w ∘ some) e' = d := by
    have hwe : Finsupp.weight w e = d := hH_hom (MvPolynomial.mem_support_iff.mp he)
    have hsp := weight_option_split hw_z e
    change Finsupp.weight w e = e none + Finsupp.weight (w ∘ some) e' at hsp
    omega
  have hdeg_ge2 : 2 ≤ e'.sum (fun _ k => k) := by
    by_contra hlt
    have hle1 : e'.sum (fun _ k => k) ≤ 1 := by omega
    have hwt_lt : Finsupp.weight (w ∘ some) e' < d := by
      simp only [Finsupp.weight_apply, Finsupp.sum]
      calc ∑ t ∈ e'.support, e' t * w (some t)
          ≤ ∑ t ∈ e'.support, e' t * (d - 1) := by
            refine Finset.sum_le_sum fun t _ => Nat.mul_le_mul_left _ ?_
            have := (hw_pos (some t)).2; omega
        _ = (∑ t ∈ e'.support, e' t) * (d - 1) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (d - 1) := Nat.mul_le_mul_right _ hle1
        _ < d := by omega
    omega
  exact le_trans hdeg_ge2 (MvPolynomial.le_totalDegree he'_mem)

/-! ## 2. `deglex` Leading-Coefficient Clearing, Multivariate Gauss's Lemma & Specialization -/

/-- **Leading-coefficient denominator clearing (`deglex` induction)**: In `R[y_1, ..., y_r]` over an
integral domain `R`, if `C t * g = p * Q` (`t ≠ 0`, `p ≠ 0`), then `p ∣ C (lc(p)^k) * g` for some
`k : ℕ`, where `lc(p)` is the `deglex`-leading coefficient of `p`. -/
lemma dvd_C_leadingCoeff_pow_mul {R : Type*} [CommRing R] [IsDomain R] {r : ℕ}
    {p g Q : MvPolynomial (Fin r) R} {t : R} (ht : t ≠ 0) (hp : p ≠ 0)
    (heq : MvPolynomial.C t * g = p * Q) :
    ∃ k : ℕ, p ∣ MvPolynomial.C ((MonomialOrder.degLex.leadingCoeff p) ^ k) * g := by
  classical
  let m : MonomialOrder (Fin r) := MonomialOrder.degLex
  let c : R := m.leadingCoeff p
  have hc : c ≠ 0 := m.leadingCoeff_ne_zero_iff.mpr hp
  suffices ∀ n (g Q : MvPolynomial (Fin r) R), Q.support.card ≤ n →
      MvPolynomial.C t * g = p * Q → ∃ k : ℕ, p ∣ MvPolynomial.C (c ^ k) * g from
    this Q.support.card g Q le_rfl heq
  intro n
  induction n with
  | zero =>
    intro g Q hQ hEq
    have hQ0 : Q = 0 := by
      rw [← MvPolynomial.support_eq_empty]
      exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hQ)
    rw [hQ0, mul_zero] at hEq
    have hg0 : g = 0 := by
      rcases mul_eq_zero.mp hEq with hCt | hg
      · exact absurd (MvPolynomial.C_eq_zero.mp hCt) ht
      · exact hg
    exact ⟨0, by simp [hg0]⟩
  | succ n ih =>
    intro g Q hQ hEq
    by_cases hQ0 : Q = 0
    · rw [hQ0, mul_zero] at hEq
      have hg0 : g = 0 := by
        rcases mul_eq_zero.mp hEq with hCt | hg
        · exact absurd (MvPolynomial.C_eq_zero.mp hCt) ht
        · exact hg
      exact ⟨0, by simp [hg0]⟩
    · let β₀ := m.degree Q
      let b : R := m.leadingCoeff Q
      have hb : b ≠ 0 := m.leadingCoeff_ne_zero_iff.mpr hQ0
      have hβ₀_mem : β₀ ∈ Q.support := MvPolynomial.mem_support_iff.mpr hb
      have hcoeff_eq : t * g.coeff (m.degree p + β₀) = c * b := by
        have h1 := congr_arg (fun f => f.coeff (m.degree p + β₀)) hEq
        rw [MvPolynomial.coeff_C_mul] at h1
        have h2 := m.coeff_mul_of_degree_add (f := p) (g := Q)
        exact h1.trans h2
      let a : R := g.coeff (m.degree p + β₀)
      let g' : MvPolynomial (Fin r) R := MvPolynomial.C c * g - MvPolynomial.monomial β₀ a * p
      let Q' : MvPolynomial (Fin r) R := MvPolynomial.C c * Q - MvPolynomial.monomial β₀ (c * b)
      have hEq' : MvPolynomial.C t * g' = p * Q' := by
        simp only [g', Q', mul_sub]
        have h1 : MvPolynomial.C t * (MvPolynomial.C c * g) = p * (MvPolynomial.C c * Q) := by
          calc MvPolynomial.C t * (MvPolynomial.C c * g)
              = MvPolynomial.C c * (MvPolynomial.C t * g) := by ring
            _ = MvPolynomial.C c * (p * Q) := by rw [hEq]
            _ = p * (MvPolynomial.C c * Q) := by ring
        have h2 : MvPolynomial.C t * (MvPolynomial.monomial β₀ a * p) =
            p * MvPolynomial.monomial β₀ (c * b) := by
          rw [← mul_assoc, MvPolynomial.C_mul_monomial, hcoeff_eq, mul_comm]
        rw [h1, h2]
      have hQ'_sub : Q'.support ⊆ Q.support.erase β₀ := by
        intro e he
        rw [MvPolynomial.mem_support_iff] at he
        rw [Finset.mem_erase]
        constructor
        · intro heβ
          subst heβ
          apply he
          simp only [Q', MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul,
            MvPolynomial.coeff_monomial, if_pos rfl]
          exact sub_self _
        · rw [MvPolynomial.mem_support_iff]
          intro hQe0
          apply he
          by_cases heβ : e = β₀
          · subst heβ; exact absurd hQe0 (MvPolynomial.mem_support_iff.mp hβ₀_mem)
          · simp [Q', MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, Ne.symm heβ, hQe0]
      have hQ'_card : Q'.support.card ≤ n := by
        have h1 := Finset.card_le_card hQ'_sub
        rw [Finset.card_erase_of_mem hβ₀_mem] at h1
        have hpos : 1 ≤ Q.support.card := Finset.card_pos.mpr ⟨β₀, hβ₀_mem⟩
        omega
      obtain ⟨k, ⟨U, hU⟩⟩ := ih g' Q' hQ'_card hEq'
      refine ⟨k + 1, ⟨U + MvPolynomial.C (c ^ k) * MvPolynomial.monomial β₀ a, ?_⟩⟩
      have : MvPolynomial.C (c ^ (k + 1)) * g =
          MvPolynomial.C (c ^ k) * g' + MvPolynomial.C (c ^ k) * (MvPolynomial.monomial β₀ a * p) := by
        simp only [g', pow_succ, map_mul]
        ring
      rw [this, hU]
      ring

/-- **Multivariate Gauss's Lemma (UFD prime cancellation)**: Over a UFD `R`, if `f ∈ R[y_1, ..., y_r]`
factors in `(FractionRing R)[y_1, ..., y_r]` as a product of two polynomials of positive total
degree, then `f` is reducible in `R[y_1, ..., y_r]` (as a product of two non-units of positive
`y`-degree). -/
lemma reducible_of_reducible_fractionRing {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {r : ℕ} {f : MvPolynomial (Fin r) R}
    (hf_red : ∃ U V : MvPolynomial (Fin r) (FractionRing R),
      MvPolynomial.map (algebraMap R (FractionRing R)) f = U * V ∧
      0 < U.totalDegree ∧ 0 < V.totalDegree) :
    ∃ U₀ V₀ : MvPolynomial (Fin r) R, f = U₀ * V₀ ∧ 0 < U₀.totalDegree ∧ 0 < V₀.totalDegree := by
  classical
  rcases hf_red with ⟨U, V, hUV, hUdeg, hVdeg⟩
  have clear : ∀ P : MvPolynomial (Fin r) (FractionRing R),
      ∃ (d : R) (P' : MvPolynomial (Fin r) R), d ≠ 0 ∧
        MvPolynomial.map (algebraMap R (FractionRing R)) P' =
          MvPolynomial.C (algebraMap R (FractionRing R) d) * P := by
    intro P
    have hcoeff : ∀ e ∈ P.support, ∃ (n : R) (d : nonZeroDivisors R),
        P.coeff e = IsLocalization.mk' (FractionRing R) n d := by
      intro e _
      obtain ⟨⟨n, d⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) (P.coeff e)
      exact ⟨n, d, h.symm⟩
    choose num den hnd using hcoeff
    let D : R := ∏ e ∈ P.support.attach, (den e.1 e.2 : R)
    have hD0 : D ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun e _ => nonZeroDivisors.ne_zero (den e.1 e.2).2
    let P' : MvPolynomial (Fin r) R :=
      ∑ e ∈ P.support.attach,
        MvPolynomial.monomial e.1 (num e.1 e.2 * ∏ e' ∈ P.support.attach.erase e, (den e'.1 e'.2 : R))
    refine ⟨D, P', hD0, ?_⟩
    ext e
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
    by_cases he : e ∈ P.support
    · have he_att : (⟨e, he⟩ : {x // x ∈ P.support}) ∈ P.support.attach := Finset.mem_attach _ _
      simp only [P', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single ⟨e, he⟩]
      · rw [if_pos rfl, map_mul, hnd e he]
        have hD_split : D = (den e he : R) * ∏ e' ∈ P.support.attach.erase ⟨e, he⟩, (den e'.1 e'.2 : R) :=
          (Finset.mul_prod_erase P.support.attach (fun x => (den x.1 x.2 : R)) he_att).symm
        rw [hD_split, map_mul]
        calc algebraMap R (FractionRing R) (num e he) *
              algebraMap R (FractionRing R) (∏ e' ∈ P.support.attach.erase ⟨e, he⟩, (den e'.1 e'.2 : R))
            = (IsLocalization.mk' (FractionRing R) (num e he) (den e he) *
                algebraMap R (FractionRing R) (den e he : R)) *
              algebraMap R (FractionRing R) (∏ e' ∈ P.support.attach.erase ⟨e, he⟩, (den e'.1 e'.2 : R)) := by
                rw [IsLocalization.mk'_spec]
          _ = algebraMap R (FractionRing R) (den e he : R) *
              algebraMap R (FractionRing R) (∏ e' ∈ P.support.attach.erase ⟨e, he⟩, (den e'.1 e'.2 : R)) *
              IsLocalization.mk' (FractionRing R) (num e he) (den e he) := by ring
      · intro x _ hne
        rw [if_neg]; exact fun h => hne (Subtype.ext h)
      · intro h; exact absurd he_att h
    · have hPe0 : P.coeff e = 0 := MvPolynomial.notMem_support_iff.mp he
      rw [hPe0, mul_zero]
      simp only [P', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_zero, map_zero]
      intro x _
      rw [if_neg]; rintro rfl; exact he x.2
  obtain ⟨d₁, U', hd₁, hU'⟩ := clear U
  obtain ⟨d₂, V', hd₂, hV'⟩ := clear V
  have hprod : MvPolynomial.C (d₁ * d₂) * f = U' * V' := by
    apply MvPolynomial.map_injective (algebraMap R (FractionRing R))
      (IsFractionRing.injective R (FractionRing R))
    simp only [map_mul, MvPolynomial.map_C]
    rw [hU', hV', hUV]
    ring
  have hU'deg : 0 < U'.totalDegree := by
    obtain ⟨e, he, hpos⟩ : ∃ e ∈ U.support, 0 < e.sum (fun _ k => k) := by
      by_contra hall; push Not at hall
      have : U.totalDegree ≤ 0 := Finset.sup_le fun e he => hall e he
      omega
    have he' : e ∈ U'.support := by
      rw [MvPolynomial.mem_support_iff]
      intro hc0
      have h1 := congr_arg (fun p => p.coeff e) hU'
      rw [MvPolynomial.coeff_map, hc0, map_zero, MvPolynomial.coeff_C_mul] at h1
      rcases mul_eq_zero.mp h1.symm with hd0 | hUe0
      · exact hd₁ ((IsFractionRing.injective R (FractionRing R)) (by simpa using hd0))
      · exact MvPolynomial.mem_support_iff.mp he hUe0
    exact lt_of_lt_of_le hpos (MvPolynomial.le_totalDegree he')
  have hV'deg : 0 < V'.totalDegree := by
    obtain ⟨e, he, hpos⟩ : ∃ e ∈ V.support, 0 < e.sum (fun _ k => k) := by
      by_contra hall; push Not at hall
      have : V.totalDegree ≤ 0 := Finset.sup_le fun e he => hall e he
      omega
    have he' : e ∈ V'.support := by
      rw [MvPolynomial.mem_support_iff]
      intro hc0
      have h1 := congr_arg (fun p => p.coeff e) hV'
      rw [MvPolynomial.coeff_map, hc0, map_zero, MvPolynomial.coeff_C_mul] at h1
      rcases mul_eq_zero.mp h1.symm with hd0 | hVe0
      · exact hd₂ ((IsFractionRing.injective R (FractionRing R)) (by simpa using hd0))
      · exact MvPolynomial.mem_support_iff.mp he hVe0
    exact lt_of_lt_of_le hpos (MvPolynomial.le_totalDegree he')
  obtain ⟨facs, hfacs_irred, hfacs_assoc⟩ :=
    UniqueFactorizationMonoid.exists_prime_factors (d₁ * d₂) (mul_ne_zero hd₁ hd₂)
  suffices ∀ (facs : Multiset R) (d : R) (U' V' : MvPolynomial (Fin r) R),
      (∀ p ∈ facs, Irreducible p) → Associated facs.prod d →
      MvPolynomial.C d * f = U' * V' → 0 < U'.totalDegree → 0 < V'.totalDegree →
      ∃ U₀ V₀ : MvPolynomial (Fin r) R, f = U₀ * V₀ ∧ 0 < U₀.totalDegree ∧ 0 < V₀.totalDegree from
    this facs (d₁ * d₂) U' V' (fun b hb => (hfacs_irred b hb).irreducible) hfacs_assoc hprod hU'deg hV'deg
  intro facs
  induction facs using Multiset.induction_on with
  | empty =>
    intro d U' V' _ hassoc hEq hUd hVd
    rw [Multiset.prod_zero] at hassoc
    have hdu : IsUnit d := hassoc.isUnit_iff.mp isUnit_one
    rcases hdu with ⟨u, rfl⟩
    refine ⟨MvPolynomial.C (u⁻¹ : Rˣ).val * U', V', ?_, ?_, hVd⟩
    · rw [mul_assoc, ← hEq, ← mul_assoc, ← map_mul]; simp
    · have hsupp : (MvPolynomial.C (u⁻¹ : Rˣ).val * U').support = U'.support := by
        ext e; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul]
      simpa [MvPolynomial.totalDegree, hsupp] using hUd
  | cons p s ih =>
    intro d U' V' hfacs hassoc hEq hUd hVd
    have hp_irred : Irreducible p := hfacs p (Multiset.mem_cons_self p s)
    have hs_irred : ∀ q ∈ s, Irreducible q := fun q hq => hfacs q (Multiset.mem_cons_of_mem hq)
    have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irred
    rw [Multiset.prod_cons] at hassoc
    rcases hassoc with ⟨u, hu⟩
    let d' : R := s.prod * u
    have hd' : d = p * d' := by rw [← hu]; ring
    have hs_assoc : Associated s.prod d' := ⟨u, rfl⟩
    have hCp_prime : Prime (MvPolynomial.C p : MvPolynomial (Fin r) R) := by
      have hI : (Ideal.span ({p} : Set R)).IsPrime :=
        (Ideal.span_singleton_prime hp_prime.ne_zero).mpr hp_prime
      haveI : IsDomain (R ⧸ Ideal.span ({p} : Set R)) := Ideal.Quotient.isDomain _
      have hker : RingHom.ker (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span ({p} : Set R))) :
          MvPolynomial (Fin r) R →+* MvPolynomial (Fin r) (R ⧸ Ideal.span ({p} : Set R))) =
          Ideal.span ({MvPolynomial.C p} : Set _) := by
        ext g
        rw [RingHom.mem_ker, Ideal.mem_span_singleton]
        constructor
        · intro hg0
          have hdiv : ∀ e, p ∣ g.coeff e := by
            intro e
            have h1 := congr_arg (fun q => q.coeff e) hg0
            rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero] at h1
            exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1)
          choose q hq using hdiv
          refine ⟨∑ e ∈ g.support, MvPolynomial.monomial e (q e), ?_⟩
          ext e
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
          by_cases he : e ∈ g.support
          · rw [Finset.sum_eq_single e]
            · simp [MvPolynomial.coeff_monomial, hq e]
            · intro d₀ _ hne; simp [MvPolynomial.coeff_monomial, hne]
            · intro h; exact absurd he h
          · rw [Finset.sum_eq_zero, mul_zero]
            · exact MvPolynomial.notMem_support_iff.mp he
            · intro d₀ hd₀
              rw [MvPolynomial.coeff_monomial, if_neg]
              intro h; exact he (h ▸ hd₀)
        · rintro ⟨q, rfl⟩
          rw [map_mul, MvPolynomial.map_C]
          have : Ideal.Quotient.mk (Ideal.span ({p} : Set R)) p = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
          simp [this]
      have hCp_span : (Ideal.span ({MvPolynomial.C p} : Set (MvPolynomial (Fin r) R))).IsPrime := by
        rw [← hker]
        exact RingHom.ker_isPrime _
      exact (Ideal.span_singleton_prime (by simp [hp_prime.ne_zero])).mp hCp_span
    have hCp_dvd : MvPolynomial.C p ∣ U' * V' := by
      rw [← hEq, hd', map_mul, mul_assoc]; exact dvd_mul_right _ _
    rcases hCp_prime.dvd_or_dvd hCp_dvd with ⟨U₁, hU₁⟩ | ⟨V₁, hV₁⟩
    · have hEq1 : MvPolynomial.C d' * f = U₁ * V' := by
        apply mul_left_cancel₀ (a := MvPolynomial.C p) (by simp [hp_prime.ne_zero])
        calc MvPolynomial.C p * (MvPolynomial.C d' * f)
            = MvPolynomial.C (p * d') * f := by rw [← mul_assoc, ← map_mul]
          _ = MvPolynomial.C d * f := by rw [← hd']
          _ = U' * V' := hEq
          _ = MvPolynomial.C p * (U₁ * V') := by rw [hU₁, mul_assoc]
      have hU₁d : 0 < U₁.totalDegree := by
        have hsupp : U'.support = U₁.support := by
          ext e
          rw [hU₁, MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff,
            MvPolynomial.coeff_C_mul]
          exact mul_ne_zero_iff_left hp_prime.ne_zero
        simpa [MvPolynomial.totalDegree, hsupp] using hUd
      exact ih d' U₁ V' hs_irred hs_assoc hEq1 hU₁d hVd
    · have hEq1 : MvPolynomial.C d' * f = U' * V₁ := by
        apply mul_left_cancel₀ (a := MvPolynomial.C p) (by simp [hp_prime.ne_zero])
        calc MvPolynomial.C p * (MvPolynomial.C d' * f)
            = MvPolynomial.C (p * d') * f := by rw [← mul_assoc, ← map_mul]
          _ = MvPolynomial.C d * f := by rw [← hd']
          _ = U' * V' := hEq
          _ = MvPolynomial.C p * (U' * V₁) := by rw [hV₁]; ring
      have hV₁d : 0 < V₁.totalDegree := by
        have hsupp : V'.support = V₁.support := by
          ext e
          rw [hV₁, MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff,
            MvPolynomial.coeff_C_mul]
          exact mul_ne_zero_iff_left hp_prime.ne_zero
        simpa [MvPolynomial.totalDegree, hsupp] using hVd
      exact ih d' U' V₁ hs_irred hs_assoc hEq1 hUd hV₁d

/-- **Specialization `F(z) → F` (infinite field)**: If `f ∈ F[y_1, ..., y_r]` over an infinite field
`F` is reducible in `(FractionRing (Polynomial F))[y_1, ..., y_r]`, then `f` is reducible in
`F[y_1, ..., y_r]`. -/
lemma not_irreducible_of_not_irreducible_ratFunc {F : Type*} [Field F] [Infinite F]
    {r : ℕ} {f : MvPolynomial (Fin r) F}
    (hf_red : ¬ Irreducible (MvPolynomial.map
      ((algebraMap (Polynomial F) (FractionRing (Polynomial F))).comp Polynomial.C) f)) :
    ¬ Irreducible f := by
  classical
  intro hf_irred
  apply hf_red
  have hf0 : f ≠ 0 := hf_irred.ne_zero
  have hf_deg : 0 < f.totalDegree := by
    by_contra h0
    have hd0 : f.totalDegree = 0 := by omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hd0
    have hc0 : f.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at hd0; exact hf0 hd0
    exact hf_irred.not_isUnit (hd0 ▸ (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
  let ι : F →+* FractionRing (Polynomial F) :=
    (algebraMap (Polynomial F) (FractionRing (Polynomial F))).comp Polynomial.C
  have hι_inj : Function.Injective ι :=
    (IsFractionRing.injective (Polynomial F) (FractionRing (Polynomial F))).comp
      Polynomial.C_injective
  have hmap_deg : (MvPolynomial.map ι f).totalDegree = f.totalDegree := by
    have hsupp : (MvPolynomial.map ι f).support = f.support := by
      ext e
      simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
      exact ⟨fun h h0 => h (by rw [h0, map_zero]), fun h h0 => h (hι_inj (by rwa [map_zero]))⟩
    simp [MvPolynomial.totalDegree, hsupp]
  refine ⟨?_, fun U V hUV => ?_⟩
  · intro hu
    have h0 : (MvPolynomial.map ι f).totalDegree = 0 := by
      obtain ⟨c, _, hc⟩ := mvPoly_isUnit_iff_eq_C.mp hu
      rw [hc, MvPolynomial.totalDegree_C]
    omega
  · by_contra hnu
    push Not at hnu
    rcases hnu with ⟨hU_nu, hV_nu⟩
    have hU0 : U ≠ 0 := by
      rintro rfl; simp at hUV
      exact hf0 (MvPolynomial.map_injective ι hι_inj (by rw [hUV, map_zero]))
    have hV0 : V ≠ 0 := by
      rintro rfl; simp at hUV
      exact hf0 (MvPolynomial.map_injective ι hι_inj (by rw [hUV, map_zero]))
    have hU_deg : 0 < U.totalDegree := by
      by_contra h0
      have hd0 : U.totalDegree = 0 := by omega
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hd0
      have hc0 : U.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at hd0; exact hU0 hd0
      exact hU_nu (hd0 ▸ (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
    have hV_deg : 0 < V.totalDegree := by
      by_contra h0
      have hd0 : V.totalDegree = 0 := by omega
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hd0
      have hc0 : V.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at hd0; exact hV0 hd0
      exact hV_nu (hd0 ▸ (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
    have hmap_eq : MvPolynomial.map (algebraMap (Polynomial F) (FractionRing (Polynomial F)))
        (MvPolynomial.map Polynomial.C f) = U * V := by
      rw [MvPolynomial.map_map]; exact hUV
    obtain ⟨U₀, V₀, hUV₀, hU₀d, hV₀d⟩ :=
      reducible_of_reducible_fractionRing ⟨U, V, hmap_eq, hU_deg, hV_deg⟩
    obtain ⟨eU, heU, heU_pos⟩ : ∃ e ∈ U₀.support, 0 < e.sum (fun _ k => k) := by
      by_contra hall; push Not at hall
      have : U₀.totalDegree ≤ 0 := Finset.sup_le fun e he => hall e he
      omega
    obtain ⟨eV, heV, heV_pos⟩ : ∃ e ∈ V₀.support, 0 < e.sum (fun _ k => k) := by
      by_contra hall; push Not at hall
      have : V₀.totalDegree ≤ 0 := Finset.sup_le fun e he => hall e he
      omega
    let W : Polynomial F := U₀.coeff eU * V₀.coeff eV
    have hW0 : W ≠ 0 :=
      mul_ne_zero (MvPolynomial.mem_support_iff.mp heU) (MvPolynomial.mem_support_iff.mp heV)
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset W.roots.toFinset
    have hWc : W.eval c ≠ 0 := by
      intro h0
      exact hc (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hW0).mpr h0))
    have hUc : (U₀.coeff eU).eval c ≠ 0 := left_ne_zero_of_mul (by simpa [W] using hWc)
    have hVc : (V₀.coeff eV).eval c ≠ 0 := right_ne_zero_of_mul (by simpa [W] using hWc)
    let ev : MvPolynomial (Fin r) (Polynomial F) →+* MvPolynomial (Fin r) F :=
      MvPolynomial.map (Polynomial.evalRingHom c)
    have hf_ev : f = ev U₀ * ev V₀ := by
      have h1 := congr_arg ev hUV₀
      rw [map_mul] at h1
      have h2 : ev (MvPolynomial.map Polynomial.C f) = f := by
        rw [MvPolynomial.map_map]
        have : (Polynomial.evalRingHom c).comp Polynomial.C = RingHom.id F := by
          ext x; simp
        rw [this, MvPolynomial.map_id]
      exact h2.symm.trans h1
    have hUev_nu : ¬ IsUnit (ev U₀) := by
      intro hu
      obtain ⟨a, _, ha⟩ := mvPoly_isUnit_iff_eq_C.mp hu
      have hdeg0 : (ev U₀).totalDegree = 0 := by rw [ha, MvPolynomial.totalDegree_C]
      have hmem : eU ∈ (ev U₀).support := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]; exact hUc
      have := MvPolynomial.le_totalDegree hmem
      omega
    have hVev_nu : ¬ IsUnit (ev V₀) := by
      intro hu
      obtain ⟨a, _, ha⟩ := mvPoly_isUnit_iff_eq_C.mp hu
      have hdeg0 : (ev V₀).totalDegree = 0 := by rw [ha, MvPolynomial.totalDegree_C]
      have hmem : eV ∈ (ev V₀).support := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]; exact hVc
      have := MvPolynomial.le_totalDegree hmem
      omega
    rcases hf_irred.isUnit_or_isUnit hf_ev with h | h
    · exact hUev_nu h
    · exact hVev_nu h

/-! ## 3. Greedy Absolute-Irreducibility Block Split -/

/-- **Divisibility descent across a field extension**: If `ι : E →+* L` is a field homomorphism
and `map ι p ∣ map ι f` in `L[y_1, ..., y_n]`, then `p ∣ f` in `E[y_1, ..., y_n]`. -/
lemma dvd_of_map_dvd_field {E L : Type*} [Field E] [Field L] {n : ℕ}
    (ι : E →+* L) {f p : MvPolynomial (Fin n) E}
    (hdvd : MvPolynomial.map ι p ∣ MvPolynomial.map ι f) :
    p ∣ f := by
  classical
  letI : Algebra E L := ι.toAlgebra
  have hker : LinearMap.ker (Algebra.linearMap E L) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact ι.injective
  obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap E L) hker
  have hℓ_map : ∀ a : E, ℓ (ι a) = a := fun a => by
    have h1 := LinearMap.congr_fun hℓ a
    exact h1
  have hℓ_mul : ∀ (a : E) (x : L), ℓ (ι a * x) = a * ℓ x := fun a x => by
    have : ι a * x = a • x := rfl
    rw [this, ℓ.map_smul, smul_eq_mul]
  rcases hdvd with ⟨q, hq⟩
  refine ⟨∑ e ∈ q.support, MvPolynomial.monomial e (ℓ (q.coeff e)), ?_⟩
  ext e
  rw [MvPolynomial.coeff_mul]
  have hq_coeff : ∀ d, (∑ e₀ ∈ q.support, MvPolynomial.monomial e₀ (ℓ (q.coeff e₀))).coeff d =
      ℓ (q.coeff d) := by
    intro d
    rw [MvPolynomial.coeff_sum]
    by_cases hd : d ∈ q.support
    · rw [Finset.sum_eq_single d]
      · simp [MvPolynomial.coeff_monomial]
      · intro b _ hne; simp [MvPolynomial.coeff_monomial, hne]
      · intro h; exact absurd hd h
    · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp hd, map_zero]
      intro b hb
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro h; exact hd (h ▸ hb)
  have hsum : ∑ x ∈ Finset.antidiagonal e, p.coeff x.1 * ℓ (q.coeff x.2) =
      ℓ ((MvPolynomial.map ι p * q).coeff e) := by
    rw [MvPolynomial.coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [MvPolynomial.coeff_map, hℓ_mul]
  calc f.coeff e = ℓ (ι (f.coeff e)) := (hℓ_map _).symm
    _ = ℓ ((MvPolynomial.map ι f).coeff e) := by rw [MvPolynomial.coeff_map]
    _ = ℓ ((MvPolynomial.map ι p * q).coeff e) := by rw [hq]
    _ = ∑ x ∈ Finset.antidiagonal e, p.coeff x.1 * ℓ (q.coeff x.2) := hsum.symm
    _ = ∑ x ∈ Finset.antidiagonal e,
        p.coeff x.1 * (∑ e₀ ∈ q.support, MvPolynomial.monomial e₀ (ℓ (q.coeff e₀))).coeff x.2 := by
      refine Finset.sum_congr rfl fun x _ => by rw [hq_coeff]

lemma multiset_rel_card_eq {α β : Type*} {r : α → β → Prop}
    {s : Multiset α} {t : Multiset β} (h : Multiset.Rel r s t) : s.card = t.card := by
  induction h with
  | zero => rfl
  | cons _ _ ih => simp [ih]

/-- Helper: in `Polynomial S` over a UFD `S`, any polynomial `q₁` of positive degree has a
primitive divisor `q₀` of positive degree such that `q₁ = C c * q₀` for some `c ≠ 0` and no prime
of `S` divides all coefficients of `q₀`. -/
lemma exists_primitive_part_poly {S : Type*} [CommRing S] [IsDomain S]
    [UniqueFactorizationMonoid S] {q₁ : Polynomial S} (hq₁ : 0 < q₁.natDegree) :
    ∃ (c : S) (q₀ : Polynomial S), c ≠ 0 ∧ q₁ = Polynomial.C c * q₀ ∧ 0 < q₀.natDegree ∧
      ∀ p : S, Prime p → ¬ Polynomial.C p ∣ q₀ := by
  classical
  have hq₁0 : q₁ ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hq₁; omega
  have hlc0 : q₁.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq₁0
  obtain ⟨facs, hfacs_p, hfacs_a⟩ := UniqueFactorizationMonoid.exists_prime_factors q₁.leadingCoeff hlc0
  suffices ∀ (n : ℕ) (q : Polynomial S), (hq0 : q ≠ 0) →
      (∃ facs : Multiset S, (∀ p ∈ facs, Prime p) ∧ Associated facs.prod q.leadingCoeff ∧ facs.card ≤ n) →
      0 < q.natDegree →
      ∃ (c : S) (q₀ : Polynomial S), c ≠ 0 ∧ q = Polynomial.C c * q₀ ∧ 0 < q₀.natDegree ∧
        ∀ p : S, Prime p → ¬ Polynomial.C p ∣ q₀ from
    this facs.card q₁ hq₁0 ⟨facs, hfacs_p, hfacs_a, le_rfl⟩ hq₁
  intro n
  induction n with
  | zero =>
    intro q hq0 ⟨fs, hfs_p, hfs_a, hfs_c⟩ hdeg
    have hfs0 : fs = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hfs_c)
    rw [hfs0, Multiset.prod_zero] at hfs_a
    have hlcu : IsUnit q.leadingCoeff := hfs_a.isUnit_iff.mp isUnit_one
    refine ⟨1, q, one_ne_zero, by simp, hdeg, fun p hp ⟨r, hr⟩ => ?_⟩
    have hlc_eq : q.leadingCoeff = p * r.leadingCoeff := by
      rw [hr, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    have hpu : IsUnit p := isUnit_of_dvd_unit ⟨r.leadingCoeff, hlc_eq⟩ hlcu
    exact hp.not_unit hpu
  | succ n ih =>
    intro q hq0 ⟨fs, hfs_p, hfs_a, hfs_c⟩ hdeg
    by_cases hprim : ∀ p : S, Prime p → ¬ Polynomial.C p ∣ q
    · exact ⟨1, q, one_ne_zero, by simp, hdeg, hprim⟩
    · push Not at hprim
      rcases hprim with ⟨p, hp, ⟨q', hq'⟩⟩
      have hq'0 : q' ≠ 0 := by rintro rfl; simp at hq'; exact hq0 hq'
      have hdeg' : q'.natDegree = q.natDegree := by
        rw [hq', Polynomial.natDegree_C_mul hp.ne_zero]
      have hlc_eq : q.leadingCoeff = p * q'.leadingCoeff := by
        rw [hq', Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      have hlc'0 : q'.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq'0
      obtain ⟨fs', hfs'_p, hfs'_a⟩ := UniqueFactorizationMonoid.exists_prime_factors q'.leadingCoeff hlc'0
      have hcard_lt : fs'.card ≤ n := by
        have hrel := UniqueFactorizationMonoid.factors_unique
          (f := p ::ₘ fs') (g := fs)
          (fun x hx => by
            rcases Multiset.mem_cons.mp hx with rfl | hx'
            · exact hp.irreducible
            · exact (hfs'_p x hx').irreducible)
          (fun x hx => (hfs_p x hx).irreducible)
          (by
            rw [Multiset.prod_cons]
            exact (hfs'_a.mul_left p).trans (hlc_eq ▸ hfs_a.symm))
        have hlen : (p ::ₘ fs').card = fs.card := multiset_rel_card_eq hrel
        rw [Multiset.card_cons] at hlen
        omega
      obtain ⟨c, q₀, hc0, hq₀, hdeg₀, hprim₀⟩ :=
        ih q' hq'0 ⟨fs', hfs'_p, hfs'_a, hcard_lt⟩ (hdeg' ▸ hdeg)
      refine ⟨p * c, q₀, mul_ne_zero hp.ne_zero hc0, ?_, hdeg₀, hprim₀⟩
      rw [hq', hq₀, map_mul, mul_assoc]

/-- **No block-only factor over algebraic closure (univariate Bézout)**: Over a field `E` with
`L := AlgebraicClosure E`, if `F ∈ E[Fin n_s ⊕ Fin n_in]` (`F ≠ 0`) has no non-unit factor in
`E[Fin n_s]`, then `map F` has no non-unit factor in `L[Fin n_s]`. -/
lemma no_out_factor_over_algClos {E : Type} [Field E] {n_s n_in : ℕ}
    {F : MvPolynomial (Fin n_s ⊕ Fin n_in) E} (hF0 : F ≠ 0)
    (hF_no : ∀ g : MvPolynomial (Fin n_s) E, MvPolynomial.rename Sum.inl g ∣ F → IsUnit g)
    (G : MvPolynomial (Fin n_s) (AlgebraicClosure E))
    (hG_dvd : MvPolynomial.rename Sum.inl G ∣ MvPolynomial.map (algebraMap E (AlgebraicClosure E)) F) :
    IsUnit G := by
  classical
  let L := AlgebraicClosure E
  by_contra hG_nu
  have hG0 : G ≠ 0 := by
    rintro rfl
    simp only [map_zero, zero_dvd_iff] at hG_dvd
    exact hF0 (MvPolynomial.map_injective _ (algebraMap E L).injective (by rwa [map_zero]))
  have hG_deg : 0 < G.totalDegree := by
    by_contra h0
    have hd0 : G.totalDegree = 0 := by omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hd0
    have hc0 : G.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at hd0; exact hG0 hd0
    exact hG_nu (hd0 ▸ (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
  obtain ⟨i, hi⟩ : ∃ i : Fin n_s, i ∈ G.vars := by
    obtain ⟨e, he, hpos⟩ : ∃ e ∈ G.support, 0 < e.sum (fun _ k => k) := by
      by_contra hall; push Not at hall
      have : G.totalDegree ≤ 0 := Finset.sup_le fun e he => hall e he
      omega
    obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
      by_contra hall; push Not at hall
      have he0 : e = 0 := Finsupp.ext hall
      rw [he0] at hpos; simp at hpos
    exact ⟨i, mem_vars_of_mem_support he hi⟩
  -- Isolate variable i in Fin n_s: S = E[{x // x ≠ i}], M = FractionRing S, L' = AlgebraicClosure M
  let S := MvPolynomial {x : Fin n_s // x ≠ i} E
  let M := FractionRing S
  let L' := AlgebraicClosure M
  let eS : MvPolynomial (Fin n_s) E ≃ₐ[E] Polynomial S :=
    (MvPolynomial.renameEquiv E (Equiv.optionSubtypeNe i).symm).trans
      (MvPolynomial.optionEquivLeft E {x : Fin n_s // x ≠ i})
  -- Coefficient ring map E[Fin n_s] →+* Polynomial M
  let toPM : MvPolynomial (Fin n_s) E →+* Polynomial M :=
    (Polynomial.mapRingHom (algebraMap S M)).comp eS.toRingHom
  -- Split F as MvPolynomial (Fin n_in) (MvPolynomial (Fin n_s) E)
  let eF : MvPolynomial (Fin n_s ⊕ Fin n_in) E ≃ₐ[E]
      MvPolynomial (Fin n_in) (MvPolynomial (Fin n_s) E) :=
    (MvPolynomial.renameEquiv E (Equiv.sumComm (Fin n_s) (Fin n_in))).trans
      (MvPolynomial.sumAlgEquiv E (Fin n_in) (Fin n_s))
  let F_in := eF F
  -- Ideal in the PID Polynomial M generated by all coefficients of F_in
  let J : Ideal (Polynomial M) := Ideal.span (Set.range fun α => toPM (F_in.coeff α))
  obtain ⟨D, hJD⟩ := Submodule.IsPrincipal.principal J
  -- Show ¬ IsUnit D by mapping to Polynomial L'
  have hD_nu : ¬ IsUnit D := by
    intro hDu
    have h1J : (1 : Polynomial M) ∈ J := by
      rw [hJD, Ideal.submodule_span_eq, Ideal.mem_span_singleton]
      exact hDu.dvd
    -- Build ring hom L →+* L' extending E →+* M →+* L'
    let ιE : E →+* L' := (algebraMap M L').comp ((algebraMap S M).comp MvPolynomial.C)
    letI : Algebra E L' := ιE.toAlgebra
    let φL : L →ₐ[E] L' := IsAlgClosed.lift
    -- Map MvPolynomial (Fin n_s) L →+* Polynomial L' sending X i ↦ Polynomial.X, X x ↦ C (X x in L')
    let ψL : MvPolynomial (Fin n_s) L →+* Polynomial L' :=
      MvPolynomial.eval₂Hom (Polynomial.C.comp φL.toRingHom)
        (fun x => if hx : x = i then Polynomial.X
          else Polynomial.C (algebraMap M L' (algebraMap S M (MvPolynomial.X ⟨x, hx⟩))))
    -- Check ψL agrees with Polynomial.map (algebraMap M L') ∘ toPM on E[Fin n_s]
    have hcompat : ∀ g : MvPolynomial (Fin n_s) E,
        ψL (MvPolynomial.map (algebraMap E L) g) =
          Polynomial.map (algebraMap M L') (toPM g) := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C a =>
        have hφa : φL (algebraMap E L a) = ιE a := φL.commutes a
        have h1 : eS (MvPolynomial.C a) = Polynomial.C (MvPolynomial.C a) := by
          change (MvPolynomial.optionEquivLeft E _) (MvPolynomial.rename _ (MvPolynomial.C a)) = _
          rw [MvPolynomial.rename_C, MvPolynomial.optionEquivLeft_C]
        rw [MvPolynomial.map_C]
        change ψL (MvPolynomial.C (algebraMap E L a)) =
          Polynomial.map (algebraMap M L') (Polynomial.map (algebraMap S M) (eS (MvPolynomial.C a)))
        rw [h1, Polynomial.map_C, Polynomial.map_C]
        dsimp only [ψL]
        rw [MvPolynomial.eval₂Hom_C]
        change Polynomial.C (φL (algebraMap E L a)) = _
        rw [hφa]; rfl
      | add p q hp hq => rw [map_add, map_add, map_add, Polynomial.map_add, hp, hq]
      | mul_X p x hp =>
        rw [map_mul, map_mul, map_mul, Polynomial.map_mul, hp]
        congr 1
        rw [MvPolynomial.map_X]
        by_cases hx : x = i
        · subst hx
          have h1 : eS (MvPolynomial.X x) = Polynomial.X := by
            change (MvPolynomial.optionEquivLeft E _) (MvPolynomial.rename _ (MvPolynomial.X x)) = _
            rw [MvPolynomial.rename_X, Equiv.optionSubtypeNe_symm_self,
              MvPolynomial.optionEquivLeft_X_none]
          have hto : toPM (MvPolynomial.X x) = Polynomial.X := by
            change Polynomial.map (algebraMap S M) (eS (MvPolynomial.X x)) = Polynomial.X
            rw [h1, Polynomial.map_X]
          rw [hto, Polynomial.map_X]
          simp [ψL]
        · have hne : (Equiv.optionSubtypeNe i).symm x = some ⟨x, hx⟩ := by
            apply (Equiv.optionSubtypeNe i).injective
            simp [Equiv.optionSubtypeNe]
          have h1 : eS (MvPolynomial.X x) = Polynomial.C (MvPolynomial.X ⟨x, hx⟩) := by
            change (MvPolynomial.optionEquivLeft E _) (MvPolynomial.rename _ (MvPolynomial.X x)) = _
            rw [MvPolynomial.rename_X, hne, MvPolynomial.optionEquivLeft_X_some]
          have hto : toPM (MvPolynomial.X x) = Polynomial.C (algebraMap S M (MvPolynomial.X ⟨x, hx⟩)) := by
            change Polynomial.map (algebraMap S M) (eS (MvPolynomial.X x)) = _
            rw [h1, Polynomial.map_C]
          rw [hto, Polynomial.map_C]
          simp [ψL, hx]
    -- Show ψL G divides every coeff of F_in mapped to Polynomial L'
    have hψG_dvd_coeff : ∀ α : Fin n_in →₀ ℕ,
        ψL G ∣ Polynomial.map (algebraMap M L') (toPM (F_in.coeff α)) := by
      intro α
      rw [← hcompat]
      let eFL : MvPolynomial (Fin n_s ⊕ Fin n_in) L ≃ₐ[L]
          MvPolynomial (Fin n_in) (MvPolynomial (Fin n_s) L) :=
        (MvPolynomial.renameEquiv L (Equiv.sumComm (Fin n_s) (Fin n_in))).trans
          (MvPolynomial.sumAlgEquiv L (Fin n_in) (Fin n_s))
      rcases hG_dvd with ⟨Q, hQ⟩
      have hQ' := congr_arg eFL hQ
      rw [map_mul] at hQ'
      have heFL_G : ∀ g : MvPolynomial (Fin n_s) L, eFL (MvPolynomial.rename Sum.inl g) = MvPolynomial.C g := by
        intro g
        induction g using MvPolynomial.induction_on with
        | C a =>
          rw [MvPolynomial.rename_C]
          change MvPolynomial.sumAlgEquiv L (Fin n_in) (Fin n_s)
            (MvPolynomial.rename (Equiv.sumComm _ _) (MvPolynomial.C a)) = _
          rw [MvPolynomial.rename_C]
          exact MvPolynomial.sumRingEquiv_C L (Fin n_in) (Fin n_s) a
        | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
        | mul_X p x hp =>
          rw [map_mul, map_mul, map_mul, hp, MvPolynomial.rename_X]
          congr 1
          change MvPolynomial.sumAlgEquiv L (Fin n_in) (Fin n_s)
            (MvPolynomial.rename (Equiv.sumComm _ _) (MvPolynomial.X (Sum.inl x))) = _
          rw [MvPolynomial.rename_X, Equiv.sumComm_apply, Sum.swap_inl]
          exact MvPolynomial.sumRingEquiv_X_inr L (Fin n_in) (Fin n_s) x
      have heFL_F : ∀ β, (eFL (MvPolynomial.map (algebraMap E L) F)).coeff β =
          MvPolynomial.map (algebraMap E L) (F_in.coeff β) := by
        intro β
        have hcomm : ∀ p : MvPolynomial (Fin n_s ⊕ Fin n_in) E,
            eFL (MvPolynomial.map (algebraMap E L) p) =
              MvPolynomial.map (MvPolynomial.map (algebraMap E L)) (eF p) := by
          intro p
          induction p using MvPolynomial.induction_on with
          | C a =>
            rw [MvPolynomial.map_C]
            have h1 : eF (MvPolynomial.C a) = MvPolynomial.C (MvPolynomial.C a) := by
              change MvPolynomial.sumAlgEquiv E (Fin n_in) (Fin n_s)
                (MvPolynomial.rename (Equiv.sumComm _ _) (MvPolynomial.C a)) = _
              rw [MvPolynomial.rename_C]
              exact MvPolynomial.sumRingEquiv_C E (Fin n_in) (Fin n_s) a
            have h2 : eFL (MvPolynomial.C (algebraMap E L a)) = MvPolynomial.C (MvPolynomial.C (algebraMap E L a)) := by
              change MvPolynomial.sumAlgEquiv L (Fin n_in) (Fin n_s)
                (MvPolynomial.rename (Equiv.sumComm _ _) (MvPolynomial.C (algebraMap E L a))) = _
              rw [MvPolynomial.rename_C]
              exact MvPolynomial.sumRingEquiv_C L (Fin n_in) (Fin n_s) (algebraMap E L a)
            rw [h1, h2, MvPolynomial.map_C, MvPolynomial.map_C]
          | add a b ha hb => simp [map_add, ha, hb]
          | mul_X a x ha =>
            simp only [map_mul, ha, MvPolynomial.map_X]
            congr 1
            rcases x with x | j
            · have h1 : eF (MvPolynomial.X (Sum.inl x)) = MvPolynomial.C (MvPolynomial.X x) := by
                change MvPolynomial.sumAlgEquiv E (Fin n_in) (Fin n_s)
                  (MvPolynomial.rename (Equiv.sumComm _ _) (MvPolynomial.X (Sum.inl x))) = _
                rw [MvPolynomial.rename_X, Equiv.sumComm_apply, Sum.swap_inl]
                exact MvPolynomial.sumRingEquiv_X_inr E (Fin n_in) (Fin n_s) x
              have h2 : eFL (MvPolynomial.X (Sum.inl x)) = MvPolynomial.C (MvPolynomial.X x) := by
                change MvPolynomial.sumAlgEquiv L (Fin n_in) (Fin n_s)
                  (MvPolynomial.rename (Equiv.sumComm _ _) (MvPolynomial.X (Sum.inl x))) = _
                rw [MvPolynomial.rename_X, Equiv.sumComm_apply, Sum.swap_inl]
                exact MvPolynomial.sumRingEquiv_X_inr L (Fin n_in) (Fin n_s) x
              rw [h1, h2, MvPolynomial.map_C, MvPolynomial.map_X]
            · have h1 : eF (MvPolynomial.X (Sum.inr j)) = MvPolynomial.X j := by
                change MvPolynomial.sumAlgEquiv E (Fin n_in) (Fin n_s)
                  (MvPolynomial.rename (Equiv.sumComm _ _) (MvPolynomial.X (Sum.inr j))) = _
                rw [MvPolynomial.rename_X, Equiv.sumComm_apply, Sum.swap_inr]
                exact MvPolynomial.sumRingEquiv_X_inl E (Fin n_in) (Fin n_s) j
              have h2 : eFL (MvPolynomial.X (Sum.inr j)) = MvPolynomial.X j := by
                change MvPolynomial.sumAlgEquiv L (Fin n_in) (Fin n_s)
                  (MvPolynomial.rename (Equiv.sumComm _ _) (MvPolynomial.X (Sum.inr j))) = _
                rw [MvPolynomial.rename_X, Equiv.sumComm_apply, Sum.swap_inr]
                exact MvPolynomial.sumRingEquiv_X_inl L (Fin n_in) (Fin n_s) j
              rw [h1, h2, MvPolynomial.map_X]
        rw [hcomm F, MvPolynomial.coeff_map]
      have hcoeff := congr_arg (fun p => p.coeff α) hQ'
      rw [heFL_G G, MvPolynomial.coeff_C_mul, heFL_F] at hcoeff
      exact ⟨ψL ((eFL Q).coeff α), by rw [hcoeff, map_mul]⟩
    -- Since 1 ∈ J, ψL G ∣ 1 in Polynomial L'
    have hψG_dvd_one : ψL G ∣ 1 := by
      have hmem : (1 : Polynomial L') ∈ Ideal.span (Set.range fun α =>
          Polynomial.map (algebraMap M L') (toPM (F_in.coeff α))) := by
        have hmap := Ideal.mem_map_of_mem (Polynomial.mapRingHom (algebraMap M L')) h1J
        rw [map_one] at hmap
        rw [Ideal.map_span] at hmap
        have himg : (Polynomial.mapRingHom (algebraMap M L')) '' (Set.range fun α => toPM (F_in.coeff α)) =
            Set.range fun α => Polynomial.map (algebraMap M L') (toPM (F_in.coeff α)) := by
          ext y; simp [Polynomial.coe_mapRingHom]
        rwa [himg] at hmap
      have hle : Ideal.span (Set.range fun α => Polynomial.map (algebraMap M L') (toPM (F_in.coeff α))) ≤
          Ideal.span ({ψL G} : Set (Polynomial L')) := by
        rw [Ideal.span_le]
        rintro _ ⟨α, rfl⟩
        exact Ideal.mem_span_singleton.mpr (hψG_dvd_coeff α)
      exact Ideal.mem_span_singleton.mp (hle hmem)
    -- Contradiction: ψL G has positive natDegree because i ∈ G.vars!
    have hψG_deg : 0 < (ψL G).natDegree := by
      -- Map G via MvPolynomial.optionEquivLeft L {x // x ≠ i}
      let eGL : MvPolynomial (Fin n_s) L ≃ₐ[L] Polynomial (MvPolynomial {x : Fin n_s // x ≠ i} L) :=
        (MvPolynomial.renameEquiv L (Equiv.optionSubtypeNe i).symm).trans
          (MvPolynomial.optionEquivLeft L {x : Fin n_s // x ≠ i})
      let evalRest : MvPolynomial {x : Fin n_s // x ≠ i} L →+* L' :=
        MvPolynomial.eval₂Hom φL.toRingHom
          (fun x => algebraMap M L' (algebraMap S M (MvPolynomial.X x)))
      have hψ_eq : ψL G = Polynomial.map evalRest (eGL G) := by
        have hcomp : ψL = (Polynomial.mapRingHom evalRest).comp eGL.toRingHom := by
          ext x
          · simp [ψL, evalRest, eGL]
          · by_cases hx : x = i
            · subst hx
              simp [ψL, evalRest, eGL]
            · simp [ψL, evalRest, eGL, hx]
        exact RingHom.congr_fun hcomp G
      -- evalRest is injective because {X x | x ≠ i} are algebraically independent over L = algClos(E) inside L'!
      -- Even simpler: evalRest on MvPolynomial {x // x ≠ i} L is injective because
      -- L is algebraic over E and {X x} are algebraically independent over E, hence over L!
      have heval_inj : Function.Injective evalRest := by
        rw [injective_iff_map_eq_zero]
        intro p hp0
        by_contra hpne
        let ιSL : S →+* MvPolynomial {x : Fin n_s // x ≠ i} L :=
          MvPolynomial.map (algebraMap E L)
        letI : Algebra S (MvPolynomial {x : Fin n_s // x ≠ i} L) := ιSL.toAlgebra
        -- Every element of L[x ≠ i] is integral over S = E[x ≠ i]
        have hp_int : IsIntegral S p := by
          rw [p.as_sum]
          refine IsIntegral.sum _ fun e _ => ?_
          rw [MvPolynomial.monomial_eq]
          refine IsIntegral.mul ?_ ?_
          · have hce : IsIntegral E (p.coeff e) := Algebra.IsIntegral.isIntegral (p.coeff e)
            rcases hce with ⟨f, hf_monic, hf_eval⟩
            refine ⟨f.map MvPolynomial.C, hf_monic.map MvPolynomial.C, ?_⟩
            rw [Polynomial.eval₂_map]
            have hcomp : ιSL.comp MvPolynomial.C = MvPolynomial.C.comp (algebraMap E L) := by
              apply RingHom.ext; intro a; exact MvPolynomial.map_C (algebraMap E L) a
            change Polynomial.eval₂ (ιSL.comp MvPolynomial.C) (MvPolynomial.C (p.coeff e)) f = 0
            rw [hcomp, ← Polynomial.hom_eval₂ f (algebraMap E L) MvPolynomial.C (p.coeff e)]
            have hfe : Polynomial.eval₂ (algebraMap E L) (p.coeff e) f = 0 := hf_eval
            rw [hfe, map_zero]
          · have hmem : (e.prod fun n k => (MvPolynomial.X n : MvPolynomial {x : Fin n_s // x ≠ i} L) ^ k) =
                algebraMap S _ (e.prod fun n k => (MvPolynomial.X n : S) ^ k) := by
              change _ = ιSL _
              rw [Finsupp.prod, Finsupp.prod, map_prod]
              refine Finset.prod_congr rfl fun n _ => ?_
              rw [map_pow, MvPolynomial.map_X]
            rw [hmem]
            exact isIntegral_algebraMap
        -- Take a nonzero polynomial q ∈ S[X] of minimal natDegree vanishing at p
        have hex : ∃ q : Polynomial S, q ≠ 0 ∧ Polynomial.eval₂ ιSL p q = 0 := by
          rcases hp_int with ⟨q, hq_m, hq_e⟩
          exact ⟨q, hq_m.ne_zero, hq_e⟩
        let nmin := Nat.find (show ∃ k, ∃ q : Polynomial S, q ≠ 0 ∧ q.natDegree = k ∧ Polynomial.eval₂ ιSL p q = 0 from
          let ⟨q, hq0, hqe⟩ := hex; ⟨q.natDegree, q, hq0, rfl, hqe⟩)
        obtain ⟨q, hq0, hqdeg, hqe⟩ := Nat.find_spec
          (show ∃ k, ∃ q : Polynomial S, q ≠ 0 ∧ q.natDegree = k ∧ Polynomial.eval₂ ιSL p q = 0 from
            let ⟨q, hq0, hqe⟩ := hex; ⟨q.natDegree, q, hq0, rfl, hqe⟩)
        -- q.coeff 0 ≠ 0 by minimality of natDegree
        have hq_c0 : q.coeff 0 ≠ 0 := by
          intro hc0
          obtain ⟨q', hq'⟩ : ∃ q' : Polynomial S, q = Polynomial.X * q' := by
            refine ⟨q.divX, ?_⟩
            have := Polynomial.X_mul_divX_add q
            rw [hc0, map_zero, add_zero] at this
            exact this.symm
          have hq'0 : q' ≠ 0 := by rintro rfl; simp at hq'; exact hq0 hq'
          have hq'_ev : Polynomial.eval₂ ιSL p q' = 0 := by
            rw [hq', Polynomial.eval₂_mul, Polynomial.eval₂_X] at hqe
            exact (mul_eq_zero.mp hqe).resolve_left hpne
          have hq'_deg : q'.natDegree < nmin := by
            have := Polynomial.natDegree_X_mul hq'0
            rw [← hq'] at this
            omega
          exact Nat.find_min _ hq'_deg ⟨q', hq'0, rfl, hq'_ev⟩
        -- Apply evalRest to eval₂ ιSL p q = 0; since evalRest p = 0, evalRest (ιSL (q.coeff 0)) = 0
        have hcomp_S : evalRest.comp ιSL = (algebraMap M L').comp (algebraMap S M) := by
          ext x
          · simp only [RingHom.comp_apply, ιSL, MvPolynomial.map_C, evalRest,
              MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
            exact φL.commutes x
          · simp [evalRest, ιSL]
        have h0_ev : evalRest (ιSL (q.coeff 0)) = 0 := by
          have h1 := congr_arg evalRest hqe
          rw [map_zero, Polynomial.hom_eval₂, hp0] at h1
          have h2 : Polynomial.eval₂ (evalRest.comp ιSL) 0 q = evalRest (ιSL (q.coeff 0)) := by
            rw [Polynomial.eval₂_at_zero]; rfl
          exact h2.symm.trans h1
        have h0_alg : (algebraMap M L') (algebraMap S M (q.coeff 0)) = 0 := by
          have h1 := RingHom.congr_fun hcomp_S (q.coeff 0)
          exact h1.symm.trans h0_ev
        have h0_M : algebraMap S M (q.coeff 0) = 0 :=
          (algebraMap M L').injective (h0_alg.trans (map_zero _).symm)
        exact hq_c0 (IsFractionRing.injective S M (h0_M.trans (map_zero _).symm))
      rw [hψ_eq, Polynomial.natDegree_map_eq_of_injective heval_inj]
      by_contra h0
      have hdeg0 : (eGL G).natDegree = 0 := by omega
      have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hG_ren : G = MvPolynomial.rename Subtype.val ((eGL G).coeff 0) := by
        have h1 : ∀ c : MvPolynomial {x : Fin n_s // x ≠ i} L,
            eGL.symm (Polynomial.C c) = MvPolynomial.rename Subtype.val c := by
          intro c
          induction c using MvPolynomial.induction_on with
          | C a =>
            apply eGL.injective
            rw [eGL.apply_symm_apply]
            simp only [MvPolynomial.rename_C, eGL, AlgEquiv.trans_apply,
              MvPolynomial.renameEquiv_apply, MvPolynomial.optionEquivLeft_C]
          | add a b ha hb => simp [map_add, ha, hb]
          | mul_X a x ha =>
            simp only [map_mul, ha, MvPolynomial.rename_X]
            congr 1
            apply eGL.injective
            rw [eGL.apply_symm_apply]
            have hne : (Equiv.optionSubtypeNe i).symm x.1 = some x := by
              apply (Equiv.optionSubtypeNe i).injective
              simp [Equiv.optionSubtypeNe]
            simp only [eGL, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
              MvPolynomial.rename_X, hne, MvPolynomial.optionEquivLeft_X_some]
        calc G = eGL.symm (eGL G) := (eGL.symm_apply_apply G).symm
          _ = eGL.symm (Polynomial.C ((eGL G).coeff 0)) := congr_arg eGL.symm hC
          _ = MvPolynomial.rename Subtype.val ((eGL G).coeff 0) := h1 _
      have hni : i ∉ (MvPolynomial.rename (R := L) (Subtype.val : {x : Fin n_s // x ≠ i} → Fin n_s)
          ((eGL G).coeff 0)).vars := by
        intro hv
        rcases Finset.mem_image.mp (MvPolynomial.vars_rename Subtype.val _ hv) with ⟨⟨x, hx⟩, _, hxi⟩
        exact hx hxi
      exact hni (hG_ren ▸ hi)
    have h1deg : (ψL G).natDegree = 0 := by
      rcases hψG_dvd_one with ⟨r, hr⟩
      have hG0' : ψL G ≠ 0 := by intro h; rw [h, zero_mul] at hr; exact one_ne_zero hr
      have hr0 : r ≠ 0 := by intro h; rw [h, mul_zero] at hr; exact one_ne_zero hr
      have h := Polynomial.natDegree_mul hG0' hr0
      rw [← hr, Polynomial.natDegree_one] at h
      omega
    omega
  -- Now D is non-unit in Polynomial M; show D ≠ 0
  have hD0 : D ≠ 0 := by
    intro h0
    rw [h0, Ideal.submodule_span_eq, Ideal.span_singleton_zero] at hJD
    apply hF0
    apply eF.injective
    rw [map_zero]
    apply MvPolynomial.ext; intro α
    rw [AddMonoidAlgebra.coeff_zero]
    have h1 : toPM (F_in.coeff α) = 0 := by
      have hmem : toPM (F_in.coeff α) ∈ J := Ideal.subset_span ⟨α, rfl⟩
      rw [hJD] at hmem
      exact Ideal.mem_bot.mp hmem
    have htoPM_inj : Function.Injective toPM :=
      (Polynomial.map_injective _ (IsFractionRing.injective S M)).comp eS.injective
    exact htoPM_inj (h1.trans (map_zero _).symm)
  have hD_deg : 0 < D.natDegree := by
    by_contra h0
    have hd0 : D.natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hc0 : D.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at hC; exact hD0 hC
    exact hD_nu (hC ▸ (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C)
  -- Clear denominators of D in Polynomial S to get q₁ ∈ Polynomial S of positive degree
  have clearPoly : ∀ P : Polynomial M, ∃ (d : S) (P' : Polynomial S), d ≠ 0 ∧
      Polynomial.map (algebraMap S M) P' = Polynomial.C (algebraMap S M d) * P := by
    intro P
    have hcoeff : ∀ k ∈ P.support, ∃ (n : S) (d : nonZeroDivisors S),
        P.coeff k = IsLocalization.mk' M n d := by
      intro k _
      obtain ⟨⟨n, d⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors S) (P.coeff k)
      exact ⟨n, d, h.symm⟩
    choose num den hnd using hcoeff
    let denP : S := ∏ k ∈ P.support.attach, (den k.1 k.2 : S)
    have hden0 : denP ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => nonZeroDivisors.ne_zero (den k.1 k.2).2
    let P' : Polynomial S :=
      ∑ k ∈ P.support.attach, Polynomial.monomial k.1
        (num k.1 k.2 * ∏ k' ∈ P.support.attach.erase k, (den k'.1 k'.2 : S))
    refine ⟨denP, P', hden0, ?_⟩
    apply Polynomial.ext; intro k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    by_cases hk : k ∈ P.support
    · have hk_att : (⟨k, hk⟩ : {x // x ∈ P.support}) ∈ P.support.attach := Finset.mem_attach _ _
      have hP'k : P'.coeff k = num k hk * ∏ k' ∈ P.support.attach.erase ⟨k, hk⟩, (den k'.1 k'.2 : S) := by
        change (Polynomial.lcoeff S k) (∑ x ∈ P.support.attach,
          Polynomial.monomial x.1 (num x.1 x.2 * ∏ x' ∈ P.support.attach.erase x, (den x'.1 x'.2 : S))) = _
        rw [map_sum]
        rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
        · intro x _ hne
          have hxk : x.1 ≠ k := fun h => hne (Subtype.ext h)
          simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hxk]
        · intro h; exact absurd hk_att h
      rw [hP'k, map_mul, hnd k hk]
      have hsplit : denP = (den k hk : S) * ∏ k' ∈ P.support.attach.erase ⟨k, hk⟩, (den k'.1 k'.2 : S) :=
        (Finset.mul_prod_erase P.support.attach (fun x => (den x.1 x.2 : S)) hk_att).symm
      rw [hsplit, map_mul]
      calc algebraMap S M (num k hk) *
            algebraMap S M (∏ k' ∈ P.support.attach.erase ⟨k, hk⟩, (den k'.1 k'.2 : S))
          = (IsLocalization.mk' M (num k hk) (den k hk) * algebraMap S M (den k hk : S)) *
            algebraMap S M (∏ k' ∈ P.support.attach.erase ⟨k, hk⟩, (den k'.1 k'.2 : S)) := by
              rw [IsLocalization.mk'_spec]
        _ = algebraMap S M (den k hk : S) *
            algebraMap S M (∏ k' ∈ P.support.attach.erase ⟨k, hk⟩, (den k'.1 k'.2 : S)) *
            IsLocalization.mk' M (num k hk) (den k hk) := by ring
    · rw [Polynomial.notMem_support_iff.mp hk, mul_zero]
      have hP'k : P'.coeff k = 0 := by
        change (Polynomial.lcoeff S k) (∑ x ∈ P.support.attach,
          Polynomial.monomial x.1 (num x.1 x.2 * ∏ x' ∈ P.support.attach.erase x, (den x'.1 x'.2 : S))) = 0
        rw [map_sum]
        refine Finset.sum_eq_zero fun x _ => ?_
        have hxk : x.1 ≠ k := by rintro rfl; exact hk x.2
        simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hxk]
      rw [hP'k, map_zero]
  obtain ⟨dD, q₁, hdD, hq₁_eq⟩ := clearPoly D
  have hq₁_deg : 0 < q₁.natDegree := by
    have h1 := Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective S M) (p := q₁)
    rw [hq₁_eq, Polynomial.natDegree_C_mul (by
      intro h0; exact hdD (IsFractionRing.injective S M (by rwa [map_zero])))] at h1
    omega
  obtain ⟨cD, q₀, hcD, hq₁_prim, hq₀_deg, hq₀_prim⟩ := exists_primitive_part_poly hq₁_deg
  -- Show q₀ divides eS (F_in.coeff α) in Polynomial S for every α
  have hq₀_dvd : ∀ α : Fin n_in →₀ ℕ, q₀ ∣ eS (F_in.coeff α) := by
    intro α
    have hD_dvd : D ∣ toPM (F_in.coeff α) := by
      have hmem : toPM (F_in.coeff α) ∈ J := Ideal.subset_span ⟨α, rfl⟩
      rw [hJD, Ideal.submodule_span_eq, Ideal.mem_span_singleton] at hmem
      exact hmem
    rcases hD_dvd with ⟨R_M, hRM⟩
    obtain ⟨dR, R_S, hdR, hRS⟩ := clearPoly R_M
    have hEq_S : Polynomial.C (dD * dR) * eS (F_in.coeff α) = q₀ * (Polynomial.C cD * R_S) := by
      apply Polynomial.map_injective (algebraMap S M) (IsFractionRing.injective S M)
      simp only [Polynomial.map_mul, Polynomial.map_C, map_mul]
      have h1 : Polynomial.map (algebraMap S M) (eS (F_in.coeff α)) = D * R_M := hRM
      rw [h1, hRS]
      have h2 : Polynomial.map (algebraMap S M) q₀ * Polynomial.C (algebraMap S M cD) =
          Polynomial.C (algebraMap S M dD) * D := by
        rw [← hq₁_eq, hq₁_prim, Polynomial.map_mul, Polynomial.map_C, mul_comm]
      calc Polynomial.C (algebraMap S M dD) * Polynomial.C (algebraMap S M dR) * (D * R_M)
          = (Polynomial.C (algebraMap S M dD) * D) * (Polynomial.C (algebraMap S M dR) * R_M) := by ring
        _ = (Polynomial.map (algebraMap S M) q₀ * Polynomial.C (algebraMap S M cD)) *
            (Polynomial.C (algebraMap S M dR) * R_M) := by rw [h2]
        _ = Polynomial.map (algebraMap S M) q₀ *
            (Polynomial.C (algebraMap S M cD) * (Polynomial.C (algebraMap S M dR) * R_M)) := by ring
    -- Cancel prime factors of dD * dR using hq₀_prim!
    obtain ⟨facs, hfacs_p, hfacs_a⟩ :=
      UniqueFactorizationMonoid.exists_prime_factors (dD * dR) (mul_ne_zero hdD hdR)
    suffices ∀ (fs : Multiset S) (d : S) (Q : Polynomial S),
        (∀ p ∈ fs, Prime p) → Associated fs.prod d →
        Polynomial.C d * eS (F_in.coeff α) = q₀ * Q → q₀ ∣ eS (F_in.coeff α) from
      this facs (dD * dR) (Polynomial.C cD * R_S) hfacs_p hfacs_a hEq_S
    intro fs
    induction fs using Multiset.induction_on with
    | empty =>
      intro d Q _ hassoc hEq
      rw [Multiset.prod_zero] at hassoc
      rcases hassoc.isUnit_iff.mp isUnit_one with ⟨u, rfl⟩
      refine ⟨Polynomial.C (u⁻¹ : Sˣ).val * Q, ?_⟩
      calc eS (F_in.coeff α)
          = Polynomial.C (u⁻¹ : Sˣ).val * (Polynomial.C (u : S) * eS (F_in.coeff α)) := by
            rw [← mul_assoc, ← map_mul]; simp
        _ = Polynomial.C (u⁻¹ : Sˣ).val * (q₀ * Q) := by rw [hEq]
        _ = q₀ * (Polynomial.C (u⁻¹ : Sˣ).val * Q) := by ring
    | cons p s ih =>
      intro d Q hfs hassoc hEq
      have hp : Prime p := hfs p (Multiset.mem_cons_self p s)
      have hs : ∀ x ∈ s, Prime x := fun x hx => hfs x (Multiset.mem_cons_of_mem hx)
      rw [Multiset.prod_cons] at hassoc
      rcases hassoc with ⟨u, hu⟩
      let d' : S := s.prod * u
      have hd' : d = p * d' := by rw [← hu]; ring
      have hCp_prime : Prime (Polynomial.C p) := by
        have hI : (Ideal.span ({p} : Set S)).IsPrime :=
          (Ideal.span_singleton_prime hp.ne_zero).mpr hp
        haveI : IsDomain (S ⧸ Ideal.span ({p} : Set S)) := Ideal.Quotient.isDomain _
        have hker : RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk (Ideal.span ({p} : Set S)))) =
            Ideal.span ({Polynomial.C p} : Set (Polynomial S)) := by
          ext g
          rw [RingHom.mem_ker, Ideal.mem_span_singleton]
          constructor
          · intro hg0
            have hdiv : ∀ k, p ∣ g.coeff k := fun k => by
              have h1 := congr_arg (fun q => q.coeff k) hg0
              rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero] at h1
              exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1)
            choose q hq using hdiv
            refine ⟨∑ k ∈ g.support, Polynomial.monomial k (q k), ?_⟩
            apply Polynomial.ext; intro k
            rw [Polynomial.coeff_C_mul]
            change g.coeff k = p * (Polynomial.lcoeff S k) (∑ b ∈ g.support, Polynomial.monomial b (q b))
            rw [map_sum]
            by_cases hk : k ∈ g.support
            · rw [Finset.sum_eq_single k]
              · simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hq k]
              · intro b _ hne; simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hne]
              · intro h; exact absurd hk h
            · rw [Finset.sum_eq_zero, mul_zero]
              · exact Polynomial.notMem_support_iff.mp hk
              · intro b hb
                have hbk : b ≠ k := fun h => hk (h ▸ hb)
                simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hbk]
          · rintro ⟨q, rfl⟩
            rw [map_mul, Polynomial.coe_mapRingHom, Polynomial.map_C]
            have : Ideal.Quotient.mk (Ideal.span ({p} : Set S)) p = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
            simp [this]
        have hspan : (Ideal.span ({Polynomial.C p} : Set (Polynomial S))).IsPrime := by
          rw [← hker]; exact RingHom.ker_isPrime _
        exact (Ideal.span_singleton_prime (by simp [hp.ne_zero])).mp hspan
      have hCp_dvd : Polynomial.C p ∣ q₀ * Q := by
        rw [← hEq, hd', map_mul, mul_assoc]; exact dvd_mul_right _ _
      rcases hCp_prime.dvd_or_dvd hCp_dvd with h | ⟨Q', hQ'⟩
      · exact absurd h (hq₀_prim p hp)
      · have hEq' : Polynomial.C d' * eS (F_in.coeff α) = q₀ * Q' := by
          apply mul_left_cancel₀ (a := Polynomial.C p) (by simp [hp.ne_zero])
          calc Polynomial.C p * (Polynomial.C d' * eS (F_in.coeff α))
              = Polynomial.C (p * d') * eS (F_in.coeff α) := by rw [← mul_assoc, ← map_mul]
            _ = Polynomial.C d * eS (F_in.coeff α) := by rw [← hd']
            _ = q₀ * Q := hEq
            _ = Polynomial.C p * (q₀ * Q') := by rw [hQ']; ring
        exact ih d' Q' hs ⟨u, rfl⟩ hEq'
  -- Pull q₀ back to g₀ ∈ MvPolynomial (Fin n_s) E and contradict hF_no!
  let g₀ : MvPolynomial (Fin n_s) E := eS.symm q₀
  have hg₀_nu : ¬ IsUnit g₀ := by
    intro hu
    have hu' : IsUnit q₀ := by
      have := hu.map eS.toRingHom
      simpa [g₀] using this
    have hdeg0 : q₀.natDegree = 0 := by
      rcases hu'.exists_right_inv with ⟨r, hr⟩
      have h0 : q₀ ≠ 0 := by rintro rfl; simp at hr
      have hr0 : r ≠ 0 := by rintro rfl; simp at hr
      have h := Polynomial.natDegree_mul h0 hr0
      rw [hr, Polynomial.natDegree_one] at h
      omega
    omega
  have hg₀_dvd : MvPolynomial.rename Sum.inl g₀ ∣ F := by
    have hcoeff_dvd : ∀ α, g₀ ∣ F_in.coeff α := fun α => by
      rcases hq₀_dvd α with ⟨r, hr⟩
      refine ⟨eS.symm r, ?_⟩
      have h1 := congr_arg eS.symm hr
      simpa [g₀] using h1
    choose qα hqα using hcoeff_dvd
    let Q_in : MvPolynomial (Fin n_in) (MvPolynomial (Fin n_s) E) :=
      ∑ α ∈ F_in.support, MvPolynomial.monomial α (qα α)
    refine ⟨eF.symm Q_in, ?_⟩
    apply eF.injective
    rw [map_mul, eF.apply_symm_apply]
    have heF_g₀ : eF (MvPolynomial.rename Sum.inl g₀) = MvPolynomial.C g₀ := by
      induction g₀ using MvPolynomial.induction_on with
      | C a => simp [eF]
      | add a b ha hb => simp [map_add, ha, hb]
      | mul_X a x ha => simp [map_mul, ha, eF]
    rw [heF_g₀]
    apply MvPolynomial.ext; intro α
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    by_cases hα : α ∈ F_in.support
    · rw [Finset.sum_eq_single α]
      · simp [MvPolynomial.coeff_monomial]
        exact hqα α
      · intro b _ hne; simp [MvPolynomial.coeff_monomial, hne]
      · intro h; exact absurd hα h
    · rw [Finset.sum_eq_zero, mul_zero]
      · exact MvPolynomial.notMem_support_iff.mp hα
      · intro b hb; rw [MvPolynomial.coeff_monomial, if_neg]; intro h; exact hα (h ▸ hb)
  exact hg₀_nu (hF_no g₀ hg₀_dvd)

/-! ## 3b. Block-Split Equivalence & Greedy Absolute-Irreducibility Split -/

/-- Canonical enumeration of block variables outside `T`. -/
noncomputable def blockOutEquiv {β : ℕ} (sz : Fin β → ℕ) (T : Finset (Fin β)) :
    {p : Σ s : Fin β, Fin (sz s) // p.1 ∉ T} ≃
      Fin (Fintype.card {p : Σ s : Fin β, Fin (sz s) // p.1 ∉ T}) :=
  Fintype.equivFin _

/-- Canonical enumeration of block variables inside `T` together with `Fin r'`. -/
noncomputable def blockInEquiv {β r' : ℕ} (sz : Fin β → ℕ) (T : Finset (Fin β)) :
    ({p : Σ s : Fin β, Fin (sz s) // p.1 ∈ T} ⊕ Fin r') ≃
      Fin (Fintype.card ({p : Σ s : Fin β, Fin (sz s) // p.1 ∈ T} ⊕ Fin r')) :=
  Fintype.equivFin _

/-- Split `((Σ s : Fin β, Fin (sz s)) ⊕ Fin r')` into `Fin n_out(T) ⊕ Fin n_in(T)`. -/
noncomputable def blockSplitEquiv {β r' : ℕ} (sz : Fin β → ℕ) (T : Finset (Fin β)) :
    ((Σ s : Fin β, Fin (sz s)) ⊕ Fin r') ≃
      Fin (Fintype.card {p : Σ s : Fin β, Fin (sz s) // p.1 ∉ T}) ⊕
      Fin (Fintype.card ({p : Σ s : Fin β, Fin (sz s) // p.1 ∈ T} ⊕ Fin r')) :=
  { toFun := fun x => match x with
      | Sum.inl p =>
        if hp : p.1 ∈ T then Sum.inr (blockInEquiv sz T (Sum.inl ⟨p, hp⟩))
        else Sum.inl (blockOutEquiv sz T ⟨p, hp⟩)
      | Sum.inr j => Sum.inr (blockInEquiv sz T (Sum.inr j))
    invFun := fun y => match y with
      | Sum.inl i => Sum.inl ((blockOutEquiv sz T).symm i).1
      | Sum.inr j => match (blockInEquiv sz T).symm j with
        | Sum.inl p => Sum.inl p.1
        | Sum.inr k => Sum.inr k
    left_inv := by
      rintro (p | j)
      · by_cases hp : p.1 ∈ T <;> simp [hp]
      · simp
    right_inv := by
      rintro (i | j)
      · have hp : ((blockOutEquiv sz T).symm i).1.1 ∉ T := ((blockOutEquiv sz T).symm i).2
        simp [hp]
      · dsimp only
        cases hj : (blockInEquiv sz T).symm j with
        | inl p =>
          have h1 : blockInEquiv sz T (Sum.inl p) = j := by
            rw [← hj, Equiv.apply_symm_apply]
          simp [p.2, h1]
        | inr k =>
          have h1 : blockInEquiv sz T (Sum.inr k) = j := by
            rw [← hj, Equiv.apply_symm_apply]
          simp [h1] }

/-- Transport a polynomial on `((Σ s, Fin (sz s)) ⊕ Fin r')` along `blockSplitEquiv sz T`. -/
noncomputable def blockSplitPoly {K : Type} [Field K] {β r' : ℕ}
    (sz : Fin β → ℕ) (T : Finset (Fin β))
    (F : MvPolynomial ((Σ s : Fin β, Fin (sz s)) ⊕ Fin r') K) :
    MvPolynomial
      (Fin (Fintype.card {p : Σ s : Fin β, Fin (sz s) // p.1 ∉ T}) ⊕
       Fin (Fintype.card ({p : Σ s : Fin β, Fin (sz s) // p.1 ∈ T} ⊕ Fin r'))) K :=
  MvPolynomial.rename (blockSplitEquiv sz T) F

/-- Image of `P ∈ K[A ⊕ Fin r]` in `R_s[Fin r]` where `R_s = K[A] / (H s)`. -/
noncomputable def dnpPolyRs {K : Type} [Field K] {β r : ℕ}
    (sz : Fin β → ℕ)
    (H : Fin β → MvPolynomial (Option (Σ s : Fin β, Fin (sz s))) K)
    (P : MvPolynomial (Option (Σ s : Fin β, Fin (sz s)) ⊕ Fin r) K)
    (s : Fin β) :
    MvPolynomial (Fin r)
      (MvPolynomial (Option (Σ t : Fin β, Fin (sz t))) K ⧸ Ideal.span ({H s} : Set _)) :=
  MvPolynomial.map (Ideal.Quotient.mk _)
    ((MvPolynomial.sumAlgEquiv K (Fin r) (Option (Σ t : Fin β, Fin (sz t))))
      (MvPolynomial.rename (Equiv.sumComm _ _) P))

/-- Image of `P ∈ K[A ⊕ Fin r]` in `(FractionRing R_s)[Fin r]`. -/
noncomputable def dnpPolyKs {K : Type} [Field K] {β r : ℕ}
    (sz : Fin β → ℕ)
    (H : Fin β → MvPolynomial (Option (Σ s : Fin β, Fin (sz s))) K)
    (hH_irred : ∀ s, Irreducible (H s))
    (P : MvPolynomial (Option (Σ s : Fin β, Fin (sz s)) ⊕ Fin r) K)
    (s : Fin β) :
    let R_s := MvPolynomial (Option (Σ t : Fin β, Fin (sz t))) K ⧸ Ideal.span ({H s} : Set _)
    letI : IsDomain R_s := by
      haveI : (Ideal.span ({H s} : Set _)).IsPrime :=
        (Ideal.span_singleton_prime (hH_irred s).ne_zero).mpr (hH_irred s).prime
      exact Ideal.Quotient.isDomain _
    MvPolynomial (Fin r) (FractionRing R_s) :=
  let R_s := MvPolynomial (Option (Σ t : Fin β, Fin (sz t))) K ⧸ Ideal.span ({H s} : Set _)
  letI : IsDomain R_s := by
    haveI : (Ideal.span ({H s} : Set _)).IsPrime :=
      (Ideal.span_singleton_prime (hH_irred s).ne_zero).mpr (hH_irred s).prime
    exact Ideal.Quotient.isDomain _
  MvPolynomial.map (algebraMap R_s (FractionRing R_s)) (dnpPolyRs sz H P s)

/-! ### Private Helpers for `exists_absIrred_block_split` -/

/-- For a nonzero multivariate polynomial over a field, `totalDegree` equals the sum of exponents of
its `degLex`-leading monomial. -/
private lemma totalDegree_eq_degLex_sum {L : Type*} [Field L] {m : ℕ}
    {p : MvPolynomial (Fin m) L} (hp : p ≠ 0) :
    p.totalDegree = (MonomialOrder.degLex.degree p).sum (fun _ k => k) := by
  apply le_antisymm
  · rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun e he => ?_
    have hle : MonomialOrder.degLex.toSyn e ≤ MonomialOrder.degLex.toSyn (MonomialOrder.degLex.degree p) :=
      MonomialOrder.le_degree he
    have hdeg := Finsupp.DegLex.le_iff.mp (MonomialOrder.degLex_le_iff.mp hle)
    simp only [ofDegLex_toDegLex, Finsupp.degree] at hdeg
    rcases hdeg with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  · rw [MvPolynomial.totalDegree]
    exact Finset.le_sup (f := fun e : Fin m →₀ ℕ => e.sum (fun _ k => k))
      (MonomialOrder.degree_mem_support hp)

/-- Over a field, `totalDegree (p * q) = p.totalDegree + q.totalDegree` for nonzero polynomials. -/
private lemma totalDegree_mul_of_field {L : Type*} [Field L] {m : ℕ}
    {p q : MvPolynomial (Fin m) L} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).totalDegree = p.totalDegree + q.totalDegree := by
  rw [totalDegree_eq_degLex_sum (mul_ne_zero hp hq),
    totalDegree_eq_degLex_sum hp, totalDegree_eq_degLex_sum hq,
    MonomialOrder.degree_mul hp hq, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]

/-- Associated polynomials over a field have the same `totalDegree`. -/
private lemma totalDegree_eq_of_associated {L : Type*} [Field L] {m : ℕ}
    {p q : MvPolynomial (Fin m) L} (h : Associated p q) :
    p.totalDegree = q.totalDegree := by
  rcases h with ⟨u, rfl⟩
  rcases mvPoly_isUnit_iff_eq_C.mp u.isUnit with ⟨c, hc, hu⟩
  by_cases hp : p = 0
  · simp [hp]
  · rw [hu, totalDegree_mul_of_field hp (by simp [hc]), MvPolynomial.totalDegree_C, add_zero]

/-- A nonzero non-unit polynomial over a field has `1 ≤ totalDegree`. -/
private lemma one_le_totalDegree_of_not_isUnit {L : Type*} [Field L] {m : ℕ}
    {p : MvPolynomial (Fin m) L} (hp : p ≠ 0) (hnu : ¬ IsUnit p) :
    1 ≤ p.totalDegree := by
  by_contra h0
  have hd0 : p.totalDegree = 0 := by omega
  have hC : p = MvPolynomial.C (p.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
  have hc0 : p.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at hC; exact hp hC
  exact hnu (mvPoly_isUnit_iff_eq_C.mpr ⟨p.coeff 0, hc0, hC⟩)

/-- Number of irreducible factors (counting multiplicity) of `p ∈ L[Fin m]` (`0` if `p = 0`). -/
private noncomputable def polyFactorCount {L : Type*} [Field L] {m : ℕ}
    (p : MvPolynomial (Fin m) L) : ℕ :=
  @dite _ (p = 0) (Classical.propDecidable _) (fun _ => 0)
    (fun hp => (UniqueFactorizationMonoid.exists_prime_factors p hp).choose.card)

/-- `polyFactorCount p` equals `f.card` for any irreducible factorization `Associated f.prod p`. -/
private lemma polyFactorCount_eq_card {L : Type*} [Field L] {m : ℕ}
    {p : MvPolynomial (Fin m) L} (hp : p ≠ 0)
    (f : Multiset (MvPolynomial (Fin m) L))
    (hf_irred : ∀ q ∈ f, Irreducible q)
    (hf_assoc : Associated f.prod p) :
    polyFactorCount p = f.card := by
  dsimp only [polyFactorCount]
  split_ifs with h0
  · exact absurd h0 hp
  · have hspec := (UniqueFactorizationMonoid.exists_prime_factors p hp).choose_spec
    have hrel : Multiset.Rel Associated (UniqueFactorizationMonoid.exists_prime_factors p hp).choose f :=
      UniqueFactorizationMonoid.factors_unique
        (fun x hx => (hspec.1 x hx).irreducible)
        hf_irred
        (hspec.2.trans hf_assoc.symm)
    exact multiset_rel_card_eq hrel

/-- `polyFactorCount` is invariant under associates. -/
private lemma polyFactorCount_eq_of_associated {L : Type*} [Field L] {m : ℕ}
    {p q : MvPolynomial (Fin m) L} (h : Associated p q) :
    polyFactorCount p = polyFactorCount q := by
  by_cases hp : p = 0
  · subst hp
    have hq : q = 0 := by
      rcases h with ⟨u, rfl⟩; simp
    subst hq
    rfl
  · have hq : q ≠ 0 := by
      rintro rfl; rcases h.symm with ⟨u, hu⟩; simp at hu; exact hp hu.symm
    obtain ⟨f, hf_p, hf_a⟩ := UniqueFactorizationMonoid.exists_prime_factors p hp
    rw [polyFactorCount_eq_card hp f (fun x hx => (hf_p x hx).irreducible) hf_a,
      polyFactorCount_eq_card hq f (fun x hx => (hf_p x hx).irreducible) (hf_a.trans h)]

/-- `polyFactorCount` is additive on products of nonzero polynomials. -/
private lemma polyFactorCount_mul {L : Type*} [Field L] {m : ℕ}
    {p q : MvPolynomial (Fin m) L} (hp : p ≠ 0) (hq : q ≠ 0) :
    polyFactorCount (p * q) = polyFactorCount p + polyFactorCount q := by
  obtain ⟨fp, hfp_p, hfp_a⟩ := UniqueFactorizationMonoid.exists_prime_factors p hp
  obtain ⟨fq, hfq_p, hfq_a⟩ := UniqueFactorizationMonoid.exists_prime_factors q hq
  rw [polyFactorCount_eq_card hp fp (fun x hx => (hfp_p x hx).irreducible) hfp_a,
    polyFactorCount_eq_card hq fq (fun x hx => (hfq_p x hx).irreducible) hfq_a]
  have hprod : Associated (fp + fq).prod (p * q) := by
    rw [Multiset.prod_add]; exact hfp_a.mul_mul hfq_a
  have hirred : ∀ x ∈ fp + fq, Irreducible x := by
    intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · exact (hfp_p x hx).irreducible
    · exact (hfq_p x hx).irreducible
  rw [polyFactorCount_eq_card (mul_ne_zero hp hq) (fp + fq) hirred hprod, Multiset.card_add]

/-- `polyFactorCount` of a multiset product of nonzero polynomials is the sum of factor counts. -/
private lemma polyFactorCount_prod {L : Type*} [Field L] {m : ℕ}
    (s : Multiset (MvPolynomial (Fin m) L)) (hs : ∀ p ∈ s, p ≠ 0) :
    polyFactorCount s.prod = (s.map polyFactorCount).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.prod_zero, Multiset.map_zero, Multiset.sum_zero]
    exact polyFactorCount_eq_card one_ne_zero 0 (by simp) (by simp)
  | cons a t ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a t)
    have ht : ∀ p ∈ t, p ≠ 0 := fun p hp => hs p (Multiset.mem_cons_of_mem hp)
    have ht_prod : t.prod ≠ 0 := Multiset.prod_ne_zero fun h0 => ht 0 h0 rfl
    rw [Multiset.prod_cons, polyFactorCount_mul ha ht_prod, Multiset.map_cons, Multiset.sum_cons,
      ih ht]

/-- For nonzero `p`, `polyFactorCount p = 1 ↔ Irreducible p`. -/
private lemma polyFactorCount_eq_one_iff {L : Type*} [Field L] {m : ℕ}
    {p : MvPolynomial (Fin m) L} (hp : p ≠ 0) :
    polyFactorCount p = 1 ↔ Irreducible p := by
  constructor
  · intro h1
    obtain ⟨f, hf_p, hf_a⟩ := UniqueFactorizationMonoid.exists_prime_factors p hp
    have hcard : f.card = 1 := by
      rw [← polyFactorCount_eq_card hp f (fun x hx => (hf_p x hx).irreducible) hf_a, h1]
    rcases Multiset.card_eq_one.mp hcard with ⟨q, rfl⟩
    rw [Multiset.prod_singleton] at hf_a
    exact hf_a.irreducible_iff.mp (hf_p q (Multiset.mem_singleton_self q)).irreducible
  · intro hirr
    exact polyFactorCount_eq_card hp {p} (by simpa using hirr) (by simp)

/-- For nonzero non-unit `p`, `1 ≤ polyFactorCount p`. -/
private lemma one_le_polyFactorCount_of_not_isUnit {L : Type*} [Field L] {m : ℕ}
    {p : MvPolynomial (Fin m) L} (hp : p ≠ 0) (hnu : ¬ IsUnit p) :
    1 ≤ polyFactorCount p := by
  obtain ⟨f, hf_p, hf_a⟩ := UniqueFactorizationMonoid.exists_prime_factors p hp
  rw [polyFactorCount_eq_card hp f (fun x hx => (hf_p x hx).irreducible) hf_a]
  by_contra h0
  have hf0 : f = 0 := Multiset.card_eq_zero.mp (by omega)
  rw [hf0, Multiset.prod_zero] at hf_a
  exact hnu (hf_a.isUnit_iff.mp isUnit_one)

/-- For nonzero `p`, `polyFactorCount p ≤ p.totalDegree`. -/
private lemma polyFactorCount_le_totalDegree {L : Type*} [Field L] {m : ℕ}
    {p : MvPolynomial (Fin m) L} (hp : p ≠ 0) :
    polyFactorCount p ≤ p.totalDegree := by
  obtain ⟨f, hf_p, hf_a⟩ := UniqueFactorizationMonoid.exists_prime_factors p hp
  rw [polyFactorCount_eq_card hp f (fun x hx => (hf_p x hx).irreducible) hf_a,
    ← totalDegree_eq_of_associated hf_a]
  clear hf_a hp p
  induction f using Multiset.induction_on with
  | empty => simp
  | cons q t ih =>
    have hq : Prime q := hf_p q (Multiset.mem_cons_self q t)
    have ht : ∀ x ∈ t, Prime x := fun x hx => hf_p x (Multiset.mem_cons_of_mem hx)
    have ht_prod : t.prod ≠ 0 := Multiset.prod_ne_zero fun h0 => (ht 0 h0).ne_zero rfl
    rw [Multiset.card_cons, Multiset.prod_cons, totalDegree_mul_of_field hq.ne_zero ht_prod]
    have hq_deg : 1 ≤ q.totalDegree := one_le_totalDegree_of_not_isUnit hq.ne_zero hq.not_isUnit
    have hih := ih ht
    omega

/-- Composing `toFieldPoly` with `MvPolynomial.map g` equals `toFieldPoly (g.comp f)`. -/
private lemma map_toFieldPoly {K F₁ F₂ : Type} [Field K] [Field F₁] [Field F₂] {n m : ℕ}
    (f : MvPolynomial (Fin n) K →+* F₁) (g : F₁ →+* F₂)
    (P : MvPolynomial (Fin n ⊕ Fin m) K) :
    MvPolynomial.map g (toFieldPoly f P) = toFieldPoly (g.comp f) P := by
  have h : (MvPolynomial.map (σ := Fin m) g).comp (toFieldPoly (m := m) f) =
      toFieldPoly (m := m) (g.comp f) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [toFieldPoly]
    · intro x; rcases x with i | j <;> simp [toFieldPoly]
  exact RingHom.congr_fun h P

/-- `toFieldPoly f P` factors through `sumAlgEquiv` and `MvPolynomial.map f`. -/
private lemma toFieldPoly_eq_map_sumEquiv {K F : Type} [Field K] [Field F] {n m : ℕ}
    (f : MvPolynomial (Fin n) K →+* F) (P : MvPolynomial (Fin n ⊕ Fin m) K) :
    toFieldPoly f P =
      MvPolynomial.map f
        ((MvPolynomial.sumAlgEquiv K (Fin m) (Fin n)) (MvPolynomial.rename (Equiv.sumComm _ _) P)) := by
  have h : toFieldPoly f =
      (MvPolynomial.map f).comp
        (((MvPolynomial.sumAlgEquiv K (Fin m) (Fin n)).toRingHom).comp
          (MvPolynomial.rename (Equiv.sumComm (Fin n) (Fin m))).toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [toFieldPoly]
    · intro x; rcases x with i | j <;> simp [toFieldPoly]
  exact RingHom.congr_fun h P

/-- If `x ∈ f.vars`, then there exists `e ∈ f.support` with `e x ≠ 0`. -/
private lemma exists_mem_support_of_mem_vars {σ K : Type*} [CommSemiring K] [DecidableEq σ]
    {f : MvPolynomial σ K} {x : σ} (hx : x ∈ f.vars) :
    ∃ e ∈ f.support, e x ≠ 0 := by
  rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.degrees_def] at hx
  by_contra hall
  push_neg at hall
  have hcount : ∀ s : Finset (σ →₀ ℕ), (∀ e ∈ s, e x = 0) →
      (s.sup Finsupp.toMultiset).count x = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a t ha ih =>
      intro h
      rw [Finset.sup_insert, Multiset.sup_eq_union, Multiset.count_union]
      have ha0 : a.toMultiset.count x = 0 := by
        rw [Finsupp.count_toMultiset]; exact h a (Finset.mem_insert_self a t)
      have ht0 : (t.sup Finsupp.toMultiset).count x = 0 :=
        ih (fun e he => h e (Finset.mem_insert_of_mem he))
      omega
  have h0 := hcount f.support hall
  exact (Multiset.count_pos.mpr hx).ne' h0

/-- Action of `toFieldPoly f` on a single monomial `MvPolynomial.monomial e c`. -/
private lemma toFieldPoly_monomial {K F : Type} [Field K] [Field F] {n m : ℕ}
    (f : MvPolynomial (Fin n) K →+* F) (e : Fin n ⊕ Fin m →₀ ℕ) (c : K) :
    toFieldPoly f (MvPolynomial.monomial e c) =
      MvPolynomial.monomial (e.comapDomain Sum.inr Sum.inr_injective.injOn)
        (f (MvPolynomial.monomial (e.comapDomain Sum.inl Sum.inl_injective.injOn) c)) := by
  rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
  rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul, map_finsuppProd, map_mul]
  have hc : toFieldPoly (m := m) f (MvPolynomial.C c) = MvPolynomial.C (f (MvPolynomial.C c)) := by
    simp [toFieldPoly]
  rw [hc, mul_assoc]
  congr 1
  have hdisj : Disjoint
      (Finset.image Sum.inl (e.comapDomain Sum.inl Sum.inl_injective.injOn).support)
      (Finset.image Sum.inr (e.comapDomain Sum.inr Sum.inr_injective.injOn).support) := by
    rw [Finset.disjoint_left]
    rintro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨j, _, h⟩
    cases h
  have hunion : e.support =
      Finset.image Sum.inl (e.comapDomain Sum.inl Sum.inl_injective.injOn).support ∪
      Finset.image Sum.inr (e.comapDomain Sum.inr Sum.inr_injective.injOn).support := by
    ext x
    rcases x with i | j
    · simp [Finsupp.mem_support_iff, Finsupp.comapDomain_apply]
    · simp [Finsupp.mem_support_iff, Finsupp.comapDomain_apply]
  change (∏ x ∈ e.support, toFieldPoly f (MvPolynomial.X x ^ e x)) =
      MvPolynomial.C (∏ i ∈ (e.comapDomain Sum.inl Sum.inl_injective.injOn).support,
        f (MvPolynomial.X i ^ (e.comapDomain Sum.inl Sum.inl_injective.injOn) i)) *
      ∏ j ∈ (e.comapDomain Sum.inr Sum.inr_injective.injOn).support,
        (MvPolynomial.X j : MvPolynomial (Fin m) F) ^
          (e.comapDomain Sum.inr Sum.inr_injective.injOn) j
  have hprod_eq : (∏ x ∈ e.support, toFieldPoly f (MvPolynomial.X x ^ e x)) =
      ∏ x ∈ (Finset.image Sum.inl (e.comapDomain Sum.inl Sum.inl_injective.injOn).support ∪
        Finset.image Sum.inr (e.comapDomain Sum.inr Sum.inr_injective.injOn).support),
        toFieldPoly f (MvPolynomial.X x ^ e x) :=
    Finset.prod_congr hunion (fun _ _ => rfl)
  rw [hprod_eq, Finset.prod_union hdisj,
    Finset.prod_image (fun _ _ _ _ h => Sum.inl.inj h),
    Finset.prod_image (fun _ _ _ _ h => Sum.inr.inj h)]
  congr 1
  · rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [toFieldPoly, Finsupp.comapDomain_apply]
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp [toFieldPoly, Finsupp.comapDomain_apply]

/-- `toFieldPoly f P` has `totalDegree ≤ P.totalDegree`. -/
private lemma totalDegree_toFieldPoly_le {K F : Type} [Field K] [Field F] {n m : ℕ}
    (f : MvPolynomial (Fin n) K →+* F) (P : MvPolynomial (Fin n ⊕ Fin m) K) :
    (toFieldPoly f P).totalDegree ≤ P.totalDegree := by
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree]
  refine Finset.sup_le fun α hα => ?_
  have hne : (toFieldPoly f P).coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
  have hex : ∃ e ∈ P.support, (toFieldPoly f (MvPolynomial.monomial e (P.coeff e))).coeff α ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
    exact Finset.sum_eq_zero hall
  obtain ⟨e, he, hce⟩ := hex
  rw [toFieldPoly_monomial, MvPolynomial.coeff_monomial] at hce
  have hα_eq : e.comapDomain Sum.inr Sum.inr_injective.injOn = α := by
    by_contra h
    exact hce (ite_eq_right_iff.mpr fun h' => absurd h' h)
  subst hα_eq
  refine le_trans ?_ (Finset.le_sup (f := fun e : Fin n ⊕ Fin m →₀ ℕ => e.sum (fun _ k => k)) he)
  rw [Finsupp.sum, Finsupp.sum]
  have hsub : Finset.image Sum.inr (e.comapDomain Sum.inr Sum.inr_injective.injOn).support ⊆ e.support := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    simpa [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] using hj
  calc ∑ j ∈ (e.comapDomain Sum.inr Sum.inr_injective.injOn).support,
        (e.comapDomain Sum.inr Sum.inr_injective.injOn) j
      = ∑ x ∈ Finset.image Sum.inr (e.comapDomain Sum.inr Sum.inr_injective.injOn).support, e x := by
        rw [Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
        rfl
    _ ≤ ∑ x ∈ e.support, e x := Finset.sum_le_sum_of_subset hsub

/-- If `f` is injective and `x ∈ p.vars`, then `f x ∈ (MvPolynomial.rename f p).vars`. -/
private lemma mem_vars_rename_of_injective {σ τ R : Type*} [CommSemiring R]
    [DecidableEq σ] [DecidableEq τ] {f : σ → τ} (hf : Function.Injective f)
    {p : MvPolynomial σ R} {x : σ} (hx : x ∈ p.vars) :
    f x ∈ (MvPolynomial.rename f p).vars := by
  obtain ⟨e, he, hex⟩ := exists_mem_support_of_mem_vars hx
  have hmem : e.mapDomain f ∈ (MvPolynomial.rename f p).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_rename_mapDomain f hf]
    exact MvPolynomial.mem_support_iff.mp he
  have hval : (e.mapDomain f) (f x) = e x := by
    rw [Finsupp.mapDomain_apply, Finsupp.sum]
    rw [Finset.sum_eq_single x]
    · simp
    · intro a _ hne; simp [Finsupp.single_apply, hf.ne hne]
    · intro h; exact absurd (Finsupp.mem_support_iff.mpr hex) h
  exact mem_vars_of_mem_support hmem (hval.symm ▸ hex)

/-- `MvPolynomial.rename f` preserves `totalDegree` when `f` is injective. -/
private lemma totalDegree_rename_eq_of_injective {σ τ R : Type*} [CommSemiring R]
    {f : σ → τ} (hf : Function.Injective f) (p : MvPolynomial σ R) :
    (MvPolynomial.rename f p).totalDegree = p.totalDegree := by
  apply le_antisymm (MvPolynomial.totalDegree_rename_le f p)
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree]
  refine Finset.sup_le fun e he => ?_
  have hmem : e.mapDomain f ∈ (MvPolynomial.rename f p).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_rename_mapDomain f hf]
    exact MvPolynomial.mem_support_iff.mp he
  have hsum : (e.mapDomain f).sum (fun _ k => k) = e.sum (fun _ k => k) := by
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
  rw [← hsum]
  exact Finset.le_sup (f := fun d : τ →₀ ℕ => d.sum (fun _ k => k)) hmem

/-- `MvPolynomial.map f` preserves `totalDegree` when `f` is injective. -/
private lemma totalDegree_map_eq_of_injective {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    {f : R →+* S} (hf : Function.Injective f) (p : MvPolynomial σ R) :
    (MvPolynomial.map f p).totalDegree = p.totalDegree := by
  have hsupp : (MvPolynomial.map f p).support = p.support := by
    ext e
    simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map, ne_eq]
    constructor
    · intro h h0; exact h (by rw [h0, map_zero])
    · intro h h0; exact h (hf (h0.trans (map_zero f).symm))
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree, hsupp]

/-- If `f` is injective and `P` has a variable in `Sum.inr _`, then `1 ≤ (toFieldPoly f P).totalDegree`. -/
private lemma one_le_totalDegree_toFieldPoly_of_exists_var_right {K F : Type} [Field K] [Field F]
    {n m : ℕ} {f : MvPolynomial (Fin n) K →+* F} (hf_inj : Function.Injective f)
    {P : MvPolynomial (Fin n ⊕ Fin m) K} (hvar : ∃ x ∈ P.vars, x.isRight) :
    1 ≤ (toFieldPoly f P).totalDegree := by
  rcases hvar with ⟨x, hx_vars, hx_right⟩
  cases x with
  | inl _ => simp at hx_right
  | inr j =>
    obtain ⟨e₀, he₀_supp, he₀_j'⟩ := exists_mem_support_of_mem_vars hx_vars
    let α₀ : Fin m →₀ ℕ := e₀.comapDomain Sum.inr Sum.inr_injective.injOn
    let β₀ : Fin n →₀ ℕ := e₀.comapDomain Sum.inl Sum.inl_injective.injOn
    have hcoeff_ne : (toFieldPoly f P).coeff α₀ ≠ 0 := by
      have hsum : (toFieldPoly f P).coeff α₀ =
          f (∑ e ∈ P.support, if e.comapDomain Sum.inr Sum.inr_injective.injOn = α₀
            then MvPolynomial.monomial (e.comapDomain Sum.inl Sum.inl_injective.injOn) (P.coeff e)
            else 0) := by
        conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [toFieldPoly_monomial, MvPolynomial.coeff_monomial]
        split_ifs <;> simp
      rw [hsum]
      intro h0
      have hinner0 : (∑ e ∈ P.support, if e.comapDomain Sum.inr Sum.inr_injective.injOn = α₀
          then MvPolynomial.monomial (e.comapDomain Sum.inl Sum.inl_injective.injOn) (P.coeff e)
          else 0) = 0 := hf_inj (h0.trans (map_zero f).symm)
      have hβ₀ := congr_arg (fun q => q.coeff β₀) hinner0
      rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hβ₀
      have hsingle : (∑ e ∈ P.support,
          (if e.comapDomain Sum.inr Sum.inr_injective.injOn = α₀
            then MvPolynomial.monomial (e.comapDomain Sum.inl Sum.inl_injective.injOn) (P.coeff e)
            else 0).coeff β₀) = P.coeff e₀ := by
        rw [Finset.sum_eq_single e₀]
        · simp [α₀, β₀, MvPolynomial.coeff_monomial]
        · intro e _ hne
          split_ifs with hr
          · rw [MvPolynomial.coeff_monomial]
            split_ifs with hl
            · exfalso; apply hne
              ext y
              cases y with
              | inl i => exact congr_arg (fun d => d i) hl
              | inr k => exact congr_arg (fun d => d k) hr
            · rfl
          · simp
        · intro h; exact absurd he₀_supp h
      rw [hsingle] at hβ₀
      exact MvPolynomial.mem_support_iff.mp he₀_supp hβ₀
    have hα₀_supp : α₀ ∈ (toFieldPoly f P).support := MvPolynomial.mem_support_iff.mpr hcoeff_ne
    have hα₀_pos : 1 ≤ α₀.sum (fun _ k => k) := by
      have hj_supp : j ∈ α₀.support := by
        simpa [α₀, Finsupp.mem_support_iff, Finsupp.comapDomain_apply] using he₀_j'
      have h1 : α₀ j ≤ α₀.sum (fun _ k => k) :=
        Finset.single_le_sum (f := fun k => α₀ k) (fun _ _ => Nat.zero_le _) hj_supp
      have hj_pos : 1 ≤ α₀ j := Nat.pos_of_ne_zero (by simpa [α₀, Finsupp.comapDomain_apply] using he₀_j')
      omega
    exact le_trans hα₀_pos
      (Finset.le_sup (f := fun e : Fin m →₀ ℕ => e.sum (fun _ k => k)) hα₀_supp)

/-- A ring isomorphism `e : E₁ ≃+* E₂` between fields lifts to a ring isomorphism
`AlgebraicClosure E₁ ≃+* AlgebraicClosure E₂` commuting with `e`. -/
private noncomputable def algClosRingEquiv {E₁ E₂ : Type*} [Field E₁] [Field E₂]
    (e : E₁ ≃+* E₂) :
    { φ : AlgebraicClosure E₁ ≃+* AlgebraicClosure E₂ //
      ∀ x : E₁, φ (algebraMap E₁ (AlgebraicClosure E₁) x) =
        algebraMap E₂ (AlgebraicClosure E₂) (e x) } := by
  letI : Algebra E₁ (AlgebraicClosure E₂) :=
    ((algebraMap E₂ (AlgebraicClosure E₂)).comp e.toRingHom).toAlgebra
  have hφ_alg : AlgebraicClosure E₁ →ₐ[E₁] AlgebraicClosure E₂ := IsAlgClosed.lift
  have hφ_comm : ∀ x : E₁, hφ_alg (algebraMap E₁ (AlgebraicClosure E₁) x) =
      algebraMap E₂ (AlgebraicClosure E₂) (e x) := fun x => hφ_alg.commutes x
  have hsurj : Function.Surjective hφ_alg := by
    intro y
    obtain ⟨p, hp_monic, hp_eval⟩ := Algebra.IsIntegral.isIntegral (R := E₂) y
    let p₁ : Polynomial E₁ := p.map e.symm.toRingHom
    have hp₁_monic : p₁.Monic := hp_monic.map e.symm.toRingHom
    have hsplits : (p₁.map (algebraMap E₁ (AlgebraicClosure E₁))).Splits :=
      IsAlgClosed.splits _
    have hroots : Polynomial.eval₂ (algebraMap E₂ (AlgebraicClosure E₂)) y p = 0 := hp_eval
    have hmap_eq : p.map (algebraMap E₂ (AlgebraicClosure E₂)) =
        (p₁.map (algebraMap E₁ (AlgebraicClosure E₁))).map hφ_alg.toRingHom := by
      rw [Polynomial.map_map]
      simp only [p₁, Polynomial.map_map]
      congr 1
      ext x
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.toRingHom_eq_coe, hφ_comm, RingEquiv.apply_symm_apply]
    have hy_root : Polynomial.eval y ((p₁.map (algebraMap E₁ (AlgebraicClosure E₁))).map hφ_alg.toRingHom) = 0 := by
      rw [← hmap_eq, Polynomial.eval_map]
      exact hroots
    have hprod := hsplits.eq_prod_roots_of_monic (hp₁_monic.map (algebraMap E₁ (AlgebraicClosure E₁)))
    rw [hprod, Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod,
      Multiset.prod_eq_zero_iff] at hy_root
    rcases Multiset.mem_map.mp hy_root with ⟨q, hq_mem, hq_eval⟩
    rcases Multiset.mem_map.mp hq_mem with ⟨q₁, hq₁_mem, rfl⟩
    rcases Multiset.mem_map.mp hq₁_mem with ⟨a, _, rfl⟩
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      sub_eq_zero] at hq_eval
    exact ⟨a, hq_eval.symm⟩
  exact ⟨RingEquiv.ofBijective hφ_alg.toRingHom ⟨hφ_alg.toRingHom.injective, hsurj⟩,
    fun x => by simpa using hφ_comm x⟩

/-- If `φ : AlgebraicClosure E →+* L'` and `v : σ → L'` make `eval₂Hom (φ ∘ algebraMap) v`
injective on `E[σ]`, then `eval₂Hom φ v` is injective on `(AlgebraicClosure E)[σ]`. -/
private lemma eval₂_algClos_injective {E L' : Type*} [Field E] [Field L'] {σ : Type*}
    (φ : AlgebraicClosure E →+* L') (v : σ → L')
    (hS_inj : Function.Injective (MvPolynomial.eval₂Hom (φ.comp (algebraMap E (AlgebraicClosure E))) v)) :
    Function.Injective (MvPolynomial.eval₂Hom φ v) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro p hp0
  by_contra hpne
  let S := MvPolynomial σ E
  let ιSL : S →+* MvPolynomial σ (AlgebraicClosure E) :=
    MvPolynomial.map (algebraMap E (AlgebraicClosure E))
  letI : Algebra S (MvPolynomial σ (AlgebraicClosure E)) := ιSL.toAlgebra
  have hp_int : IsIntegral S p := by
    rw [p.as_sum]
    refine IsIntegral.sum _ fun e _ => ?_
    rw [MvPolynomial.monomial_eq]
    refine IsIntegral.mul ?_ ?_
    · rcases Algebra.IsIntegral.isIntegral (R := E) (p.coeff e) with ⟨f, hf_monic, hf_eval⟩
      refine ⟨f.map MvPolynomial.C, hf_monic.map MvPolynomial.C, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : ιSL.comp MvPolynomial.C = MvPolynomial.C.comp (algebraMap E (AlgebraicClosure E)) := by
        apply RingHom.ext; intro a; exact MvPolynomial.map_C (algebraMap E (AlgebraicClosure E)) a
      change Polynomial.eval₂ (ιSL.comp MvPolynomial.C) (MvPolynomial.C (p.coeff e)) f = 0
      rw [hcomp, ← Polynomial.hom_eval₂ f (algebraMap E (AlgebraicClosure E)) MvPolynomial.C (p.coeff e),
        hf_eval, map_zero]
    · have hmem : (e.prod fun n k => (MvPolynomial.X n : MvPolynomial σ (AlgebraicClosure E)) ^ k) =
          algebraMap S _ (e.prod fun n k => (MvPolynomial.X n : S) ^ k) := by
        change _ = ιSL _
        rw [Finsupp.prod, Finsupp.prod, map_prod]
        refine Finset.prod_congr rfl fun n _ => ?_
        rw [map_pow, MvPolynomial.map_X]
      rw [hmem]
      exact isIntegral_algebraMap
  have hex : ∃ k, ∃ q : Polynomial S, q ≠ 0 ∧ q.natDegree = k ∧ Polynomial.eval₂ ιSL p q = 0 := by
    rcases hp_int with ⟨q, hq_m, hq_e⟩
    exact ⟨q.natDegree, q, hq_m.ne_zero, rfl, hq_e⟩
  let nmin := Nat.find hex
  obtain ⟨q, hq0, hqdeg, hqe⟩ := Nat.find_spec hex
  have hq_c0 : q.coeff 0 ≠ 0 := by
    intro hc0
    obtain ⟨q', hq'⟩ : ∃ q' : Polynomial S, q = Polynomial.X * q' := by
      refine ⟨q.divX, ?_⟩
      have := Polynomial.X_mul_divX_add q
      rw [hc0, map_zero, add_zero] at this
      exact this.symm
    have hq'0 : q' ≠ 0 := by rintro rfl; simp at hq'; exact hq0 hq'
    have hq'_ev : Polynomial.eval₂ ιSL p q' = 0 := by
      rw [hq', Polynomial.eval₂_mul, Polynomial.eval₂_X] at hqe
      exact (mul_eq_zero.mp hqe).resolve_left hpne
    have hq'_deg : q'.natDegree < nmin := by
      have := Polynomial.natDegree_X_mul hq'0
      rw [← hq'] at this
      omega
    exact Nat.find_min hex hq'_deg ⟨q', hq'0, rfl, hq'_ev⟩
  have hcomp_S : (MvPolynomial.eval₂Hom φ v).comp ιSL =
      MvPolynomial.eval₂Hom (φ.comp (algebraMap E (AlgebraicClosure E))) v := by
    ext x
    · simp [ιSL]
    · simp [ιSL]
  have h0_ev : MvPolynomial.eval₂Hom φ v (ιSL (q.coeff 0)) = 0 := by
    have h1 := congr_arg (MvPolynomial.eval₂Hom φ v) hqe
    rw [map_zero, Polynomial.hom_eval₂, hp0] at h1
    have h2 : Polynomial.eval₂ ((MvPolynomial.eval₂Hom φ v).comp ιSL) 0 q =
        MvPolynomial.eval₂Hom φ v (ιSL (q.coeff 0)) := by
      rw [Polynomial.eval₂_at_zero]; rfl
    exact h2.symm.trans h1
  have h0_S : MvPolynomial.eval₂Hom (φ.comp (algebraMap E (AlgebraicClosure E))) v (q.coeff 0) = 0 := by
    have h1 := RingHom.congr_fun hcomp_S (q.coeff 0)
    exact h1.symm.trans h0_ev
  exact hq_c0 (hS_inj (h0_S.trans (map_zero _).symm))

/-- Image of `blockSplitPoly sz T F` in `L_T[in(T)]`, where `L_T = AlgebraicClosure (FractionRing K[out(T)])`. -/
private noncomputable def blockAlgPoly {K : Type} [Field K] {β r' : ℕ}
    (sz : Fin β → ℕ) (T : Finset (Fin β))
    (F : MvPolynomial ((Σ s : Fin β, Fin (sz s)) ⊕ Fin r') K) :
    MvPolynomial (Fin (Fintype.card ({p : Σ s : Fin β, Fin (sz s) // p.1 ∈ T} ⊕ Fin r')))
      (AlgebraicClosure (FractionRing
        (MvPolynomial (Fin (Fintype.card {p : Σ s : Fin β, Fin (sz s) // p.1 ∉ T})) K))) :=
  let R := MvPolynomial (Fin (Fintype.card {p : Σ s : Fin β, Fin (sz s) // p.1 ∉ T})) K
  MvPolynomial.map (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R)))
    (toFieldPoly (F := FractionRing R) (algebraMap R (FractionRing R)) (blockSplitPoly sz T F))

/-- `blockSplitEquiv sz T x` being on the right is monotone in `T`. -/
private lemma isRight_blockSplitEquiv_mono {β r' : ℕ} (sz : Fin β → ℕ)
    {T₁ T₂ : Finset (Fin β)} (hsub : T₁ ⊆ T₂) {x : (Σ s : Fin β, Fin (sz s)) ⊕ Fin r'}
    (hx : (blockSplitEquiv sz T₁ x).isRight) :
    (blockSplitEquiv sz T₂ x).isRight := by
  cases x with
  | inl p =>
    by_cases hp : p.1 ∈ T₁
    · have hp2 : p.1 ∈ T₂ := hsub hp
      simp [blockSplitEquiv, hp2]
    · simp [blockSplitEquiv, hp] at hx
  | inr j => simp [blockSplitEquiv]

/-- If `F` is irreducible in `K[(Σ s, Fin (sz s)) ⊕ Fin r']`, then `blockSplitPoly sz T F` cannot
factor as a product of two positive-degree polynomials over `FractionRing K[out(T)]`. -/
private lemma not_reducible_over_frac_of_irreducible {K : Type} [Field K] {β r' : ℕ}
    (sz : Fin β → ℕ) (T : Finset (Fin β))
    {F : MvPolynomial ((Σ s : Fin β, Fin (sz s)) ⊕ Fin r') K} (hF_irred : Irreducible F)
    {U V : MvPolynomial (Fin (Fintype.card ({p : Σ s : Fin β, Fin (sz s) // p.1 ∈ T} ⊕ Fin r')))
      (FractionRing (MvPolynomial (Fin (Fintype.card {p : Σ s : Fin β, Fin (sz s) // p.1 ∉ T})) K))}
    (hmul : toFieldPoly
      (F := FractionRing (MvPolynomial (Fin (Fintype.card {p : Σ s : Fin β, Fin (sz s) // p.1 ∉ T})) K))
      (algebraMap _ _) (blockSplitPoly sz T F) = U * V)
    (hU : 0 < U.totalDegree) (hV : 0 < V.totalDegree) :
    False := by
  let n_out := Fintype.card {p : Σ s : Fin β, Fin (sz s) // p.1 ∉ T}
  let n_in := Fintype.card ({p : Σ s : Fin β, Fin (sz s) // p.1 ∈ T} ⊕ Fin r')
  let R := MvPolynomial (Fin n_out) K
  let E := FractionRing R
  let ePoly : MvPolynomial ((Σ s : Fin β, Fin (sz s)) ⊕ Fin r') K ≃ₐ[K]
      MvPolynomial (Fin n_in) R :=
    ((MvPolynomial.renameEquiv K (blockSplitEquiv sz T)).trans
      (MvPolynomial.renameEquiv K (Equiv.sumComm _ _))).trans
      (MvPolynomial.sumAlgEquiv K (Fin n_in) (Fin n_out))
  have hmap_eq : MvPolynomial.map (algebraMap R E) (ePoly F) = U * V := by
    rw [← hmul, toFieldPoly_eq_map_sumEquiv]
    rfl
  obtain ⟨U₀, V₀, hUV₀, hU₀_deg, hV₀_deg⟩ :=
    reducible_of_reducible_fractionRing ⟨U, V, hmap_eq, hU, hV⟩
  have hF_mul : F = ePoly.symm U₀ * ePoly.symm V₀ := by
    rw [← map_mul, ← hUV₀, ePoly.symm_apply_apply]
  have not_unit_of_pos_deg : ∀ W : MvPolynomial (Fin n_in) R, 0 < W.totalDegree →
      ¬ IsUnit (ePoly.symm W) := by
    intro W hW hu
    have huW : IsUnit W := by
      have := hu.map ePoly.toRingHom
      simpa using this
    have huE : IsUnit (MvPolynomial.map (algebraMap R E) W) :=
      huW.map (MvPolynomial.map (algebraMap R E))
    rcases mvPoly_isUnit_iff_eq_C.mp huE with ⟨c, _, hc⟩
    have hdeg0 : (MvPolynomial.map (algebraMap R E) W).totalDegree = 0 := by
      rw [hc, MvPolynomial.totalDegree_C]
    have hW_deg : W.totalDegree = (MvPolynomial.map (algebraMap R E) W).totalDegree :=
      (totalDegree_map_eq_of_injective (IsFractionRing.injective R E) W).symm
    omega
  rcases hF_irred.isUnit_or_isUnit hF_mul with hu | hv
  · exact not_unit_of_pos_deg U₀ hU₀_deg hu
  · exact not_unit_of_pos_deg V₀ hV₀_deg hv

/-- Basic degree and factor-count bounds on `blockAlgPoly sz T F`. -/
private lemma blockAlgPoly_bounds {K : Type} [Field K] {β r' : ℕ}
    (sz : Fin β → ℕ) (T : Finset (Fin β))
    {F : MvPolynomial ((Σ s : Fin β, Fin (sz s)) ⊕ Fin r') K}
    (hF_in : ∃ x ∈ F.vars, (blockSplitEquiv sz T x).isRight) :
    1 ≤ (blockAlgPoly sz T F).totalDegree ∧
    (blockAlgPoly sz T F).totalDegree ≤ F.totalDegree ∧
    blockAlgPoly sz T F ≠ 0 ∧
    1 ≤ polyFactorCount (blockAlgPoly sz T F) ∧
    polyFactorCount (blockAlgPoly sz T F) ≤ F.totalDegree := by
  let R := MvPolynomial (Fin (Fintype.card {p : Σ s : Fin β, Fin (sz s) // p.1 ∉ T})) K
  let E := FractionRing R
  let L := AlgebraicClosure E
  have hEq : blockAlgPoly sz T F =
      toFieldPoly (F := L) ((algebraMap E L).comp (algebraMap R E)) (blockSplitPoly sz T F) :=
    map_toFieldPoly _ _ _
  have hinj : Function.Injective ((algebraMap E L).comp (algebraMap R E)) :=
    (algebraMap E L).injective.comp (IsFractionRing.injective R E)
  have hvar : ∃ y ∈ (blockSplitPoly sz T F).vars, y.isRight := by
    rcases hF_in with ⟨x, hx_v, hx_r⟩
    refine ⟨blockSplitEquiv sz T x, ?_, hx_r⟩
    exact mem_vars_rename_of_injective (blockSplitEquiv sz T).injective hx_v
  have h1 : 1 ≤ (blockAlgPoly sz T F).totalDegree := by
    rw [hEq]
    exact one_le_totalDegree_toFieldPoly_of_exists_var_right hinj hvar
  have h2 : (blockAlgPoly sz T F).totalDegree ≤ F.totalDegree := by
    rw [hEq]
    exact le_trans (totalDegree_toFieldPoly_le _ _) (MvPolynomial.totalDegree_rename_le _ _)
  have hne : blockAlgPoly sz T F ≠ 0 := by
    intro h0; rw [h0, MvPolynomial.totalDegree_zero] at h1; omega
  have hnu : ¬ IsUnit (blockAlgPoly sz T F) := by
    intro hu
    rcases mvPoly_isUnit_iff_eq_C.mp hu with ⟨c, _, hc⟩
    rw [hc, MvPolynomial.totalDegree_C] at h1; omega
  have hfc1 : 1 ≤ polyFactorCount (blockAlgPoly sz T F) :=
    one_le_polyFactorCount_of_not_isUnit hne hnu
  have hfc2 : polyFactorCount (blockAlgPoly sz T F) ≤ F.totalDegree :=
    le_trans (polyFactorCount_le_totalDegree hne) h2
  exact ⟨h1, h2, hne, hfc1, hfc2⟩

/-- Inclusion of outer variables `out(insert s T) ↪ out(T)`. -/
private noncomputable def blockStepIncOut {β : ℕ} (sz : Fin β → ℕ) (T : Finset (Fin β)) (s : Fin β) :
    Fin (Fintype.card {p : Σ t : Fin β, Fin (sz t) // p.1 ∉ insert s T}) →
      Fin (Fintype.card {p : Σ t : Fin β, Fin (sz t) // p.1 ∉ T}) :=
  fun i => blockOutEquiv sz T
    ⟨((blockOutEquiv sz (insert s T)).symm i).1,
      fun hmem => ((blockOutEquiv sz (insert s T)).symm i).2 (Finset.mem_insert_of_mem hmem)⟩

private lemma blockStepIncOut_injective {β : ℕ} (sz : Fin β → ℕ) (T : Finset (Fin β)) (s : Fin β) :
    Function.Injective (blockStepIncOut sz T s) := by
  intro i₁ i₂ h
  have h1 := (blockOutEquiv sz T).injective h
  have h2 : ((blockOutEquiv sz (insert s T)).symm i₁).1 =
      ((blockOutEquiv sz (insert s T)).symm i₂).1 := Subtype.mk.inj h1
  exact (blockOutEquiv sz (insert s T)).symm.injective (Subtype.ext h2)

/-- Split `in(insert s T)` into `Fin (sz s) ⊕ in(T)` when `s ∉ T`. -/
private noncomputable def blockStepInEquiv {β r' : ℕ} (sz : Fin β → ℕ) (T : Finset (Fin β))
    {s : Fin β} (hs : s ∉ T) :
    Fin (Fintype.card ({p : Σ t : Fin β, Fin (sz t) // p.1 ∈ insert s T} ⊕ Fin r')) ≃
      Fin (sz s) ⊕ Fin (Fintype.card ({p : Σ t : Fin β, Fin (sz t) // p.1 ∈ T} ⊕ Fin r')) :=
  { toFun := fun j => match (blockInEquiv sz (insert s T)).symm j with
      | Sum.inl ⟨p, hp⟩ =>
        if hps : p.1 = s then Sum.inl (hps ▸ p.2)
        else Sum.inr (blockInEquiv sz T (Sum.inl ⟨p, (Finset.mem_insert.mp hp).resolve_left hps⟩))
      | Sum.inr k => Sum.inr (blockInEquiv sz T (Sum.inr k))
    invFun := fun y => match y with
      | Sum.inl k => blockInEquiv sz (insert s T) (Sum.inl ⟨⟨s, k⟩, Finset.mem_insert_self s T⟩)
      | Sum.inr j => match (blockInEquiv sz T).symm j with
        | Sum.inl ⟨p, hp⟩ => blockInEquiv sz (insert s T) (Sum.inl ⟨p, Finset.mem_insert_of_mem hp⟩)
        | Sum.inr k => blockInEquiv sz (insert s T) (Sum.inr k)
    left_inv := by
      intro j
      dsimp only
      cases hj : (blockInEquiv sz (insert s T)).symm j with
      | inl p =>
        rcases p with ⟨⟨t, k⟩, hp⟩
        dsimp only
        by_cases hts : t = s
        · subst hts
          simp only [↓reduceDIte]
          have := (congr_arg (blockInEquiv sz (insert t T)) hj).symm
          simpa using this
        · simp only [hts, ↓reduceDIte, Equiv.symm_apply_apply]
          have := (congr_arg (blockInEquiv sz (insert s T)) hj).symm
          simpa using this
      | inr k =>
        simp only [Equiv.symm_apply_apply]
        have := (congr_arg (blockInEquiv sz (insert s T)) hj).symm
        simpa using this
    right_inv := by
      rintro (k | j)
      · simp
      · dsimp only
        cases hj : (blockInEquiv sz T).symm j with
        | inl p =>
          rcases p with ⟨⟨t, k⟩, hp⟩
          have hts : t ≠ s := fun h => hs (h ▸ hp)
          simp only [Equiv.symm_apply_apply, hts, ↓reduceDIte]
          have := (congr_arg (blockInEquiv sz T) hj).symm
          simpa using this
        | inr k =>
          simp only [Equiv.symm_apply_apply]
          have := (congr_arg (blockInEquiv sz T) hj).symm
          simpa using this }

/-- Split `out(T)` into `out(insert s T) ⊕ Fin (sz s)` when `s ∉ T`. -/
private noncomputable def blockStepOutEquiv {β : ℕ} (sz : Fin β → ℕ) (T : Finset (Fin β))
    {s : Fin β} (hs : s ∉ T) :
    Fin (Fintype.card {p : Σ t : Fin β, Fin (sz t) // p.1 ∉ insert s T}) ⊕ Fin (sz s) ≃
      Fin (Fintype.card {p : Σ t : Fin β, Fin (sz t) // p.1 ∉ T}) :=
  { toFun := fun y => match y with
      | Sum.inl i => blockStepIncOut sz T s i
      | Sum.inr k => blockOutEquiv sz T ⟨⟨s, k⟩, hs⟩
    invFun := fun i =>
      let p := (blockOutEquiv sz T).symm i
      if hps : p.1.1 = s then Sum.inr (Fin.cast (congr_arg sz hps) p.1.2)
      else Sum.inl (blockOutEquiv sz (insert s T) ⟨p.1, by
        intro hmem
        rcases Finset.mem_insert.mp hmem with rfl | hT
        · exact hps rfl
        · exact p.2 hT⟩)
    left_inv := by
      rintro (i | k)
      · dsimp only [blockStepIncOut]
        rw [Equiv.symm_apply_apply]
        have hne : ((blockOutEquiv sz (insert s T)).symm i).1.1 ≠ s :=
          fun h => ((blockOutEquiv sz (insert s T)).symm i).2 (h.symm ▸ Finset.mem_insert_self s T)
        simp [hne]
      · dsimp only
        rw [Equiv.symm_apply_apply]
        simp
    right_inv := by
      intro i
      dsimp only
      by_cases hps : ((blockOutEquiv sz T).symm i).1.1 = s
      · simp only [hps, ↓reduceDIte]
        have heq : (⟨⟨s, Fin.cast (congr_arg sz hps) ((blockOutEquiv sz T).symm i).1.2⟩, hs⟩ :
            {p : Σ t : Fin β, Fin (sz t) // p.1 ∉ T}) = (blockOutEquiv sz T).symm i := by
          apply Subtype.ext
          refine Sigma.ext hps.symm ?_
          apply (Fin.heq_ext_iff (congr_arg sz hps.symm)).mpr
          simp
        rw [heq, Equiv.apply_symm_apply]
      · simp only [hps, ↓reduceDIte, blockStepIncOut, Equiv.symm_apply_apply]
        exact Equiv.apply_symm_apply _ _ }

/-- Injectivity of `eval₂Hom ιL v_s : L_{insert s T}[Fin (sz s)] →+* L_T`. -/
private lemma block_step_eval_inj {K : Type} [Field K] {β : ℕ}
    (sz : Fin β → ℕ) (T : Finset (Fin β)) {s : Fin β} (hs : s ∉ T)
    (ιL : AlgebraicClosure (FractionRing (MvPolynomial (Fin (Fintype.card {p : Σ t : Fin β, Fin (sz t) // p.1 ∉ insert s T})) K)) →+*
          AlgebraicClosure (FractionRing (MvPolynomial (Fin (Fintype.card {p : Σ t : Fin β, Fin (sz t) // p.1 ∉ T})) K)))
    (hιL_R : ∀ x : MvPolynomial (Fin (Fintype.card {p : Σ t : Fin β, Fin (sz t) // p.1 ∉ insert s T})) K,
      ιL (algebraMap (FractionRing (MvPolynomial (Fin (Fintype.card {p : Σ t : Fin β, Fin (sz t) // p.1 ∉ insert s T})) K)) _
        (algebraMap _ _ x)) =
      algebraMap (FractionRing (MvPolynomial (Fin (Fintype.card {p : Σ t : Fin β, Fin (sz t) // p.1 ∉ T})) K)) _
        (algebraMap _ _ (MvPolynomial.rename (blockStepIncOut sz T s) x))) :
    Function.Injective (MvPolynomial.eval₂Hom ιL (fun j : Fin (sz s) =>
      algebraMap (FractionRing (MvPolynomial (Fin (Fintype.card {p : Σ t : Fin β, Fin (sz t) // p.1 ∉ T})) K)) _
        (algebraMap (MvPolynomial (Fin (Fintype.card {p : Σ t : Fin β, Fin (sz t) // p.1 ∉ T})) K) _
          (MvPolynomial.X (blockOutEquiv sz T ⟨⟨s, j⟩, hs⟩))))) := by
  classical
  let R_T := MvPolynomial (Fin (Fintype.card {p : Σ t : Fin β, Fin (sz t) // p.1 ∉ T})) K
  let E_T := FractionRing R_T
  let L_T := AlgebraicClosure E_T
  let R_T' := MvPolynomial (Fin (Fintype.card {p : Σ t : Fin β, Fin (sz t) // p.1 ∉ insert s T})) K
  let E_T' := FractionRing R_T'
  let L_T' := AlgebraicClosure E_T'
  let v_s : Fin (sz s) → L_T := fun j =>
    algebraMap E_T L_T (algebraMap R_T E_T (MvPolynomial.X (blockOutEquiv sz T ⟨⟨s, j⟩, hs⟩)))
  apply eval₂_algClos_injective ιL v_s
  rw [injective_iff_map_eq_zero]
  intro p hp0
  have hcoeff : ∀ e ∈ p.support, ∃ (n : R_T') (d : nonZeroDivisors R_T'),
      p.coeff e = IsLocalization.mk' E_T' n d := fun e _ => by
    obtain ⟨⟨n, d⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R_T') (p.coeff e)
    exact ⟨n, d, h.symm⟩
  choose num den hnd using hcoeff
  let denP : R_T' := ∏ e ∈ p.support.attach, (den e.1 e.2 : R_T')
  have hden0 : denP ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun e _ => nonZeroDivisors.ne_zero (den e.1 e.2).2
  let p' : MvPolynomial (Fin (sz s)) R_T' :=
    ∑ e ∈ p.support.attach, MvPolynomial.monomial e.1
      (num e.1 e.2 * ∏ e' ∈ p.support.attach.erase e, (den e'.1 e'.2 : R_T'))
  have hp'_eq : MvPolynomial.map (algebraMap R_T' E_T') p' =
      MvPolynomial.C (algebraMap R_T' E_T' denP) * p := by
    apply MvPolynomial.ext; intro e
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
    by_cases he : e ∈ p.support
    · have he_att : (⟨e, he⟩ : {x // x ∈ p.support}) ∈ p.support.attach := Finset.mem_attach _ _
      have hp'e : p'.coeff e = num e he * ∏ e' ∈ p.support.attach.erase ⟨e, he⟩, (den e'.1 e'.2 : R_T') := by
        simp only [p', MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single ⟨e, he⟩]
        · simp [MvPolynomial.coeff_monomial]
        · intro x _ hne
          have hxe : x.1 ≠ e := fun h => hne (Subtype.ext h)
          simp [MvPolynomial.coeff_monomial, hxe]
        · intro h; exact absurd he_att h
      rw [hp'e, map_mul, hnd e he]
      have hsplit : denP = (den e he : R_T') * ∏ e' ∈ p.support.attach.erase ⟨e, he⟩, (den e'.1 e'.2 : R_T') :=
        (Finset.mul_prod_erase p.support.attach (fun x => (den x.1 x.2 : R_T')) he_att).symm
      rw [hsplit, map_mul]
      calc algebraMap R_T' E_T' (num e he) *
            algebraMap R_T' E_T' (∏ e' ∈ p.support.attach.erase ⟨e, he⟩, (den e'.1 e'.2 : R_T'))
          = (IsLocalization.mk' E_T' (num e he) (den e he) * algebraMap R_T' E_T' (den e he : R_T')) *
            algebraMap R_T' E_T' (∏ e' ∈ p.support.attach.erase ⟨e, he⟩, (den e'.1 e'.2 : R_T')) := by
              rw [IsLocalization.mk'_spec]
        _ = algebraMap R_T' E_T' (den e he : R_T') *
            algebraMap R_T' E_T' (∏ e' ∈ p.support.attach.erase ⟨e, he⟩, (den e'.1 e'.2 : R_T')) *
            IsLocalization.mk' E_T' (num e he) (den e he) := by ring
    · rw [MvPolynomial.notMem_support_iff.mp he, mul_zero]
      have hp'e : p'.coeff e = 0 := by
        simp only [p', MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun x _ => ?_
        have hxe : x.1 ≠ e := by rintro rfl; exact he x.2
        simp [MvPolynomial.coeff_monomial, hxe]
      rw [hp'e, map_zero]
  -- Direct ring hom `eR_split : R_T'[Fin (sz s)] →+* R_T` with left inverse `eR_split_inv`
  let eOutSplit := blockStepOutEquiv sz T hs
  let eR_split : MvPolynomial (Fin (sz s)) R_T' →+* R_T :=
    MvPolynomial.eval₂Hom (MvPolynomial.rename (blockStepIncOut sz T s)).toRingHom
      (fun k => MvPolynomial.X (blockOutEquiv sz T ⟨⟨s, k⟩, hs⟩))
  let eR_split_inv : R_T →+* MvPolynomial (Fin (sz s)) R_T' :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
      (fun i => match eOutSplit.symm i with
        | Sum.inl j => MvPolynomial.C (MvPolynomial.X j)
        | Sum.inr k => MvPolynomial.X k)
  have heR_left_inv : ∀ q, eR_split_inv (eR_split q) = q := by
    have hcomp : eR_split_inv.comp eR_split = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, RingHom.id_apply, eR_split, MvPolynomial.eval₂Hom_C,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        induction c using MvPolynomial.induction_on with
        | C a =>
          rw [MvPolynomial.rename_C, MvPolynomial.eval₂Hom_C]
          rfl
        | add a b ha hb => simp [map_add, ha, hb]
        | mul_X a j ha =>
          rw [map_mul, map_mul, ha, MvPolynomial.rename_X, MvPolynomial.C_mul]
          congr 1
          dsimp only [eR_split_inv]
          rw [MvPolynomial.eval₂Hom_X']
          have h1 : eOutSplit.symm (blockStepIncOut sz T s j) = Sum.inl j :=
            eOutSplit.symm_apply_apply (Sum.inl j)
          rw [h1]
      · intro k
        dsimp only [RingHom.comp_apply, RingHom.id_apply, eR_split, eR_split_inv]
        rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
        have h1 : eOutSplit.symm (blockOutEquiv sz T ⟨⟨s, k⟩, hs⟩) = Sum.inr k :=
          eOutSplit.symm_apply_apply (Sum.inr k)
        rw [h1]
    exact fun q => RingHom.congr_fun hcomp q
  have heval_p' : MvPolynomial.eval₂Hom (ιL.comp (algebraMap E_T' L_T')) v_s
      (MvPolynomial.map (algebraMap R_T' E_T') p') =
      algebraMap E_T L_T (algebraMap R_T E_T (eR_split p')) := by
    have hcomp : (MvPolynomial.eval₂Hom (ιL.comp (algebraMap E_T' L_T')) v_s).comp
        (MvPolynomial.map (algebraMap R_T' E_T')) =
        ((algebraMap E_T L_T).comp (algebraMap R_T E_T)).comp eR_split := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C, eR_split,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact hιL_R c
      · intro k
        simp [eR_split, v_s]
    exact RingHom.congr_fun hcomp p'
  have h0_L : algebraMap E_T L_T (algebraMap R_T E_T (eR_split p')) = 0 := by
    rw [← heval_p', hp'_eq, map_mul, hp0, mul_zero]
  have hp'_0 : p' = 0 := by
    have h1 : eR_split p' = 0 := by
      have h0_E : algebraMap R_T E_T (eR_split p') = 0 :=
        (algebraMap E_T L_T).injective (h0_L.trans (map_zero (algebraMap E_T L_T)).symm)
      exact IsFractionRing.injective R_T E_T (h0_E.trans (map_zero (algebraMap R_T E_T)).symm)
    calc p' = eR_split_inv (eR_split p') := (heR_left_inv p').symm
      _ = eR_split_inv 0 := congr_arg eR_split_inv h1
      _ = 0 := map_zero eR_split_inv
  rw [hp'_0, map_zero] at hp'_eq
  have hd_ne : (MvPolynomial.C (algebraMap R_T' E_T' denP) : MvPolynomial (Fin (sz s)) E_T') ≠ 0 := by
    intro h0
    have h1 := MvPolynomial.C_eq_zero.mp h0
    exact hden0 (IsFractionRing.injective R_T' E_T' (h1.trans (map_zero _).symm))
  exact (mul_eq_zero.mp hp'_eq.symm).resolve_left hd_ne

/-- If `F` has a variable in `in(T)`, then `F_E` (over `E_{insert s T}`) has a variable in `Sum.inr _`. -/
private lemma block_step_has_inr_var {K : Type} [Field K] {β r' : ℕ}
    (sz : Fin β → ℕ) (T : Finset (Fin β)) {s : Fin β} (hs : s ∉ T)
    {F : MvPolynomial ((Σ t : Fin β, Fin (sz t)) ⊕ Fin r') K}
    (hF_in : ∃ x ∈ F.vars, (blockSplitEquiv sz T x).isRight) :
    let T' := insert s T
    let R_T' := MvPolynomial (Fin (Fintype.card {p : Σ t : Fin β, Fin (sz t) // p.1 ∉ T'})) K
    let E_T' := FractionRing R_T'
    ∃ j : Fin (Fintype.card ({p : Σ t : Fin β, Fin (sz t) // p.1 ∈ T} ⊕ Fin r')),
      Sum.inr j ∈ (MvPolynomial.rename (blockStepInEquiv sz T hs)
        (toFieldPoly (F := E_T') (algebraMap R_T' E_T') (blockSplitPoly sz T' F))).vars := by
  classical
  let T' := insert s T
  let R_T' := MvPolynomial (Fin (Fintype.card {p : Σ t : Fin β, Fin (sz t) // p.1 ∉ T'})) K
  let E_T' := FractionRing R_T'
  let eIn := blockStepInEquiv (r' := r') sz T hs
  rcases hF_in with ⟨x, hx_v, hx_r⟩
  cases hxT : blockSplitEquiv sz T x with
  | inl _ => simp [hxT] at hx_r
  | inr j =>
    refine ⟨j, ?_⟩
    have hxT' : blockSplitEquiv sz T' x = Sum.inr (eIn.symm (Sum.inr j)) := by
      cases x with
      | inl p =>
        by_cases hp : p.1 ∈ T
        · have hp' : p.1 ∈ T' := Finset.mem_insert_of_mem hp
          have hjj : blockInEquiv sz T (Sum.inl ⟨p, hp⟩) = j := by
            simpa [blockSplitEquiv, hp] using hxT
          have h1 : blockSplitEquiv (r' := r') sz T' (Sum.inl p) =
              Sum.inr (blockInEquiv (r' := r') sz T' (Sum.inl ⟨p, hp'⟩)) := by
            simp [blockSplitEquiv, hp']
          rw [h1, Sum.inr.injEq]
          apply eIn.injective
          rw [Equiv.apply_symm_apply]
          have hne : p.1 ≠ s := fun h => hs (h ▸ hp)
          dsimp only [eIn, blockStepInEquiv, Equiv.coe_fn_mk]
          rw [Equiv.symm_apply_apply]
          simp [hne, hjj]
        · simp [blockSplitEquiv, hp] at hxT
      | inr k =>
        have hjj : blockInEquiv sz T (Sum.inr k) = j := by
          simpa [blockSplitEquiv] using hxT
        have h1 : blockSplitEquiv sz T' (Sum.inr k) = Sum.inr (blockInEquiv sz T' (Sum.inr k)) := by
          simp [blockSplitEquiv]
        rw [h1, Sum.inr.injEq]
        apply eIn.injective
        rw [Equiv.apply_symm_apply]
        dsimp only [eIn, blockStepInEquiv, Equiv.coe_fn_mk]
        rw [Equiv.symm_apply_apply]
        simp [hjj]
    have hvar_T' : eIn.symm (Sum.inr j) ∈
        (toFieldPoly (F := E_T') (algebraMap R_T' E_T') (blockSplitPoly sz T' F)).vars := by
      have hvar_bs : Sum.inr (eIn.symm (Sum.inr j)) ∈ (blockSplitPoly sz T' F).vars := by
        rw [← hxT']
        exact mem_vars_rename_of_injective (blockSplitEquiv sz T').injective hx_v
      obtain ⟨e₀, he₀_s, he₀_j⟩ := exists_mem_support_of_mem_vars hvar_bs
      let α₀ := e₀.comapDomain Sum.inr Sum.inr_injective.injOn
      let β₀ := e₀.comapDomain Sum.inl Sum.inl_injective.injOn
      have hne_c : (toFieldPoly (F := E_T') (algebraMap R_T' E_T') (blockSplitPoly sz T' F)).coeff α₀ ≠ 0 := by
        have hsum : (toFieldPoly (F := E_T') (algebraMap R_T' E_T') (blockSplitPoly sz T' F)).coeff α₀ =
            algebraMap R_T' E_T' (∑ e ∈ (blockSplitPoly sz T' F).support,
              if e.comapDomain Sum.inr Sum.inr_injective.injOn = α₀
              then MvPolynomial.monomial (e.comapDomain Sum.inl Sum.inl_injective.injOn)
                ((blockSplitPoly sz T' F).coeff e)
              else 0) := by
          conv_lhs => rw [(blockSplitPoly sz T' F).as_sum, map_sum, MvPolynomial.coeff_sum]
          rw [map_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [toFieldPoly_monomial, MvPolynomial.coeff_monomial]
          split_ifs <;> simp
        rw [hsum]
        intro h0
        have hinner0 := IsFractionRing.injective R_T' E_T' (h0.trans (map_zero _).symm)
        have hβ₀ := congr_arg (fun q => q.coeff β₀) hinner0
        rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hβ₀
        have hsingle : (∑ e ∈ (blockSplitPoly sz T' F).support,
            (if e.comapDomain Sum.inr Sum.inr_injective.injOn = α₀
              then MvPolynomial.monomial (e.comapDomain Sum.inl Sum.inl_injective.injOn)
                ((blockSplitPoly sz T' F).coeff e)
              else 0).coeff β₀) = (blockSplitPoly sz T' F).coeff e₀ := by
          rw [Finset.sum_eq_single e₀]
          · simp [α₀, β₀, MvPolynomial.coeff_monomial]
          · intro e _ hne
            split_ifs with hr
            · rw [MvPolynomial.coeff_monomial]
              split_ifs with hl
              · exfalso; apply hne; ext y
                cases y with
                | inl i => exact congr_arg (fun d => d i) hl
                | inr k => exact congr_arg (fun d => d k) hr
              · rfl
            · simp
          · intro h; exact absurd he₀_s h
        rw [hsingle] at hβ₀
        exact MvPolynomial.mem_support_iff.mp he₀_s hβ₀
      exact mem_vars_of_mem_support (MvPolynomial.mem_support_iff.mpr hne_c)
        (by simpa [α₀, Finsupp.comapDomain_apply] using he₀_j)
    have hmem := mem_vars_rename_of_injective eIn.injective hvar_T'
    rwa [Equiv.apply_symm_apply] at hmem

/-- **Single-block step embedding (`T' = insert s T`)**: For `s ∉ T`, constructs the ring hom
`Φ : L_{T'}[in(T')] →+* L_T[in(T)]` sending `blockAlgPoly sz T' F` to `blockAlgPoly sz T F` such
that:
1. No irreducible factor of `blockAlgPoly sz T' F` maps to a unit under `Φ`, so
   `polyFactorCount (blockAlgPoly sz T' F) ≤ polyFactorCount (blockAlgPoly sz T F)`.
2. Every coefficient of `Φ q` lies in the range of `ψ = eval₂Hom ιL v_s : L_{T'}[Fin (sz s)] →+* L_T`,
   where `ιL : L_{T'} →+* L_T` lifts the outer-variable inclusion `out(T') ↪ out(T)`. -/
private lemma block_step_embed {K : Type} [Field K] {β r' : ℕ}
    (sz : Fin β → ℕ) (T : Finset (Fin β)) {s : Fin β} (hs : s ∉ T)
    {F : MvPolynomial ((Σ t : Fin β, Fin (sz t)) ⊕ Fin r') K}
    (hF_irred : Irreducible F)
    (hF_in : ∃ x ∈ F.vars, (blockSplitEquiv sz T x).isRight) :
    let T' := insert s T
    let R_T := MvPolynomial (Fin (Fintype.card {p : Σ t : Fin β, Fin (sz t) // p.1 ∉ T})) K
    let E_T := FractionRing R_T
    let L_T := AlgebraicClosure E_T
    let R_T' := MvPolynomial (Fin (Fintype.card {p : Σ t : Fin β, Fin (sz t) // p.1 ∉ T'})) K
    let E_T' := FractionRing R_T'
    let L_T' := AlgebraicClosure E_T'
    let v_s : Fin (sz s) → L_T := fun j =>
      algebraMap E_T L_T (algebraMap R_T E_T (MvPolynomial.X (blockOutEquiv sz T ⟨⟨s, j⟩, hs⟩)))
    ∃ (ιL : L_T' →+* L_T)
      (Φ : MvPolynomial (Fin (Fintype.card ({p : Σ t : Fin β, Fin (sz t) // p.1 ∈ T'} ⊕ Fin r'))) L_T' →+*
           MvPolynomial (Fin (Fintype.card ({p : Σ t : Fin β, Fin (sz t) // p.1 ∈ T} ⊕ Fin r'))) L_T),
      (∀ x : R_T', ιL (algebraMap E_T' L_T' (algebraMap R_T' E_T' x)) =
        algebraMap E_T L_T (algebraMap R_T E_T (MvPolynomial.rename (blockStepIncOut sz T s) x))) ∧
      Φ (blockAlgPoly sz T' F) = blockAlgPoly sz T F ∧
      (∀ q, Irreducible q → q ∣ blockAlgPoly sz T' F → ¬ IsUnit (Φ q)) ∧
      (∀ q α, (Φ q).coeff α ∈ Set.range (MvPolynomial.eval₂Hom ιL v_s)) ∧
      polyFactorCount (blockAlgPoly sz T' F) ≤ polyFactorCount (blockAlgPoly sz T F) := by
  classical
  let T' := insert s T
  let n_out_T := Fintype.card {p : Σ t : Fin β, Fin (sz t) // p.1 ∉ T}
  let n_in_T := Fintype.card ({p : Σ t : Fin β, Fin (sz t) // p.1 ∈ T} ⊕ Fin r')
  let n_out_T' := Fintype.card {p : Σ t : Fin β, Fin (sz t) // p.1 ∉ T'}
  let n_in_T' := Fintype.card ({p : Σ t : Fin β, Fin (sz t) // p.1 ∈ T'} ⊕ Fin r')
  let R_T := MvPolynomial (Fin n_out_T) K
  let E_T := FractionRing R_T
  let L_T := AlgebraicClosure E_T
  let R_T' := MvPolynomial (Fin n_out_T') K
  let E_T' := FractionRing R_T'
  let L_T' := AlgebraicClosure E_T'
  let ιR : R_T' →+* R_T := (MvPolynomial.rename (blockStepIncOut sz T s)).toRingHom
  have hιR_L_inj : Function.Injective ((algebraMap E_T L_T).comp ((algebraMap R_T E_T).comp ιR)) :=
    (algebraMap E_T L_T).injective.comp ((IsFractionRing.injective R_T E_T).comp
      (MvPolynomial.rename_injective _ (blockStepIncOut_injective sz T s)))
  let ιE : E_T' →+* L_T := IsFractionRing.lift hιR_L_inj
  letI : Algebra E_T' L_T := ιE.toAlgebra
  let ιL_alg : L_T' →ₐ[E_T'] L_T := IsAlgClosed.lift
  let ιL : L_T' →+* L_T := ιL_alg.toRingHom
  have hιL_R : ∀ x : R_T', ιL (algebraMap E_T' L_T' (algebraMap R_T' E_T' x)) =
      algebraMap E_T L_T (algebraMap R_T E_T (MvPolynomial.rename (blockStepIncOut sz T s) x)) :=
    fun x => (ιL_alg.commutes (algebraMap R_T' E_T' x)).trans (IsFractionRing.lift_algebraMap hιR_L_inj x)
  let eIn := blockStepInEquiv (r' := r') sz T hs
  let v_s : Fin (sz s) → L_T := fun j =>
    algebraMap E_T L_T (algebraMap R_T E_T (MvPolynomial.X (blockOutEquiv sz T ⟨⟨s, j⟩, hs⟩)))
  let ψ : MvPolynomial (Fin (sz s)) L_T' →+* L_T := MvPolynomial.eval₂Hom ιL v_s
  have hψ_inj : Function.Injective ψ := block_step_eval_inj sz T hs ιL hιL_R
  let Φ : MvPolynomial (Fin n_in_T') L_T' →+* MvPolynomial (Fin n_in_T) L_T :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp ιL)
      (fun j => match eIn j with
        | Sum.inl k => MvPolynomial.C (v_s k)
        | Sum.inr k => MvPolynomial.X k)
  let eSplit : MvPolynomial (Fin n_in_T') L_T' ≃ₐ[L_T']
      MvPolynomial (Fin n_in_T) (MvPolynomial (Fin (sz s)) L_T') :=
    (MvPolynomial.renameEquiv L_T' (eIn.trans (Equiv.sumComm _ _))).trans
      (MvPolynomial.sumAlgEquiv L_T' (Fin n_in_T) (Fin (sz s)))
  have hΦ_factor : ∀ q, Φ q = MvPolynomial.map ψ (eSplit q) := by
    have hcomp : Φ = (MvPolynomial.map ψ).comp eSplit.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [Φ, eSplit, ψ]
      · intro j
        simp only [RingHom.comp_apply, Φ, MvPolynomial.eval₂Hom_X']
        have hren : eSplit.toRingHom (MvPolynomial.X j) =
            (MvPolynomial.sumRingEquiv L_T' (Fin n_in_T) (Fin (sz s)))
              (MvPolynomial.X ((Equiv.sumComm (Fin (sz s)) (Fin n_in_T)) (eIn j))) := by
          change (MvPolynomial.sumAlgEquiv L_T' (Fin n_in_T) (Fin (sz s)))
            (MvPolynomial.rename (eIn.trans (Equiv.sumComm _ _)) (MvPolynomial.X j)) = _
          rw [MvPolynomial.rename_X, Equiv.trans_apply]
          rfl
        rw [hren]
        cases hj : eIn j with
        | inl k =>
          rw [Equiv.sumComm_apply, Sum.swap_inl, MvPolynomial.sumRingEquiv_X_inr, MvPolynomial.map_C]
          simp [ψ]
        | inr k =>
          rw [Equiv.sumComm_apply, Sum.swap_inr, MvPolynomial.sumRingEquiv_X_inl, MvPolynomial.map_X]
    exact fun q => RingHom.congr_fun hcomp q
  have hΦ_F : Φ (blockAlgPoly sz T' F) = blockAlgPoly sz T F := by
    rw [blockAlgPoly, blockAlgPoly, map_toFieldPoly, map_toFieldPoly, blockSplitPoly, blockSplitPoly]
    have hcomp : Φ.comp ((toFieldPoly (F := L_T') ((algebraMap E_T' L_T').comp (algebraMap R_T' E_T'))).comp
        (MvPolynomial.rename (blockSplitEquiv sz T')).toRingHom) =
      (toFieldPoly (F := L_T) ((algebraMap E_T L_T).comp (algebraMap R_T E_T))).comp
        (MvPolynomial.rename (blockSplitEquiv sz T)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.rename_C, toFieldPoly, MvPolynomial.eval₂Hom_C, Φ]
        congr 1
        simpa [MvPolynomial.rename_C] using hιL_R (MvPolynomial.C c)
      · rintro (⟨t, k⟩ | j)
        · by_cases ht : t ∈ T
          · have ht' : t ∈ T' := Finset.mem_insert_of_mem ht
            have hne : t ≠ s := fun h => hs (h ▸ ht)
            simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              MvPolynomial.rename_X, blockSplitEquiv, ht, ht', ↓reduceDIte,
              Equiv.coe_fn_mk, toFieldPoly, MvPolynomial.eval₂Hom_X', Φ]
            have heIn_val : eIn (blockInEquiv sz T' (Sum.inl ⟨⟨t, k⟩, ht'⟩)) =
                Sum.inr (blockInEquiv sz T (Sum.inl ⟨⟨t, k⟩, ht⟩)) := by
              dsimp only [eIn, blockStepInEquiv, Equiv.coe_fn_mk]
              rw [Equiv.symm_apply_apply]
              simp [hne]
            rw [heIn_val]
          · by_cases hts : t = s
            · subst hts
              have ht' : t ∈ T' := Finset.mem_insert_self t T
              simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                MvPolynomial.rename_X, blockSplitEquiv, ht, ht', ↓reduceDIte,
                Equiv.coe_fn_mk, toFieldPoly, MvPolynomial.eval₂Hom_X', Φ]
              have heIn_val : eIn (blockInEquiv sz T' (Sum.inl ⟨⟨t, k⟩, ht'⟩)) = Sum.inl k := by
                dsimp only [eIn, blockStepInEquiv, Equiv.coe_fn_mk]
                rw [Equiv.symm_apply_apply]
                simp
              rw [heIn_val]
            · have ht' : t ∉ T' := fun h => by
                rcases Finset.mem_insert.mp h with rfl | hT
                · exact hts rfl
                · exact ht hT
              simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                MvPolynomial.rename_X, blockSplitEquiv, ht, ht', ↓reduceDIte,
                Equiv.coe_fn_mk, toFieldPoly, MvPolynomial.eval₂Hom_X', Φ, MvPolynomial.eval₂Hom_C]
              congr 1
              have hinc_eq : blockStepIncOut sz T s (blockOutEquiv sz T' ⟨⟨t, k⟩, ht'⟩) =
                  blockOutEquiv sz T ⟨⟨t, k⟩, ht⟩ := by
                dsimp only [blockStepIncOut]
                apply congr_arg (blockOutEquiv sz T)
                apply Subtype.ext
                have hval : ((blockOutEquiv sz T').symm (blockOutEquiv sz T' ⟨⟨t, k⟩, ht'⟩)).1 = ⟨t, k⟩ :=
                  congr_arg Subtype.val ((blockOutEquiv sz T').symm_apply_apply ⟨⟨t, k⟩, ht'⟩)
                exact hval
              have h1 := hιL_R (MvPolynomial.X (blockOutEquiv sz T' ⟨⟨t, k⟩, ht'⟩))
              rw [MvPolynomial.rename_X, hinc_eq] at h1
              exact h1
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.rename_X, blockSplitEquiv, Equiv.coe_fn_mk, toFieldPoly,
            MvPolynomial.eval₂Hom_X', Φ]
          have heIn_val : eIn (blockInEquiv sz T' (Sum.inr j)) =
              Sum.inr (blockInEquiv sz T (Sum.inr j)) := by
            dsimp only [eIn, blockStepInEquiv, Equiv.coe_fn_mk]
            rw [Equiv.symm_apply_apply]
          rw [heIn_val]
    exact RingHom.congr_fun hcomp F
  have hΦ_nu : ∀ q, Irreducible q → q ∣ blockAlgPoly sz T' F → ¬ IsUnit (Φ q) := by
    intro q hq_irred hq_dvd hu
    rcases mvPoly_isUnit_iff_eq_C.mp hu with ⟨c, _, hc⟩
    let G : MvPolynomial (Fin (sz s)) L_T' := (eSplit q).coeff 0
    have heSplit_C : eSplit q = MvPolynomial.C G := by
      apply MvPolynomial.ext; intro α
      by_cases hα : α = 0
      · subst hα; simp [G]
      · rw [MvPolynomial.coeff_C, ite_eq_right_iff.mpr (fun h => absurd h.symm hα)]
        apply hψ_inj
        rw [map_zero, ← MvPolynomial.coeff_map, ← hΦ_factor q, hc, MvPolynomial.coeff_C,
          ite_eq_right_iff.mpr (fun h => absurd h.symm hα)]
    have hq_ren : MvPolynomial.rename eIn q = MvPolynomial.rename Sum.inl G := by
      have h1 : ∀ g : MvPolynomial (Fin (sz s)) L_T',
          MvPolynomial.rename eIn (eSplit.symm (MvPolynomial.C g)) = MvPolynomial.rename Sum.inl g := by
        intro g
        induction g using MvPolynomial.induction_on with
        | C a => simp [eSplit]
        | add a b ha hb => simp [map_add, ha, hb]
        | mul_X a k ha =>
          simp only [map_mul, ha, MvPolynomial.rename_X, MvPolynomial.C_mul]
          congr 1
          have : eSplit.symm (MvPolynomial.C (MvPolynomial.X k)) = MvPolynomial.X (eIn.symm (Sum.inl k)) := by
            apply eSplit.injective
            rw [eSplit.apply_symm_apply]
            simp [eSplit]
          rw [this, MvPolynomial.rename_X, Equiv.apply_symm_apply]
      calc MvPolynomial.rename eIn q
          = MvPolynomial.rename eIn (eSplit.symm (eSplit q)) := by rw [eSplit.symm_apply_apply]
        _ = MvPolynomial.rename eIn (eSplit.symm (MvPolynomial.C G)) := by rw [heSplit_C]
        _ = MvPolynomial.rename Sum.inl G := h1 G
    let F_E : MvPolynomial (Fin (sz s) ⊕ Fin n_in_T) E_T' :=
      MvPolynomial.rename eIn (toFieldPoly (F := E_T') (algebraMap R_T' E_T') (blockSplitPoly sz T' F))
    have hFE_map : MvPolynomial.map (algebraMap E_T' L_T') F_E =
        MvPolynomial.rename eIn (blockAlgPoly sz T' F) := by
      dsimp only [F_E, blockAlgPoly]
      rw [MvPolynomial.map_rename]
    have hFE_ne : F_E ≠ 0 := by
      intro h0
      have h1 : MvPolynomial.rename eIn (blockAlgPoly sz T' F) = 0 := by
        rw [← hFE_map, h0, map_zero]
      have h2 := MvPolynomial.rename_injective eIn eIn.injective (h1.trans (map_zero _).symm)
      exact (blockAlgPoly_bounds sz T' (by
        rcases hF_in with ⟨x, hx, hr⟩
        exact ⟨x, hx, isRight_blockSplitEquiv_mono sz (Finset.subset_insert s T) hr⟩)).2.2.1 h2
    have hFE_no : ∀ g : MvPolynomial (Fin (sz s)) E_T', MvPolynomial.rename Sum.inl g ∣ F_E → IsUnit g := by
      intro g hg_dvd
      by_contra hgnu
      rcases hg_dvd with ⟨Q, hQ⟩
      have hg0 : g ≠ 0 := by
        intro h0; rw [h0, map_zero, zero_mul] at hQ; exact hFE_ne hQ
      have hg_deg : 0 < (MvPolynomial.rename (Sum.inl : Fin (sz s) → Fin (sz s) ⊕ Fin n_in_T) g).totalDegree := by
        have h1 : 1 ≤ g.totalDegree := one_le_totalDegree_of_not_isUnit hg0 hgnu
        have h2 := totalDegree_rename_eq_of_injective
          (f := (Sum.inl : Fin (sz s) → Fin (sz s) ⊕ Fin n_in_T)) Sum.inl_injective g
        omega
      have hQ_deg : 0 < Q.totalDegree := by
        by_contra hQ0
        have hQd : Q.totalDegree = 0 := by omega
        have hQC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hQd
        rcases block_step_has_inr_var sz T hs hF_in with ⟨j, hj⟩
        have hsub : F_E.vars ⊆ (MvPolynomial.rename Sum.inl g).vars := by
          rw [hQ, hQC]
          intro v hv
          rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hv) with h | h
          · exact h
          · simp [MvPolynomial.vars_C] at h
        have hj' := MvPolynomial.vars_rename Sum.inl g (hsub hj)
        rcases Finset.mem_image.mp hj' with ⟨_, _, h⟩
        cases h
      have hmul' : toFieldPoly (F := E_T') (algebraMap R_T' E_T') (blockSplitPoly sz T' F) =
          MvPolynomial.rename eIn.symm (MvPolynomial.rename Sum.inl g) * MvPolynomial.rename eIn.symm Q := by
        have h1 := congr_arg (MvPolynomial.rename eIn.symm) hQ
        rw [map_mul] at h1
        have h2 : MvPolynomial.rename eIn.symm F_E =
            toFieldPoly (F := E_T') (algebraMap R_T' E_T') (blockSplitPoly sz T' F) := by
          simp [F_E, MvPolynomial.rename_rename]
        exact h2.symm.trans h1
      exact not_reducible_over_frac_of_irreducible sz T' hF_irred hmul'
        (by rw [totalDegree_rename_eq_of_injective eIn.symm.injective (MvPolynomial.rename Sum.inl g)]; exact hg_deg)
        (by rw [totalDegree_rename_eq_of_injective eIn.symm.injective Q]; exact hQ_deg)
    have hG_dvd : MvPolynomial.rename Sum.inl G ∣ MvPolynomial.map (algebraMap E_T' L_T') F_E := by
      rw [← hq_ren, hFE_map]
      exact map_dvd (MvPolynomial.rename eIn) hq_dvd
    have hG_unit : IsUnit G := no_out_factor_over_algClos hFE_ne hFE_no G hG_dvd
    have hq_unit : IsUnit q := by
      have h1 : IsUnit (MvPolynomial.rename eIn q) := hq_ren ▸ hG_unit.map (MvPolynomial.rename Sum.inl)
      have h2 := h1.map (MvPolynomial.rename eIn.symm)
      simpa [MvPolynomial.rename_rename] using h2
    exact hq_irred.not_isUnit hq_unit
  have hfc_le : polyFactorCount (blockAlgPoly sz T' F) ≤ polyFactorCount (blockAlgPoly sz T F) := by
    have hT'_ne : blockAlgPoly sz T' F ≠ 0 :=
      (blockAlgPoly_bounds sz T' (by
        rcases hF_in with ⟨x, hx, hr⟩
        exact ⟨x, hx, isRight_blockSplitEquiv_mono sz (Finset.subset_insert s T) hr⟩)).2.2.1
    have hT_ne : blockAlgPoly sz T F ≠ 0 := (blockAlgPoly_bounds sz T hF_in).2.2.1
    obtain ⟨f, hf_p, hf_a⟩ := UniqueFactorizationMonoid.exists_prime_factors (blockAlgPoly sz T' F) hT'_ne
    rw [polyFactorCount_eq_card hT'_ne f (fun x hx => (hf_p x hx).irreducible) hf_a]
    have hmap_assoc : Associated (f.map Φ).prod (blockAlgPoly sz T F) := by
      rw [← hΦ_F, ← map_multiset_prod]
      exact hf_a.map Φ
    have hmap_ne : ∀ r ∈ f.map Φ, r ≠ 0 := by
      intro r hr h0
      rw [h0] at hr
      have hprod0 : (f.map Φ).prod = 0 := Multiset.prod_eq_zero hr
      rw [hprod0] at hmap_assoc
      rcases hmap_assoc with ⟨u, hu⟩
      simp at hu
      exact hT_ne hu.symm
    rw [← polyFactorCount_eq_of_associated hmap_assoc, polyFactorCount_prod _ hmap_ne, Multiset.map_map]
    have hge1 : ∀ q ∈ f, 1 ≤ (polyFactorCount ∘ Φ) q := fun q hq =>
      one_le_polyFactorCount_of_not_isUnit
        (hmap_ne (Φ q) (Multiset.mem_map_of_mem Φ hq))
        (hΦ_nu q (hf_p q hq).irreducible ((Multiset.dvd_prod hq).trans hf_a.dvd))
    calc f.card = (f.map (fun _ => 1)).sum := by simp
      _ ≤ (f.map (polyFactorCount ∘ Φ)).sum := by
        clear hf_p hf_a hmap_assoc hmap_ne
        induction f using Multiset.induction_on with
        | empty => simp
        | cons a t ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons]
          have h1 := hge1 a (Multiset.mem_cons_self a t)
          have h2 := ih (fun x hx => hge1 x (Multiset.mem_cons_of_mem hx))
          omega
  refine ⟨ιL, Φ, hιL_R, hΦ_F, hΦ_nu, ?_, hfc_le⟩
  intro q α
  refine ⟨(eSplit q).coeff α, ?_⟩
  rw [hΦ_factor q, MvPolynomial.coeff_map]

/-- Identify `(Σ r : Fin m, Fin (sz (eOut r).1))` with `Fin n_out(T)`. -/
private noncomputable def blockOutSigmaEquiv {β : ℕ} (sz : Fin β → ℕ) (T : Finset (Fin β)) :
    (Σ r : Fin (Fintype.card {s : Fin β // s ∉ T}),
      Fin (sz (((Fintype.equivFin {s : Fin β // s ∉ T}).symm r).1))) ≃
      Fin (Fintype.card {p : Σ t : Fin β, Fin (sz t) // p.1 ∉ T}) :=
  let eOut := (Fintype.equivFin {s : Fin β // s ∉ T}).symm
  { toFun := fun ⟨r, j⟩ => blockOutEquiv sz T ⟨⟨(eOut r).1, j⟩, (eOut r).2⟩
    invFun := fun i =>
      let p := (blockOutEquiv sz T).symm i
      ⟨eOut.symm ⟨p.1.1, p.2⟩,
        Fin.cast (congr_arg sz (congr_arg Subtype.val (eOut.apply_symm_apply ⟨p.1.1, p.2⟩)).symm) p.1.2⟩
    left_inv := by
      rintro ⟨r, j⟩
      dsimp only
      rw [Equiv.symm_apply_apply]
      have hr : eOut.symm ⟨(eOut r).1, (eOut r).2⟩ = r := eOut.symm_apply_apply r
      refine Sigma.ext hr ?_
      apply (Fin.heq_ext_iff (congr_arg (fun r => sz (eOut r).1) hr)).mpr
      simp
    right_inv := by
      intro i
      dsimp only
      have hsub : (⟨⟨(eOut (eOut.symm ⟨((blockOutEquiv sz T).symm i).1.1, ((blockOutEquiv sz T).symm i).2⟩)).1,
          Fin.cast (congr_arg sz (congr_arg Subtype.val
            (eOut.apply_symm_apply ⟨((blockOutEquiv sz T).symm i).1.1, ((blockOutEquiv sz T).symm i).2⟩)).symm)
            ((blockOutEquiv sz T).symm i).1.2⟩,
          (eOut (eOut.symm ⟨((blockOutEquiv sz T).symm i).1.1, ((blockOutEquiv sz T).symm i).2⟩)).2⟩ :
          {p : Σ t : Fin β, Fin (sz t) // p.1 ∉ T}) = (blockOutEquiv sz T).symm i := by
        apply Subtype.ext
        have h1 : (eOut (eOut.symm ⟨((blockOutEquiv sz T).symm i).1.1, ((blockOutEquiv sz T).symm i).2⟩)).1 =
            ((blockOutEquiv sz T).symm i).1.1 := by simp
        refine Sigma.ext h1 ?_
        apply (Fin.heq_ext_iff (congr_arg sz h1)).mpr
        simp
      rw [hsub, Equiv.apply_symm_apply] }

/-- Helper for `exists_drop_of_gt_one`: for a single outer block `r`, if `insert s T` does not
decrease `polyFactorCount`, then every coefficient of a `degLex`-monic irreducible factor `G_mon`
maps under `eL.symm` into `Subfield.closure (algF_r ∪ X_r)`. -/
private lemma block_drop_mem_subfield {K : Type} [Field K] {β r' : ℕ}
    (sz : Fin β → ℕ) (T : Finset (Fin β))
    {F : MvPolynomial ((Σ t : Fin β, Fin (sz t)) ⊕ Fin r') K}
    (hF_irred : Irreducible F)
    (hF_in : ∃ x ∈ F.vars, (blockSplitEquiv sz T x).isRight)
    (r : Fin (Fintype.card {s : Fin β // s ∉ T}))
    (hno_r : polyFactorCount (blockAlgPoly sz T F) ≤
      polyFactorCount (blockAlgPoly sz (insert ((Fintype.equivFin {s : Fin β // s ∉ T}).symm r).1 T) F))
    {G_mon : MvPolynomial (Fin (Fintype.card ({p : Σ t : Fin β, Fin (sz t) // p.1 ∈ T} ⊕ Fin r')))
      (AlgebraicClosure (FractionRing
        (MvPolynomial (Fin (Fintype.card {p : Σ t : Fin β, Fin (sz t) // p.1 ∉ T})) K)))}
    (hGmon_irred : Irreducible G_mon)
    (hGmon_dvd : G_mon ∣ blockAlgPoly sz T F)
    (hGmon_lc : MonomialOrder.degLex.leadingCoeff G_mon = 1)
    (eL : AlgebraicClosure (FractionRing (MvPolynomial
        (Σ r : Fin (Fintype.card {s : Fin β // s ∉ T}),
          Fin (sz (((Fintype.equivFin {s : Fin β // s ∉ T}).symm r).1))) K)) ≃+*
      AlgebraicClosure (FractionRing
        (MvPolynomial (Fin (Fintype.card {p : Σ t : Fin β, Fin (sz t) // p.1 ∉ T})) K)))
    (heL_R : ∀ x : MvPolynomial
        (Σ r : Fin (Fintype.card {s : Fin β // s ∉ T}),
          Fin (sz (((Fintype.equivFin {s : Fin β // s ∉ T}).symm r).1))) K,
      eL (algebraMap (FractionRing (MvPolynomial
          (Σ r : Fin (Fintype.card {s : Fin β // s ∉ T}),
            Fin (sz (((Fintype.equivFin {s : Fin β // s ∉ T}).symm r).1))) K)) _
        (algebraMap _ _ x)) =
      algebraMap (FractionRing (MvPolynomial (Fin (Fintype.card {p : Σ t : Fin β, Fin (sz t) // p.1 ∉ T})) K)) _
        (algebraMap _ _ (MvPolynomial.rename (blockOutSigmaEquiv sz T) x)))
    (α : Fin (Fintype.card ({p : Σ t : Fin β, Fin (sz t) // p.1 ∈ T} ⊕ Fin r')) →₀ ℕ) :
    let eOut := (Fintype.equivFin {s : Fin β // s ∉ T}).symm
    let m := Fintype.card {s : Fin β // s ∉ T}
    let szOut : Fin m → ℕ := fun i => sz (eOut i).1
    let R_sig := MvPolynomial (Σ i : Fin m, Fin (szOut i)) K
    let K_sig := FractionRing R_sig
    let L_sig := AlgebraicClosure K_sig
    let F_r : IntermediateField K L_sig :=
      IntermediateField.adjoin K
        { x : L_sig | ∃ (r' : Fin m) (j : Fin (szOut r')), r' ≠ r ∧
          x = algebraMap K_sig L_sig (algebraMap R_sig K_sig (MvPolynomial.X ⟨r', j⟩)) }
    let algF_r : Set L_sig := { x : L_sig | IsIntegral F_r x }
    let X_r : Set L_sig :=
      { x : L_sig | ∃ j : Fin (szOut r), x = algebraMap K_sig L_sig (algebraMap R_sig K_sig (MvPolynomial.X ⟨r, j⟩)) }
    eL.symm (G_mon.coeff α) ∈ Subfield.closure (algF_r ∪ X_r) := by
  classical
  let eOut := (Fintype.equivFin {s : Fin β // s ∉ T}).symm
  let m := Fintype.card {s : Fin β // s ∉ T}
  let szOut : Fin m → ℕ := fun i => sz (eOut i).1
  let R_sig := MvPolynomial (Σ i : Fin m, Fin (szOut i)) K
  let K_sig := FractionRing R_sig
  let L_sig := AlgebraicClosure K_sig
  let R_T := MvPolynomial (Fin (Fintype.card {p : Σ t : Fin β, Fin (sz t) // p.1 ∉ T})) K
  let E_T := FractionRing R_T
  let L_T := AlgebraicClosure E_T
  let s := (eOut r).1
  have hs : s ∉ T := (eOut r).2
  let T' := insert s T
  let F_alg := blockAlgPoly sz T F
  have hF_alg_ne : F_alg ≠ 0 := (blockAlgPoly_bounds sz T hF_in).2.2.1
  have hGmon_prime : Prime G_mon := UniqueFactorizationMonoid.irreducible_iff_prime.mp hGmon_irred
  obtain ⟨ιL, Φ, hιL_R, hΦ_F, hΦ_nu, hΦ_coeff, hfc_le⟩ := block_step_embed sz T hs hF_irred hF_in
  have hfc_eq : polyFactorCount (blockAlgPoly sz T' F) = polyFactorCount F_alg :=
    le_antisymm hfc_le hno_r
  have hT'_ne : blockAlgPoly sz T' F ≠ 0 :=
    (blockAlgPoly_bounds sz T' (by
      rcases hF_in with ⟨x, hx, hr⟩
      exact ⟨x, hx, isRight_blockSplitEquiv_mono sz (Finset.subset_insert s T) hr⟩)).2.2.1
  obtain ⟨f', hf'_p, hf'_a⟩ := UniqueFactorizationMonoid.exists_prime_factors (blockAlgPoly sz T' F) hT'_ne
  have hmap_assoc : Associated (f'.map Φ).prod F_alg := by
    dsimp only [F_alg]
    rw [← hΦ_F, ← map_multiset_prod]
    exact hf'_a.map Φ
  have hmap_ne : ∀ z ∈ f'.map Φ, z ≠ 0 := by
    intro z hz h0
    rw [h0] at hz
    have hprod0 : (f'.map Φ).prod = 0 := Multiset.prod_eq_zero hz
    rw [hprod0] at hmap_assoc
    rcases hmap_assoc with ⟨u, hu⟩
    simp at hu
    exact hF_alg_ne hu.symm
  have hsum_eq : (f'.map (polyFactorCount ∘ Φ)).sum = f'.card := by
    rw [← Multiset.map_map, ← polyFactorCount_prod _ hmap_ne,
      polyFactorCount_eq_of_associated hmap_assoc, ← hfc_eq,
      polyFactorCount_eq_card hT'_ne f' (fun x hx => (hf'_p x hx).irreducible) hf'_a]
  have hge1 : ∀ q ∈ f', 1 ≤ (polyFactorCount ∘ Φ) q := fun q hq =>
    one_le_polyFactorCount_of_not_isUnit
      (hmap_ne (Φ q) (Multiset.mem_map_of_mem Φ hq))
      (hΦ_nu q (hf'_p q hq).irreducible ((Multiset.dvd_prod hq).trans hf'_a.dvd))
  have hall_eq1 : ∀ q ∈ f', polyFactorCount (Φ q) = 1 := by
    intro q hq
    have hsum_ge : ∀ (t : Multiset _), (∀ x ∈ t, 1 ≤ (polyFactorCount ∘ Φ) x) →
        t.card ≤ (t.map (polyFactorCount ∘ Φ)).sum := by
      intro t ht
      induction t using Multiset.induction_on with
      | empty => simp
      | cons a t' ih =>
        simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
        have h1 := ht a (Multiset.mem_cons_self a t')
        have h2 := ih (fun x hx => ht x (Multiset.mem_cons_of_mem hx))
        omega
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at hsum_eq
    have h1 := hge1 q (Multiset.mem_cons_self q t)
    have h2 := hsum_ge t (fun x hx => hge1 x (Multiset.mem_cons_of_mem hx))
    dsimp only [Function.comp_apply] at h1 hsum_eq ⊢
    omega
  have hG_dvd_prod : G_mon ∣ (f'.map Φ).prod := hGmon_dvd.trans hmap_assoc.symm.dvd
  have hex_dvd : ∀ s : Multiset (MvPolynomial (Fin (Fintype.card ({p : Σ t : Fin β, Fin (sz t) // p.1 ∈ T} ⊕ Fin r'))) L_T),
      G_mon ∣ s.prod → ∃ z ∈ s, G_mon ∣ z := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro h; exact absurd (isUnit_of_dvd_one h) hGmon_irred.not_isUnit
    | cons a t ih =>
      intro h
      rw [Multiset.prod_cons] at h
      rcases hGmon_prime.dvd_or_dvd h with ha | ht
      · exact ⟨a, Multiset.mem_cons_self a t, ha⟩
      · rcases ih ht with ⟨z, hz, hdz⟩
        exact ⟨z, Multiset.mem_cons_of_mem hz, hdz⟩
  obtain ⟨z, hz_mem, hG_dvd_z⟩ := hex_dvd (f'.map Φ) hG_dvd_prod
  rcases Multiset.mem_map.mp hz_mem with ⟨q, hq_mem, rfl⟩
  have hΦq_irred : Irreducible (Φ q) :=
    (polyFactorCount_eq_one_iff (hmap_ne (Φ q) (Multiset.mem_map_of_mem Φ hq_mem))).mp
      (hall_eq1 q hq_mem)
  have hG_assoc_Φq : Associated G_mon (Φ q) := by
    rcases hG_dvd_z with ⟨w, hw⟩
    rcases hΦq_irred.isUnit_or_isUnit hw with hu | hw_u
    · exact absurd hu hGmon_irred.not_isUnit
    · exact ⟨hw_u.unit, hw.symm⟩
  rcases hG_assoc_Φq with ⟨u_poly, hu_eq⟩
  rcases mvPoly_isUnit_iff_eq_C.mp u_poly.isUnit with ⟨u, hu0, hu_C⟩
  have hΦq_eq : Φ q = MvPolynomial.C u * G_mon := by
    rw [← hu_eq, hu_C, mul_comm]
  have hu_eq_lc : u = MonomialOrder.degLex.leadingCoeff (Φ q) := by
    have hdeg : MonomialOrder.degLex.degree (Φ q) = MonomialOrder.degLex.degree G_mon := by
      rw [hΦq_eq, MonomialOrder.degree_mul (by simp [hu0]) hGmon_prime.ne_zero,
        MonomialOrder.degree_C, zero_add]
    rw [MonomialOrder.leadingCoeff, hdeg, hΦq_eq, MvPolynomial.coeff_C_mul]
    change u = u * MonomialOrder.degLex.leadingCoeff G_mon
    rw [hGmon_lc, mul_one]
  have hcoeff_eq : G_mon.coeff α = u⁻¹ * (Φ q).coeff α := by
    have h1 := congr_arg (fun p => p.coeff α) hΦq_eq
    rw [MvPolynomial.coeff_C_mul] at h1
    rw [h1, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
  let F_r : IntermediateField K L_sig :=
    IntermediateField.adjoin K
      { x : L_sig | ∃ (r' : Fin m) (j : Fin (szOut r')), r' ≠ r ∧
        x = algebraMap K_sig L_sig (algebraMap R_sig K_sig (MvPolynomial.X ⟨r', j⟩)) }
  let algF_r : Set L_sig := { x : L_sig | IsIntegral F_r x }
  let X_r : Set L_sig :=
    { x : L_sig | ∃ j : Fin (szOut r), x = algebraMap K_sig L_sig (algebraMap R_sig K_sig (MvPolynomial.X ⟨r, j⟩)) }
  let S_cl : Subfield L_sig := Subfield.closure (algF_r ∪ X_r)
  have hrange_sub : ∀ z ∈ Set.range (MvPolynomial.eval₂Hom ιL (fun j : Fin (sz s) =>
      algebraMap E_T L_T (algebraMap R_T E_T (MvPolynomial.X (blockOutEquiv sz T ⟨⟨s, j⟩, hs⟩))))),
      eL.symm z ∈ S_cl := by
    rintro _ ⟨P, rfl⟩
    induction P using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.eval₂Hom_C]
      apply Subfield.subset_closure
      left
      change IsIntegral F_r (eL.symm (ιL a))
      let R_T' := MvPolynomial (Fin (Fintype.card {p : Σ t : Fin β, Fin (sz t) // p.1 ∉ T'})) K
      let E_T' := FractionRing R_T'
      have hE_in_Fr : ∀ y : E_T', eL.symm (ιL (algebraMap E_T' (AlgebraicClosure E_T') y)) ∈ F_r := by
        have hR_in_Fr : ∀ x : R_T',
            eL.symm (ιL (algebraMap E_T' (AlgebraicClosure E_T') (algebraMap R_T' E_T' x))) ∈ F_r := by
          intro x
          rw [hιL_R x]
          induction x using MvPolynomial.induction_on with
          | C c =>
            rw [MvPolynomial.rename_C]
            have hc_eq : algebraMap E_T L_T (algebraMap R_T E_T (MvPolynomial.C c)) =
                eL (algebraMap K L_sig c) := by
              have h1 : MvPolynomial.rename (blockOutSigmaEquiv sz T) (MvPolynomial.C c) =
                  (MvPolynomial.C c : R_T) := MvPolynomial.rename_C _ c
              rw [← h1, ← heL_R]
              rfl
            rw [hc_eq, RingEquiv.symm_apply_apply]
            exact F_r.algebraMap_mem c
          | add x₁ x₂ h₁ h₂ =>
            simp only [map_add] at h₁ h₂ ⊢
            exact F_r.add_mem h₁ h₂
          | mul_X x₁ i h₁ =>
            simp only [map_mul, MvPolynomial.rename_X] at h₁ ⊢
            refine F_r.mul_mem h₁ ?_
            let p := ((blockOutEquiv sz T').symm i).1
            have hp_nT' : p.1 ∉ T' := ((blockOutEquiv sz T').symm i).2
            have hp_nT : p.1 ∉ T := fun h => hp_nT' (Finset.mem_insert_of_mem h)
            have hp_nes : p.1 ≠ s := fun h => hp_nT' (h ▸ Finset.mem_insert_self s T)
            let r' : Fin m := eOut.symm ⟨p.1, hp_nT⟩
            have hr'_ne : r' ≠ r := by
              intro h
              have h1 : (eOut r').1 = (eOut r).1 := congr_arg (fun z => (eOut z).1) h
              simp only [r', Equiv.apply_symm_apply] at h1
              exact hp_nes h1
            let j' : Fin (szOut r') :=
              Fin.cast (congr_arg sz (congr_arg Subtype.val (eOut.apply_symm_apply ⟨p.1, hp_nT⟩)).symm) p.2
            have hX_eq : algebraMap E_T L_T (algebraMap R_T E_T
                (MvPolynomial.X (blockStepIncOut sz T s i))) =
                eL (algebraMap K_sig L_sig (algebraMap R_sig K_sig (MvPolynomial.X ⟨r', j'⟩))) := by
              rw [heL_R, MvPolynomial.rename_X]
              apply congr_arg (algebraMap E_T L_T)
              apply congr_arg (algebraMap R_T E_T)
              apply congr_arg MvPolynomial.X
              dsimp only [blockStepIncOut, blockOutSigmaEquiv, Equiv.coe_fn_mk]
              apply congr_arg (blockOutEquiv sz T)
              apply Subtype.ext
              have h1 : (eOut r').1 = p.1 := by simp [r']
              refine Sigma.ext h1.symm ?_
              apply (Fin.heq_ext_iff (congr_arg sz h1.symm)).mpr
              simp [j']
              rfl
            rw [hX_eq, RingEquiv.symm_apply_apply]
            exact IntermediateField.subset_adjoin K _ ⟨r', j', hr'_ne, rfl⟩
        intro y
        obtain ⟨⟨n, d⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R_T') y
        have hmk : IsLocalization.mk' E_T' n d = algebraMap R_T' E_T' n * (algebraMap R_T' E_T' (d : R_T'))⁻¹ := by
          rw [IsLocalization.mk'_eq_mul_mk'_one]
          congr 1
          have hd0 : algebraMap R_T' E_T' (d : R_T') ≠ 0 := by
            intro h0
            exact nonZeroDivisors.ne_zero d.2 (IsFractionRing.injective R_T' E_T' (h0.trans (map_zero _).symm))
          apply mul_left_cancel₀ hd0
          rw [mul_inv_cancel₀ hd0, mul_comm, IsLocalization.mk'_spec, map_one]
        dsimp only
        rw [hmk, map_mul, map_inv₀, map_mul, map_inv₀, map_mul, map_inv₀]
        exact F_r.mul_mem (hR_in_Fr n) (F_r.inv_mem (hR_in_Fr d))
      obtain ⟨p, hp_monic, hp_eval⟩ := Algebra.IsIntegral.isIntegral (R := E_T') a
      let toFr : E_T' →+* F_r :=
        RingHom.codRestrict ((eL.symm.toRingHom.comp ιL).comp (algebraMap E_T' (AlgebraicClosure E_T')))
          F_r.toSubring hE_in_Fr
      refine ⟨p.map toFr, hp_monic.map toFr, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp_Fr : (algebraMap F_r L_sig).comp toFr =
          (eL.symm.toRingHom.comp ιL).comp (algebraMap E_T' (AlgebraicClosure E_T')) := by
        ext x; rfl
      rw [hcomp_Fr]
      change Polynomial.eval₂ ((eL.symm.toRingHom.comp ιL).comp (algebraMap E_T' (AlgebraicClosure E_T')))
        ((eL.symm.toRingHom.comp ιL) a) p = 0
      rw [← Polynomial.hom_eval₂ p (algebraMap E_T' (AlgebraicClosure E_T'))
        (eL.symm.toRingHom.comp ιL) a]
      change eL.symm (ιL (Polynomial.eval₂ (algebraMap E_T' (AlgebraicClosure E_T')) a p)) = 0
      rw [hp_eval, map_zero, map_zero]
    | add P₁ P₂ h₁ h₂ =>
      simp only [map_add] at h₁ h₂ ⊢
      exact S_cl.add_mem h₁ h₂
    | mul_X P₁ j h₁ =>
      simp only [map_mul, MvPolynomial.eval₂Hom_X'] at h₁ ⊢
      refine S_cl.mul_mem h₁ ?_
      apply Subfield.subset_closure
      right
      refine ⟨j, ?_⟩
      have hX_eq : algebraMap E_T L_T (algebraMap R_T E_T
          (MvPolynomial.X (blockOutEquiv sz T ⟨⟨s, j⟩, hs⟩))) =
          eL (algebraMap K_sig L_sig (algebraMap R_sig K_sig (MvPolynomial.X ⟨r, j⟩))) := by
        rw [heL_R, MvPolynomial.rename_X]
        rfl
      rw [hX_eq, RingEquiv.symm_apply_apply]
  have hu_mem : eL.symm u ∈ S_cl := by
    rw [hu_eq_lc, MonomialOrder.leadingCoeff]
    exact hrange_sub _ (hΦ_coeff q (MonomialOrder.degLex.degree (Φ q)))
  have hα_mem : eL.symm ((Φ q).coeff α) ∈ S_cl :=
    hrange_sub _ (hΦ_coeff q α)
  rw [hcoeff_eq, map_mul, map_inv₀]
  exact S_cl.mul_mem (S_cl.inv_mem hu_mem) hα_mem

/-- **Strict factor-count drop**: If `blockAlgPoly sz T F` has `> 1` irreducible factors and
`T ≠ Finset.univ`, then some `s ∉ T` strictly decreases `polyFactorCount`. -/
private lemma exists_drop_of_gt_one {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {β r' : ℕ} (sz : Fin β → ℕ) (T : Finset (Fin β))
    (hT_ne : T ≠ Finset.univ)
    {F : MvPolynomial ((Σ t : Fin β, Fin (sz t)) ⊕ Fin r') K}
    (hF_irred : Irreducible F)
    (hF_in : ∃ x ∈ F.vars, (blockSplitEquiv sz T x).isRight)
    (hgt : 1 < polyFactorCount (blockAlgPoly sz T F)) :
    ∃ s ∉ T, polyFactorCount (blockAlgPoly sz (insert s T) F) <
      polyFactorCount (blockAlgPoly sz T F) := by
  classical
  by_contra hno
  push_neg at hno
  let n_out := Fintype.card {p : Σ t : Fin β, Fin (sz t) // p.1 ∉ T}
  let n_in := Fintype.card ({p : Σ t : Fin β, Fin (sz t) // p.1 ∈ T} ⊕ Fin r')
  let R_T := MvPolynomial (Fin n_out) K
  let E_T := FractionRing R_T
  let L_T := AlgebraicClosure E_T
  let F_alg := blockAlgPoly sz T F
  have hF_alg_ne : F_alg ≠ 0 := (blockAlgPoly_bounds sz T hF_in).2.2.1
  obtain ⟨fT, hfT_p, hfT_a⟩ := UniqueFactorizationMonoid.exists_prime_factors F_alg hF_alg_ne
  have hfT_card : 1 < fT.card := by
    rw [← polyFactorCount_eq_card hF_alg_ne fT (fun x hx => (hfT_p x hx).irreducible) hfT_a]
    exact hgt
  obtain ⟨G, hG_mem⟩ : ∃ G, G ∈ fT := Multiset.card_pos_iff_exists_mem.mp (by omega)
  have hG_prime : Prime G := hfT_p G hG_mem
  have hG_irred : Irreducible G := hG_prime.irreducible
  have hG_dvd : G ∣ F_alg := (Multiset.dvd_prod hG_mem).trans hfT_a.dvd
  let cG : L_T := MonomialOrder.degLex.leadingCoeff G
  have hcG : cG ≠ 0 := MonomialOrder.degLex.leadingCoeff_ne_zero_iff.mpr hG_prime.ne_zero
  let G_mon : MvPolynomial (Fin n_in) L_T := MvPolynomial.C cG⁻¹ * G
  have hGmon_assoc : Associated G G_mon := by
    have hu : IsUnit (MvPolynomial.C cG⁻¹ : MvPolynomial (Fin n_in) L_T) :=
      mvPoly_isUnit_iff_eq_C.mpr ⟨cG⁻¹, inv_ne_zero hcG, rfl⟩
    refine ⟨hu.unit, ?_⟩
    change G * MvPolynomial.C cG⁻¹ = MvPolynomial.C cG⁻¹ * G
    rw [mul_comm]
  have hGmon_irred : Irreducible G_mon := hGmon_assoc.irreducible_iff.mp hG_irred
  have hGmon_prime : Prime G_mon := UniqueFactorizationMonoid.irreducible_iff_prime.mp hGmon_irred
  have hGmon_dvd : G_mon ∣ F_alg := hGmon_assoc.symm.dvd.trans hG_dvd
  have hGmon_lc : MonomialOrder.degLex.leadingCoeff G_mon = 1 := by
    have h1 : MonomialOrder.degLex.leadingCoeff (MvPolynomial.C cG⁻¹ * G) =
        cG⁻¹ * MonomialOrder.degLex.leadingCoeff G := by
      have hdeg : MonomialOrder.degLex.degree (MvPolynomial.C cG⁻¹ * G) =
          MonomialOrder.degLex.degree G := by
        rw [MonomialOrder.degree_mul (by simp [inv_ne_zero hcG]) hG_prime.ne_zero,
          MonomialOrder.degree_C, zero_add]
      rw [MonomialOrder.leadingCoeff, hdeg, MvPolynomial.coeff_C_mul]
      rfl
    rw [show G_mon = MvPolynomial.C cG⁻¹ * G from rfl, h1]
    exact inv_mul_cancel₀ hcG
  have hGmon_deg_pos : 0 < G_mon.totalDegree :=
    one_le_totalDegree_of_not_isUnit hGmon_prime.ne_zero hGmon_irred.not_isUnit
  have hGmon_deg_lt : G_mon.totalDegree < F_alg.totalDegree := by
    rcases hGmon_dvd with ⟨H, hH⟩
    have hH_ne : H ≠ 0 := by rintro rfl; simp at hH; exact hF_alg_ne hH
    have hH_nu : ¬ IsUnit H := by
      intro hu
      have h1 : Associated G_mon F_alg := ⟨hu.unit, hH.symm⟩
      have h2 : Irreducible F_alg := h1.irreducible_iff.mp hGmon_irred
      have h3 := (polyFactorCount_eq_one_iff hF_alg_ne).mpr h2
      dsimp only [F_alg] at h3
      omega
    have hH_deg : 1 ≤ H.totalDegree := one_le_totalDegree_of_not_isUnit hH_ne hH_nu
    rw [hH, totalDegree_mul_of_field hGmon_prime.ne_zero hH_ne]
    omega
  let m := Fintype.card {s : Fin β // s ∉ T}
  have hm : 1 ≤ m := by
    have hex : ∃ s : Fin β, s ∉ T := by
      by_contra hall; push_neg at hall
      exact hT_ne (Finset.eq_univ_iff_forall.mpr hall)
    rcases hex with ⟨s, hs⟩
    haveI : Nonempty {s : Fin β // s ∉ T} := ⟨⟨s, hs⟩⟩
    exact Fintype.card_pos
  let eOut := (Fintype.equivFin {s : Fin β // s ∉ T}).symm
  let szOut : Fin m → ℕ := fun r => sz (eOut r).1
  let R_sig := MvPolynomial (Σ r : Fin m, Fin (szOut r)) K
  let K_sig := FractionRing R_sig
  let eR : R_sig ≃+* R_T := (MvPolynomial.renameEquiv K (blockOutSigmaEquiv sz T)).toRingEquiv
  let eE : K_sig ≃+* E_T := IsFractionRing.ringEquivOfRingEquiv eR
  obtain ⟨eL, heL_comm⟩ := algClosRingEquiv eE
  have heL_R : ∀ x : R_sig, eL (algebraMap K_sig _ (algebraMap R_sig K_sig x)) =
      algebraMap E_T L_T (algebraMap R_T E_T (MvPolynomial.rename (blockOutSigmaEquiv sz T) x)) := by
    intro x
    rw [heL_comm]
    congr 1
    exact IsLocalization.ringEquivOfRingEquiv_eq _ x
  have hcoeff_in_E : ∀ α : Fin n_in →₀ ℕ, ∃ q : E_T, algebraMap E_T L_T q = G_mon.coeff α := by
    intro α
    obtain ⟨q_sig, hq_sig⟩ := disjoint_block_field_intersection hm szOut
      (eL.symm (G_mon.coeff α))
      (fun r => block_drop_mem_subfield sz T hF_irred hF_in r
        (hno (eOut r).1 (eOut r).2) hGmon_irred hGmon_dvd hGmon_lc eL heL_R α)
    refine ⟨eE q_sig, ?_⟩
    rw [← heL_comm q_sig, hq_sig, RingEquiv.apply_symm_apply]
  choose q_coeff hq_coeff using hcoeff_in_E
  let G₀ : MvPolynomial (Fin n_in) E_T :=
    ∑ α ∈ G_mon.support, MvPolynomial.monomial α (q_coeff α)
  have hG₀_map : MvPolynomial.map (algebraMap E_T L_T) G₀ = G_mon := by
    apply MvPolynomial.ext; intro α
    rw [MvPolynomial.coeff_map]
    simp only [G₀, MvPolynomial.coeff_sum]
    by_cases hα : α ∈ G_mon.support
    · rw [Finset.sum_eq_single α]
      · simp [MvPolynomial.coeff_monomial, hq_coeff α]
      · intro b _ hne; simp [MvPolynomial.coeff_monomial, hne]
      · intro h; exact absurd hα h
    · rw [Finset.sum_eq_zero, map_zero]
      · exact (MvPolynomial.notMem_support_iff.mp hα).symm
      · intro b hb
        have hba : b ≠ α := fun h => hα (h ▸ hb)
        simp [MvPolynomial.coeff_monomial, hba]
  let F_frac : MvPolynomial (Fin n_in) E_T :=
    toFieldPoly (F := E_T) (algebraMap R_T E_T) (blockSplitPoly sz T F)
  have hG₀_dvd : G₀ ∣ F_frac :=
    dvd_of_map_dvd_field (algebraMap E_T L_T) (by rw [hG₀_map]; exact hGmon_dvd)
  rcases hG₀_dvd with ⟨H₀, hH₀⟩
  have hG₀_deg : 0 < G₀.totalDegree := by
    rw [← totalDegree_map_eq_of_injective (algebraMap E_T L_T).injective G₀, hG₀_map]
    exact hGmon_deg_pos
  have hH₀_deg : 0 < H₀.totalDegree := by
    have hmap : F_alg = G_mon * MvPolynomial.map (algebraMap E_T L_T) H₀ := by
      change MvPolynomial.map (algebraMap E_T L_T) F_frac = _
      rw [hH₀, map_mul, hG₀_map]
    have hH₀_ne : MvPolynomial.map (algebraMap E_T L_T) H₀ ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hmap; exact hF_alg_ne hmap
    have hsum := totalDegree_mul_of_field hGmon_prime.ne_zero hH₀_ne
    rw [← hmap] at hsum
    rw [← totalDegree_map_eq_of_injective (algebraMap E_T L_T).injective H₀]
    omega
  exact not_reducible_over_frac_of_irreducible sz T hF_irred hH₀ hG₀_deg hH₀_deg

/-- **Greedy Absolute-Irreducibility Block Split (Theorem 6.6 Step 3)**: Given an irreducible
polynomial `F ∈ K[(Σ s, Fin (sz s)) ⊕ Fin r']` of total degree `≤ m₀` (`1 ≤ m₀`) with at least
one variable in `in(T_init)`, there exists `T₀ ⊇ T_init` with `T₀.card ≤ T_init.card + (m₀ - 1)`
such that either `T₀ = Finset.univ` or `blockSplitPoly sz T₀ F` is absolutely irreducible over
`FractionRing (K[out(T₀)])`. -/
theorem exists_absIrred_block_split {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {β r' m₀ : ℕ} (hm₀ : 1 ≤ m₀) (sz : Fin β → ℕ)
    (F : MvPolynomial ((Σ s : Fin β, Fin (sz s)) ⊕ Fin r') K)
    (hF_irred : Irreducible F)
    (hF_deg : F.totalDegree ≤ m₀)
    (T_init : Finset (Fin β))
    (hF_in : ∃ x ∈ F.vars, (blockSplitEquiv sz T_init x).isRight) :
    ∃ T₀ : Finset (Fin β), T_init ⊆ T₀ ∧ T₀.card ≤ T_init.card + (m₀ - 1) ∧
      (T₀ = Finset.univ ∨ IsAbsIrredOverFrac (blockSplitPoly sz T₀ F)) := by
  suffices hmain : ∀ k : ℕ, 1 ≤ k → ∀ T : Finset (Fin β), T_init ⊆ T →
      polyFactorCount (blockAlgPoly sz T F) ≤ k →
      ∃ T₀ : Finset (Fin β), T ⊆ T₀ ∧ T₀.card ≤ T.card + (k - 1) ∧
        (T₀ = Finset.univ ∨ IsAbsIrredOverFrac (blockSplitPoly sz T₀ F)) by
    have hfc_init : polyFactorCount (blockAlgPoly sz T_init F) ≤ m₀ :=
      le_trans (blockAlgPoly_bounds sz T_init hF_in).2.2.2.2 hF_deg
    exact hmain m₀ hm₀ T_init (Finset.Subset.refl _) hfc_init
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ T hT_sub hfc_le
    have hT_in : ∃ x ∈ F.vars, (blockSplitEquiv sz T x).isRight := by
      rcases hF_in with ⟨x, hx, hr⟩
      exact ⟨x, hx, isRight_blockSplitEquiv_mono sz hT_sub hr⟩
    have hbounds := blockAlgPoly_bounds sz T hT_in
    by_cases h1 : polyFactorCount (blockAlgPoly sz T F) = 1
    · refine ⟨T, Finset.Subset.refl _, by omega, Or.inr ?_⟩
      exact (polyFactorCount_eq_one_iff hbounds.2.2.1).mp h1
    · have hgt : 1 < polyFactorCount (blockAlgPoly sz T F) := by
        have := hbounds.2.2.2.1; omega
      have hk1 : 1 ≤ k := by omega
      by_cases huniv : T = Finset.univ
      · exact ⟨T, Finset.Subset.refl _, by omega, Or.inl huniv⟩
      · obtain ⟨s, hs, hdrop⟩ := exists_drop_of_gt_one sz T huniv hF_irred hT_in hgt
        have hsub' : T_init ⊆ insert s T := hT_sub.trans (Finset.subset_insert s T)
        have hfc' : polyFactorCount (blockAlgPoly sz (insert s T) F) ≤ k := by omega
        obtain ⟨T₀, hT₀_sub, hT₀_card, hT₀_ok⟩ := ih hk1 (insert s T) hsub' hfc'
        refine ⟨T₀, (Finset.subset_insert s T).trans hT₀_sub, ?_, hT₀_ok⟩
        have hcard_ins : (insert s T).card = T.card + 1 := Finset.card_insert_of_notMem hs
        omega

end Depth4RankBound
