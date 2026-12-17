module

public import Defs
public import Common
public import Reduction
public import Regularization
public import StrongQuotients
public import EvalLiftingHyp
public import PseudoDistance
public import DisjointBlocks
public import DisjointCollapse
public import NonPrimeBound
public import DisjointNonPrimeSI
public import FrozenAndClosure

/-!
# BoundedStrength: Theorem 6.7 Pairwise Dichotomy & `ℬ𝒮(k, d)` Assembly (`§5.2`, `§6.3`)

Formalizes `bounded_strength_theorem_impl` (Theorem 6.7 pairwise dichotomy and Branches A/B/C
assembly of `ℬ𝒮(k, d)` for `2 ≤ d ≤ 3`), reusing the frozen-output and lifted-strength-transfer
machinery from `FrozenAndClosure`.

## Section Map
1. **Algebraic, Grading, and Non-Prime Helpers:** `z₁`-part extraction for Lemma 5.1, linear
   independence modulo a subspace, weighted-homogeneous evaluation on `Z(H)`, and the unified
   disjoint-block non-prime anchor bound (`≤ cIB d`, Theorem 6.6 + Lemma 2.6).
2. **Theorem 6.7 (`unified_pairwise_dichotomy`):** Case A (greedy absorption + Lemma 5.1 +
   Theorem 6.6 + double counting + Theorem 6.1 + Lemma 2.4(ii)) and Case B (Lemma 2.7 factorial
   closure + Theorem 6.6 + double counting + Theorem 6.1 + Lemma 2.4(ii)).
3. **Branch A, Branch B, and Branch C Assembly (`bs_branch_A`, `bs_branch_B`, `bs_branch_C`)**
   and `bounded_strength_theorem_impl` (`§6.3`).
-/

@[expose] public section

namespace Depth4RankBound

/-! ## 1. Algebraic, Grading, and Non-Prime Helpers -/

lemma bs_bot_isLiftedStrong {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} {G : StrengthFn e} (hU : U.IsStrong G) :
    (QuotGradedSubspace.bot U).IsLiftedStrong G := by
  classical
  intro L _ hdim
  have hLbot : ∀ i, L.piece i = ⊥ := fun i => by
    have hfd_hom : FiniteDimensional K (MvPolynomial.homogeneousSubmodule (Fin N) K (i.val + 1)) := by
      let S : Finset (Fin N → ℕ) :=
        (Fintype.piFinset fun _ : Fin N => Finset.range (i.val + 2)).filter
          (fun m => ∑ j : Fin N, m j = i.val + 1)
      let mons : Finset (MvPolynomial (Fin N) K) :=
        S.image fun m => MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) (1 : K)
      have hle : MvPolynomial.homogeneousSubmodule (Fin N) K (i.val + 1) ≤
          Submodule.span K (mons : Set (MvPolynomial (Fin N) K)) := by
        intro F hF
        rw [F.as_sum]
        refine Submodule.sum_mem _ fun m hm => ?_
        have hdeg : Finsupp.weight 1 m = i.val + 1 := hF (MvPolynomial.mem_support_iff.mp hm)
        have hsum : ∑ l : Fin N, m l = i.val + 1 := by
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg
        have hmon : MvPolynomial.monomial m (F.coeff m) =
            F.coeff m • MvPolynomial.monomial m (1 : K) := by
          rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        rw [hmon]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        rw [Finset.mem_coe, Finset.mem_image]
        refine ⟨Finsupp.equivFunOnFinite m, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j =>
          Finset.mem_range.mpr ?_, by simpa using hsum⟩, by simp⟩
        have hj : m j ≤ ∑ l : Fin N, m l :=
          Finset.single_le_sum (f := fun l => m l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        change m j < i.val + 2
        omega
      exact Submodule.finiteDimensional_of_le hle
    have : FiniteDimensional K (L.piece i) :=
      Submodule.finiteDimensional_of_le
        (show L.piece i ≤ MvPolynomial.homogeneousSubmodule (Fin N) K (i.val + 1) from
          L.isHomogeneous i)
    have h0 : Module.finrank K (L.piece i) = 0 := by
      rw [hdim i]
      exact finrank_bot K U.quotRing
    exact Submodule.finrank_eq_zero.mp h0
  have hsup : U.sup L = U := by
    rcases U with ⟨p, hp⟩; dsimp [GradedSubspace.sup]; congr 1; funext i; simp [hLbot i]
  simpa [hsup] using hU

lemma bs_isStrong_of_isLiftedStrong {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} {V : QuotGradedSubspace U} {G : StrengthFn e}
    (hG : IsAscending G) (hV : V.IsLiftedStrong G) : U.IsStrong G := by
  have hbot : (QuotGradedSubspace.bot U).IsLiftedStrong G :=
    isLiftedStrong_of_le hG (fun i => bot_le) hV
  let L0 : GradedSubspace K N e :=
    ⟨fun _ => ⊥, fun _ F hF => by
      have hF0 : F = 0 := by simpa using hF
      rw [hF0]; exact MvPolynomial.isHomogeneous_zero _ _ _⟩
  have hstrong := hbot L0 (fun i => by simp [L0, QuotGradedSubspace.bot])
    (fun i => by
      change Module.finrank K (⊥ : Submodule K (MvPolynomial (Fin N) K)) =
        Module.finrank K (⊥ : Submodule K U.quotRing)
      rw [finrank_bot, finrank_bot])
  have hsup : U.sup L0 = U := by
    rcases U with ⟨p, hp⟩; dsimp [GradedSubspace.sup]; congr 1; funext i; simp [L0]
  simpa [hsup] using hstrong

lemma bs_quotHomogComp_mul {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) (m : ℕ) (a b : U.quotRing) :
    quotHomogComp U m (a * b) =
      ∑ p ∈ Finset.antidiagonal m, quotHomogComp U p.1 a * quotHomogComp U p.2 b := by
  rcases Ideal.Quotient.mk_surjective a with ⟨Fa, rfl⟩
  rcases Ideal.Quotient.mk_surjective b with ⟨Fb, rfl⟩
  change quotHomogComp U m (U.quotMap (Fa * Fb)) =
    ∑ p ∈ Finset.antidiagonal m,
      quotHomogComp U p.1 (U.quotMap Fa) * quotHomogComp U p.2 (U.quotMap Fb)
  simp only [quotHomogComp_quotMap, ← map_mul, ← map_sum]
  congr 1
  ext d
  simp only [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum, MvPolynomial.coeff_mul]
  split_ifs with hd
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx_deg : Finsupp.degree x.1 + Finsupp.degree x.2 = m := by
      rw [← map_add, Finset.mem_antidiagonal.mp hx]; exact hd
    rw [Finset.sum_eq_single (Finsupp.degree x.1, Finsupp.degree x.2)]
    · simp
    · intro p _ hne
      have : ¬ (Finsupp.degree x.1 = p.1 ∧ Finsupp.degree x.2 = p.2) := fun ⟨h1, h2⟩ =>
        hne (Prod.ext h1.symm h2.symm)
      by_cases h1 : Finsupp.degree x.1 = p.1
      · have h2 : Finsupp.degree x.2 ≠ p.2 := fun h2 => this ⟨h1, h2⟩
        simp [h2]
      · simp [h1]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr hx_deg) hnot
  · symm
    refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun x hx => ?_
    by_cases h1 : Finsupp.degree x.1 = p.1
    · by_cases h2 : Finsupp.degree x.2 = p.2
      · exfalso; apply hd
        rw [← Finset.mem_antidiagonal.mp hx, map_add, h1, h2, Finset.mem_antidiagonal.mp hp]
      · simp [h2]
    · simp [h1]

lemma bs_quotHomogComp_of_isQuotForm {K : Type} [Field K] {N e d m : ℕ}
    (U : GradedSubspace K N e) {r : U.quotRing} (hr : IsQuotForm U d r) :
    quotHomogComp U m r = if d = m then r else 0 := by
  split_ifs with h
  · subst h; exact (isQuotForm_iff_quotHomogComp U d r).mp hr
  · rcases hr with ⟨F, hF, rfl⟩
    rw [quotHomogComp_quotMap, MvPolynomial.homogeneousComponent_of_mem hF,
      ite_eq_right (fun h' => absurd h'.symm h), map_zero]

lemma bs_isQuotForm_add {K : Type} [Field K] {N e d : ℕ}
    {U : GradedSubspace K N e} {a b : U.quotRing}
    (ha : IsQuotForm U d a) (hb : IsQuotForm U d b) : IsQuotForm U d (a + b) := by
  rcases ha with ⟨Fa, hFa, rfl⟩
  rcases hb with ⟨Fb, hFb, rfl⟩
  exact ⟨Fa + Fb, hFa.add hFb, map_add _ _ _⟩

lemma bs_isQuotForm_sub {K : Type} [Field K] {N e d : ℕ}
    {U : GradedSubspace K N e} {a b : U.quotRing}
    (ha : IsQuotForm U d a) (hb : IsQuotForm U d b) : IsQuotForm U d (a - b) := by
  rcases ha with ⟨Fa, hFa, rfl⟩
  rcases hb with ⟨Fb, hFb, rfl⟩
  exact ⟨Fa - Fb, hFa.sub hFb, map_sub _ _ _⟩

lemma bs_isQuotForm_smul {K : Type} [Field K] {N e d : ℕ}
    {U : GradedSubspace K N e} (c : K) {a : U.quotRing}
    (ha : IsQuotForm U d a) : IsQuotForm U d (c • a) := by
  rcases ha with ⟨Fa, hFa, rfl⟩
  exact ⟨MvPolynomial.C c * Fa, by simpa using (MvPolynomial.isHomogeneous_C _ c).mul hFa,
    by rw [map_mul]; exact (Algebra.smul_def c (U.quotMap Fa)).symm⟩

lemma bs_isQuotForm_mul {K : Type} [Field K] {N e d₁ d₂ : ℕ}
    {U : GradedSubspace K N e} {a b : U.quotRing}
    (ha : IsQuotForm U d₁ a) (hb : IsQuotForm U d₂ b) : IsQuotForm U (d₁ + d₂) (a * b) := by
  rcases ha with ⟨Fa, hFa, rfl⟩
  rcases hb with ⟨Fb, hFb, rfl⟩
  exact ⟨Fa * Fb, hFa.mul hFb, map_mul _ _ _⟩

lemma bs_gradedQuotMap_isQuotForm {K : Type} [Field K] {N e m d : ℕ}
    (U : GradedSubspace K N e) {V : QuotGradedSubspace U} (b : BasisLift V m)
    (α : Fin m → K) {r : U.quotRing} (hr : IsQuotForm U d r) :
    IsQuotForm (gradedQuotSpace U b α) d (gradedQuotMap U b α r) := by
  rcases hr with ⟨F, hF, rfl⟩
  exact ⟨MvPolynomial.rename Fin.castSucc F, MvPolynomial.IsHomogeneous.rename_isHomogeneous hF, rfl⟩

lemma bs_prime_dvd_list_prod {R : Type*} [CommMonoidWithZero R] {p : R}
    (hp : Prime p) : ∀ {L : List R}, p ∣ L.prod → ∃ x ∈ L, p ∣ x
  | [], h => absurd (isUnit_of_dvd_one h) hp.not_isUnit
  | a :: t, h => by
    rw [List.prod_cons] at h
    rcases hp.dvd_or_dvd h with ha | ht
    · exact ⟨a, List.mem_cons_self, ha⟩
    · rcases bs_prime_dvd_list_prod hp ht with ⟨x, hx, hpx⟩
      exact ⟨x, List.mem_cons_of_mem a hx, hpx⟩

lemma bs_irred_deg_of_dvd_term {K : Type} [Field K] {N e k d : ℕ}
    {U : GradedSubspace K N e} [IsDomain U.quotRing] [UniqueFactorizationMonoid U.quotRing]
    (C : QuotCircuit U k d) {q : U.quotRing} (hq : q ∈ C.irredSet) :
    ∃ dq, 1 ≤ dq ∧ dq ≤ d ∧ IsQuotForm U dq q := by
  rcases hq with ⟨hq_irr, i, hdvd⟩
  have hqp : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  rcases bs_prime_dvd_list_prod hqp hdvd with ⟨f, hf_mem, hqf⟩
  rcases C.factor_homog i f hf_mem with ⟨df, hdf_le, hf_hom⟩
  have hf_ne : f ≠ 0 := C.factor_ne_zero i f hf_mem
  rcases isQuotForm_of_dvd U hf_hom hf_ne hqf with ⟨dq, hdq_le, hq_hom⟩
  have hdq_pos : 1 ≤ dq := by
    by_contra h0
    have hdq0 : dq = 0 := by omega
    subst hdq0
    rcases (isQuotForm_zero_iff U q).mp hq_hom with ⟨c, rfl⟩
    have hc0 : c ≠ 0 := fun hc => hq_irr.ne_zero (by simp [hc])
    exact hq_irr.not_isUnit (isUnit_iff_ne_zero.mpr hc0 |>.map (algebraMap K U.quotRing))
  exact ⟨dq, hdq_pos, le_trans hdq_le hdf_le, hq_hom⟩

lemma bs_quotCircuit_irredSet_fd {K : Type} [Field K] {N e k d : ℕ}
    {U : GradedSubspace K N e} [IsDomain U.quotRing] [UniqueFactorizationMonoid U.quotRing]
    (C : QuotCircuit U k d) : FiniteDimensional K (Submodule.span K C.irredSet) := by
  rcases exists_irred_finset_reps C with ⟨ℐ, _, _, _, hspan⟩
  rw [← hspan]
  exact FiniteDimensional.span_of_finite K ℐ.finite_toSet

lemma bs_gradedQuotMap_basis {K : Type} [Field K] {N e m : ℕ}
    (U : GradedSubspace K N e) {W : QuotGradedSubspace U} (b : BasisLift W m)
    (γ : Fin m → K) (i : Fin m) :
    gradedQuotMap U b γ (U.quotMap (b.poly i)) =
      algebraMap K _ (γ i) * (gradedQuotVar U b γ) ^ ((b.deg i).val + 1) := by
  have hmem : MvPolynomial.rename Fin.castSucc (b.poly i) -
      MvPolynomial.C (γ i) * (MvPolynomial.X (Fin.last N)) ^ ((b.deg i).val + 1) ∈
      (gradedQuotSpace U b γ).ideal := by
    refine Ideal.subset_span (Submodule.mem_iSup_of_mem (b.deg i) (Submodule.mem_sup_right ?_))
    exact Submodule.subset_span ⟨i, rfl, rfl⟩
  have h0 : (gradedQuotSpace U b γ).quotMap
      (MvPolynomial.rename Fin.castSucc (b.poly i) -
        MvPolynomial.C (γ i) * (MvPolynomial.X (Fin.last N)) ^ ((b.deg i).val + 1)) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
  rw [map_sub, sub_eq_zero] at h0
  change (gradedQuotSpace U b γ).quotMap (MvPolynomial.rename Fin.castSucc (b.poly i)) =
    algebraMap K _ (γ i) * (gradedQuotVar U b γ) ^ ((b.deg i).val + 1)
  simpa [gradedQuotVar, map_mul, map_pow] using h0

lemma bs_gradedQuotMap_aeval_weightedHomog {K : Type} [Field K] {N e m k : ℕ}
    {U' : GradedSubspace K N e} {W : QuotGradedSubspace U'} (b : BasisLift W m)
    (γ : Fin m → K) (P : MvPolynomial (Fin m) K)
    (hP : P.IsWeightedHomogeneous (fun i => (b.deg i).val + 1) k) :
    gradedQuotMap U' b γ (MvPolynomial.aeval (fun i => U'.quotMap (b.poly i)) P) =
      algebraMap K _ (MvPolynomial.eval γ P) * (gradedQuotVar U' b γ) ^ k := by
  rw [P.as_sum, map_sum, map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : Finsupp.weight (fun i => (b.deg i).val + 1) d = k :=
    hP (MvPolynomial.mem_support_iff.mp hd)
  simp only [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial, map_mul, Finsupp.prod,
    map_prod, map_pow, bs_gradedQuotMap_basis, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    AlgHom.commutes]
  rw [Finset.prod_pow_eq_pow_sum]
  have hsum : ∑ x ∈ d.support, ((b.deg x).val + 1) * d x = k := by
    rw [← hdeg, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun x _ => Nat.mul_comm _ _
  rw [hsum]
  ring

lemma bs_aeval_isQuotForm_of_weightedHomog {K : Type} [Field K] {N e k : ℕ}
    {ι : Type*} {U' : GradedSubspace K N e} {f : ι → U'.quotRing} {w : ι → ℕ}
    (hf_hom : ∀ j, IsQuotForm U' (w j) (f j))
    (q : MvPolynomial ι K) (hq : q.IsWeightedHomogeneous w k) :
    IsQuotForm U' k (MvPolynomial.aeval f q) := by
  classical
  rw [q.as_sum, map_sum]
  refine Finset.sum_induction (fun d => MvPolynomial.aeval f (MvPolynomial.monomial d (q.coeff d)))
    (IsQuotForm U' k) (fun _ _ ha hb => bs_isQuotForm_add ha hb)
    ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, map_zero _⟩ fun d hd => ?_
  have hdeg : Finsupp.weight w d = k := hq (MvPolynomial.mem_support_iff.mp hd)
  rw [MvPolynomial.aeval_monomial, Finsupp.prod]
  have hprod : ∀ s : Finset ι, IsQuotForm U' (∑ x ∈ s, d x * w x) (∏ x ∈ s, f x ^ d x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, MvPolynomial.isHomogeneous_one _ _, map_one _⟩
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      rcases hf_hom a with ⟨Fa, hFa, hFa_eq⟩
      rcases ih with ⟨Ft, hFt, hFt_eq⟩
      refine ⟨Fa ^ d a * Ft, ?_, by rw [map_mul, map_pow, hFa_eq, hFt_eq]⟩
      have hpow : (Fa ^ d a).IsHomogeneous (d a * w a) := by
        simpa [Nat.mul_comm] using hFa.pow (d a)
      exact hpow.mul hFt
  rcases hprod d.support with ⟨Fp, hFp, hFp_eq⟩
  have hsum_eq : ∑ x ∈ d.support, d x * w x = k := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hdeg
  rw [hsum_eq] at hFp
  rw [← hFp_eq]
  exact ⟨MvPolynomial.C (q.coeff d) * Fp, by simpa using (MvPolynomial.isHomogeneous_C _ (q.coeff d)).mul hFp,
    by rw [map_mul]; rfl⟩

lemma bs_isWeightedHomogeneous_of_aeval_isQuotForm {K : Type} [Field K] {N e dF : ℕ}
    {ι : Type*} {U' : GradedSubspace K N e} {f : ι → U'.quotRing} {w : ι → ℕ}
    (hf_ind : AlgebraicIndependent K f)
    (hf_hom : ∀ j, IsQuotForm U' (w j) (f j))
    (P : MvPolynomial ι K) (hP : IsQuotForm U' dF (MvPolynomial.aeval f P)) :
    P.IsWeightedHomogeneous w dF := by
  classical
  let Pd : MvPolynomial ι K := MvPolynomial.weightedHomogeneousComponent w dF P
  have hcomp_eq : MvPolynomial.aeval f Pd = MvPolynomial.aeval f P := by
    have hP_sum : P = ∑ k ∈ Finset.range (P.weightedTotalDegree w + 1),
        MvPolynomial.weightedHomogeneousComponent w k P := by
      ext m
      rw [MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_weightedHomogeneousComponent]
      rw [Finset.sum_ite_eq]
      by_cases hm : Finsupp.weight w m ∈ Finset.range (P.weightedTotalDegree w + 1)
      · simp [hm]
      · rw [ite_eq_right (fun h => absurd h hm)]
        by_contra hne
        have hle : Finsupp.weight w m ≤ P.weightedTotalDegree w :=
          Finset.le_sup (f := fun m => Finsupp.weight w m) (MvPolynomial.mem_support_iff.mpr hne)
        exact hm (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    have hproj := congrArg (quotHomogComp U' dF) (congrArg (MvPolynomial.aeval f) hP_sum)
    rw [(isQuotForm_iff_quotHomogComp U' dF _).mp hP] at hproj
    rw [map_sum, map_sum] at hproj
    have hterm : ∀ k, quotHomogComp U' dF
        (MvPolynomial.aeval f (MvPolynomial.weightedHomogeneousComponent w k P)) =
        if k = dF then MvPolynomial.aeval f (MvPolynomial.weightedHomogeneousComponent w k P) else 0 :=
      fun k => bs_quotHomogComp_of_isQuotForm U'
        (bs_aeval_isQuotForm_of_weightedHomog hf_hom _ (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous k P))
    simp_rw [hterm] at hproj
    rw [Finset.sum_ite_eq'] at hproj
    by_cases hmem : dF ∈ Finset.range (P.weightedTotalDegree w + 1)
    · simpa [Pd, hmem] using hproj.symm
    · rw [ite_eq_right (fun h => absurd h hmem)] at hproj
      have hPd0 : Pd = 0 := by
        ext m
        simp only [Pd, MvPolynomial.coeff_weightedHomogeneousComponent, AddMonoidAlgebra.coeff_zero]
        split_ifs with hwm
        · by_contra hne
          have hle : Finsupp.weight w m ≤ P.weightedTotalDegree w :=
            Finset.le_sup (f := fun m => Finsupp.weight w m) (MvPolynomial.mem_support_iff.mpr hne)
          rw [hwm] at hle
          exact hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        · rfl
      rw [hPd0, map_zero, hproj]
  have hPeq : P = Pd := (algebraicIndependent_iff_injective_aeval.mp hf_ind) hcomp_eq.symm
  rw [hPeq]
  exact MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous dF P

/-- Given a `B`-lifted-strong `V` with `BasisLift` `b`, `MvPolynomial.aeval (U.quotMap ∘ b.poly)`
gives an `AlgEquiv` `MvPolynomial (Fin m) K ≃ₐ[K] V.subalgebra`, and irreducibility transfers. -/
lemma bs_exists_subalgebra_poly_rep {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e m dF : ℕ} (hN : 1 ≤ N) (he : 1 ≤ e)
    {B : StrengthFn e} (hB : IsAHSufficient e B)
    {U : GradedSubspace K N e} {V : QuotGradedSubspace U} (b : BasisLift V m)
    (hV : V.IsLiftedStrong B)
    {F : U.quotRing} (hF_mem : F ∈ V.subalgebra) (hF_hom : IsQuotForm U dF F)
    (hF_irred : Irreducible F) :
    ∃ P : MvPolynomial (Fin m) K,
      MvPolynomial.aeval (fun i => U.quotMap (b.poly i)) P = F ∧
      P.IsWeightedHomogeneous (fun i => (b.deg i).val + 1) dF ∧
      Irreducible P := by
  have hU_str : U.IsStrong B := bs_isStrong_of_isLiftedStrong hB.1 hV
  have hAH := hB.2 K N hN U hU_str
  have : IsDomain U.quotRing := hAH.2.1
  have hPF := prime_extension_and_factorial_closure hN he hB b hV
  have hrange : (MvPolynomial.aeval (R := K) (fun i => U.quotMap (b.poly i))).range = V.subalgebra := by
    rw [MvPolynomial.aeval_range (R := K), QuotGradedSubspace.subalgebra, ← b.span_eq]
    apply le_antisymm
    · exact Algebra.adjoin_mono Submodule.subset_span
    · refine Algebra.adjoin_le ?_
      change (Submodule.span K (Set.range (fun j => U.quotMap (b.poly j))) : Set U.quotRing) ⊆
        (Algebra.adjoin K (Set.range (fun j => U.quotMap (b.poly j)))).toSubmodule
      exact Submodule.span_le.mpr Algebra.subset_adjoin
  have hmem_range : F ∈ (MvPolynomial.aeval (R := K) (fun i => U.quotMap (b.poly i))).range := by
    rwa [hrange]
  rcases hmem_range with ⟨P, hP_eq⟩
  change MvPolynomial.aeval (fun i => U.quotMap (b.poly i)) P = F at hP_eq
  have hP_hom : P.IsWeightedHomogeneous (fun i => (b.deg i).val + 1) dF :=
    bs_isWeightedHomogeneous_of_aeval_isQuotForm hPF.1
      (fun j => V.isQuotForm (b.deg j) _ (b.mem_piece j)) P (by rwa [hP_eq])
  have hinj := algebraicIndependent_iff_injective_aeval.mp hPF.1
  have hP_irred : Irreducible P := by
    constructor
    · intro hU
      exact hF_irred.not_isUnit (hP_eq ▸ hU.map (MvPolynomial.aeval (fun i => U.quotMap (b.poly i))))
    · intro p q hpq
      have hFpq : F = MvPolynomial.aeval (fun i => U.quotMap (b.poly i)) p *
          MvPolynomial.aeval (fun i => U.quotMap (b.poly i)) q := by
        rw [← hP_eq, hpq, map_mul]
      rcases hF_irred.isUnit_or_isUnit hFpq with hp | hq
      · left
        rcases (isUnit_quotRing_iff U _).mp hp with ⟨c, hc0, hceq⟩
        have hpC : p = MvPolynomial.C c := hinj (by rw [← hceq, MvPolynomial.aeval_C])
        rw [hpC]
        exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C
      · right
        rcases (isUnit_quotRing_iff U _).mp hq with ⟨c, hc0, hceq⟩
        have hqC : q = MvPolynomial.C c := hinj (by rw [← hceq, MvPolynomial.aeval_C])
        rw [hqC]
        exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C
  exact ⟨P, hP_eq, hP_hom, hP_irred⟩

/-- Split a degree-`d` form `h ∈ (Z1.sup Xs).subalgebra \ Z1.ideal` into `f ∈ Xs.subalgebra`
of degree `d` outside `Z1.ideal` with `h - f ∈ Z1.ideal` (for Lemma 5.1). -/
lemma bs_split_z1_part {K : Type} [Field K] {N e mY d : ℕ}
    (U : GradedSubspace K N e) {Ystar : QuotGradedSubspace U} (bY : BasisLift Ystar mY)
    (θ : Fin mY → K) (Xs : QuotGradedSubspace (gradedQuotSpace U bY θ))
    {h : (gradedQuotSpace U bY θ).quotRing}
    (hh_mem : h ∈ ((z1Subspace U bY θ).sup Xs).subalgebra)
    (hh_hom : IsQuotForm (gradedQuotSpace U bY θ) d h)
    (hh_nid : h ∉ (z1Subspace U bY θ).ideal) :
    ∃ f : (gradedQuotSpace U bY θ).quotRing,
      f ∈ Xs.subalgebra ∧
      IsQuotForm (gradedQuotSpace U bY θ) d f ∧
      f ∉ (z1Subspace U bY θ).ideal ∧
      h - f ∈ (z1Subspace U bY θ).ideal := by
  let U' := gradedQuotSpace U bY θ
  let Z1 := z1Subspace U bY θ
  have hsplit : ∀ x ∈ (Z1.sup Xs).subalgebra, ∃ f ∈ Xs.subalgebra, x - f ∈ Z1.ideal := by
    intro x hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · intro y hy
      change y ∈ ⨆ i : Fin e, Z1.piece i ⊔ Xs.piece i at hy
      refine Submodule.iSup_induction (motive := fun y => ∃ f ∈ Xs.subalgebra, y - f ∈ Z1.ideal)
        (p := fun i => Z1.piece i ⊔ Xs.piece i) hy ?_ ⟨0, zero_mem _, by simp⟩ ?_
      · intro i z hz
        rcases Submodule.mem_sup.mp hz with ⟨z1, hz1, xs, hxs, rfl⟩
        refine ⟨xs, Algebra.subset_adjoin (Submodule.mem_iSup_of_mem i hxs), ?_⟩
        rw [add_sub_cancel_right]
        exact Ideal.subset_span (Submodule.mem_iSup_of_mem i hz1)
      · rintro a b ⟨fa, hfa, hra⟩ ⟨fb, hfb, hrb⟩
        refine ⟨fa + fb, add_mem hfa hfb, ?_⟩
        have : (a + b) - (fa + fb) = (a - fa) + (b - fb) := by ring
        rw [this]; exact add_mem hra hrb
    · intro c
      exact ⟨algebraMap K _ c, algebraMap_mem _ c, by simp⟩
    · rintro a b _ _ ⟨fa, hfa, hra⟩ ⟨fb, hfb, hrb⟩
      refine ⟨fa + fb, add_mem hfa hfb, ?_⟩
      have : (a + b) - (fa + fb) = (a - fa) + (b - fb) := by ring
      rw [this]; exact add_mem hra hrb
    · rintro a b _ _ ⟨fa, hfa, hra⟩ ⟨fb, hfb, hrb⟩
      refine ⟨fa * fb, mul_mem hfa hfb, ?_⟩
      have : a * b - fa * fb = (a - fa) * b + fa * (b - fb) := by ring
      rw [this]
      exact add_mem (Ideal.mul_mem_right _ _ hra) (Ideal.mul_mem_left _ _ hrb)
  rcases hsplit h hh_mem with ⟨f0, hf0_mem, hr0_mem⟩
  -- Project `f0` and `r0 := h - f0` to degree `d` using `quotHomogComp U' d`!
  have hcomp_Xs : ∀ x ∈ Xs.subalgebra, ∀ k : ℕ, quotHomogComp U' k x ∈ Xs.subalgebra := by
    intro x hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · intro y hy k
      change y ∈ ⨆ i : Fin e, Xs.piece i at hy
      refine Submodule.iSup_induction (motive := fun y => quotHomogComp U' k y ∈ Xs.subalgebra)
        (p := Xs.piece) hy ?_ (by rw [map_zero]; exact zero_mem _)
        (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
      intro i z hz
      rw [bs_quotHomogComp_of_isQuotForm U' (Xs.isQuotForm i z hz)]
      split_ifs
      · exact Algebra.subset_adjoin (Submodule.mem_iSup_of_mem i hz)
      · exact zero_mem _
    · intro c k
      have hc0 : IsQuotForm U' 0 (algebraMap K U'.quotRing c) :=
        ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c, rfl⟩
      rw [bs_quotHomogComp_of_isQuotForm U' hc0]
      split_ifs
      · exact algebraMap_mem _ c
      · exact zero_mem _
    · intro a b _ _ ha hb k
      rw [map_add]; exact add_mem (ha k) (hb k)
    · intro a b _ _ ha hb k
      rw [bs_quotHomogComp_mul]
      exact sum_mem fun p _ => mul_mem (ha p.1) (hb p.2)
  have hcomp_Z1 : ∀ r ∈ Z1.ideal, ∀ k : ℕ, quotHomogComp U' k r ∈ Z1.ideal := by
    intro r hr
    rw [QuotGradedSubspace.ideal] at hr
    refine Submodule.span_induction ?_ (fun k => by rw [map_zero]; exact zero_mem _)
      (fun a b _ _ ha hb k => by rw [map_add]; exact add_mem (ha k) (hb k))
      (fun a x _ hx k => by
        rw [smul_eq_mul, bs_quotHomogComp_mul]
        exact sum_mem fun p _ => Ideal.mul_mem_left _ _ (hx p.2)) hr
    intro x hx k
    change x ∈ ⨆ i : Fin e, Z1.piece i at hx
    refine Submodule.iSup_induction (motive := fun y => quotHomogComp U' k y ∈ Z1.ideal)
      (p := Z1.piece) hx ?_ (by rw [map_zero]; exact zero_mem _)
      (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
    intro i z hz
    rw [bs_quotHomogComp_of_isQuotForm U' (Z1.isQuotForm i z hz)]
    split_ifs
    · exact Ideal.subset_span (Submodule.mem_iSup_of_mem i hz)
    · exact zero_mem _
  let f := quotHomogComp U' d f0
  have hf_mem : f ∈ Xs.subalgebra := hcomp_Xs f0 hf0_mem d
  have hf_hom : IsQuotForm U' d f := by
    rcases Ideal.Quotient.mk_surjective f0 with ⟨F0, rfl⟩
    exact ⟨MvPolynomial.homogeneousComponent d F0,
      MvPolynomial.homogeneousComponent_isHomogeneous d F0, (quotHomogComp_quotMap U' d F0).symm⟩
  have hsub_mem : h - f ∈ Z1.ideal := by
    have heq : h - f = quotHomogComp U' d (h - f0) := by
      rw [map_sub, (isQuotForm_iff_quotHomogComp U' d h).mp hh_hom]
    rw [heq]
    exact hcomp_Z1 (h - f0) hr0_mem d
  have hf_nid : f ∉ Z1.ideal := by
    intro hf_in
    apply hh_nid
    have : h = (h - f) + f := by ring
    rw [this]
    exact add_mem hsub_mem hf_in
  exact ⟨f, hf_mem, hf_hom, hf_nid, hsub_mem⟩

/-- Pick `M` elements of `S` linearly independent modulo a finite-dimensional subspace `A`
whenever `finrank A + M ≤ finrank (span K S)`. -/
lemma bs_exists_linIndep_mod {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (A : Submodule K V) [FiniteDimensional K A] (S : Set V)
    [FiniteDimensional K (Submodule.span K S)]
    {M : ℕ} (hdim : Module.finrank K A + M ≤ Module.finrank K (Submodule.span K S)) :
    ∃ G : Fin M → V, (∀ v, G v ∈ S) ∧
      ∀ c : Fin M → K, (∑ v : Fin M, c v • G v) ∈ A → c = 0 := by
  induction M with
  | zero => exact ⟨Fin.elim0, fun v => Fin.elim0 v, fun c _ => Subsingleton.elim c 0⟩
  | succ m ih =>
    rcases ih (by omega) with ⟨G, hG_mem, hG_li⟩
    have hne : ∃ x ∈ S, x ∉ A ⊔ Submodule.span K (Set.range G) := by
      by_contra hall
      push Not at hall
      have hle : Submodule.span K S ≤ A ⊔ Submodule.span K (Set.range G) :=
        Submodule.span_le.mpr hall
      have hfdG : FiniteDimensional K (Submodule.span K (Set.range G)) :=
        FiniteDimensional.span_of_finite K (Set.finite_range G)
      have hsup_eq := Submodule.finrank_sup_add_finrank_inf_eq A (Submodule.span K (Set.range G))
      have hfin : Module.finrank K (Submodule.span K S) ≤
          Module.finrank K A + Module.finrank K (Submodule.span K (Set.range G)) :=
        le_trans (Submodule.finrank_mono hle) (by omega)
      have hG_rk : Module.finrank K (Submodule.span K (Set.range G)) ≤ m := by
        classical
        have h1 : Module.finrank K (Submodule.span K ((Finset.univ.image G : Finset V) : Set V)) ≤
            (Finset.univ.image G).card := by
          simpa using finrank_span_le_card ((Finset.univ.image G : Finset V) : Set V)
        have h2 : ((Finset.univ.image G : Finset V) : Set V) = Set.range G := by simp
        rw [h2] at h1
        exact le_trans h1 (le_trans Finset.card_image_le (by simp))
      omega
    rcases hne with ⟨x, hxS, hx_not⟩
    refine ⟨Fin.snoc G x, fun v => Fin.lastCases (by simpa using hxS)
        (fun i => by simpa using hG_mem i) v, fun c hc => ?_⟩
    rw [Fin.sum_univ_castSucc] at hc
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
    have hclast : c (Fin.last m) = 0 := by
      by_contra hc0
      apply hx_not
      have h1 : x = (c (Fin.last m))⁻¹ • ((∑ i : Fin m, c i.castSucc • G i + c (Fin.last m) • x) -
          ∑ i : Fin m, c i.castSucc • G i) := by
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      rw [h1]
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.mem_sup_left hc)
        (Submodule.mem_sup_right (Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))))
    rw [hclast, zero_smul, add_zero] at hc
    have hc_init : (fun i : Fin m => c i.castSucc) = 0 := hG_li (fun i => c i.castSucc) hc
    funext v
    exact Fin.lastCases hclast (fun i => congrFun hc_init i) v

/-- Extending a prime ideal `I ⊆ K[α]` to `K[α ⊕ β]` via `rename Sum.inl` preserves primality. -/
private lemma bs_isPrime_map_rename_inl {K : Type*} [Field K] {α β : Type*} [DecidableEq α]
    [DecidableEq β] (I : Ideal (MvPolynomial α K)) (hI : I.IsPrime) :
    (I.map (MvPolynomial.rename (R := K) (Sum.inl : α → α ⊕ β)).toRingHom).IsPrime := by
  classical
  have : I.IsPrime := hI
  let Q := MvPolynomial α K ⧸ I
  let mkQ : MvPolynomial α K →+* Q := Ideal.Quotient.mk I
  let φ : MvPolynomial (α ⊕ β) K →+* MvPolynomial β Q :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (mkQ.comp MvPolynomial.C))
      (Sum.elim (fun a => MvPolynomial.C (mkQ (MvPolynomial.X a))) (fun b => MvPolynomial.X b))
  have hφ_inl : ∀ p : MvPolynomial α K,
      φ (MvPolynomial.rename (R := K) Sum.inl p) = MvPolynomial.C (mkQ p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => simp [φ, mkQ]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p a hp => simp [φ, mkQ, map_mul, hp]
  have hker : I.map (MvPolynomial.rename (R := K) (Sum.inl : α → α ⊕ β)).toRingHom =
      Ideal.comap φ ⊥ := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro p hp
      change φ (MvPolynomial.rename (R := K) Sum.inl p) = 0
      rw [hφ_inl, Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
    · intro P hP
      change φ P = 0 at hP
      let e : MvPolynomial (α ⊕ β) K ≃ₐ[K] MvPolynomial β (MvPolynomial α K) :=
        (MvPolynomial.renameEquiv K (Equiv.sumComm α β)).trans
          (MvPolynomial.sumAlgEquiv K β α)
      have hP_eq : P = ∑ m ∈ (e P).support,
          MvPolynomial.rename (R := K) Sum.inl ((e P).coeff m) *
            MvPolynomial.monomial (Finsupp.mapDomain Sum.inr m) (1 : K) := by
        have h1 : e P = ∑ m ∈ (e P).support, MvPolynomial.monomial m ((e P).coeff m) :=
          (e P).as_sum
        apply e.injective
        conv_lhs => rw [h1]
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [map_mul]
        have hinl : ∀ p : MvPolynomial α K, e (MvPolynomial.rename (R := K) Sum.inl p) =
            MvPolynomial.C p := by
          intro p
          induction p using MvPolynomial.induction_on with
          | C c => simp [e]
          | add p q hp hq => simp [map_add, hp, hq]
          | mul_X p a hp => simp [e, map_mul, hp]
        have hinr : e (MvPolynomial.monomial (Finsupp.mapDomain Sum.inr m) (1 : K)) =
            MvPolynomial.monomial m (1 : MvPolynomial α K) := by
          rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.C_1, map_one, one_mul,
            Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
          rw [Finsupp.prod, map_prod, MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod]
          refine Finset.prod_congr rfl fun b _ => ?_
          simp [e]
        rw [hinl, hinr, MvPolynomial.C_mul_monomial, mul_one]
      have hφ_sum : φ P = ∑ m ∈ (e P).support,
          MvPolynomial.monomial m (mkQ ((e P).coeff m)) := by
        conv_lhs => rw [hP_eq]
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [map_mul, hφ_inl]
        have hmon : φ (MvPolynomial.monomial (Finsupp.mapDomain Sum.inr m) (1 : K)) =
            MvPolynomial.monomial m (1 : Q) := by
          rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.C_1, map_one, one_mul,
            Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
          rw [Finsupp.prod, map_prod, MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod]
          refine Finset.prod_congr rfl fun b _ => ?_
          simp [φ]
        rw [hmon, MvPolynomial.C_mul_monomial, mul_one]
      rw [hP_eq]
      refine Submodule.sum_mem _ fun m hm => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
      have hcoeff : (φ P).coeff m = 0 := by rw [hP]; simp
      rw [hφ_sum, MvPolynomial.coeff_sum] at hcoeff
      have hsingle : ∑ m' ∈ (e P).support, (MvPolynomial.monomial m' (mkQ ((e P).coeff m'))).coeff m =
          mkQ ((e P).coeff m) := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro m' _ hne; simp [MvPolynomial.coeff_monomial, hne]
        · intro hnot; exact absurd hm hnot
      rw [hsingle] at hcoeff
      exact Ideal.Quotient.eq_zero_iff_mem.mp hcoeff
  rw [hker]
  exact Ideal.comap_isPrime φ ⊥

private lemma bs_mem_vars_iff {K : Type*} [CommSemiring K] {ι : Type*} [DecidableEq ι]
    {Q : MvPolynomial ι K} {v : ι} :
    v ∈ Q.vars ↔ ∃ m ∈ Q.support, v ∈ m.support := by
  rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.mem_degrees]
  constructor
  · rintro ⟨m, hm, hv⟩
    exact ⟨m, MvPolynomial.mem_support_iff.mpr hm, Finsupp.mem_support_iff.mpr (by simpa [Finsupp.mem_toMultiset] using hv)⟩
  · rintro ⟨m, hm, hv⟩
    exact ⟨m, MvPolynomial.mem_support_iff.mp hm, by simpa [Finsupp.mem_toMultiset] using Finsupp.mem_support_iff.mp hv⟩

/-- Linear elimination in a polynomial ring: if `P = C c₀ * X v₀ + P_rest` (`c₀ ≠ 0`, `v₀ ∉ P_rest.vars`)
and `H` is irreducible with `v₀ ∉ H.vars`, then `(H, P)` is prime. -/
private lemma bs_isPrime_linear_elim {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
    {v₀ : ι} {c₀ : K} (hc₀ : c₀ ≠ 0) {P_rest H : MvPolynomial ι K}
    (hPrest : v₀ ∉ P_rest.vars) (hH_vars : v₀ ∉ H.vars) (hH_irred : Irreducible H) :
    (Ideal.span ({H, MvPolynomial.C c₀ * MvPolynomial.X v₀ + P_rest} :
      Set (MvPolynomial ι K))).IsPrime := by
  let P := MvPolynomial.C c₀ * MvPolynomial.X v₀ + P_rest
  let φ : MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
    MvPolynomial.aeval (fun v => if v = v₀ then -MvPolynomial.C c₀⁻¹ * P_rest else MvPolynomial.X v)
  have hφ_fix : ∀ Q : MvPolynomial ι K, v₀ ∉ Q.vars → φ Q = Q := by
    intro Q hQ
    conv_lhs => rw [Q.as_sum]
    conv_rhs => rw [Q.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, Finsupp.prod, Finsupp.prod]
    congr 1
    refine Finset.prod_congr rfl fun v hv => ?_
    have hne : v ≠ v₀ := fun h => hQ (bs_mem_vars_iff.mpr ⟨m, hm, h ▸ hv⟩)
    simp [hne]
  have hφP : φ P = 0 := by
    have hC : φ (MvPolynomial.C c₀) = MvPolynomial.C c₀ := by simp [φ]
    have hX : φ (MvPolynomial.X v₀) = -MvPolynomial.C c₀⁻¹ * P_rest := by simp [φ]
    change φ (MvPolynomial.C c₀ * MvPolynomial.X v₀ + P_rest) = 0
    rw [map_add, map_mul, hC, hX, hφ_fix P_rest hPrest]
    have hmul : MvPolynomial.C c₀ * (-MvPolynomial.C c₀⁻¹ * P_rest) = -P_rest := by
      rw [neg_mul, mul_neg, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc₀, map_one, one_mul]
    rw [hmul, neg_add_cancel]
  have hφH : φ H = H := hφ_fix H hH_vars
  have hsub_mem : ∀ Q : MvPolynomial ι K, Q - φ Q ∈ Ideal.span ({P} : Set (MvPolynomial ι K)) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp [φ]
    | add p q hp hq =>
      have : (p + q) - φ (p + q) = (p - φ p) + (q - φ q) := by rw [map_add]; ring
      rw [this]; exact add_mem hp hq
    | mul_X p v hp =>
      have hXv : MvPolynomial.X v - φ (MvPolynomial.X v) ∈
          Ideal.span ({P} : Set (MvPolynomial ι K)) := by
        by_cases hv : v = v₀
        · subst hv
          have hX : φ (MvPolynomial.X v) = -MvPolynomial.C c₀⁻¹ * P_rest := by simp [φ]
          rw [hX]
          have heq : MvPolynomial.X v - -MvPolynomial.C c₀⁻¹ * P_rest = MvPolynomial.C c₀⁻¹ * P := by
            simp only [P, mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc₀, map_one, one_mul]
            ring
          rw [heq]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton P))
        · simp [φ, hv]
      have hsplit : p * MvPolynomial.X v - φ (p * MvPolynomial.X v) =
          (p - φ p) * MvPolynomial.X v + φ p * (MvPolynomial.X v - φ (MvPolynomial.X v)) := by
        rw [map_mul]; ring
      rw [hsplit]
      exact add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ hXv)
  have hEq : Ideal.span ({H, P} : Set (MvPolynomial ι K)) =
      Ideal.comap φ.toRingHom (Ideal.span ({H} : Set (MvPolynomial ι K))) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro x (hx | hx)
      · rw [hx]
        change φ H ∈ Ideal.span ({H} : Set (MvPolynomial ι K))
        rw [hφH]; exact Ideal.subset_span (Set.mem_singleton H)
      · rw [hx]
        change φ P ∈ Ideal.span ({H} : Set (MvPolynomial ι K))
        rw [hφP]; exact zero_mem _
    · intro Q hQ
      change φ Q ∈ Ideal.span ({H} : Set (MvPolynomial ι K)) at hQ
      have h1 : Q - φ Q ∈ Ideal.span ({H, P} : Set (MvPolynomial ι K)) :=
        Ideal.span_mono (by intro x hx; exact Set.mem_insert_of_mem H hx) (hsub_mem Q)
      have h2 : φ Q ∈ Ideal.span ({H, P} : Set (MvPolynomial ι K)) :=
        Ideal.span_mono (by intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact Set.mem_insert H _) hQ
      have : Q = (Q - φ Q) + φ Q := by ring
      rw [this]; exact add_mem h1 h2
  rw [hEq]
  have : (Ideal.span ({H} : Set (MvPolynomial ι K))).IsPrime :=
    (Ideal.span_singleton_prime hH_irred.ne_zero).mpr hH_irred.prime
  exact Ideal.comap_isPrime φ.toRingHom _

set_option maxHeartbeats 400000 in
/-- **Unified Disjoint-Block Non-Prime Bound in `R'_θ`** (`Theorem 6.6 + Lemma 2.6`):
For any irreducible form `F ∈ (R'_θ)_m \ K[V_all]` (`1 ≤ m ≤ d`, `2 ≤ d ≤ 3`), at most `cIB d`
anchors `s : Fin β` fail to make `(Htilde s, F) R'_θ` prime. -/
lemma bs_nonprime_anchors_card_le {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e d m β : ℕ} (hN : 1 ≤ N) (hd : 2 ≤ d) (hd3 : d ≤ 3) (hde : d ≤ e)
    (hm1 : 1 ≤ m) (hmd : m ≤ d)
    {B : StrengthFn e} (hB : IsAHSufficient e B)
    {U' : GradedSubspace K N e}
    (Z1 : QuotGradedSubspace U') (z₁ : U'.quotRing)
    (hZ1_piece : ∀ i : Fin e, Z1.piece i = if i.val = 0 then Submodule.span K ({z₁} : Set U'.quotRing) else ⊥)
    (hZ1_hom : IsQuotForm U' 1 z₁) (hz1_ne : z₁ ≠ 0)
    (X' : Fin β → QuotGradedSubspace U')
    (hX'_deg : ∀ s : Fin β, ∀ i : Fin e, d - 1 < i.val + 1 → (X' s).piece i = ⊥)
    (hDisj : ∀ i : Fin e, Z1.piece i ⊓ (⨆ s : Fin β, (X' s).piece i) = ⊥)
    (hX'_indep : ∀ i : Fin e, iSupIndep (fun s : Fin β => (X' s).piece i))
    (hVall_strong : (Z1.sup (quotSupFamily X')).IsLiftedStrong (regH B (vecLeDeg e d 1)))
    (Htilde : Fin β → U'.quotRing)
    (hH_mem : ∀ s, Htilde s ∈ (Z1.sup (X' s)).subalgebra)
    (hH_hom : ∀ s, IsQuotForm U' d (Htilde s))
    (hH_irred : ∀ s, Irreducible (Htilde s))
    (hH_nz1 : ∀ s, ¬ z₁ ∣ Htilde s)
    {F : U'.quotRing} (hF_hom : IsQuotForm U' m F) (hF_irred : Irreducible F)
    (hF_notA : F ∉ (Z1.sup (quotSupFamily X')).subalgebra)
    (S_bad : Finset (Fin β))
    (hS_bad : ∀ s ∈ S_bad, ¬ (Ideal.span ({Htilde s, F} : Set U'.quotRing)).IsPrime) :
    S_bad.card ≤ cIB d := by
  classical
  have he1 : 1 ≤ e := by omega
  let V_all : QuotGradedSubspace U' := Z1.sup (quotSupFamily X')
  have hU'_str : U'.IsStrong B :=
    bs_isStrong_of_isLiftedStrong hB.1
      (quotGradedSubspace_isLiftedStrong_mono (regPair_spec hB.1 (vecLeDeg e d 1)).2.2.2.1 hVall_strong)
  have hAH := hB.2 K N hN U' hU'_str
  have : IsDomain U'.quotRing := hAH.2.1
  -- Step 1: Take a `B`-hull `V_all ⊔ Y` of `F` over `V_all` (`Y` concentrated in degrees `≤ d`).
  let X_F : QuotGradedSubspace U' :=
    { piece := fun i => if i.val + 1 = m then Submodule.span K ({F} : Set U'.quotRing) else ⊥
      isQuotForm := fun i r hr => by
        split_ifs at hr with hi
        · rcases Submodule.mem_span_singleton.mp hr with ⟨c, rfl⟩
          rw [hi]; exact bs_isQuotForm_smul c hF_hom
        · have hr0 : r = 0 := by simpa using hr
          rw [hr0]; exact ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, map_zero _⟩ }
  have hXF_dim : vecLe X_F.dimSeq (vecLeDeg e d 1) := by
    intro i
    dsimp only [QuotGradedSubspace.dimSeq, vecLeDeg]
    by_cases h1 : i.val + 1 = m
    · have h2 : i.val + 1 ≤ d := by omega
      have hp : X_F.piece i = Submodule.span K ({F} : Set U'.quotRing) := by
        dsimp only [X_F]; rw [if_pos h1]
      rw [if_pos h2]
      calc Module.finrank K (X_F.piece i)
          = Module.finrank K (Submodule.span K ({F} : Set U'.quotRing)) := by rw [hp]
        _ = 1 := finrank_span_singleton hF_irred.ne_zero
        _ ≤ 1 := le_rfl
    · have hp : X_F.piece i = ⊥ := by dsimp only [X_F]; rw [if_neg h1]
      calc Module.finrank K (X_F.piece i)
          = Module.finrank K (⊥ : Submodule K U'.quotRing) := by rw [hp]
        _ = 0 := finrank_bot K U'.quotRing
        _ ≤ _ := Nat.zero_le _
  have hXF_deg : ∀ i : Fin e, d < i.val + 1 → X_F.piece i = ⊥ := by
    intro i hi; dsimp only [X_F]; rw [ite_eq_right (fun h => by omega)]
  rcases (regPair_spec hB.1 (vecLeDeg e d 1)).2.2.2.2 K N hN U' V_all X_F hVall_strong hXF_dim with
    ⟨Y, hDisjY, hVY_strong, hSubY, _, _, hY_deg_le⟩
  have hY_deg : ∀ i : Fin e, d < i.val + 1 → Y.piece i = ⊥ := hY_deg_le d hXF_deg
  have hF_in_VY : F ∈ (V_all.sup Y).subalgebra := by
    apply hSubY
    refine Algebra.subset_adjoin (Submodule.mem_iSup_of_mem ⟨m - 1, by omega⟩
      (Submodule.mem_sup_right ?_))
    dsimp only [X_F]
    have hm_eq : m - 1 + 1 = m := by omega
    simp only [hm_eq, ↓reduceIte]
    exact Submodule.subset_span (Set.mem_singleton F)
  -- Step 2: Build a structured `BasisLift` of `V_all.sup Y` indexed by
  -- `ι := (Option (Σ s : Fin β, Fin (sz s)) ⊕ Fin r) ⊕ Fin q`.
  have hexX : ∀ s : Fin β, ∃ (ms : ℕ) (bs : BasisLift (X' s) ms), ms = vecNorm (X' s).dimSeq :=
    fun s => exists_basisLift U' (X' s)
  let sz : Fin β → ℕ := fun s => (hexX s).choose
  let bX : (s : Fin β) → BasisLift (X' s) (sz s) := fun s => (hexX s).choose_spec.choose
  rcases exists_basisLift U' Y with ⟨mY, bY, _⟩
  let yFin : Finset (Fin mY) := Finset.univ.filter fun j => (bY.deg j).val + 1 < d
  let wFin : Finset (Fin mY) := Finset.univ.filter fun j => (bY.deg j).val + 1 = d
  let r := yFin.card
  let q := wFin.card
  let ey : Fin r ≃ { j : Fin mY // j ∈ yFin } := (Fintype.equivFinOfCardEq (by simp [r])).symm
  let ew : Fin q ≃ { j : Fin mY // j ∈ wFin } := (Fintype.equivFinOfCardEq (by simp [q])).symm
  have hbY_le_d : ∀ j : Fin mY, (bY.deg j).val + 1 ≤ d := by
    intro j
    by_contra hgt
    have hbot := hY_deg (bY.deg j) (by omega)
    have hmem := bY.mem_piece j
    rw [hbot] at hmem
    have h0 : U'.quotMap (bY.poly j) = 0 := by simpa using hmem
    exact bY.linIndep.ne_zero j h0
  have hbX_lt_d : ∀ s (j : Fin (sz s)), ((bX s).deg j).val + 1 < d := by
    intro s j
    by_contra hge
    have hbot := hX'_deg s ((bX s).deg j) (by omega)
    have hmem := (bX s).mem_piece j
    rw [hbot] at hmem
    have h0 : U'.quotMap ((bX s).poly j) = 0 := by simpa using hmem
    exact (bX s).linIndep.ne_zero j h0
  rcases hZ1_hom with ⟨Lz1, hLz1_hom, hLz1_eq⟩
  let ιA := Option (Σ s : Fin β, Fin (sz s))
  let ι := (ιA ⊕ Fin r) ⊕ Fin q
  let polyFn : ι → MvPolynomial (Fin N) K :=
    Sum.elim (Sum.elim (Option.elim' Lz1 (fun p => (bX p.1).poly p.2))
        (fun j => bY.poly (ey j).1))
      (fun j => bY.poly (ew j).1)
  let degFn : ι → Fin e :=
    Sum.elim (Sum.elim (Option.elim' ⟨0, by omega⟩ (fun p => (bX p.1).deg p.2))
        (fun j => bY.deg (ey j).1))
      (fun j => bY.deg (ew j).1)
  have hpoly_hom : ∀ x : ι, (polyFn x).IsHomogeneous ((degFn x).val + 1) := by
    rintro ((xA | j) | j)
    · cases xA with
      | none => simpa [polyFn, degFn] using hLz1_hom
      | some p => exact (bX p.1).isHomogeneous p.2
    · exact bY.isHomogeneous (ey j).1
    · exact bY.isHomogeneous (ew j).1
  have hpoly_mem : ∀ x : ι, U'.quotMap (polyFn x) ∈ (V_all.sup Y).piece (degFn x) := by
    rintro ((xA | j) | j)
    · cases xA with
      | none =>
        refine Submodule.mem_sup_left (Submodule.mem_sup_left ?_)
        change U'.quotMap Lz1 ∈ Z1.piece ⟨0, by omega⟩
        rw [hZ1_piece ⟨0, by omega⟩, if_pos rfl, hLz1_eq]
        exact Submodule.subset_span (Set.mem_singleton z₁)
      | some p =>
        refine Submodule.mem_sup_left (Submodule.mem_sup_right ?_)
        exact Submodule.mem_iSup_of_mem p.1 ((bX p.1).mem_piece p.2)
    · exact Submodule.mem_sup_right (bY.mem_piece (ey j).1)
    · exact Submodule.mem_sup_right (bY.mem_piece (ew j).1)
  -- Linear independence of `U'.quotMap ∘ polyFn`
  have hLI_ι : LinearIndependent K (fun x : ι => U'.quotMap (polyFn x)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hdeg_zero : ∀ i : Fin e,
        ((if (⟨0, by omega⟩ : Fin e) = i then c (Sum.inl (Sum.inl none)) • z₁ else 0) +
         ∑ s : Fin β, ∑ j : Fin (sz s),
           if (bX s).deg j = i then c (Sum.inl (Sum.inl (some ⟨s, j⟩))) • U'.quotMap ((bX s).poly j) else 0) +
        ((∑ j : Fin r, if bY.deg (ey j).1 = i then c (Sum.inl (Sum.inr j)) • U'.quotMap (bY.poly (ey j).1) else 0) +
         ∑ j : Fin q, if bY.deg (ew j).1 = i then c (Sum.inr j) • U'.quotMap (bY.poly (ew j).1) else 0) = 0 := by
      intro i
      have hproj := congrArg (quotHomogComp U' (i.val + 1)) hc
      rw [map_zero, map_sum] at hproj
      have hterm : ∀ x : ι, quotHomogComp U' (i.val + 1) (c x • U'.quotMap (polyFn x)) =
          if degFn x = i then c x • U'.quotMap (polyFn x) else 0 := by
        intro x
        rw [map_smul, bs_quotHomogComp_of_isQuotForm U' ⟨polyFn x, hpoly_hom x, rfl⟩]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; exact h2 (Fin.ext (by omega))
        · exfalso; subst h2; exact h1 rfl
        · exact smul_zero _
      simp_rw [hterm] at hproj
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_sigma] at hproj
      rw [← add_assoc]
      dsimp only [polyFn, degFn, Sum.elim_inl, Sum.elim_inr, Option.elim'_none, Option.elim'_some] at hproj
      rw [hLz1_eq] at hproj
      exact hproj
    have hY_part : ∀ i : Fin e,
        (∑ j : Fin r, if bY.deg (ey j).1 = i then c (Sum.inl (Sum.inr j)) • U'.quotMap (bY.poly (ey j).1) else 0) +
        (∑ j : Fin q, if bY.deg (ew j).1 = i then c (Sum.inr j) • U'.quotMap (bY.poly (ew j).1) else 0) = 0 := by
      intro i
      have hmemV : ((if (⟨0, by omega⟩ : Fin e) = i then c (Sum.inl (Sum.inl none)) • z₁ else 0) +
          ∑ s : Fin β, ∑ j : Fin (sz s),
            if (bX s).deg j = i then c (Sum.inl (Sum.inl (some ⟨s, j⟩))) • U'.quotMap ((bX s).poly j) else 0) ∈
          V_all.piece i := by
        refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
        · split_ifs with hi
          · rw [← hi, hZ1_piece ⟨0, by omega⟩, if_pos rfl]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton z₁))
          · exact zero_mem _
        · refine Submodule.sum_mem _ fun s _ => Submodule.sum_mem _ fun j _ => ?_
          split_ifs with hj
          · exact Submodule.mem_iSup_of_mem s (Submodule.smul_mem _ _ (hj ▸ (bX s).mem_piece j))
          · exact zero_mem _
      have hmemY : (∑ j : Fin r, if bY.deg (ey j).1 = i then c (Sum.inl (Sum.inr j)) • U'.quotMap (bY.poly (ey j).1) else 0) +
          (∑ j : Fin q, if bY.deg (ew j).1 = i then c (Sum.inr j) • U'.quotMap (bY.poly (ew j).1) else 0) ∈
          Y.piece i := by
        refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _ => ?_) (Submodule.sum_mem _ fun j _ => ?_)
        · split_ifs with hj
          · exact Submodule.smul_mem _ _ (hj ▸ bY.mem_piece (ey j).1)
          · exact zero_mem _
        · split_ifs with hj
          · exact Submodule.smul_mem _ _ (hj ▸ bY.mem_piece (ew j).1)
          · exact zero_mem _
      have hneg := eq_neg_of_add_eq_zero_right (hdeg_zero i)
      have hbot : _ ∈ V_all.piece i ⊓ Y.piece i := ⟨hneg ▸ Submodule.neg_mem _ hmemV, hmemY⟩
      rw [hDisjY i] at hbot
      simpa using hbot
    have hV_part : ∀ i : Fin e,
        (if (⟨0, by omega⟩ : Fin e) = i then c (Sum.inl (Sum.inl none)) • z₁ else 0) +
        (∑ s : Fin β, ∑ j : Fin (sz s),
          if (bX s).deg j = i then c (Sum.inl (Sum.inl (some ⟨s, j⟩))) • U'.quotMap ((bX s).poly j) else 0) = 0 := by
      intro i; have h := hdeg_zero i; rw [hY_part i, add_zero] at h; exact h
    have hc_none : c (Sum.inl (Sum.inl none)) = 0 := by
      have h0 := hV_part ⟨0, by omega⟩
      simp only [ite_true] at h0
      have hmemZ : c (Sum.inl (Sum.inl none)) • z₁ ∈ Z1.piece ⟨0, by omega⟩ := by
        rw [hZ1_piece ⟨0, by omega⟩, if_pos rfl]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton z₁))
      have hmemX : (∑ s : Fin β, ∑ j : Fin (sz s),
          if (bX s).deg j = ⟨0, by omega⟩ then c (Sum.inl (Sum.inl (some ⟨s, j⟩))) • U'.quotMap ((bX s).poly j) else 0) ∈
          ⨆ s : Fin β, (X' s).piece ⟨0, by omega⟩ := by
        refine Submodule.sum_mem _ fun s _ => Submodule.sum_mem _ fun j _ => ?_
        split_ifs with hj
        · exact Submodule.mem_iSup_of_mem s (Submodule.smul_mem _ _ (hj ▸ (bX s).mem_piece j))
        · exact zero_mem _
      have hbot : c (Sum.inl (Sum.inl none)) • z₁ ∈ Z1.piece ⟨0, by omega⟩ ⊓ ⨆ s, (X' s).piece ⟨0, by omega⟩ :=
        ⟨hmemZ, (eq_neg_of_add_eq_zero_left h0) ▸ Submodule.neg_mem _ hmemX⟩
      rw [hDisj ⟨0, by omega⟩] at hbot
      have hsmul0 : c (Sum.inl (Sum.inl none)) • z₁ = 0 := by simpa using hbot
      exact (smul_eq_zero.mp hsmul0).resolve_right hz1_ne
    have hc_X : ∀ s (j : Fin (sz s)), c (Sum.inl (Sum.inl (some ⟨s, j⟩))) = 0 := by
      intro s
      have hsum_s : ∑ j : Fin (sz s), c (Sum.inl (Sum.inl (some ⟨s, j⟩))) • U'.quotMap ((bX s).poly j) = 0 := by
        have hdeg_s : ∀ i : Fin e,
            ∑ j : Fin (sz s), (if (bX s).deg j = i then
              c (Sum.inl (Sum.inl (some ⟨s, j⟩))) • U'.quotMap ((bX s).poly j) else 0) = 0 := by
          intro i
          have hv := hV_part i
          rw [hc_none, zero_smul, ite_self, zero_add] at hv
          have hf : ∀ s' : Fin β, (∑ j : Fin (sz s'),
              if (bX s').deg j = i then c (Sum.inl (Sum.inl (some ⟨s', j⟩))) • U'.quotMap ((bX s').poly j) else 0) ∈
              (X' s').piece i := fun s' => Submodule.sum_mem _ fun j _ => by
            split_ifs with hj
            · exact Submodule.smul_mem _ _ (hj ▸ (bX s').mem_piece j)
            · exact zero_mem _
          have h1 := eq_neg_of_add_eq_zero_left
            ((Finset.add_sum_erase Finset.univ (fun s' => ∑ j : Fin (sz s'),
              if (bX s').deg j = i then c (Sum.inl (Sum.inl (some ⟨s', j⟩))) • U'.quotMap ((bX s').poly j) else 0)
              (Finset.mem_univ s)).trans hv)
          have hmem2 : (∑ j : Fin (sz s),
              if (bX s).deg j = i then c (Sum.inl (Sum.inl (some ⟨s, j⟩))) • U'.quotMap ((bX s).poly j) else 0) ∈
              ⨆ (s' : Fin β) (_ : s' ≠ s), (X' s').piece i := by
            rw [h1]
            refine Submodule.neg_mem _ (Submodule.sum_mem _ fun s' hs' => ?_)
            exact Submodule.mem_iSup_of_mem s' (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hs') (hf s'))
          have hbot : _ ∈ (X' s).piece i ⊓ ⨆ (s' : Fin β) (_ : s' ≠ s), (X' s').piece i :=
            ⟨hf s, hmem2⟩
          rw [(hX'_indep i s).eq_bot] at hbot
          simpa using hbot
        have htot : ∑ i : Fin e, ∑ j : Fin (sz s),
            (if (bX s).deg j = i then c (Sum.inl (Sum.inl (some ⟨s, j⟩))) • U'.quotMap ((bX s).poly j) else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => hdeg_s i
        rw [Finset.sum_comm] at htot
        simpa using htot
      exact fun j => Fintype.linearIndependent_iff.mp (bX s).linIndep _ hsum_s j
    have hc_Y_tot : (∑ j : Fin r, c (Sum.inl (Sum.inr j)) • U'.quotMap (bY.poly (ey j).1)) +
        (∑ j : Fin q, c (Sum.inr j) • U'.quotMap (bY.poly (ew j).1)) = 0 := by
      have htot : ∑ i : Fin e,
          ((∑ j : Fin r, if bY.deg (ey j).1 = i then c (Sum.inl (Sum.inr j)) • U'.quotMap (bY.poly (ey j).1) else 0) +
           ∑ j : Fin q, if bY.deg (ew j).1 = i then c (Sum.inr j) • U'.quotMap (bY.poly (ew j).1) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => hY_part i
      rw [Finset.sum_add_distrib] at htot
      have h1 : (∑ i : Fin e, ∑ j : Fin r,
          if bY.deg (ey j).1 = i then c (Sum.inl (Sum.inr j)) • U'.quotMap (bY.poly (ey j).1) else 0) =
          ∑ j : Fin r, c (Sum.inl (Sum.inr j)) • U'.quotMap (bY.poly (ey j).1) := by
        rw [Finset.sum_comm]; simp
      have h2 : (∑ i : Fin e, ∑ j : Fin q,
          if bY.deg (ew j).1 = i then c (Sum.inr j) • U'.quotMap (bY.poly (ew j).1) else 0) =
          ∑ j : Fin q, c (Sum.inr j) • U'.quotMap (bY.poly (ew j).1) := by
        rw [Finset.sum_comm]; simp
      rw [h1, h2] at htot
      exact htot
    let cY : Fin mY → K := fun j =>
      if hlt : (bY.deg j).val + 1 < d then
        c (Sum.inl (Sum.inr (ey.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩⟩)))
      else
        c (Sum.inr (ew.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
          have := hbY_le_d j; omega⟩⟩))
    have hcY_sum : ∑ j : Fin mY, cY j • U'.quotMap (bY.poly j) = 0 := by
      have hpart : (Finset.univ : Finset (Fin mY)) = yFin ∪ wFin := by
        ext j; simp only [Finset.mem_univ, Finset.mem_union, yFin, wFin, Finset.mem_filter, true_and, true_iff]
        have := hbY_le_d j; omega
      have hdisj_yw : Disjoint yFin wFin := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        have h1 := (Finset.mem_filter.mp hj1).2
        have h2 := (Finset.mem_filter.mp hj2).2
        omega
      rw [hpart, Finset.sum_union hdisj_yw]
      have hs1 : ∑ j ∈ yFin, cY j • U'.quotMap (bY.poly j) =
          ∑ j : Fin r, c (Sum.inl (Sum.inr j)) • U'.quotMap (bY.poly (ey j).1) := by
        rw [← Finset.sum_attach yFin, ← Finset.univ_eq_attach, ← Equiv.sum_comp ey]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hlt : (bY.deg (ey j).1).val + 1 < d := (Finset.mem_filter.mp (ey j).2).2
        simp [cY, hlt]
      have hs2 : ∑ j ∈ wFin, cY j • U'.quotMap (bY.poly j) =
          ∑ j : Fin q, c (Sum.inr j) • U'.quotMap (bY.poly (ew j).1) := by
        rw [← Finset.sum_attach wFin, ← Finset.univ_eq_attach, ← Equiv.sum_comp ew]
        refine Finset.sum_congr rfl fun j _ => ?_
        have heq : (bY.deg (ew j).1).val + 1 = d := (Finset.mem_filter.mp (ew j).2).2
        have hnlt : ¬ ((bY.deg (ew j).1).val + 1 < d) := by omega
        simp [cY, hnlt]
      rw [hs1, hs2, hc_Y_tot]
    have hcY_zero := Fintype.linearIndependent_iff.mp bY.linIndep cY hcY_sum
    rintro ((xA | j) | j)
    · cases xA with
      | none => exact hc_none
      | some p => exact hc_X p.1 p.2
    · have h0 := hcY_zero (ey j).1
      have hlt : (bY.deg (ey j).1).val + 1 < d := (Finset.mem_filter.mp (ey j).2).2
      simpa [cY, hlt] using h0
    · have h0 := hcY_zero (ew j).1
      have heq : (bY.deg (ew j).1).val + 1 = d := (Finset.mem_filter.mp (ew j).2).2
      have hnlt : ¬ ((bY.deg (ew j).1).val + 1 < d) := by omega
      simpa [cY, hnlt] using h0
  -- Span equality for `V_all.sup Y`
  have hspan_ι : Submodule.span K (Set.range (fun x : ι => U'.quotMap (polyFn x))) =
      (V_all.sup Y).toSubmodule := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, rfl⟩
      exact Submodule.mem_iSup_of_mem (degFn x) (hpoly_mem x)
    · refine iSup_le fun i => sup_le (sup_le ?_ ?_) ?_
      · rw [hZ1_piece i]
        split_ifs with hi
        · refine Submodule.span_le.mpr ?_
          rintro _ rfl
          exact Submodule.subset_span ⟨Sum.inl (Sum.inl none), by simpa [polyFn] using hLz1_eq⟩
        · exact bot_le
      · refine iSup_le fun s => ?_
        have h1 : (X' s).piece i ≤ (X' s).toSubmodule := le_iSup (X' s).piece i
        rw [← (bX s).span_eq] at h1
        refine le_trans h1 (Submodule.span_le.mpr ?_)
        rintro _ ⟨j, rfl⟩
        exact Submodule.subset_span ⟨Sum.inl (Sum.inl (some ⟨s, j⟩)), rfl⟩
      · have h1 : Y.piece i ≤ Y.toSubmodule := le_iSup Y.piece i
        rw [← bY.span_eq] at h1
        refine le_trans h1 (Submodule.span_le.mpr ?_)
        rintro _ ⟨j, rfl⟩
        by_cases hlt : (bY.deg j).val + 1 < d
        · exact Submodule.subset_span
            ⟨Sum.inl (Sum.inr (ey.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩⟩)), by simp [polyFn]⟩
        · exact Submodule.subset_span
            ⟨Sum.inr (ew.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
              have := hbY_le_d j; omega⟩⟩), by simp [polyFn]⟩
  -- Build the `BasisLift` for `V_all.sup Y` via `Fintype.equivFin ι`.
  let eqv : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let bVY : BasisLift (V_all.sup Y) (Fintype.card ι) :=
    { poly := fun j => polyFn (eqv.symm j)
      deg := fun j => degFn (eqv.symm j)
      isHomogeneous := fun j => hpoly_hom (eqv.symm j)
      mem_piece := fun j => hpoly_mem (eqv.symm j)
      linIndep := hLI_ι.comp eqv.symm eqv.symm.injective
      span_eq := by
        have hr : Set.range (fun j => U'.quotMap (polyFn (eqv.symm j))) =
            Set.range (fun x : ι => U'.quotMap (polyFn x)) :=
          eqv.symm.surjective.range_comp (fun x : ι => U'.quotMap (polyFn x))
        rw [hr, hspan_ι] }
  have hPF := prime_extension_and_factorial_closure hN he1 hB bVY hVY_strong
  -- Algebra hom `ψ_alg : MvPolynomial ι K →ₐ[K] U'.quotRing`
  let ψ_alg : MvPolynomial ι K →ₐ[K] U'.quotRing :=
    MvPolynomial.aeval (fun x : ι => U'.quotMap (polyFn x))
  have hψ_inj : Function.Injective ψ_alg := by
    have hcomp : ψ_alg = (MvPolynomial.aeval (fun j => U'.quotMap (bVY.poly j))).comp
        (MvPolynomial.rename (R := K) eqv) := by
      apply MvPolynomial.algHom_ext; intro x; simp [ψ_alg, bVY]
    rw [hcomp]
    exact (algebraicIndependent_iff_injective_aeval.mp hPF.1).comp
      (MvPolynomial.rename_injective eqv eqv.injective)
  have hψ_range : ψ_alg.range = (V_all.sup Y).subalgebra := by
    rw [MvPolynomial.aeval_range (R := K), QuotGradedSubspace.subalgebra, ← hspan_ι]
    apply le_antisymm
    · exact Algebra.adjoin_mono Submodule.subset_span
    · refine Algebra.adjoin_le ?_
      change (Submodule.span K (Set.range (fun x : ι => U'.quotMap (polyFn x))) : Set U'.quotRing) ⊆
        (Algebra.adjoin K (Set.range (fun x : ι => U'.quotMap (polyFn x)))).toSubmodule
      exact Submodule.span_le.mpr Algebra.subset_adjoin
  -- Transfer primality from `MvPolynomial ι K` to `U'.quotRing` via `hPF.2.1`!
  have hPrime_transfer : ∀ (I : Ideal (MvPolynomial ι K)), I.IsPrime →
      (I.map ψ_alg.toRingHom).IsPrime := by
    intro I hI
    let eSub : MvPolynomial ι K ≃ₐ[K] (V_all.sup Y).subalgebra :=
      (AlgEquiv.ofInjective ψ_alg hψ_inj).trans (Subalgebra.equivOfEq _ _ hψ_range)
    have hmap_eq : I.map ψ_alg.toRingHom =
        (I.map eSub.toRingEquiv.toRingHom).map (V_all.sup Y).subalgebra.val := by
      apply le_antisymm
      · rw [Ideal.map_le_iff_le_comap]
        intro x hx
        exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hx)
      · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
        intro x hx
        exact Ideal.mem_map_of_mem _ hx
    rw [hmap_eq]
    exact (hPF.2.1 (I.map eSub.toRingEquiv.toRingHom) (Ideal.map_isPrime_of_equiv eSub.toRingEquiv)).1
  -- Extract `H_poly s : MvPolynomial ιA K` for each `s : Fin β` and `F_poly : MvPolynomial ι K`.
  let wA : ιA → ℕ := Option.elim' 1 (fun p => ((bX p.1).deg p.2).val + 1)
  let wy : Fin r → ℕ := fun j => (bY.deg (ey j).1).val + 1
  let ww : Fin q → ℕ := fun j => (bY.deg (ew j).1).val + 1
  let wAll : ι → ℕ := Sum.elim (Sum.elim wA wy) ww
  have hwAll_eq : ∀ x : ι, wAll x = (degFn x).val + 1 := by
    rintro ((xA | j) | j)
    · cases xA <;> rfl
    · rfl
    · rfl
  have hψ_hom_gen : ∀ x : ι, IsQuotForm U' (wAll x) (U'.quotMap (polyFn x)) := fun x => by
    rw [hwAll_eq x]; exact ⟨polyFn x, hpoly_hom x, rfl⟩
  have hAlgInd_ι : AlgebraicIndependent K (fun x : ι => U'.quotMap (polyFn x)) :=
    algebraicIndependent_iff_injective_aeval.mpr hψ_inj
  -- Helper: pull back `Htilde s ∈ (Z1.sup (X' s)).subalgebra` into `MvPolynomial ιA K`
  have hH_pull : ∀ s : Fin β, ∃ Hs : MvPolynomial ιA K,
      ψ_alg (MvPolynomial.rename (Sum.inl ∘ Sum.inl) Hs) = Htilde s ∧
      Hs.IsWeightedHomogeneous wA d ∧
      Irreducible Hs ∧
      ¬ MvPolynomial.X none ∣ Hs ∧
      (∀ v ∈ Hs.vars, v = none ∨ ∃ j, v = some ⟨s, j⟩) := by
    intro s
    have hsub_s : (Z1.sup (X' s)).subalgebra ≤
        (MvPolynomial.aeval (R := K) (fun v : ιA =>
          if v = none ∨ ∃ j, v = some ⟨s, j⟩ then U'.quotMap (polyFn (Sum.inl (Sum.inl v))) else 0)).range := by
      rw [QuotGradedSubspace.subalgebra]
      refine Algebra.adjoin_le ?_
      intro x hx
      change x ∈ ⨆ i : Fin e, Z1.piece i ⊔ (X' s).piece i at hx
      have hle_span : (⨆ i : Fin e, Z1.piece i ⊔ (X' s).piece i) ≤
          ((MvPolynomial.aeval (R := K) (fun v : ιA =>
            if v = none ∨ ∃ j, v = some ⟨s, j⟩ then U'.quotMap (polyFn (Sum.inl (Sum.inl v))) else 0)).range).toSubmodule := by
        refine iSup_le fun i => sup_le ?_ ?_
        · rw [hZ1_piece i]
          split_ifs with hi
          · refine Submodule.span_le.mpr ?_
            rintro _ rfl
            exact ⟨MvPolynomial.X none, by simp [polyFn, hLz1_eq]⟩
          · exact bot_le
        · have h1 : (X' s).piece i ≤ (X' s).toSubmodule := le_iSup (X' s).piece i
          rw [← (bX s).span_eq] at h1
          refine le_trans h1 (Submodule.span_le.mpr ?_)
          rintro _ ⟨j, rfl⟩
          exact ⟨MvPolynomial.X (some ⟨s, j⟩), by
            simp [polyFn, show (∃ j' : Fin (sz s), (some ⟨s, j⟩ : ιA) = some ⟨s, j'⟩) from ⟨j, rfl⟩]⟩
      exact hle_span hx
    rcases hsub_s (hH_mem s) with ⟨P0, hP0⟩
    -- Replace variables outside `{none} ∪ {some ⟨s, j⟩}` by `0` in `P0`.
    let Hs : MvPolynomial ιA K :=
      MvPolynomial.aeval (fun v : ιA =>
        if v = none ∨ ∃ j, v = some ⟨s, j⟩ then MvPolynomial.X v else 0) P0
    have hHs_vars : ∀ v ∈ Hs.vars, v = none ∨ ∃ j, v = some ⟨s, j⟩ := by
      intro v hv
      rcases bs_mem_vars_iff.mp hv with ⟨mon, hmon, hvm⟩
      by_contra hnot
      have hcoeff0 : Hs.coeff mon = 0 := by
        dsimp only [Hs]
        rw [P0.as_sum, map_sum, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun m0 _ => ?_
        rw [MvPolynomial.aeval_monomial, Finsupp.prod]
        by_cases hgood : ∀ u ∈ m0.support, u = none ∨ ∃ j, u = some ⟨s, j⟩
        · have hprod : (∏ u ∈ m0.support,
              (if u = none ∨ ∃ j, u = some ⟨s, j⟩ then (MvPolynomial.X u : MvPolynomial ιA K) else 0) ^ m0 u) =
              ∏ u ∈ m0.support, (MvPolynomial.X u : MvPolynomial ιA K) ^ m0 u :=
            Finset.prod_congr rfl fun u hu => by simp [hgood u hu]
          rw [hprod]
          have hmon_eq : algebraMap K (MvPolynomial ιA K) (P0.coeff m0) *
              ∏ u ∈ m0.support, (MvPolynomial.X u : MvPolynomial ιA K) ^ m0 u =
              MvPolynomial.monomial m0 (P0.coeff m0) := by
            rw [MvPolynomial.monomial_eq, Finsupp.prod]; rfl
          rw [hmon_eq, MvPolynomial.coeff_monomial]
          split_ifs with heq
          · exfalso; exact hnot (hgood v (heq ▸ hvm))
          · rfl
        · push Not at hgood
          rcases hgood with ⟨u, hu_supp, hu_bad⟩
          have hnot_or : ¬ (u = none ∨ ∃ j, u = some ⟨s, j⟩) := by
            rintro (rfl | ⟨j, rfl⟩)
            · exact hu_bad.1 rfl
            · exact hu_bad.2 j rfl
          have hpow0 : (if u = none ∨ ∃ j, u = some ⟨s, j⟩ then
              (MvPolynomial.X u : MvPolynomial ιA K) else 0) ^ m0 u = 0 := by
            rw [if_neg hnot_or, zero_pow (Finsupp.mem_support_iff.mp hu_supp)]
          rw [Finset.prod_eq_zero hu_supp hpow0, mul_zero]
          rfl
      exact MvPolynomial.mem_support_iff.mp hmon hcoeff0
    have hHs_eq : ψ_alg (MvPolynomial.rename (Sum.inl ∘ Sum.inl) Hs) = Htilde s := by
      rw [← hP0]
      change MvPolynomial.aeval _ (MvPolynomial.rename (Sum.inl ∘ Sum.inl)
        (MvPolynomial.aeval _ P0)) = MvPolynomial.aeval _ P0
      have hcomp : ((MvPolynomial.aeval (R := K) (fun x : ι => U'.quotMap (polyFn x))).comp
          (MvPolynomial.rename (R := K) (Sum.inl ∘ Sum.inl : ιA → ι))).comp
          (MvPolynomial.aeval (R := K) (fun v : ιA =>
            if v = none ∨ ∃ j, v = some ⟨s, j⟩ then MvPolynomial.X v else 0)) =
          MvPolynomial.aeval (R := K) (fun v : ιA =>
            if v = none ∨ ∃ j, v = some ⟨s, j⟩ then U'.quotMap (polyFn (Sum.inl (Sum.inl v))) else 0) := by
        apply MvPolynomial.algHom_ext
        intro v
        simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
        split_ifs <;> simp
      exact AlgHom.congr_fun hcomp P0
    have hHs_hom_all : (MvPolynomial.rename (R := K) (Sum.inl ∘ Sum.inl : ιA → ι) Hs).IsWeightedHomogeneous wAll d :=
      bs_isWeightedHomogeneous_of_aeval_isQuotForm hAlgInd_ι hψ_hom_gen _ (hHs_eq.symm ▸ hH_hom s)
    have hHs_hom : Hs.IsWeightedHomogeneous wA d := by
      intro m hm
      have hm' : (MvPolynomial.rename (R := K) (Sum.inl ∘ Sum.inl : ιA → ι) Hs).coeff
          (Finsupp.mapDomain (Sum.inl ∘ Sum.inl) m) ≠ 0 := by
        rwa [MvPolynomial.coeff_rename_mapDomain _ (Sum.inl_injective.comp Sum.inl_injective)]
      have hw := hHs_hom_all hm'
      rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)] at hw
      simpa [Finsupp.weight_apply, wAll] using hw
    have hHs_irred : Irreducible Hs := by
      have hinjA : Function.Injective (ψ_alg.comp (MvPolynomial.rename (R := K) (Sum.inl ∘ Sum.inl : ιA → ι))) :=
        hψ_inj.comp (MvPolynomial.rename_injective _ (Sum.inl_injective.comp Sum.inl_injective))
      constructor
      · intro hu
        exact (hH_irred s).not_isUnit
          (hHs_eq ▸ hu.map (ψ_alg.comp (MvPolynomial.rename (R := K) (Sum.inl ∘ Sum.inl : ιA → ι))))
      · intro a b hab
        have hmul : Htilde s = ψ_alg (MvPolynomial.rename (Sum.inl ∘ Sum.inl) a) *
            ψ_alg (MvPolynomial.rename (Sum.inl ∘ Sum.inl) b) := by
          rw [← hHs_eq, hab, map_mul, map_mul]
        rcases (hH_irred s).isUnit_or_isUnit hmul with ha | hb
        · left
          rcases (isUnit_quotRing_iff U' _).mp ha with ⟨c, hc0, hceq⟩
          have haC : a = MvPolynomial.C c := hinjA (by
            change ψ_alg (MvPolynomial.rename (Sum.inl ∘ Sum.inl) a) =
              ψ_alg (MvPolynomial.rename (Sum.inl ∘ Sum.inl) (MvPolynomial.C c))
            rw [← hceq, MvPolynomial.rename_C, MvPolynomial.aeval_C])
          rw [haC]; exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C
        · right
          rcases (isUnit_quotRing_iff U' _).mp hb with ⟨c, hc0, hceq⟩
          have hbC : b = MvPolynomial.C c := hinjA (by
            change ψ_alg (MvPolynomial.rename (Sum.inl ∘ Sum.inl) b) =
              ψ_alg (MvPolynomial.rename (Sum.inl ∘ Sum.inl) (MvPolynomial.C c))
            rw [← hceq, MvPolynomial.rename_C, MvPolynomial.aeval_C])
          rw [hbC]; exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C
    have hHs_nz : ¬ MvPolynomial.X none ∣ Hs := by
      rintro ⟨Q, hQ⟩
      apply hH_nz1 s
      refine ⟨ψ_alg (MvPolynomial.rename (Sum.inl ∘ Sum.inl) Q), ?_⟩
      rw [← hHs_eq, hQ, map_mul, map_mul]
      simp [ψ_alg, polyFn, hLz1_eq]
    exact ⟨Hs, hHs_eq, hHs_hom, hHs_irred, hHs_nz, hHs_vars⟩
  choose H_poly hH_eq hH_wh hH_pirr hH_pnz hH_pvars using hH_pull
  -- Pull back `F ∈ (V_all.sup Y).subalgebra` into `MvPolynomial ι K`.
  have hF_in_range : F ∈ ψ_alg.range := by rwa [hψ_range]
  rcases hF_in_range with ⟨F_poly, hF_eq⟩
  change ψ_alg F_poly = F at hF_eq
  have hF_wh : F_poly.IsWeightedHomogeneous wAll m :=
    bs_isWeightedHomogeneous_of_aeval_isQuotForm hAlgInd_ι hψ_hom_gen F_poly (hF_eq.symm ▸ hF_hom)
  have hF_pirr : Irreducible F_poly := by
    constructor
    · intro hu; exact hF_irred.not_isUnit (hF_eq ▸ hu.map ψ_alg)
    · intro a b hab
      have hmul : F = ψ_alg a * ψ_alg b := by rw [← hF_eq, hab, map_mul]
      rcases hF_irred.isUnit_or_isUnit hmul with ha | hb
      · left
        rcases (isUnit_quotRing_iff U' _).mp ha with ⟨c, hc0, hceq⟩
        have haC : a = MvPolynomial.C c := hψ_inj (by rw [← hceq]; simp [ψ_alg])
        rw [haC]; exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C
      · right
        rcases (isUnit_quotRing_iff U' _).mp hb with ⟨c, hc0, hceq⟩
        have hbC : b = MvPolynomial.C c := hψ_inj (by rw [← hceq]; simp [ψ_alg])
        rw [hbC]; exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C
  -- Split on whether any degree-`d` variable `Sum.inr l₀` appears in `F_poly.vars`.
  by_cases hHasW : ∃ l₀ : Fin q, Sum.inr l₀ ∈ F_poly.vars
  · rcases hHasW with ⟨l₀, hl₀_var⟩
    -- Since `wAll (Sum.inr l₀) = d` and `F_poly` is weighted-homogeneous of weight `m ≤ d`,
    -- `F_poly = C c₀ * X (Sum.inr l₀) + P_rest` with `c₀ ≠ 0` and `Sum.inr l₀ ∉ P_rest.vars`!
    rcases bs_mem_vars_iff.mp hl₀_var with ⟨mon₀, hmon₀_supp, hl₀_supp⟩
    have hmon₀_w : Finsupp.weight wAll mon₀ = m := hF_wh (MvPolynomial.mem_support_iff.mp hmon₀_supp)
    have hwl₀ : wAll (Sum.inr l₀) = d := (Finset.mem_filter.mp (ew l₀).2).2
    have hmon₀_eq : mon₀ = Finsupp.single (Sum.inr l₀) 1 := by
      have hpos : 1 ≤ mon₀ (Sum.inr l₀) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hl₀_supp)
      have hsum_w : ∑ x ∈ mon₀.support, mon₀ x * wAll x = m := by
        simpa [Finsupp.weight_apply, Finsupp.sum] using hmon₀_w
      have hsingle : mon₀ (Sum.inr l₀) * d ≤ m := by
        rw [← hwl₀, ← hsum_w]
        exact Finset.single_le_sum (f := fun x => mon₀ x * wAll x) (fun _ _ => Nat.zero_le _) hl₀_supp
      have hcoeff1 : mon₀ (Sum.inr l₀) = 1 := by nlinarith
      ext x
      by_cases hx : x = Sum.inr l₀
      · subst hx; rw [Finsupp.single_eq_same, hcoeff1]
      · rw [Finsupp.single_eq_of_ne hx]
        by_contra hne0
        have hx_supp : x ∈ mon₀.support := Finsupp.mem_support_iff.mpr hne0
        have hwx_pos : 1 ≤ wAll x := by rw [hwAll_eq x]; omega
        have hpair : mon₀ (Sum.inr l₀) * wAll (Sum.inr l₀) + mon₀ x * wAll x ≤ m := by
          rw [← hsum_w]
          have hsub : ({Sum.inr l₀, x} : Finset ι) ⊆ mon₀.support := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hl₀_supp
            · rw [Finset.mem_singleton.mp hz']; exact hx_supp
          have hle := Finset.sum_le_sum_of_subset (f := fun z => mon₀ z * wAll z) hsub
          rwa [Finset.sum_pair (Ne.symm hx)] at hle
        have hx_pos : 1 ≤ mon₀ x := Nat.pos_of_ne_zero hne0
        nlinarith
    let c₀ : K := F_poly.coeff (Finsupp.single (Sum.inr l₀) 1)
    have hc₀ : c₀ ≠ 0 := by dsimp only [c₀]; rw [← hmon₀_eq]; exact MvPolynomial.mem_support_iff.mp hmon₀_supp
    let P_rest : MvPolynomial ι K := F_poly - MvPolynomial.C c₀ * MvPolynomial.X (Sum.inr l₀)
    have hPrest_vars : Sum.inr l₀ ∉ P_rest.vars := by
      intro hmem
      rcases bs_mem_vars_iff.mp hmem with ⟨mon, hmon_supp, hl₀_m⟩
      have hmon_ne : mon ≠ Finsupp.single (Sum.inr l₀) 1 := by
        intro heq
        subst heq
        have hc : P_rest.coeff (Finsupp.single (Sum.inr l₀) 1) = 0 := by
          simp [P_rest, c₀, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X']
        exact (MvPolynomial.mem_support_iff.mp hmon_supp) hc
      have hmon_F : F_poly.coeff mon ≠ 0 := by
        intro h0
        apply MvPolynomial.mem_support_iff.mp hmon_supp
        simp [P_rest, h0, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X', hmon_ne.symm]
      have hmon_w : Finsupp.weight wAll mon = m := hF_wh hmon_F
      have hsum_w : ∑ x ∈ mon.support, mon x * wAll x = m := by
        simpa [Finsupp.weight_apply, Finsupp.sum] using hmon_w
      have hpos : 1 ≤ mon (Sum.inr l₀) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hl₀_m)
      have hsingle : mon (Sum.inr l₀) * d ≤ m := by
        rw [← hwl₀, ← hsum_w]
        exact Finset.single_le_sum (f := fun x => mon x * wAll x) (fun _ _ => Nat.zero_le _) hl₀_m
      have hcoeff1 : mon (Sum.inr l₀) = 1 := by nlinarith
      apply hmon_ne
      ext x
      by_cases hx : x = Sum.inr l₀
      · subst hx; rw [Finsupp.single_eq_same, hcoeff1]
      · rw [Finsupp.single_eq_of_ne hx]
        by_contra hne0
        have hx_supp : x ∈ mon.support := Finsupp.mem_support_iff.mpr hne0
        have hwx_pos : 1 ≤ wAll x := by rw [hwAll_eq x]; omega
        have hpair : mon (Sum.inr l₀) * wAll (Sum.inr l₀) + mon x * wAll x ≤ m := by
          rw [← hsum_w]
          have hsub : ({Sum.inr l₀, x} : Finset ι) ⊆ mon.support := by
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hl₀_m
            · rw [Finset.mem_singleton.mp hz']; exact hx_supp
          have hle := Finset.sum_le_sum_of_subset (f := fun z => mon z * wAll z) hsub
          rwa [Finset.sum_pair (Ne.symm hx)] at hle
        have hx_pos : 1 ≤ mon x := Nat.pos_of_ne_zero hne0
        nlinarith
    have hF_split : F_poly = MvPolynomial.C c₀ * MvPolynomial.X (Sum.inr l₀) + P_rest := by
      simp [P_rest]
    -- Every `s : Fin β` gives a prime ideal `(Htilde s, F)`!
    have hall_prime : ∀ s : Fin β, (Ideal.span ({Htilde s, F} : Set U'.quotRing)).IsPrime := by
      intro s
      let Hs_all : MvPolynomial ι K := MvPolynomial.rename (Sum.inl ∘ Sum.inl) (H_poly s)
      have hHs_vars : Sum.inr l₀ ∉ Hs_all.vars := by
        intro hv
        have hsub := MvPolynomial.vars_rename (Sum.inl ∘ Sum.inl : ιA → ι) (H_poly s) hv
        rcases Finset.mem_image.mp hsub with ⟨_, _, heq⟩
        exact Sum.inl_ne_inr heq
      have hHs_irred_all : Irreducible Hs_all := by
        have hP0 : (Ideal.span ({H_poly s} : Set (MvPolynomial ιA K))).IsPrime :=
          (Ideal.span_singleton_prime (hH_pirr s).ne_zero).mpr (hH_pirr s).prime
        have hP1 := bs_isPrime_map_rename_inl (β := Fin r) _ hP0
        have hP2 := bs_isPrime_map_rename_inl (β := Fin q) _ hP1
        rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton] at hP2
        dsimp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hP2
        have hEq : MvPolynomial.rename (R := K) (Sum.inl : ιA ⊕ Fin r → ι)
            (MvPolynomial.rename (R := K) (Sum.inl : ιA → ιA ⊕ Fin r) (H_poly s)) = Hs_all := by
          simp [Hs_all]
        rw [hEq] at hP2
        have hne : Hs_all ≠ 0 := fun h0 => (hH_pirr s).ne_zero <|
          MvPolynomial.rename_injective (Sum.inl ∘ Sum.inl : ιA → ι)
            (Sum.inl_injective.comp Sum.inl_injective) (by simpa [Hs_all] using h0)
        exact ((Ideal.span_singleton_prime hne).mp hP2).irreducible
      have hI_prime : (Ideal.span ({Hs_all, F_poly} : Set (MvPolynomial ι K))).IsPrime := by
        rw [hF_split]
        exact bs_isPrime_linear_elim hc₀ hPrest_vars hHs_vars hHs_irred_all
      have hmap := hPrime_transfer _ hI_prime
      rw [Ideal.map_span, Set.image_pair] at hmap
      simpa [Hs_all, hH_eq s, hF_eq] using hmap
    have hempty : S_bad = ∅ := by
      ext s
      simp only [Finset.notMem_empty, iff_false]
      intro hs
      exact hS_bad s hs (hall_prime s)
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  · -- Subcase 2: No `Sum.inr l` appears in `F_poly.vars`, so `F_poly = rename Sum.inl P`!
    push Not at hHasW
    let P : MvPolynomial (ιA ⊕ Fin r) K :=
      MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun _ : Fin q => (0 : MvPolynomial (ιA ⊕ Fin r) K))) F_poly
    have hP_rename : MvPolynomial.rename (R := K) Sum.inl P = F_poly := by
      dsimp only [P]
      conv_lhs => rw [F_poly.as_sum]
      conv_rhs => rw [F_poly.as_sum]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun mon hmon => ?_
      rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, map_mul,
        AlgHom.commutes, MvPolynomial.algebraMap_eq, Finsupp.prod, map_prod, Finsupp.prod]
      congr 1
      refine Finset.prod_congr rfl fun v hv => ?_
      cases v with
      | inl a => simp
      | inr l =>
        exfalso
        exact hHasW l (bs_mem_vars_iff.mpr ⟨mon, hmon, hv⟩)
    have hP_wh : P.IsWeightedHomogeneous (Sum.elim wA wy) m := by
      intro mon hmon
      have hmon' : F_poly.coeff (Finsupp.mapDomain Sum.inl mon) ≠ 0 := by
        rw [← hP_rename, MvPolynomial.coeff_rename_mapDomain _ Sum.inl_injective]
        exact hmon
      have hw := hF_wh hmon'
      rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)] at hw
      simpa [Finsupp.weight_apply, wAll] using hw
    have hP_irred : Irreducible P := by
      constructor
      · intro hu; exact hF_pirr.not_isUnit (hP_rename ▸ hu.map (MvPolynomial.rename (R := K) Sum.inl))
      · intro a b hab
        have hmul : F_poly = MvPolynomial.rename (R := K) Sum.inl a *
            MvPolynomial.rename (R := K) Sum.inl b := by rw [← hP_rename, hab, map_mul]
        rcases hF_pirr.isUnit_or_isUnit hmul with ha | hb
        · left
          have ha_deg : (MvPolynomial.rename (R := K) (Sum.inl : ιA ⊕ Fin r → ι) a).totalDegree = 0 := by
            rcases isUnit_iff_exists_inv.mp ha with ⟨inv, hinv⟩
            have hne1 : MvPolynomial.rename (R := K) (Sum.inl : ιA ⊕ Fin r → ι) a ≠ 0 := ha.ne_zero
            have hne2 : inv ≠ 0 := fun h0 => by simp [h0] at hinv
            have htd := MvPolynomial.totalDegree_mul_of_isDomain hne1 hne2
            rw [hinv, MvPolynomial.totalDegree_one] at htd
            omega
          have haC : a = MvPolynomial.C (a.coeff 0) := by
            apply MvPolynomial.rename_injective (Sum.inl : ιA ⊕ Fin r → ι) Sum.inl_injective
            rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ha_deg, MvPolynomial.rename_C]
            congr 1
            simpa [Finsupp.mapDomain_zero] using
              (MvPolynomial.coeff_rename_mapDomain (Sum.inl : ιA ⊕ Fin r → ι) Sum.inl_injective a 0)
          rw [haC]
          have hc0 : a.coeff 0 ≠ 0 := fun h0 => ha.ne_zero (by rw [haC, h0, map_zero, map_zero])
          exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C
        · right
          have hb_deg : (MvPolynomial.rename (R := K) (Sum.inl : ιA ⊕ Fin r → ι) b).totalDegree = 0 := by
            rcases isUnit_iff_exists_inv.mp hb with ⟨inv, hinv⟩
            have hne1 : MvPolynomial.rename (R := K) (Sum.inl : ιA ⊕ Fin r → ι) b ≠ 0 := hb.ne_zero
            have hne2 : inv ≠ 0 := fun h0 => by simp [h0] at hinv
            have htd := MvPolynomial.totalDegree_mul_of_isDomain hne1 hne2
            rw [hinv, MvPolynomial.totalDegree_one] at htd
            omega
          have hbC : b = MvPolynomial.C (b.coeff 0) := by
            apply MvPolynomial.rename_injective (Sum.inl : ιA ⊕ Fin r → ι) Sum.inl_injective
            rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hb_deg, MvPolynomial.rename_C]
            congr 1
            simpa [Finsupp.mapDomain_zero] using
              (MvPolynomial.coeff_rename_mapDomain (Sum.inl : ιA ⊕ Fin r → ι) Sum.inl_injective b 0)
          rw [hbC]
          have hc0 : b.coeff 0 ≠ 0 := fun h0 => hb.ne_zero (by rw [hbC, h0, map_zero, map_zero])
          exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C
    have hP_notA : ∃ j : Fin r, Sum.inr j ∈ P.vars := by
      by_contra hall
      push Not at hall
      apply hF_notA
      -- Every variable in `P.vars` is `Sum.inl v` (`v : ιA`), so `F = ψ_alg (rename Sum.inl P) ∈ V_all.subalgebra`!
      rw [← hF_eq, ← hP_rename, P.as_sum, map_sum, map_sum]
      refine sum_mem fun mon hmon => ?_
      rw [MvPolynomial.rename_monomial, MvPolynomial.aeval_monomial, Finsupp.prod_mapDomain_index
        (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      refine mul_mem (algebraMap_mem _ _) (prod_mem fun v hv => pow_mem ?_ _)
      rcases v with vA | j
      · refine Algebra.subset_adjoin ?_
        cases vA with
        | none =>
          exact Submodule.mem_iSup_of_mem ⟨0, by omega⟩ (Submodule.mem_sup_left (by
            rw [hZ1_piece ⟨0, by omega⟩, if_pos rfl]
            change U'.quotMap Lz1 ∈ Submodule.span K ({z₁} : Set U'.quotRing)
            rw [hLz1_eq]
            exact Submodule.subset_span (Set.mem_singleton z₁)))
        | some p =>
          exact Submodule.mem_iSup_of_mem ((bX p.1).deg p.2)
            (Submodule.mem_sup_right (Submodule.mem_iSup_of_mem p.1 ((bX p.1).mem_piece p.2)))
      · exfalso; exact hall j (bs_mem_vars_iff.mpr ⟨mon, hmon, hv⟩)
    have hS_bad_Ay : ∀ s ∈ S_bad,
        ¬ (Ideal.span ({MvPolynomial.rename (R := K) Sum.inl (H_poly s), P} :
          Set (MvPolynomial (ιA ⊕ Fin r) K))).IsPrime := by
      intro s hs hprime
      have hprime_all := bs_isPrime_map_rename_inl (β := Fin q) _ hprime
      rw [Ideal.map_span, Set.image_pair] at hprime_all
      have hEq1 : MvPolynomial.rename (R := K) (Sum.inl : ιA ⊕ Fin r → ι)
            (MvPolynomial.rename (R := K) (Sum.inl : ιA → ιA ⊕ Fin r) (H_poly s)) =
          MvPolynomial.rename (R := K) ((Sum.inl : ιA ⊕ Fin r → ι) ∘ (Sum.inl : ιA → ιA ⊕ Fin r)) (H_poly s) := by
        simp [MvPolynomial.rename_rename]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hprime_all
      rw [hEq1, hP_rename] at hprime_all
      have hmap := hPrime_transfer _ hprime_all
      rw [Ideal.map_span, Set.image_pair] at hmap
      have hmap' : (Ideal.span ({Htilde s, F} : Set U'.quotRing)).IsPrime := by
        simpa [hH_eq s, hF_eq] using hmap
      exact hS_bad s hs hmap'
    have hwA_pos : ∀ v : ιA, 1 ≤ wA v ∧ wA v < d := by
      intro v
      cases v with
      | none => dsimp only [wA]; exact ⟨le_rfl, hd⟩
      | some p => dsimp only [wA]; exact ⟨Nat.succ_pos _, hbX_lt_d p.1 p.2⟩
    have hwy_pos : ∀ j : Fin r, 1 ≤ wy j ∧ wy j < d := fun j =>
      ⟨Nat.succ_pos _, (Finset.mem_filter.mp (ey j).2).2⟩
    exact disjoint_block_nonprime_bound hd hd3 hm1 hmd sz wA rfl hwA_pos wy hwy_pos
      H_poly hH_wh hH_pirr hH_pnz hH_pvars P hP_wh hP_irred hP_notA S_bad hS_bad_Ay

/-! ## 2. Theorem 6.7: Unified Pairwise Dichotomy in `R'_θ` (`§6.3`) -/

/-- `Submodule.span K (symmDiffSet T₁ T₂)` is finite-dimensional in any UFD quotient ring. -/
lemma bs_symmDiffSet_fd {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} [IsDomain U.quotRing] [UniqueFactorizationMonoid U.quotRing]
    {T₁ T₂ : U.quotRing} (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) :
    FiniteDimensional K (Submodule.span K (symmDiffSet T₁ T₂)) := by
  classical
  letI : StrongNormalizationMonoid U.quotRing := UniqueFactorizationMonoid.strongNormalizationMonoid
  letI : NormalizedGCDMonoid U.quotRing := UniqueFactorizationMonoid.toNormalizedGCDMonoid U.quotRing
  let F : Finset U.quotRing :=
    (UniqueFactorizationMonoid.normalizedFactors T₁).toFinset ∪
    (UniqueFactorizationMonoid.normalizedFactors T₂).toFinset
  have hle : Submodule.span K (symmDiffSet T₁ T₂) ≤ Submodule.span K (F : Set U.quotRing) := by
    refine Submodule.span_le.mpr fun q hq => ?_
    rcases hq with ⟨hq_irr, n, hn⟩
    have hn0 : n ≠ 0 := by rintro rfl; exact hn (by simp)
    have hqn : q ∣ q ^ n := dvd_pow_self q hn0
    have hdvd : q ∣ T₁ ∨ q ∣ T₂ := by
      by_cases h1 : q ^ n ∣ T₁
      · exact Or.inl (hqn.trans h1)
      · exact Or.inr (hqn.trans (by tauto))
    have hmem_F : ∃ p ∈ F, Associated q p := by
      rcases hdvd with h1 | h2
      · rcases UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hT₁ hq_irr h1 with ⟨p, hp, hass⟩
        exact ⟨p, Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hp), hass⟩
      · rcases UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hT₂ hq_irr h2 with ⟨p, hp, hass⟩
        exact ⟨p, Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hp), hass⟩
    rcases hmem_F with ⟨p, hpF, ⟨u, hu⟩⟩
    rcases (isUnit_quotRing_iff U u.val).mp u.isUnit with ⟨c, hc0, hceq⟩
    have hq_eq : q = c⁻¹ • p := by
      rw [← hu, ← hceq]
      rw [show c⁻¹ • (q * algebraMap K U.quotRing c) =
          algebraMap K U.quotRing c⁻¹ * (q * algebraMap K U.quotRing c) from
        Algebra.smul_def c⁻¹ (q * algebraMap K U.quotRing c)]
      rw [mul_comm q, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
    rw [hq_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hpF)
  haveI : FiniteDimensional K (Submodule.span K (F : Set U.quotRing)) :=
    FiniteDimensional.span_of_finite K F.finite_toSet
  exact Submodule.finiteDimensional_of_le hle

/-- Every nonzero homogeneous form `F` of degree `1 ≤ degF ≤ m` in a UFD quotient ring factors
as a product of `≤ m` elements of any `K`-submodule `W` containing all irreducible divisors of `F`. -/
lemma bs_form_prod_of_irred_factors {K : Type} [Field K] {N e degF m : ℕ}
    {U : GradedSubspace K N e} [IsDomain U.quotRing] [UniqueFactorizationMonoid U.quotRing]
    (hdeg1 : 1 ≤ degF) (hdegm : degF ≤ m)
    (W : Submodule K U.quotRing) {F : U.quotRing}
    (hF0 : F ≠ 0) (hF_hom : IsQuotForm U degF F)
    (hFac : ∀ Q : U.quotRing, Irreducible Q → Q ∣ F → Q ∈ W) :
    ∃ L : List U.quotRing, L.length ≤ m ∧ (∀ p ∈ L, p ∈ W) ∧ L.prod = F := by
  classical
  letI : StrongNormalizationMonoid U.quotRing := UniqueFactorizationMonoid.strongNormalizationMonoid
  letI : NormalizedGCDMonoid U.quotRing := UniqueFactorizationMonoid.toNormalizedGCDMonoid U.quotRing
  let M : Multiset U.quotRing := UniqueFactorizationMonoid.normalizedFactors F
  rcases UniqueFactorizationMonoid.prod_normalizedFactors hF0 with ⟨u, hu⟩
  rcases (isUnit_quotRing_iff U u.val).mp u.isUnit with ⟨c, hc0, hceq⟩
  let L0 : List U.quotRing := M.toList
  have hL0_prod : c • L0.prod = F := by
    have h1 : M.prod = L0.prod := by simp [L0]
    rw [← hu, h1, ← hceq]
    rw [show c • L0.prod = algebraMap K U.quotRing c * L0.prod from Algebra.smul_def c L0.prod, mul_comm]
  have hL0_mem : ∀ q ∈ L0, Irreducible q ∧ q ∣ F := fun q hq => by
    have hqM : q ∈ M := Multiset.mem_toList.mp hq
    have hirr : Irreducible q := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hqM
    have hdvd : q ∣ F := (Multiset.dvd_prod hqM).trans (by rw [← hu]; exact dvd_mul_right _ _)
    exact ⟨hirr, hdvd⟩
  have hL0_len : L0.length ≤ degF := by
    have hdeg_ex : ∀ q ∈ L0, ∃ dq, 1 ≤ dq ∧ IsQuotForm U dq q := by
      intro q hq
      rcases hL0_mem q hq with ⟨hirr, hdvd⟩
      rcases isQuotForm_of_dvd U hF_hom hF0 hdvd with ⟨dq, _, hq_hom⟩
      have hdq1 : 1 ≤ dq := by
        by_contra h0
        have hdq0 : dq = 0 := by omega
        subst hdq0
        rcases (isQuotForm_zero_iff U q).mp hq_hom with ⟨a, rfl⟩
        have ha0 : a ≠ 0 := fun ha => hirr.ne_zero (by simp [ha])
        exact hirr.not_isUnit ((isUnit_iff_ne_zero.mpr ha0).map (algebraMap K U.quotRing))
      exact ⟨dq, hdq1, hq_hom⟩
    have hprod_deg : ∀ (L : List U.quotRing), (∀ q ∈ L, ∃ dq, 1 ≤ dq ∧ IsQuotForm U dq q) →
        ∃ D, L.length ≤ D ∧ IsQuotForm U D L.prod := by
      intro L
      induction L with
      | nil => intro _; exact ⟨0, le_rfl, ⟨1, MvPolynomial.isHomogeneous_one _ _, map_one _⟩⟩
      | cons a t ih =>
        intro hL
        rcases hL a List.mem_cons_self with ⟨da, hda1, ha_hom⟩
        rcases ih (fun q hq => hL q (List.mem_cons_of_mem a hq)) with ⟨Dt, hDt, ht_hom⟩
        exact ⟨da + Dt, by simp; omega, bs_isQuotForm_mul ha_hom ht_hom⟩
    rcases hprod_deg L0 hdeg_ex with ⟨D, hlen, hD_hom⟩
    have hF_hom2 : IsQuotForm U D F := by rw [← hL0_prod]; exact bs_isQuotForm_smul c hD_hom
    have hDeq : D = degF := by
      by_contra hne
      exact hF0 (isQuotForm_eq_zero_of_ne U hne hF_hom2 hF_hom)
    omega
  cases hL0 : L0 with
  | nil =>
    exfalso
    rw [hL0, List.prod_nil] at hL0_prod
    have h0 : IsQuotForm U 0 F := by
      rw [← hL0_prod]
      exact bs_isQuotForm_smul c ⟨1, MvPolynomial.isHomogeneous_one _ _, map_one _⟩
    exact hF0 (isQuotForm_eq_zero_of_ne U (by omega) h0 hF_hom)
  | cons a t =>
    refine ⟨(c • a) :: t, by rw [List.length_cons, ← List.length_cons (a := a), ← hL0]; omega, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hpt
      · rcases hL0_mem a (by rw [hL0]; exact List.mem_cons_self) with ⟨ha_irr, ha_dvd⟩
        exact Submodule.smul_mem W c (hFac a ha_irr ha_dvd)
      · rcases hL0_mem p (by rw [hL0]; exact List.mem_cons_of_mem a hpt) with ⟨hp_irr, hp_dvd⟩
        exact hFac p hp_irr hp_dvd
    · rw [List.prod_cons, smul_mul_assoc, ← List.prod_cons, ← hL0, hL0_prod]

lemma bs_choose_lt_of_lt {a b r : ℕ} (h : (a + r).choose r < (b + r).choose r) : a < b := by
  by_contra hge
  push Not at hge
  have hle : (b + r).choose r ≤ (a + r).choose r := Nat.choose_le_choose r (by omega)
  omega

/-- Dimension of the degree-`d` part of `V_all.subalgebra` is at most `(N_all + d).choose d`. -/
lemma bs_v_all_deg_d_finrank_le {K : Type} [Field K] {N e d N_all : ℕ}
    {U' : GradedSubspace K N e} (V_all : QuotGradedSubspace U')
    (hVall_dim : vecNorm V_all.dimSeq ≤ N_all) :
    let A_d : Submodule K U'.quotRing :=
      V_all.subalgebra.toSubmodule ⊓ Submodule.span K { F : U'.quotRing | IsQuotForm U' d F }
    FiniteDimensional K A_d ∧ Module.finrank K A_d ≤ (N_all + d).choose d := by
  classical
  intro A_d
  rcases exists_basisLift U' V_all with ⟨m, b, hm⟩
  have hW_fd : FiniteDimensional K V_all.toSubmodule := by
    rw [← b.span_eq]
    exact FiniteDimensional.span_of_finite K (Set.finite_range _)
  have hW_dim : Module.finrank K V_all.toSubmodule ≤ N_all := by
    rw [← b.span_eq]
    have h1 : Module.finrank K (Submodule.span K (Set.range (fun j => U'.quotMap (b.poly j)))) = m := by
      simpa using finrank_span_eq_card b.linIndep
    rw [h1, hm]; exact hVall_dim
  let ℱ : Set U'.quotRing :=
    { F | ∃ L : List U'.quotRing, L.length ≤ d ∧ (∀ p ∈ L, p ∈ V_all.toSubmodule) ∧ L.prod = F }
  have hprod := finrank_span_products_le V_all.toSubmodule hW_dim ℱ (fun _ hf => hf)
  have hle : A_d ≤ Submodule.span K ℱ := by
    intro x ⟨hx_sub, hx_deg⟩
    have hx_hom : IsQuotForm U' d x := by
      have hsub : Submodule.span K { F : U'.quotRing | IsQuotForm U' d F } ≤
          { carrier := { F : U'.quotRing | IsQuotForm U' d F }
            add_mem' := fun ha hb => bs_isQuotForm_add ha hb
            zero_mem' := ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, map_zero _⟩
            smul_mem' := fun c _ ha => bs_isQuotForm_smul c ha : Submodule K U'.quotRing } :=
        Submodule.span_le.mpr fun _ h => h
      exact hsub hx_deg
    have hrange : (MvPolynomial.aeval (R := K) (fun j => U'.quotMap (b.poly j))).range = V_all.subalgebra := by
      rw [MvPolynomial.aeval_range (R := K), QuotGradedSubspace.subalgebra, ← b.span_eq]
      apply le_antisymm
      · exact Algebra.adjoin_mono Submodule.subset_span
      · refine Algebra.adjoin_le ?_
        change (Submodule.span K (Set.range (fun j => U'.quotMap (b.poly j))) : Set U'.quotRing) ⊆
          (Algebra.adjoin K (Set.range (fun j => U'.quotMap (b.poly j)))).toSubmodule
        exact Submodule.span_le.mpr Algebra.subset_adjoin
    have hx_rng : x ∈ (MvPolynomial.aeval (R := K) (fun j => U'.quotMap (b.poly j))).range := by
      rwa [hrange]
    rcases hx_rng with ⟨P, hP⟩
    change MvPolynomial.aeval (fun j => U'.quotMap (b.poly j)) P = x at hP
    have hx_proj : x = quotHomogComp U' d (MvPolynomial.aeval (fun j => U'.quotMap (b.poly j)) P) := by
      rw [hP, (isQuotForm_iff_quotHomogComp U' d x).mp hx_hom]
    rw [hx_proj, P.as_sum, map_sum, map_sum]
    refine Submodule.sum_mem _ fun mon hmon => ?_
    have hmon_hom : IsQuotForm U' (Finsupp.weight (fun j => (b.deg j).val + 1) mon)
        (MvPolynomial.aeval (fun j => U'.quotMap (b.poly j)) (MvPolynomial.monomial mon (P.coeff mon))) :=
      bs_aeval_isQuotForm_of_weightedHomog
        (fun j => V_all.isQuotForm (b.deg j) _ (b.mem_piece j))
        _ (MvPolynomial.isWeightedHomogeneous_monomial _ _ _ rfl)
    rw [bs_quotHomogComp_of_isQuotForm U' hmon_hom]
    split_ifs with hwm
    · rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      -- Express `∏ j ∈ mon.support, (U'.quotMap (b.poly j)) ^ (mon j)` as a list product of length `≤ d`.
      have hlen_le : ∑ j ∈ mon.support, mon j ≤ d := by
        rw [← hwm, Finsupp.weight_apply, Finsupp.sum]
        refine Finset.sum_le_sum fun j _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have hex_list : ∀ s : Finset (Fin m),
          ∃ L : List U'.quotRing, L.length = ∑ j ∈ s, mon j ∧
            (∀ p ∈ L, p ∈ V_all.toSubmodule) ∧
            L.prod = ∏ j ∈ s, (U'.quotMap (b.poly j)) ^ (mon j) := by
        intro s
        induction s using Finset.induction_on with
        | empty => exact ⟨[], by simp, by simp, by simp⟩
        | @insert a t ha ih =>
          rcases ih with ⟨Lt, hLt_len, hLt_mem, hLt_prod⟩
          refine ⟨List.replicate (mon a) (U'.quotMap (b.poly a)) ++ Lt, ?_, ?_, ?_⟩
          · rw [List.length_append, List.length_replicate, hLt_len, Finset.sum_insert ha]
          · intro p hp
            rcases List.mem_append.mp hp with hp1 | hp2
            · rw [List.eq_of_mem_replicate hp1]
              exact Submodule.mem_iSup_of_mem (b.deg a) (b.mem_piece a)
            · exact hLt_mem p hp2
          · rw [List.prod_append, List.prod_replicate, hLt_prod, Finset.prod_insert ha]
      rcases hex_list mon.support with ⟨L, hL_len, hL_mem, hL_prod⟩
      exact ⟨L, by omega, hL_mem, hL_prod⟩
    · exact zero_mem _
  haveI : FiniteDimensional K (Submodule.span K ℱ) := hprod.1
  exact ⟨Submodule.finiteDimensional_of_le hle, le_trans (Submodule.finrank_mono hle) hprod.2⟩

/-- Shared hypersurface-lifting lower bound for Theorem 6.7 (used in both Case A at `m = d`
and Case B at `m = d - 1`). -/
lemma bs_dichotomy_lift_lower_bound {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e k d m m_s N_all D'_target : ℕ} (hN : 1 ≤ N) (hd : 2 ≤ d) (hde : d ≤ e)
    (hm1 : 1 ≤ m) (hmd : m ≤ d) (hm_s : m_s ≤ N_all)
    (hOS24 : OS24Theorem) {B : StrengthFn e} (hB : IsAHSufficient e B)
    {U' : GradedSubspace K N e} {W : QuotGradedSubspace U'} (b_s : BasisLift W m_s)
    (hW : W.IsLiftedStrong (regH (strengthTrans B (degBasisVec e 1)) (vecLeDeg e d 2)))
    (H_poly : MvPolynomial (Fin m_s) K) (hH_irred : Irreducible H_poly)
    (hH_hom : IsQuotForm U' d (MvPolynomial.aeval (fun l => U'.quotMap (b_s.poly l)) H_poly))
    (C' : QuotCircuit U' k d) {i j : Fin k}
    (hH_ndvd_i : ¬ MvPolynomial.aeval (fun l => U'.quotMap (b_s.poly l)) H_poly ∣ C'.term i)
    (hH_ndvd_j : ¬ MvPolynomial.aeval (fun l => U'.quotMap (b_s.poly l)) H_poly ∣ C'.term j)
    (Tstar : ℕ) (hTstar : Tstar = (N_all + m).choose m * (D'_target + m + 1).choose m)
    (P_vec : Fin (Tstar + 1) → U'.quotRing)
    (hP_li : LinearIndependent K P_vec)
    (hP_disj : Submodule.span K (Set.range P_vec) ⊓
      Submodule.span K ({MvPolynomial.aeval (fun l => U'.quotMap (b_s.poly l)) H_poly} : Set U'.quotRing) = ⊥)
    (hP_deg : ∀ r : Fin (Tstar + 1), ∃ degP, 1 ≤ degP ∧ degP ≤ m ∧ IsQuotForm U' degP (P_vec r))
    (hP_diff : ∀ r : Fin (Tstar + 1), P_vec r ∈ symmDiffSet (C'.term i) (C'.term j))
    (hP_notW : ∀ r : Fin (Tstar + 1), P_vec r ∉ W.subalgebra)
    (hP_prime : ∀ r : Fin (Tstar + 1),
      (Ideal.span ({MvPolynomial.aeval (fun l => U'.quotMap (b_s.poly l)) H_poly, P_vec r} :
        Set U'.quotRing)).IsPrime)
    (hP_N : ∀ r : Fin (Tstar + 1), ∀ F ∈ symmDiffSet (C'.term i) (C'.term j),
      F ∉ W.subalgebra → ¬ Associated F (P_vec r) →
      F ∉ Ideal.span ({MvPolynomial.aeval (fun l => U'.quotMap (b_s.poly l)) H_poly, P_vec r} :
        Set U'.quotRing)) :
    ForGeneralOn K H_poly fun γ =>
      let φ := gradedQuotMap U' b_s γ
      φ (C'.term i) ≠ 0 ∧ φ (C'.term j) ≠ 0 ∧
      D'_target < Module.finrank K (Submodule.span K (symmDiffSet (φ (C'.term i)) (φ (C'.term j)))) := by
  classical
  have hB1_asc : IsAscending (strengthTrans B (degBasisVec e 1)) :=
    isAscending_strengthTrans hB.1 (degBasisVec e 1)
  have hW_reg1 : W.IsLiftedStrong (regH (strengthTrans B (degBasisVec e 1)) (vecLeDeg e d 1)) :=
    quotGradedSubspace_isLiftedStrong_mono
      (regPair_mono hB1_asc hB1_asc (fun _ _ => le_rfl)
        (fun l => by dsimp [vecLeDeg]; split_ifs <;> omega)).2 hW
  have hB_le_W : strengthLe B (regH (strengthTrans B (degBasisVec e 1)) (vecLeDeg e d 2)) :=
    fun δ l => le_trans (hB.1 δ (vecAdd δ (degBasisVec e 1)) (vecLe_add_left _ _) l)
      ((regPair_spec hB1_asc (vecLeDeg e d 2)).2.2.2.1 δ l)
  have hW_B : W.IsLiftedStrong B := quotGradedSubspace_isLiftedStrong_mono hB_le_W hW
  let P_sub : Submodule K U'.quotRing := Submodule.span K (Set.range P_vec)
  haveI : FiniteDimensional K P_sub := FiniteDimensional.span_of_finite K (Set.finite_range P_vec)
  have hP_rk : Module.finrank K P_sub = Tstar + 1 := by
    simpa [P_sub] using finrank_span_eq_card hP_li
  have hP_span : ∃ S : Set U'.quotRing,
      (∀ F ∈ S, ∃ dF, dF ≤ m ∧ IsQuotForm U' dF F) ∧ Submodule.span K S = P_sub :=
    ⟨Set.range P_vec, by rintro _ ⟨r, rfl⟩; rcases hP_deg r with ⟨dP, _, hdPm, hhom⟩; exact ⟨dP, hdPm, hhom⟩, rfl⟩
  have hLift := eval_lifting_hypersurface hN hd hde hmd hOS24 hB b_s hW_reg1 H_poly hH_irred
    hH_hom P_sub hP_span hP_disj
  have hU'_B : U'.IsStrong B := bs_isStrong_of_isLiftedStrong hB.1 hW_B
  have hAH' := hB.2 K N hN U' hU'_B
  haveI : IsDomain U'.quotRing := hAH'.2.1
  haveI : UniqueFactorizationMonoid U'.quotRing := hAH'.2.2.1
  have hTi_ne : C'.term i ≠ 0 := List.prod_ne_zero fun h0 => C'.factor_ne_zero i 0 h0 rfl
  have hTj_ne : C'.term j ≠ 0 := List.prod_ne_zero fun h0 => C'.factor_ne_zero j 0 h0 rfl
  have hTi_fac : ∃ L : List U'.quotRing, L.prod = C'.term i ∧
      ∀ p ∈ L, p ≠ 0 ∧ ∃ dp, dp ≤ d ∧ IsQuotForm U' dp p :=
    ⟨C'.factors i, rfl, fun p hp => ⟨C'.factor_ne_zero i p hp, C'.factor_homog i p hp⟩⟩
  have hTj_fac : ∃ L : List U'.quotRing, L.prod = C'.term j ∧
      ∀ p ∈ L, p ≠ 0 ∧ ∃ dp, dp ≤ d ∧ IsQuotForm U' dp p :=
    ⟨C'.factors j, rfl, fun p hp => ⟨C'.factor_ne_zero j p hp, C'.factor_homog j p hp⟩⟩
  have hSurv : ∀ r : Fin (Tstar + 1),
      ForGeneralOn K H_poly fun γ =>
        let φ := gradedQuotMap U' b_s γ
        let y := gradedQuotVar U' b_s γ
        φ (C'.term i) ≠ 0 ∧ φ (C'.term j) ≠ 0 ∧
        φ (P_vec r) ∉ Algebra.adjoin K ({y} : Set _) ∧
        (∀ Q : (gradedQuotSpace U' b_s γ).quotRing,
          Irreducible Q → Q ∣ φ (P_vec r) → ¬ Associated Q y →
          Q ∈ symmDiffSet (φ (C'.term i)) (φ (C'.term j))) := fun r => by
    rcases hP_deg r with ⟨dP, hdP1, hdPm, hPhom⟩
    exact targeted_quotient_survival hN hd hde hdP1 (le_trans hdPm hmd) hOS24 hB b_s hW
      H_poly hH_irred hH_hom hTi_ne hTj_ne hTi_fac hTj_fac hH_ndvd_i hH_ndvd_j
      (hP_diff r) hPhom (hP_notW r) (hP_prime r) (hP_N r)
  have hAllSurv := forGeneralOn_finset_all hH_irred (Finset.univ : Finset (Fin (Tstar + 1)))
    (fun r γ =>
      let φ := gradedQuotMap U' b_s γ
      let y := gradedQuotVar U' b_s γ
      φ (C'.term i) ≠ 0 ∧ φ (C'.term j) ≠ 0 ∧
      φ (P_vec r) ∉ Algebra.adjoin K ({y} : Set _) ∧
      (∀ Q : (gradedQuotSpace U' b_s γ).quotRing,
        Irreducible Q → Q ∣ φ (P_vec r) → ¬ Associated Q y →
        Q ∈ symmDiffSet (φ (C'.term i)) (φ (C'.term j))))
    (fun r _ => hSurv r)
  rcases forGeneralOn_and hH_irred hLift hAllSurv with ⟨g, hg, hγ⟩
  refine ⟨g, hg, fun γ hγH hγg => ?_⟩
  rcases hγ γ hγH hγg with ⟨hL, hS⟩
  let φ := gradedQuotMap U' b_s γ
  let y := gradedQuotVar U' b_s γ
  let U'' := gradedQuotSpace U' b_s γ
  have hOS3a := hOS24.2.choose_spec.choose_spec.2.2.2.1
  have hU''_B : U''.IsStrong B := (hOS3a K N e m_s hN (by omega) B hB U' W b_s hW_B γ).1
  have hAH'' := hB.2 K (N + 1) (by omega) U'' hU''_B
  haveI : IsDomain U''.quotRing := hAH''.2.1
  haveI : UniqueFactorizationMonoid U''.quotRing := hAH''.2.2.1
  have h0 := hS ⟨0, Nat.succ_pos Tstar⟩ (Finset.mem_univ _)
  refine ⟨h0.1, h0.2.1, ?_⟩
  let S_γ := symmDiffSet (φ (C'.term i)) (φ (C'.term j))
  let D_γ := Module.finrank K (Submodule.span K S_γ)
  haveI : FiniteDimensional K (Submodule.span K S_γ) := bs_symmDiffSet_fd h0.1 h0.2.1
  let W_γ : Submodule K U''.quotRing := Submodule.span K S_γ ⊔ Submodule.span K ({y} : Set U''.quotRing)
  haveI : FiniteDimensional K (Submodule.span K ({y} : Set U''.quotRing)) :=
    FiniteDimensional.span_of_finite K (Set.finite_singleton y)
  haveI : FiniteDimensional K W_γ := Submodule.finiteDimensional_sup _ _
  have hWγ_dim : Module.finrank K W_γ ≤ D_γ + 1 := by
    have hsup : Module.finrank K W_γ +
        Module.finrank K (Submodule.span K S_γ ⊓ Submodule.span K ({y} : Set U''.quotRing) : Submodule K U''.quotRing) =
        D_γ + Module.finrank K (Submodule.span K ({y} : Set U''.quotRing)) :=
      Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K S_γ) (Submodule.span K ({y} : Set U''.quotRing))
    have hy1 : Module.finrank K (Submodule.span K ({y} : Set U''.quotRing)) ≤ 1 := by
      by_cases hy0 : y = 0
      · rw [hy0, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]; exact Nat.zero_le 1
      · rw [finrank_span_singleton hy0]
    omega
  -- Every `φ (P_vec r)` is a product of `≤ m` elements of `W_γ`.
  have hImg_prod : ∀ x ∈ Set.range (fun r => φ (P_vec r)),
      ∃ L : List U''.quotRing, L.length ≤ m ∧ (∀ p ∈ L, p ∈ W_γ) ∧ L.prod = x := by
    rintro _ ⟨r, rfl⟩
    have hr := hS r (Finset.mem_univ r)
    rcases hP_deg r with ⟨dP, hdP1, hdPm, hPhom⟩
    have hφP_ne : φ (P_vec r) ≠ 0 := fun hzero => hr.2.2.1 (hzero ▸ zero_mem _)
    have hφP_hom : IsQuotForm U'' dP (φ (P_vec r)) := bs_gradedQuotMap_isQuotForm U' b_s γ hPhom
    refine bs_form_prod_of_irred_factors hdP1 hdPm W_γ hφP_ne hφP_hom fun Q hQ_irr hQdvd => ?_
    by_cases hQy : Associated Q y
    · rcases hQy with ⟨u, hu⟩
      rcases (isUnit_quotRing_iff U'' u.val).mp u.isUnit with ⟨c, hc0, hceq⟩
      have hQeq : Q = c⁻¹ • y := by
        rw [← hu, ← hceq]
        rw [show c⁻¹ • (Q * algebraMap K U''.quotRing c) =
            algebraMap K U''.quotRing c⁻¹ * (Q * algebraMap K U''.quotRing c) from
          Algebra.smul_def c⁻¹ (Q * algebraMap K U''.quotRing c)]
        rw [mul_comm Q, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
      rw [hQeq]
      exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton y)))
    · exact Submodule.mem_sup_left (Submodule.subset_span (hr.2.2.2 Q hQ_irr hQdvd hQy))
  have hMap_le : P_sub.map φ.toLinearMap = Submodule.span K (Set.range (fun r => φ (P_vec r))) := by
    rw [Submodule.map_span]
    congr 1; ext x; simp
  have hImg_rk := (finrank_span_products_le W_γ hWγ_dim _ hImg_prod).2
  rw [← hMap_le] at hImg_rk
  rw [hP_rk] at hL
  have hchoose_le : (m_s + m).choose m ≤ (N_all + m).choose m :=
    Nat.choose_le_choose m (by omega)
  have hineq : (N_all + m).choose m * (D'_target + m + 1).choose m <
      (N_all + m).choose m * (D_γ + m + 1).choose m := by
    calc (N_all + m).choose m * (D'_target + m + 1).choose m
        = Tstar := hTstar.symm
      _ < Tstar + 1 := Nat.lt_succ_self Tstar
      _ ≤ (m_s + m).choose m * Module.finrank K (P_sub.map φ.toLinearMap) := hL
      _ ≤ (N_all + m).choose m * (D_γ + 1 + m).choose m :=
          Nat.mul_le_mul hchoose_le hImg_rk
      _ = (N_all + m).choose m * (D_γ + m + 1).choose m := by ring_nf
  have hlt_ch : (D'_target + m + 1).choose m < (D_γ + m + 1).choose m :=
    lt_of_mul_lt_mul_left hineq (Nat.zero_le _)
  have hlt1 : D'_target + 1 < D_γ + 1 := by
    apply bs_choose_lt_of_lt (r := m)
    simpa [Nat.add_assoc, Nat.add_comm 1 m] using hlt_ch
  exact Nat.lt_of_succ_lt_succ hlt1

/-- **Theorem 6.7, Case A (Large Degree-`d` Symmetric Difference Span)**: When
`K_d = N_d + M_1 < finrank (span 𝒟_{ij,d})`, greedy absorption + Lemma 5.1 + Theorem 6.6 +
double counting + Theorem 6.1 + Lemma 2.4(ii) yield a bad-anchor set `E` of size
`≤ 4 * s0 + cIB d` outside which `finrank (span (φ T'_i △ φ T'_j)) > D'_target` for general
`γ ∈ Z(H_poly_s)`. -/
theorem unified_dichotomy_caseA {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e k d s0 β mY D'_target : ℕ}
    (hN : 1 ≤ N) (hd : 2 ≤ d) (hd3 : d ≤ 3) (hde : d ≤ e) (hs0 : 1 ≤ s0)
    (hOS24 : OS24Theorem) {B : StrengthFn e} (hB : IsAHSufficient e B)
    {U : GradedSubspace K N e} {Ystar : QuotGradedSubspace U} (bY : BasisLift Ystar mY)
    {ZbarMax : Fin e → ℕ}
    (θ : Fin mY → K)
    (X' : Fin β → QuotGradedSubspace (gradedQuotSpace U bY θ))
    (hX'_deg : ∀ s : Fin β, ∀ l : Fin e, d - 1 < l.val + 1 → (X' s).piece l = ⊥)
    (hU'_B : (gradedQuotSpace U bY θ).IsStrong B)
    (hz1_prime : Prime (gradedQuotVar U bY θ))
    (hDisj : ∀ l : Fin e, (z1Subspace U bY θ).piece l ⊓ (⨆ s : Fin β, (X' s).piece l) = ⊥)
    (hX'_indep : ∀ l : Fin e, iSupIndep (fun s : Fin β => (X' s).piece l))
    (hVall_col : ((z1Subspace U bY θ).sup (quotSupFamily X')).IsLiftedStrong
      (regH B (vecLtDeg e d (4 * s0))))
    (hVall_reg1 : ((z1Subspace U bY θ).sup (quotSupFamily X')).IsLiftedStrong
      (regH B (vecLeDeg e d 1)))
    (hVs_sharp : ∀ s : Fin β, ((z1Subspace U bY θ).sup (X' s)).IsLiftedStrong
      (regH (strengthTrans B (degBasisVec e 1)) (vecLeDeg e d 2)))
    (hVall_dim : vecLe ((z1Subspace U bY θ).sup (quotSupFamily X')).dimSeq
      (vecAdd (degBasisVec e 1) ZbarMax))
    (Htilde : Fin β → (gradedQuotSpace U bY θ).quotRing)
    (hH_mem : ∀ s : Fin β, Htilde s ∈ ((z1Subspace U bY θ).sup (X' s)).subalgebra)
    (hH_hom : ∀ s : Fin β, IsQuotForm (gradedQuotSpace U bY θ) d (Htilde s))
    (hH_nz1 : ∀ s : Fin β, ¬ gradedQuotVar U bY θ ∣ Htilde s)
    (hH_irred : ∀ s : Fin β, Irreducible (Htilde s))
    (C' : QuotCircuit (gradedQuotSpace U bY θ) k d)
    (hC'_col : ∀ F ∈ C'.irredSet, IsQuotForm (gradedQuotSpace U bY θ) d F →
      HasQuotCollapse (gradedQuotSpace U bY θ) d s0 F)
    {i j : Fin k}
    (hCaseA :
      let N_all := 1 + vecNorm ZbarMax
      let C_bad := 4 * s0 + cIB d
      let N_d := (N_all + d).choose d
      let T1 := N_d * (D'_target + d + 1).choose d
      let M1 := (C_bad + 1) * T1 + 1
      let K_d := N_d + M1
      K_d < Module.finrank K (Submodule.span K
        { q ∈ symmDiffSet (C'.term i) (C'.term j) |
          ¬ Associated q (gradedQuotVar U bY θ) ∧
          IsQuotForm (gradedQuotSpace U bY θ) d q })) :
    ∃ E : Finset (Fin β), E.card ≤ 4 * s0 + cIB d ∧
      ∀ s : Fin β, s ∉ E → ¬ Htilde s ∣ C'.term i → ¬ Htilde s ∣ C'.term j →
        ∀ (m_s : ℕ) (b_s : BasisLift ((z1Subspace U bY θ).sup (X' s)) m_s)
          (H_poly : MvPolynomial (Fin m_s) K),
          MvPolynomial.aeval (fun l => (gradedQuotSpace U bY θ).quotMap (b_s.poly l)) H_poly = Htilde s →
          Irreducible H_poly →
          ForGeneralOn K H_poly fun γ =>
            let φ := gradedQuotMap (gradedQuotSpace U bY θ) b_s γ
            φ (C'.term i) ≠ 0 ∧ φ (C'.term j) ≠ 0 ∧
            D'_target < Module.finrank K
              (Submodule.span K (symmDiffSet (φ (C'.term i)) (φ (C'.term j)))) := by
  classical
  have hN1 : 1 ≤ N + 1 := by omega
  have he1 : 1 ≤ e := by omega
  let U' := gradedQuotSpace U bY θ
  let z₁ := gradedQuotVar U bY θ
  let Z1 := z1Subspace U bY θ
  let V_all := Z1.sup (quotSupFamily X')
  have hAH' := hB.2 K (N + 1) hN1 U' hU'_B
  have : IsDomain U'.quotRing := hAH'.2.1
  have : UniqueFactorizationMonoid U'.quotRing := hAH'.2.2.1
  let N_all := 1 + vecNorm ZbarMax
  let C_bad := 4 * s0 + cIB d
  let N_d := (N_all + d).choose d
  let T1 := N_d * (D'_target + d + 1).choose d
  let M1 := (C_bad + 1) * T1 + 1
  let 𝒟_d : Set U'.quotRing :=
    { q ∈ symmDiffSet (C'.term i) (C'.term j) | ¬ Associated q z₁ ∧ IsQuotForm U' d q }
  let A_d : Submodule K U'.quotRing :=
    V_all.subalgebra.toSubmodule ⊓ Submodule.span K { F : U'.quotRing | IsQuotForm U' d F }
  -- Step 1: Bound `finrank A_d ≤ N_d` and pick `G : Fin M1 → 𝒟_d` linearly independent mod `A_d`.
  have hVall_norm : vecNorm V_all.dimSeq ≤ N_all := by
    have h1 : vecNorm V_all.dimSeq ≤ vecNorm (vecAdd (degBasisVec e 1) ZbarMax) :=
      Finset.sum_le_sum fun l _ => hVall_dim l
    have h2 : vecNorm (vecAdd (degBasisVec e 1) ZbarMax) =
        vecNorm (degBasisVec e 1) + vecNorm ZbarMax := by
      simpa [vecNorm, vecAdd] using Finset.sum_add_distrib
    have h3 : vecNorm (degBasisVec e 1) = 1 := by
      change ∑ l : Fin e, (if l.val + 1 = 1 then 1 else 0) = 1
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin e)]
      · simp
      · intro l _ hne
        have hlv : l.val ≠ 0 := fun h => hne (Fin.ext h)
        simp [hlv]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    omega
  have hAd := bs_v_all_deg_d_finrank_le (d := d) V_all hVall_norm
  have : FiniteDimensional K A_d := hAd.1
  have hTi_ne : C'.term i ≠ 0 := List.prod_ne_zero fun h0 => C'.factor_ne_zero i 0 h0 rfl
  have hTj_ne : C'.term j ≠ 0 := List.prod_ne_zero fun h0 => C'.factor_ne_zero j 0 h0 rfl
  have : FiniteDimensional K (Submodule.span K (symmDiffSet (C'.term i) (C'.term j))) :=
    bs_symmDiffSet_fd hTi_ne hTj_ne
  have : FiniteDimensional K (Submodule.span K 𝒟_d) :=
    Submodule.finiteDimensional_of_le (Submodule.span_mono fun _ hq => hq.1)
  have hdim_G : Module.finrank K A_d + M1 ≤ Module.finrank K (Submodule.span K 𝒟_d) := by
    have hAd_le : Module.finrank K A_d ≤ N_d := hAd.2
    have hCaseA' : N_d + M1 < Module.finrank K (Submodule.span K 𝒟_d) := hCaseA
    omega
  rcases bs_exists_linIndep_mod A_d 𝒟_d hdim_G with ⟨G, hG_mem, hG_li⟩
  -- Helper: every element of `symmDiffSet (C'.term i) (C'.term j)` lies in `C'.irredSet`.
  have hsymm_irred : ∀ q ∈ symmDiffSet (C'.term i) (C'.term j), q ∈ C'.irredSet := by
    rintro q ⟨hq_irr, n, hn⟩
    refine ⟨hq_irr, ?_⟩
    have hn_pos : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      exact hn (by simp)
    have hqn : q ∣ q ^ n := dvd_pow_self q (by omega)
    by_cases h1 : q ^ n ∣ C'.term i
    · exact ⟨i, hqn.trans h1⟩
    · exact ⟨j, hqn.trans (by tauto)⟩
  -- Step 2: Greedy absorption (`Finset.exists_max_image`) for each `v : Fin M1`.
  let Absorbs (v : Fin M1) (S : Finset (Fin β)) : Prop :=
    ∃ (F : U'.quotRing) (c0 : K) (cs : Fin β → K),
      F ∈ 𝒟_d ∧ c0 ≠ 0 ∧ (∀ s ∈ S, cs s ≠ 0) ∧
      F - c0 • G v = ∑ s ∈ S, cs s • Htilde s
  have hex_max : ∀ v : Fin M1, ∃ S : Finset (Fin β),
      Absorbs v S ∧ ∀ S' : Finset (Fin β), Absorbs v S' → S'.card ≤ S.card := by
    intro v
    let ℱv : Finset (Finset (Fin β)) := Finset.univ.filter (Absorbs v)
    have hne : ℱv.Nonempty := by
      refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G v, 1, fun _ => 0, hG_mem v, one_ne_zero,
        fun _ h => absurd h (Finset.notMem_empty _), by simp⟩⟩
    rcases Finset.exists_max_image ℱv Finset.card hne with ⟨S, hS_in, hS_max⟩
    exact ⟨S, (Finset.mem_filter.mp hS_in).2, fun S' hS' =>
      hS_max S' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'⟩)⟩
  choose S_abs hS_abs hS_max using hex_max
  choose F_star c0_star cs_star hFstar_mem hc0_ne hcs_ne hFstar_eq using hS_abs
  -- Maximality forbids nontrivial combinations `a • F_star v + b • Htilde s ∈ 𝒟_d` for `s ∉ S_abs v`.
  have hNoComb : ∀ (v : Fin M1) (s : Fin β), s ∉ S_abs v → ∀ a b : K, a ≠ 0 → b ≠ 0 →
      a • F_star v + b • Htilde s ∉ 𝒟_d := by
    intro v s hs_not a b ha hb hF'_mem
    let cs' : Fin β → K := fun t => if t = s then b else a * cs_star v t
    have hAbs' : Absorbs v (insert s (S_abs v)) := by
      refine ⟨a • F_star v + b • Htilde s, a * c0_star v, cs', hF'_mem, mul_ne_zero ha (hc0_ne v),
        fun t ht => ?_, ?_⟩
      · rcases Finset.mem_insert.mp ht with rfl | htS
        · simp [cs', hb]
        · have hne : t ≠ s := fun h => hs_not (h ▸ htS)
          simp [cs', hne, mul_ne_zero ha (hcs_ne v t htS)]
      · rw [Finset.sum_insert hs_not]
        have hsum_eq : ∑ t ∈ S_abs v, cs' t • Htilde t =
            a • ∑ t ∈ S_abs v, cs_star v t • Htilde t := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun t ht => ?_
          have hne : t ≠ s := fun h => hs_not (h ▸ ht)
          simp [cs', hne, mul_smul]
        rw [hsum_eq, ← hFstar_eq v]
        simp only [cs', ↓reduceIte, smul_sub, mul_smul]
        abel
    have hle := hS_max v (insert s (S_abs v)) hAbs'
    rw [Finset.card_insert_of_notMem hs_not] at hle
    omega
  -- Helper: `Z1.ideal ≤ Ideal.span {z₁}`, so `Htilde s ∉ Z1.ideal` (and nonzero multiples too).
  have hZ1_ideal_le : Z1.ideal ≤ Ideal.span ({z₁} : Set U'.quotRing) := by
    rw [QuotGradedSubspace.ideal, Ideal.span_le]
    intro x hx
    change x ∈ ⨆ l : Fin e, Z1.piece l at hx
    refine Submodule.iSup_induction (motive := fun y => y ∈ Ideal.span ({z₁} : Set U'.quotRing))
      (p := Z1.piece) hx ?_ (zero_mem _) (fun _ _ ha hb => add_mem ha hb)
    intro l y hy
    dsimp only [Z1, z1Subspace] at hy
    split_ifs at hy with hl
    · rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
      rw [Algebra.smul_def (R := K) (A := U'.quotRing)]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton z₁))
    · have hy0 : y = 0 := by simpa using hy
      rw [hy0]; exact zero_mem _
  -- Step 3: Lemma 5.1 (`DisjointCollapse.disjoint_block_collapse_bound`) gives `(S_abs v).card ≤ 4 * s0`.
  have hS_card : ∀ v : Fin M1, (S_abs v).card ≤ 4 * s0 := by
    intro v
    let m := (S_abs v).card
    let eS : Fin m ≃ { s : Fin β // s ∈ S_abs v } := (Fintype.equivFinOfCardEq (by simp [m])).symm
    let idx : Fin m → Fin β := fun r => (eS r).1
    have hidx_inj : Function.Injective idx := fun r₁ r₂ h => eS.injective (Subtype.ext h)
    let Xsub : Fin m → QuotGradedSubspace U' := fun r => X' (idx r)
    let V_tot : QuotGradedSubspace U' := Z1.sup (quotSupFamily Xsub)
    have hY0_deg : ∀ l : Fin e, d - 1 < l.val + 1 → Z1.piece l = ⊥ := by
      intro l hl
      have hl0 : l.val ≠ 0 := by omega
      dsimp only [Z1, z1Subspace]
      exact ite_eq_right fun h => absurd h hl0
    have hDisj_sub : ∀ l : Fin e, Z1.piece l ⊓ (⨆ r : Fin m, (Xsub r).piece l) = ⊥ := by
      intro l
      refine le_antisymm ?_ bot_le
      calc Z1.piece l ⊓ (⨆ r : Fin m, (Xsub r).piece l)
          ≤ Z1.piece l ⊓ (⨆ s : Fin β, (X' s).piece l) :=
            inf_le_inf_left _ (iSup_le fun r => le_iSup (fun s => (X' s).piece l) (idx r))
        _ = ⊥ := hDisj l
    have hX_indep_sub : ∀ l : Fin e, iSupIndep (fun r : Fin m => (Xsub r).piece l) := by
      intro l r
      refine (hX'_indep l (idx r)).mono_right ?_
      refine iSup_le fun r' => iSup_le fun hne => ?_
      exact le_iSup_of_le (idx r') (le_iSup_of_le (fun h => hne (hidx_inj h)) le_rfl)
    have hV_strong : V_tot.IsLiftedStrong (regH B (vecLtDeg e d (2 * (2 * s0)))) := by
      have h4 : 2 * (2 * s0) = 4 * s0 := by omega
      rw [h4]
      refine isLiftedStrong_of_le (regPair_spec hB.1 (vecLtDeg e d (4 * s0))).2.1 (fun l => ?_) hVall_col
      exact sup_le_sup_left (iSup_le fun r => le_iSup (fun s => (X' s).piece l) (idx r)) _
    -- Split each `cs_star v (idx r) • Htilde (idx r)` into `f r ∈ (Xsub r).subalgebra` mod `Z1.ideal`.
    have hsplit_r : ∀ r : Fin m, ∃ fr : U'.quotRing,
        fr ∈ (Xsub r).subalgebra ∧ IsQuotForm U' d fr ∧ fr ∉ Z1.ideal ∧
        cs_star v (idx r) • Htilde (idx r) - fr ∈ Z1.ideal := by
      intro r
      have hcs0 : cs_star v (idx r) ≠ 0 := hcs_ne v (idx r) (eS r).2
      have hh_mem : cs_star v (idx r) • Htilde (idx r) ∈ (Z1.sup (Xsub r)).subalgebra :=
        Subalgebra.smul_mem _ (hH_mem (idx r)) _
      have hh_hom : IsQuotForm U' d (cs_star v (idx r) • Htilde (idx r)) :=
        bs_isQuotForm_smul _ (hH_hom (idx r))
      have hh_nid : cs_star v (idx r) • Htilde (idx r) ∉ Z1.ideal := by
        intro hmem
        have hdvd : z₁ ∣ cs_star v (idx r) • Htilde (idx r) :=
          Ideal.mem_span_singleton.mp (hZ1_ideal_le hmem)
        apply hH_nz1 (idx r)
        rcases hdvd with ⟨q, hq⟩
        refine ⟨(cs_star v (idx r))⁻¹ • q, ?_⟩
        calc Htilde (idx r) = (cs_star v (idx r))⁻¹ • (cs_star v (idx r) • Htilde (idx r)) := by
              rw [smul_smul, inv_mul_cancel₀ hcs0, one_smul]
          _ = (cs_star v (idx r))⁻¹ • (z₁ * q) := by rw [hq]
          _ = z₁ * ((cs_star v (idx r))⁻¹ • q) := by rw [mul_smul_comm]
      exact bs_split_z1_part U bY θ (Xsub r) hh_mem hh_hom hh_nid
    choose f hf_mem hf_hom hf_nz hf_sub using hsplit_r
    -- Combine the `s0`-collapses of `F_star v` and `G v` into a `(2 * s0)`-collapse of `∑ r, f r` mod `Z1.ideal`.
    rcases hC'_col (F_star v) (hsymm_irred _ (hFstar_mem v).1) (hFstar_mem v).2.2 with
      ⟨G1, degG1, hdegG1, hF1_col⟩
    rcases hC'_col (G v) (hsymm_irred _ (hG_mem v).1) (hG_mem v).2.2 with
      ⟨G2, degG2, hdegG2, hG2_col⟩
    let G_col : Fin (2 * s0) → U'.quotRing := fun u =>
      if hu : u.val < s0 then G1 ⟨u.val, hu⟩ else G2 ⟨u.val - s0, by omega⟩
    let degG_col : Fin (2 * s0) → ℕ := fun u =>
      if hu : u.val < s0 then degG1 ⟨u.val, hu⟩ else degG2 ⟨u.val - s0, by omega⟩
    have hdegG_col : ∀ u, 1 ≤ degG_col u ∧ degG_col u < d ∧ IsQuotForm U' (degG_col u) (G_col u) := by
      intro u
      dsimp only [G_col, degG_col]
      split_ifs with hu
      · exact hdegG1 ⟨u.val, hu⟩
      · exact hdegG2 ⟨u.val - s0, by omega⟩
    have hspan1 : Ideal.span (Set.range G1) ≤ Ideal.span (Set.range G_col) := by
      refine Ideal.span_mono ?_
      rintro _ ⟨u, rfl⟩
      refine ⟨⟨u.val, by omega⟩, ?_⟩
      simp [G_col, u.isLt]
    have hspan2 : Ideal.span (Set.range G2) ≤ Ideal.span (Set.range G_col) := by
      refine Ideal.span_mono ?_
      rintro _ ⟨u, rfl⟩
      refine ⟨⟨s0 + u.val, by omega⟩, ?_⟩
      have hnot : ¬ (s0 + u.val < s0) := by omega
      simp [G_col, hnot]
    have hsum_H_col : (∑ r : Fin m, cs_star v (idx r) • Htilde (idx r)) ∈
        Ideal.span (Set.range G_col) := by
      have hsum_eq : ∑ r : Fin m, cs_star v (idx r) • Htilde (idx r) =
          ∑ s ∈ S_abs v, cs_star v s • Htilde s := by
        rw [← Finset.sum_attach (S_abs v) (fun s => cs_star v s • Htilde s)]
        exact Fintype.sum_equiv eS (fun r => cs_star v (idx r) • Htilde (idx r))
          (fun x => cs_star v x.1 • Htilde x.1) (fun _ => rfl)
      rw [hsum_eq, ← hFstar_eq v]
      refine sub_mem (hspan1 hF1_col) ?_
      rw [Algebra.smul_def (R := K) (A := U'.quotRing)]
      exact Ideal.mul_mem_left _ _ (hspan2 hG2_col)
    have hcol_f : (∑ r : Fin m, f r) ∈ Z1.ideal ⊔ Ideal.span (Set.range G_col) := by
      have hdecomp : ∑ r : Fin m, f r =
          (∑ r : Fin m, -(cs_star v (idx r) • Htilde (idx r) - f r)) +
          (∑ r : Fin m, cs_star v (idx r) • Htilde (idx r)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hdecomp]
      exact Submodule.add_mem_sup (sum_mem fun r _ => neg_mem (hf_sub r)) hsum_H_col
    have hbound := disjoint_block_collapse_bound (s₁ := 2 * s0) hN1 hd hde (by omega) hB
      Z1 Xsub hY0_deg (fun r l hl => hX'_deg (idx r) l hl) V_tot (fun _ => rfl)
      hDisj_sub hX_indep_sub hV_strong f hf_mem hf_hom hf_nz ⟨G_col, degG_col, hdegG_col, hcol_f⟩
    omega
  -- Step 4: `F_star` stays linearly independent modulo `A_d`.
  have hH_in_Ad : ∀ s : Fin β, Htilde s ∈ A_d := by
    intro s
    refine ⟨?_, Submodule.subset_span (hH_hom s)⟩
    have hle_sub : (Z1.sup (X' s)).subalgebra ≤ V_all.subalgebra := by
      refine Algebra.adjoin_mono ?_
      change ((⨆ l : Fin e, Z1.piece l ⊔ (X' s).piece l : Submodule K U'.quotRing) : Set U'.quotRing) ⊆
        (⨆ l : Fin e, Z1.piece l ⊔ ⨆ t : Fin β, (X' t).piece l : Submodule K U'.quotRing)
      exact iSup_mono fun l => sup_le_sup_left (le_iSup (fun t => (X' t).piece l) s) _
    exact hle_sub (hH_mem s)
  have hFstar_li : ∀ c : Fin M1 → K, (∑ v : Fin M1, c v • F_star v) ∈ A_d → c = 0 := by
    intro c hc
    have hcomb : (∑ v : Fin M1, (c v * c0_star v) • G v) ∈ A_d := by
      have hrew : ∑ v : Fin M1, (c v * c0_star v) • G v =
          (∑ v : Fin M1, c v • F_star v) -
          ∑ v : Fin M1, c v • ∑ s ∈ S_abs v, cs_star v s • Htilde s := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← hFstar_eq v, smul_sub, mul_smul]
        abel
      rw [hrew]
      refine Submodule.sub_mem _ hc (Submodule.sum_mem _ fun v _ =>
        Submodule.smul_mem _ _ (Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (hH_in_Ad s)))
    have h0 := hG_li (fun v => c v * c0_star v) hcomb
    funext v
    have hv : c v * c0_star v = 0 := congrFun h0 v
    exact (mul_eq_zero.mp hv).resolve_right (hc0_ne v)
  have hFstar_notV : ∀ v : Fin M1, F_star v ∉ V_all.subalgebra := by
    intro v hv
    have hvAd : F_star v ∈ A_d := ⟨hv, Submodule.subset_span (hFstar_mem v).2.2⟩
    have hsum : (∑ u : Fin M1, (if u = v then (1 : K) else 0) • F_star u) ∈ A_d := by
      simpa using hvAd
    have hc0 := hFstar_li (fun u => if u = v then (1 : K) else 0) hsum
    have h1 : (1 : K) = 0 := by simpa using congrFun hc0 v
    exact one_ne_zero h1
  -- Step 5: Non-prime bound (`bs_nonprime_anchors_card_le`) + Double counting (`double_counting_bad_anchors`).
  let N_bad : Fin M1 → Finset (Fin β) := fun v =>
    Finset.univ.filter fun s => ¬ (Ideal.span ({Htilde s, F_star v} : Set U'.quotRing)).IsPrime
  have hN_card : ∀ v : Fin M1, (N_bad v).card ≤ cIB d := fun v =>
    bs_nonprime_anchors_card_le (m := d) hN1 hd hd3 hde (by omega) le_rfl hB
      Z1 z₁ (fun _ => rfl)
      ⟨MvPolynomial.X (Fin.last N), MvPolynomial.isHomogeneous_X K (Fin.last N), rfl⟩
      hz1_prime.ne_zero X' hX'_deg hDisj hX'_indep hVall_reg1
      Htilde hH_mem hH_hom hH_irred hH_nz1
      (hFstar_mem v).2.2 (hFstar_mem v).1.1 (hFstar_notV v)
      (N_bad v) (fun s hs => (Finset.mem_filter.mp hs).2)
  let B_bad : Fin M1 → Finset (Fin β) := fun v => S_abs v ∪ N_bad v
  have hB_card : ∀ v : Fin M1, (B_bad v).card ≤ C_bad := fun v => by
    calc (B_bad v).card ≤ (S_abs v).card + (N_bad v).card := Finset.card_union_le _ _
      _ ≤ 4 * s0 + cIB d := Nat.add_le_add (hS_card v) (hN_card v)
  let E : Finset (Fin β) :=
    Finset.univ.filter fun s => (Finset.univ.filter fun v : Fin M1 => s ∉ B_bad v).card ≤ T1
  have hE_card : E.card ≤ 4 * s0 + cIB d :=
    double_counting_bad_anchors B_bad hB_card rfl
  refine ⟨E, hE_card, fun s hsE hs_ndvd_i hs_ndvd_j m_s b_s H_poly hH_aeval hH_poly_irred => ?_⟩
  -- Step 6: For `s ∉ E`, pick `T1 + 1` good indices and invoke `bs_dichotomy_lift_lower_bound`.
  let good_s : Finset (Fin M1) := Finset.univ.filter fun v : Fin M1 => s ∉ B_bad v
  have hgood_card : T1 + 1 ≤ good_s.card := by
    have hnot : ¬ good_s.card ≤ T1 := fun h => hsE (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩)
    omega
  let eGood : Fin good_s.card ≃ { v : Fin M1 // v ∈ good_s } :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let v_of : Fin (T1 + 1) → Fin M1 := fun r => (eGood ⟨r.val, by omega⟩).1
  have hv_inj : Function.Injective v_of := by
    intro r₁ r₂ h
    have h1 : (⟨r₁.val, by omega⟩ : Fin good_s.card) = ⟨r₂.val, by omega⟩ :=
      eGood.injective (Subtype.ext h)
    exact Fin.ext (congrArg (Fin.val (n := good_s.card)) h1)
  have hv_good : ∀ r : Fin (T1 + 1), s ∉ B_bad (v_of r) := fun r =>
    (Finset.mem_filter.mp (eGood ⟨r.val, by omega⟩).2).2
  have hm_s_le : m_s ≤ N_all := by
    rcases exists_basisLift U' V_all with ⟨mV, bV, hmV⟩
    have hfdV : FiniteDimensional K V_all.toSubmodule := by
      rw [← bV.span_eq]
      exact FiniteDimensional.span_of_finite K (Set.finite_range _)
    have hWs_le : (Z1.sup (X' s)).toSubmodule ≤ V_all.toSubmodule :=
      iSup_mono fun l => sup_le_sup_left (le_iSup (fun t => (X' t).piece l) s) _
    have hms_eq : Module.finrank K (Z1.sup (X' s)).toSubmodule = m_s := by
      rw [← b_s.span_eq]
      simpa using finrank_span_eq_card b_s.linIndep
    have hmV_eq : Module.finrank K V_all.toSubmodule = mV := by
      rw [← bV.span_eq]
      simpa using finrank_span_eq_card bV.linIndep
    calc m_s = Module.finrank K (Z1.sup (X' s)).toSubmodule := hms_eq.symm
      _ ≤ Module.finrank K V_all.toSubmodule := Submodule.finrank_mono hWs_le
      _ = mV := hmV_eq
      _ = vecNorm V_all.dimSeq := hmV
      _ ≤ N_all := hVall_norm
  let P_vec : Fin (T1 + 1) → U'.quotRing := fun r => F_star (v_of r)
  have hP_li_mod : ∀ c : Fin (T1 + 1) → K, (∑ r : Fin (T1 + 1), c r • P_vec r) ∈ A_d → c = 0 := by
    intro c hc
    let c' : Fin M1 → K := fun v =>
      if hv : ∃ r : Fin (T1 + 1), v_of r = v then c hv.choose else 0
    have hsum_eq : ∑ v : Fin M1, c' v • F_star v = ∑ r : Fin (T1 + 1), c r • P_vec r := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image v_of))]
      · rw [Finset.sum_image (fun r₁ _ r₂ _ h => hv_inj h)]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hex : ∃ r', v_of r' = v_of r := ⟨r, rfl⟩
        have hch : hex.choose = r := hv_inj hex.choose_spec
        simp [c', hex, hch, P_vec]
      · intro v _ hv_not
        have hnex : ¬ ∃ r : Fin (T1 + 1), v_of r = v := by
          rintro ⟨r, rfl⟩
          exact hv_not (Finset.mem_image_of_mem v_of (Finset.mem_univ r))
        simp [c', hnex]
    have hc'0 : c' = 0 := hFstar_li c' (hsum_eq.symm ▸ hc)
    funext r
    have hex : ∃ r', v_of r' = v_of r := ⟨r, rfl⟩
    have hch : hex.choose = r := hv_inj hex.choose_spec
    have h0 : c' (v_of r) = 0 := congrFun hc'0 (v_of r)
    simpa [c', hex, hch] using h0
  have hP_li : LinearIndependent K P_vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := hP_li_mod c (hc ▸ zero_mem A_d)
    intro r; exact congrFun h0 r
  have hP_disj : Submodule.span K (Set.range P_vec) ⊓
      Submodule.span K ({MvPolynomial.aeval (fun l => U'.quotMap (b_s.poly l)) H_poly} : Set U'.quotRing) = ⊥ := by
    rw [hH_aeval, eq_bot_iff]
    rintro x ⟨hxP, hxH⟩
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun] at hxP
    rcases hxP with ⟨c, rfl⟩
    rw [SetLike.mem_coe] at hxH
    rcases Submodule.mem_span_singleton.mp hxH with ⟨a, ha⟩
    have hmemA : (∑ r : Fin (T1 + 1), c r • P_vec r) ∈ A_d := by
      rw [← ha]; exact Submodule.smul_mem _ a (hH_in_Ad s)
    have hc0 : c = 0 := hP_li_mod c hmemA
    simp [hc0]
  have hWs_sub_le : (Z1.sup (X' s)).subalgebra ≤ V_all.subalgebra := by
    refine Algebra.adjoin_mono ?_
    change ((⨆ l : Fin e, Z1.piece l ⊔ (X' s).piece l : Submodule K U'.quotRing) : Set U'.quotRing) ⊆
      (⨆ l : Fin e, Z1.piece l ⊔ ⨆ t : Fin β, (X' t).piece l : Submodule K U'.quotRing)
    exact iSup_mono fun l => sup_le_sup_left (le_iSup (fun t => (X' t).piece l) s) _
  have hP_notW : ∀ r : Fin (T1 + 1), P_vec r ∉ (Z1.sup (X' s)).subalgebra := fun r hmem =>
    hFstar_notV (v_of r) (hWs_sub_le hmem)
  have hP_prime : ∀ r : Fin (T1 + 1),
      (Ideal.span ({MvPolynomial.aeval (fun l => U'.quotMap (b_s.poly l)) H_poly, P_vec r} :
        Set U'.quotRing)).IsPrime := by
    intro r
    rw [hH_aeval]
    by_contra hnot
    exact hv_good r (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hnot⟩))
  have hP_N : ∀ r : Fin (T1 + 1), ∀ F ∈ symmDiffSet (C'.term i) (C'.term j),
      F ∉ (Z1.sup (X' s)).subalgebra → ¬ Associated F (P_vec r) →
      F ∉ Ideal.span ({MvPolynomial.aeval (fun l => U'.quotMap (b_s.poly l)) H_poly, P_vec r} :
        Set U'.quotRing) := by
    intro r F hF_diff hF_notW hF_nass hF_in
    rw [hH_aeval] at hF_in
    rcases bs_irred_deg_of_dvd_term C' (hsymm_irred F hF_diff) with ⟨degF, hdegF1, hdegFd, hF_hom⟩
    rcases Ideal.mem_span_pair.mp hF_in with ⟨A, B, hFAB⟩
    have hproj := congrArg (quotHomogComp U' degF) hFAB
    rw [(isQuotForm_iff_quotHomogComp U' degF F).mp hF_hom, map_add,
      bs_quotHomogComp_mul, bs_quotHomogComp_mul] at hproj
    by_cases hlt : degF < d
    · have h1 : ∑ p ∈ Finset.antidiagonal degF,
          quotHomogComp U' p.1 A * quotHomogComp U' p.2 (Htilde s) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        have hp2 : p.2 ≤ degF := by
          have := Finset.mem_antidiagonal.mp hp; omega
        rw [bs_quotHomogComp_of_isQuotForm U' (hH_hom s),
          ite_eq_right (fun h => by omega), mul_zero]
      have h2 : ∑ p ∈ Finset.antidiagonal degF,
          quotHomogComp U' p.1 B * quotHomogComp U' p.2 (P_vec r) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        have hp2 : p.2 ≤ degF := by
          have := Finset.mem_antidiagonal.mp hp; omega
        rw [bs_quotHomogComp_of_isQuotForm U' (hFstar_mem (v_of r)).2.2,
          ite_eq_right (fun h => by omega), mul_zero]
      rw [h1, h2, add_zero] at hproj
      exact hF_diff.1.ne_zero hproj.symm
    · have hdegF_eq : degF = d := by omega
      rw [hdegF_eq] at hproj hF_hom
      have h1 : ∑ p ∈ Finset.antidiagonal d,
          quotHomogComp U' p.1 A * quotHomogComp U' p.2 (Htilde s) =
          quotHomogComp U' 0 A * Htilde s := by
        rw [Finset.sum_eq_single (0, d)]
        · simp [bs_quotHomogComp_of_isQuotForm U' (hH_hom s)]
        · intro p hp hne
          have hne2 : d ≠ p.2 := by
            intro heq
            apply hne
            have hsum := Finset.mem_antidiagonal.mp hp
            exact Prod.ext (by omega) heq.symm
          rw [bs_quotHomogComp_of_isQuotForm U' (hH_hom s),
            ite_eq_right (fun h => absurd h hne2), mul_zero]
        · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
      have h2 : ∑ p ∈ Finset.antidiagonal d,
          quotHomogComp U' p.1 B * quotHomogComp U' p.2 (P_vec r) =
          quotHomogComp U' 0 B * P_vec r := by
        rw [Finset.sum_eq_single (0, d)]
        · simp [bs_quotHomogComp_of_isQuotForm U' (hFstar_mem (v_of r)).2.2, P_vec]
        · intro p hp hne
          have hne2 : d ≠ p.2 := by
            intro heq
            apply hne
            have hsum := Finset.mem_antidiagonal.mp hp
            exact Prod.ext (by omega) heq.symm
          rw [bs_quotHomogComp_of_isQuotForm U' (hFstar_mem (v_of r)).2.2,
            ite_eq_right (fun h => absurd h hne2), mul_zero]
        · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
      rw [h1, h2] at hproj
      have hA0_hom : IsQuotForm U' 0 (quotHomogComp U' 0 A) := by
        rcases Ideal.Quotient.mk_surjective A with ⟨FA, rfl⟩
        exact ⟨MvPolynomial.homogeneousComponent 0 FA,
          MvPolynomial.homogeneousComponent_isHomogeneous 0 FA, (quotHomogComp_quotMap U' 0 FA).symm⟩
      have hB0_hom : IsQuotForm U' 0 (quotHomogComp U' 0 B) := by
        rcases Ideal.Quotient.mk_surjective B with ⟨FB, rfl⟩
        exact ⟨MvPolynomial.homogeneousComponent 0 FB,
          MvPolynomial.homogeneousComponent_isHomogeneous 0 FB, (quotHomogComp_quotMap U' 0 FB).symm⟩
      rcases (isQuotForm_zero_iff U' _).mp hA0_hom with ⟨b, hb_eq⟩
      rcases (isQuotForm_zero_iff U' _).mp hB0_hom with ⟨a, ha_eq⟩
      have hF_lin : F = a • F_star (v_of r) + b • Htilde s := by
        rw [← hproj, ← hb_eq, ← ha_eq, ← Algebra.smul_def (R := K) (A := U'.quotRing),
          ← Algebra.smul_def (R := K) (A := U'.quotRing)]
        exact add_comm _ _
      by_cases ha0 : a = 0
      · subst ha0
        rw [zero_smul, zero_add] at hF_lin
        exact hF_notW (hF_lin ▸ Subalgebra.smul_mem _ (hH_mem s) b)
      · by_cases hb0 : b = 0
        · subst hb0
          rw [zero_smul, add_zero] at hF_lin
          apply hF_nass
          let u := ((isUnit_iff_ne_zero.mpr ha0).map (algebraMap K U'.quotRing)).unit
          refine ⟨u⁻¹, ?_⟩
          have hunit : (u⁻¹ : U'.quotRingˣ).val = algebraMap K U'.quotRing a⁻¹ := by
            apply mul_left_cancel₀ (a := algebraMap K U'.quotRing a)
            · exact ((isUnit_iff_ne_zero.mpr ha0).map (algebraMap K U'.quotRing)).ne_zero
            · change u.val * (u⁻¹ : U'.quotRingˣ).val =
                algebraMap K U'.quotRing a * algebraMap K U'.quotRing a⁻¹
              rw [Units.mul_inv, ← map_mul, mul_inv_cancel₀ ha0, map_one]
          change F * (u⁻¹ : U'.quotRingˣ).val = P_vec r
          rw [hunit, hF_lin, Algebra.smul_def (R := K) (A := U'.quotRing),
            mul_comm (algebraMap K U'.quotRing a), mul_assoc,
            ← map_mul, mul_inv_cancel₀ ha0, map_one, mul_one]
        · have hF_not_z1 : ¬ Associated F z₁ := by
            rintro ⟨u, hu⟩
            rcases (isUnit_quotRing_iff U' u.val).mp u.isUnit with ⟨c, hc0, hceq⟩
            have hF1 : IsQuotForm U' 1 F := by
              have hFeq : F = c⁻¹ • z₁ := by
                rw [← hu, ← hceq, Algebra.smul_def (R := K) (A := U'.quotRing), mul_comm F,
                  ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
              rw [hFeq]
              exact bs_isQuotForm_smul c⁻¹ ⟨MvPolynomial.X (Fin.last N),
                MvPolynomial.isHomogeneous_X K (Fin.last N), rfl⟩
            exact hF_diff.1.ne_zero (isQuotForm_eq_zero_of_ne U' (by omega) hF_hom hF1)
          have hF_in_D : a • F_star (v_of r) + b • Htilde s ∈ 𝒟_d := by
            rw [← hF_lin]; exact ⟨hF_diff, hF_not_z1, hF_hom⟩
          have hs_not_S : s ∉ S_abs (v_of r) := fun h =>
            hv_good r (Finset.mem_union_left _ h)
          exact hNoComb (v_of r) s hs_not_S a b ha0 hb0 hF_in_D
  exact bs_dichotomy_lift_lower_bound (m := d) hN1 hd hde (by omega) le_rfl hm_s_le
    hOS24 hB b_s (hVs_sharp s) H_poly hH_poly_irred (hH_aeval.symm ▸ hH_hom s)
    C' (hH_aeval.symm ▸ hs_ndvd_i) (hH_aeval.symm ▸ hs_ndvd_j)
    T1 rfl P_vec hP_li hP_disj
    (fun r => ⟨d, by omega, le_rfl, (hFstar_mem (v_of r)).2.2⟩)
    (fun r => (hFstar_mem (v_of r)).1)
    hP_notW hP_prime hP_N

end Depth4RankBound
