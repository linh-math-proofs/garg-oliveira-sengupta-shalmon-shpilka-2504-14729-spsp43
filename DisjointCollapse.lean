module

public import Defs
public import Common
public import Regularization
public import StrongQuotients
public import DisjointBlocks
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# DisjointCollapse: Lemma 5.1 (`disjoint_block_collapse_bound`)

Formalizes Lemma 5.1 of the paper (`disjoint_block_collapse_bound`, AH20-only proof via `B`-hull,
specialization `y₀, w ↦ 0`, Leibniz + weighted Euler identity, Fact 6.3 prime chain, and Krull's
height theorem).
-/

@[expose] public section

namespace Depth4RankBound

open scoped TensorProduct

/-! ## 1. Homogeneous Components on `U.quotRing` & Weighted Homogeneity -/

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
  have hzero_p : ∀ i, p.totalDegree + 1 ≤ i → MvPolynomial.homogeneousComponent i p = 0 :=
    fun i hi => MvPolynomial.homogeneousComponent_eq_zero i p (Nat.lt_of_succ_le hi)
  have hzero_q : ∀ j, q.totalDegree + 1 ≤ j → MvPolynomial.homogeneousComponent j q = 0 :=
    fun j hj => MvPolynomial.homogeneousComponent_eq_zero j q (Nat.lt_of_succ_le hj)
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

private lemma quotHomogComp_of_isQuotForm {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) {d k : ℕ} {x : U.quotRing} (hx : IsQuotForm U d x) :
    quotHomogComp U k x = if d = k then x else 0 := by
  rcases hx with ⟨F, hF, rfl⟩
  rw [quotHomogComp_quotMap, MvPolynomial.homogeneousComponent_of_mem hF]
  by_cases h : d = k
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma quotHomogComp_isQuotForm {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) (k : ℕ) (x : U.quotRing) :
    IsQuotForm U k (quotHomogComp U k x) := by
  rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
  exact ⟨MvPolynomial.homogeneousComponent k p,
    MvPolynomial.homogeneousComponent_isHomogeneous k p, rfl⟩

private lemma quotHomogComp_mul_of_isQuotForm_right {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) {d dg : ℕ} (hle : dg ≤ d) {a g : U.quotRing}
    (hg : IsQuotForm U dg g) :
    quotHomogComp U d (a * g) = quotHomogComp U (d - dg) a * g := by
  rw [quotHomogComp_mul]
  rw [Finset.sum_eq_single (d - dg, dg)]
  · rw [quotHomogComp_of_isQuotForm U hg]; simp
  · intro ij hij hne
    rw [quotHomogComp_of_isQuotForm U hg]
    split_ifs with h
    · exfalso
      rw [Finset.mem_antidiagonal] at hij
      apply hne
      ext <;> dsimp <;> omega
    · simp
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.mem_antidiagonal]
    omega

private lemma quotHomogComp_mem_ideal {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) (V : QuotGradedSubspace U) (k : ℕ)
    {y : U.quotRing} (hy : y ∈ V.ideal) :
    quotHomogComp U k y ∈ V.ideal := by
  revert k
  refine Submodule.span_induction
    (p := fun y _ => ∀ k, quotHomogComp U k y ∈ V.ideal)
    ?_ ?_ ?_ ?_ hy
  · intro v hv k
    change v ∈ ⨆ i : Fin e, V.piece i at hv
    refine Submodule.iSup_induction (motive := fun z => quotHomogComp U k z ∈ V.ideal)
      (p := V.piece) hv ?_ (by rw [map_zero]; exact V.ideal.zero_mem)
      (fun _ _ ha hb => by rw [map_add]; exact V.ideal.add_mem ha hb)
    intro i z hz
    rw [quotHomogComp_of_isQuotForm U (V.isQuotForm i z hz)]
    split_ifs
    · exact Ideal.subset_span (Submodule.mem_iSup_of_mem i hz)
    · exact V.ideal.zero_mem
  · intro k; rw [map_zero]; exact V.ideal.zero_mem
  · intro a b _ _ ha hb k
    rw [map_add]
    exact V.ideal.add_mem (ha k) (hb k)
  · intro r x _ hx k
    rw [smul_eq_mul, quotHomogComp_mul]
    exact Ideal.sum_mem _ fun ij _ => V.ideal.mul_mem_left _ (hx ij.2)

private lemma isQuotForm_mul {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} {d₁ d₂ : ℕ} {x y : U.quotRing}
    (hx : IsQuotForm U d₁ x) (hy : IsQuotForm U d₂ y) :
    IsQuotForm U (d₁ + d₂) (x * y) := by
  rcases hx with ⟨F, hF, rfl⟩
  rcases hy with ⟨G, hG, rfl⟩
  exact ⟨F * G, hF.mul hG, map_mul _ _ _⟩

private lemma isQuotForm_pow {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} {d : ℕ} {x : U.quotRing}
    (hx : IsQuotForm U d x) (n : ℕ) :
    IsQuotForm U (n * d) (x ^ n) := by
  rcases hx with ⟨F, hF, rfl⟩
  refine ⟨F ^ n, ?_, map_pow _ _ _⟩
  simpa [mul_comm] using hF.pow n

private lemma isQuotForm_C {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) (c : K) :
    IsQuotForm U 0 (algebraMap K U.quotRing c) :=
  ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin N) c, by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]⟩

private lemma isQuotForm_aeval_monomial {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} {σ : Type*}
    (val : σ → U.quotRing) (w : σ → ℕ)
    (hval_hom : ∀ s, IsQuotForm U (w s) (val s))
    (c : σ →₀ ℕ) (a : K) :
    IsQuotForm U (Finsupp.weight w c) (MvPolynomial.aeval val (MvPolynomial.monomial c a)) := by
  rw [MvPolynomial.aeval_monomial]
  have hprod : IsQuotForm U (Finsupp.weight w c) (c.prod fun s n => val s ^ n) := by
    induction c using Finsupp.induction_linear with
    | zero =>
      simp only [map_zero, Finsupp.prod_zero_index]
      simpa using isQuotForm_C U 1
    | add f g hf hg =>
      rw [map_add, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      exact isQuotForm_mul hf hg
    | single s n =>
      rw [Finsupp.weight_single, Finsupp.prod_single_index (h := fun s n => val s ^ n) (pow_zero _),
        smul_eq_mul]
      exact isQuotForm_pow (hval_hom s) n
  simpa [zero_add] using isQuotForm_mul (isQuotForm_C U a) hprod

private lemma quotHomogComp_aeval {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} {σ : Type*}
    (val : σ → U.quotRing) (w : σ → ℕ)
    (hval_hom : ∀ s, IsQuotForm U (w s) (val s))
    (k : ℕ) (P : MvPolynomial σ K) :
    quotHomogComp U k (MvPolynomial.aeval val P) =
      MvPolynomial.aeval val (MvPolynomial.weightedHomogeneousComponent w k P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial c a =>
    rw [quotHomogComp_of_isQuotForm U (isQuotForm_aeval_monomial val w hval_hom c a)]
    have hcomp : MvPolynomial.weightedHomogeneousComponent w k (MvPolynomial.monomial c a) =
        if Finsupp.weight w c = k then MvPolynomial.monomial c a else 0 := by
      have hwh : (MvPolynomial.monomial c a).IsWeightedHomogeneous w (Finsupp.weight w c) :=
        MvPolynomial.isWeightedHomogeneous_monomial w c a rfl
      rw [MvPolynomial.weightedHomogeneousComponent_of_mem hwh]
      by_cases h : Finsupp.weight w c = k
      · simp [h]
      · simp [h, Ne.symm h]
    rw [hcomp]
    split_ifs <;> simp
  | add p q hp hq =>
    simp only [map_add, hp, hq]

/-- If `val : σ → U.quotRing` are algebraically independent homogeneous forms of degrees `w s`,
then any polynomial `P` whose evaluation `aeval val P` is a homogeneous form of degree `k` in
`U.quotRing` is itself `w`-weighted homogeneous of weight `k`. -/
private lemma isWeightedHomogeneous_of_isQuotForm_aeval {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} {σ : Type*}
    (val : σ → U.quotRing) (w : σ → ℕ)
    (hval_hom : ∀ s, IsQuotForm U (w s) (val s))
    (hAlg : AlgebraicIndependent K val)
    {P : MvPolynomial σ K} {k : ℕ}
    (hP : IsQuotForm U k (MvPolynomial.aeval val P)) :
    P.IsWeightedHomogeneous w k := by
  have heq : MvPolynomial.aeval val P =
      MvPolynomial.aeval val (MvPolynomial.weightedHomogeneousComponent w k P) := by
    rw [← quotHomogComp_aeval val w hval_hom k P, (isQuotForm_iff_quotHomogComp U k _).mp hP]
  have hPeq : P = MvPolynomial.weightedHomogeneousComponent w k P :=
    (algebraicIndependent_iff_injective_aeval.mp hAlg) heq
  rw [hPeq]
  exact MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous k P

/-- Specializing a subset of variables to `0` while keeping the remaining variables with matching
weights preserves weighted homogeneity. -/
private lemma isWeightedHomogeneous_aeval_zero_or_X {K : Type} [Field K] {σ τ : Type*}
    (wσ : σ → ℕ) (wτ : τ → ℕ) (f : σ → MvPolynomial τ K)
    (hf : ∀ s, (f s).IsWeightedHomogeneous wτ (wσ s))
    {k : ℕ} {P : MvPolynomial σ K} (hP : P.IsWeightedHomogeneous wσ k) :
    (MvPolynomial.aeval f P).IsWeightedHomogeneous wτ k := by
  rw [← MvPolynomial.mem_weightedHomogeneousSubmodule] at hP ⊢
  rw [MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported,
    AddMonoidAlgebra.supported_eq_span_single] at hP
  refine Submodule.span_induction
    (p := fun Q _ => MvPolynomial.aeval f Q ∈ MvPolynomial.weightedHomogeneousSubmodule K wτ k)
    ?_ (by simp) (fun _ _ _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun r _ _ ha => by rw [map_smul]; exact Submodule.smul_mem _ r ha) hP
  rintro _ ⟨c, hc, rfl⟩
  change (MvPolynomial.aeval f (MvPolynomial.monomial c (1 : K))).IsWeightedHomogeneous wτ k
  have hwc : Finsupp.weight wσ c = k := hc
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, ← hwc]
  have hprod : ∀ d : σ →₀ ℕ,
      (d.prod fun s n => f s ^ n).IsWeightedHomogeneous wτ (Finsupp.weight wσ d) := by
    intro d
    induction d using Finsupp.induction_linear with
    | zero =>
      simp only [map_zero, Finsupp.prod_zero_index]
      exact MvPolynomial.isWeightedHomogeneous_one K wτ
    | add g₁ g₂ hg₁ hg₂ =>
      rw [map_add, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      exact hg₁.mul hg₂
    | single s n =>
      rw [Finsupp.weight_single, Finsupp.prod_single_index (h := fun s n => f s ^ n) (pow_zero _),
        smul_eq_mul]
      simpa [mul_comm] using (hf s).pow n
  exact hprod c

/-! ## 2. Fact 6.3 Prime Chain & Krull's Height Bound in Disjoint-Block Polynomial Rings -/

/-- The quotient of `A ⊗[K] B` by `I_A · (A ⊗ B) + I_B · (A ⊗ B)` is isomorphic as a `K`-algebra
to `(A ⧸ I_A) ⊗[K] (B ⧸ I_B)`. -/
private noncomputable def quotTensorQuotEquiv {K : Type} [Field K]
    {A B : Type*} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (I_A : Ideal A) (I_B : Ideal B) :
    ((A ⊗[K] B) ⧸
      (I_A.map (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[K] B) ⊔
       I_B.map (Algebra.TensorProduct.includeRight (R := K) (A := A) (B := B)).toRingHom)) ≃ₐ[K]
      (A ⧸ I_A) ⊗[K] (B ⧸ I_B) := by
  let J : Ideal (A ⊗[K] B) :=
    I_A.map (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[K] B) ⊔
    I_B.map (Algebra.TensorProduct.includeRight (R := K) (A := A) (B := B)).toRingHom
  let πA : A →ₐ[K] A ⧸ I_A := Ideal.Quotient.mkₐ K I_A
  let πB : B →ₐ[K] B ⧸ I_B := Ideal.Quotient.mkₐ K I_B
  let πJ : A ⊗[K] B →ₐ[K] (A ⊗[K] B) ⧸ J := Ideal.Quotient.mkₐ K J
  let mapAB : A ⊗[K] B →ₐ[K] (A ⧸ I_A) ⊗[K] (B ⧸ I_B) := Algebra.TensorProduct.map πA πB
  have hker : ∀ z ∈ J, mapAB z = 0 := by
    have hle : J ≤ RingHom.ker mapAB.toRingHom := by
      refine sup_le ?_ ?_
      · rw [Ideal.map_le_iff_le_comap]
        intro a ha
        change mapAB (a ⊗ₜ[K] (1 : B)) = 0
        have ha0 : πA a = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr ha
        simp [mapAB, ha0]
      · rw [Ideal.map_le_iff_le_comap]
        intro b hb
        change mapAB ((1 : A) ⊗ₜ[K] b) = 0
        have hb0 : πB b = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hb
        simp [mapAB, hb0]
    exact fun z hz => hle hz
  let fwd : (A ⊗[K] B) ⧸ J →ₐ[K] (A ⧸ I_A) ⊗[K] (B ⧸ I_B) :=
    Ideal.Quotient.liftₐ J mapAB hker
  let ψA : A ⧸ I_A →ₐ[K] (A ⊗[K] B) ⧸ J :=
    Ideal.Quotient.liftₐ I_A (πJ.comp Algebra.TensorProduct.includeLeft) (fun a ha => by
      change πJ (a ⊗ₜ[K] (1 : B)) = 0
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ha))
  let ψB : B ⧸ I_B →ₐ[K] (A ⊗[K] B) ⧸ J :=
    Ideal.Quotient.liftₐ I_B (πJ.comp Algebra.TensorProduct.includeRight) (fun b hb => by
      change πJ ((1 : A) ⊗ₜ[K] b) = 0
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hb))
  let bwd : (A ⧸ I_A) ⊗[K] (B ⧸ I_B) →ₐ[K] (A ⊗[K] B) ⧸ J :=
    Algebra.TensorProduct.lift ψA ψB (fun _ _ => Commute.all _ _)
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply Algebra.TensorProduct.ext'
    intro x y
    rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
    rcases Ideal.Quotient.mk_surjective y with ⟨b, rfl⟩
    change fwd (bwd (πA a ⊗ₜ[K] πB b)) = πA a ⊗ₜ[K] πB b
    have h1 : bwd (πA a ⊗ₜ[K] πB b) = πJ (a ⊗ₜ[K] b) := by
      change πJ (a ⊗ₜ[K] (1 : B)) * πJ ((1 : A) ⊗ₜ[K] b) = πJ (a ⊗ₜ[K] b)
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [h1]
    rfl
  · apply Ideal.Quotient.algHom_ext K
    apply Algebra.TensorProduct.ext'
    intro a b
    change bwd (fwd (πJ (a ⊗ₜ[K] b))) = πJ (a ⊗ₜ[K] b)
    have h1 : fwd (πJ (a ⊗ₜ[K] b)) = πA a ⊗ₜ[K] πB b := rfl
    rw [h1]
    change πJ (a ⊗ₜ[K] (1 : B)) * πJ ((1 : A) ⊗ₜ[K] b) = πJ (a ⊗ₜ[K] b)
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- Over an algebraically closed field `K`, if `K[σ₁]/I₁` and `K[σ₂]/I₂` are integral domains,
then `K[σ₁ ⊕ σ₂]/(I₁ · K[σ₁ ⊕ σ₂] + I₂ · K[σ₁ ⊕ σ₂])` is an integral domain (Fact 6.3). -/
private lemma isDomain_quot_mvPolynomial_sum {K : Type} [Field K] [IsAlgClosed K]
    {σ₁ σ₂ : Type} (I₁ : Ideal (MvPolynomial σ₁ K)) (I₂ : Ideal (MvPolynomial σ₂ K))
    [IsDomain (MvPolynomial σ₁ K ⧸ I₁)] [IsDomain (MvPolynomial σ₂ K ⧸ I₂)] :
    IsDomain (MvPolynomial (σ₁ ⊕ σ₂) K ⧸
      (I₁.map (MvPolynomial.rename (R := K) Sum.inl).toRingHom ⊔
       I₂.map (MvPolynomial.rename (R := K) Sum.inr).toRingHom)) := by
  let A := MvPolynomial σ₁ K
  let B := MvPolynomial σ₂ K
  let eSum : A ⊗[K] B ≃ₐ[K] MvPolynomial (σ₁ ⊕ σ₂) K := MvPolynomial.tensorEquivSum K σ₁ σ₂ K
  let J_AB : Ideal (A ⊗[K] B) :=
    I₁.map (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[K] B) ⊔
    I₂.map (Algebra.TensorProduct.includeRight (R := K) (A := A) (B := B)).toRingHom
  let I_sum : Ideal (MvPolynomial (σ₁ ⊕ σ₂) K) :=
    I₁.map (MvPolynomial.rename (R := K) Sum.inl).toRingHom ⊔
    I₂.map (MvPolynomial.rename (R := K) Sum.inr).toRingHom
  have hL : eSum.toAlgHom.comp Algebra.TensorProduct.includeLeft =
      MvPolynomial.rename (R := K) Sum.inl := by
    apply MvPolynomial.algHom_ext; intro j
    change eSum (MvPolynomial.X j ⊗ₜ[K] 1) = MvPolynomial.rename Sum.inl (MvPolynomial.X j)
    rw [MvPolynomial.rename_X]
    exact MvPolynomial.tensorEquivSum_X_tmul_one j
  have hR : eSum.toAlgHom.comp Algebra.TensorProduct.includeRight =
      MvPolynomial.rename (R := K) Sum.inr := by
    apply MvPolynomial.algHom_ext; intro j
    change eSum (1 ⊗ₜ[K] MvPolynomial.X j) = MvPolynomial.rename Sum.inr (MvPolynomial.X j)
    rw [MvPolynomial.rename_X]
    exact MvPolynomial.tensorEquivSum_one_tmul_X j
  have hJ_map : J_AB.map eSum.toAlgHom.toRingHom = I_sum := by
    dsimp only [J_AB, I_sum]
    rw [Ideal.map_sup, Ideal.map_map, Ideal.map_map]
    have hL' : eSum.toAlgHom.toRingHom.comp
        (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[K] B) =
        (MvPolynomial.rename (R := K) Sum.inl).toRingHom :=
      RingHom.ext fun p => AlgHom.congr_fun hL p
    have hR' : eSum.toAlgHom.toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := K) (A := A) (B := B)).toRingHom =
        (MvPolynomial.rename (R := K) Sum.inr).toRingHom :=
      RingHom.ext fun p => AlgHom.congr_fun hR p
    rw [hL', hR']
  have : IsDomain ((A ⧸ I₁) ⊗[K] (B ⧸ I₂)) :=
    isDomain_tensorProduct_isAlgClosed K (A ⧸ I₁) (B ⧸ I₂)
  let eFinal : ((A ⧸ I₁) ⊗[K] (B ⧸ I₂)) ≃ₐ[K] (MvPolynomial (σ₁ ⊕ σ₂) K ⧸ I_sum) :=
    (quotTensorQuotEquiv (K := K) I₁ I₂).symm.trans (Ideal.quotientEquivAlg J_AB I_sum eSum hJ_map.symm)
  let f : (MvPolynomial (σ₁ ⊕ σ₂) K ⧸ I_sum) →+* ((A ⧸ I₁) ⊗[K] (B ⧸ I₂)) :=
    eFinal.symm.toAlgHom.toRingHom
  exact Function.Injective.isDomain f eFinal.symm.injective

/-- Over an algebraically closed field `K`, quotienting a disjoint-block polynomial ring
`K[X_r : r ∈ ι]` by prime polynomials `q_r ∈ K[X_r]` for `r ∈ S ⊆ ι` yields an integral domain
(iterated Fact 6.3). -/
private lemma isDomain_quot_span_disjoint_primes {K : Type} [Field K] [IsAlgClosed K] :
    ∀ (c : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset ι), S.card = c →
      ∀ (n : ι → ℕ) (q_small : ∀ r : ι, MvPolynomial (Fin (n r)) K),
      (∀ r ∈ S, Prime (q_small r)) →
      IsDomain (MvPolynomial (Σ r : ι, Fin (n r)) K ⧸
        Ideal.span ((fun r =>
          MvPolynomial.rename (fun j : Fin (n r) => (⟨r, j⟩ : Σ r : ι, Fin (n r)))
            (q_small r)) '' (S : Set ι))) := by
  classical
  intro c
  induction c with
  | zero =>
    intro ι _ _ S hcard n q_small _
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    rw [Finset.coe_empty, Set.image_empty, Ideal.span_empty]
    exact (Ideal.Quotient.isDomain_iff_prime _).mpr ⟨by simp, fun hab => mul_eq_zero.mp hab⟩
  | succ c ih =>
    intro ι _ _ S hcard n q_small hq
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨r₀, hr₀_mem⟩
    let S' : Finset ι := S.erase r₀
    have hr₀ : r₀ ∉ S' := Finset.notMem_erase r₀ S
    have hS_eq : S = insert r₀ S' := (Finset.insert_erase hr₀_mem).symm
    have hS'_card : S'.card = c := by
      change (S.erase r₀).card = c
      rw [Finset.card_erase_of_mem hr₀_mem, hcard]
      rfl
    let ι' := { r : ι // r ≠ r₀ }
    let S'_sub : Finset ι' := S'.attach.map
      ⟨fun (x : { x // x ∈ S' }) => (⟨x.1, fun h => hr₀ (h ▸ x.2)⟩ : ι'),
        fun x y h => Subtype.ext (congrArg (fun z : ι' => z.1) h)⟩
    have hS'_sub_card : S'_sub.card = c := by
      rw [Finset.card_map, Finset.card_attach, hS'_card]
    let n' : ι' → ℕ := fun r => n r.1
    let q'_small : ∀ r : ι', MvPolynomial (Fin (n' r)) K := fun r => q_small r.1
    have hq' : ∀ r ∈ S'_sub, Prime (q'_small r) := by
      intro r hr
      simp only [S'_sub, Finset.mem_map, Finset.mem_attach, true_and] at hr
      rcases hr with ⟨⟨x, hx⟩, rfl⟩
      exact hq x (Finset.mem_of_mem_erase hx)
    have hdom_rest : IsDomain (MvPolynomial (Σ r : ι', Fin (n' r)) K ⧸
        Ideal.span ((fun r =>
          MvPolynomial.rename (fun j : Fin (n' r) => (⟨r, j⟩ : Σ r : ι', Fin (n' r)))
            (q'_small r)) '' (S'_sub : Set ι'))) :=
      ih S'_sub hS'_sub_card n' q'_small hq'
    have hq₀ : Prime (q_small r₀) := hq r₀ hr₀_mem
    have hdom_r₀ : IsDomain (MvPolynomial (Fin (n r₀)) K ⧸ Ideal.span {q_small r₀}) :=
      (Ideal.Quotient.isDomain_iff_prime _).mpr ((Ideal.span_singleton_prime hq₀.ne_zero).mpr hq₀)
    let I₁ : Ideal (MvPolynomial (Fin (n r₀)) K) := Ideal.span {q_small r₀}
    let I₂ : Ideal (MvPolynomial (Σ r : ι', Fin (n' r)) K) :=
      Ideal.span ((fun r =>
        MvPolynomial.rename (fun j : Fin (n' r) => (⟨r, j⟩ : Σ r : ι', Fin (n' r)))
          (q'_small r)) '' (S'_sub : Set ι'))
    have hdom_sum : IsDomain (MvPolynomial (Fin (n r₀) ⊕ (Σ r : ι', Fin (n' r))) K ⧸
        (I₁.map (MvPolynomial.rename (R := K) Sum.inl).toRingHom ⊔
         I₂.map (MvPolynomial.rename (R := K) Sum.inr).toRingHom)) :=
      isDomain_quot_mvPolynomial_sum I₁ I₂
    -- Transport along `eIdx : Fin (n r₀) ⊕ (Σ r : ι', Fin (n' r)) ≃ Σ r : ι, Fin (n r)`
    let eIdx : (Fin (n r₀) ⊕ (Σ r : ι', Fin (n' r))) ≃ (Σ r : ι, Fin (n r)) :=
      { toFun := Sum.elim (fun j => ⟨r₀, j⟩) (fun x => ⟨x.1.1, x.2⟩)
        invFun := fun x =>
          if h : x.1 = r₀ then Sum.inl (h ▸ x.2)
          else Sum.inr ⟨⟨x.1, h⟩, x.2⟩
        left_inv := by
          rintro (j | ⟨⟨r, hr⟩, j⟩)
          · simp
          · simp [hr]
        right_inv := by
          rintro ⟨r, j⟩
          by_cases h : r = r₀
          · subst h; simp
          · simp [h] }
    let eRen : MvPolynomial (Fin (n r₀) ⊕ (Σ r : ι', Fin (n' r))) K ≃ₐ[K]
        MvPolynomial (Σ r : ι, Fin (n r)) K :=
      MvPolynomial.renameEquiv K eIdx
    let I_sum : Ideal (MvPolynomial (Fin (n r₀) ⊕ (Σ r : ι', Fin (n' r))) K) :=
      I₁.map (MvPolynomial.rename (R := K) Sum.inl).toRingHom ⊔
      I₂.map (MvPolynomial.rename (R := K) Sum.inr).toRingHom
    let I_tot : Ideal (MvPolynomial (Σ r : ι, Fin (n r)) K) :=
      Ideal.span ((fun r =>
        MvPolynomial.rename (fun j : Fin (n r) => (⟨r, j⟩ : Σ r : ι, Fin (n r)))
          (q_small r)) '' (S : Set ι))
    have hmap_eq : I_sum.map eRen.toAlgHom.toRingHom = I_tot := by
      have h1 : (I₁.map (MvPolynomial.rename (R := K) Sum.inl).toRingHom).map
          eRen.toAlgHom.toRingHom =
          Ideal.span (Set.singleton (MvPolynomial.rename
            (fun j : Fin (n r₀) => (⟨r₀, j⟩ : Σ r : ι, Fin (n r))) (q_small r₀))) := by
        dsimp only [I₁]
        rw [Ideal.map_map, Ideal.map_span, Set.image_singleton]
        congr 1
        refine Set.singleton_eq_singleton_iff.mpr ?_
        change MvPolynomial.rename eIdx (MvPolynomial.rename Sum.inl (q_small r₀)) = _
        rw [MvPolynomial.rename_rename]
        rfl
      have h2 : (I₂.map (MvPolynomial.rename (R := K) Sum.inr).toRingHom).map
          eRen.toAlgHom.toRingHom =
          Ideal.span ((fun r => MvPolynomial.rename
            (fun j : Fin (n r) => (⟨r, j⟩ : Σ r : ι, Fin (n r))) (q_small r)) '' (S' : Set ι)) := by
        dsimp only [I₂]
        rw [Ideal.map_map, Ideal.map_span]
        congr 1
        ext y
        simp only [Set.mem_image, Finset.mem_coe, S'_sub, Finset.mem_map, Finset.mem_attach,
          true_and]
        constructor
        · rintro ⟨_, ⟨⟨r, hr⟩, ⟨⟨r₁, hr₁⟩, hreq⟩, rfl⟩, rfl⟩
          have hr_eq : r = r₁ := congrArg Subtype.val hreq.symm
          subst hr_eq
          refine ⟨r, hr₁, ?_⟩
          change _ = MvPolynomial.rename eIdx (MvPolynomial.rename Sum.inr _)
          rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]
          rfl
        · rintro ⟨r, hr, rfl⟩
          have hr_ne : r ≠ r₀ := fun h => hr₀ (h ▸ hr)
          refine ⟨_, ⟨⟨r, hr_ne⟩, ⟨⟨r, hr⟩, rfl⟩, rfl⟩, ?_⟩
          change MvPolynomial.rename eIdx (MvPolynomial.rename Sum.inr _) = _
          rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]
          rfl
      dsimp only [I_sum]
      rw [Ideal.map_sup, h1, h2, ← Ideal.span_union]
      dsimp only [I_tot]
      rw [hS_eq, Finset.coe_insert, Set.image_insert_eq, Set.insert_eq]
      rfl
    let eQuot : (MvPolynomial (Fin (n r₀) ⊕ (Σ r : ι', Fin (n' r))) K ⧸ I_sum) ≃ₐ[K]
        (MvPolynomial (Σ r : ι, Fin (n r)) K ⧸ I_tot) :=
      Ideal.quotientEquivAlg I_sum I_tot eRen hmap_eq.symm
    exact Function.Injective.isDomain eQuot.symm.toRingHom eQuot.symm.injective

/-- Core polynomial-ring step (Step 5): Leibniz + weighted Euler + Fact 6.3 prime chain +
Krull's height theorem yields `m ≤ 2 * s₁`. -/
private lemma disjoint_block_prime_chain_height {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {m s₁ d : ℕ} (hd : 2 ≤ d) (nX : Fin m → ℕ)
    (wX : (Σ r : Fin m, Fin (nX r)) → ℕ)
    (F_small : ∀ r : Fin m, MvPolynomial (Fin (nX r)) K)
    (hF_nz : ∀ r, F_small r ≠ 0)
    (hF_wh : ∀ r, (MvPolynomial.rename (fun j : Fin (nX r) => (⟨r, j⟩ : Σ r : Fin m, Fin (nX r)))
      (F_small r)).IsWeightedHomogeneous wX d)
    (a_bar b_bar : Fin s₁ → MvPolynomial (Σ r : Fin m, Fin (nX r)) K)
    (ha_zero : ∀ u, MvPolynomial.eval 0 (a_bar u) = 0)
    (hb_zero : ∀ u, MvPolynomial.eval 0 (b_bar u) = 0)
    (hEq : ∑ r : Fin m,
        MvPolynomial.rename (fun j : Fin (nX r) => (⟨r, j⟩ : Σ r : Fin m, Fin (nX r))) (F_small r) =
      ∑ u : Fin s₁, a_bar u * b_bar u) :
    m ≤ 2 * s₁ := by
  classical
  let P_ring := MvPolynomial (Σ r : Fin m, Fin (nX r)) K
  let F : Fin m → P_ring := fun r =>
    MvPolynomial.rename (fun j : Fin (nX r) => (⟨r, j⟩ : Σ r : Fin m, Fin (nX r))) (F_small r)
  let S_gen : Finset P_ring := (Finset.univ.image a_bar) ∪ (Finset.univ.image b_bar)
  have hS_card : S_gen.card ≤ 2 * s₁ := by
    calc S_gen.card
        ≤ (Finset.univ.image a_bar).card + (Finset.univ.image b_bar).card :=
          Finset.card_union_le _ _
      _ ≤ Finset.univ.card + Finset.univ.card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * s₁ := by simp [two_mul]
  let I : Ideal P_ring := Ideal.span (S_gen : Set P_ring)
  let m0 : Ideal P_ring := RingHom.ker (MvPolynomial.eval (0 : (Σ r : Fin m, Fin (nX r)) → K))
  have hm0_prime : m0.IsPrime := RingHom.ker_isPrime _
  have hI_le_m0 : I ≤ m0 := by
    rw [Ideal.span_le]
    intro g hg
    simp only [S_gen, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image,
      Finset.mem_univ, true_and] at hg
    rcases hg with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact ha_zero u
    · exact hb_zero u
  obtain ⟨p, hp_min, hp_le_m0⟩ := Ideal.exists_minimalPrimes_le hI_le_m0
  have hp_prime : p.IsPrime := hp_min.1.1
  have hI_le_p : I ≤ p := hp_min.1.2
  have hp_height_le : p.height ≤ (2 * s₁ : ℕ∞) := by
    calc p.height
        ≤ (S_gen.card : ℕ∞) := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hp_min
      _ ≤ (2 * s₁ : ℕ∞) := by exact_mod_cast hS_card
  -- Leibniz + weighted Euler: `F r ∈ p` for every `r : Fin m`
  have hF_mem_p : ∀ r : Fin m, F r ∈ p := by
    intro r
    have hpderiv_mem : ∀ t : Σ r' : Fin m, Fin (nX r'), MvPolynomial.pderiv t (F r) ∈ p := by
      intro t
      by_cases htr : t.1 = r
      · have hL : MvPolynomial.pderiv t (∑ r' : Fin m, F r') = MvPolynomial.pderiv t (F r) := by
          rw [map_sum, Finset.sum_eq_single r]
          · intro r' _ hr'
            apply MvPolynomial.pderiv_eq_zero_of_notMem_vars
            intro hmem
            have hvars := MvPolynomial.vars_rename
              (fun j : Fin (nX r') => (⟨r', j⟩ : Σ r : Fin m, Fin (nX r))) (F_small r') hmem
            simp only [Finset.mem_image] at hvars
            rcases hvars with ⟨j, _, hj⟩
            exact hr' (congrArg Sigma.fst hj |>.trans htr)
          · intro h; exact absurd (Finset.mem_univ r) h
        have hR : MvPolynomial.pderiv t (∑ u : Fin s₁, a_bar u * b_bar u) ∈ p := by
          rw [map_sum]
          refine Ideal.sum_mem p fun u _ => ?_
          rw [Derivation.leibniz]
          have ha_mem : a_bar u ∈ p := hI_le_p (Ideal.subset_span (by
            simp [S_gen]))
          have hb_mem : b_bar u ∈ p := hI_le_p (Ideal.subset_span (by
            simp [S_gen]))
          exact Ideal.add_mem p (p.mul_mem_right _ ha_mem) (p.mul_mem_right _ hb_mem)
        rw [← hL, hEq]
        exact hR
      · have h0 : MvPolynomial.pderiv t (F r) = 0 := by
          apply MvPolynomial.pderiv_eq_zero_of_notMem_vars
          intro hmem
          have hvars := MvPolynomial.vars_rename
            (fun j : Fin (nX r) => (⟨r, j⟩ : Σ r : Fin m, Fin (nX r))) (F_small r) hmem
          simp only [Finset.mem_image] at hvars
          rcases hvars with ⟨j, _, hj⟩
          exact htr (congrArg Sigma.fst hj).symm
        rw [h0]
        exact p.zero_mem
    have heuler := (hF_wh r).sum_weight_X_mul_pderiv
    have hsmul_mem : d • F r ∈ p := by
      rw [← heuler]
      refine Ideal.sum_mem p fun t _ => ?_
      rw [nsmul_eq_mul]
      exact p.mul_mem_left _ (p.mul_mem_left _ (hpderiv_mem t))
    have hd_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul_eq : MvPolynomial.C (d : K) * F r = d • F r := by
      rw [map_natCast, nsmul_eq_mul]
    have hC_mem : MvPolynomial.C (d : K) * F r ∈ p := hmul_eq ▸ hsmul_mem
    have hinv : MvPolynomial.C ((d : K)⁻¹) * (MvPolynomial.C (d : K) * F r) = F r := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd_ne, map_one, one_mul]
    rw [← hinv]
    exact p.mul_mem_left _ hC_mem
  -- Factor each `F_small r` to find a prime factor `q_small r` whose lift `q r` lies in `p`
  have hex_q : ∀ r : Fin m, ∃ q : MvPolynomial (Fin (nX r)) K,
      Prime q ∧
      MvPolynomial.rename (fun j : Fin (nX r) => (⟨r, j⟩ : Σ r : Fin m, Fin (nX r))) q ∈ p := by
    intro r
    have hnot_unit : ¬ IsUnit (F_small r) := by
      intro hu
      have hFr_unit : IsUnit (F r) := hu.map (MvPolynomial.rename _).toRingHom
      exact hp_prime.ne_top (Ideal.eq_top_of_isUnit_mem p (hF_mem_p r) hFr_unit)
    obtain ⟨f_list, hf_prime, h_assoc⟩ :=
      UniqueFactorizationMonoid.exists_prime_factors (F_small r) (hF_nz r)
    rcases h_assoc with ⟨u, hu⟩
    have hprod_mem :
        MvPolynomial.rename (fun j : Fin (nX r) => (⟨r, j⟩ : Σ r : Fin m, Fin (nX r)))
          f_list.prod ∈ p := by
      have hFr : F r =
          MvPolynomial.rename (fun j : Fin (nX r) => (⟨r, j⟩ : Σ r : Fin m, Fin (nX r)))
            f_list.prod *
          MvPolynomial.rename (fun j : Fin (nX r) => (⟨r, j⟩ : Σ r : Fin m, Fin (nX r)))
            (u : MvPolynomial (Fin (nX r)) K) := by
        change MvPolynomial.rename _ (F_small r) = _
        rw [← hu, map_mul]
      have hu_unit : IsUnit
          (MvPolynomial.rename (fun j : Fin (nX r) => (⟨r, j⟩ : Σ r : Fin m, Fin (nX r)))
            (u : MvPolynomial (Fin (nX r)) K)) :=
        u.isUnit.map (MvPolynomial.rename _).toRingHom
      have hmem := hF_mem_p r
      rw [hFr] at hmem
      rcases hp_prime.mem_or_mem hmem with h1 | h2
      · exact h1
      · exact absurd (Ideal.eq_top_of_isUnit_mem p h2 hu_unit) hp_prime.ne_top
    have hmem_list : ∀ l : Multiset (MvPolynomial (Fin (nX r)) K),
        MvPolynomial.rename (fun j : Fin (nX r) => (⟨r, j⟩ : Σ r : Fin m, Fin (nX r))) l.prod ∈ p →
        ∃ q ∈ l,
          MvPolynomial.rename (fun j : Fin (nX r) => (⟨r, j⟩ : Σ r : Fin m, Fin (nX r))) q ∈ p := by
      intro l
      induction l using Multiset.induction_on with
      | empty =>
        intro h1
        simp only [Multiset.prod_zero, map_one] at h1
        exact absurd (Ideal.eq_top_of_isUnit_mem p h1 isUnit_one) hp_prime.ne_top
      | cons a s ih_l =>
        intro hcons
        rw [Multiset.prod_cons, map_mul] at hcons
        rcases hp_prime.mem_or_mem hcons with ha | hs
        · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
        · rcases ih_l hs with ⟨q, hqs, hqp⟩
          exact ⟨q, Multiset.mem_cons_of_mem hqs, hqp⟩
    rcases hmem_list f_list hprod_mem with ⟨q, hq_in, hq_p⟩
    exact ⟨q, hf_prime q hq_in, hq_p⟩
  choose q_small hq_prime hq_mem_p using hex_q
  let q : Fin m → P_ring := fun r =>
    MvPolynomial.rename (fun j : Fin (nX r) => (⟨r, j⟩ : Σ r : Fin m, Fin (nX r))) (q_small r)
  have hq_eval0 : ∀ r : Fin m, MvPolynomial.eval (0 : Fin (nX r) → K) (q_small r) = 0 := by
    intro r
    have hmem_m0 : q r ∈ m0 := hp_le_m0 (hq_mem_p r)
    change MvPolynomial.eval (0 : (Σ r : Fin m, Fin (nX r)) → K) (q r) = 0 at hmem_m0
    simpa [q, MvPolynomial.eval_rename] using hmem_m0
  -- Ascending chain of prime ideals `P_k = (q_0, ..., q_{k-1})` for `k : Fin (m + 1)`
  let S_k : Fin (m + 1) → Finset (Fin m) := fun k => Finset.univ.filter (fun r : Fin m => r.val < k.val)
  let P_k : Fin (m + 1) → Ideal P_ring := fun k => Ideal.span (q '' (S_k k : Set (Fin m)))
  have hP_prime : ∀ k : Fin (m + 1), (P_k k).IsPrime := by
    intro k
    rw [← Ideal.Quotient.isDomain_iff_prime]
    exact isDomain_quot_span_disjoint_primes (S_k k).card (S_k k) rfl nX q_small
      (fun r _ => hq_prime r)
  have hP_strict : StrictMono (fun k : Fin (m + 1) =>
      (⟨P_k k, hP_prime k⟩ : PrimeSpectrum P_ring)) := by
    refine Fin.strictMono_iff_lt_succ.mpr fun k => ?_
    change P_k k.castSucc < P_k k.succ
    rw [lt_iff_le_and_ne]
    refine ⟨Ideal.span_mono (Set.image_mono (Finset.coe_subset.mpr ?_)), ?_⟩
    · intro r hr
      simp only [S_k, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc,
        Fin.val_succ] at hr ⊢
      omega
    · intro heq
      have hqk_in : q k ∈ P_k k.castSucc := by
        rw [heq]
        exact Ideal.subset_span ⟨k, by simp [S_k], rfl⟩
      -- Project onto block `k` by killing all blocks `r ≠ k`
      let πk : P_ring →ₐ[K] MvPolynomial (Fin (nX k)) K :=
        MvPolynomial.aeval (fun x : Σ r : Fin m, Fin (nX r) =>
          if h : x.1 = k then MvPolynomial.X (h ▸ x.2) else 0)
      have hπk_kill : ∀ g ∈ P_k k.castSucc, πk g = 0 := by
        intro g hg
        refine Submodule.span_induction (p := fun g _ => πk g = 0) ?_ (map_zero _)
          (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
          (fun a _ _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hg
        intro y hy
        simp only [Set.mem_image, Finset.mem_coe, S_k, Finset.mem_filter, Finset.mem_univ,
          true_and, Fin.val_castSucc] at hy
        rcases hy with ⟨r, hr_lt, rfl⟩
        have hr_ne : r ≠ k := fun h => by subst h; exact lt_irrefl _ hr_lt
        have hcomp : πk.comp (MvPolynomial.rename (R := K)
            (fun j : Fin (nX r) => (⟨r, j⟩ : Σ r : Fin m, Fin (nX r)))) =
            (Algebra.ofId K (MvPolynomial (Fin (nX k)) K)).comp
              (MvPolynomial.aeval (0 : Fin (nX r) → K)) := by
          apply MvPolynomial.algHom_ext; intro j
          rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.rename_X, MvPolynomial.aeval_X,
            MvPolynomial.aeval_X]
          simp [hr_ne]
        change πk (MvPolynomial.rename _ (q_small r)) = 0
        rw [← AlgHom.comp_apply, hcomp, AlgHom.comp_apply]
        have hev : MvPolynomial.aeval (0 : Fin (nX r) → K) (q_small r) =
            MvPolynomial.eval (0 : Fin (nX r) → K) (q_small r) := rfl
        rw [hev, hq_eval0 r, map_zero]
      have hπk_qk : πk (q k) = q_small k := by
        have hcomp : πk.comp (MvPolynomial.rename (R := K)
            (fun j : Fin (nX k) => (⟨k, j⟩ : Σ r : Fin m, Fin (nX r)))) =
            AlgHom.id K (MvPolynomial (Fin (nX k)) K) := by
          apply MvPolynomial.algHom_ext; intro j
          rw [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.rename_X]
          dsimp only [πk]
          rw [MvPolynomial.aeval_X]
          simp
        exact AlgHom.congr_fun hcomp (q_small k)
      have h0 : q_small k = 0 := by
        rw [← hπk_qk]
        exact hπk_kill (q k) hqk_in
      exact (hq_prime k).ne_zero h0
  have hPm_le_p : P_k (Fin.last m) ≤ p := by
    rw [Ideal.span_le]
    intro y hy
    simp only [Set.mem_image] at hy
    rcases hy with ⟨r, _, rfl⟩
    exact hq_mem_p r
  let chain : LTSeries (PrimeSpectrum P_ring) :=
    { length := m
      toFun := fun k => ⟨P_k k, hP_prime k⟩
      step := fun k => hP_strict Fin.castSucc_lt_succ }
  have hchain_le : (m : ℕ∞) ≤ p.height := by
    rw [PrimeSpectrum.height_eq_orderHeight ⟨p, hp_prime⟩]
    exact Order.length_le_height (show chain.last ≤ ⟨p, hp_prime⟩ from hPm_le_p)
  have hm_enat : (m : ℕ∞) ≤ (2 * s₁ : ℕ∞) := le_trans hchain_le hp_height_le
  exact_mod_cast hm_enat

/-! ## 3. Main Theorem: Lemma 5.1 (`disjoint_block_collapse_bound_impl`) -/

/-- **Lemma 5.1 (Disjoint-Block Collapse Bound, AH20-only proof)**: Let `U ⊆ S_{≤ e}` be `B`-strong,
`R = S / ⟨U⟩`, and `Y₀ ⊕ X₁ ⊕ ... ⊕ X_m ⊆ R_{≤ d - 1}` be `regH B (vecLtDeg e d (2 * s₁))`-lifted
strong over `U`. If `f_r ∈ K[X_r]_d` (`r : Fin m`) are nonzero modulo `Y₀.ideal` and `m > 2 * s₁`,
then `∑_r f_r` has no `s₁`-collapse modulo `Y₀.ideal`. -/
theorem disjoint_block_collapse_bound {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e d m s₁ : ℕ} (hN : 1 ≤ N) (hd : 2 ≤ d) (hde : d ≤ e) (hs₁ : 1 ≤ s₁)
    {B : StrengthFn e} (hB : IsAHSufficient e B)
    {U : GradedSubspace K N e}
    (Y₀ : QuotGradedSubspace U) (X : Fin m → QuotGradedSubspace U)
    (hY₀_deg : ∀ i : Fin e, d - 1 < i.val + 1 → Y₀.piece i = ⊥)
    (hX_deg : ∀ r : Fin m, ∀ i : Fin e, d - 1 < i.val + 1 → (X r).piece i = ⊥)
    (V_tot : QuotGradedSubspace U)
    (hV_piece : ∀ i : Fin e, V_tot.piece i = Y₀.piece i ⊔ ⨆ r : Fin m, (X r).piece i)
    (hDisj : ∀ i : Fin e, Y₀.piece i ⊓ (⨆ r : Fin m, (X r).piece i) = ⊥)
    (hX_indep : ∀ i : Fin e, iSupIndep (fun r : Fin m => (X r).piece i))
    (hV_strong : V_tot.IsLiftedStrong (regH B (vecLtDeg e d (2 * s₁))))
    (f : Fin m → U.quotRing)
    (hf_mem : ∀ r, f r ∈ (X r).subalgebra)
    (hf_hom : ∀ r, IsQuotForm U d (f r))
    (hf_nz : ∀ r, f r ∉ Y₀.ideal)
    (hCol : ∃ (G : Fin s₁ → U.quotRing) (degG : Fin s₁ → ℕ),
      (∀ j, 1 ≤ degG j ∧ degG j < d ∧ IsQuotForm U (degG j) (G j)) ∧
      (∑ r : Fin m, f r) ∈ Y₀.ideal ⊔ Ideal.span (Set.range G)) :
    m ≤ 2 * s₁ := by
  classical
  have _ := And.intro hs₁ (And.intro hY₀_deg hX_deg)
  have he : 1 ≤ e := by omega
  -- Step 1: Homogeneous collapse extraction via `quotHomogComp U d`
  rcases hCol with ⟨G, degG, hdegG, hmem_col⟩
  rw [Submodule.mem_sup] at hmem_col
  rcases hmem_col with ⟨y₀, hy₀, g_sum, hg_sum, hsum_eq⟩
  rw [Ideal.mem_span_range_iff_exists_fun] at hg_sum
  rcases hg_sum with ⟨A, hA_eq⟩
  let y₀' : U.quotRing := quotHomogComp U d y₀
  have hy₀' : y₀' ∈ Y₀.ideal := quotHomogComp_mem_ideal U Y₀ d hy₀
  let A' : Fin s₁ → U.quotRing := fun u => quotHomogComp U (d - degG u) (A u)
  let degA' : Fin s₁ → ℕ := fun u => d - degG u
  have hdegA' : ∀ u, 1 ≤ degA' u ∧ degA' u < d ∧ IsQuotForm U (degA' u) (A' u) := by
    intro u
    rcases hdegG u with ⟨h1, h2, _⟩
    dsimp only [degA']
    exact ⟨by omega, by omega, quotHomogComp_isQuotForm U (d - degG u) (A u)⟩
  have hcol_hom : ∑ r : Fin m, f r = y₀' + ∑ u : Fin s₁, A' u * G u := by
    have h1 : quotHomogComp U d (∑ r : Fin m, f r) = ∑ r : Fin m, f r := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ => (isQuotForm_iff_quotHomogComp U d _).mp (hf_hom r)
    rw [← h1, ← hsum_eq, ← hA_eq, map_add, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    exact quotHomogComp_mul_of_isQuotForm_right U (le_of_lt (hdegG u).2.1) (hdegG u).2.2
  -- Step 2: `B`-hull `W` of the `2 * s₁` collapse factors `{A'_u, G_u}`
  let fac : Fin s₁ ⊕ Fin s₁ → U.quotRing := Sum.elim A' G
  let degFac : Fin s₁ ⊕ Fin s₁ → ℕ := Sum.elim degA' degG
  have hdegFac : ∀ j, 1 ≤ degFac j ∧ degFac j < d ∧ IsQuotForm U (degFac j) (fac j) := by
    rintro (u | u)
    · exact hdegA' u
    · exact hdegG u
  let Z : QuotGradedSubspace U :=
    { piece := fun i => Submodule.span K { x | ∃ j : Fin s₁ ⊕ Fin s₁, degFac j = i.val + 1 ∧ x = fac j }
      isQuotForm := fun i x hx => by
        refine Submodule.span_induction
          (p := fun z _ => IsQuotForm U (i.val + 1) z) ?_
          ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, map_zero _⟩
          (fun _ _ _ _ ha hb => by
            rcases ha with ⟨Fa, hFa, rfl⟩; rcases hb with ⟨Fb, hFb, rfl⟩
            exact ⟨Fa + Fb, hFa.add hFb, map_add _ _ _⟩)
          (fun c _ _ ha => by
            rcases ha with ⟨Fa, hFa, rfl⟩
            refine ⟨c • Fa, ?_, map_smul _ _ _⟩
            simpa [MvPolynomial.smul_eq_C_mul] using
              (MvPolynomial.isHomogeneous_C (Fin N) c).mul hFa) hx
        rintro _ ⟨j, hj, rfl⟩
        exact hj ▸ (hdegFac j).2.2 }
  have hZ_deg : ∀ i : Fin e, d - 1 < i.val + 1 → Z.piece i = ⊥ := by
    intro i hi
    rw [Submodule.span_eq_bot]
    rintro _ ⟨j, hj, rfl⟩
    have := (hdegFac j).2.1
    omega
  have hZ_dim : vecLe Z.dimSeq (vecLtDeg e d (2 * s₁)) := by
    intro i
    change Module.finrank K (Z.piece i) ≤ if i.val + 1 < d then 2 * s₁ else 0
    split_ifs with hi
    · let Sfac : Finset U.quotRing := Finset.univ.image fac
      have hle_span : Z.piece i ≤ Submodule.span K (Sfac : Set U.quotRing) :=
        Submodule.span_mono (by
          rintro _ ⟨j, _, rfl⟩
          exact Finset.mem_coe.mpr (Finset.mem_image_of_mem fac (Finset.mem_univ j)))
      have hfin : FiniteDimensional K (Submodule.span K (Sfac : Set U.quotRing)) :=
        FiniteDimensional.span_of_finite K Sfac.finite_toSet
      calc Module.finrank K (Z.piece i)
          ≤ Module.finrank K (Submodule.span K (Sfac : Set U.quotRing)) :=
            Submodule.finrank_mono hle_span
        _ ≤ Sfac.card := by simpa using finrank_span_le_card (R := K) (Sfac : Set U.quotRing)
        _ ≤ Fintype.card (Fin s₁ ⊕ Fin s₁) := Finset.card_image_le
        _ = 2 * s₁ := by simp [two_mul]
    · have hbot : Z.piece i = ⊥ := hZ_deg i (by omega)
      rw [hbot, finrank_bot]
  obtain ⟨W, hV_disj_W, hVW_strong, hsub_le, _, _, hW_deg_all⟩ :=
    (regPair_spec hB.1 (vecLtDeg e d (2 * s₁))).2.2.2.2 K N hN U V_tot Z hV_strong hZ_dim
  have hW_deg : ∀ i : Fin e, d - 1 < i.val + 1 → W.piece i = ⊥ :=
    hW_deg_all (d - 1) hZ_deg
  -- Step 3: Combined `BasisLift` for `V_tot.sup W = Y₀ ⊕ (⨁_r X_r) ⊕ W`
  obtain ⟨nY, bY, _⟩ := exists_basisLift U Y₀
  have hX_bl : ∀ r : Fin m, ∃ nX : ℕ, Nonempty (BasisLift (X r) nX) := fun r => by
    obtain ⟨nX, bX, _⟩ := exists_basisLift U (X r)
    exact ⟨nX, ⟨bX⟩⟩
  choose nX hX_ne using hX_bl
  let bX : ∀ r : Fin m, BasisLift (X r) (nX r) := fun r => (hX_ne r).some
  obtain ⟨nW, bW, _⟩ := exists_basisLift U W
  let σ := Fin nY ⊕ ((Σ r : Fin m, Fin (nX r)) ⊕ Fin nW)
  let eσ : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let polyσ : σ → MvPolynomial (Fin N) K :=
    Sum.elim bY.poly (Sum.elim (fun x => (bX x.1).poly x.2) bW.poly)
  let degσ : σ → Fin e :=
    Sum.elim bY.deg (Sum.elim (fun x => (bX x.1).deg x.2) bW.deg)
  let valσ : σ → U.quotRing := fun s => U.quotMap (polyσ s)
  have hval_hom : ∀ s : σ, IsQuotForm U ((degσ s).val + 1) (valσ s) := by
    rintro (a | (⟨r, j⟩ | k))
    · exact ⟨bY.poly a, bY.isHomogeneous a, rfl⟩
    · exact ⟨(bX r).poly j, (bX r).isHomogeneous j, rfl⟩
    · exact ⟨bW.poly k, bW.isHomogeneous k, rfl⟩
  have hval_mem_piece : ∀ s : σ, valσ s ∈ (V_tot.sup W).piece (degσ s) := by
    rintro (a | (⟨r, j⟩ | k))
    · exact Submodule.mem_sup_left (by rw [hV_piece]; exact Submodule.mem_sup_left (bY.mem_piece a))
    · exact Submodule.mem_sup_left (by
        rw [hV_piece]; exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem r ((bX r).mem_piece j)))
    · exact Submodule.mem_sup_right (bW.mem_piece k)
  have hval_li : LinearIndependent K valσ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hdeg_zero : ∀ i : Fin e,
        (∑ a : Fin nY with bY.deg a = i, c (Sum.inl a) • U.quotMap (bY.poly a) = 0) ∧
        (∀ r : Fin m, ∑ j : Fin (nX r) with (bX r).deg j = i,
          c (Sum.inr (Sum.inl ⟨r, j⟩)) • U.quotMap ((bX r).poly j) = 0) ∧
        (∑ k : Fin nW with bW.deg k = i, c (Sum.inr (Sum.inr k)) • U.quotMap (bW.poly k) = 0) := by
      intro i
      have hci : quotHomogComp U (i.val + 1) (∑ s : σ, c s • valσ s) = 0 := by
        rw [hc, map_zero]
      rw [map_sum] at hci
      have hterm : ∀ s : σ, quotHomogComp U (i.val + 1) (c s • valσ s) =
          if degσ s = i then c s • valσ s else 0 := by
        intro s
        rw [map_smul, quotHomogComp_of_isQuotForm U (hval_hom s)]
        by_cases hs : degσ s = i
        · simp [hs]
        · have hne : (degσ s).val ≠ i.val := fun h => hs (Fin.ext h)
          simp [hs, hne]
      simp_rw [hterm] at hci
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma] at hci
      simp only [degσ, valσ, polyσ, Sum.elim_inl, Sum.elim_inr] at hci
      let vY : U.quotRing := ∑ a : Fin nY with bY.deg a = i, c (Sum.inl a) • U.quotMap (bY.poly a)
      let vX : Fin m → U.quotRing := fun r =>
        ∑ j : Fin (nX r) with (bX r).deg j = i,
          c (Sum.inr (Sum.inl ⟨r, j⟩)) • U.quotMap ((bX r).poly j)
      let vW : U.quotRing := ∑ k : Fin nW with bW.deg k = i,
        c (Sum.inr (Sum.inr k)) • U.quotMap (bW.poly k)
      have hvY_mem : vY ∈ Y₀.piece i :=
        Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _
          ((Finset.mem_filter.mp ha).2 ▸ bY.mem_piece a)
      have hvX_mem : ∀ r, vX r ∈ (X r).piece i := fun r =>
        Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
          ((Finset.mem_filter.mp hj).2 ▸ (bX r).mem_piece j)
      have hvW_mem : vW ∈ W.piece i :=
        Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _
          ((Finset.mem_filter.mp hk).2 ▸ bW.mem_piece k)
      have hsum_eq0 : (vY + ∑ r : Fin m, vX r) + vW = 0 := by
        have h1 : vY = ∑ a : Fin nY, if bY.deg a = i then c (Sum.inl a) • U.quotMap (bY.poly a) else 0 := by
          simp [vY, Finset.sum_filter]
        have h2 : ∀ r, vX r = ∑ j : Fin (nX r),
            if (bX r).deg j = i then c (Sum.inr (Sum.inl ⟨r, j⟩)) • U.quotMap ((bX r).poly j) else 0 :=
          fun r => by simp [vX, Finset.sum_filter]
        have h3 : vW = ∑ k : Fin nW,
            if bW.deg k = i then c (Sum.inr (Sum.inr k)) • U.quotMap (bW.poly k) else 0 := by
          simp [vW, Finset.sum_filter]
        rw [h1, h3]
        simp_rw [h2]
        rw [add_assoc]
        exact hci
      have hvV_mem : vY + ∑ r : Fin m, vX r ∈ V_tot.piece i := by
        rw [hV_piece i]
        exact Submodule.add_mem_sup hvY_mem
          (Submodule.sum_mem _ fun r _ => Submodule.mem_iSup_of_mem r (hvX_mem r))
      have hvW0 : vW = 0 := by
        have hneg : vW = -(vY + ∑ r : Fin m, vX r) := eq_neg_of_add_eq_zero_right hsum_eq0
        have hmem : vW ∈ V_tot.piece i ⊓ W.piece i :=
          ⟨hneg ▸ Submodule.neg_mem _ hvV_mem, hvW_mem⟩
        rw [hV_disj_W i, Submodule.mem_bot] at hmem
        exact hmem
      have hvYX0 : vY + ∑ r : Fin m, vX r = 0 := by
        rw [hvW0, add_zero] at hsum_eq0
        exact hsum_eq0
      have hvY0 : vY = 0 := by
        have hneg : vY = -(∑ r : Fin m, vX r) := eq_neg_of_add_eq_zero_left hvYX0
        have hmem : vY ∈ Y₀.piece i ⊓ ⨆ r : Fin m, (X r).piece i :=
          ⟨hvY_mem, hneg ▸ Submodule.neg_mem _ (Submodule.sum_mem _ fun r _ =>
            Submodule.mem_iSup_of_mem r (hvX_mem r))⟩
        rw [hDisj i, Submodule.mem_bot] at hmem
        exact hmem
      have hvXsum0 : ∑ r : Fin m, vX r = 0 := by
        rw [hvY0, zero_add] at hvYX0
        exact hvYX0
      have hvX0 : ∀ r : Fin m, vX r = 0 := by
        intro r
        have hmem : vX r ∈ (X r).piece i ⊓ ⨆ (r' : Fin m) (_ : r' ≠ r), (X r').piece i := by
          refine ⟨hvX_mem r, ?_⟩
          have hneg : vX r = -(∑ r' ∈ Finset.univ.erase r, vX r') := by
            have hadd := Finset.add_sum_erase Finset.univ vX (Finset.mem_univ r)
            rw [hvXsum0] at hadd
            exact eq_neg_of_add_eq_zero_left hadd
          rw [hneg]
          refine Submodule.neg_mem _ (Submodule.sum_mem _ fun r' hr' => ?_)
          exact Submodule.mem_iSup_of_mem r'
            (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hr') (hvX_mem r'))
        rw [(hX_indep i r).eq_bot, Submodule.mem_bot] at hmem
        exact hmem
      exact ⟨hvY0, hvX0, hvW0⟩
    rintro (a | (⟨r, j⟩ | k))
    · have hsumY : ∑ a' : Fin nY, c (Sum.inl a') • U.quotMap (bY.poly a') = 0 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := bY.deg) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        exact Finset.sum_eq_zero fun i _ => (hdeg_zero i).1
      exact Fintype.linearIndependent_iff.mp bY.linIndep _ hsumY a
    · have hsumX : ∑ j' : Fin (nX r), c (Sum.inr (Sum.inl ⟨r, j'⟩)) • U.quotMap ((bX r).poly j') = 0 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := (bX r).deg) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        exact Finset.sum_eq_zero fun i _ => (hdeg_zero i).2.1 r
      exact Fintype.linearIndependent_iff.mp (bX r).linIndep _ hsumX j
    · have hsumW : ∑ k' : Fin nW, c (Sum.inr (Sum.inr k')) • U.quotMap (bW.poly k') = 0 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := bW.deg) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        exact Finset.sum_eq_zero fun i _ => (hdeg_zero i).2.2
      exact Fintype.linearIndependent_iff.mp bW.linIndep _ hsumW k
  have hval_span : Submodule.span K (Set.range valσ) = (V_tot.sup W).toSubmodule := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨s, rfl⟩
      exact Submodule.mem_iSup_of_mem (degσ s) (hval_mem_piece s)
    · refine iSup_le fun i => sup_le ?_ ?_
      · rw [hV_piece i]
        refine sup_le ?_ (iSup_le fun r => ?_)
        · calc Y₀.piece i ≤ Y₀.toSubmodule := le_iSup Y₀.piece i
            _ = Submodule.span K (Set.range fun a => U.quotMap (bY.poly a)) := bY.span_eq.symm
            _ ≤ Submodule.span K (Set.range valσ) :=
              Submodule.span_mono (by rintro _ ⟨a, rfl⟩; exact ⟨Sum.inl a, rfl⟩)
        · calc (X r).piece i ≤ (X r).toSubmodule := le_iSup (X r).piece i
            _ = Submodule.span K (Set.range fun j => U.quotMap ((bX r).poly j)) := (bX r).span_eq.symm
            _ ≤ Submodule.span K (Set.range valσ) :=
              Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨Sum.inr (Sum.inl ⟨r, j⟩), rfl⟩)
      · calc W.piece i ≤ W.toSubmodule := le_iSup W.piece i
          _ = Submodule.span K (Set.range fun k => U.quotMap (bW.poly k)) := bW.span_eq.symm
          _ ≤ Submodule.span K (Set.range valσ) :=
            Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨Sum.inr (Sum.inr k), rfl⟩)
  let bTot : BasisLift (V_tot.sup W) (Fintype.card σ) :=
    { poly := polyσ ∘ eσ.symm
      deg := degσ ∘ eσ.symm
      isHomogeneous := fun k => by
        rcases h : eσ.symm k with a | (⟨r, j⟩ | l)
        · simpa [polyσ, degσ, h] using bY.isHomogeneous a
        · simpa [polyσ, degσ, h] using (bX r).isHomogeneous j
        · simpa [polyσ, degσ, h] using bW.isHomogeneous l
      mem_piece := fun k => hval_mem_piece (eσ.symm k)
      linIndep := hval_li.comp eσ.symm eσ.symm.injective
      span_eq := by
        have hr : Set.range (fun k => U.quotMap ((polyσ ∘ eσ.symm) k)) = Set.range valσ := by
          ext x
          simp only [Set.mem_range, Function.comp_apply, valσ]
          exact ⟨fun ⟨k, hk⟩ => ⟨eσ.symm k, hk⟩, fun ⟨s, hs⟩ => ⟨eσ s, by simpa using hs⟩⟩
        rw [hr, hval_span] }
  obtain ⟨hAlg_fin, _, hContr, _⟩ :=
    prime_extension_and_factorial_closure hN he hB bTot hVW_strong
  have hAlg : AlgebraicIndependent K valσ := by
    have hcomp : (fun k => U.quotMap (bTot.poly k)) ∘ eσ = valσ := by
      ext s; simp [bTot, valσ]
    rw [← hcomp]
    exact hAlg_fin.comp eσ eσ.injective
  -- Polynomial ring isomorphism `eTot : MvPolynomial σ K ≃ₐ[K] (V_tot.sup W).subalgebra`
  let valσ_sub : σ → (V_tot.sup W).subalgebra := fun s =>
    ⟨valσ s, Algebra.subset_adjoin (Submodule.mem_iSup_of_mem (degσ s) (hval_mem_piece s))⟩
  let φTot : MvPolynomial σ K →ₐ[K] (V_tot.sup W).subalgebra := MvPolynomial.aeval valσ_sub
  have hφTot_val : (V_tot.sup W).subalgebra.val.comp φTot = MvPolynomial.aeval valσ := by
    apply MvPolynomial.algHom_ext; intro s; simp [φTot, valσ_sub]
  have hφTot_inj : Function.Injective φTot := by
    intro p₁ p₂ hp
    have h1 : MvPolynomial.aeval valσ p₁ = MvPolynomial.aeval valσ p₂ := by
      have := congrArg (V_tot.sup W).subalgebra.val hp
      simpa [← AlgHom.comp_apply, hφTot_val] using this
    exact (algebraicIndependent_iff_injective_aeval.mp hAlg) h1
  have hφTot_surj : Function.Surjective φTot := by
    rintro ⟨y, hy⟩
    have hy' : y ∈ Algebra.adjoin K (Set.range valσ) := by
      have hsub_eq : (V_tot.sup W).subalgebra = Algebra.adjoin K (Set.range valσ) := by
        rw [QuotGradedSubspace.subalgebra, ← hval_span]
        apply le_antisymm
        · rw [Algebra.adjoin_le_iff]
          intro z hz
          have hle : Submodule.span K (Set.range valσ) ≤
              (Algebra.adjoin K (Set.range valσ)).toSubmodule :=
            Submodule.span_le.mpr Algebra.subset_adjoin
          exact hle hz
        · exact Algebra.adjoin_mono Submodule.subset_span
      exact hsub_eq ▸ hy
    suffices ∃ p : MvPolynomial σ K, (φTot p).val = y by
      rcases this with ⟨p, hp⟩; exact ⟨p, Subtype.ext hp⟩
    refine Algebra.adjoin_induction
      (p := fun z _ => ∃ p : MvPolynomial σ K, (φTot p).val = z) ?_ ?_ ?_ ?_ hy'
    · rintro _ ⟨s, rfl⟩; exact ⟨MvPolynomial.X s, by simp [φTot, valσ_sub]⟩
    · intro c; exact ⟨MvPolynomial.C c, by simp [φTot]⟩
    · rintro _ _ _ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩; exact ⟨p₁ + p₂, by simp [map_add, hp₁, hp₂]⟩
    · rintro _ _ _ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩; exact ⟨p₁ * p₂, by simp [map_mul, hp₁, hp₂]⟩
  let eTot : MvPolynomial σ K ≃ₐ[K] (V_tot.sup W).subalgebra :=
    AlgEquiv.ofBijective φTot ⟨hφTot_inj, hφTot_surj⟩
  -- Step 4: Weighted homogeneity lifts & specialization `y₀, w ↦ 0`
  let wσ : σ → ℕ := fun s => (degσ s).val + 1
  let wX : (Σ r : Fin m, Fin (nX r)) → ℕ := fun x => ((bX x.1).deg x.2).val + 1
  -- Lift each `f r ∈ (X r).subalgebra` to `F_small r : MvPolynomial (Fin (nX r)) K`
  have hf_lift : ∀ r : Fin m, ∃ F_s : MvPolynomial (Fin (nX r)) K,
      MvPolynomial.aeval (fun j => U.quotMap ((bX r).poly j)) F_s = f r := by
    intro r
    have hmem : f r ∈ Algebra.adjoin K (Set.range (fun j => U.quotMap ((bX r).poly j))) := by
      have hsub_eq : (X r).subalgebra =
          Algebra.adjoin K (Set.range (fun j => U.quotMap ((bX r).poly j))) := by
        rw [QuotGradedSubspace.subalgebra, ← (bX r).span_eq]
        apply le_antisymm
        · rw [Algebra.adjoin_le_iff]
          intro z hz
          have hle : Submodule.span K (Set.range (fun j => U.quotMap ((bX r).poly j))) ≤
              (Algebra.adjoin K (Set.range (fun j => U.quotMap ((bX r).poly j)))).toSubmodule :=
            Submodule.span_le.mpr Algebra.subset_adjoin
          exact hle hz
        · exact Algebra.adjoin_mono Submodule.subset_span
      exact hsub_eq ▸ hf_mem r
    refine Algebra.adjoin_induction
      (p := fun z _ => ∃ F_s : MvPolynomial (Fin (nX r)) K,
        MvPolynomial.aeval (fun j => U.quotMap ((bX r).poly j)) F_s = z) ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨j, rfl⟩; exact ⟨MvPolynomial.X j, by simp⟩
    · intro c; exact ⟨MvPolynomial.C c, by simp⟩
    · rintro _ _ _ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩; exact ⟨p₁ + p₂, by simp [map_add, hp₁, hp₂]⟩
    · rintro _ _ _ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩; exact ⟨p₁ * p₂, by simp [map_mul, hp₁, hp₂]⟩
  choose F_small hF_small using hf_lift
  let P_ring := MvPolynomial (Σ r : Fin m, Fin (nX r)) K
  let F_tot : Fin m → MvPolynomial σ K := fun r =>
    MvPolynomial.rename (fun j : Fin (nX r) => (Sum.inr (Sum.inl ⟨r, j⟩) : σ)) (F_small r)
  have hF_tot_eval : ∀ r, MvPolynomial.aeval valσ (F_tot r) = f r := by
    intro r
    have hcomp : (MvPolynomial.aeval valσ).comp
        (MvPolynomial.rename (R := K) (fun j : Fin (nX r) => (Sum.inr (Sum.inl ⟨r, j⟩) : σ))) =
        MvPolynomial.aeval (fun j => U.quotMap ((bX r).poly j)) := by
      apply MvPolynomial.algHom_ext; intro j; simp [valσ, polyσ]
    dsimp only [F_tot]
    rw [← AlgHom.comp_apply, hcomp, hF_small r]
  have hF_nz : ∀ r, F_small r ≠ 0 := by
    intro r h0
    apply hf_nz r
    rw [← hF_small r, h0, map_zero]
    exact Y₀.ideal.zero_mem
  have hF_tot_wh : ∀ r, (F_tot r).IsWeightedHomogeneous wσ d := fun r =>
    isWeightedHomogeneous_of_isQuotForm_aeval valσ wσ hval_hom hAlg
      (by rw [hF_tot_eval r]; exact hf_hom r)
  -- Lift `A' u` and `G u` into `(V_tot.sup W).subalgebra` and pull back via `eTot.symm`
  have hA'_mem : ∀ u, A' u ∈ (V_tot.sup W).subalgebra := fun u => by
    apply hsub_le
    exact Algebra.subset_adjoin (Submodule.mem_iSup_of_mem ⟨degA' u - 1, by
      have := (hdegA' u).2.1; omega⟩ (Submodule.mem_sup_right (Submodule.subset_span
        ⟨Sum.inl u, by dsimp [degFac]; have := (hdegA' u).1; omega, rfl⟩)))
  have hG_mem : ∀ u, G u ∈ (V_tot.sup W).subalgebra := fun u => by
    apply hsub_le
    exact Algebra.subset_adjoin (Submodule.mem_iSup_of_mem ⟨degG u - 1, by
      have := (hdegG u).2.1; omega⟩ (Submodule.mem_sup_right (Submodule.subset_span
        ⟨Sum.inr u, by dsimp [degFac]; have := (hdegG u).1; omega, rfl⟩)))
  let a_tot : Fin s₁ → MvPolynomial σ K := fun u => eTot.symm ⟨A' u, hA'_mem u⟩
  let b_tot : Fin s₁ → MvPolynomial σ K := fun u => eTot.symm ⟨G u, hG_mem u⟩
  have ha_tot_eval : ∀ u, MvPolynomial.aeval valσ (a_tot u) = A' u := fun u => by
    have h1 := congrArg Subtype.val (eTot.apply_symm_apply ⟨A' u, hA'_mem u⟩)
    have h2 : (eTot (a_tot u)).val = MvPolynomial.aeval valσ (a_tot u) :=
      AlgHom.congr_fun hφTot_val (a_tot u)
    rw [← h2, h1]
  have hb_tot_eval : ∀ u, MvPolynomial.aeval valσ (b_tot u) = G u := fun u => by
    have h1 := congrArg Subtype.val (eTot.apply_symm_apply ⟨G u, hG_mem u⟩)
    have h2 : (eTot (b_tot u)).val = MvPolynomial.aeval valσ (b_tot u) :=
      AlgHom.congr_fun hφTot_val (b_tot u)
    rw [← h2, h1]
  have ha_tot_wh : ∀ u, (a_tot u).IsWeightedHomogeneous wσ (degA' u) := fun u =>
    isWeightedHomogeneous_of_isQuotForm_aeval valσ wσ hval_hom hAlg
      (by rw [ha_tot_eval u]; exact (hdegA' u).2.2)
  have hb_tot_wh : ∀ u, (b_tot u).IsWeightedHomogeneous wσ (degG u) := fun u =>
    isWeightedHomogeneous_of_isQuotForm_aeval valσ wσ hval_hom hAlg
      (by rw [hb_tot_eval u]; exact (hdegG u).2.2)
  -- Ideal contraction for `Y₀.ideal`
  let I_Y₀ : Ideal (MvPolynomial σ K) :=
    Ideal.span (Set.range (fun a : Fin nY => (MvPolynomial.X (Sum.inl a) : MvPolynomial σ K)))
  let J_Y₀ : Ideal (V_tot.sup W).subalgebra := I_Y₀.map eTot.toAlgHom.toRingHom
  have hJ_Y₀_map : J_Y₀.map (V_tot.sup W).subalgebra.val = Y₀.ideal := by
    change (I_Y₀.map eTot.toAlgHom.toRingHom).map (V_tot.sup W).subalgebra.val.toRingHom = Y₀.ideal
    rw [Ideal.map_map, Ideal.map_span]
    have hrange : ((V_tot.sup W).subalgebra.val.toRingHom.comp eTot.toAlgHom.toRingHom) ''
        Set.range (fun a : Fin nY => (MvPolynomial.X (Sum.inl a) : MvPolynomial σ K)) =
        Set.range (fun a : Fin nY => U.quotMap (bY.poly a)) := by
      ext z
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
      constructor
      · rintro ⟨a, rfl⟩
        refine ⟨a, ?_⟩
        change U.quotMap (bY.poly a) = (φTot (MvPolynomial.X (Sum.inl a))).val
        have h1 := AlgHom.congr_fun hφTot_val (MvPolynomial.X (Sum.inl a))
        simpa [valσ, polyσ] using h1.symm
      · rintro ⟨a, rfl⟩
        refine ⟨a, ?_⟩
        change (φTot (MvPolynomial.X (Sum.inl a))).val = U.quotMap (bY.poly a)
        have h1 := AlgHom.congr_fun hφTot_val (MvPolynomial.X (Sum.inl a))
        simpa [valσ, polyσ] using h1
    rw [hrange, QuotGradedSubspace.ideal, ← bY.span_eq]
    apply le_antisymm
    · exact Ideal.span_mono Submodule.subset_span
    · rw [Ideal.span_le]
      intro z hz
      have hle : Submodule.span K (Set.range (fun a => U.quotMap (bY.poly a))) ≤
          (Ideal.span (Set.range (fun a => U.quotMap (bY.poly a)))).restrictScalars K :=
        Submodule.span_le.mpr (fun x hx => Ideal.subset_span hx)
      exact hle hz
  let diff : MvPolynomial σ K := ∑ r : Fin m, F_tot r - ∑ u : Fin s₁, a_tot u * b_tot u
  have hdiff_mem_IY₀ : diff ∈ I_Y₀ := by
    have heval_diff : (eTot diff).val = y₀' := by
      have h1 : (eTot diff).val = MvPolynomial.aeval valσ diff :=
        AlgHom.congr_fun hφTot_val diff
      rw [h1]
      simp only [diff, map_sub, map_sum, map_mul, hF_tot_eval, ha_tot_eval, hb_tot_eval]
      rw [hcol_hom, add_sub_cancel_right]
    have hmem_comap : eTot diff ∈ (J_Y₀.map (V_tot.sup W).subalgebra.val).comap
        (V_tot.sup W).subalgebra.val := by
      change (eTot diff).val ∈ J_Y₀.map (V_tot.sup W).subalgebra.val
      rw [heval_diff, hJ_Y₀_map]
      exact hy₀'
    rw [hContr J_Y₀] at hmem_comap
    have hcomap_eq : J_Y₀.comap eTot.toAlgHom.toRingHom = I_Y₀ :=
      Ideal.comap_map_of_bijective eTot.toAlgHom.toRingHom eTot.bijective
    rw [← hcomap_eq]
    exact hmem_comap
  -- Specialize `y₀ ↦ 0` and `w ↦ 0` into `P_ring`
  let spec : MvPolynomial σ K →ₐ[K] P_ring :=
    MvPolynomial.aeval (Sum.elim (fun _ => (0 : P_ring))
      (Sum.elim MvPolynomial.X (fun _ => (0 : P_ring))))
  have hspec_wh_gen : ∀ s : σ,
      (Sum.elim (fun _ => (0 : P_ring))
        (Sum.elim MvPolynomial.X (fun _ => (0 : P_ring))) s).IsWeightedHomogeneous wX (wσ s) := by
    rintro (a | (⟨r, j⟩ | k))
    · exact MvPolynomial.isWeightedHomogeneous_zero K wX (wσ (Sum.inl a))
    · exact MvPolynomial.isWeightedHomogeneous_X K wX ⟨r, j⟩
    · exact MvPolynomial.isWeightedHomogeneous_zero K wX (wσ (Sum.inr (Sum.inr k)))
  have hspec_kill : ∀ p ∈ I_Y₀, spec p = 0 := by
    intro p hp
    refine Submodule.span_induction (p := fun p _ => spec p = 0) ?_ (map_zero _)
      (fun _ _ _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun a _ _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hp
    rintro _ ⟨a, rfl⟩
    simp [spec]
  have hspec_F : ∀ r, spec (F_tot r) =
      MvPolynomial.rename (fun j : Fin (nX r) => (⟨r, j⟩ : Σ r : Fin m, Fin (nX r))) (F_small r) := by
    intro r
    have hcomp : spec.comp
        (MvPolynomial.rename (R := K) (fun j : Fin (nX r) => (Sum.inr (Sum.inl ⟨r, j⟩) : σ))) =
        MvPolynomial.rename (R := K) (fun j : Fin (nX r) => (⟨r, j⟩ : Σ r : Fin m, Fin (nX r))) := by
      apply MvPolynomial.algHom_ext; intro j
      rw [AlgHom.comp_apply, MvPolynomial.rename_X, MvPolynomial.rename_X]
      simp only [spec, MvPolynomial.aeval_X, Sum.elim_inr, Sum.elim_inl]
    exact AlgHom.congr_fun hcomp (F_small r)
  have hF_wh : ∀ r, (MvPolynomial.rename
      (fun j : Fin (nX r) => (⟨r, j⟩ : Σ r : Fin m, Fin (nX r))) (F_small r)).IsWeightedHomogeneous
      wX d := fun r => by
    rw [← hspec_F r]
    exact isWeightedHomogeneous_aeval_zero_or_X wσ wX _ hspec_wh_gen (hF_tot_wh r)
  let a_bar : Fin s₁ → P_ring := fun u => spec (a_tot u)
  let b_bar : Fin s₁ → P_ring := fun u => spec (b_tot u)
  have ha_zero : ∀ u, MvPolynomial.eval 0 (a_bar u) = 0 := by
    intro u
    have hwh : (a_bar u).IsWeightedHomogeneous wX (degA' u) :=
      isWeightedHomogeneous_aeval_zero_or_X wσ wX _ hspec_wh_gen (ha_tot_wh u)
    rw [MvPolynomial.eval_zero]
    by_contra hne
    have h0 := hwh hne
    simp only [map_zero] at h0
    have := (hdegA' u).1
    omega
  have hb_zero : ∀ u, MvPolynomial.eval 0 (b_bar u) = 0 := by
    intro u
    have hwh : (b_bar u).IsWeightedHomogeneous wX (degG u) :=
      isWeightedHomogeneous_aeval_zero_or_X wσ wX _ hspec_wh_gen (hb_tot_wh u)
    rw [MvPolynomial.eval_zero]
    by_contra hne
    have h0 := hwh hne
    simp only [map_zero] at h0
    have := (hdegG u).1
    omega
  have hEq : ∑ r : Fin m,
      MvPolynomial.rename (fun j : Fin (nX r) => (⟨r, j⟩ : Σ r : Fin m, Fin (nX r))) (F_small r) =
      ∑ u : Fin s₁, a_bar u * b_bar u := by
    have h0 : spec diff = 0 := hspec_kill diff hdiff_mem_IY₀
    simp only [diff, map_sub, map_sum, map_mul, hspec_F] at h0
    exact sub_eq_zero.mp h0
  -- Step 5: Leibniz + weighted Euler + Fact 6.3 prime chain + Krull's height theorem
  exact disjoint_block_prime_chain_height hd nX wX F_small hF_nz hF_wh a_bar b_bar
    ha_zero hb_zero hEq

end Depth4RankBound
