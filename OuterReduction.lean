module

public import Defs
public import Common
public import Reduction
public import Regularization
public import StrongQuotients
public import PseudoDistance

/-!
# OuterReduction: Priority-Core Dichotomy and Reduction from `𝒯(k, d)` to `ℬ𝒮(k, d)`

Formalizes Section 4 of the paper:
- `GradedSubspace.adjoinForm`: adjoins a single homogeneous degree-`d` polynomial `H` to `U`.
- `priority_core_dichotomy` (`Theorem 4.1`): produces either (1) a pair with bounded symmetric
  difference span, (2) a strong degree-`d` factor `H` whose quotient `R / (H)` preserves large
  symmetric differences on all surviving pairs, or (3) a bounded-dimension subspace `V` covering
  every degree-`d` factor within pseudo-distance `< s*`.
- `outer_reduction` (`Theorem 4.2`): derives `MainQuotBound k d e` (`k ≥ 3`, `1 ≤ d ≤ e`) from
  `MainQuotBound r d e` (`2 ≤ r < k`) and, when `d ≥ 2`, `BoundedStrengthBound k d e s0`
  (closing `d = 1` directly).
-/

@[expose] public section

namespace Depth4RankBound

/-! ## 1. Adjoining a Single Form and Quotient-Ring Grading Helpers -/

/-- Adjoin a single homogeneous degree-`d` form `H` to a graded subspace `U`. -/
noncomputable def GradedSubspace.adjoinForm {K : Type} [Field K] {N e d : ℕ}
    (U : GradedSubspace K N e) (H : MvPolynomial (Fin N) K) (hH : H.IsHomogeneous d) :
    GradedSubspace K N e where
  piece i :=
    if i.val + 1 = d then U.piece i ⊔ Submodule.span K ({H} : Set _) else U.piece i
  isHomogeneous i F hF := by
    split_ifs at hF with hi
    · rw [Submodule.mem_sup] at hF
      rcases hF with ⟨u, hu, h, hh, rfl⟩
      rw [Submodule.mem_span_singleton] at hh
      rcases hh with ⟨c, rfl⟩
      have hH' : (c • H).IsHomogeneous (i.val + 1) := by
        rw [hi]
        simpa [MvPolynomial.smul_eq_C_mul] using (MvPolynomial.isHomogeneous_C (Fin N) c).mul hH
      exact (U.isHomogeneous i u hu).add hH'
    · exact U.isHomogeneous i F hF

/-- Canonical quotient map `R = S / ⟨U⟩ →ₐ[K] S / ⟨U + K·H⟩`. -/
noncomputable def GradedSubspace.adjoinFormMap {K : Type} [Field K] {N e d : ℕ}
    (U : GradedSubspace K N e) (H : MvPolynomial (Fin N) K) (hH : H.IsHomogeneous d) :
    U.quotRing →ₐ[K] (U.adjoinForm H hH).quotRing :=
  Ideal.Quotient.liftₐ U.ideal (U.adjoinForm H hH).quotMap (by
    intro a ha
    change (U.adjoinForm H hH).quotMap a = 0
    rw [GradedSubspace.quotMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    have hle : U.ideal ≤ (U.adjoinForm H hH).ideal := by
      rw [GradedSubspace.ideal, GradedSubspace.ideal]
      refine Ideal.span_mono ?_
      intro x hx
      have hsub : U.toSubmodule ≤ (U.adjoinForm H hH).toSubmodule := by
        refine iSup_le fun i => le_trans ?_ (le_iSup (U.adjoinForm H hH).piece i)
        dsimp [GradedSubspace.adjoinForm]
        split_ifs
        · exact le_sup_left
        · exact le_rfl
      exact hsub hx
    exact hle ha)

private lemma finiteDimensional_homogeneousSubmodule (K : Type) [Field K] (N m : ℕ) :
    FiniteDimensional K (MvPolynomial.homogeneousSubmodule (Fin N) K m) := by
  let gens : Set (MvPolynomial (Fin N) K) :=
    Set.range (fun f : Fin N → Fin (m + 1) =>
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (f i).val)) (1 : K))
  have hfin : gens.Finite := Set.finite_range _
  have hle : MvPolynomial.homogeneousSubmodule (Fin N) K m ≤ Submodule.span K gens := by
    intro p hp
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hne : p.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hsum : ∑ j ∈ d.support, d j = m := by
      have hmem : p.IsHomogeneous m := hp
      simpa [Finsupp.weight_apply, Finsupp.sum] using hmem hne
    have hbound : ∀ i : Fin N, d i < m + 1 := by
      intro i
      by_cases hi : i ∈ d.support
      · have := Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _) hi
        omega
      · have h0 : d i = 0 := Finsupp.notMem_support_iff.mp hi
        omega
    let f : Fin N → Fin (m + 1) := fun i => ⟨d i, hbound i⟩
    have hf : Finsupp.equivFunOnFinite.symm (fun i => (f i).val) = d := by
      ext i; simp [f]
    have hmon : MvPolynomial.monomial d (p.coeff d) =
        p.coeff d • MvPolynomial.monomial d (1 : K) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmon]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨f, by dsimp only; rw [hf]⟩
  have : FiniteDimensional K (Submodule.span K gens) := FiniteDimensional.span_of_finite K hfin
  exact Submodule.finiteDimensional_of_le hle

private lemma isQuotForm_zero_elem {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) (m : ℕ) : IsQuotForm U m 0 :=
  ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, map_zero _⟩

private lemma isQuotForm_add {K : Type} [Field K] {N e m : ℕ}
    {U : GradedSubspace K N e} {r₁ r₂ : U.quotRing}
    (h₁ : IsQuotForm U m r₁) (h₂ : IsQuotForm U m r₂) : IsQuotForm U m (r₁ + r₂) := by
  rcases h₁ with ⟨F₁, hF₁, rfl⟩
  rcases h₂ with ⟨F₂, hF₂, rfl⟩
  exact ⟨F₁ + F₂, hF₁.add hF₂, map_add _ _ _⟩

private lemma isQuotForm_smul {K : Type} [Field K] {N e m : ℕ}
    {U : GradedSubspace K N e} (c : K) {r : U.quotRing}
    (hr : IsQuotForm U m r) : IsQuotForm U m (c • r) := by
  rcases hr with ⟨F, hF, rfl⟩
  refine ⟨c • F, ?_, map_smul _ _ _⟩
  simpa [MvPolynomial.smul_eq_C_mul] using (MvPolynomial.isHomogeneous_C (Fin N) c).mul hF

private lemma isQuotForm_neg {K : Type} [Field K] {N e m : ℕ}
    {U : GradedSubspace K N e} {r : U.quotRing}
    (hr : IsQuotForm U m r) : IsQuotForm U m (-r) := by
  simpa using isQuotForm_smul (-1 : K) hr

private lemma isQuotForm_sub {K : Type} [Field K] {N e m : ℕ}
    {U : GradedSubspace K N e} {r₁ r₂ : U.quotRing}
    (h₁ : IsQuotForm U m r₁) (h₂ : IsQuotForm U m r₂) : IsQuotForm U m (r₁ - r₂) := by
  rw [sub_eq_add_neg]
  exact isQuotForm_add h₁ (isQuotForm_neg h₂)

private lemma isQuotForm_mul {K : Type} [Field K] {N e m₁ m₂ : ℕ}
    {U : GradedSubspace K N e} {r₁ r₂ : U.quotRing}
    (h₁ : IsQuotForm U m₁ r₁) (h₂ : IsQuotForm U m₂ r₂) : IsQuotForm U (m₁ + m₂) (r₁ * r₂) := by
  rcases h₁ with ⟨F₁, hF₁, rfl⟩
  rcases h₂ with ⟨F₂, hF₂, rfl⟩
  exact ⟨F₁ * F₂, hF₁.mul hF₂, map_mul _ _ _⟩

private lemma isQuotForm_sum {K : Type} [Field K] {N e m : ℕ} {ι : Type*}
    {U : GradedSubspace K N e} (s : Finset ι) (f : ι → U.quotRing)
    (hf : ∀ i ∈ s, IsQuotForm U m (f i)) : IsQuotForm U m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isQuotForm_zero_elem U m
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact isQuotForm_add (hf a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma quotHomogComp_of_isQuotForm {K : Type} [Field K] {N e m n : ℕ}
    (U : GradedSubspace K N e) {r : U.quotRing} (hr : IsQuotForm U m r) :
    quotHomogComp U n r = if m = n then r else 0 := by
  rcases hr with ⟨F, hF, rfl⟩
  rw [quotHomogComp_quotMap, MvPolynomial.homogeneousComponent_of_mem hF]
  by_cases h : m = n
  · subst h; simp
  · have h' : ¬ n = m := Ne.symm h
    simp [h, h']

private lemma isQuotForm_quotHomogComp {K : Type} [Field K] {N e m : ℕ}
    (U : GradedSubspace K N e) (r : U.quotRing) : IsQuotForm U m (quotHomogComp U m r) := by
  rcases Ideal.Quotient.mk_surjective r with ⟨F, rfl⟩
  exact ⟨MvPolynomial.homogeneousComponent m F, MvPolynomial.homogeneousComponent_isHomogeneous m F, rfl⟩

private lemma adjoinFormMap_quotMap {K : Type} [Field K] {N e d : ℕ}
    (U : GradedSubspace K N e) (H : MvPolynomial (Fin N) K) (hH : H.IsHomogeneous d)
    (F : MvPolynomial (Fin N) K) :
    U.adjoinFormMap H hH (U.quotMap F) = (U.adjoinForm H hH).quotMap F := rfl

private lemma adjoinFormMap_isQuotForm {K : Type} [Field K] {N e d m : ℕ}
    (U : GradedSubspace K N e) (H : MvPolynomial (Fin N) K) (hH : H.IsHomogeneous d)
    {r : U.quotRing} (hr : IsQuotForm U m r) :
    IsQuotForm (U.adjoinForm H hH) m (U.adjoinFormMap H hH r) := by
  rcases hr with ⟨F, hF, rfl⟩
  exact ⟨F, hF, rfl⟩

private lemma quotHomogComp_adjoinFormMap {K : Type} [Field K] {N e d m : ℕ}
    (U : GradedSubspace K N e) (H : MvPolynomial (Fin N) K) (hH : H.IsHomogeneous d)
    (r : U.quotRing) :
    quotHomogComp (U.adjoinForm H hH) m (U.adjoinFormMap H hH r) =
      U.adjoinFormMap H hH (quotHomogComp U m r) := by
  rcases Ideal.Quotient.mk_surjective r with ⟨F, rfl⟩
  rfl

private lemma adjoinForm_ideal_eq {K : Type} [Field K] {N e d : ℕ}
    (hd : 1 ≤ d) (hde : d ≤ e)
    (U : GradedSubspace K N e) (H : MvPolynomial (Fin N) K) (hH : H.IsHomogeneous d) :
    (U.adjoinForm H hH).ideal = U.ideal ⊔ Ideal.span ({H} : Set _) := by
  apply le_antisymm
  · rw [GradedSubspace.ideal, Ideal.span_le]
    intro x hx
    change x ∈ (U.adjoinForm H hH).toSubmodule at hx
    rw [GradedSubspace.toSubmodule] at hx
    refine Submodule.iSup_induction (motive := fun y => y ∈ U.ideal ⊔ Ideal.span ({H} : Set _))
      (p := (U.adjoinForm H hH).piece) hx ?_ ?_ ?_
    · intro i y hy
      dsimp [GradedSubspace.adjoinForm] at hy
      split_ifs at hy with hi
      · rw [Submodule.mem_sup] at hy
        rcases hy with ⟨u, hu, h, hh, rfl⟩
        refine Ideal.add_mem _ ?_ ?_
        · exact Ideal.mem_sup_left (Ideal.subset_span (Submodule.mem_iSup_of_mem i hu))
        · rw [Submodule.mem_span_singleton] at hh
          rcases hh with ⟨c, rfl⟩
          rw [MvPolynomial.smul_eq_C_mul]
          exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton H)))
      · exact Ideal.mem_sup_left (Ideal.subset_span (Submodule.mem_iSup_of_mem i hy))
    · exact Ideal.zero_mem _
    · intro a b ha hb; exact Ideal.add_mem _ ha hb
  · refine sup_le ?_ ?_
    · rw [GradedSubspace.ideal, GradedSubspace.ideal]
      refine Ideal.span_mono ?_
      intro x hx
      have hsub : U.toSubmodule ≤ (U.adjoinForm H hH).toSubmodule := by
        refine iSup_le fun i => le_trans ?_ (le_iSup (U.adjoinForm H hH).piece i)
        dsimp [GradedSubspace.adjoinForm]
        split_ifs
        · exact le_sup_left
        · exact le_rfl
      exact hsub hx
    · rw [Ideal.span_le]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      refine Ideal.subset_span ?_
      change H ∈ (U.adjoinForm H hH).toSubmodule
      refine Submodule.mem_iSup_of_mem ⟨d - 1, by omega⟩ ?_
      dsimp [GradedSubspace.adjoinForm]
      have hd1 : d - 1 + 1 = d := by omega
      simp only [hd1, ↓reduceIte]
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton H))

private lemma adjoinFormMap_eq_zero_iff {K : Type} [Field K] {N e d : ℕ}
    (hd : 1 ≤ d) (hde : d ≤ e)
    (U : GradedSubspace K N e) (H : MvPolynomial (Fin N) K) (hH : H.IsHomogeneous d)
    (r : U.quotRing) :
    U.adjoinFormMap H hH r = 0 ↔ U.quotMap H ∣ r := by
  rcases Ideal.Quotient.mk_surjective r with ⟨F, rfl⟩
  change (U.adjoinForm H hH).quotMap F = 0 ↔ U.quotMap H ∣ U.quotMap F
  rw [GradedSubspace.quotMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
    adjoinForm_ideal_eq hd hde]
  constructor
  · intro hmem
    rw [Submodule.mem_sup] at hmem
    rcases hmem with ⟨u, hu, v, hv, rfl⟩
    rw [Ideal.mem_span_singleton] at hv
    rcases hv with ⟨g, rfl⟩
    refine ⟨U.quotMap g, ?_⟩
    have hu0 : U.quotMap u = 0 := by
      rw [GradedSubspace.quotMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact hu
    rw [map_add, hu0, zero_add, map_mul]
  · rintro ⟨q, hq⟩
    rcases Ideal.Quotient.mk_surjective q with ⟨G, rfl⟩
    have hdiff : U.quotMap (F - H * G) = 0 := by
      rw [map_sub, map_mul]
      change U.quotMap F - U.quotMap H * Ideal.Quotient.mk U.ideal G = 0
      rw [hq, sub_self]
    rw [GradedSubspace.quotMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hdiff
    have hF : F = (F - H * G) + H * G := by ring
    rw [hF]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hdiff)
      (Ideal.mem_sup_right (Ideal.mul_mem_right G _ (Ideal.subset_span (Set.mem_singleton H))))

private lemma adjoinFormMap_eq_zero_of_lt {K : Type} [Field K] {N e d m : ℕ}
    (hd : 1 ≤ d) (hde : d ≤ e) (hmd : m < d)
    (U : GradedSubspace K N e) [IsDomain U.quotRing]
    (H : MvPolynomial (Fin N) K) (hH : H.IsHomogeneous d)
    {r : U.quotRing} (hr : IsQuotForm U m r) (h0 : U.adjoinFormMap H hH r = 0) :
    r = 0 := by
  by_contra hr0
  rw [adjoinFormMap_eq_zero_iff hd hde] at h0
  rcases h0 with ⟨q, hq⟩
  have hqdvd : q ∣ r := ⟨U.quotMap H, by rw [mul_comm]; exact hq⟩
  rcases isQuotForm_of_dvd U hr hr0 hqdvd with ⟨dq, _, hqhom⟩
  have hmul : IsQuotForm U (d + dq) r := by
    rw [hq]
    exact isQuotForm_mul ⟨H, hH, rfl⟩ hqhom
  exact hr0 (isQuotForm_eq_zero_of_ne U (by omega : m ≠ d + dq) hr hmul)

private lemma adjoinFormMap_eq_zero_of_eq {K : Type} [Field K] {N e d : ℕ}
    (hd : 1 ≤ d) (hde : d ≤ e)
    (U : GradedSubspace K N e) [IsDomain U.quotRing]
    (H : MvPolynomial (Fin N) K) (hH : H.IsHomogeneous d)
    {r : U.quotRing} (hr : IsQuotForm U d r) (h0 : U.adjoinFormMap H hH r = 0) :
    ∃ c : K, r = c • U.quotMap H := by
  by_cases hr0 : r = 0
  · exact ⟨0, by simp [hr0]⟩
  · rw [adjoinFormMap_eq_zero_iff hd hde] at h0
    rcases h0 with ⟨q, hq⟩
    have hqdvd : q ∣ r := ⟨U.quotMap H, by rw [mul_comm]; exact hq⟩
    rcases isQuotForm_of_dvd U hr hr0 hqdvd with ⟨dq, _, hqhom⟩
    have hmul : IsQuotForm U (d + dq) r := by
      rw [hq]
      exact isQuotForm_mul ⟨H, hH, rfl⟩ hqhom
    have hdq0 : dq = 0 := by
      by_contra hne
      exact hr0 (isQuotForm_eq_zero_of_ne U (by omega : d ≠ d + dq) hr hmul)
    subst dq
    rcases (isQuotForm_zero_iff U q).mp hqhom with ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    rw [hq, mul_comm, ← Algebra.smul_def]

private lemma adjoinForm_dimSeq_le {K : Type} [Field K] {N e d : ℕ}
    (U : GradedSubspace K N e) (H : MvPolynomial (Fin N) K) (hH : H.IsHomogeneous d) :
    vecLe (U.adjoinForm H hH).dimSeq (vecAdd U.dimSeq (degBasisVec e d)) := by
  intro i
  dsimp only [GradedSubspace.dimSeq, vecAdd, degBasisVec]
  by_cases hi : i.val + 1 = d
  · have hpi : (U.adjoinForm H hH).piece i = U.piece i ⊔ Submodule.span K ({H} : Set _) := by
      dsimp [GradedSubspace.adjoinForm]; simp [hi]
    rw [hpi]
    simp only [hi, ↓reduceIte]
    have : FiniteDimensional K (MvPolynomial.homogeneousSubmodule (Fin N) K (i.val + 1)) :=
      finiteDimensional_homogeneousSubmodule K N (i.val + 1)
    have hleU : U.piece i ≤ MvPolynomial.homogeneousSubmodule (Fin N) K (i.val + 1) :=
      fun p hp => U.isHomogeneous i p hp
    have : FiniteDimensional K (U.piece i) := Submodule.finiteDimensional_of_le hleU
    have : FiniteDimensional K (Submodule.span K ({H} : Set (MvPolynomial (Fin N) K))) :=
      FiniteDimensional.span_of_finite K (Set.finite_singleton H)
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (U.piece i)
      (Submodule.span K ({H} : Set (MvPolynomial (Fin N) K)))
    have h2 : Module.finrank K (Submodule.span K ({H} : Set (MvPolynomial (Fin N) K))) ≤ 1 := by
      simpa using finrank_span_le_card ({H} : Set (MvPolynomial (Fin N) K))
    omega
  · have hpi : (U.adjoinForm H hH).piece i = U.piece i := by
      dsimp [GradedSubspace.adjoinForm]; simp [hi]
    rw [hpi]
    simp only [hi, ↓reduceIte, add_zero]
    exact le_rfl

/-! ## 2. Collapse, Pseudo-Distance, and UFD Helpers -/

private lemma hasQuotCollapse_mono {K : Type} [Field K] {N e d t₁ t₂ : ℕ}
    (hd : 2 ≤ d) {U : GradedSubspace K N e} {F : U.quotRing} (ht : t₁ ≤ t₂)
    (h : HasQuotCollapse U d t₁ F) : HasQuotCollapse U d t₂ F := by
  rcases h with ⟨G, degG, hdeg, hmem⟩
  by_cases ht1 : t₁ = 0
  · subst ht1
    have hr : Set.range G = ∅ := Set.range_eq_empty G
    rw [hr, Ideal.span_empty, Ideal.mem_bot] at hmem
    subst hmem
    refine ⟨fun _ => 0, fun _ => 1, fun _ => ⟨le_rfl, ?_, isQuotForm_zero_elem U 1⟩,
      Ideal.zero_mem _⟩
    dsimp only; omega
  · have hpos : 0 < t₁ := Nat.pos_of_ne_zero ht1
    let idx : Fin t₂ → Fin t₁ := fun j =>
      if hj : j.val < t₁ then ⟨j.val, hj⟩ else ⟨0, hpos⟩
    refine ⟨fun j => G (idx j), fun j => degG (idx j), fun j => hdeg (idx j), ?_⟩
    refine Ideal.span_mono ?_ hmem
    rintro _ ⟨j, rfl⟩
    refine ⟨⟨j.val, lt_of_lt_of_le j.isLt ht⟩, ?_⟩
    simp [idx, j.isLt]

private lemma hasQuotCollapse_deg_one {K : Type} [Field K] {N e t : ℕ}
    {U : GradedSubspace K N e} {F : U.quotRing}
    (h : HasQuotCollapse U 1 t F) : F = 0 := by
  rcases h with ⟨G, degG, hdeg, hmem⟩
  have hrange : Set.range G = ∅ := by
    ext x
    simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
    intro j
    have := hdeg j
    omega
  rw [hrange, Ideal.span_empty, Ideal.mem_bot] at hmem
  exact hmem

private lemma hasQuotCollapse_smul {K : Type} [Field K] {N e d t : ℕ}
    {U : GradedSubspace K N e} {F : U.quotRing} (c : K)
    (h : HasQuotCollapse U d t F) : HasQuotCollapse U d t (c • F) := by
  rcases h with ⟨G, degG, hdeg, hmem⟩
  refine ⟨G, degG, hdeg, ?_⟩
  have hsmul : c • F = algebraMap K U.quotRing c * F := Algebra.smul_def c F
  rw [hsmul]
  exact Ideal.mul_mem_left _ _ hmem

private lemma hasQuotCollapse_one_of_mul {K : Type} [Field K] {N e d dA : ℕ}
    {U : GradedSubspace K N e} {A B : U.quotRing}
    (hdA1 : 1 ≤ dA) (hdAd : dA < d) (hA : IsQuotForm U dA A) :
    HasQuotCollapse U d 1 (A * B) := by
  refine ⟨fun _ => A, fun _ => dA, fun _ => ⟨hdA1, hdAd, hA⟩, ?_⟩
  have hmemA : A ∈ Ideal.span (Set.range (fun _ : Fin 1 => A)) :=
    Ideal.subset_span ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩
  exact Ideal.mul_mem_right B _ hmemA

private lemma psDistLt_mono_s {K : Type} [Field K] {N e d s₁ s₂ : ℕ}
    {U : GradedSubspace K N e} {V : QuotGradedSubspace U} {F : U.quotRing}
    (hs : s₁ ≤ s₂) (h : PsDistLt d s₁ F V) : PsDistLt d s₂ F V := by
  rcases h with ⟨hs1, Q, hQmem, hQhom, hFQ | hcol⟩
  · exact ⟨le_trans hs1 hs, Q, hQmem, hQhom, Or.inl hFQ⟩
  · by_cases hd1 : d ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd1 with rfl | rfl
      · rcases hcol with ⟨G, degG, hdeg, hmem⟩
        have hrange : Set.range G = ∅ := by
          ext x; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
          intro j; have := hdeg j; omega
        rw [hrange, Ideal.span_empty, Ideal.mem_bot] at hmem
        exact ⟨le_trans hs1 hs, Q, hQmem, hQhom, Or.inl (sub_eq_zero.mp hmem)⟩
      · have h0 := hasQuotCollapse_deg_one hcol
        exact ⟨le_trans hs1 hs, Q, hQmem, hQhom, Or.inl (sub_eq_zero.mp h0)⟩
    · exact ⟨le_trans hs1 hs, Q, hQmem, hQhom, Or.inr (hasQuotCollapse_mono (by omega) (by omega) hcol)⟩

private lemma psDistLt_of_mem_subalgebra {K : Type} [Field K] {N e d s : ℕ}
    {U : GradedSubspace K N e} {V : QuotGradedSubspace U} {F : U.quotRing}
    (hs : 1 ≤ s) (hmem : F ∈ V.subalgebra) (hF : IsQuotForm U d F) :
    PsDistLt d s F V :=
  ⟨hs, F, hmem, hF, Or.inl rfl⟩

private lemma psDistLt_add_subalgebra {K : Type} [Field K] {N e d s : ℕ}
    {U : GradedSubspace K N e} {V : QuotGradedSubspace U} {F Q₀ : U.quotRing}
    (hQ₀ : Q₀ ∈ V.subalgebra) (hQ₀hom : IsQuotForm U d Q₀)
    (h : PsDistLt d s F V) : PsDistLt d s (F + Q₀) V := by
  rcases h with ⟨hs, Q, hQmem, hQhom, hcol⟩
  refine ⟨hs, Q + Q₀, V.subalgebra.add_mem hQmem hQ₀, isQuotForm_add hQhom hQ₀hom, ?_⟩
  rcases hcol with rfl | hcol
  · exact Or.inl rfl
  · refine Or.inr ?_
    have heq : F + Q₀ - (Q + Q₀) = F - Q := by ring
    rw [heq]
    exact hcol

private lemma psDistLt_smul {K : Type} [Field K] {N e d s : ℕ}
    {U : GradedSubspace K N e} {V : QuotGradedSubspace U} {F : U.quotRing}
    (c : K) (h : PsDistLt d s F V) : PsDistLt d s (c • F) V := by
  rcases h with ⟨hs, Q, hQmem, hQhom, hcol⟩
  refine ⟨hs, c • Q, V.subalgebra.smul_mem hQmem c, isQuotForm_smul c hQhom, ?_⟩
  rcases hcol with rfl | hcol
  · exact Or.inl rfl
  · refine Or.inr ?_
    rw [← smul_sub]
    exact hasQuotCollapse_smul c hcol

private lemma psDistLt_of_sub_smul_mem {K : Type} [Field K] {N e d s : ℕ}
    {U : GradedSubspace K N e} {V : QuotGradedSubspace U} {F₁ F₂ : U.quotRing}
    {c : K} (hsub : F₁ - c • F₂ ∈ V.subalgebra)
    (hF₁ : IsQuotForm U d F₁) (hF₂ : IsQuotForm U d F₂)
    (h : PsDistLt d s F₂ V) : PsDistLt d s F₁ V := by
  have h1 : F₁ = c • F₂ + (F₁ - c • F₂) := by ring
  rw [h1]
  exact psDistLt_add_subalgebra hsub (isQuotForm_sub hF₁ (isQuotForm_smul c hF₂))
    (psDistLt_smul c h)

private lemma mem_piece_zero_of_mem_subalgebra_deg_one {K : Type} [Field K] {N e : ℕ}
    (he : 1 ≤ e) {U : GradedSubspace K N e} {V : QuotGradedSubspace U}
    (hVhi : ∀ i : Fin e, 1 < i.val + 1 → V.piece i = ⊥)
    {Q : U.quotRing} (hQ : Q ∈ V.subalgebra) (hQ1 : IsQuotForm U 1 Q) :
    Q ∈ V.piece ⟨0, he⟩ := by
  have hto : V.toSubmodule = V.piece ⟨0, he⟩ := by
    apply le_antisymm
    · refine iSup_le fun i => ?_
      by_cases hi : i.val = 0
      · have : i = ⟨0, he⟩ := Fin.ext hi
        subst this; exact le_rfl
      · rw [hVhi i (by omega)]; exact bot_le
    · exact le_iSup V.piece ⟨0, he⟩
  have hgen : ∀ x ∈ V.subalgebra, quotHomogComp U 1 x ∈ V.piece ⟨0, he⟩ := by
    intro x hx
    let S : Subalgebra K U.quotRing :=
      { carrier := { y | quotHomogComp U 1 y ∈ V.piece ⟨0, he⟩ }
        mul_mem' := by
          intro a b ha hb
          rcases Ideal.Quotient.mk_surjective a with ⟨Fa, rfl⟩
          rcases Ideal.Quotient.mk_surjective b with ⟨Fb, rfl⟩
          have hmul1 : MvPolynomial.homogeneousComponent 1 (Fa * Fb) =
              MvPolynomial.homogeneousComponent 0 Fa * MvPolynomial.homogeneousComponent 1 Fb +
              MvPolynomial.homogeneousComponent 1 Fa * MvPolynomial.homogeneousComponent 0 Fb := by
            ext m
            rw [MvPolynomial.coeff_homogeneousComponent]
            change (if Finsupp.degree m = 1 then (Fa * Fb).coeff m else 0) =
              (MvPolynomial.homogeneousComponent 0 Fa * MvPolynomial.homogeneousComponent 1 Fb).coeff m +
              (MvPolynomial.homogeneousComponent 1 Fa * MvPolynomial.homogeneousComponent 0 Fb).coeff m
            by_cases hm : Finsupp.degree m = 1
            · simp only [hm, ↓reduceIte, MvPolynomial.coeff_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun p hp => ?_
              have hpadd : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
              have hdeg : Finsupp.degree p.1 + Finsupp.degree p.2 = 1 := by
                rw [← map_add, hpadd, hm]
              rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent,
                MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
              rcases Nat.add_eq_one_iff.mp hdeg with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · simp [h1, h2]
              · simp [h1, h2]
            · simp only [hm, ↓reduceIte]
              have h0 : ∀ (p q : MvPolynomial (Fin N) K) (d1 d2 : ℕ), d1 + d2 = 1 →
                  (MvPolynomial.homogeneousComponent d1 p *
                    MvPolynomial.homogeneousComponent d2 q).coeff m = 0 := by
                intro p q d1 d2 hd12
                have hhom : (MvPolynomial.homogeneousComponent d1 p *
                    MvPolynomial.homogeneousComponent d2 q).IsHomogeneous 1 := by
                  rw [← hd12]
                  exact (MvPolynomial.homogeneousComponent_isHomogeneous d1 p).mul
                    (MvPolynomial.homogeneousComponent_isHomogeneous d2 q)
                by_contra hne
                have h1 : Finsupp.degree m = 1 := by
                  rw [Finsupp.degree_apply]
                  simpa [Finsupp.weight_apply, Finsupp.sum] using hhom hne
                exact hm h1
              rw [h0 Fa Fb 0 1 rfl, h0 Fa Fb 1 0 rfl, add_zero]
          change quotHomogComp U 1 (U.quotMap (Fa * Fb)) ∈ V.piece ⟨0, he⟩
          rw [quotHomogComp_quotMap, hmul1, map_add, map_mul, map_mul]
          rcases (isQuotForm_zero_iff U (U.quotMap (MvPolynomial.homogeneousComponent 0 Fa))).mp
            ⟨_, MvPolynomial.homogeneousComponent_isHomogeneous 0 Fa, rfl⟩ with ⟨ca, hca⟩
          rcases (isQuotForm_zero_iff U (U.quotMap (MvPolynomial.homogeneousComponent 0 Fb))).mp
            ⟨_, MvPolynomial.homogeneousComponent_isHomogeneous 0 Fb, rfl⟩ with ⟨cb, hcb⟩
          rw [← hca, ← hcb, ← Algebra.smul_def, mul_comm, ← Algebra.smul_def]
          exact Submodule.add_mem _ (Submodule.smul_mem _ ca hb) (Submodule.smul_mem _ cb ha)
        one_mem' := by
          change quotHomogComp U 1 (U.quotMap 1) ∈ V.piece ⟨0, he⟩
          rw [quotHomogComp_of_isQuotForm U ⟨1, MvPolynomial.isHomogeneous_one _ _, rfl⟩]
          simp
        add_mem' := fun ha hb => by
          change quotHomogComp U 1 (_ + _) ∈ V.piece ⟨0, he⟩
          rw [map_add]
          exact Submodule.add_mem _ ha hb
        zero_mem' := by
          change quotHomogComp U 1 0 ∈ V.piece ⟨0, he⟩
          rw [map_zero]; exact Submodule.zero_mem _
        algebraMap_mem' := fun c => by
          change quotHomogComp U 1 (algebraMap K U.quotRing c) ∈ V.piece ⟨0, he⟩
          rw [quotHomogComp_of_isQuotForm U ((isQuotForm_zero_iff U _).mpr ⟨c, rfl⟩)]
          simp }
    have hle : V.subalgebra ≤ S := by
      rw [QuotGradedSubspace.subalgebra, Algebra.adjoin_le_iff]
      intro y hy
      change y ∈ V.toSubmodule at hy
      rw [hto] at hy
      change quotHomogComp U 1 y ∈ V.piece ⟨0, he⟩
      rw [quotHomogComp_of_isQuotForm U (V.isQuotForm ⟨0, he⟩ y hy)]
      simpa using hy
    exact hle hx
  have h1 := hgen Q hQ
  rw [quotHomogComp_of_isQuotForm U hQ1] at h1
  simpa using h1

private lemma associated_quotRing_iff {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) [IsDomain U.quotRing] {p q : U.quotRing} :
    Associated p q ↔ ∃ c : K, c ≠ 0 ∧ q = c • p := by
  constructor
  · rintro ⟨u, rfl⟩
    rcases (isUnit_quotRing_iff U (u : U.quotRing)).mp u.isUnit with ⟨c, hc, hcu⟩
    refine ⟨c, hc, ?_⟩
    rw [← hcu, mul_comm, ← Algebra.smul_def]
  · rintro ⟨c, hc, rfl⟩
    have hu : IsUnit (algebraMap K U.quotRing c) := (isUnit_quotRing_iff U _).mpr ⟨c, hc, rfl⟩
    rcases hu with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    rw [hu, mul_comm, ← Algebra.smul_def]

private lemma irred_deg_of_dvd_term {K : Type} [Field K] {N e k d : ℕ}
    {U : GradedSubspace K N e} [IsDomain U.quotRing] [UniqueFactorizationMonoid U.quotRing]
    (C : QuotCircuit U k d) {q : U.quotRing} (hq : q ∈ C.irredSet) :
    ∃ dq : ℕ, 1 ≤ dq ∧ dq ≤ d ∧ IsQuotForm U dq q := by
  rcases hq with ⟨hq_irr, i, hdvd⟩
  have hprime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  have hex : ∃ p ∈ C.factors i, q ∣ p := by
    have hprod : q ∣ (C.factors i : Multiset U.quotRing).prod := by simpa [QuotCircuit.term] using hdvd
    simpa using hprime.exists_mem_multiset_dvd hprod
  rcases hex with ⟨p, hp_mem, hqp⟩
  rcases C.factor_homog i p hp_mem with ⟨dp, hdp, hphom⟩
  rcases isQuotForm_of_dvd U hphom (C.factor_ne_zero i p hp_mem) hqp with ⟨dq, hdqp, hqhom⟩
  have hdq1 : 1 ≤ dq := by
    by_contra h0
    have hdq0 : dq = 0 := by omega
    subst dq
    rcases (isQuotForm_zero_iff U q).mp hqhom with ⟨c, rfl⟩
    have hc : c ≠ 0 := by
      intro h; subst h; simp at hq_irr
    exact hq_irr.not_isUnit ((isUnit_quotRing_iff U _).mpr ⟨c, hc, rfl⟩)
  exact ⟨dq, hdq1, le_trans hdqp hdp, hqhom⟩

private lemma symmDiffSet_subset_irredSet {K : Type} [Field K] {N e k d : ℕ}
    {U : GradedSubspace K N e} (C : QuotCircuit U k d) (i j : Fin k) :
    symmDiffSet (C.term i) (C.term j) ⊆ C.irredSet := by
  intro q ⟨hq_irr, n, hne⟩
  refine ⟨hq_irr, ?_⟩
  have hn : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0] at hne
    exact hne (by simp)
  by_cases h1 : q ^ n ∣ C.term i
  · exact ⟨i, dvd_trans (dvd_pow_self q (by omega)) h1⟩
  · have h2 : q ^ n ∣ C.term j := by
      by_contra h2
      exact hne ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    exact ⟨j, dvd_trans (dvd_pow_self q (by omega)) h2⟩

private lemma symmDiffSet_comm {R : Type*} [CommMonoid R] (T₁ T₂ : R) :
    symmDiffSet T₁ T₂ = symmDiffSet T₂ T₁ := by
  ext q
  simp only [symmDiffSet, Set.mem_ofPred_eq]
  constructor <;> (rintro ⟨hq, n, h⟩; exact ⟨hq, n, fun h' => h h'.symm⟩)

private lemma term_ne_zero {K : Type} [Field K] {N e k d : ℕ}
    {U : GradedSubspace K N e} [IsDomain U.quotRing]
    (C : QuotCircuit U k d) (i : Fin k) : C.term i ≠ 0 := by
  rw [QuotCircuit.term]
  exact List.prod_ne_zero (fun h => C.factor_ne_zero i 0 h rfl)

private lemma exists_finset_reps_of_dvd {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) [IsDomain U.quotRing] [UniqueFactorizationMonoid U.quotRing]
    {T : U.quotRing} (hT : T ≠ 0) :
    ∃ S : Finset U.quotRing,
      (∀ p ∈ S, Irreducible p ∧ p ∣ T) ∧
      (∀ q : U.quotRing, Irreducible q → q ∣ T → ∃ p ∈ S, ∃ c : K, c ≠ 0 ∧ q = c • p) := by
  classical
  let fs : Multiset U.quotRing := UniqueFactorizationMonoid.factors T
  have hprod : Associated fs.prod T := UniqueFactorizationMonoid.factors_prod hT
  refine ⟨fs.toFinset, ?_, ?_⟩
  · intro p hp
    rw [Multiset.mem_toFinset] at hp
    exact ⟨UniqueFactorizationMonoid.irreducible_of_factor p hp,
      hprod.dvd_iff_dvd_right.mp (Multiset.dvd_prod hp)⟩
  · intro q hq_irr hqdvd
    have hqprod : q ∣ fs.prod := hprod.dvd_iff_dvd_right.mpr hqdvd
    have hprime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    rcases hprime.exists_mem_multiset_dvd hqprod with ⟨p, hp, hqp⟩
    have hp_irr : Irreducible p := UniqueFactorizationMonoid.irreducible_of_factor p hp
    rcases hqp with ⟨r, hr⟩
    have hr_unit : IsUnit r := by
      rcases hp_irr.isUnit_or_isUnit hr with hqu | hru
      · exact absurd hqu hq_irr.not_isUnit
      · exact hru
    have hassoc : Associated p q := by
      rcases hr_unit with ⟨u, hu⟩
      refine ⟨u⁻¹, ?_⟩
      rw [hr, mul_assoc, ← hu, Units.mul_inv, mul_one]
    rcases (associated_quotRing_iff U).mp hassoc with ⟨c, hc, hqeq⟩
    exact ⟨p, Multiset.mem_toFinset.mpr hp, c, hc, hqeq⟩

private lemma exists_finset_reps_irredSet {K : Type} [Field K] {N e k d : ℕ}
    {U : GradedSubspace K N e} [IsDomain U.quotRing] [UniqueFactorizationMonoid U.quotRing]
    (C : QuotCircuit U k d) :
    ∃ S : Finset U.quotRing,
      (∀ p ∈ S, p ∈ C.irredSet) ∧
      (∀ q ∈ C.irredSet, ∃ p ∈ S, ∃ c : K, c ≠ 0 ∧ q = c • p) := by
  classical
  have hreps : ∀ i : Fin k, ∃ Si : Finset U.quotRing,
      (∀ p ∈ Si, Irreducible p ∧ p ∣ C.term i) ∧
      (∀ q : U.quotRing, Irreducible q → q ∣ C.term i → ∃ p ∈ Si, ∃ c : K, c ≠ 0 ∧ q = c • p) :=
    fun i => exists_finset_reps_of_dvd U (term_ne_zero C i)
  choose Si hSi_mem hSi_rep using hreps
  refine ⟨Finset.univ.biUnion Si, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨i, _, hpi⟩
    exact ⟨(hSi_mem i p hpi).1, i, (hSi_mem i p hpi).2⟩
  · intro q ⟨hq_irr, i, hqdvd⟩
    rcases hSi_rep i q hq_irr hqdvd with ⟨p, hpi, c, hc, hqeq⟩
    exact ⟨p, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hpi⟩, c, hc, hqeq⟩

private lemma finiteDimensional_span_symmDiff {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) [IsDomain U.quotRing] [UniqueFactorizationMonoid U.quotRing]
    {T₁ T₂ : U.quotRing} (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) :
    FiniteDimensional K (Submodule.span K (symmDiffSet T₁ T₂)) := by
  classical
  rcases exists_finset_reps_of_dvd U hT₁ with ⟨S₁, _, hrep₁⟩
  rcases exists_finset_reps_of_dvd U hT₂ with ⟨S₂, _, hrep₂⟩
  have hle : Submodule.span K (symmDiffSet T₁ T₂) ≤
      Submodule.span K ((S₁ ∪ S₂ : Finset U.quotRing) : Set U.quotRing) := by
    rw [Submodule.span_le]
    intro q ⟨hq_irr, n, hne⟩
    have hn : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      rw [hn0] at hne
      exact hne (by simp)
    by_cases h1 : q ^ n ∣ T₁
    · rcases hrep₁ q hq_irr (dvd_trans (dvd_pow_self q (by omega)) h1) with ⟨p, hp, c, _, rfl⟩
      exact Submodule.smul_mem _ c (Submodule.subset_span (Finset.mem_union_left S₂ hp))
    · have h2 : q ^ n ∣ T₂ := by
        by_contra h2; exact hne ⟨fun h => absurd h h1, fun h => absurd h h2⟩
      rcases hrep₂ q hq_irr (dvd_trans (dvd_pow_self q (by omega)) h2) with ⟨p, hp, c, _, rfl⟩
      exact Submodule.smul_mem _ c (Submodule.subset_span (Finset.mem_union_right S₁ hp))
  have : FiniteDimensional K (Submodule.span K ((S₁ ∪ S₂ : Finset U.quotRing) : Set U.quotRing)) :=
    FiniteDimensional.span_of_finite K (S₁ ∪ S₂).finite_toSet
  exact Submodule.finiteDimensional_of_le hle

/-! ## 3. Step 1: Greedy Decreasing-Degree Priority Core -/

/-- Prepending `g ∉ span acc` to a list `ch` that is linearly independent and disjoint from
`span (g :: acc)` yields a linearly independent list `g :: ch` disjoint from `span acc`. -/
private lemma greedy_cons_step {K : Type} [Field K] {N e : ℕ} {U : GradedSubspace K N e}
    {g : U.quotRing} {acc ch : List U.quotRing}
    (hg_not : g ∉ Submodule.span K { x | x ∈ acc })
    (hli : LinearIndependent K (fun idx : Fin ch.length => ch[idx]))
    (hdisj : Submodule.span K { x | x ∈ ch } ⊓ Submodule.span K { x | x ∈ g :: acc } = ⊥) :
    LinearIndependent K (fun idx : Fin (g :: ch).length => (g :: ch)[idx]) ∧
    Submodule.span K { x | x ∈ g :: ch } ⊓ Submodule.span K { x | x ∈ acc } = ⊥ := by
  classical
  constructor
  · rw [linearIndependent_iff']
    intro s c hsum idx hidx
    let idx0 : Fin (g :: ch).length := ⟨0, Nat.zero_lt_succ _⟩
    have hmem_ch : (∑ j ∈ s.erase idx0, c j • (g :: ch)[j]) ∈ Submodule.span K { x | x ∈ ch } := by
      refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      have hj0 : j.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hj).1 (Fin.ext h0)
      rcases j with ⟨jv, hjv⟩
      cases jv with
      | zero => exact absurd rfl hj0
      | succ m =>
        change (g :: ch)[m + 1] ∈ ch
        exact List.getElem_mem _
    have hc0 : ∀ h0 : idx0 ∈ s, c idx0 = 0 := by
      intro h0
      rw [← Finset.add_sum_erase s _ h0] at hsum
      have h1 : c idx0 • g = - ∑ j ∈ s.erase idx0, c j • (g :: ch)[j] :=
        eq_neg_of_add_eq_zero_left hsum
      have hneg_mem : c idx0 • g ∈ Submodule.span K { x | x ∈ ch } := by
        rw [h1]; exact Submodule.neg_mem _ hmem_ch
      have hmem_gacc : c idx0 • g ∈ Submodule.span K { x | x ∈ g :: acc } :=
        Submodule.smul_mem _ _ (Submodule.subset_span List.mem_cons_self)
      have hbot : c idx0 • g ∈ (⊥ : Submodule K U.quotRing) := by
        rw [← hdisj]; exact ⟨hneg_mem, hmem_gacc⟩
      rw [Submodule.mem_bot] at hbot
      rcases smul_eq_zero.mp hbot with hc | hg0
      · exact hc
      · exact absurd (hg0 ▸ Submodule.zero_mem _) hg_not
    by_cases hidx0 : idx = idx0
    · subst hidx0; exact hc0 hidx
    · have hsum_rest : ∑ j ∈ s.erase idx0, c j • (g :: ch)[j] = 0 := by
        by_cases h0 : idx0 ∈ s
        · rw [← Finset.add_sum_erase s _ h0, hc0 h0, zero_smul, zero_add] at hsum; exact hsum
        · rw [Finset.erase_eq_of_notMem h0]; exact hsum
      let emb : Fin ch.length ↪ Fin (g :: ch).length :=
        ⟨fun j => ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, fun a b hab => Fin.ext (by simpa using hab)⟩
      have hidx_pos : 0 < idx.val := Nat.pos_of_ne_zero (fun h => hidx0 (Fin.ext h))
      let idx' : Fin ch.length :=
        ⟨idx.val - 1, by have := idx.isLt; simp only [List.length_cons] at this; omega⟩
      have hsum' : ∑ j : Fin ch.length,
          (if emb j ∈ s.erase idx0 then c (emb j) else 0) • ch[j] = 0 := by
        have hflt : ∑ j : Fin ch.length,
            (if emb j ∈ s.erase idx0 then c (emb j) else 0) • ch[j] =
            ∑ j ∈ Finset.univ.filter (fun j : Fin ch.length => emb j ∈ s.erase idx0),
              c (emb j) • ch[j] := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> simp
        rw [hflt]
        have heq_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin ch.length => emb j ∈ s.erase idx0),
              c (emb j) • ch[j] =
            ∑ j ∈ s.erase idx0, c j • (g :: ch)[j] := by
          refine Finset.sum_nbij emb ?_ ?_ ?_ ?_
          · intro j hj; exact (Finset.mem_filter.mp hj).2
          · intro a _ b _ hab; exact emb.injective hab
          · intro j hj
            have hj0 : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
            have hjlt : j.val - 1 < ch.length := by
              have := j.isLt; simp only [List.length_cons] at this; omega
            have he : emb ⟨j.val - 1, hjlt⟩ = j := by
              apply Fin.ext; change (j.val - 1) + 1 = j.val; omega
            refine ⟨⟨j.val - 1, hjlt⟩, ?_, he⟩
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, he]
            exact hj
          · intro j _; rfl
        rw [heq_sum, hsum_rest]
      have hcoeff := (linearIndependent_iff'.mp hli) Finset.univ _ hsum' idx' (Finset.mem_univ _)
      have hemb_idx : emb idx' = idx := by
        apply Fin.ext; change (idx.val - 1) + 1 = idx.val; omega
      have hmem_er : idx ∈ s.erase idx0 := Finset.mem_erase.mpr ⟨hidx0, hidx⟩
      simp only [hemb_idx, hmem_er, ↓reduceIte] at hcoeff
      exact hcoeff
  · rw [eq_bot_iff]
    intro x ⟨hx1, hx2⟩
    have hset : { y | y ∈ g :: ch } = insert g { y | y ∈ ch } := by ext y; simp
    rw [hset] at hx1
    rcases Submodule.mem_span_insert.mp hx1 with ⟨c, y2, hy2, rfl⟩
    have hy2_mem : y2 ∈ Submodule.span K { y | y ∈ g :: acc } := by
      have : y2 = (c • g + y2) - c • g := by abel
      rw [this]
      refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ (Submodule.subset_span List.mem_cons_self))
      exact Submodule.span_mono (fun z hz => List.mem_cons_of_mem g hz) hx2
    have hy2_bot : y2 ∈ (⊥ : Submodule K U.quotRing) := by
      rw [← hdisj]; exact ⟨hy2, hy2_mem⟩
    rw [Submodule.mem_bot] at hy2_bot
    subst y2
    rw [add_zero] at hx2 ⊢
    have hc0 : c = 0 := by
      by_contra hc
      have hg_in : g ∈ Submodule.span K { y | y ∈ acc } := by
        have : g = c⁻¹ • (c • g) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        rw [this]; exact Submodule.smul_mem _ _ hx2
      exact hg_not hg_in
    rw [hc0, zero_smul]; exact Submodule.zero_mem _

/-- Greedily pick `t` elements from a set `D` linearly independent of `acc`, always choosing
degree-`d` elements first whenever one exists outside `span K acc`. -/
private lemma greedy_pick_pair {K : Type} [Field K] {N e d : ℕ}
    {U : GradedSubspace K N e} (D : Set U.quotRing)
    (t : ℕ) (acc : List U.quotRing) :
    (D ⊆ (Submodule.span K { x | x ∈ acc } : Set U.quotRing) ∨
      ∃ chosen : List U.quotRing, chosen.length ≤ t ∧
        (∀ x ∈ chosen, x ∈ D) ∧
        D ⊆ (Submodule.span K { x | x ∈ chosen ++ acc } : Set U.quotRing)) ∨
    (∃ chosen : List U.quotRing, chosen.length = t ∧
      (∀ x ∈ chosen, x ∈ D) ∧
      LinearIndependent K (fun idx : Fin chosen.length => chosen[idx]) ∧
      Submodule.span K { x | x ∈ chosen } ⊓ Submodule.span K { x | x ∈ acc } = ⊥ ∧
      ((∃ x ∈ chosen, ¬ IsQuotForm U d x) →
        ∀ F ∈ D, IsQuotForm U d F → F ∈ Submodule.span K { x | x ∈ chosen ++ acc })) := by
  induction t generalizing acc with
  | zero =>
    right
    refine ⟨[], rfl, fun _ h => by simp at h, ?_, ?_, fun ⟨_, h, _⟩ => by simp at h⟩
    · rw [linearIndependent_iff']; intro _ _ _ i; exact Fin.elim0 i
    · simp
  | succ t ih =>
    by_cases hdeg : ∃ g ∈ D, IsQuotForm U d g ∧ g ∉ Submodule.span K { x | x ∈ acc }
    · rcases hdeg with ⟨g, hgD, hg_hom, hg_not⟩
      rcases ih (g :: acc) with (hsub | ⟨ch, hlen, hchD, hsub⟩) | ⟨ch, hlen, hchD, hli, hdisj, hprio⟩
      · left; right
        exact ⟨[g], by simp, fun x hx => by rw [List.mem_singleton.mp hx]; exact hgD,
          by simpa using hsub⟩
      · left; right
        refine ⟨ch ++ [g], by simp; omega, ?_, ?_⟩
        · intro x hx
          rcases List.mem_append.mp hx with h | h
          · exact hchD x h
          · rw [List.mem_singleton.mp h]; exact hgD
        · simpa [List.append_assoc] using hsub
      · right
        have hstep := greedy_cons_step hg_not hli hdisj
        refine ⟨g :: ch, by simp [hlen], ?_, hstep.1, hstep.2, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | h
          · exact hgD
          · exact hchD x h
        · rintro ⟨x, hx, hx_not⟩ F hFD hFhom
          rcases List.mem_cons.mp hx with rfl | hxch
          · exact absurd hg_hom hx_not
          · have h1 := hprio ⟨x, hxch, hx_not⟩ F hFD hFhom
            refine Submodule.span_mono ?_ h1
            intro y hy
            simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_cons] at hy ⊢
            tauto
    · push Not at hdeg
      by_cases hany : ∃ g ∈ D, g ∉ Submodule.span K { x | x ∈ acc }
      · rcases hany with ⟨g, hgD, hg_not⟩
        rcases ih (g :: acc) with (hsub | ⟨ch, hlen, hchD, hsub⟩) | ⟨ch, hlen, hchD, hli, hdisj, _⟩
        · left; right
          exact ⟨[g], by simp, by simpa using hgD, by simpa using hsub⟩
        · left; right
          refine ⟨ch ++ [g], by simp; omega, ?_, ?_⟩
          · intro x hx
            rcases List.mem_append.mp hx with h | h
            · exact hchD x h
            · rw [List.mem_singleton.mp h]; exact hgD
          · simpa [List.append_assoc] using hsub
        · right
          have hstep := greedy_cons_step hg_not hli hdisj
          refine ⟨g :: ch, by simp [hlen], ?_, hstep.1, hstep.2, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | h
            · exact hgD
            · exact hchD x h
          · intro _ F hFD hFhom
            exact Submodule.span_mono (fun y hy => List.mem_append_right _ hy) (hdeg F hFD hFhom)
      · push Not at hany
        left; left
        exact hany

/-- Iterate `greedy_pick_pair` over a list of index pairs `pairs`. -/
private lemma greedy_pick_all {K : Type} [Field K] {N e k d a : ℕ} (ha : 1 ≤ a)
    {U : GradedSubspace K N e} (C : QuotCircuit U k d)
    (pairs : List (Fin k × Fin k)) (acc : List U.quotRing) :
    (∃ p ∈ pairs, ∃ S : List U.quotRing, S.length ≤ acc.length + pairs.length * a ∧
      symmDiffSet (C.term p.1) (C.term p.2) ⊆ (Submodule.span K { x | x ∈ S } : Set U.quotRing)) ∨
    (∃ all : List U.quotRing, all.length = pairs.length * a ∧
      (∀ x ∈ all, x ∈ C.irredSet) ∧
      (∀ p ∈ pairs, ∃ G : Fin a → U.quotRing,
        (∀ r, G r ∈ symmDiffSet (C.term p.1) (C.term p.2)) ∧
        (∀ r, G r ∈ Submodule.span K { x | x ∈ all ++ acc }) ∧
        LinearIndependent K G ∧
        ((∃ r, ¬ IsQuotForm U d (G r)) →
          ∀ F ∈ symmDiffSet (C.term p.1) (C.term p.2), IsQuotForm U d F →
            F ∈ Submodule.span K { x | x ∈ all ++ acc }))) := by
  induction pairs generalizing acc with
  | nil =>
    right
    exact ⟨[], by simp, fun _ h => by simp at h, fun _ h => by simp at h⟩
  | cons p ps ih =>
    rcases greedy_pick_pair (d := d) (symmDiffSet (C.term p.1) (C.term p.2)) a acc with
      (hsub | ⟨ch, hlen, _, hsub⟩) | ⟨ch, hlen, hchD, hli, _, hprio⟩
    · left
      refine ⟨p, List.mem_cons_self, acc, ?_, hsub⟩
      simp only [List.length_cons]
      nlinarith
    · left
      refine ⟨p, List.mem_cons_self, ch ++ acc, ?_, hsub⟩
      simp only [List.length_append, List.length_cons]
      nlinarith
    · rcases ih (ch ++ acc) with ⟨q, hq, S, hSlen, hSsub⟩ | ⟨rest, hrestLen, hrestMem, hrestG⟩
      · left
        refine ⟨q, List.mem_cons_of_mem p hq, S, ?_, hSsub⟩
        simp only [List.length_append, List.length_cons, hlen] at hSlen ⊢
        nlinarith
      · right
        refine ⟨rest ++ ch, ?_, ?_, ?_⟩
        · simp [hrestLen, hlen]; ring
        · intro x hx
          rcases List.mem_append.mp hx with h | h
          · exact hrestMem x h
          · exact symmDiffSet_subset_irredSet C p.1 p.2 (hchD x h)
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hqps
          · let G : Fin a → U.quotRing := fun r => ch[r.val]'(by omega)
            refine ⟨G, fun r => hchD _ (List.getElem_mem _), ?_, ?_, ?_⟩
            · intro r
              refine Submodule.subset_span ?_
              simp [G]
            · have hli' : LinearIndependent K (fun r : Fin a => ch[r.val]'(by omega)) := by
                refine hli.comp (fun r : Fin a => ⟨r.val, by omega⟩) ?_
                intro r₁ r₂ h; exact Fin.ext (by simpa using h)
              exact hli'
            · intro ⟨r, hr⟩ F hFD hFhom
              have h1 := hprio ⟨G r, List.getElem_mem _, hr⟩ F hFD hFhom
              refine Submodule.span_mono ?_ h1
              intro y hy
              simp only [Set.mem_ofPred_eq, List.mem_append] at hy ⊢
              tauto
          · rcases hrestG q hqps with ⟨G, hGD, hGmem, hGli, hGprio⟩
            refine ⟨G, hGD, ?_, hGli, ?_⟩
            · intro r
              simpa [List.append_assoc] using hGmem r
            · intro hex F hFD hFhom
              simpa [List.append_assoc] using hGprio hex F hFD hFhom

/-! ## 4. Step 2 & Step 3 Helpers for `priority_core_dichotomy` -/

/-- A degree-`d` form `Q` is `μStar`-strong if it has a homogeneous lift whose adjunction to `U`
is `μStar`-strong. -/
private def IsStrongDegD {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) (μStar : StrengthFn e) (d : ℕ) (Q : U.quotRing) : Prop :=
  ∃ (H_lift : MvPolynomial (Fin N) K) (hH : H_lift.IsHomogeneous d),
    U.quotMap H_lift = Q ∧ (U.adjoinForm H_lift hH).IsStrong μStar

private lemma isStrongDegD_smul {K : Type} [Field K] {N e d : ℕ}
    {U : GradedSubspace K N e} {μStar : StrengthFn e} {Q : U.quotRing}
    {c : K} (hc : c ≠ 0) (h : IsStrongDegD U μStar d Q) :
    IsStrongDegD U μStar d (c • Q) := by
  rcases h with ⟨H, hH, hQ, hStr⟩
  have hH' : (c • H).IsHomogeneous d := by
    simpa [MvPolynomial.smul_eq_C_mul] using (MvPolynomial.isHomogeneous_C (Fin N) c).mul hH
  have hpiece : ∀ i : Fin e, (U.adjoinForm (c • H) hH').piece i = (U.adjoinForm H hH).piece i := by
    intro i
    dsimp [GradedSubspace.adjoinForm]
    split_ifs
    · congr 1
      apply le_antisymm
      · rw [Submodule.span_singleton_le_iff_mem]
        exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton H))
      · rw [Submodule.span_singleton_le_iff_mem]
        have hmem : c⁻¹ • (c • H) ∈ Submodule.span K ({c • H} : Set (MvPolynomial (Fin N) K)) :=
          Submodule.smul_mem _ c⁻¹ (Submodule.subset_span (Set.mem_singleton (c • H)))
        rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hmem
    · rfl
  have hdim : (U.adjoinForm (c • H) hH').dimSeq = (U.adjoinForm H hH).dimSeq := by
    funext i; dsimp [GradedSubspace.dimSeq]; rw [hpiece i]
  refine ⟨c • H, hH', by rw [map_smul, hQ], ?_⟩
  intro i
  rw [hdim, hpiece i]
  exact hStr i

/-- Step 2: Any degree-`d` form failing `IsStrongDegD` has a `(M - 2)`-collapse, hence
`PsDistLt d M Q V`. -/
private lemma psDistLt_of_not_isStrongDegD {K : Type} [Field K] {N e d : ℕ}
    (hd : 1 ≤ d) (hde : d ≤ e)
    {U : GradedSubspace K N e} {μStar : StrengthFn e} (hμStar : IsAscending μStar)
    (hU : U.IsStrong (strengthTrans μStar (degBasisVec e d)))
    (V : QuotGradedSubspace U) {Q : U.quotRing}
    (hQhom : IsQuotForm U d Q) (hNot : ¬ IsStrongDegD U μStar d Q) :
    PsDistLt d (μStar (vecAdd U.dimSeq (degBasisVec e d)) ⟨d - 1, by omega⟩ + 2) Q V := by
  rcases hQhom with ⟨Q_lift, hQ_lift, rfl⟩
  have hNotStr : ¬ (U.adjoinForm Q_lift hQ_lift).IsStrong μStar :=
    fun hS => hNot ⟨Q_lift, hQ_lift, rfl, hS⟩
  have hdimLe : vecLe (U.adjoinForm Q_lift hQ_lift).dimSeq (vecAdd U.dimSeq (degBasisVec e d)) :=
    adjoinForm_dimSeq_le U Q_lift hQ_lift
  have hOther : ∀ i : Fin e, i.val + 1 ≠ d →
      IsStrongSubspace (i.val + 1) (μStar (U.adjoinForm Q_lift hQ_lift).dimSeq i)
        ((U.adjoinForm Q_lift hQ_lift).piece i) := by
    intro i hi
    have hpi : (U.adjoinForm Q_lift hQ_lift).piece i = U.piece i := by
      dsimp [GradedSubspace.adjoinForm]; simp only [hi, ↓reduceIte]
    rw [hpi]
    exact isStrongSubspace_mono (hμStar _ _ hdimLe i) (hU i)
  have hFailD : ¬ IsStrongSubspace d
      (μStar (U.adjoinForm Q_lift hQ_lift).dimSeq ⟨d - 1, by omega⟩)
      ((U.adjoinForm Q_lift hQ_lift).piece ⟨d - 1, by omega⟩) := by
    intro hD
    apply hNotStr
    intro i
    by_cases hi : i.val + 1 = d
    · have hi' : i = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hi']
      simpa [Nat.sub_add_cancel hd] using hD
    · exact hOther i hi
  have hhomD : ∀ F ∈ (U.adjoinForm Q_lift hQ_lift).piece ⟨d - 1, by omega⟩, F.IsHomogeneous d := by
    intro F hF
    simpa [Nat.sub_add_cancel hd] using (U.adjoinForm Q_lift hQ_lift).isHomogeneous ⟨d - 1, by omega⟩ F hF
  rw [IsStrongSubspace] at hFailD
  push Not at hFailD
  rcases hFailD hhomD with ⟨F, hFmem, hFne, hFcol⟩
  dsimp [GradedSubspace.adjoinForm] at hFmem
  have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel hd
  simp only [hd1, ↓reduceIte] at hFmem
  rw [Submodule.mem_sup] at hFmem
  rcases hFmem with ⟨u, hu, h, hh, rfl⟩
  rw [Submodule.mem_span_singleton] at hh
  rcases hh with ⟨c, rfl⟩
  have hc : c ≠ 0 := by
    intro hc0
    subst hc0
    rw [zero_smul, add_zero] at hFne hFcol
    have hUstr := isStrongSubspace_mono (hμStar _ _ hdimLe ⟨d - 1, by omega⟩) (hU ⟨d - 1, by omega⟩)
    rw [hd1] at hUstr
    exact hUstr.2 u hu hFne hFcol
  rcases hFcol with ⟨G, degG, hdegG, hmemG⟩
  have hu0 : U.quotMap u = 0 := by
    rw [GradedSubspace.quotMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Submodule.mem_iSup_of_mem ⟨d - 1, by omega⟩ hu)
  have hqcol : HasQuotCollapse U d (μStar (U.adjoinForm Q_lift hQ_lift).dimSeq ⟨d - 1, by omega⟩)
      (U.quotMap Q_lift) := by
    have h1 : U.quotMap (u + c • Q_lift) ∈ Ideal.span (Set.range (fun j => U.quotMap (G j))) := by
      have hmap := Ideal.mem_map_of_mem (U.quotMap.toRingHom) hmemG
      rw [Ideal.map_span, ← Set.range_comp] at hmap
      exact hmap
    rw [map_add, hu0, zero_add, map_smul] at h1
    have h2 : HasQuotCollapse U d (μStar (U.adjoinForm Q_lift hQ_lift).dimSeq ⟨d - 1, by omega⟩)
        (c • U.quotMap Q_lift) :=
      ⟨fun j => U.quotMap (G j), degG,
        fun j => ⟨(hdegG j).1, (hdegG j).2.1, ⟨G j, (hdegG j).2.2, rfl⟩⟩, h1⟩
    have h3 := hasQuotCollapse_smul c⁻¹ h2
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h3
  have hps := psDistLt_of_collapse (V := V) hqcol
  exact psDistLt_mono_s (by
    have hle := hμStar _ _ hdimLe ⟨d - 1, by omega⟩
    omega) hps

/-- Greedily extract a subset `𝒢 ⊆ l` of elements pairwise linearly independent modulo
`V_core.subalgebra`, such that every element of `l` is a nonzero scalar multiple of some element
of `𝒢` modulo `V_core.subalgebra`. -/
private lemma extract_mod_reps {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} (V_core : QuotGradedSubspace U)
    (l : List U.quotRing) (hl : ∀ x ∈ l, x ∉ V_core.subalgebra) :
    ∃ 𝒢 : Finset U.quotRing,
      (∀ x ∈ 𝒢, x ∈ l) ∧
      (∀ F₁ ∈ 𝒢, ∀ F₂ ∈ 𝒢, F₁ ≠ F₂ →
        ∀ c₁ c₂ : K, c₁ • F₁ + c₂ • F₂ ∈ V_core.subalgebra → c₁ = 0 ∧ c₂ = 0) ∧
      (∀ x ∈ l, ∃ F ∈ 𝒢, ∃ c : K, c ≠ 0 ∧ x - c • F ∈ V_core.subalgebra) := by
  classical
  induction l with
  | nil =>
    exact ⟨∅, fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩
  | cons a t ih =>
    rcases ih (fun x hx => hl x (List.mem_cons_of_mem a hx)) with ⟨𝒢, h𝒢sub, h𝒢ind, h𝒢rep⟩
    by_cases hex : ∃ F ∈ 𝒢, ∃ c : K, c ≠ 0 ∧ a - c • F ∈ V_core.subalgebra
    · refine ⟨𝒢, fun x hx => List.mem_cons_of_mem a (h𝒢sub x hx), h𝒢ind, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with hxa | hxt
      · rw [hxa]; exact hex
      · exact h𝒢rep x hxt
    · push Not at hex
      refine ⟨insert a 𝒢, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with hxa | hx𝒢
        · rw [hxa]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (h𝒢sub x hx𝒢)
      · intro F₁ hF₁ F₂ hF₂ hne c₁ c₂ hmem
        have ha_not : a ∉ V_core.subalgebra := hl a List.mem_cons_self
        rcases Finset.mem_insert.mp hF₁ with hF₁a | hF₁𝒢 <;>
        rcases Finset.mem_insert.mp hF₂ with hF₂a | hF₂𝒢
        · exact absurd (hF₁a.trans hF₂a.symm) hne
        · rw [hF₁a] at hmem
          have hc₁ : c₁ = 0 := by
            by_contra hc1
            have hc2 : c₂ ≠ 0 := by
              intro hc2; subst hc2; rw [zero_smul, add_zero] at hmem
              have : a = c₁⁻¹ • (c₁ • a) := by rw [smul_smul, inv_mul_cancel₀ hc1, one_smul]
              exact ha_not (this ▸ V_core.subalgebra.smul_mem hmem c₁⁻¹)
            have hdiff : a - (-(c₁⁻¹ * c₂)) • F₂ ∈ V_core.subalgebra := by
              have : a - (-(c₁⁻¹ * c₂)) • F₂ = c₁⁻¹ • (c₁ • a + c₂ • F₂) := by
                rw [smul_add, smul_smul, inv_mul_cancel₀ hc1, one_smul, smul_smul]
                simp [sub_eq_add_neg]
              rw [this]; exact V_core.subalgebra.smul_mem hmem c₁⁻¹
            exact hex F₂ hF₂𝒢 (-(c₁⁻¹ * c₂)) (neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hc1) hc2)) hdiff
          subst hc₁; rw [zero_smul, zero_add] at hmem
          have hc₂ : c₂ = 0 := by
            by_contra hc2
            have : F₂ = c₂⁻¹ • (c₂ • F₂) := by rw [smul_smul, inv_mul_cancel₀ hc2, one_smul]
            exact hl F₂ (List.mem_cons_of_mem a (h𝒢sub F₂ hF₂𝒢))
              (this ▸ V_core.subalgebra.smul_mem hmem c₂⁻¹)
          exact ⟨rfl, hc₂⟩
        · rw [hF₂a] at hmem
          have hc₂ : c₂ = 0 := by
            by_contra hc2
            have hc1 : c₁ ≠ 0 := by
              intro hc1; subst hc1; rw [zero_smul, zero_add] at hmem
              have : a = c₂⁻¹ • (c₂ • a) := by rw [smul_smul, inv_mul_cancel₀ hc2, one_smul]
              exact ha_not (this ▸ V_core.subalgebra.smul_mem hmem c₂⁻¹)
            have hdiff : a - (-(c₂⁻¹ * c₁)) • F₁ ∈ V_core.subalgebra := by
              have : a - (-(c₂⁻¹ * c₁)) • F₁ = c₂⁻¹ • (c₁ • F₁ + c₂ • a) := by
                rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hc2, one_smul, add_comm]
                simp [sub_eq_add_neg]
              rw [this]; exact V_core.subalgebra.smul_mem hmem c₂⁻¹
            exact hex F₁ hF₁𝒢 (-(c₂⁻¹ * c₁)) (neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hc2) hc1)) hdiff
          subst hc₂; rw [zero_smul, add_zero] at hmem
          have hc₁ : c₁ = 0 := by
            by_contra hc1
            have : F₁ = c₁⁻¹ • (c₁ • F₁) := by rw [smul_smul, inv_mul_cancel₀ hc1, one_smul]
            exact hl F₁ (List.mem_cons_of_mem a (h𝒢sub F₁ hF₁𝒢))
              (this ▸ V_core.subalgebra.smul_mem hmem c₁⁻¹)
          exact ⟨hc₁, rfl⟩
        · exact h𝒢ind F₁ hF₁𝒢 F₂ hF₂𝒢 hne c₁ c₂ hmem
      · intro x hx
        rcases List.mem_cons.mp hx with hxa | hxt
        · rw [hxa]
          exact ⟨a, Finset.mem_insert_self a 𝒢, 1, one_ne_zero, by simp [V_core.subalgebra.zero_mem]⟩
        · rcases h𝒢rep x hxt with ⟨F, hF, c, hc, hdiff⟩
          exact ⟨F, Finset.mem_insert_of_mem hF, c, hc, hdiff⟩

/-- Step 3, Sub-case 1 (Core-preserving): if `H_s` is core-preserving for `(i, j)`, then
`Φ_s (G 1), ..., Φ_s (G a)` are linearly independent elements of `symmDiffSet (Φ_s T_i) (Φ_s T_j)`. -/
private lemma core_preserving_pair_bound {K : Type} [Field K] {N e k d a b : ℕ}
    (hd : 1 ≤ d) (hde : d ≤ e)
    {U : GradedSubspace K N e} [IsDomain U.quotRing] [UniqueFactorizationMonoid U.quotRing]
    (C : QuotCircuit U k d)
    (V_core : QuotGradedSubspace U) (M : ℕ) (hM2 : 2 ≤ M)
    (H : Fin b → U.quotRing) (hH_not : ∀ u, H u ∉ V_core.subalgebra)
    (hH_far : ∀ c : Fin b → K, c ≠ 0 → ¬ PsDistLt d M (∑ u, c u • H u) V_core)
    (s : Fin b) (H_lift : MvPolynomial (Fin N) K) (hH_hom : H_lift.IsHomogeneous d)
    (hH_eq : U.quotMap H_lift = H s)
    [IsDomain (U.adjoinForm H_lift hH_hom).quotRing]
    [UniqueFactorizationMonoid (U.adjoinForm H_lift hH_hom).quotRing]
    (i j : Fin k) (G : Fin a → U.quotRing)
    (hGD : ∀ r, G r ∈ symmDiffSet (C.term i) (C.term j))
    (hGmem : ∀ r, G r ∈ V_core.toSubmodule)
    (hGli : LinearIndependent K G)
    (hGprio : (∃ r, ¬ IsQuotForm U d (G r)) →
      ∀ F ∈ symmDiffSet (C.term i) (C.term j), IsQuotForm U d F → F ∈ V_core.subalgebra)
    (hΦi : U.adjoinFormMap H_lift hH_hom (C.term i) ≠ 0)
    (hΦj : U.adjoinFormMap H_lift hH_hom (C.term j) ≠ 0)
    (hNotColl : ¬ ∃ (r : Fin a) (F : U.quotRing) (α₁ α₂ : K),
      F ∈ symmDiffSet (C.term i) (C.term j) ∧ α₁ ≠ 0 ∧ α₂ ≠ 0 ∧
      F = α₁ • G r + α₂ • H s) :
    a ≤ Module.finrank K (Submodule.span K
      (symmDiffSet (U.adjoinFormMap H_lift hH_hom (C.term i))
        (U.adjoinFormMap H_lift hH_hom (C.term j)))) := by
  classical
  let U_s := U.adjoinForm H_lift hH_hom
  let Φ_s := U.adjoinFormMap H_lift hH_hom
  have hfd_sd : FiniteDimensional K
      (Submodule.span K (symmDiffSet (Φ_s (C.term i)) (Φ_s (C.term j)))) :=
    finiteDimensional_span_symmDiff U_s hΦi hΦj
  have hHs_ndvd : ∀ F ∈ symmDiffSet (C.term i) (C.term j), Φ_s F ≠ 0 := by
    intro F hF hF0
    rw [adjoinFormMap_eq_zero_iff hd hde, hH_eq] at hF0
    rcases hF with ⟨_, n, hne⟩
    have hn : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      rw [hn0] at hne
      exact hne (by simp)
    by_cases h1 : F ^ n ∣ C.term i
    · exact hΦi ((adjoinFormMap_eq_zero_iff hd hde U H_lift hH_hom _).mpr
        (by rw [hH_eq]; exact dvd_trans hF0 (dvd_trans (dvd_pow_self F (by omega)) h1)))
    · have h2 : F ^ n ∣ C.term j := by
        by_contra h2; exact hne ⟨fun h => absurd h h1, fun h => absurd h h2⟩
      exact hΦj ((adjoinFormMap_eq_zero_iff hd hde U H_lift hH_hom _).mpr
        (by rw [hH_eq]; exact dvd_trans hF0 (dvd_trans (dvd_pow_self F (by omega)) h2)))
  have hG_li : LinearIndependent K (fun r : Fin a => Φ_s (G r)) := by
    rw [linearIndependent_iff']
    intro S' c hsum r hr
    have h0 : Φ_s (∑ u ∈ S', c u • G u) = 0 := by
      simpa [map_sum, map_smul] using hsum
    have hcomp0 : ∀ m : ℕ, m ≤ d → quotHomogComp U m (∑ u ∈ S', c u • G u) = 0 := by
      intro m hmd
      have hΦm : Φ_s (quotHomogComp U m (∑ u ∈ S', c u • G u)) = 0 := by
        rw [← quotHomogComp_adjoinFormMap, h0, map_zero]
      by_cases hlt : m < d
      · exact adjoinFormMap_eq_zero_of_lt hd hde hlt U H_lift hH_hom
          (isQuotForm_quotHomogComp U _) hΦm
      · have hmeq : m = d := by omega
        subst m
        rcases adjoinFormMap_eq_zero_of_eq hd hde U H_lift hH_hom
            (isQuotForm_quotHomogComp U _) hΦm with ⟨lam, hlam⟩
        rw [hH_eq] at hlam
        have hmemV : quotHomogComp U d (∑ u ∈ S', c u • G u) ∈ V_core.subalgebra := by
          have hsumV : ∑ u ∈ S', c u • G u ∈ V_core.toSubmodule :=
            Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (hGmem u)
          have hcompV : quotHomogComp U d (∑ u ∈ S', c u • G u) ∈ V_core.piece ⟨d - 1, by omega⟩ := by
            have h1 : ∀ x ∈ V_core.toSubmodule,
                quotHomogComp U d x ∈ V_core.piece ⟨d - 1, by omega⟩ := by
              intro x hx
              rw [QuotGradedSubspace.toSubmodule] at hx
              refine Submodule.iSup_induction
                (motive := fun y => quotHomogComp U d y ∈ V_core.piece ⟨d - 1, by omega⟩)
                (p := V_core.piece) hx ?_ ?_ ?_
              · intro l y hy
                rw [quotHomogComp_of_isQuotForm U (V_core.isQuotForm l y hy)]
                split_ifs with hl
                · have hl' : l = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [← hl']; exact hy
                · exact Submodule.zero_mem _
              · simp
              · intro x₁ x₂ h₁ h₂; rw [map_add]; exact Submodule.add_mem _ h₁ h₂
            exact h1 _ hsumV
          exact Algebra.subset_adjoin (Submodule.mem_iSup_of_mem ⟨d - 1, by omega⟩ hcompV)
        rw [hlam] at hmemV
        have hlam0 : lam = 0 := by
          by_contra hne
          have : H s = lam⁻¹ • (lam • H s) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
          exact hH_not s (this ▸ V_core.subalgebra.smul_mem hmemV lam⁻¹)
        rw [hlam, hlam0, zero_smul]
    have hsum0 : ∑ u ∈ S', c u • G u = 0 := by
      have hdecomp : ∑ u ∈ S', c u • G u =
          ∑ m ∈ Finset.range (d + 1), quotHomogComp U m (∑ u ∈ S', c u • G u) := by
        have hsingle : ∀ u ∈ S', c u • G u =
            ∑ m ∈ Finset.range (d + 1), quotHomogComp U m (c u • G u) := by
          intro u _
          rcases irred_deg_of_dvd_term C (symmDiffSet_subset_irredSet C i j (hGD u)) with
            ⟨du, _, hdud, huhom⟩
          rw [Finset.sum_eq_single du]
          · rw [quotHomogComp_of_isQuotForm U (isQuotForm_smul _ huhom)]; simp
          · intro m _ hne
            rw [quotHomogComp_of_isQuotForm U (isQuotForm_smul _ huhom)]
            simp [Ne.symm hne]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        calc ∑ u ∈ S', c u • G u
            = ∑ u ∈ S', ∑ m ∈ Finset.range (d + 1), quotHomogComp U m (c u • G u) :=
              Finset.sum_congr rfl hsingle
          _ = ∑ m ∈ Finset.range (d + 1), ∑ u ∈ S', quotHomogComp U m (c u • G u) :=
              Finset.sum_comm
          _ = ∑ m ∈ Finset.range (d + 1), quotHomogComp U m (∑ u ∈ S', c u • G u) := by
              refine Finset.sum_congr rfl fun m _ => (map_sum _ _ _).symm
      rw [hdecomp]
      exact Finset.sum_eq_zero fun m hm => hcomp0 m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
    exact (linearIndependent_iff'.mp hGli) S' c hsum0 r hr
  have hG_irr : ∀ r : Fin a, Irreducible (Φ_s (G r)) := by
    intro r
    have hne0 : Φ_s (G r) ≠ 0 := hHs_ndvd _ (hGD r)
    rcases irred_deg_of_dvd_term C (symmDiffSet_subset_irredSet C i j (hGD r)) with
      ⟨dG, hdG1, hdGd, hGhom⟩
    have hnu : ¬ IsUnit (Φ_s (G r)) := by
      intro hu
      rcases (isUnit_quotRing_iff U_s _).mp hu with ⟨c, _, hc⟩
      have h0 : IsQuotForm U_s 0 (Φ_s (G r)) := (isQuotForm_zero_iff U_s _).mpr ⟨c, hc⟩
      exact hne0 (isQuotForm_eq_zero_of_ne U_s (by omega : 0 ≠ dG) h0
        (adjoinFormMap_isQuotForm U H_lift hH_hom hGhom))
    refine ⟨hnu, fun A' B' hAB => ?_⟩
    rcases isQuotForm_of_dvd U_s (adjoinFormMap_isQuotForm U H_lift hH_hom hGhom)
        hne0 ⟨B', hAB⟩ with ⟨dA, _, hA'hom⟩
    rcases isQuotForm_of_dvd U_s (adjoinFormMap_isQuotForm U H_lift hH_hom hGhom)
        hne0 ⟨A', by rw [mul_comm]; exact hAB⟩ with ⟨dB, _, hB'hom⟩
    have hdAB : dA + dB = dG := by
      by_contra hne
      have hmul : IsQuotForm U_s (dA + dB) (Φ_s (G r)) := by
        rw [hAB]; exact isQuotForm_mul hA'hom hB'hom
      exact hne0 (isQuotForm_eq_zero_of_ne U_s hne hmul
        (adjoinFormMap_isQuotForm U H_lift hH_hom hGhom))
    by_cases hdA0 : dA = 0
    · left; subst dA
      rcases (isQuotForm_zero_iff U_s A').mp hA'hom with ⟨c, rfl⟩
      have hc : c ≠ 0 := by intro h; subst h; simp at hAB; exact hne0 hAB
      exact (isUnit_quotRing_iff U_s _).mpr ⟨c, hc, rfl⟩
    · by_cases hdB0 : dB = 0
      · right; subst dB
        rcases (isQuotForm_zero_iff U_s B').mp hB'hom with ⟨c, rfl⟩
        have hc : c ≠ 0 := by intro h; subst h; simp at hAB; exact hne0 hAB
        exact (isUnit_quotRing_iff U_s _).mpr ⟨c, hc, rfl⟩
      · exfalso
        rcases hA'hom with ⟨Al, hAl, hAl_eq⟩
        rcases hB'hom with ⟨Bl, hBl, hBl_eq⟩
        let A := U.quotMap Al
        let B := U.quotMap Bl
        have hdiff0 : Φ_s (G r - A * B) = 0 := by
          rw [map_sub, map_mul, adjoinFormMap_quotMap, adjoinFormMap_quotMap, hAl_eq, hBl_eq,
            ← hAB, sub_self]
        have hdiff_hom : IsQuotForm U dG (G r - A * B) :=
          isQuotForm_sub hGhom (hdAB ▸ isQuotForm_mul ⟨Al, hAl, rfl⟩ ⟨Bl, hBl, rfl⟩)
        have hnot_eq : G r ≠ A * B := by
          intro heq
          rcases (hGD r).1.isUnit_or_isUnit heq with hAu | hBu
          · rcases (isUnit_quotRing_iff U A).mp hAu with ⟨c, _, hc⟩
            have hA0 : A = 0 := isQuotForm_eq_zero_of_ne U (by omega : dA ≠ 0)
              ⟨Al, hAl, rfl⟩ ((isQuotForm_zero_iff U A).mpr ⟨c, hc⟩)
            rw [hA0, zero_mul] at heq; exact (hGD r).1.ne_zero heq
          · rcases (isUnit_quotRing_iff U B).mp hBu with ⟨c, _, hc⟩
            have hB0 : B = 0 := isQuotForm_eq_zero_of_ne U (by omega : dB ≠ 0)
              ⟨Bl, hBl, rfl⟩ ((isQuotForm_zero_iff U B).mpr ⟨c, hc⟩)
            rw [hB0, mul_zero] at heq; exact (hGD r).1.ne_zero heq
        by_cases hlt : dG < d
        · exact hnot_eq (sub_eq_zero.mp (adjoinFormMap_eq_zero_of_lt hd hde hlt U
            H_lift hH_hom hdiff_hom hdiff0))
        · have hdGeq : dG = d := by omega
          rw [hdGeq] at hGhom hdiff_hom
          rcases adjoinFormMap_eq_zero_of_eq hd hde U H_lift hH_hom hdiff_hom hdiff0 with ⟨α, hα⟩
          rw [hH_eq] at hα
          have hα0 : α ≠ 0 := by
            intro h; subst h; rw [zero_smul] at hα; exact hnot_eq (sub_eq_zero.mp hα)
          let w : Fin b → K := fun u => if u = s then 1 else 0
          have hw_ne : w ≠ 0 := by intro h; have := congrFun h s; simp [w] at this
          have hw_sum : ∑ u : Fin b, w u • H u = H s := by simp [w]
          have hps2 : PsDistLt d 2 (∑ u : Fin b, w u • H u) V_core := by
            rw [hw_sum]
            refine ⟨by omega, α⁻¹ • G r,
              V_core.subalgebra.smul_mem (Algebra.subset_adjoin (hGmem r)) _,
              isQuotForm_smul _ hGhom, Or.inr ?_⟩
            have heq : H s - α⁻¹ • G r = (-α⁻¹ • A) * B := by
              have h1 := congrArg (fun x => α⁻¹ • x) hα.symm
              simp only [smul_smul, inv_mul_cancel₀ hα0, one_smul, smul_sub] at h1
              rw [h1, smul_mul_assoc, neg_smul]; abel
            rw [heq]
            exact hasQuotCollapse_one_of_mul (by omega) (by omega)
              (isQuotForm_smul _ ⟨Al, hAl, rfl⟩)
          exact hH_far w hw_ne (psDistLt_mono_s hM2 hps2)
  have hG_avoid : ∀ r : Fin a, ∀ F ∈ symmDiffSet (C.term i) (C.term j),
      ¬ Associated F (G r) → ¬ (Φ_s (G r) ∣ Φ_s F) := by
    intro r F hF hna hdvd
    have hFne : Φ_s F ≠ 0 := hHs_ndvd F hF
    rcases irred_deg_of_dvd_term C (symmDiffSet_subset_irredSet C i j (hGD r)) with
      ⟨dG, hdG1, hdGd, hGhom⟩
    rcases irred_deg_of_dvd_term C (symmDiffSet_subset_irredSet C i j hF) with
      ⟨dF, hdF1, hdFd, hFhom⟩
    rcases hdvd with ⟨P', hP'⟩
    rcases isQuotForm_of_dvd U_s (adjoinFormMap_isQuotForm U H_lift hH_hom hFhom)
        hFne ⟨Φ_s (G r), by rw [mul_comm]; exact hP'⟩ with ⟨dP, _, hP'hom⟩
    have hdGP : dG + dP = dF := by
      by_contra hne
      have hmul : IsQuotForm U_s (dG + dP) (Φ_s F) := by
        rw [hP']
        exact isQuotForm_mul (adjoinFormMap_isQuotForm U H_lift hH_hom hGhom) hP'hom
      exact hFne (isQuotForm_eq_zero_of_ne U_s hne hmul
        (adjoinFormMap_isQuotForm U H_lift hH_hom hFhom))
    rcases hP'hom with ⟨Pl, hPl, hPl_eq⟩
    let P := U.quotMap Pl
    have hdiff0 : Φ_s (F - G r * P) = 0 := by
      rw [map_sub, map_mul, adjoinFormMap_quotMap, hPl_eq, ← hP', sub_self]
    have hdiff_hom : IsQuotForm U dF (F - G r * P) :=
      isQuotForm_sub hFhom (hdGP ▸ isQuotForm_mul hGhom ⟨Pl, hPl, rfl⟩)
    have hnot_eq : F ≠ G r * P := by
      intro heq
      rcases hF.1.isUnit_or_isUnit heq with hGu | hPu
      · exact (hGD r).1.not_isUnit hGu
      · exact hna (associated_of_dvd_dvd ⟨P, heq⟩
          (by
            rcases hPu with ⟨u, hu⟩
            refine ⟨(u⁻¹ : U.quotRingˣ), ?_⟩
            rw [heq, mul_assoc, ← hu, Units.mul_inv, mul_one])).symm
    by_cases hFlt : dF < d
    · exact hnot_eq (sub_eq_zero.mp (adjoinFormMap_eq_zero_of_lt hd hde hFlt U
        H_lift hH_hom hdiff_hom hdiff0))
    · have hdFeq : dF = d := by omega
      rw [hdFeq] at hFhom hdiff_hom
      rcases adjoinFormMap_eq_zero_of_eq hd hde U H_lift hH_hom hdiff_hom hdiff0 with ⟨α, hα⟩
      rw [hH_eq] at hα
      have hα0 : α ≠ 0 := by
        intro h; subst h; rw [zero_smul] at hα; exact hnot_eq (sub_eq_zero.mp hα)
      by_cases hGlt : dG < d
      · have hGnotd : ¬ IsQuotForm U d (G r) := fun h =>
          (hGD r).1.ne_zero (isQuotForm_eq_zero_of_ne U (by omega : dG ≠ d) hGhom h)
        have hFmemV : F ∈ V_core.subalgebra := hGprio ⟨r, hGnotd⟩ F hF hFhom
        let w : Fin b → K := fun u => if u = s then 1 else 0
        have hw_ne : w ≠ 0 := by intro h; have := congrFun h s; simp [w] at this
        have hw_sum : ∑ u : Fin b, w u • H u = H s := by simp [w]
        have hps2 : PsDistLt d 2 (∑ u : Fin b, w u • H u) V_core := by
          rw [hw_sum]
          refine ⟨by omega, α⁻¹ • F, V_core.subalgebra.smul_mem hFmemV _,
            isQuotForm_smul _ hFhom, Or.inr ?_⟩
          have heq : H s - α⁻¹ • F = (-α⁻¹ • G r) * P := by
            have h1 := congrArg (fun x => α⁻¹ • x) hα.symm
            simp only [smul_smul, inv_mul_cancel₀ hα0, one_smul, smul_sub] at h1
            rw [h1, smul_mul_assoc, neg_smul]; abel
          rw [heq]
          exact hasQuotCollapse_one_of_mul hdG1 hGlt (isQuotForm_smul _ hGhom)
        exact hH_far w hw_ne (psDistLt_mono_s hM2 hps2)
      · have hdP0 : dP = 0 := by omega
        subst dP
        rcases (isQuotForm_zero_iff U P).mp ⟨Pl, hPl, rfl⟩ with ⟨c, hc⟩
        have hc0 : c ≠ 0 := by
          intro h; subst h; rw [map_zero] at hc
          rw [← hc, mul_zero, sub_zero] at hα
          have : Φ_s F = 0 := by
            rw [hα, map_smul, (adjoinFormMap_eq_zero_iff hd hde U H_lift hH_hom _).mpr
              (by rw [hH_eq]), smul_zero]
          exact hFne this
        have hFeq : F = c • G r + α • H s := by
          have h1 : F - c • G r = α • H s := by
            rw [← hα, ← hc, mul_comm, ← Algebra.smul_def]
          exact (eq_add_of_sub_eq h1).trans (add_comm _ _)
        exact hNotColl ⟨r, F, c, α, hF, hc0, hα0, hFeq⟩
  have hG_in_sd : ∀ r : Fin a,
      Φ_s (G r) ∈ symmDiffSet (Φ_s (C.term i)) (Φ_s (C.term j)) :=
    fun r => multiplicity_transfer (Q := 0) Φ_s (term_ne_zero C i) (term_ne_zero C j)
      hΦi hΦj (hGD r) (hG_irr r) dvd_rfl (hG_avoid r)
  have hcard_le : Fintype.card (Fin a) ≤
      Module.finrank K (Submodule.span K (symmDiffSet (Φ_s (C.term i)) (Φ_s (C.term j)))) := by
    let v : Fin a → Submodule.span K (symmDiffSet (Φ_s (C.term i)) (Φ_s (C.term j))) :=
      fun r => ⟨Φ_s (G r), Submodule.subset_span (hG_in_sd r)⟩
    have hv_li : LinearIndependent K v :=
      LinearIndependent.of_comp
        (Submodule.span K (symmDiffSet (Φ_s (C.term i)) (Φ_s (C.term j)))).subtype hG_li
    exact hv_li.fintype_card_le_finrank
  simpa using hcard_le

/-- Step 3, Sub-case 2 (Core-collapsing): if at least `a` other elements `t ∈ S_other` (`t ≠ s`)
are core-collapsing for `(i, j)`, then their witnesses `F_t` map under `Φ_s` to `≥ a` linearly
independent elements of `symmDiffSet (Φ_s T_i) (Φ_s T_j)`. -/
private lemma core_collapsing_pair_bound {K : Type} [Field K] {N e k d a b : ℕ}
    (hd : 1 ≤ d) (hde : d ≤ e)
    {U : GradedSubspace K N e} [IsDomain U.quotRing] [UniqueFactorizationMonoid U.quotRing]
    {μStar : StrengthFn e} (hμStar : IsAscending μStar)
    (hU : U.IsStrong (strengthTrans μStar (degBasisVec e d)))
    (C : QuotCircuit U k d)
    (V_core : QuotGradedSubspace U)
    (H : Fin b → U.quotRing)
    (hH_hom_q : ∀ u, IsQuotForm U d (H u))
    (hH_ne0 : ∀ u, H u ≠ 0)
    (hH_ind : ∀ c : Fin b → K, (∑ u, c u • H u) ∈ V_core.subalgebra → c = 0)
    (hH_far : ∀ c : Fin b → K, c ≠ 0 →
      ¬ PsDistLt d (μStar (vecAdd U.dimSeq (degBasisVec e d)) ⟨d - 1, by omega⟩ + 2)
        (∑ u, c u • H u) V_core)
    (hW3 : ∀ Q ∈ C.irredSet, IsQuotForm U d Q → Q ∉ V_core.subalgebra →
      IsStrongDegD U μStar d Q →
      ∀ c : Fin b → K, Q - ∑ u, c u • H u ∈ V_core.subalgebra →
      ∃ r : Fin b, ∀ u : Fin b, u ≠ r → c u = 0)
    (s : Fin b) (H_lift : MvPolynomial (Fin N) K) (hH_hom : H_lift.IsHomogeneous d)
    (hH_eq : U.quotMap H_lift = H s)
    [IsDomain (U.adjoinForm H_lift hH_hom).quotRing]
    [UniqueFactorizationMonoid (U.adjoinForm H_lift hH_hom).quotRing]
    (i j : Fin k) (G : Fin a → U.quotRing)
    (hGD : ∀ r, G r ∈ symmDiffSet (C.term i) (C.term j))
    (hGmem : ∀ r, G r ∈ V_core.toSubmodule)
    (hΦi : U.adjoinFormMap H_lift hH_hom (C.term i) ≠ 0)
    (hΦj : U.adjoinFormMap H_lift hH_hom (C.term j) ≠ 0)
    (S_other : Finset (Fin b)) (hS_card : a ≤ S_other.card)
    (hS_ne : ∀ t ∈ S_other, t ≠ s)
    (hS_witness : ∀ t ∈ S_other, ∃ (r : Fin a) (F : U.quotRing) (α₁ α₂ : K),
      F ∈ symmDiffSet (C.term i) (C.term j) ∧ α₁ ≠ 0 ∧ α₂ ≠ 0 ∧
      F = α₁ • G r + α₂ • H t) :
    a ≤ Module.finrank K (Submodule.span K
      (symmDiffSet (U.adjoinFormMap H_lift hH_hom (C.term i))
        (U.adjoinFormMap H_lift hH_hom (C.term j)))) := by
  classical
  set M := μStar (vecAdd U.dimSeq (degBasisVec e d)) ⟨d - 1, by omega⟩ + 2
  let U_s := U.adjoinForm H_lift hH_hom
  let Φ_s := U.adjoinFormMap H_lift hH_hom
  have hfd_sd : FiniteDimensional K
      (Submodule.span K (symmDiffSet (Φ_s (C.term i)) (Φ_s (C.term j)))) :=
    finiteDimensional_span_symmDiff U_s hΦi hΦj
  have hHs_ndvd : ∀ F ∈ symmDiffSet (C.term i) (C.term j), Φ_s F ≠ 0 := by
    intro F hF hF0
    rw [adjoinFormMap_eq_zero_iff hd hde, hH_eq] at hF0
    rcases hF with ⟨_, n, hne⟩
    have hn : 1 ≤ n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      rw [hn0] at hne
      exact hne (by simp)
    by_cases h1 : F ^ n ∣ C.term i
    · exact hΦi ((adjoinFormMap_eq_zero_iff hd hde U H_lift hH_hom _).mpr
        (by rw [hH_eq]; exact dvd_trans hF0 (dvd_trans (dvd_pow_self F (by omega)) h1)))
    · have h2 : F ^ n ∣ C.term j := by
        by_contra h2; exact hne ⟨fun h => absurd h h1, fun h => absurd h h2⟩
      exact hΦj ((adjoinFormMap_eq_zero_iff hd hde U H_lift hH_hom _).mpr
        (by rw [hH_eq]; exact dvd_trans hF0 (dvd_trans (dvd_pow_self F (by omega)) h2)))
  have hex_F : ∀ t : S_other, ∃ (r : Fin a) (F : U.quotRing) (α₁ α₂ : K),
      F ∈ symmDiffSet (C.term i) (C.term j) ∧ α₁ ≠ 0 ∧ α₂ ≠ 0 ∧
      F = α₁ • G r + α₂ • H t.1 := fun t => hS_witness t.1 t.2
  choose r_t F_t α₁_t α₂_t hFt_mem hα₁ hα₂ hFt_eq using hex_F
  have hFt_hom : ∀ t : S_other, IsQuotForm U d (F_t t) := by
    intro t
    rcases irred_deg_of_dvd_term C (symmDiffSet_subset_irredSet C i j (hFt_mem t)) with
      ⟨dF, _, _, hFhom⟩
    rcases irred_deg_of_dvd_term C (symmDiffSet_subset_irredSet C i j (hGD (r_t t))) with
      ⟨dG, _, _, hGhom⟩
    have hdG_eq : dG = d := by
      by_contra hne
      have hcomp := congrArg (quotHomogComp U dG) (hFt_eq t)
      rw [map_add, map_smul, map_smul,
        quotHomogComp_of_isQuotForm U hFhom,
        quotHomogComp_of_isQuotForm U hGhom,
        quotHomogComp_of_isQuotForm U (hH_hom_q t.1)] at hcomp
      simp only [↓reduceIte, Ne.symm hne, smul_zero, add_zero] at hcomp
      have hF_dG : dF = dG := by
        by_contra hFG
        simp only [hFG, ↓reduceIte] at hcomp
        rcases smul_eq_zero.mp hcomp.symm with h0 | h0
        · exact hα₁ t h0
        · exact (hGD (r_t t)).1.ne_zero h0
      have hcomp2 := congrArg (quotHomogComp U d) (hFt_eq t)
      rw [map_add, map_smul, map_smul,
        quotHomogComp_of_isQuotForm U hFhom,
        quotHomogComp_of_isQuotForm U hGhom,
        quotHomogComp_of_isQuotForm U (hH_hom_q t.1)] at hcomp2
      have hFd : ¬ dF = d := by omega
      simp only [hFd, hne, ↓reduceIte, smul_zero, zero_add] at hcomp2
      rcases smul_eq_zero.mp hcomp2.symm with h0 | h0
      · exact hα₂ t h0
      · exact hH_ne0 t.1 h0
    subst dG
    have : IsQuotForm U d (α₁_t t • G (r_t t) + α₂_t t • H t.1) :=
      isQuotForm_add (isQuotForm_smul _ hGhom) (isQuotForm_smul _ (hH_hom_q t.1))
    rwa [← hFt_eq t] at this
  have hFt_li : LinearIndependent K (fun t : S_other => Φ_s (F_t t)) := by
    rw [linearIndependent_iff']
    intro S' c hsum t htS'
    have h0 : Φ_s (∑ u ∈ S', c u • F_t u) = 0 := by
      simpa [map_sum, map_smul] using hsum
    have hhom_sum : IsQuotForm U d (∑ u ∈ S', c u • F_t u) :=
      isQuotForm_sum S' _ (fun u _ => isQuotForm_smul _ (hFt_hom u))
    rcases adjoinFormMap_eq_zero_of_eq hd hde U H_lift hH_hom hhom_sum h0 with ⟨lam, hlam⟩
    rw [hH_eq] at hlam
    let w : Fin b → K := fun u =>
      if hu : u ∈ S_other then
        if (⟨u, hu⟩ : S_other) ∈ S' then c ⟨u, hu⟩ * α₂_t ⟨u, hu⟩ else 0
      else if u = s then -lam else 0
    have hw_mem : ∑ u : Fin b, w u • H u ∈ V_core.subalgebra := by
      have hsplit : ∑ u : Fin b, w u • H u =
          (∑ u ∈ S', (c u * α₂_t u) • H u.1) - lam • H s := by
        have h1 : ∑ u : Fin b, w u • H u =
            (∑ u ∈ S_other, w u • H u) + (∑ u ∈ Finset.univ \ S_other, w u • H u) := by
          rw [← Finset.sum_sdiff (Finset.subset_univ S_other), add_comm]
        rw [h1]
        have hs_not_in : s ∉ S_other := fun hs => hS_ne s hs rfl
        have hpart2 : ∑ u ∈ Finset.univ \ S_other, w u • H u = -(lam • H s) := by
          rw [Finset.sum_eq_single s]
          · simp [w, hs_not_in]
          · intro u hu hus
            have hu_not : u ∉ S_other := (Finset.mem_sdiff.mp hu).2
            simp [w, hu_not, hus]
          · intro hs_abs
            exact absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs_not_in⟩) hs_abs
        have hpart1 : ∑ u ∈ S_other, w u • H u = ∑ u ∈ S', (c u * α₂_t u) • H u.1 := by
          rw [← Finset.sum_attach S_other]
          have : ∑ x ∈ S_other.attach, w x.1 • H x.1 =
              ∑ x ∈ S_other.attach, (if x ∈ S' then (c x * α₂_t x) • H x.1 else 0) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp only [w, x.2, ↓reduceDIte]
            split_ifs <;> simp
          rw [this, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext x; simp
        rw [hpart1, hpart2, sub_eq_add_neg]
      rw [hsplit]
      have hsub_eq : (∑ u ∈ S', (c u * α₂_t u) • H u.1) - lam • H s =
          - ∑ u ∈ S', (c u * α₁_t u) • G (r_t u) := by
        have hsum_eq : ∑ u ∈ S', c u • F_t u =
            (∑ u ∈ S', (c u * α₁_t u) • G (r_t u)) +
            (∑ u ∈ S', (c u * α₂_t u) • H u.1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [hFt_eq u, smul_add, smul_smul, smul_smul]
        rw [hsum_eq] at hlam
        exact eq_neg_of_add_eq_zero_left (by rw [← hlam]; ring)
      rw [hsub_eq]
      refine V_core.subalgebra.neg_mem (V_core.subalgebra.sum_mem fun u _ => ?_)
      exact V_core.subalgebra.smul_mem (Algebra.subset_adjoin (hGmem (r_t u))) _
    have hw0 := congrFun (hH_ind w hw_mem) t.1
    simp only [w, t.2, ↓reduceDIte, htS', ↓reduceIte] at hw0
    exact (mul_eq_zero.mp hw0).resolve_right (hα₂ t)
  have hFt_irr : ∀ t : S_other, Irreducible (Φ_s (F_t t)) := by
    intro t
    have hne0 : Φ_s (F_t t) ≠ 0 := hHs_ndvd _ (hFt_mem t)
    have hnu : ¬ IsUnit (Φ_s (F_t t)) := by
      intro hu
      rcases (isUnit_quotRing_iff U_s _).mp hu with ⟨c, _, hc⟩
      have h0 : IsQuotForm U_s 0 (Φ_s (F_t t)) := (isQuotForm_zero_iff U_s _).mpr ⟨c, hc⟩
      exact hne0 (isQuotForm_eq_zero_of_ne U_s (by omega : 0 ≠ d) h0
        (adjoinFormMap_isQuotForm U H_lift hH_hom (hFt_hom t)))
    refine ⟨hnu, fun A' B' hAB => ?_⟩
    rcases isQuotForm_of_dvd U_s (adjoinFormMap_isQuotForm U H_lift hH_hom (hFt_hom t))
        hne0 ⟨B', hAB⟩ with ⟨dA, _, hA'hom⟩
    rcases isQuotForm_of_dvd U_s (adjoinFormMap_isQuotForm U H_lift hH_hom (hFt_hom t))
        hne0 ⟨A', by rw [mul_comm]; exact hAB⟩ with ⟨dB, _, hB'hom⟩
    have hdAB : dA + dB = d := by
      by_contra hne
      have hmul : IsQuotForm U_s (dA + dB) (Φ_s (F_t t)) := by
        rw [hAB]; exact isQuotForm_mul hA'hom hB'hom
      exact hne0 (isQuotForm_eq_zero_of_ne U_s hne hmul
        (adjoinFormMap_isQuotForm U H_lift hH_hom (hFt_hom t)))
    by_cases hdA0 : dA = 0
    · left; subst dA
      rcases (isQuotForm_zero_iff U_s A').mp hA'hom with ⟨c, rfl⟩
      have hc : c ≠ 0 := by intro h; subst h; simp at hAB; exact hne0 hAB
      exact (isUnit_quotRing_iff U_s _).mpr ⟨c, hc, rfl⟩
    · by_cases hdB0 : dB = 0
      · right; subst dB
        rcases (isQuotForm_zero_iff U_s B').mp hB'hom with ⟨c, rfl⟩
        have hc : c ≠ 0 := by intro h; subst h; simp at hAB; exact hne0 hAB
        exact (isUnit_quotRing_iff U_s _).mpr ⟨c, hc, rfl⟩
      · exfalso
        rcases hA'hom with ⟨Al, hAl, hAl_eq⟩
        rcases hB'hom with ⟨Bl, hBl, hBl_eq⟩
        let A := U.quotMap Al
        let B := U.quotMap Bl
        have hdiff0 : Φ_s (F_t t - A * B) = 0 := by
          rw [map_sub, map_mul, adjoinFormMap_quotMap, adjoinFormMap_quotMap, hAl_eq, hBl_eq,
            ← hAB, sub_self]
        have hdiff_hom : IsQuotForm U d (F_t t - A * B) :=
          isQuotForm_sub (hFt_hom t) (hdAB ▸ isQuotForm_mul ⟨Al, hAl, rfl⟩ ⟨Bl, hBl, rfl⟩)
        rcases adjoinFormMap_eq_zero_of_eq hd hde U H_lift hH_hom hdiff_hom hdiff0 with ⟨β, hβ⟩
        rw [hH_eq] at hβ
        let w : Fin b → K := fun u =>
          if u = t.1 then α₂_t t else if u = s then -β else 0
        have hts : t.1 ≠ s := hS_ne t.1 t.2
        have hw_ne : w ≠ 0 := by
          intro hw0
          have := congrFun hw0 t.1
          simp only [w, ↓reduceIte] at this
          exact hα₂ t this
        have hw_sum : ∑ u : Fin b, w u • H u = α₂_t t • H t.1 - β • H s := by
          have h1 : ∑ u : Fin b, w u • H u = w t.1 • H t.1 + w s • H s := by
            rw [← Finset.sum_subset (s₁ := {t.1, s}) (Finset.subset_univ _)]
            · rw [Finset.sum_pair hts]
            · intro u _ hu
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
              simp [w, hu.1, hu.2]
          rw [h1]
          simp [w, Ne.symm hts, sub_eq_add_neg]
        have hcol : HasQuotCollapse U d 1 (A * B) :=
          hasQuotCollapse_one_of_mul (by omega) (by omega) ⟨Al, hAl, rfl⟩
        have hG_hom : IsQuotForm U d (G (r_t t)) := by
          have : G (r_t t) = (α₁_t t)⁻¹ • (F_t t - α₂_t t • H t.1) := by
            rw [hFt_eq t, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ (hα₁ t), one_smul]
          rw [this]
          exact isQuotForm_smul _ (isQuotForm_sub (hFt_hom t) (isQuotForm_smul _ (hH_hom_q t.1)))
        have hps2 : PsDistLt d 2 (∑ u : Fin b, w u • H u) V_core := by
          refine ⟨by omega, (-α₁_t t) • G (r_t t),
            V_core.subalgebra.smul_mem (Algebra.subset_adjoin (hGmem (r_t t))) _,
            isQuotForm_smul _ hG_hom, Or.inr ?_⟩
          have heq : ∑ u : Fin b, w u • H u - (-α₁_t t) • G (r_t t) = A * B := by
            rw [hw_sum]
            have h1 : F_t t - β • H s = A * B := by rw [← hβ]; ring
            rw [hFt_eq t] at h1
            rw [← h1, neg_smul]; abel
          rw [heq]
          exact hcol
        exact hH_far w hw_ne (psDistLt_mono_s (by omega) hps2)
  have hFt_avoid : ∀ t : S_other, ∀ Q ∈ symmDiffSet (C.term i) (C.term j),
      ¬ Associated Q (F_t t) → ¬ (Φ_s (F_t t) ∣ Φ_s Q) := by
    intro t Q hQ hna hdvd
    have hQne : Φ_s Q ≠ 0 := hHs_ndvd Q hQ
    rcases irred_deg_of_dvd_term C (symmDiffSet_subset_irredSet C i j hQ) with
      ⟨dQ, _, hdQd, hQhom⟩
    rcases hdvd with ⟨P', hP'⟩
    rcases isQuotForm_of_dvd U_s (adjoinFormMap_isQuotForm U H_lift hH_hom hQhom)
        hQne ⟨Φ_s (F_t t), by rw [mul_comm]; exact hP'⟩ with ⟨dP, _, hP'hom⟩
    have hdQP : d + dP = dQ := by
      by_contra hne
      have hmul : IsQuotForm U_s (d + dP) (Φ_s Q) := by
        rw [hP']
        exact isQuotForm_mul (adjoinFormMap_isQuotForm U H_lift hH_hom (hFt_hom t)) hP'hom
      exact hQne (isQuotForm_eq_zero_of_ne U_s hne hmul
        (adjoinFormMap_isQuotForm U H_lift hH_hom hQhom))
    have hdP0 : dP = 0 := by omega
    have hdQd' : dQ = d := by omega
    subst dP; subst dQ
    rcases (isQuotForm_zero_iff U_s P').mp hP'hom with ⟨c', hc'⟩
    have hdiff0 : Φ_s (Q - c' • F_t t) = 0 := by
      rw [map_sub, map_smul, hP', ← hc', mul_comm, ← Algebra.smul_def, sub_self]
    rcases adjoinFormMap_eq_zero_of_eq hd hde U H_lift hH_hom
        (isQuotForm_sub hQhom (isQuotForm_smul _ (hFt_hom t))) hdiff0 with ⟨γ, hγ⟩
    rw [hH_eq] at hγ
    have hc'0 : c' ≠ 0 := by
      intro h; subst h; rw [zero_smul, sub_zero] at hγ
      have : Φ_s Q = 0 := by
        rw [hγ, map_smul, (adjoinFormMap_eq_zero_iff hd hde U H_lift hH_hom _).mpr
          (by rw [hH_eq]), smul_zero]
      exact hQne this
    have hγ0 : γ ≠ 0 := by
      intro h; subst h; rw [zero_smul, sub_eq_zero] at hγ
      exact hna ((associated_quotRing_iff U).mpr ⟨c', hc'0, hγ⟩).symm
    have hts : t.1 ≠ s := hS_ne t.1 t.2
    let w : Fin b → K := fun u =>
      if u = t.1 then c' * α₂_t t else if u = s then γ else 0
    have hw_sum : ∑ u : Fin b, w u • H u = (c' * α₂_t t) • H t.1 + γ • H s := by
      have h1 : ∑ u : Fin b, w u • H u = w t.1 • H t.1 + w s • H s := by
        rw [← Finset.sum_subset (s₁ := {t.1, s}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hts]
        · intro u _ hu
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
          simp [w, hu.1, hu.2]
      rw [h1]; simp [w, Ne.symm hts]
    have hw_ne : w ≠ 0 := by
      intro hw0
      have := congrFun hw0 s
      simp only [w, Ne.symm hts, ↓reduceIte] at this
      exact hγ0 this
    have hQ_sub : Q - ∑ u : Fin b, w u • H u ∈ V_core.subalgebra := by
      have heq : Q - ∑ u : Fin b, w u • H u = (c' * α₁_t t) • G (r_t t) := by
        rw [hw_sum]
        have h1 : Q = c' • F_t t + γ • H s := (eq_add_of_sub_eq hγ).trans (add_comm _ _)
        rw [h1, hFt_eq t, smul_add, smul_smul, smul_smul]
        ring
      rw [heq]
      exact V_core.subalgebra.smul_mem (Algebra.subset_adjoin (hGmem (r_t t))) _
    by_cases hQmem : Q ∈ V_core.subalgebra
    · have : ∑ u : Fin b, w u • H u ∈ V_core.subalgebra := by
        have heq : ∑ u : Fin b, w u • H u = Q - (Q - ∑ u : Fin b, w u • H u) := by ring
        rw [heq]; exact V_core.subalgebra.sub_mem hQmem hQ_sub
      exact hw_ne (hH_ind w this)
    · by_cases hQstr : IsStrongDegD U μStar d Q
      · rcases hW3 Q (symmDiffSet_subset_irredSet C i j hQ) hQhom hQmem hQstr w hQ_sub with
          ⟨r0, hr0⟩
        by_cases hrt : t.1 = r0
        · subst r0
          have := hr0 s (Ne.symm hts)
          simp only [w, Ne.symm hts, ↓reduceIte] at this
          exact hγ0 this
        · have := hr0 t.1 hrt
          simp only [w, ↓reduceIte] at this
          exact mul_ne_zero hc'0 (hα₂ t) this
      · have hpsQ := psDistLt_of_not_isStrongDegD hd hde hμStar hU V_core hQhom hQstr
        have hw_hom : IsQuotForm U d (∑ u : Fin b, w u • H u) :=
          isQuotForm_sum Finset.univ _ fun u _ => isQuotForm_smul _ (hH_hom_q u)
        have hpsW : PsDistLt d M (∑ u : Fin b, w u • H u) V_core := by
          have hsub' : (∑ u : Fin b, w u • H u) - (1 : K) • Q ∈ V_core.subalgebra := by
            rw [one_smul]
            have : (∑ u : Fin b, w u • H u) - Q = -(Q - ∑ u : Fin b, w u • H u) := by ring
            rw [this]; exact V_core.subalgebra.neg_mem hQ_sub
          exact psDistLt_of_sub_smul_mem hsub' hw_hom hQhom hpsQ
        exact hH_far w hw_ne hpsW
  have hFt_in_sd : ∀ t : S_other,
      Φ_s (F_t t) ∈ symmDiffSet (Φ_s (C.term i)) (Φ_s (C.term j)) :=
    fun t => multiplicity_transfer (Q := 0) Φ_s (term_ne_zero C i) (term_ne_zero C j)
      hΦi hΦj (hFt_mem t) (hFt_irr t) dvd_rfl (hFt_avoid t)
  have hcard_le : Fintype.card S_other ≤
      Module.finrank K (Submodule.span K (symmDiffSet (Φ_s (C.term i)) (Φ_s (C.term j)))) := by
    let v : S_other → Submodule.span K (symmDiffSet (Φ_s (C.term i)) (Φ_s (C.term j))) :=
      fun t => ⟨Φ_s (F_t t), Submodule.subset_span (hFt_in_sd t)⟩
    have hv_li : LinearIndependent K v :=
      LinearIndependent.of_comp
        (Submodule.span K (symmDiffSet (Φ_s (C.term i)) (Φ_s (C.term j)))).subtype hFt_li
    exact hv_li.fintype_card_le_finrank
  exact le_trans hS_card (by simpa [Fintype.card_coe] using hcard_le)

/-! ## 5. Theorem 4.1: Priority-Core and Far-Isolated Dichotomy -/

/-- **Theorem 4.1 (Priority-Core and Far-Isolated Dichotomy)**: Over a sufficiently strong `U`,
every simple minimal `Σ^k Π Σ Π^d` identity satisfies one of Outcomes (1), (2), or (3). -/
theorem priority_core_dichotomy {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e k d a : ℕ} (hN : 1 ≤ N) (hk : 3 ≤ k) (hd : 1 ≤ d) (hde : d ≤ e) (ha : 1 ≤ a)
    (hOS24 : OS24Theorem) {B μStar : StrengthFn e}
    (hB : IsAHSufficient e B) (hμStar : IsAscending μStar) (hBμ : strengthLe B μStar)
    {U : GradedSubspace K N e}
    (hU : U.IsStrong (strengthTrans μStar (degBasisVec e d)))
    (C : QuotCircuit U k d) (hSimple : C.IsSimple) (hMin : C.IsMinimal) (hEval : C.eval = 0) :
    let b := k ^ 2 * (a + 1)
    let M := μStar (vecAdd U.dimSeq (degBasisVec e d)) ⟨d - 1, by omega⟩ + 2
    let sStar := 3 ^ b * M
    let g := k.choose 2 * a + coverSize b
    -- Outcome (1): bounded pairwise symmetric difference
    (∃ i j : Fin k, i ≠ j ∧
      FiniteDimensional K (Submodule.span K (symmDiffSet (C.term i) (C.term j))) ∧
      Module.finrank K (Submodule.span K (symmDiffSet (C.term i) (C.term j))) ≤ k ^ 2 * a) ∨
    -- Outcome (2): strong degree-d factor H with large surviving symmetric differences in R/(H)
    (∃ (H_lift : MvPolynomial (Fin N) K) (hH : H_lift.IsHomogeneous d),
      U.quotMap H_lift ∈ C.irredSet ∧
      (U.adjoinForm H_lift hH).IsStrong μStar ∧
      vecLe (U.adjoinForm H_lift hH).dimSeq (vecAdd U.dimSeq (degBasisVec e d)) ∧
      (∀ i j : Fin k, i ≠ j →
        U.adjoinFormMap H_lift hH (C.term i) ≠ 0 →
        U.adjoinFormMap H_lift hH (C.term j) ≠ 0 →
        a ≤ Module.finrank K (Submodule.span K
          (symmDiffSet (U.adjoinFormMap H_lift hH (C.term i))
            (U.adjoinFormMap H_lift hH (C.term j)))))) ∨
    -- Outcome (3): bounded-dimension subspace V covering all degree-d factors within ps-dist < sStar
    (∃ V : QuotGradedSubspace U,
      vecNorm V.dimSeq ≤ g ∧
      (∀ i : Fin e, d < i.val + 1 → V.piece i = ⊥) ∧
      (∀ F ∈ C.irredSet, IsQuotForm U d F → PsDistLt d sStar F V)) := by
  classical
  dsimp only
  set b := k ^ 2 * (a + 1)
  set M := μStar (vecAdd U.dimSeq (degBasisVec e d)) ⟨d - 1, by omega⟩ + 2
  set sStar := 3 ^ b * M
  set g := k.choose 2 * a + coverSize b
  have hU_B : U.IsStrong B := by
    refine gradedSubspace_isStrong_mono ?_ hU
    intro δ i
    exact le_trans (hBμ δ i) (hμStar _ _ (vecLe_add_left δ (degBasisVec e d)) i)
  have hAH := hB.2 K N hN U hU_B
  have : IsDomain U.quotRing := hAH.2.1
  have : UniqueFactorizationMonoid U.quotRing := hAH.2.2.1
  -- Step 1: Build the list of pairs `i < j` of length `k.choose 2`
  let pairsFinset : Finset (Fin k × Fin k) :=
    Finset.univ.filter (fun p : Fin k × Fin k => p.1.val < p.2.val)
  have hpairs_card : pairsFinset.card = k.choose 2 := by
    have hbij : pairsFinset.card = (Finset.powersetCard 2 (Finset.univ : Finset (Fin k))).card := by
      refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin k))) ?_ ?_ ?_
      · intro p hp
        have hlt : p.1.val < p.2.val := (Finset.mem_filter.mp hp).2
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_pair (fun h => by omega : p.1 ≠ p.2)⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 : p₁.1.val < p₁.2.val := (Finset.mem_filter.mp hp₁).2
        have h2 : p₂.1.val < p₂.2.val := (Finset.mem_filter.mp hp₂).2
        have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin k)) := by rw [← heq]; simp
        have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin k)) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        ext <;> omega
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        rcases Finset.card_eq_two.mp hs.2 with ⟨x, y, hxy, rfl⟩
        by_cases hlt : x.val < y.val
        · exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · have hgt : y.val < x.val := lt_of_le_of_ne (not_lt.mp hlt) (fun h => hxy (Fin.ext h.symm))
          exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm y x⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_fin]
  have hchoose_le : k.choose 2 ≤ k ^ 2 := by
    rw [Nat.choose_two_right]
    have : k * (k - 1) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
    have : k * (k - 1) / 2 ≤ k * (k - 1) := Nat.div_le_self _ 2
    nlinarith
  let pairs : List (Fin k × Fin k) := pairsFinset.toList
  have hpairs_len : pairs.length = k.choose 2 := by
    rw [Finset.length_toList, hpairs_card]
  rcases greedy_pick_all (d := d) ha C pairs [] with
    ⟨p, hp, S, hSlen, hSsub⟩ | ⟨all, hallLen, hallMem, hallG⟩
  · -- Outcome (1)
    left
    have hlt : p.1.val < p.2.val := (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2
    have hij : p.1 ≠ p.2 := fun h => by omega
    have hfdS : FiniteDimensional K (Submodule.span K { x | x ∈ S }) :=
      FiniteDimensional.span_of_finite K (List.finite_toSet S)
    have hle : Submodule.span K (symmDiffSet (C.term p.1) (C.term p.2)) ≤
        Submodule.span K { x | x ∈ S } := Submodule.span_le.mpr hSsub
    have hfdD : FiniteDimensional K (Submodule.span K (symmDiffSet (C.term p.1) (C.term p.2))) :=
      Submodule.finiteDimensional_of_le hle
    refine ⟨p.1, p.2, hij, hfdD, ?_⟩
    have h1 := Submodule.finrank_mono hle
    have h2 : Module.finrank K (Submodule.span K { x | x ∈ S }) ≤ S.toFinset.card := by
      have hset : ({ x | x ∈ S } : Set U.quotRing) = (S.toFinset : Set U.quotRing) := by
        ext x; simp
      have hcard := finrank_span_le_card (R := K) (S.toFinset : Set U.quotRing)
      rw [hset]
      simpa using hcard
    have h3 : S.toFinset.card ≤ S.length := List.toFinset_card_le S
    simp only [List.length_nil, zero_add, hpairs_len] at hSlen
    calc Module.finrank K (Submodule.span K (symmDiffSet (C.term p.1) (C.term p.2)))
        ≤ S.length := le_trans h1 (le_trans h2 h3)
      _ ≤ k.choose 2 * a := hSlen
      _ ≤ k ^ 2 * a := Nat.mul_le_mul_right a hchoose_le
  · -- Build `V_core` from `all`
    let V_core : QuotGradedSubspace U :=
      { piece := fun i => Submodule.span K { x | x ∈ all ∧ IsQuotForm U (i.val + 1) x }
        isQuotForm := fun i r hr => by
          refine Submodule.span_induction (p := fun y _ => IsQuotForm U (i.val + 1) y)
            ?_ ?_ ?_ ?_ hr
          · intro y hy; exact hy.2
          · exact isQuotForm_zero_elem U _
          · intro x y _ _ hx hy; exact isQuotForm_add hx hy
          · intro c x _ hx; exact isQuotForm_smul c hx }
    have hVcore_hi : ∀ i : Fin e, d < i.val + 1 → V_core.piece i = ⊥ := by
      intro i hi
      rw [eq_bot_iff, Submodule.span_le]
      rintro x ⟨hxall, hxhom⟩
      rcases irred_deg_of_dvd_term C (hallMem x hxall) with ⟨dx, _, hdx, hxhom'⟩
      have hx0 := isQuotForm_eq_zero_of_ne U (by omega : dx ≠ i.val + 1) hxhom' hxhom
      exact absurd hx0 (hallMem x hxall).1.ne_zero
    have hVcore_span : Submodule.span K { x | x ∈ all } ≤ V_core.toSubmodule := by
      rw [Submodule.span_le]
      intro x hx
      rcases irred_deg_of_dvd_term C (hallMem x hx) with ⟨dx, hdx1, hdxd, hxhom⟩
      refine Submodule.mem_iSup_of_mem ⟨dx - 1, by omega⟩ (Submodule.subset_span ⟨hx, ?_⟩)
      simpa [Nat.sub_add_cancel hdx1] using hxhom
    have hVcore_dim : vecNorm V_core.dimSeq ≤ k.choose 2 * a := by
      let bucket : Fin e → Finset U.quotRing := fun i =>
        all.toFinset.filter (fun x => IsQuotForm U (i.val + 1) x)
      have hdim_i : ∀ i : Fin e, V_core.dimSeq i ≤ (bucket i).card := by
        intro i
        change Module.finrank K (Submodule.span K { x | x ∈ all ∧ IsQuotForm U (i.val + 1) x }) ≤
          (bucket i).card
        have hset : ({ x | x ∈ all ∧ IsQuotForm U (i.val + 1) x } : Set U.quotRing) =
            (bucket i : Set U.quotRing) := by
          ext x; simp [bucket]
        have hcard := finrank_span_le_card (R := K) (bucket i : Set U.quotRing)
        rw [hset]
        simpa using hcard
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin e)) bucket := by
        intro i _ j _ hij
        change Disjoint (bucket i) (bucket j)
        rw [Finset.disjoint_left]
        intro x hxi hxj
        have h1 := Finset.mem_filter.mp hxi
        have h2 := Finset.mem_filter.mp hxj
        have hx0 := isQuotForm_eq_zero_of_ne U (by intro h; exact hij (Fin.ext (by omega))) h1.2 h2.2
        exact (hallMem x (List.mem_toFinset.mp h1.1)).1.ne_zero hx0
      calc vecNorm V_core.dimSeq
          = ∑ i : Fin e, V_core.dimSeq i := rfl
        _ ≤ ∑ i : Fin e, (bucket i).card := Finset.sum_le_sum fun i _ => hdim_i i
        _ = (Finset.univ.biUnion bucket).card := (Finset.card_biUnion hdisj).symm
        _ ≤ all.toFinset.card := Finset.card_le_card (by
            intro x hx
            rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
            exact (Finset.mem_filter.mp hxi).1)
        _ ≤ all.length := List.toFinset_card_le all
        _ = k.choose 2 * a := by rw [hallLen, hpairs_len]
    have hCorePair : ∀ i j : Fin k, i.val < j.val →
        ∃ G : Fin a → U.quotRing,
          (∀ r, G r ∈ symmDiffSet (C.term i) (C.term j)) ∧
          (∀ r, G r ∈ V_core.toSubmodule) ∧
          LinearIndependent K G ∧
          ((∃ r, ¬ IsQuotForm U d (G r)) →
            ∀ F ∈ symmDiffSet (C.term i) (C.term j), IsQuotForm U d F → F ∈ V_core.subalgebra) := by
      intro i j hij
      have hmem : (i, j) ∈ pairs :=
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
      rcases hallG (i, j) hmem with ⟨G, hGD, hGmem, hGli, hGprio⟩
      refine ⟨G, hGD, fun r => hVcore_span (by simpa using hGmem r), hGli, ?_⟩
      intro hex F hFD hFhom
      exact Algebra.subset_adjoin (hVcore_span (by simpa using hGprio hex F hFD hFhom))
    -- Step 2: Construct finite set `𝒢` of mod-`K[V_core]` representatives of strong degree-`d` factors
    rcases exists_finset_reps_irredSet C with ⟨ℐ₀, hℐ₀_mem, hℐ₀_rep⟩
    let ℬ₀ : List U.quotRing :=
      (ℐ₀.filter (fun Q => IsQuotForm U d Q ∧ Q ∉ V_core.subalgebra ∧ IsStrongDegD U μStar d Q)).toList
    have hℬ₀_not : ∀ x ∈ ℬ₀, x ∉ V_core.subalgebra := by
      intro x hx
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2.2.1
    rcases extract_mod_reps V_core ℬ₀ hℬ₀_not with ⟨𝒢, h𝒢sub, h𝒢pind, h𝒢rep⟩
    have h𝒢_mem : ∀ F ∈ 𝒢, F ∈ C.irredSet ∧ IsQuotForm U d F ∧ F ∉ V_core.subalgebra ∧
        IsStrongDegD U μStar d F := by
      intro F hF
      have h1 := Finset.mem_filter.mp (Finset.mem_toList.mp (h𝒢sub F hF))
      exact ⟨hℐ₀_mem F h1.1, h1.2⟩
    have h𝒢_rep_all : ∀ Q ∈ C.irredSet, IsQuotForm U d Q → Q ∉ V_core.subalgebra →
        IsStrongDegD U μStar d Q →
        ∃ F ∈ 𝒢, ∃ c : K, c ≠ 0 ∧ Q - c • F ∈ V_core.subalgebra := by
      intro Q hQ hQhom hQnot hQstr
      rcases hℐ₀_rep Q hQ with ⟨Q₀, hQ₀, lam, hlam, rfl⟩
      have hQ₀_hom : IsQuotForm U d Q₀ := by
        have := isQuotForm_smul lam⁻¹ hQhom
        rwa [smul_smul, inv_mul_cancel₀ hlam, one_smul] at this
      have hQ₀_not : Q₀ ∉ V_core.subalgebra := fun h =>
        hQnot (V_core.subalgebra.smul_mem h lam)
      have hQ₀_str : IsStrongDegD U μStar d Q₀ := by
        have := isStrongDegD_smul (inv_ne_zero hlam) hQstr
        rwa [smul_smul, inv_mul_cancel₀ hlam, one_smul] at this
      have hQ₀_mem : Q₀ ∈ ℬ₀ :=
        Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hQ₀, hQ₀_hom, hQ₀_not, hQ₀_str⟩)
      rcases h𝒢rep Q₀ hQ₀_mem with ⟨F, hF, c, hc, hdiff⟩
      refine ⟨F, hF, lam * c, mul_ne_zero hlam hc, ?_⟩
      have heq : lam • Q₀ - (lam * c) • F = lam • (Q₀ - c • F) := by rw [smul_sub, smul_smul]
      rw [heq]
      exact V_core.subalgebra.smul_mem hdiff lam
    -- Case split on whether `𝒢` has an `M`-far isolated `b`-tuple
    by_cases hNoFarIso : ∀ (T : Fin b → U.quotRing),
        (∀ j, T j ∈ 𝒢) →
        (∀ (c : Fin b → K), (∑ j, c j • T j) ∈ V_core.subalgebra → c = 0) →
        (∀ (c : Fin b → K), c ≠ 0 → ¬ PsDistLt d M (∑ j, c j • T j) V_core) →
        ∃ F ∈ 𝒢, (∀ j, F ≠ T j) ∧
          ∃ (c : Fin b → K), F - ∑ j, c j • T j ∈ V_core.subalgebra
    · -- Step 4: No `M`-far isolated `b`-tuple ⇒ Outcome (3)
      right; right
      have hb1 : 1 ≤ b := by dsimp only [b]; nlinarith
      have hM1 : 1 ≤ M := by dsimp only [M]; omega
      rcases projective_psDist_covering hd hde hM1 hb1 hOS24 V_core V_core (fun _ => le_rfl)
          𝒢 (fun F hF => (h𝒢_mem F hF).2.1) (fun F hF => (h𝒢_mem F hF).2.2.1) h𝒢pind hNoFarIso with
        ⟨H', hH'sub, hH'card, hCover⟩
      let W : QuotGradedSubspace U :=
        { piece := fun i =>
            if i.val + 1 = d then V_core.piece i ⊔ Submodule.span K (H' : Set U.quotRing)
            else V_core.piece i
          isQuotForm := fun i r hr => by
            split_ifs at hr with hi
            · rw [Submodule.mem_sup] at hr
              rcases hr with ⟨v, hv, x, hx, rfl⟩
              refine isQuotForm_add (V_core.isQuotForm i v hv) ?_
              refine Submodule.span_induction (p := fun y _ => IsQuotForm U (i.val + 1) y)
                ?_ ?_ ?_ ?_ hx
              · intro y hy; rw [hi]; exact (h𝒢_mem y (hH'sub hy)).2.1
              · exact isQuotForm_zero_elem U _
              · intro x y _ _ hx hy; exact isQuotForm_add hx hy
              · intro c x _ hx; exact isQuotForm_smul c hx
            · exact V_core.isQuotForm i r hr }
      have hVcore_le_W : V_core.subalgebra ≤ W.subalgebra := by
        rw [QuotGradedSubspace.subalgebra, Algebra.adjoin_le_iff]
        intro x hx
        refine Algebra.subset_adjoin ?_
        have hsub : V_core.toSubmodule ≤ W.toSubmodule := by
          refine iSup_le fun i => le_trans ?_ (le_iSup W.piece i)
          dsimp [W]; split_ifs
          · exact le_sup_left
          · exact le_rfl
        exact hsub hx
      refine ⟨W, ?_, ?_, ?_⟩
      · have hWdim : ∀ i : Fin e, W.dimSeq i ≤
            V_core.dimSeq i + if i.val + 1 = d then H'.card else 0 := by
          intro i
          dsimp only [QuotGradedSubspace.dimSeq]
          by_cases hi : i.val + 1 = d
          · have hpi : W.piece i = V_core.piece i ⊔ Submodule.span K (H' : Set U.quotRing) := by
              dsimp [W]; simp [hi]
            rw [hpi]
            simp only [hi, ↓reduceIte]
            have hle : V_core.piece i ≤ Submodule.span K { x | x ∈ all } :=
              Submodule.span_mono (fun _ h => h.1)
            have : FiniteDimensional K (Submodule.span K { x | x ∈ all }) :=
              FiniteDimensional.span_of_finite K (List.finite_toSet all)
            have : FiniteDimensional K (V_core.piece i) := Submodule.finiteDimensional_of_le hle
            have : FiniteDimensional K (Submodule.span K (H' : Set U.quotRing)) :=
              FiniteDimensional.span_of_finite K H'.finite_toSet
            have h1 := Submodule.finrank_sup_add_finrank_inf_eq (V_core.piece i)
              (Submodule.span K (H' : Set U.quotRing))
            have h2 : Module.finrank K (Submodule.span K (H' : Set U.quotRing)) ≤ H'.card := by
              simpa using finrank_span_le_card (R := K) (H' : Set U.quotRing)
            omega
          · have hpi : W.piece i = V_core.piece i := by
              dsimp [W]; simp [hi]
            rw [hpi]
            simp only [hi, ↓reduceIte, add_zero]
            exact le_rfl
        have hsum_ite : (∑ i : Fin e, if i.val + 1 = d then H'.card else 0) = H'.card := by
          rw [Finset.sum_eq_single ⟨d - 1, by omega⟩]
          · simp [Nat.sub_add_cancel hd]
          · intro i _ hne
            have hi : ¬ i.val + 1 = d := fun h => hne (Fin.ext (by dsimp only; omega))
            simp [hi]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        calc vecNorm W.dimSeq
            = ∑ i : Fin e, W.dimSeq i := rfl
          _ ≤ ∑ i : Fin e, (V_core.dimSeq i + if i.val + 1 = d then H'.card else 0) :=
              Finset.sum_le_sum fun i _ => hWdim i
          _ = vecNorm V_core.dimSeq + H'.card := by
              rw [Finset.sum_add_distrib, hsum_ite]; rfl
          _ ≤ k.choose 2 * a + coverSize b := Nat.add_le_add hVcore_dim hH'card
      · intro i hi
        change (if i.val + 1 = d then V_core.piece i ⊔ Submodule.span K (H' : Set U.quotRing)
          else V_core.piece i) = ⊥
        have hne : ¬ i.val + 1 = d := by omega
        simp only [hne, ↓reduceIte]
        exact hVcore_hi i hi
      · intro F hF hFhom
        have hMs : M ≤ sStar := by
          dsimp only [sStar]
          exact Nat.le_mul_of_pos_left M (by positivity)
        by_cases hmem : F ∈ V_core.subalgebra
        · exact psDistLt_of_mem_subalgebra (by omega) (hVcore_le_W hmem) hFhom
        · by_cases hstr : IsStrongDegD U μStar d F
          · rcases h𝒢_rep_all F hF hFhom hmem hstr with ⟨F₀, hF₀, c, _, hdiff⟩
            exact psDistLt_of_sub_smul_mem (hVcore_le_W hdiff) hFhom (h𝒢_mem F₀ hF₀).2.1
              (hCover F₀ hF₀)
          · exact psDistLt_mono_s hMs
              (psDistLt_mono_subalgebra hVcore_le_W
                (psDistLt_of_not_isStrongDegD hd hde hμStar hU V_core hFhom hstr))
    · -- Step 3: An `M`-far isolated `b`-tuple ⇒ Outcome (2)
      right; left
      push Not at hNoFarIso
      rcases hNoFarIso with ⟨H, hH𝒢, hH_ind, hH_far, hH_iso⟩
      have hLifts : ∀ s : Fin b, ∃ (Hl : MvPolynomial (Fin N) K) (hHl : Hl.IsHomogeneous d),
          U.quotMap Hl = H s ∧ (U.adjoinForm Hl hHl).IsStrong μStar :=
        fun s => (h𝒢_mem (H s) (hH𝒢 s)).2.2.2
      choose H_lift hH_hom hH_eq hH_str using hLifts
      have hW3 : ∀ Q ∈ C.irredSet, IsQuotForm U d Q →
          Q ∉ V_core.subalgebra → IsStrongDegD U μStar d Q →
          ∀ (c : Fin b → K), Q - ∑ s, c s • H s ∈ V_core.subalgebra →
          ∃ r : Fin b, ∀ s : Fin b, s ≠ r → c s = 0 := by
        intro Q hQ hQhom hQnot hQstr c hc
        rcases h𝒢_rep_all Q hQ hQhom hQnot hQstr with ⟨F, hF, lam, hlam, hQF⟩
        have hF_diff : F - ∑ s, (lam⁻¹ * c s) • H s ∈ V_core.subalgebra := by
          have : F - ∑ s, (lam⁻¹ * c s) • H s =
              lam⁻¹ • ((Q - ∑ s, c s • H s) - (Q - lam • F)) := by
            rw [sub_sub_sub_cancel_left, smul_sub, smul_smul, inv_mul_cancel₀ hlam, one_smul,
              Finset.smul_sum]
            congr 1; refine Finset.sum_congr rfl fun s _ => ?_; rw [smul_smul]
          rw [this]
          exact V_core.subalgebra.smul_mem (V_core.subalgebra.sub_mem hc hQF) lam⁻¹
        have hex_r : ∃ r : Fin b, F = H r := by
          by_contra hall
          push Not at hall
          exact hH_iso F hF hall (fun s => lam⁻¹ * c s) hF_diff
        rcases hex_r with ⟨r, rfl⟩
        refine ⟨r, fun s hsr => ?_⟩
        let w : Fin b → K := fun u => (lam⁻¹ * c u) - if u = r then 1 else 0
        have hw_mem : ∑ u : Fin b, w u • H u ∈ V_core.subalgebra := by
          have : ∑ u : Fin b, w u • H u = -(H r - ∑ u : Fin b, (lam⁻¹ * c u) • H u) := by
            simp only [w, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
              Finset.sum_ite_eq', Finset.mem_univ, ite_true, neg_sub]
          rw [this]
          exact V_core.subalgebra.neg_mem hF_diff
        have hw0 := hH_ind w hw_mem
        have hws : w s = 0 := congrFun hw0 s
        simp only [w, hsr, ↓reduceIte, sub_zero] at hws
        exact (mul_eq_zero.mp hws).resolve_left (inv_ne_zero hlam)
      have hCoreChoice : ∀ p : Fin k × Fin k, p.1.val < p.2.val →
          ∃ G : Fin a → U.quotRing,
            (∀ r, G r ∈ symmDiffSet (C.term p.1) (C.term p.2)) ∧
            (∀ r, G r ∈ V_core.toSubmodule) ∧
            LinearIndependent K G ∧
            ((∃ r, ¬ IsQuotForm U d (G r)) →
              ∀ F ∈ symmDiffSet (C.term p.1) (C.term p.2), IsQuotForm U d F →
                F ∈ V_core.subalgebra) :=
        fun p hp => hCorePair p.1 p.2 hp
      let IsColl (s : Fin b) (i j : Fin k) (G : Fin a → U.quotRing) : Prop :=
        U.adjoinFormMap (H_lift s) (hH_hom s) (C.term i) ≠ 0 ∧
        U.adjoinFormMap (H_lift s) (hH_hom s) (C.term j) ≠ 0 ∧
        ∃ (r : Fin a) (F : U.quotRing) (α₁ α₂ : K),
          F ∈ symmDiffSet (C.term i) (C.term j) ∧ α₁ ≠ 0 ∧ α₂ ≠ 0 ∧
          F = α₁ • G r + α₂ • H s
      let G_pair : ∀ p : Fin k × Fin k, p.1.val < p.2.val → (Fin a → U.quotRing) :=
        fun p hp => (hCoreChoice p hp).choose
      have hG_spec : ∀ (p : Fin k × Fin k) (hp : p.1.val < p.2.val),
          (∀ r, G_pair p hp r ∈ symmDiffSet (C.term p.1) (C.term p.2)) ∧
          (∀ r, G_pair p hp r ∈ V_core.toSubmodule) ∧
          LinearIndependent K (G_pair p hp) ∧
          ((∃ r, ¬ IsQuotForm U d (G_pair p hp r)) →
            ∀ F ∈ symmDiffSet (C.term p.1) (C.term p.2), IsQuotForm U d F →
              F ∈ V_core.subalgebra) :=
        fun p hp => (hCoreChoice p hp).choose_spec
      let ℋ_pair (p : Fin k × Fin k) : Finset (Fin b) :=
        if hp : p.1.val < p.2.val then
          Finset.univ.filter (fun s : Fin b => IsColl s p.1 p.2 (G_pair p hp))
        else ∅
      let ℋ_bad : Finset (Fin b) :=
        (pairsFinset.filter (fun p => (ℋ_pair p).card ≤ a)).biUnion ℋ_pair
      have hbad_card : ℋ_bad.card < b := by
        have h1 : ℋ_bad.card ≤ ∑ p ∈ pairsFinset.filter (fun p => (ℋ_pair p).card ≤ a),
            (ℋ_pair p).card := Finset.card_biUnion_le
        have h2 : ∑ p ∈ pairsFinset.filter (fun p => (ℋ_pair p).card ≤ a), (ℋ_pair p).card ≤
            ∑ _p ∈ pairsFinset.filter (fun p => (ℋ_pair p).card ≤ a), a :=
          Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2
        have h3 : (pairsFinset.filter (fun p => (ℋ_pair p).card ≤ a)).card ≤ k.choose 2 := by
          rw [← hpairs_card]; exact Finset.card_filter_le _ _
        simp only [Finset.sum_const, smul_eq_mul] at h2
        have h4 : ℋ_bad.card ≤ k.choose 2 * a := le_trans h1 (le_trans h2 (Nat.mul_le_mul_right a h3))
        have h5 : k.choose 2 * a ≤ k ^ 2 * a := Nat.mul_le_mul_right a hchoose_le
        have h6 : k ^ 2 * a < k ^ 2 * (a + 1) := by nlinarith
        exact lt_of_le_of_lt (le_trans h4 h5) h6
      have hex_good : ∃ s : Fin b, s ∉ ℋ_bad := by
        by_contra hall
        push Not at hall
        have huniv : ℋ_bad = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        rw [huniv, Finset.card_fin] at hbad_card
        exact lt_irrefl b hbad_card
      rcases hex_good with ⟨s, hs_not_bad⟩
      let U_s := U.adjoinForm (H_lift s) (hH_hom s)
      let Φ_s := U.adjoinFormMap (H_lift s) (hH_hom s)
      have hUs_B : U_s.IsStrong B := gradedSubspace_isStrong_mono hBμ (hH_str s)
      have hAH_s := hB.2 K N hN U_s hUs_B
      have : IsDomain U_s.quotRing := hAH_s.2.1
      have : UniqueFactorizationMonoid U_s.quotRing := hAH_s.2.2.1
      refine ⟨H_lift s, hH_hom s, by rw [hH_eq s]; exact (h𝒢_mem (H s) (hH𝒢 s)).1,
        hH_str s, adjoinForm_dimSeq_le U (H_lift s) (hH_hom s), ?_⟩
      have hPairBound : ∀ (i j : Fin k) (hij : i.val < j.val),
          Φ_s (C.term i) ≠ 0 → Φ_s (C.term j) ≠ 0 →
          a ≤ Module.finrank K (Submodule.span K (symmDiffSet (Φ_s (C.term i)) (Φ_s (C.term j)))) := by
        intro i j hij hΦi hΦj
        let G := G_pair (i, j) hij
        rcases hG_spec (i, j) hij with ⟨hGD, hGmem, hGli, hGprio⟩
        by_cases hColl : IsColl s i j G
        · have hs_in : s ∈ ℋ_pair (i, j) := by
            dsimp only [ℋ_pair]
            simp only [hij, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hColl
          have hcard_gt : a < (ℋ_pair (i, j)).card := by
            by_contra hle
            push Not at hle
            have hbad : s ∈ ℋ_bad :=
              Finset.mem_biUnion.mpr ⟨(i, j),
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, hle⟩,
                hs_in⟩
            exact hs_not_bad hbad
          let S_other : Finset (Fin b) := (ℋ_pair (i, j)).erase s
          have hS_card : a ≤ S_other.card := by
            rw [Finset.card_erase_of_mem hs_in]; omega
          have hS_coll : ∀ t ∈ S_other, t ≠ s ∧ IsColl t i j G := by
            intro t ht
            rcases Finset.mem_erase.mp ht with ⟨hts, ht_in⟩
            dsimp only [ℋ_pair] at ht_in
            simp only [hij, ↓reduceDIte, Finset.mem_filter] at ht_in
            exact ⟨hts, ht_in.2⟩
          exact core_collapsing_pair_bound hd hde hμStar hU C V_core H
            (fun u => (h𝒢_mem (H u) (hH𝒢 u)).2.1)
            (fun u => (h𝒢_mem (H u) (hH𝒢 u)).1.1.ne_zero)
            hH_ind hH_far hW3 s (H_lift s) (hH_hom s) (hH_eq s)
            i j G hGD hGmem hΦi hΦj S_other hS_card
            (fun t ht => (hS_coll t ht).1) (fun t ht => (hS_coll t ht).2.2.2)
        · exact core_preserving_pair_bound hd hde C V_core M (by omega) H
            (fun u => (h𝒢_mem (H u) (hH𝒢 u)).2.2.1) hH_far
            s (H_lift s) (hH_hom s) (hH_eq s)
            i j G hGD hGmem hGli hGprio hΦi hΦj (fun h => hColl ⟨hΦi, hΦj, h⟩)
      intro i j hij hΦi hΦj
      rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
      · exact hPairBound i j hlt hΦi hΦj
      · rw [symmDiffSet_comm]
        exact hPairBound j i hgt hΦj hΦi

/-! ## 6. Theorem 4.2: Outer Reduction (`𝒯(<k, d) + ℬ𝒮(k, d) ⇒ 𝒯(k, d)`) -/

/-- `QuotGradedSubspace.bot U` is `h`-lifted strong whenever `U` is `h`-strong. -/
private lemma bot_isLiftedStrong_of_isStrong {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} {h : StrengthFn e} (hU : U.IsStrong h) :
    (QuotGradedSubspace.bot U).IsLiftedStrong h := by
  intro L _ hdim
  have hLbot : ∀ i : Fin e, L.piece i = ⊥ := by
    intro i
    have : FiniteDimensional K (MvPolynomial.homogeneousSubmodule (Fin N) K (i.val + 1)) :=
      finiteDimensional_homogeneousSubmodule K N (i.val + 1)
    have hleL : L.piece i ≤ MvPolynomial.homogeneousSubmodule (Fin N) K (i.val + 1) :=
      fun p hp => L.isHomogeneous i p hp
    have : FiniteDimensional K (L.piece i) := Submodule.finiteDimensional_of_le hleL
    have h0 : Module.finrank K (L.piece i) = 0 := by
      rw [hdim i]; dsimp only [QuotGradedSubspace.bot]; exact finrank_bot K U.quotRing
    exact Submodule.finrank_eq_zero.mp h0
  have hpiece : ∀ i : Fin e, (U.sup L).piece i = U.piece i := by
    intro i; dsimp [GradedSubspace.sup]; rw [hLbot i, sup_bot_eq]
  have hdim_eq : (U.sup L).dimSeq = U.dimSeq := by
    funext i; dsimp [GradedSubspace.dimSeq]; rw [hpiece i]
  intro i
  rw [hdim_eq, hpiece i]
  exact hU i

/-- **Theorem 4.2 (Outer Reduction)**: For `k ≥ 3` and `1 ≤ d ≤ e`, `MainQuotBound r d e` for
`2 ≤ r < k` together with `BoundedStrengthBound k d e s0` (when `d ≥ 2`) implies
`MainQuotBound k d e`. -/
theorem outer_reduction {k d e : ℕ} (hk : 3 ≤ k) (hd : 1 ≤ d) (hde : d ≤ e)
    (hAH20 : AH20Theorem) (hOS24 : OS24Theorem) (hGOS : GOSTheorem)
    (hLowerK : ∀ r, 2 ≤ r → r < k → MainQuotBound r d e)
    (hBS : 2 ≤ d → ∀ s0, 1 ≤ s0 → BoundedStrengthBound k d e s0) :
    MainQuotBound k d e := by
  classical
  have he : 1 ≤ e := le_trans hd hde
  rcases hAH20 e he with ⟨B, hB⟩
  let B1 : StrengthFn e := strengthTrans B (degBasisVec e 1)
  have hB1_asc : IsAscending B1 := isAscending_strengthTrans hB.1 (degBasisVec e 1)
  have hB_le_B1 : strengthLe B B1 := fun δ i =>
    hB.1 δ (vecAdd δ (degBasisVec e 1)) (fun j => Nat.le_add_right _ _) i
  let Bsharp : StrengthFn e := regH B1 (vecLeDeg e d 2)
  have hBsharp_spec := regPair_spec hB1_asc (vecLeDeg e d 2)
  have hBsharp_asc : IsAscending Bsharp := hBsharp_spec.2.1
  have hB_le_Bsharp : strengthLe B Bsharp := fun δ i =>
    le_trans (hB_le_B1 δ i) (hBsharp_spec.2.2.2.1 δ i)
  let μ_lower : ∀ r : Fin k, 2 ≤ r.val → StrengthFn e :=
    fun r hr => (hLowerK r.val hr r.isLt).choose
  let ξ_lower : ∀ r : Fin k, 2 ≤ r.val → (Fin e → ℕ) → ℕ :=
    fun r hr => (hLowerK r.val hr r.isLt).choose_spec.choose
  have hlower_spec : ∀ (r : Fin k) (hr : 2 ≤ r.val),
      IsAscending (μ_lower r hr) ∧ IsMonotoneRank (ξ_lower r hr) ∧
      ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (N : ℕ), 1 ≤ N →
        ∀ (U : GradedSubspace K N e) (C : QuotCircuit U r.val d),
          U.IsStrong (μ_lower r hr) →
          C.IsSimple → C.IsMinimal → C.eval = 0 →
          FiniteDimensional K (Submodule.span K C.irredSet) ∧
          Module.finrank K (Submodule.span K C.irredSet) ≤ ξ_lower r hr U.dimSeq :=
    fun r hr => (hLowerK r.val hr r.isLt).choose_spec.choose_spec
  let μStar : StrengthFn e := fun δ i =>
    max (Bsharp δ i) (Finset.univ.sup fun r : Fin k => if hr : 2 ≤ r.val then μ_lower r hr δ i else 0)
  let ξStar : (Fin e → ℕ) → ℕ := fun δ =>
    Finset.univ.sup fun r : Fin k => if hr : 2 ≤ r.val then ξ_lower r hr δ else 0
  have hμStar_asc : IsAscending μStar := by
    intro δ₁ δ₂ hle i
    refine max_le_max (hBsharp_asc δ₁ δ₂ hle i) ?_
    refine Finset.sup_le fun r _ => ?_
    split_ifs with hr
    · exact le_trans ((hlower_spec r hr).1 δ₁ δ₂ hle i)
        (le_trans (by simp [hr]) (Finset.le_sup (f := fun r : Fin k =>
          if hr : 2 ≤ r.val then μ_lower r hr δ₂ i else 0) (Finset.mem_univ r)))
    · exact Nat.zero_le _
  have hξStar_mono : IsMonotoneRank ξStar := by
    intro δ₁ δ₂ hle
    refine Finset.sup_le fun r _ => ?_
    split_ifs with hr
    · exact le_trans ((hlower_spec r hr).2.1 δ₁ δ₂ hle)
        (le_trans (by simp [hr]) (Finset.le_sup (f := fun r : Fin k =>
          if hr : 2 ≤ r.val then ξ_lower r hr δ₂ else 0) (Finset.mem_univ r)))
    · exact Nat.zero_le _
  have hBsharp_le_μStar : strengthLe Bsharp μStar := fun δ i => le_max_left _ _
  have hB_le_μStar : strengthLe B μStar := fun δ i => le_trans (hB_le_Bsharp δ i) (hBsharp_le_μStar δ i)
  have hlower_le_μStar : ∀ (r : Fin k) (hr : 2 ≤ r.val), strengthLe (μ_lower r hr) μStar := by
    intro r hr δ i
    refine le_trans ?_ (le_max_right _ _)
    have h1 := Finset.le_sup (f := fun r : Fin k =>
      if hr : 2 ≤ r.val then μ_lower r hr δ i else 0) (Finset.mem_univ r)
    simpa [hr] using h1
  have hlower_le_ξStar : ∀ (r : Fin k) (hr : 2 ≤ r.val) (δ : Fin e → ℕ),
      ξ_lower r hr δ ≤ ξStar δ := by
    intro r hr δ
    have h1 := Finset.le_sup (f := fun r : Fin k =>
      if hr : 2 ≤ r.val then ξ_lower r hr δ else 0) (Finset.mem_univ r)
    simpa [hr] using h1
  let a_fn : (Fin e → ℕ) → ℕ := fun δ => ξStar (vecAdd δ (degBasisVec e d)) + 1
  let b_fn : (Fin e → ℕ) → ℕ := fun δ => k ^ 2 * (a_fn δ + 1)
  let M_fn : (Fin e → ℕ) → ℕ := fun δ => μStar (vecAdd δ (degBasisVec e d)) ⟨d - 1, by omega⟩ + 2
  let sStar_fn : (Fin e → ℕ) → ℕ := fun δ => 3 ^ (b_fn δ) * M_fn δ
  let g_fn : (Fin e → ℕ) → ℕ := fun δ => k.choose 2 * a_fn δ + coverSize (b_fn δ)
  have hsStar_pos : ∀ δ, 1 ≤ sStar_fn δ := by
    intro δ
    have h1 : 0 < 3 ^ (b_fn δ) := Nat.pos_of_ne_zero (by positivity)
    have h2 : 0 < M_fn δ := by dsimp only [M_fn]; omega
    exact Nat.mul_pos h1 h2
  let G₁ : StrengthFn e := strengthMax μStar Bsharp
  have hG₁_asc : IsAscending G₁ := isAscending_strengthMax hμStar_asc hBsharp_asc
  let κ₁ : (Fin e → ℕ) → (Fin e → ℕ) := fun δ => vecLeDeg e d (k ^ 2 * a_fn δ)
  let C₁ : (Fin e → ℕ) → (Fin e → ℕ) := fun δ => regC G₁ (κ₁ δ) δ
  let m₁ : (Fin e → ℕ) → ℕ := fun δ => vecNorm (C₁ δ)
  let D₁' : (Fin e → ℕ) → ℕ := fun δ => ξStar (vecAdd δ (C₁ δ))
  let x₁ : (Fin e → ℕ) → ℕ := fun δ =>
    d ^ 2 * (1 + d) ^ (2 * m₁ δ + 2) * ((D₁' δ + d + 1).choose d) *
      (∏ l : Fin e, (l.val + 1) ^ (δ l)) * e ^ (m₁ δ)
  let μ_bs_fn : (2 ≤ d) → (δ : Fin e → ℕ) → StrengthFn e :=
    fun hd2 δ => (hBS hd2 (sStar_fn δ) (hsStar_pos δ)).choose
  let ξ_bs_fn : (2 ≤ d) → (δ : Fin e → ℕ) → ((Fin e → ℕ) → ℕ) :=
    fun hd2 δ => (hBS hd2 (sStar_fn δ) (hsStar_pos δ)).choose_spec.choose
  have hbs_spec : ∀ (hd2 : 2 ≤ d) (δ : Fin e → ℕ),
      IsAscending (μ_bs_fn hd2 δ) ∧ IsMonotoneRank (ξ_bs_fn hd2 δ) ∧
      ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (N : ℕ), 1 ≤ N →
        ∀ (U : GradedSubspace K N e) (C : QuotCircuit U k d),
          U.IsStrong (μ_bs_fn hd2 δ) →
          C.IsSimple → C.IsMinimal → C.eval = 0 →
          (∀ F ∈ C.irredSet, IsQuotForm U d F → HasQuotCollapse U d (sStar_fn δ) F) →
          FiniteDimensional K (Submodule.span K C.irredSet) ∧
          Module.finrank K (Submodule.span K C.irredSet) ≤ ξ_bs_fn hd2 δ U.dimSeq :=
    fun hd2 δ => (hBS hd2 (sStar_fn δ) (hsStar_pos δ)).choose_spec.choose_spec
  let G₃_base : (2 ≤ d) → (Fin e → ℕ) → StrengthFn e :=
    fun hd2 δ => strengthMax (μ_bs_fn hd2 δ) B
  let G₃ : (2 ≤ d) → (Fin e → ℕ) → StrengthFn e :=
    fun hd2 δ => strengthMax (G₃_base hd2 δ) Bsharp
  let κ₃ : (Fin e → ℕ) → (Fin e → ℕ) := fun δ => vecLeDeg e d (g_fn δ)
  let req₃ : (Fin e → ℕ) → (Fin e → ℕ) := fun δ =>
    if hd2 : 2 ≤ d then regH (G₃ hd2 δ) (κ₃ δ) δ else fun _ => 0
  let x₃ : (Fin e → ℕ) → ℕ := fun δ =>
    if hd2 : 2 ≤ d then
      let C₃ := regC (G₃ hd2 δ) (κ₃ δ) δ
      let m₃ := vecNorm C₃
      let D₃' := ξ_bs_fn hd2 δ (vecAdd δ C₃)
      d ^ 2 * (1 + d) ^ (2 * m₃ + 2) * ((D₃' + d + 1).choose d) *
        (∏ l : Fin e, (l.val + 1) ^ (δ l)) * e ^ m₃
    else g_fn δ
  let m_req : (Fin e → ℕ) → (Fin e → ℕ) := fun δ i =>
    max (strengthTrans μStar (degBasisVec e d) δ i)
      (max (regH G₁ (κ₁ δ) δ i) (req₃ δ i))
  let x_req : (Fin e → ℕ) → ℕ := fun δ => max (x₁ δ) (x₃ δ)
  rcases pointwise_criterion B hB.1 m_req x_req with
    ⟨μ, ξ, hμ_asc, hξ_mono, hBμ, hmμ, hxξ⟩
  refine ⟨μ, ξ, hμ_asc, hξ_mono, ?_⟩
  intro K _ _ _ N hN U C hU hSimple hMin hEval
  let δ := U.dimSeq
  have hU_B : U.IsStrong B := gradedSubspace_isStrong_mono hBμ hU
  have hAH := hB.2 K N hN U hU_B
  have : IsDomain U.quotRing := hAH.2.1
  have : UniqueFactorizationMonoid U.quotRing := hAH.2.2.1
  have hU_trans : U.IsStrong (strengthTrans μStar (degBasisVec e d)) := by
    intro i
    exact isStrongSubspace_mono (le_trans (le_max_left _ _) (hmμ δ i)) (hU i)
  have ha_pos : 1 ≤ a_fn δ := Nat.succ_pos _
  rcases priority_core_dichotomy hN hk hd hde ha_pos hOS24 hB hμStar_asc
      hB_le_μStar hU_trans C hSimple hMin hEval with
    ⟨i, j, hij, hfd_sd, hdim_sd⟩ |
    ⟨H_lift, hH_hom, hH_mem, hU'_str, hU'_dim, hU'_pair⟩ |
    ⟨V, hVdim, hVhi, hVps⟩
  · -- Outcome (1)
    let X : QuotGradedSubspace U :=
      { piece := fun l =>
          Submodule.span K { q | q ∈ symmDiffSet (C.term i) (C.term j) ∧ IsQuotForm U (l.val + 1) q }
        isQuotForm := fun l r hr => by
          refine Submodule.span_induction (p := fun y _ => IsQuotForm U (l.val + 1) y) ?_ ?_ ?_ ?_ hr
          · intro y hy; exact hy.2
          · exact isQuotForm_zero_elem U _
          · intro x y _ _ hx hy; exact isQuotForm_add hx hy
          · intro c x _ hx; exact isQuotForm_smul c hx }
    have hX_dim : vecLe X.dimSeq (κ₁ δ) := by
      intro l
      dsimp only [QuotGradedSubspace.dimSeq, κ₁, vecLeDeg]
      split_ifs with hl
      · have hle : X.piece l ≤ Submodule.span K (symmDiffSet (C.term i) (C.term j)) :=
          Submodule.span_mono (fun _ h => h.1)
        exact le_trans (Submodule.finrank_mono hle) hdim_sd
      · have hbot : X.piece l = ⊥ := by
          rw [eq_bot_iff, Submodule.span_le]
          rintro q ⟨hqsd, hqhom⟩
          rcases irred_deg_of_dvd_term C (symmDiffSet_subset_irredSet C i j hqsd) with
            ⟨dq, _, hdqd, hqhom'⟩
          have hq0 := isQuotForm_eq_zero_of_ne U (by omega : dq ≠ l.val + 1) hqhom' hqhom
          exact absurd hq0 hqsd.1.ne_zero
        rw [hbot, finrank_bot]
    have hsd_sub_X : symmDiffSet (C.term i) (C.term j) ⊆ (X.subalgebra : Set U.quotRing) := by
      intro q hq
      rcases irred_deg_of_dvd_term C (symmDiffSet_subset_irredSet C i j hq) with
        ⟨dq, hdq1, hdqd, hqhom⟩
      refine Algebra.subset_adjoin (Submodule.mem_iSup_of_mem ⟨dq - 1, by omega⟩
        (Submodule.subset_span ⟨hq, ?_⟩))
      simpa [Nat.sub_add_cancel hdq1] using hqhom
    have hU_reg1 : U.IsStrong (regH G₁ (κ₁ δ)) := by
      intro l
      exact isStrongSubspace_mono (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hmμ δ l)) (hU l)
    have hreg1 := regPair_spec hG₁_asc (κ₁ δ)
    rcases hreg1.2.2.2.2 K N hN U (QuotGradedSubspace.bot U) X
        (bot_isLiftedStrong_of_isStrong hU_reg1) hX_dim with
      ⟨W, _, hW_str0, hX_le_W0, hW_dim0, _, _⟩
    have hbot_sup_piece : ∀ (Z : QuotGradedSubspace U) (l : Fin e),
        ((QuotGradedSubspace.bot U).sup Z).piece l = Z.piece l := by
      intro Z l; dsimp [QuotGradedSubspace.sup, QuotGradedSubspace.bot]; exact bot_sup_eq _
    have hW_str : W.IsLiftedStrong G₁ := by
      intro L hmap hdim
      exact hW_str0 L (fun l => by rw [hbot_sup_piece]; exact hmap l)
        (fun l => by rw [hbot_sup_piece]; exact hdim l)
    have hX_le_W : X.subalgebra ≤ W.subalgebra := by
      have h1 : ((QuotGradedSubspace.bot U).sup X).toSubmodule = X.toSubmodule := by
        dsimp only [QuotGradedSubspace.toSubmodule]; congr 1; funext l; exact hbot_sup_piece X l
      have h2 : ((QuotGradedSubspace.bot U).sup W).toSubmodule = W.toSubmodule := by
        dsimp only [QuotGradedSubspace.toSubmodule]; congr 1; funext l; exact hbot_sup_piece W l
      have h1' : ((QuotGradedSubspace.bot U).sup X).subalgebra = X.subalgebra := by
        dsimp only [QuotGradedSubspace.subalgebra]; rw [h1]
      have h2' : ((QuotGradedSubspace.bot U).sup W).subalgebra = W.subalgebra := by
        dsimp only [QuotGradedSubspace.subalgebra]; rw [h2]
      rwa [h1', h2'] at hX_le_W0
    have hW_dim : vecLe W.dimSeq (C₁ δ) := by
      have hbot_dim : vecAdd U.dimSeq (QuotGradedSubspace.bot U).dimSeq = δ := by
        funext l; dsimp [vecAdd, QuotGradedSubspace.dimSeq, QuotGradedSubspace.bot, δ]; simp
      rwa [hbot_dim] at hW_dim0
    rcases exists_basisLift U W with ⟨m, b, hm_eq⟩
    have hm_le : m ≤ m₁ δ := by
      rw [hm_eq]; exact vecNorm_mono hW_dim
    have hOS3a := hOS24.2.choose_spec.choose_spec.2.2.2.1
    have hG₁_AH : IsAHSufficient e G₁ :=
      isAHSufficient_of_le hB hG₁_asc (fun δ' l => le_trans (hB_le_μStar δ' l) (le_max_left _ _))
    have hk_sub_lt : k - 1 < k := by omega
    have hk_sub_ge : 2 ≤ k - 1 := by omega
    have hInd : ∀ (α : Fin m → K) (C' : QuotCircuit (gradedQuotSpace U b α) (k - 1) d),
        C'.IsSimple → C'.IsMinimal → C'.eval = 0 →
        FiniteDimensional K (Submodule.span K C'.irredSet) ∧
        Module.finrank K (Submodule.span K C'.irredSet) ≤ D₁' δ := by
      intro α C' hC's hC'm hC'e
      have hα := hOS3a K N e m hN he G₁ hG₁_AH U W b hW_str α
      have hUα_str : (gradedQuotSpace U b α).IsStrong (μ_lower ⟨k - 1, hk_sub_lt⟩ hk_sub_ge) := by
        refine gradedSubspace_isStrong_mono ?_ hα.1
        intro δ' l
        exact le_trans (hlower_le_μStar ⟨k - 1, hk_sub_lt⟩ hk_sub_ge δ' l) (le_max_left _ _)
      have hres := (hlower_spec ⟨k - 1, hk_sub_lt⟩ hk_sub_ge).2.2 K (N + 1) (by omega)
        (gradedQuotSpace U b α) C' hUα_str hC's hC'm hC'e
      refine ⟨hres.1, le_trans hres.2 ?_⟩
      have hdim_le : vecLe (gradedQuotSpace U b α).dimSeq (vecAdd δ (C₁ δ)) := by
        intro l; rw [hα.2.1 l]; exact Nat.add_le_add_left (hW_dim l) (δ l)
      exact le_trans (hlower_le_ξStar ⟨k - 1, hk_sub_lt⟩ hk_sub_ge _) (hξStar_mono _ _ hdim_le)
    have hmerge := general_quotient_merge hN hk hd hde hOS24 hGOS hB hμStar_asc hB_le_μStar b hW_str
      C hSimple hMin hEval hij (Set.Subset.trans hsd_sub_X hX_le_W) hInd
    refine ⟨hmerge.1, le_trans hmerge.2 (le_trans ?_ (le_trans (le_max_left _ _) (hxξ δ)))⟩
    dsimp only [x₁]
    have hpow1 : (1 + d) ^ (2 * m + 2) ≤ (1 + d) ^ (2 * m₁ δ + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hprod_le : (∏ l : Fin m, ((b.deg l).val + 1)) ≤ e ^ m₁ δ := by
      calc (∏ l : Fin m, ((b.deg l).val + 1))
          ≤ ∏ _l : Fin m, e := by gcongr with l _; exact (b.deg l).isLt
        _ = e ^ m := by simp
        _ ≤ e ^ m₁ δ := Nat.pow_le_pow_right he hm_le
    gcongr
  · -- Outcome (2)
    let U' := U.adjoinForm H_lift hH_hom
    let Φ := U.adjoinFormMap H_lift hH_hom
    have hU'_B : U'.IsStrong B := gradedSubspace_isStrong_mono hB_le_μStar hU'_str
    have hAH' := hB.2 K N hN U' hU'_B
    have : IsDomain U'.quotRing := hAH'.2.1
    have : UniqueFactorizationMonoid U'.quotRing := hAH'.2.2.1
    have hKill : ∃ l : Fin k, Φ (C.term l) = 0 := by
      rcases hH_mem with ⟨_, l, hl⟩
      exact ⟨l, (adjoinFormMap_eq_zero_iff hd hde U H_lift hH_hom (C.term l)).mpr hl⟩
    have hSurv : ∃ l : Fin k, Φ (C.term l) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hdvd_all : ∀ l : Fin k, U.quotMap H_lift ∣ C.term l :=
        fun l => (adjoinFormMap_eq_zero_iff hd hde U H_lift hH_hom (C.term l)).mp (hall l)
      exact hH_mem.1.not_isUnit (hSimple (U.quotMap H_lift) hdvd_all)
    let D := ξStar (vecAdd δ (degBasisVec e d))
    have hPair : ∀ i j : Fin k, i ≠ j → Φ (C.term i) ≠ 0 → Φ (C.term j) ≠ 0 →
        D < Module.finrank K (Submodule.span K (symmDiffSet (Φ (C.term i)) (Φ (C.term j)))) := by
      intro i j hij hi hj
      have h1 : D + 1 ≤ Module.finrank K
          (Submodule.span K (symmDiffSet (Φ (C.term i)) (Φ (C.term j)))) := hU'_pair i j hij hi hj
      omega
    rcases surviving_minimal_subcircuit Φ
        (fun m r hr => adjoinFormMap_isQuotForm U H_lift hH_hom hr)
        C hEval hKill hSurv hPair with
      ⟨r, C', hr3, hrk, hC's, hC'm, hC'e, hC'dim⟩
    have hr2 : 2 ≤ r := le_trans (by decide : 2 ≤ 3) hr3
    have hU'_r : U'.IsStrong (μ_lower ⟨r, hrk⟩ hr2) :=
      gradedSubspace_isStrong_mono (hlower_le_μStar ⟨r, hrk⟩ hr2) hU'_str
    have hres := (hlower_spec ⟨r, hrk⟩ hr2).2.2 K N hN U' C' hU'_r hC's hC'm hC'e
    have hleD : Module.finrank K (Submodule.span K C'.irredSet) ≤ D :=
      le_trans hres.2 (le_trans (hlower_le_ξStar ⟨r, hrk⟩ hr2 U'.dimSeq)
        (hξStar_mono U'.dimSeq (vecAdd δ (degBasisVec e d)) hU'_dim))
    omega
  · -- Outcome (3)
    by_cases hd2 : 2 ≤ d
    · have hV_le_κ₃ : vecLe V.dimSeq (κ₃ δ) := by
        intro l
        dsimp only [κ₃, vecLeDeg]
        split_ifs with hl
        · exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)) hVdim
        · have hbot := hVhi l (by omega)
          dsimp only [QuotGradedSubspace.dimSeq]
          rw [hbot, finrank_bot]
      have hG₃_base_asc : IsAscending (G₃_base hd2 δ) :=
        isAscending_strengthMax (hbs_spec hd2 δ).1 hB.1
      have hG₃_asc : IsAscending (G₃ hd2 δ) :=
        isAscending_strengthMax hG₃_base_asc hBsharp_asc
      have hU_reg3 : U.IsStrong (regH (G₃ hd2 δ) (κ₃ δ)) := by
        intro l
        have h1 : regH (G₃ hd2 δ) (κ₃ δ) δ l ≤ req₃ δ l := by simp [req₃, hd2]
        exact isStrongSubspace_mono (le_trans (le_trans h1 (le_trans (le_max_right _ _)
          (le_max_right _ _))) (hmμ δ l)) (hU l)
      have hreg3 := regPair_spec hG₃_asc (κ₃ δ)
      rcases hreg3.2.2.2.2 K N hN U (QuotGradedSubspace.bot U) V
          (bot_isLiftedStrong_of_isStrong hU_reg3) hV_le_κ₃ with
        ⟨W, _, hW_str0, hV_le_W0, hW_dim0, _, _⟩
      have hbot_sup_piece : ∀ (Z : QuotGradedSubspace U) (l : Fin e),
          ((QuotGradedSubspace.bot U).sup Z).piece l = Z.piece l := by
        intro Z l; dsimp [QuotGradedSubspace.sup, QuotGradedSubspace.bot]; exact bot_sup_eq _
      have hW_str : W.IsLiftedStrong (G₃ hd2 δ) := by
        intro L hmap hdim
        exact hW_str0 L (fun l => by rw [hbot_sup_piece]; exact hmap l)
          (fun l => by rw [hbot_sup_piece]; exact hdim l)
      have hV_le_W : V.subalgebra ≤ W.subalgebra := by
        have h1 : ((QuotGradedSubspace.bot U).sup V).toSubmodule = V.toSubmodule := by
          dsimp only [QuotGradedSubspace.toSubmodule]; congr 1; funext l; exact hbot_sup_piece V l
        have h2 : ((QuotGradedSubspace.bot U).sup W).toSubmodule = W.toSubmodule := by
          dsimp only [QuotGradedSubspace.toSubmodule]; congr 1; funext l; exact hbot_sup_piece W l
        have h1' : ((QuotGradedSubspace.bot U).sup V).subalgebra = V.subalgebra := by
          dsimp only [QuotGradedSubspace.subalgebra]; rw [h1]
        have h2' : ((QuotGradedSubspace.bot U).sup W).subalgebra = W.subalgebra := by
          dsimp only [QuotGradedSubspace.subalgebra]; rw [h2]
        rwa [h1', h2'] at hV_le_W0
      let C₃ := regC (G₃ hd2 δ) (κ₃ δ) δ
      have hW_dim : vecLe W.dimSeq C₃ := by
        have hbot_dim : vecAdd U.dimSeq (QuotGradedSubspace.bot U).dimSeq = δ := by
          funext l; dsimp [vecAdd, QuotGradedSubspace.dimSeq, QuotGradedSubspace.bot, δ]; simp
        rwa [hbot_dim] at hW_dim0
      rcases exists_basisLift U W with ⟨m, b, hm_eq⟩
      have hm_le : m ≤ vecNorm C₃ := by
        rw [hm_eq]; exact vecNorm_mono hW_dim
      have hOS3a := hOS24.2.choose_spec.choose_spec.2.2.2.1
      have hG₃_AH : IsAHSufficient e (G₃ hd2 δ) :=
        isAHSufficient_of_le hB hG₃_asc (fun δ' l => le_trans (le_max_right _ _) (le_max_left _ _))
      have hInd : ∀ (α : Fin m → K) (C' : QuotCircuit (gradedQuotSpace U b α) k d),
          C'.IsSimple → C'.IsMinimal → C'.eval = 0 →
          (∀ F ∈ C'.irredSet, IsQuotForm (gradedQuotSpace U b α) d F →
            HasQuotCollapse (gradedQuotSpace U b α) d (sStar_fn δ) F) →
          FiniteDimensional K (Submodule.span K C'.irredSet) ∧
          Module.finrank K (Submodule.span K C'.irredSet) ≤ ξ_bs_fn hd2 δ (vecAdd δ C₃) := by
        intro α C' hC's hC'm hC'e hC'col
        have hα := hOS3a K N e m hN he (G₃ hd2 δ) hG₃_AH U W b hW_str α
        have hUα_bs : (gradedQuotSpace U b α).IsStrong (μ_bs_fn hd2 δ) := by
          refine gradedSubspace_isStrong_mono ?_ hα.1
          intro δ' l
          exact le_trans (le_max_left _ _) (le_max_left _ _)
        have hres := (hbs_spec hd2 δ).2.2 K (N + 1) (by omega) (gradedQuotSpace U b α) C'
          hUα_bs hC's hC'm hC'e hC'col
        refine ⟨hres.1, le_trans hres.2 ?_⟩
        have hdim_le : vecLe (gradedQuotSpace U b α).dimSeq (vecAdd δ C₃) := by
          intro l; rw [hα.2.1 l]; exact Nat.add_le_add_left (hW_dim l) (δ l)
        exact (hbs_spec hd2 δ).2.1 _ _ hdim_le
      have hdrop := general_quotient_strength_drop hN (by omega) hd2 hde (hsStar_pos δ) hOS24 hGOS
        hB hG₃_base_asc (fun _ _ => le_max_right _ _) b hW_str C hSimple hMin hEval
        (fun F hF hFhom => psDistLt_mono_subalgebra hV_le_W (hVps F hF hFhom)) hInd
      refine ⟨hdrop.1, le_trans hdrop.2 (le_trans ?_ (le_trans (le_max_right _ _) (hxξ δ)))⟩
      dsimp only [x₃]
      simp only [hd2, ↓reduceDIte]
      have hpow1 : (1 + d) ^ (2 * m + 2) ≤ (1 + d) ^ (2 * vecNorm C₃ + 2) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hprod_le : (∏ l : Fin m, ((b.deg l).val + 1)) ≤ e ^ vecNorm C₃ := by
        calc (∏ l : Fin m, ((b.deg l).val + 1))
            ≤ ∏ _l : Fin m, e := by gcongr with l _; exact (b.deg l).isLt
          _ = e ^ m := by simp
          _ ≤ e ^ vecNorm C₃ := Nat.pow_le_pow_right he hm_le
      gcongr
    · -- `d = 1`: `PsDistLt 1 sStar F V` forces `F ∈ V.piece ⟨0, he⟩`
      have hd1 : d = 1 := by omega
      subst d
      have hirred_le : Submodule.span K C.irredSet ≤ V.piece ⟨0, he⟩ := by
        rw [Submodule.span_le]
        intro F hF
        rcases irred_deg_of_dvd_term C hF with ⟨dF, hdF1, hdFd, hFhom⟩
        have hdFeq : dF = 1 := by omega
        subst dF
        rcases hVps F hF hFhom with ⟨_, Q, hQmem, hQhom, hFQ | hcol⟩
        · rw [hFQ]
          exact mem_piece_zero_of_mem_subalgebra_deg_one he hVhi hQmem hQhom
        · have h0 := hasQuotCollapse_deg_one hcol
          rw [sub_eq_zero.mp h0]
          exact mem_piece_zero_of_mem_subalgebra_deg_one he hVhi hQmem hQhom
      have hfd_V0 : FiniteDimensional K (V.piece ⟨0, he⟩) := by
        rcases exists_basisLift U V with ⟨m, b, _⟩
        have hle : V.piece ⟨0, he⟩ ≤ V.toSubmodule := le_iSup V.piece ⟨0, he⟩
        rw [← b.span_eq] at hle
        have : FiniteDimensional K (Submodule.span K (Set.range (fun j => U.quotMap (b.poly j)))) :=
          FiniteDimensional.span_of_finite K (Set.finite_range _)
        exact Submodule.finiteDimensional_of_le hle
      refine ⟨Submodule.finiteDimensional_of_le hirred_le, ?_⟩
      have hle_g : Module.finrank K (Submodule.span K C.irredSet) ≤ g_fn δ := by
        calc Module.finrank K (Submodule.span K C.irredSet)
            ≤ V.dimSeq ⟨0, he⟩ := Submodule.finrank_mono hirred_le
          _ ≤ vecNorm V.dimSeq :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, he⟩ : Fin e))
          _ ≤ g_fn δ := hVdim
      have hx3_eq : x₃ δ = g_fn δ := by dsimp only [x₃]; simp only [hd2, ↓reduceDIte]
      exact le_trans hle_g (le_trans (le_of_eq hx3_eq.symm) (le_trans (le_max_right _ _) (hxξ δ)))

end Depth4RankBound
