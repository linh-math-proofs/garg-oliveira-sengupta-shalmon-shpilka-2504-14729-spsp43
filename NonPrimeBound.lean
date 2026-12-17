module

public import Defs
public import Common
public import Reduction
public import Regularization
public import StrongQuotients
public import DisjointBlocks
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# NonPrimeBound: Targeted-Quotient Factor Survival and Disjoint-Block Non-Prime Bound (`d ≤ 3`)

Formalizes Sections 6.1 (Theorem 6.1) and 6.2 (Theorem 6.6 for `2 ≤ d ≤ 3`) of the paper:
- `targeted_quotient_survival` (`Theorem 6.1`): on an irreducible hypersurface `Z(H)` (`H ∈ K[W]_d`),
  if `G ∈ (T'_i △ T'_j) \ K[W]` has `(H, G)R'` prime and satisfies the non-containment condition
  `(N)`, then for Zariski-general `γ ∈ Z(H)`, `φ_γ(T'_i), φ_γ(T'_j) ≠ 0`, `φ_γ(G) ∉ K[y]`, and
  every irreducible factor `Q ≁ y` of `φ_γ(G)` lies in `symmDiffSet (φ_γ T'_i) (φ_γ T'_j)`.
- `disjoint_block_nonprime_bound` (`Theorem 6.6`, `2 ≤ d ≤ 3`): for `A = K[z₁, X̃₁, ..., X̃_β]`,
  disjoint-block anchors `H̃_s ∈ K[z₁, X̃_s]_d \ (z₁)`, and weighted-homogeneous irreducible
  `P ∈ A[y]_m \ A_m` (`1 ≤ m ≤ d`, `2 ≤ d ≤ 3`), the number of `s ∈ Fin β` with `(H̃_s, P)A[y]`
  not prime is bounded by `cIB d` (completely independent of `β` and the number of variables).
-/

@[expose] public section

namespace Depth4RankBound

/-- Explicit constant `cIB d` for Theorem 6.6 at `2 ≤ d ≤ 3` (independent of `β` and `n'`). -/
def cIB (d : ℕ) : ℕ :=
  20 * d ^ 2

/-! ## Private Helpers for Theorem 6.1 (`targeted_quotient_survival`) -/

/-- `U.piece i` is finite-dimensional because it sits inside `homogeneousSubmodule (Fin N) K (i+1)`. -/
private lemma finiteDimensional_gradedSubspace_piece {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) (i : Fin e) : FiniteDimensional K (U.piece i) := by
  classical
  have hle : U.piece i ≤ MvPolynomial.homogeneousSubmodule (Fin N) K (i.val + 1) :=
    fun p hp => U.isHomogeneous i p hp
  have : FiniteDimensional K (MvPolynomial.homogeneousSubmodule (Fin N) K (i.val + 1)) := by
    let M : Finset (Fin N →₀ ℕ) :=
      (Fintype.piFinset fun _ : Fin N => Finset.range (i.val + 2)).image
        (Finsupp.equivFunOnFinite.symm)
    let S : Set (MvPolynomial (Fin N) K) :=
      (M.image (fun d => MvPolynomial.monomial d (1 : K)) : Finset (MvPolynomial (Fin N) K))
    have hspan : MvPolynomial.homogeneousSubmodule (Fin N) K (i.val + 1) ≤
        Submodule.span K S := by
      intro p hp
      rw [p.as_sum]
      refine Submodule.sum_mem _ fun d hd => ?_
      have hd_deg : d.sum (fun _ n => n) = i.val + 1 := by
        simpa [Finsupp.weight_apply, Finsupp.sum] using hp (MvPolynomial.mem_support_iff.mp hd)
      have hd_mem : d ∈ M := by
        refine Finset.mem_image.mpr ⟨d, ?_, by ext x; simp⟩
        rw [Fintype.mem_piFinset]
        intro x
        rw [Finset.mem_range]
        have hx : d x ≤ d.sum (fun _ n => n) := by
          simpa [Finsupp.sum_fintype] using
            (Finset.single_le_sum (f := fun y => d y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x))
        omega
      have hmon : MvPolynomial.monomial d (p.coeff d) =
          p.coeff d • MvPolynomial.monomial d (1 : K) := by
        simp [MvPolynomial.smul_monomial]
      rw [hmon]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨d, hd_mem, rfl⟩)
    have : FiniteDimensional K (Submodule.span K S) :=
      FiniteDimensional.span_of_finite K (Set.toFinite S)
    exact Submodule.finiteDimensional_of_le hspan
  exact Submodule.finiteDimensional_of_le hle

/-- If `W` has a `BasisLift` and is `B`-lifted strong over `U'` (`B` ascending), then `U'` is
`B`-strong. -/
private lemma gradedSubspace_isStrong_of_liftedStrong {K : Type} [Field K] {N e m : ℕ}
    {U' : GradedSubspace K N e} {W : QuotGradedSubspace U'} (b : BasisLift W m)
    {B : StrengthFn e} (hB_asc : IsAscending B) (hW : W.IsLiftedStrong B) :
    U'.IsStrong B := by
  let L : GradedSubspace K N e :=
    { piece := fun i => Submodule.span K { F | ∃ j : Fin m, b.deg j = i ∧ F = b.poly j }
      isHomogeneous := fun i F hF => by
        have hle : Submodule.span K { G | ∃ j : Fin m, b.deg j = i ∧ G = b.poly j } ≤
            MvPolynomial.homogeneousSubmodule (Fin N) K (i.val + 1) := by
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨j, hj, rfl⟩
          exact hj ▸ b.isHomogeneous j
        exact hle hF }
  have hmap : ∀ i, Submodule.map U'.quotMap.toLinearMap (L.piece i) = W.piece i := by
    intro i
    apply le_antisymm
    · rintro _ ⟨F, hF, rfl⟩
      have hle : L.piece i ≤ Submodule.comap U'.quotMap.toLinearMap (W.piece i) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨j, hj, rfl⟩
        exact hj ▸ b.mem_piece j
      exact hle hF
    · intro r hr
      have hr_sub : r ∈ W.toSubmodule := Submodule.mem_iSup_of_mem i hr
      rw [← b.span_eq, Finsupp.mem_span_range_iff_exists_finsupp] at hr_sub
      rcases hr_sub with ⟨c, rfl⟩
      have hhom := (isQuotForm_iff_quotHomogComp U' (i.val + 1) _).mp (W.isQuotForm i _ hr)
      rw [← hhom]
      have hsum : quotHomogComp U' (i.val + 1)
          (c.sum fun j a => a • U'.quotMap (b.poly j)) =
          c.sum fun j a => if b.deg j = i then a • U'.quotMap (b.poly j) else 0 := by
        rw [Finsupp.sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [LinearMap.map_smul]
        by_cases hji : b.deg j = i
        · subst hji
          simp only [ite_true]
          rw [(isQuotForm_iff_quotHomogComp U' ((b.deg j).val + 1) _).mp
            (W.isQuotForm (b.deg j) _ (b.mem_piece j))]
        · simp only [hji, ite_false]
          have hne : (i.val + 1) ≠ ((b.deg j).val + 1) := fun h => hji (Fin.ext (by omega))
          have hz : quotHomogComp U' (i.val + 1) (U'.quotMap (b.poly j)) = 0 := by
            rw [quotHomogComp_quotMap, MvPolynomial.homogeneousComponent_of_mem (b.isHomogeneous j),
              ite_eq_right (fun h => absurd h hne), map_zero]
          rw [hz, smul_zero]
      rw [hsum]
      refine ⟨c.sum fun j a => if b.deg j = i then a • b.poly j else 0, ?_, ?_⟩
      · refine Submodule.sum_mem _ fun j _ => ?_
        dsimp only
        split_ifs with hji
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hji, rfl⟩)
        · exact Submodule.zero_mem _
      · rw [Finsupp.sum, Finsupp.sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
  have hdim : ∀ i, Module.finrank K (L.piece i) = Module.finrank K (W.piece i) := by
    intro i
    rw [← hmap i]
    have hinj : Set.InjOn U'.quotMap.toLinearMap (L.piece i) := by
      intro x hx y hy hxy
      have hsub : x - y ∈ L.piece i := Submodule.sub_mem _ hx hy
      have hz : U'.quotMap (x - y) = 0 := by
        simpa [map_sub, sub_eq_zero] using hxy
      -- Express `x - y` as a linear combination of `b.poly j` with `b.deg j = i`
      let S_i : Set (MvPolynomial (Fin N) K) :=
        Set.range (fun j : {j : Fin m // b.deg j = i} => b.poly j.1)
      have hS_eq : { F | ∃ j : Fin m, b.deg j = i ∧ F = b.poly j } = S_i := by
        ext F; simp [S_i, eq_comm]
      have hmem : x - y ∈ Submodule.span K S_i := hS_eq ▸ hsub
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
      rcases hmem with ⟨c, hc⟩
      have hlin : (Finsupp.embDomain ⟨Subtype.val, Subtype.val_injective⟩ c).linearCombination K
          (fun j => U'.quotMap (b.poly j)) = 0 := by
        rw [Finsupp.linearCombination_embDomain]
        change (c.sum fun j a => a • U'.quotMap (b.poly j.1)) = 0
        have : U'.quotMap (c.sum fun j a => a • b.poly j.1) = 0 := hc.symm ▸ hz
        simpa [Finsupp.sum, map_sum] using this
      have hc0 := linearIndependent_iff.mp b.linIndep _ hlin
      have hc0' : c = 0 := by
        ext j
        have h1 := Finsupp.embDomain_apply ⟨Subtype.val, Subtype.val_injective⟩ c j.1
        have hex : ∃ a : {k : Fin m // b.deg k = i},
            (⟨Subtype.val, Subtype.val_injective⟩ : {k : Fin m // b.deg k = i} ↪ Fin m) a = j.1 :=
          ⟨j, rfl⟩
        rw [dif_pos hex] at h1
        have heq_j : hex.choose = j := Subtype.val_injective hex.choose_spec
        rw [heq_j, hc0, Finsupp.coe_zero, Pi.zero_apply] at h1
        exact h1.symm
      rw [hc0', Finsupp.sum_zero_index] at hc
      exact sub_eq_zero.mp hc.symm
    have hker : LinearMap.ker (U'.quotMap.toLinearMap.domRestrict (L.piece i)) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro ⟨x, hx⟩ h0
      apply Subtype.ext
      exact hinj hx (Submodule.zero_mem _) (by simpa using h0)
    have hrange : LinearMap.range (U'.quotMap.toLinearMap.domRestrict (L.piece i)) =
        Submodule.map U'.quotMap.toLinearMap (L.piece i) := by
      ext y; simp [Submodule.mem_map]
    rw [← hrange]
    exact (LinearEquiv.ofInjective _ (LinearMap.ker_eq_bot.mp hker)).finrank_eq
  have hSup : (U'.sup L).IsStrong B := hW L hmap hdim
  intro i
  have : FiniteDimensional K ((U'.sup L).piece i) :=
    finiteDimensional_gradedSubspace_piece (U'.sup L) i
  have hle_dim : ∀ j, U'.dimSeq j ≤ (U'.sup L).dimSeq j := fun j => by
    have : FiniteDimensional K ((U'.sup L).piece j) :=
      finiteDimensional_gradedSubspace_piece (U'.sup L) j
    exact Submodule.finrank_mono le_sup_left
  have hmono := isStrongSubspace_mono (hB_asc U'.dimSeq (U'.sup L).dimSeq hle_dim i) (hSup i)
  exact ⟨fun F hF => U'.isHomogeneous i F hF,
    fun F hF hne => hmono.2 F (Submodule.mem_sup_left hF) hne⟩

/-- `W.toSubmodule ⊓ X.toSubmodule = ⊥` whenever `W.Disjoint X`. -/
private lemma quotGradedSubspace_toSubmodule_inf_eq_bot {K : Type} [Field K] {N e : ℕ}
    {U' : GradedSubspace K N e} {W X : QuotGradedSubspace U'} (hDisj : W.Disjoint X) :
    W.toSubmodule ⊓ X.toSubmodule = ⊥ := by
  rw [eq_bot_iff]
  intro r ⟨hrW, hrX⟩
  rw [Submodule.mem_bot]
  have hcomp : ∀ i : Fin e, quotHomogComp U' (i.val + 1) r = 0 := by
    intro i
    have hmemW : quotHomogComp U' (i.val + 1) r ∈ W.piece i := by
      change r ∈ ⨆ j : Fin e, W.piece j at hrW
      refine Submodule.iSup_induction (motive := fun y => quotHomogComp U' (i.val + 1) y ∈ W.piece i)
        (p := W.piece) hrW ?_ ?_ ?_
      · intro j y hy
        by_cases hji : j = i
        · subst hji
          rw [(isQuotForm_iff_quotHomogComp U' (j.val + 1) y).mp (W.isQuotForm j y hy)]
          exact hy
        · rcases W.isQuotForm j y hy with ⟨F, hF, rfl⟩
          have hne : i.val + 1 ≠ j.val + 1 := fun h => hji (Fin.ext (by omega))
          rw [quotHomogComp_quotMap, MvPolynomial.homogeneousComponent_of_mem hF,
          ite_eq_right (fun h => absurd h hne), map_zero]
          exact Submodule.zero_mem _
      · simp
      · intro a b ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
    have hmemX : quotHomogComp U' (i.val + 1) r ∈ X.piece i := by
      change r ∈ ⨆ j : Fin e, X.piece j at hrX
      refine Submodule.iSup_induction (motive := fun y => quotHomogComp U' (i.val + 1) y ∈ X.piece i)
        (p := X.piece) hrX ?_ ?_ ?_
      · intro j y hy
        by_cases hji : j = i
        · subst hji
          rw [(isQuotForm_iff_quotHomogComp U' (j.val + 1) y).mp (X.isQuotForm j y hy)]
          exact hy
        · rcases X.isQuotForm j y hy with ⟨F, hF, rfl⟩
          have hne : i.val + 1 ≠ j.val + 1 := fun h => hji (Fin.ext (by omega))
          rw [quotHomogComp_quotMap, MvPolynomial.homogeneousComponent_of_mem hF,
          ite_eq_right (fun h => absurd h hne), map_zero]
          exact Submodule.zero_mem _
      · simp
      · intro a b ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
    have hmem : quotHomogComp U' (i.val + 1) r ∈ W.piece i ⊓ X.piece i := ⟨hmemW, hmemX⟩
    rw [hDisj i, Submodule.mem_bot] at hmem
    exact hmem
  -- `r ∈ W.toSubmodule` equals the sum of its degree `i.val + 1` homogeneous components
  have hsum : r = ∑ i : Fin e, quotHomogComp U' (i.val + 1) r := by
    change r ∈ ⨆ j : Fin e, W.piece j at hrW
    refine Submodule.iSup_induction (motive := fun y => y = ∑ i : Fin e, quotHomogComp U' (i.val + 1) y)
      (p := W.piece) hrW ?_ ?_ ?_
    · intro j y hy
      rw [Finset.sum_eq_single j]
      · exact ((isQuotForm_iff_quotHomogComp U' (j.val + 1) y).mp (W.isQuotForm j y hy)).symm
      · intro i _ hij
        rcases W.isQuotForm j y hy with ⟨F, hF, rfl⟩
        have hne : i.val + 1 ≠ j.val + 1 := fun h => hij (Fin.ext (by omega))
        rw [quotHomogComp_quotMap, MvPolynomial.homogeneousComponent_of_mem hF,
          ite_eq_right (fun h => absurd h hne), map_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · simp
    · intro a b ha hb
      simp_rw [map_add, Finset.sum_add_distrib]
      rw [← ha, ← hb]
  rw [hsum]
  exact Finset.sum_eq_zero fun i _ => hcomp i

/-- Assemble a `BasisLift` for `W.sup X'` from `b : BasisLift W m`, `bX : BasisLift X' b_len`,
and `W.Disjoint X'`. -/
private noncomputable def basisLift_sup {K : Type} [Field K] {N e m b_len : ℕ}
    {U' : GradedSubspace K N e} {W X' : QuotGradedSubspace U'}
    (b : BasisLift W m) (bX : BasisLift X' b_len) (hDisj : W.Disjoint X') :
    BasisLift (W.sup X') (m + b_len) where
  poly := Sum.elim b.poly bX.poly ∘ finSumFinEquiv.symm
  deg := Sum.elim b.deg bX.deg ∘ finSumFinEquiv.symm
  isHomogeneous j := by
    cases h : finSumFinEquiv.symm j with
    | inl i => simpa [h] using b.isHomogeneous i
    | inr i => simpa [h] using bX.isHomogeneous i
  mem_piece j := by
    cases h : finSumFinEquiv.symm j with
    | inl i => simpa [h, QuotGradedSubspace.sup] using Submodule.mem_sup_left (b.mem_piece i)
    | inr i => simpa [h, QuotGradedSubspace.sup] using Submodule.mem_sup_right (bX.mem_piece i)
  linIndep := by
    have hSum : LinearIndependent K
        (Sum.elim (fun i => U'.quotMap (b.poly i)) (fun i => U'.quotMap (bX.poly i))) := by
      refine LinearIndependent.sum_type b.linIndep bX.linIndep ?_
      rw [b.span_eq, bX.span_eq, disjoint_iff]
      exact quotGradedSubspace_toSubmodule_inf_eq_bot hDisj
    have heq : (fun j => U'.quotMap ((Sum.elim b.poly bX.poly ∘ finSumFinEquiv.symm) j)) =
        (Sum.elim (fun i => U'.quotMap (b.poly i)) (fun i => U'.quotMap (bX.poly i))) ∘
          finSumFinEquiv.symm := by
      ext j; simp only [Function.comp_apply]; cases finSumFinEquiv.symm j <;> rfl
    rw [heq]
    exact hSum.comp _ finSumFinEquiv.symm.injective
  span_eq := by
    have hrange : Set.range (fun j => U'.quotMap ((Sum.elim b.poly bX.poly ∘ finSumFinEquiv.symm) j)) =
        Set.range (fun i => U'.quotMap (b.poly i)) ∪ Set.range (fun i => U'.quotMap (bX.poly i)) := by
      ext x
      constructor
      · rintro ⟨j, rfl⟩
        cases h : finSumFinEquiv.symm j with
        | inl i => left; exact ⟨i, by simp [h]⟩
        | inr i => right; exact ⟨i, by simp [h]⟩
      · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · exact ⟨finSumFinEquiv (Sum.inl i), by simp⟩
        · exact ⟨finSumFinEquiv (Sum.inr i), by simp⟩
    rw [hrange, Submodule.span_union, b.span_eq, bX.span_eq]
    simp only [QuotGradedSubspace.toSubmodule, QuotGradedSubspace.sup, iSup_sup_eq]

/-- Build a `B1`-hull `V = W ⊔ X'` over `W` containing up to two forms `F₁, F₂` of degrees
`1 ≤ d₁, d₂ ≤ d`. -/
private lemma exists_hull_two_forms {K : Type} [Field K] [CharZero K]
    {N e d m d₁ d₂ : ℕ} (hN : 1 ≤ N) (hd₁ : 1 ≤ d₁) (hd₁d : d₁ ≤ d)
    (hd₂ : 1 ≤ d₂) (hd₂d : d₂ ≤ d) (hde : d ≤ e)
    {B1 : StrengthFn e} (hB1_asc : IsAscending B1)
    {U' : GradedSubspace K N e} {W : QuotGradedSubspace U'}
    (hW : W.IsLiftedStrong (regH B1 (vecLeDeg e d 2)))
    {F₁ F₂ : U'.quotRing} (hF₁ : IsQuotForm U' d₁ F₁) (hF₂ : IsQuotForm U' d₂ F₂) :
    ∃ (X' : QuotGradedSubspace U') (b_len : ℕ) (bX : BasisLift X' b_len),
      W.Disjoint X' ∧
      (W.sup X').IsLiftedStrong B1 ∧
      F₁ ∈ (W.sup X').subalgebra ∧
      F₂ ∈ (W.sup X').subalgebra := by
  let X : QuotGradedSubspace U' :=
    { piece := fun i =>
        Submodule.span K { F | (F = F₁ ∧ d₁ = i.val + 1) ∨ (F = F₂ ∧ d₂ = i.val + 1) }
      isQuotForm := fun i r hr => by
        refine Submodule.span_induction (p := fun y _ => IsQuotForm U' (i.val + 1) y)
          ?_ ?_ ?_ ?_ hr
        · rintro _ (⟨rfl, hd1⟩ | ⟨rfl, hd2⟩)
          · exact hd1 ▸ hF₁
          · exact hd2 ▸ hF₂
        · exact ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, map_zero _⟩
        · intro a b _ _ ha hb
          rcases ha with ⟨Fa, hFa, hFa_eq⟩; rcases hb with ⟨Fb, hFb, hFb_eq⟩
          exact ⟨Fa + Fb, hFa.add hFb, by rw [map_add, hFa_eq, hFb_eq]⟩
        · intro c a _ ha
          rcases ha with ⟨Fa, hFa, hFa_eq⟩
          refine ⟨MvPolynomial.C c * Fa, ?_, by
            rw [map_mul, hFa_eq, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← Algebra.smul_def]⟩
          simpa using (MvPolynomial.isHomogeneous_C (Fin N) c).mul hFa }
  have hX_dim : vecLe X.dimSeq (vecLeDeg e d 2) := by
    classical
    intro i
    simp only [QuotGradedSubspace.dimSeq, vecLeDeg]
    split_ifs with hi
    · have hsub : { F : U'.quotRing | (F = F₁ ∧ d₁ = i.val + 1) ∨ (F = F₂ ∧ d₂ = i.val + 1) } ⊆
          (({F₁, F₂} : Finset U'.quotRing) : Set U'.quotRing) := by
        intro F hF
        rcases hF with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      have hle : X.piece i ≤ Submodule.span K (({F₁, F₂} : Finset U'.quotRing) : Set U'.quotRing) :=
        Submodule.span_mono hsub
      calc Module.finrank K (X.piece i)
          ≤ Module.finrank K (Submodule.span K (({F₁, F₂} : Finset U'.quotRing) : Set U'.quotRing)) :=
            Submodule.finrank_mono hle
        _ ≤ ({F₁, F₂} : Finset U'.quotRing).card := by
            simpa using finrank_span_le_card (({F₁, F₂} : Finset U'.quotRing) : Set U'.quotRing)
        _ ≤ 2 := Finset.card_le_two
    · have hempty : { F : U'.quotRing | (F = F₁ ∧ d₁ = i.val + 1) ∨ (F = F₂ ∧ d₂ = i.val + 1) } = ∅ := by
        ext F; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_or, not_and]
        exact ⟨fun _ h => hi (h ▸ hd₁d), fun _ h => hi (h ▸ hd₂d)⟩
      change Module.finrank K (Submodule.span K _) ≤ 0
      rw [hempty, Submodule.span_empty, finrank_bot]
  have hreg := (regPair_spec hB1_asc (vecLeDeg e d 2)).2.2.2.2 K N hN U' W X hW hX_dim
  rcases hreg with ⟨X', hDisj, hStrong, hSub, _, _, _⟩
  rcases exists_basisLift U' X' with ⟨b_len, bX, _⟩
  refine ⟨X', b_len, bX, hDisj, hStrong, ?_, ?_⟩
  · refine hSub (Algebra.subset_adjoin ?_)
    refine Submodule.mem_iSup_of_mem ⟨d₁ - 1, by omega⟩ (Submodule.mem_sup_right ?_)
    exact Submodule.subset_span (Or.inl ⟨rfl, (Nat.sub_add_cancel hd₁).symm⟩)
  · refine hSub (Algebra.subset_adjoin ?_)
    refine Submodule.mem_iSup_of_mem ⟨d₂ - 1, by omega⟩ (Submodule.mem_sup_right ?_)
    exact Submodule.subset_span (Or.inr ⟨rfl, (Nat.sub_add_cancel hd₂).symm⟩)

/-- Image of a basis element `w_i = U'.quotMap (b.poly i)` under `gradedQuotMap U' b γ`. -/
private lemma gradedQuotMap_basis {K : Type} [Field K] {N e m : ℕ}
    {U' : GradedSubspace K N e} {W : QuotGradedSubspace U'} (b : BasisLift W m)
    (γ : Fin m → K) (i : Fin m) :
    gradedQuotMap U' b γ (U'.quotMap (b.poly i)) =
      algebraMap K _ (γ i) * (gradedQuotVar U' b γ) ^ ((b.deg i).val + 1) := by
  have hmem : MvPolynomial.rename Fin.castSucc (b.poly i) -
      MvPolynomial.C (γ i) * (MvPolynomial.X (Fin.last N)) ^ ((b.deg i).val + 1) ∈
      (gradedQuotSpace U' b γ).ideal := by
    refine Ideal.subset_span (Submodule.mem_iSup_of_mem (b.deg i) (Submodule.mem_sup_right ?_))
    exact Submodule.subset_span ⟨i, rfl, rfl⟩
  have h0 : (gradedQuotSpace U' b γ).quotMap
      (MvPolynomial.rename Fin.castSucc (b.poly i) -
       MvPolynomial.C (γ i) * (MvPolynomial.X (Fin.last N)) ^ ((b.deg i).val + 1)) = 0 := by
    rw [GradedSubspace.quotMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact hmem
  rw [map_sub, sub_eq_zero] at h0
  have hlhs : gradedQuotMap U' b γ (U'.quotMap (b.poly i)) =
      (gradedQuotSpace U' b γ).quotMap (MvPolynomial.rename Fin.castSucc (b.poly i)) := rfl
  rw [hlhs, h0]
  simp [gradedQuotVar, map_mul, map_pow]

/-- Weighted-homogeneous polynomial in `K[w_1, ..., w_m]` evaluates under `gradedQuotMap U' b γ`
to `(eval γ P) * y ^ k`. -/
private lemma gradedQuotMap_aeval_weightedHomog {K : Type} [Field K] {N e m k : ℕ}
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
    map_prod, map_pow, gradedQuotMap_basis, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    AlgHom.commutes]
  rw [Finset.prod_pow_eq_pow_sum]
  have hsum : ∑ x ∈ d.support, ((b.deg x).val + 1) * d x = k := by
    rw [← hdeg, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun x _ => Nat.mul_comm _ _
  rw [hsum]
  ring

/-- If `AlgebraicIndependent K f` with homogeneous forms `f j` of degree `w j` and
`IsQuotForm U' dF (aeval f P)`, then `P` is weighted-homogeneous of weight `dF`. -/
private lemma isWeightedHomogeneous_of_aeval_isQuotForm {K : Type} [Field K] {N e dF : ℕ}
    {ι : Type*} {U' : GradedSubspace K N e} {f : ι → U'.quotRing} {w : ι → ℕ}
    (hf_ind : AlgebraicIndependent K f)
    (hf_hom : ∀ j, IsQuotForm U' (w j) (f j))
    (P : MvPolynomial ι K) (hP : IsQuotForm U' dF (MvPolynomial.aeval f P)) :
    P.IsWeightedHomogeneous w dF := by
  have haeval_hom : ∀ k (q : MvPolynomial ι K), q.IsWeightedHomogeneous w k →
      IsQuotForm U' k (MvPolynomial.aeval f q) := by
    intro k q hq
    rw [q.as_sum, map_sum]
    have hzero : IsQuotForm U' k (0 : U'.quotRing) :=
      ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, map_zero _⟩
    have hadd : ∀ a b, IsQuotForm U' k a → IsQuotForm U' k b → IsQuotForm U' k (a + b) := by
      rintro a b ⟨Fa, hFa, rfl⟩ ⟨Fb, hFb, rfl⟩; exact ⟨Fa + Fb, hFa.add hFb, map_add _ _ _⟩
    refine Finset.sum_induction (fun d => MvPolynomial.aeval f (MvPolynomial.monomial d (q.coeff d)))
      (IsQuotForm U' k) hadd hzero fun d hd => ?_
    have hdeg : Finsupp.weight w d = k := hq (MvPolynomial.mem_support_iff.mp hd)
    rw [MvPolynomial.aeval_monomial, Finsupp.prod]
    have hprod : ∀ s : Finset ι, IsQuotForm U' (∑ x ∈ s, d x * w x) (∏ x ∈ s, f x ^ d x) := by
      intro s
      classical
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
    refine ⟨MvPolynomial.C (q.coeff d) * Fp, ?_, by
      rw [map_mul, hFp_eq]; rfl⟩
    simpa using (MvPolynomial.isHomogeneous_C (Fin N) (q.coeff d)).mul hFp
  have hcomp_eq : MvPolynomial.aeval f (MvPolynomial.weightedHomogeneousComponent w dF P) =
      MvPolynomial.aeval f P := by
    classical
    have h1 := (isQuotForm_iff_quotHomogComp U' dF _).mp hP
    rw [← h1]
    have hwhc : MvPolynomial.weightedHomogeneousComponent w dF P =
        ∑ d ∈ P.support, if Finsupp.weight w d = dF then MvPolynomial.monomial d (P.coeff d) else 0 := by
      ext d
      rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_sum]
      simp_rw [apply_ite (fun q : MvPolynomial ι K => q.coeff d)]
      by_cases hd : d ∈ P.support
      · rw [Finset.sum_eq_single d]
        · split_ifs <;> simp
        · intro b _ hbd; split_ifs <;> simp [hbd]
        · intro h; exact absurd hd h
      · rw [MvPolynomial.notMem_support_iff.mp hd, ite_self]
        symm
        refine Finset.sum_eq_zero fun b hb => ?_
        have hbd : b ≠ d := fun h => hd (h ▸ hb)
        split_ifs <;> simp [hbd]
    rw [hwhc]
    conv_rhs => rw [P.as_sum]
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hmon_hom : IsQuotForm U' (Finsupp.weight w d)
        (MvPolynomial.aeval f (MvPolynomial.monomial d (P.coeff d))) :=
      haeval_hom (Finsupp.weight w d) _ (MvPolynomial.isWeightedHomogeneous_monomial w d _ rfl)
    split_ifs with hwd
    · rw [hwd] at hmon_hom
      exact ((isQuotForm_iff_quotHomogComp U' dF _).mp hmon_hom).symm
    · rw [map_zero]
      rcases hmon_hom with ⟨Fm, hFm, hFm_eq⟩
      rw [← hFm_eq, quotHomogComp_quotMap, MvPolynomial.homogeneousComponent_of_mem hFm,
        ite_eq_right (fun h => absurd h.symm hwd), map_zero]
  have hPeq : MvPolynomial.weightedHomogeneousComponent w dF P = P :=
    (algebraicIndependent_iff_injective_aeval.mp hf_ind) hcomp_eq
  rw [← hPeq]
  exact MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous dF P

/-- Evaluation map `K[w, v] →ₐ[K] K[y, v]` sending `w_i ↦ γ_i y^{deg w_i}` and `v_j ↦ v_j`. -/
private noncomputable def evalPolyOnQuot {K : Type} [Field K] {N e m b_len : ℕ}
    {U' : GradedSubspace K N e} {W : QuotGradedSubspace U'} (b : BasisLift W m)
    (γ : Fin m → K) :
    MvPolynomial (Fin m ⊕ Fin b_len) K →ₐ[K] MvPolynomial (Option (Fin b_len)) K :=
  MvPolynomial.aeval (Sum.elim
    (fun i => MvPolynomial.C (γ i) * (MvPolynomial.X none) ^ ((b.deg i).val + 1))
    (fun j => MvPolynomial.X (some j)))

/-- Compatibility of `gradedQuotMap` with `evalPolyOnQuot`. -/
private lemma gradedQuotMap_aeval_sum {K : Type} [Field K] {N e m b_len : ℕ}
    {U' : GradedSubspace K N e} {W : QuotGradedSubspace U'} (b : BasisLift W m)
    (v : Fin b_len → U'.quotRing) (γ : Fin m → K)
    (P : MvPolynomial (Fin m ⊕ Fin b_len) K) :
    gradedQuotMap U' b γ (MvPolynomial.aeval (Sum.elim (fun i => U'.quotMap (b.poly i)) v) P) =
      MvPolynomial.aeval (Option.elim' (gradedQuotVar U' b γ) (fun j => gradedQuotMap U' b γ (v j)))
        (evalPolyOnQuot b γ P) := by
  have hcomp :
      (gradedQuotMap U' b γ).comp (MvPolynomial.aeval (Sum.elim (fun i => U'.quotMap (b.poly i)) v)) =
      (MvPolynomial.aeval (Option.elim' (gradedQuotVar U' b γ) (fun j => gradedQuotMap U' b γ (v j)))).comp
        (evalPolyOnQuot b γ) := by
    apply MvPolynomial.algHom_ext
    rintro (i | j)
    · simp [evalPolyOnQuot, gradedQuotMap_basis]
    · simp [evalPolyOnQuot]
  exact AlgHom.congr_fun hcomp P

/-- Specialization `y ↦ 1` of `evalPolyOnQuot b γ P` equals direct `w ↦ γ` evaluation of `P`. -/
private lemma eval_y1_evalPolyOnQuot {K : Type} [Field K] {N e m b_len : ℕ}
    {U' : GradedSubspace K N e} {W : QuotGradedSubspace U'} (b : BasisLift W m)
    (γ : Fin m → K) (P : MvPolynomial (Fin m ⊕ Fin b_len) K)
    (α : Fin b_len →₀ ℕ) :
    (MvPolynomial.aeval (Option.elim' (1 : MvPolynomial (Fin b_len) K) MvPolynomial.X)
        (evalPolyOnQuot b γ P)).coeff α =
    MvPolynomial.eval γ (((MvPolynomial.sumAlgEquiv K (Fin b_len) (Fin m))
      (MvPolynomial.rename (Equiv.sumComm _ _) P)).coeff α) := by
  have hhom :
      (MvPolynomial.aeval (Option.elim' (1 : MvPolynomial (Fin b_len) K) MvPolynomial.X)).comp
        (evalPolyOnQuot b γ) =
      (MvPolynomial.mapAlgHom (MvPolynomial.aeval γ)).comp
        ((MvPolynomial.sumAlgEquiv K (Fin b_len) (Fin m)).toAlgHom.comp
          (MvPolynomial.rename (Equiv.sumComm (Fin m) (Fin b_len)))) := by
    apply MvPolynomial.algHom_ext
    rintro (i | j)
    · simp [evalPolyOnQuot, MvPolynomial.sumAlgEquiv_X_inr]
    · simp [evalPolyOnQuot, MvPolynomial.sumAlgEquiv_X_inl]
  have heq := AlgHom.congr_fun hhom P
  have := congrArg (fun p => p.coeff α) heq
  simpa [MvPolynomial.coeff_map, MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using this


/-- Clearing denominators in `FractionRing R` for a `MvPolynomial σ (FractionRing R)`. -/
private lemma mvPoly_clear_denom {R : Type*} [CommRing R] [IsDomain R] {σ : Type*}
    (p : MvPolynomial σ (FractionRing R)) :
    ∃ (s : R) (p' : MvPolynomial σ R), s ≠ 0 ∧
      MvPolynomial.C (algebraMap R (FractionRing R) s) * p =
        MvPolynomial.map (algebraMap R (FractionRing R)) p' := by
  classical
  have hterm : ∀ d ∈ p.support, ∃ (s : R) (a : R), s ≠ 0 ∧
      algebraMap R (FractionRing R) s * p.coeff d = algebraMap R (FractionRing R) a := by
    intro d _
    rcases IsLocalization.mk'_surjective (nonZeroDivisors R) (p.coeff d) with ⟨⟨a, s⟩, h⟩
    refine ⟨s.1, a, mem_nonZeroDivisors_iff_ne_zero.mp s.2, ?_⟩
    dsimp only at h
    rw [← h, IsLocalization.mk'_spec']
  choose s_fn a_fn hs_ne h_eq using hterm
  let S : R := ∏ d ∈ p.support.attach, s_fn d.1 d.2
  have hS_ne : S ≠ 0 := Finset.prod_ne_zero_iff.mpr fun d _ => hs_ne d.1 d.2
  let p' : MvPolynomial σ R :=
    ∑ d ∈ p.support.attach,
      MvPolynomial.monomial d.1
        ((∏ e ∈ p.support.attach.erase d, s_fn e.1 e.2) * a_fn d.1 d.2)
  refine ⟨S, p', hS_ne, ?_⟩
  conv_lhs => rw [p.as_sum, Finset.mul_sum]
  rw [map_sum]
  rw [← Finset.sum_attach p.support]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.map_monomial, MvPolynomial.C_mul_monomial]
  congr 1
  have hS_split : S = (∏ e ∈ p.support.attach.erase d, s_fn e.1 e.2) * s_fn d.1 d.2 :=
    (Finset.prod_erase_mul p.support.attach (fun e => s_fn e.1 e.2) (Finset.mem_attach _ d)).symm
  rw [hS_split, map_mul, mul_assoc, h_eq d.1 d.2, map_mul]

/-- Clearing denominators in `FractionRing R` for a univariate `Polynomial (FractionRing R)`. -/
private lemma poly_clear_denom {R : Type*} [CommRing R] [IsDomain R]
    (p : Polynomial (FractionRing R)) :
    ∃ (s : R) (p' : Polynomial R), s ≠ 0 ∧
      Polynomial.C (algebraMap R (FractionRing R) s) * p =
        Polynomial.map (algebraMap R (FractionRing R)) p' := by
  classical
  have hterm : ∀ d ∈ p.support, ∃ (s : R) (a : R), s ≠ 0 ∧
      algebraMap R (FractionRing R) s * p.coeff d = algebraMap R (FractionRing R) a := by
    intro d _
    rcases IsLocalization.mk'_surjective (nonZeroDivisors R) (p.coeff d) with ⟨⟨a, s⟩, h⟩
    refine ⟨s.1, a, mem_nonZeroDivisors_iff_ne_zero.mp s.2, ?_⟩
    dsimp only at h
    rw [← h, IsLocalization.mk'_spec']
  choose s_fn a_fn hs_ne h_eq using hterm
  let S : R := ∏ d ∈ p.support.attach, s_fn d.1 d.2
  have hS_ne : S ≠ 0 := Finset.prod_ne_zero_iff.mpr fun d _ => hs_ne d.1 d.2
  let p' : Polynomial R :=
    ∑ d ∈ p.support.attach,
      Polynomial.monomial d.1
        ((∏ e ∈ p.support.attach.erase d, s_fn e.1 e.2) * a_fn d.1 d.2)
  refine ⟨S, p', hS_ne, ?_⟩
  conv_lhs => rw [p.as_sum_support, Finset.mul_sum]
  rw [Polynomial.map_sum]
  rw [← Finset.sum_attach p.support]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Polynomial.map_monomial, Polynomial.C_mul_monomial]
  congr 1
  have hS_split : S = (∏ e ∈ p.support.attach.erase d, s_fn e.1 e.2) * s_fn d.1 d.2 :=
    (Finset.prod_erase_mul p.support.attach (fun e => s_fn e.1 e.2) (Finset.mem_attach _ d)).symm
  rw [hS_split, map_mul, mul_assoc, h_eq d.1 d.2, map_mul]

/-- Evaluating `Finsupp.mapDomain f a` at `f x` when `f` is injective. -/
private lemma mapDomain_apply_inj {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (a : α →₀ ℕ) (x : α) : a.mapDomain f (f x) = a x := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add g₁ g₂ ih₁ ih₂ => simp [Finsupp.mapDomain_add, ih₁, ih₂]
  | single y n =>
    rw [Finsupp.mapDomain_single, Finsupp.single_apply, Finsupp.single_apply]
    simp [hf.eq_iff]

/-- Evaluating `Finsupp.mapDomain f a` at a point `y` outside the range of `f` gives `0`. -/
private lemma mapDomain_apply_ne {α β : Type*} {f : α → β} (a : α →₀ ℕ) {y : β}
    (hy : ∀ x, f x ≠ y) : a.mapDomain f y = 0 := by
  classical
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add g₁ g₂ ih₁ ih₂ => simp [Finsupp.mapDomain_add, ih₁, ih₂]
  | single x n =>
    rw [Finsupp.mapDomain_single, Finsupp.single_apply, if_neg (hy x)]

/-- Helper equivalence isolating one coordinate `l : σ` from `{x : σ // x ≠ l}`. -/
private def optionSubtypeNeEquiv {σ : Type*} [DecidableEq σ] (l : σ) :
    Option {x : σ // x ≠ l} ≃ σ where
  toFun o := match o with | none => l | some x => x.1
  invFun x := if hx : x = l then none else some ⟨x, hx⟩
  left_inv o := by cases o with | none => simp | some x => simp [x.2]
  right_inv x := by by_cases hx : x = l <;> simp [hx]

/-- Coefficient formula for isolating variable `l` via `optionSubtypeNeEquiv l` and
`MvPolynomial.optionEquivLeft`. -/
private lemma optionEquivLeft_rename_coeff {R : Type*} [CommRing R] {σ : Type*} [DecidableEq σ]
    (l : σ) (p : MvPolynomial σ R) (n : ℕ) (β : {x : σ // x ≠ l} →₀ ℕ) :
    (((MvPolynomial.optionEquivLeft R {x : σ // x ≠ l})
        (MvPolynomial.rename (optionSubtypeNeEquiv l).symm p)).coeff n).coeff β =
      p.coeff ((Finsupp.optionElim n β).mapDomain (optionSubtypeNeEquiv l)) := by
  rw [MvPolynomial.optionEquivLeft_coeff_coeff]
  have harg : Finsupp.optionElim n β =
      ((Finsupp.optionElim n β).mapDomain (optionSubtypeNeEquiv l)).mapDomain
        (optionSubtypeNeEquiv l).symm := by
    rw [← Finsupp.mapDomain_comp]
    have hcomp : (⇑(optionSubtypeNeEquiv l).symm ∘ ⇑(optionSubtypeNeEquiv l)) = id :=
      funext (optionSubtypeNeEquiv l).left_inv
    simp [hcomp]
  conv_lhs => rw [harg]
  exact MvPolynomial.coeff_rename_mapDomain _ (optionSubtypeNeEquiv l).symm.injective _ _

/-- Coefficient formula at an exponent `α : σ →₀ ℕ` via `optionEquivLeft`. -/
private lemma optionEquivLeft_rename_coeff_at {R : Type*} [CommRing R] {σ : Type*} [DecidableEq σ]
    (l : σ) (p : MvPolynomial σ R) (α : σ →₀ ℕ) :
    (((MvPolynomial.optionEquivLeft R {x : σ // x ≠ l})
        (MvPolynomial.rename (optionSubtypeNeEquiv l).symm p)).coeff (α l)).coeff
      (α.comapDomain Subtype.val Subtype.val_injective.injOn) = p.coeff α := by
  rw [optionEquivLeft_rename_coeff]
  congr 1
  ext x
  by_cases hxl : x = l
  · subst hxl
    have h1 := mapDomain_apply_inj (optionSubtypeNeEquiv x).injective
      (Finsupp.optionElim (α x) (α.comapDomain Subtype.val Subtype.val_injective.injOn)) none
    simpa [optionSubtypeNeEquiv] using h1
  · have h1 := mapDomain_apply_inj (optionSubtypeNeEquiv l).injective
      (Finsupp.optionElim (α l) (α.comapDomain Subtype.val Subtype.val_injective.injOn))
      (some ⟨x, hxl⟩)
    simpa [optionSubtypeNeEquiv] using h1

/-- If `g ∣ h` in `MvPolynomial σ R` (over a domain `R`) with `h ≠ 0` and `h.degreeOf l = 0`,
then `g.degreeOf l = 0`. -/
private lemma mvPoly_degreeOf_eq_zero_of_dvd {R : Type*} [CommRing R] [IsDomain R] {σ : Type*}
    [DecidableEq σ] {g h : MvPolynomial σ R} (hdvd : g ∣ h) (hh : h ≠ 0) (l : σ)
    (hl : h.degreeOf l = 0) : g.degreeOf l = 0 := by
  rcases hdvd with ⟨q, hq⟩
  have hg : g ≠ 0 := fun h0 => hh (by rw [hq, h0, zero_mul])
  have hq0 : q ≠ 0 := fun h0 => hh (by rw [hq, h0, mul_zero])
  let φ : MvPolynomial σ R ≃ₐ[R] Polynomial (MvPolynomial {x : σ // x ≠ l} R) :=
    (MvPolynomial.renameEquiv R (optionSubtypeNeEquiv l).symm).trans
      (MvPolynomial.optionEquivLeft R {x : σ // x ≠ l})
  have hφ_h0 : (φ h).natDegree = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    ext β
    rw [AddMonoidAlgebra.coeff_zero]
    change (((MvPolynomial.optionEquivLeft R {x : σ // x ≠ l})
      (MvPolynomial.rename (optionSubtypeNeEquiv l).symm h)).coeff n).coeff β = 0
    rw [optionEquivLeft_rename_coeff]
    by_contra hne
    have hαl : ((Finsupp.optionElim n β).mapDomain (optionSubtypeNeEquiv l)) l = n := by
      have h1 := mapDomain_apply_inj (optionSubtypeNeEquiv l).injective
        (Finsupp.optionElim n β) none
      simpa [optionSubtypeNeEquiv] using h1
    have hle : ((Finsupp.optionElim n β).mapDomain (optionSubtypeNeEquiv l)) l ≤ h.degreeOf l := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun m : σ →₀ ℕ => m l) (MvPolynomial.mem_support_iff.mpr hne)
    omega
  have hφ_g_ne : φ g ≠ 0 := fun h0 => hg (φ.injective (by simpa using h0))
  have hφ_q_ne : φ q ≠ 0 := fun h0 => hq0 (φ.injective (by simpa using h0))
  have hφ_g0 : (φ g).natDegree = 0 := by
    have hmul : φ h = φ g * φ q := by rw [hq, map_mul]
    have hdeg := congrArg Polynomial.natDegree hmul
    rw [hφ_h0, Polynomial.natDegree_mul hφ_g_ne hφ_q_ne] at hdeg
    omega
  rw [MvPolynomial.degreeOf_eq_sup]
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro α hα
  by_contra hpos
  have hc0 : (φ g).coeff (α l) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hc := congrArg (fun p : MvPolynomial {x : σ // x ≠ l} R =>
    p.coeff (α.comapDomain Subtype.val Subtype.val_injective.injOn)) hc0
  rw [AddMonoidAlgebra.coeff_zero] at hc
  change (((MvPolynomial.optionEquivLeft R {x : σ // x ≠ l})
    (MvPolynomial.rename (optionSubtypeNeEquiv l).symm g)).coeff (α l)).coeff
      (α.comapDomain Subtype.val Subtype.val_injective.injOn) = 0 at hc
  rw [optionEquivLeft_rename_coeff_at] at hc
  exact (MvPolynomial.mem_support_iff.mp hα) hc

/-- Passing from `MvPolynomial σ R` to `MvPolynomial σ (FractionRing R)` preserves primality
and non-divisibility for any nonconstant prime `G_R`. -/
private lemma prime_map_fractionRing_mvPoly {R : Type*} [CommRing R] [IsDomain R] {σ : Type*}
    [DecidableEq σ] {G_R F_R : MvPolynomial σ R} (hGR_prime : Prime G_R)
    (hGR_nonconst : ∃ α : σ →₀ ℕ, α ≠ 0 ∧ G_R.coeff α ≠ 0)
    (hFR_ndvd : ¬ G_R ∣ F_R) :
    let ι := MvPolynomial.map (algebraMap R (FractionRing R))
    Prime (ι G_R) ∧ ¬ (ι G_R ∣ ι F_R) := by
  intro ι
  have hι_inj : Function.Injective ι :=
    MvPolynomial.map_injective _ (IsFractionRing.injective R (FractionRing R))
  have hGK_ne : ι G_R ≠ 0 := fun h0 => hGR_prime.ne_zero (hι_inj (by simpa using h0))
  have hGK_nunit : ¬ IsUnit (ι G_R) := by
    intro hu
    rcases hGR_nonconst with ⟨α, hα0, hα⟩
    have hGα : (ι G_R).coeff α ≠ 0 := by
      rw [MvPolynomial.coeff_map]
      intro h0
      exact hα (IsFractionRing.injective R (FractionRing R) (by simpa using h0))
    have hex_x : ∃ x : σ, α x ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hα0 (Finsupp.ext hall)
    rcases hex_x with ⟨x, hx⟩
    have hdeg0 : (ι G_R).degreeOf x = 0 :=
      mvPoly_degreeOf_eq_zero_of_dvd hu.dvd one_ne_zero x (by simp)
    have hle : α x ≤ (ι G_R).degreeOf x := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun m : σ →₀ ℕ => m x) (MvPolynomial.mem_support_iff.mpr hGα)
    omega
  have hGR_ndvd_C : ∀ s : R, s ≠ 0 → ¬ (G_R ∣ MvPolynomial.C s) := by
    intro s hs ⟨q, hq⟩
    have h1 : ι G_R * ι q = MvPolynomial.C (algebraMap R (FractionRing R) s) := by
      simpa [ι, map_mul, MvPolynomial.map_C] using congrArg ι hq.symm
    have hsK : algebraMap R (FractionRing R) s ≠ 0 :=
      fun h0 => hs (IsFractionRing.injective R (FractionRing R) (by simpa using h0))
    have hunit : IsUnit (MvPolynomial.C (algebraMap R (FractionRing R) s) :
        MvPolynomial σ (FractionRing R)) :=
      (isUnit_iff_ne_zero.mpr hsK).map MvPolynomial.C
    exact hGK_nunit (isUnit_of_mul_isUnit_left (h1.symm ▸ hunit))
  have hGK_prime : Prime (ι G_R) := by
    refine ⟨hGK_ne, hGK_nunit, fun a b ⟨c, hc⟩ => ?_⟩
    rcases mvPoly_clear_denom a with ⟨sa, a', hsa, ha'⟩
    rcases mvPoly_clear_denom b with ⟨sb, b', hsb, hb'⟩
    rcases mvPoly_clear_denom c with ⟨sc, c', hsc, hc'⟩
    have hmul : ι (MvPolynomial.C sc * (a' * b')) =
        ι (MvPolynomial.C (sa * sb) * (G_R * c')) := by
      simp only [ι, map_mul, MvPolynomial.map_C]
      rw [← ha', ← hb', ← hc']
      have h1 : MvPolynomial.C (algebraMap R (FractionRing R) sc) *
            ((MvPolynomial.C (algebraMap R (FractionRing R) sa) * a) *
              (MvPolynomial.C (algebraMap R (FractionRing R) sb) * b)) =
          MvPolynomial.C (algebraMap R (FractionRing R) sa) *
            MvPolynomial.C (algebraMap R (FractionRing R) sb) *
            (MvPolynomial.C (algebraMap R (FractionRing R) sc) * (a * b)) := by ring
      rw [h1, hc]
      simp only [ι]
      ring
    have hR : MvPolynomial.C sc * (a' * b') = MvPolynomial.C (sa * sb) * (G_R * c') :=
      hι_inj hmul
    rcases hGR_prime.dvd_or_dvd ⟨MvPolynomial.C (sa * sb) * c', by rw [hR]; ring⟩ with
        hsc_dvd | hab_dvd
    · exact absurd hsc_dvd (hGR_ndvd_C sc hsc)
    · rcases hGR_prime.dvd_or_dvd hab_dvd with ⟨q, hq⟩ | ⟨q, hq⟩
      · left
        have hsaK : algebraMap R (FractionRing R) sa ≠ 0 :=
          fun h0 => hsa (IsFractionRing.injective R (FractionRing R) (by simpa using h0))
        refine ⟨MvPolynomial.C (algebraMap R (FractionRing R) sa)⁻¹ * ι q, ?_⟩
        have h1 : MvPolynomial.C (algebraMap R (FractionRing R) sa) * a = ι G_R * ι q := by
          rw [ha', hq, map_mul]
        calc a = MvPolynomial.C (algebraMap R (FractionRing R) sa)⁻¹ *
                (MvPolynomial.C (algebraMap R (FractionRing R) sa) * a) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hsaK, map_one, one_mul]
          _ = ι G_R * (MvPolynomial.C (algebraMap R (FractionRing R) sa)⁻¹ * ι q) := by
              rw [h1]; ring
      · right
        have hsbK : algebraMap R (FractionRing R) sb ≠ 0 :=
          fun h0 => hsb (IsFractionRing.injective R (FractionRing R) (by simpa using h0))
        refine ⟨MvPolynomial.C (algebraMap R (FractionRing R) sb)⁻¹ * ι q, ?_⟩
        have h1 : MvPolynomial.C (algebraMap R (FractionRing R) sb) * b = ι G_R * ι q := by
          rw [hb', hq, map_mul]
        calc b = MvPolynomial.C (algebraMap R (FractionRing R) sb)⁻¹ *
                (MvPolynomial.C (algebraMap R (FractionRing R) sb) * b) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hsbK, map_one, one_mul]
          _ = ι G_R * (MvPolynomial.C (algebraMap R (FractionRing R) sb)⁻¹ * ι q) := by
              rw [h1]; ring
  have hGK_ndvd : ¬ (ι G_R ∣ ι F_R) := by
    rintro ⟨c, hc⟩
    rcases mvPoly_clear_denom c with ⟨sc, c', hsc, hc'⟩
    have hmul : ι (MvPolynomial.C sc * F_R) = ι (G_R * c') := by
      simp only [ι, map_mul, MvPolynomial.map_C]
      rw [← hc']
      change MvPolynomial.C (algebraMap R (FractionRing R) sc) * ι F_R =
        ι G_R * (MvPolynomial.C (algebraMap R (FractionRing R) sc) * c)
      rw [hc]
      ring
    have hR : MvPolynomial.C sc * F_R = G_R * c' := hι_inj hmul
    rcases hGR_prime.dvd_or_dvd ⟨c', hR⟩ with hsc_dvd | hF_dvd
    · exact absurd hsc_dvd (hGR_ndvd_C sc hsc)
    · exact hFR_ndvd hF_dvd
  exact ⟨hGK_prime, hGK_ndvd⟩

/-- Passing from `Polynomial R` to `Polynomial (FractionRing R)` preserves primality and
non-divisibility for any positive-degree prime `g_S`. -/
private lemma prime_map_fractionRing_poly {R : Type*} [CommRing R] [IsDomain R]
    {g_S f_S : Polynomial R} (hgS_prime : Prime g_S) (hgS_pos : 0 < g_S.natDegree)
    (hfS_ndvd : ¬ g_S ∣ f_S) :
    let ι := Polynomial.map (algebraMap R (FractionRing R))
    Prime (ι g_S) ∧ ¬ (ι g_S ∣ ι f_S) := by
  intro ι
  have hι_inj : Function.Injective ι :=
    Polynomial.map_injective _ (IsFractionRing.injective R (FractionRing R))
  have hgS_ndvd_C : ∀ s : R, s ≠ 0 → ¬ (g_S ∣ Polynomial.C s) := by
    intro s hs ⟨q, hq⟩
    have hq_ne : q ≠ 0 := fun h0 => hs (Polynomial.C_eq_zero.mp (by simpa [h0] using hq))
    have hdeg := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hgS_prime.ne_zero hq_ne] at hdeg
    omega
  have hgu_ne : ι g_S ≠ 0 := fun h0 =>
    hgS_prime.ne_zero (hι_inj (by rw [h0]; exact (Polynomial.map_zero _).symm))
  have hgu_deg : (ι g_S).natDegree = g_S.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R (FractionRing R)) g_S
  have hgu_nunit : ¬ IsUnit (ι g_S) := by
    intro hu
    have hdeg0 : (ι g_S).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  have hgu_prime : Prime (ι g_S) := by
    refine ⟨hgu_ne, hgu_nunit, fun a b ⟨c, hc⟩ => ?_⟩
    rcases poly_clear_denom a with ⟨sa, a', hsa, ha'⟩
    rcases poly_clear_denom b with ⟨sb, b', hsb, hb'⟩
    rcases poly_clear_denom c with ⟨sc, c', hsc, hc'⟩
    have hmul : ι (Polynomial.C sc * (a' * b')) =
        ι (Polynomial.C (sa * sb) * (g_S * c')) := by
      simp only [ι, Polynomial.map_mul, Polynomial.map_C]
      rw [← ha', ← hb', ← hc']
      have h1 : Polynomial.C (algebraMap R (FractionRing R) sc) *
            ((Polynomial.C (algebraMap R (FractionRing R) sa) * a) *
              (Polynomial.C (algebraMap R (FractionRing R) sb) * b)) =
          Polynomial.C (algebraMap R (FractionRing R) sa) *
            Polynomial.C (algebraMap R (FractionRing R) sb) *
            (Polynomial.C (algebraMap R (FractionRing R) sc) * (a * b)) := by ring
      rw [h1, hc]
      simp only [ι, map_mul]
      ring
    have hS : Polynomial.C sc * (a' * b') = Polynomial.C (sa * sb) * (g_S * c') := hι_inj hmul
    rcases hgS_prime.dvd_or_dvd ⟨Polynomial.C (sa * sb) * c', by rw [hS]; ring⟩ with
        hsc_dvd | hab_dvd
    · exact absurd hsc_dvd (hgS_ndvd_C sc hsc)
    · rcases hgS_prime.dvd_or_dvd hab_dvd with ⟨q, hq⟩ | ⟨q, hq⟩
      · left
        have hsaL : algebraMap R (FractionRing R) sa ≠ 0 :=
          fun h0 => hsa (IsFractionRing.injective R (FractionRing R) (by simpa using h0))
        refine ⟨Polynomial.C (algebraMap R (FractionRing R) sa)⁻¹ * ι q, ?_⟩
        have h1 : Polynomial.C (algebraMap R (FractionRing R) sa) * a = ι g_S * ι q := by
          rw [ha', hq, Polynomial.map_mul]
        calc a = Polynomial.C (algebraMap R (FractionRing R) sa)⁻¹ *
                (Polynomial.C (algebraMap R (FractionRing R) sa) * a) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hsaL, map_one, one_mul]
          _ = ι g_S * (Polynomial.C (algebraMap R (FractionRing R) sa)⁻¹ * ι q) := by
              rw [h1]; ring
      · right
        have hsbL : algebraMap R (FractionRing R) sb ≠ 0 :=
          fun h0 => hsb (IsFractionRing.injective R (FractionRing R) (by simpa using h0))
        refine ⟨Polynomial.C (algebraMap R (FractionRing R) sb)⁻¹ * ι q, ?_⟩
        have h1 : Polynomial.C (algebraMap R (FractionRing R) sb) * b = ι g_S * ι q := by
          rw [hb', hq, Polynomial.map_mul]
        calc b = Polynomial.C (algebraMap R (FractionRing R) sb)⁻¹ *
                (Polynomial.C (algebraMap R (FractionRing R) sb) * b) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hsbL, map_one, one_mul]
          _ = ι g_S * (Polynomial.C (algebraMap R (FractionRing R) sb)⁻¹ * ι q) := by
              rw [h1]; ring
  have hgu_ndvd : ¬ (ι g_S ∣ ι f_S) := by
    rintro ⟨c, hc⟩
    rcases poly_clear_denom c with ⟨sc, c', hsc, hc'⟩
    have hmul : ι (Polynomial.C sc * f_S) = ι (g_S * c') := by
      simp only [ι, Polynomial.map_mul, Polynomial.map_C]
      rw [← hc']
      change Polynomial.C (algebraMap R (FractionRing R) sc) * ι f_S =
        ι g_S * (Polynomial.C (algebraMap R (FractionRing R) sc) * c)
      rw [hc]
      ring
    have hS : Polynomial.C sc * f_S = g_S * c' := hι_inj hmul
    rcases hgS_prime.dvd_or_dvd ⟨c', hS⟩ with hsc_dvd | hf_dvd
    · exact absurd hsc_dvd (hgS_ndvd_C sc hsc)
    · exact hfS_ndvd hf_dvd
  exact ⟨hgu_prime, hgu_ndvd⟩

/-- Coefficient formula for `sumAlgEquiv ∘ rename sumComm` on `MvPolynomial (Fin m ⊕ Fin b_len) K`. -/
private lemma sumAlgEquiv_sumComm_coeff {K : Type} [Field K] {m b_len : ℕ}
    (q : MvPolynomial (Fin m ⊕ Fin b_len) K) (α : Fin b_len →₀ ℕ) (β : Fin m →₀ ℕ) :
    (((MvPolynomial.sumAlgEquiv K (Fin b_len) (Fin m))
      (MvPolynomial.rename (Equiv.sumComm (Fin m) (Fin b_len)) q)).coeff α).coeff β =
      q.coeff (β.mapDomain Sum.inl + α.mapDomain Sum.inr) := by
  let sw : MvPolynomial (Fin m ⊕ Fin b_len) K →ₐ[K]
      MvPolynomial (Fin b_len) (MvPolynomial (Fin m) K) :=
    (MvPolynomial.sumAlgEquiv K (Fin b_len) (Fin m)).toAlgHom.comp
      (MvPolynomial.rename (R := K) (Equiv.sumComm (Fin m) (Fin b_len)))
  change ((sw q).coeff α).coeff β = q.coeff (β.mapDomain Sum.inl + α.mapDomain Sum.inr)
  induction q using MvPolynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih₁, ih₂]
  | monomial d c =>
    let dW : Fin m →₀ ℕ := d.comapDomain Sum.inl Sum.inl_injective.injOn
    let dX : Fin b_len →₀ ℕ := d.comapDomain Sum.inr Sum.inr_injective.injOn
    have hd_split : d = dW.mapDomain Sum.inl + dX.mapDomain Sum.inr := by
      ext (i | k)
      · simp [dW, dX, mapDomain_apply_inj Sum.inl_injective,
          mapDomain_apply_ne dX (fun _ => Sum.inr_ne_inl)]
      · simp [dW, dX, mapDomain_apply_inj Sum.inr_injective,
          mapDomain_apply_ne dW (fun _ => Sum.inl_ne_inr)]
    have hsw_mon : sw (MvPolynomial.monomial d c) =
        MvPolynomial.monomial dX (MvPolynomial.monomial dW c) := by
      have h1 : MvPolynomial.monomial d c =
          MvPolynomial.C c *
            (∏ i ∈ dW.support, (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin m ⊕ Fin b_len) K) ^ dW i) *
            (∏ k ∈ dX.support, (MvPolynomial.X (Sum.inr k) : MvPolynomial (Fin m ⊕ Fin b_len) K) ^ dX k) := by
        rw [hd_split, MvPolynomial.monomial_eq,
          Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
          Finsupp.prod_mapDomain_index_inj Sum.inl_injective,
          Finsupp.prod_mapDomain_index_inj Sum.inr_injective]
        simp only [Finsupp.prod, mul_assoc]
      rw [h1, map_mul, map_mul, map_prod, map_prod]
      have hC : sw (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c) := by
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
        rfl
      have hL : ∀ i, sw (MvPolynomial.X (Sum.inl i)) = MvPolynomial.C (MvPolynomial.X i) := by
        intro i; simp [sw, MvPolynomial.sumAlgEquiv_X_inr]
      have hR : ∀ k, sw (MvPolynomial.X (Sum.inr k)) = MvPolynomial.X k := by
        intro k; simp [sw, MvPolynomial.sumAlgEquiv_X_inl]
      simp_rw [map_pow, hL, hR, ← map_pow, ← map_prod, hC, ← map_mul]
      rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, Finsupp.prod, Finsupp.prod]
    rw [hsw_mon, MvPolynomial.coeff_monomial]
    by_cases hX : dX = α
    · subst hX
      rw [if_pos rfl, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hiff : d = β.mapDomain Sum.inl + dX.mapDomain Sum.inr ↔ dW = β := by
        constructor
        · intro heq
          ext i
          have h := congrArg (fun f => f (Sum.inl i)) heq
          rw [hd_split] at h
          simpa [mapDomain_apply_inj Sum.inl_injective,
            mapDomain_apply_ne dX (fun _ => Sum.inr_ne_inl)] using h
        · intro heq
          rw [hd_split, heq]
      by_cases hW : dW = β
      · rw [if_pos hW, if_pos (hiff.mpr hW)]
      · rw [if_neg hW, if_neg (fun h => hW (hiff.mp h))]
    · rw [ite_eq_right (fun h => absurd h hX), AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_monomial]
      have hne : d ≠ β.mapDomain Sum.inl + α.mapDomain Sum.inr := by
        intro heq
        apply hX
        ext k
        have h := congrArg (fun f => f (Sum.inr k)) heq
        rw [hd_split] at h
        simpa [mapDomain_apply_inj Sum.inr_injective,
          mapDomain_apply_ne dW (fun _ => Sum.inl_ne_inr),
          mapDomain_apply_ne β (fun _ => Sum.inl_ne_inr)] using h
      rw [ite_eq_right (fun h => absurd h hne)]
      rfl

/-- Elimination modulo an irreducible `H_poly ∈ K[W]`: if `(H_poly, P_G)` is prime in `K[W, X]`,
`P_F ∉ (H_poly, P_G)`, and `P_G` has a nonconstant `X`-coefficient outside `(H_poly)`, then for
each `j : Fin b_len` there exist `A_j, B_j, D_j` with `A_j * P_G + B_j * P_F ≡ D_j (mod H_poly)`,
`D_j.degreeOf (Sum.inr j) = 0`, and `D_j ∉ (H_poly)`. -/
private lemma coprime_elim_mod_H {K : Type} [Field K] {m b_len : ℕ}
    (H_poly : MvPolynomial (Fin m) K) (hH_irred : Irreducible H_poly)
    (P_G P_F : MvPolynomial (Fin m ⊕ Fin b_len) K)
    (hI_prime : (Ideal.span ({MvPolynomial.rename Sum.inl H_poly, P_G} : Set _)).IsPrime)
    (hF_notmem : P_F ∉ Ideal.span ({MvPolynomial.rename Sum.inl H_poly, P_G} : Set _))
    (hG_notW : ∃ α : Fin b_len →₀ ℕ, α ≠ 0 ∧
      ((MvPolynomial.sumAlgEquiv K (Fin b_len) (Fin m))
        (MvPolynomial.rename (Equiv.sumComm _ _) P_G)).coeff α ∉
        Ideal.span ({H_poly} : Set (MvPolynomial (Fin m) K)))
    (j : Fin b_len) :
    ∃ A_j B_j D_j : MvPolynomial (Fin m ⊕ Fin b_len) K,
      A_j * P_G + B_j * P_F - D_j ∈ Ideal.span ({MvPolynomial.rename Sum.inl H_poly} : Set _) ∧
      D_j.degreeOf (Sum.inr j) = 0 ∧
      D_j ∉ Ideal.span ({MvPolynomial.rename Sum.inl H_poly} : Set _) := by
  classical
  let I_H : Ideal (MvPolynomial (Fin m) K) := Ideal.span {H_poly}
  have hIH_prime : I_H.IsPrime := (Ideal.span_singleton_prime hH_irred.ne_zero).mpr hH_irred.prime
  let R_H := MvPolynomial (Fin m) K ⧸ I_H
  have : IsDomain R_H := Ideal.Quotient.isDomain I_H
  let K_H := FractionRing R_H
  let sw : MvPolynomial (Fin m ⊕ Fin b_len) K ≃ₐ[K]
      MvPolynomial (Fin b_len) (MvPolynomial (Fin m) K) :=
    (MvPolynomial.renameEquiv K (Equiv.sumComm (Fin m) (Fin b_len))).trans
      (MvPolynomial.sumAlgEquiv K (Fin b_len) (Fin m))
  let π : MvPolynomial (Fin m ⊕ Fin b_len) K →+* MvPolynomial (Fin b_len) R_H :=
    (MvPolynomial.map (Ideal.Quotient.mk I_H)).comp sw.toRingHom
  have hπ_surj : Function.Surjective π :=
    (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective).comp sw.surjective
  have hsw_H : sw (MvPolynomial.rename Sum.inl H_poly) = MvPolynomial.C H_poly := by
    have hall : ∀ p : MvPolynomial (Fin m) K, sw (MvPolynomial.rename Sum.inl p) = MvPolynomial.C p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        rw [MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
        rfl
      | add p q ihp ihq => rw [map_add, map_add, ihp, ihq, map_add]
      | mul_X p i ihp =>
        rw [map_mul, map_mul, ihp, MvPolynomial.rename_X, map_mul]
        congr 1
        simp [sw, MvPolynomial.sumAlgEquiv_X_inr]
    exact hall H_poly
  have hker_π : RingHom.ker π = Ideal.span ({MvPolynomial.rename Sum.inl H_poly} : Set _) := by
    apply le_antisymm
    · intro p hp
      have hp0 : MvPolynomial.map (Ideal.Quotient.mk I_H) (sw p) = 0 := hp
      have hdiv : ∀ α : Fin b_len →₀ ℕ, ∃ r : MvPolynomial (Fin m) K, (sw p).coeff α = H_poly * r := by
        intro α
        have h1 : (MvPolynomial.map (Ideal.Quotient.mk I_H) (sw p)).coeff α = 0 := by
          rw [hp0]; rfl
        rw [MvPolynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] at h1
        exact Ideal.mem_span_singleton.mp h1
      choose r hr using hdiv
      let q : MvPolynomial (Fin b_len) (MvPolynomial (Fin m) K) :=
        ∑ α ∈ (sw p).support, MvPolynomial.monomial α (r α)
      have hsw_eq : sw p = MvPolynomial.C H_poly * q := by
        conv_lhs => rw [(sw p).as_sum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [MvPolynomial.C_mul_monomial, ← hr α]
      have hp_eq : p = MvPolynomial.rename Sum.inl H_poly * sw.symm q := by
        apply sw.injective
        rw [map_mul, hsw_H, sw.apply_symm_apply, hsw_eq]
      exact Ideal.mem_span_singleton.mpr ⟨sw.symm q, hp_eq⟩
    · rw [Ideal.span_le]
      rintro _ rfl
      change MvPolynomial.map (Ideal.Quotient.mk I_H) (sw (MvPolynomial.rename Sum.inl H_poly)) = 0
      rw [hsw_H, MvPolynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl),
        map_zero]
  let G_R : MvPolynomial (Fin b_len) R_H := π P_G
  let F_R : MvPolynomial (Fin b_len) R_H := π P_F
  have hGR_span : Ideal.map π (Ideal.span ({MvPolynomial.rename Sum.inl H_poly, P_G} : Set _)) =
      Ideal.span ({G_R} : Set _) := by
    rw [Ideal.map_span, Set.image_pair]
    have hH0 : π (MvPolynomial.rename Sum.inl H_poly) = 0 := by
      rw [← RingHom.mem_ker, hker_π]
      exact Ideal.subset_span rfl
    rw [hH0]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · exact Ideal.zero_mem _
      · exact Ideal.subset_span rfl
    · exact Ideal.span_mono (by intro x hx; exact Or.inr hx)
  have hker_le : RingHom.ker π ≤ Ideal.span ({MvPolynomial.rename Sum.inl H_poly, P_G} : Set _) := by
    rw [hker_π]
    exact Ideal.span_mono (by intro x hx; exact Or.inl hx)
  have hGR_ideal_prime : (Ideal.span ({G_R} : Set _)).IsPrime := by
    rw [← hGR_span]
    exact Ideal.map_isPrime_of_surjective hπ_surj hker_le
  have hGR_nonconst : ∃ α : Fin b_len →₀ ℕ, α ≠ 0 ∧ G_R.coeff α ≠ 0 := by
    rcases hG_notW with ⟨α, hα0, hα⟩
    refine ⟨α, hα0, ?_⟩
    change (MvPolynomial.map (Ideal.Quotient.mk I_H) (sw P_G)).coeff α ≠ 0
    rw [MvPolynomial.coeff_map, ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact hα
  have hGR_ne : G_R ≠ 0 := by
    rcases hGR_nonconst with ⟨α, _, hα⟩
    intro h0
    rw [h0, AddMonoidAlgebra.coeff_zero] at hα
    exact hα rfl
  have hGR_prime : Prime G_R := (Ideal.span_singleton_prime hGR_ne).mp hGR_ideal_prime
  have hFR_ndvd : ¬ G_R ∣ F_R := by
    intro hdvd
    have hmem : F_R ∈ Ideal.span ({G_R} : Set _) := Ideal.mem_span_singleton.mpr hdvd
    rw [← hGR_span] at hmem
    have hcom := Ideal.comap_map_of_surjective π hπ_surj
      (Ideal.span ({MvPolynomial.rename Sum.inl H_poly, P_G} : Set _))
    have hsup : Ideal.span ({MvPolynomial.rename Sum.inl H_poly, P_G} : Set _) ⊔
        RingHom.ker π = Ideal.span ({MvPolynomial.rename Sum.inl H_poly, P_G} : Set _) :=
      sup_of_le_left hker_le
    rw [RingHom.ker_eq_comap_bot] at hsup
    rw [hsup] at hcom
    exact hF_notmem (hcom ▸ hmem)
  -- Helper: project onto `(Sum.inr j)`-degree-0 monomials
  let dropJ : MvPolynomial (Fin m ⊕ Fin b_len) K → MvPolynomial (Fin m ⊕ Fin b_len) K := fun p =>
    ∑ d ∈ p.support.filter (fun d => d (Sum.inr j) = 0), MvPolynomial.monomial d (p.coeff d)
  have hdropJ_deg : ∀ p, (dropJ p).degreeOf (Sum.inr j) = 0 := by
    intro p
    rw [MvPolynomial.degreeOf_eq_sup]
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro d hd
    have hd_mem : d ∈ p.support.filter (fun d => d (Sum.inr j) = 0) := by
      by_contra hnot
      have hc : (dropJ p).coeff d = 0 := by
        simp only [dropJ, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        refine Finset.sum_eq_zero fun e he => ?_
        have hed : e ≠ d := fun h => hnot (h ▸ he)
        simp [hed]
      exact (MvPolynomial.mem_support_iff.mp hd) hc
    simp [(Finset.mem_filter.mp hd_mem).2]
  have hdropJ_pi : ∀ p, (π p).degreeOf j = 0 → π (dropJ p) = π p := by
    intro p hpj
    ext α
    have hcoeff_π : ∀ q, (π q).coeff α = Ideal.Quotient.mk I_H ((sw q).coeff α) :=
      fun q => MvPolynomial.coeff_map (Ideal.Quotient.mk I_H) (sw q) α
    rw [hcoeff_π, hcoeff_π]
    by_cases hαj : α j = 0
    · congr 1
      ext β
      change (((MvPolynomial.sumAlgEquiv K (Fin b_len) (Fin m))
          (MvPolynomial.rename (Equiv.sumComm (Fin m) (Fin b_len)) (dropJ p))).coeff α).coeff β =
        (((MvPolynomial.sumAlgEquiv K (Fin b_len) (Fin m))
          (MvPolynomial.rename (Equiv.sumComm (Fin m) (Fin b_len)) p)).coeff α).coeff β
      rw [sumAlgEquiv_sumComm_coeff, sumAlgEquiv_sumComm_coeff]
      simp only [dropJ, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      set d0 : Fin m ⊕ Fin b_len →₀ ℕ := β.mapDomain Sum.inl + α.mapDomain Sum.inr
      have hd0_j : d0 (Sum.inr j) = 0 := by
        simp [d0, mapDomain_apply_inj Sum.inr_injective,
          mapDomain_apply_ne β (fun _ => Sum.inl_ne_inr), hαj]
      by_cases hd0 : d0 ∈ p.support
      · rw [Finset.sum_eq_single d0]
        · simp
        · intro e _ hed; simp [hed]
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hd0, hd0_j⟩) hnot
      · rw [MvPolynomial.notMem_support_iff.mp hd0]
        refine Finset.sum_eq_zero fun e he => ?_
        have hed : e ≠ d0 := fun h => hd0 (h ▸ (Finset.mem_filter.mp he).1)
        simp [hed]
    · have h1 : (π p).coeff α = 0 := by
        by_contra hne
        have hle : α j ≤ (π p).degreeOf j := by
          rw [MvPolynomial.degreeOf_eq_sup]
          exact Finset.le_sup (f := fun d : Fin b_len →₀ ℕ => d j) (MvPolynomial.mem_support_iff.mpr hne)
        omega
      have h2 : (π (dropJ p)).coeff α = 0 := by
        rw [hcoeff_π]
        suffices (sw (dropJ p)).coeff α = 0 by rw [this, map_zero]
        ext β
        rw [AddMonoidAlgebra.coeff_zero]
        change (((MvPolynomial.sumAlgEquiv K (Fin b_len) (Fin m))
          (MvPolynomial.rename (Equiv.sumComm (Fin m) (Fin b_len)) (dropJ p))).coeff α).coeff β = 0
        rw [sumAlgEquiv_sumComm_coeff]
        simp only [dropJ, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        refine Finset.sum_eq_zero fun e he => ?_
        have hej : e (Sum.inr j) = 0 := (Finset.mem_filter.mp he).2
        have hne : e ≠ β.mapDomain Sum.inl + α.mapDomain Sum.inr := by
          intro heq
          have hval := congrArg (fun f => f (Sum.inr j)) heq
          have hrhs : ((β.mapDomain Sum.inl + α.mapDomain Sum.inr : Fin m ⊕ Fin b_len →₀ ℕ) (Sum.inr j)) = α j := by
            simp [mapDomain_apply_inj Sum.inr_injective,
              mapDomain_apply_ne β (fun _ => Sum.inl_ne_inr)]
          rw [hej, hrhs] at hval
          exact hαj hval.symm
        simp [hne]
      rw [← hcoeff_π, ← hcoeff_π, h1, h2]
  -- Case 1: `G_R.degreeOf j = 0`
  by_cases hGR_j : G_R.degreeOf j = 0
  · refine ⟨1, 0, dropJ P_G, ?_, hdropJ_deg P_G, ?_⟩
    · rw [← hker_π, RingHom.mem_ker, map_sub, map_add, map_mul, map_mul, map_one, map_zero,
        one_mul, zero_mul, add_zero, hdropJ_pi P_G hGR_j, sub_self]
    · intro hmem
      rw [← hker_π, RingHom.mem_ker, hdropJ_pi P_G hGR_j] at hmem
      exact hGR_ne hmem
  -- Case 2: `G_R.degreeOf j ≠ 0`. Pass to `K_H = FractionRing R_H`, then isolate `j`.
  let ι : MvPolynomial (Fin b_len) R_H →+* MvPolynomial (Fin b_len) K_H :=
    MvPolynomial.map (algebraMap R_H K_H)
  have hι_inj : Function.Injective ι :=
    MvPolynomial.map_injective _ (IsFractionRing.injective R_H K_H)
  have ⟨hGK_prime, hGK_ndvd_FK⟩ := prime_map_fractionRing_mvPoly hGR_prime hGR_nonconst hFR_ndvd
  let G_K := ι G_R
  let F_K := ι F_R
  let σ_j := {k : Fin b_len // k ≠ j}
  let φ_j : MvPolynomial (Fin b_len) K_H ≃ₐ[K_H] Polynomial (MvPolynomial σ_j K_H) :=
    (MvPolynomial.renameEquiv K_H (optionSubtypeNeEquiv j).symm).trans
      (MvPolynomial.optionEquivLeft K_H σ_j)
  let S_j := MvPolynomial σ_j K_H
  let L_j := FractionRing S_j
  let g_S : Polynomial S_j := φ_j G_K
  let f_S : Polynomial S_j := φ_j F_K
  have hgS_prime : Prime g_S := (MulEquiv.prime_iff φ_j.toMulEquiv).mpr hGK_prime
  have hfS_ndvd : ¬ g_S ∣ f_S := by
    rintro ⟨q, hq⟩
    apply hGK_ndvd_FK
    refine ⟨φ_j.symm q, ?_⟩
    apply φ_j.injective
    simpa [g_S, f_S, map_mul] using hq
  have hgS_pos : 0 < g_S.natDegree := by
    have hsupp : G_K.support = G_R.support := by
      ext α
      simp only [MvPolynomial.mem_support_iff, G_K, ι, MvPolynomial.coeff_map, ne_eq]
      exact not_congr ((IsFractionRing.injective R_H K_H).eq_iff' (map_zero _))
    have hex : ∃ α ∈ G_K.support, 0 < α j := by
      by_contra hall
      push Not at hall
      apply hGR_j
      rw [MvPolynomial.degreeOf_eq_sup, ← hsupp]
      exact Nat.eq_zero_of_le_zero (Finset.sup_le fun α hα => hall α hα)
    rcases hex with ⟨α, hα_supp, hαj⟩
    have hcoeff_ne : g_S.coeff (α j) ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : MvPolynomial σ_j K_H =>
        p.coeff (α.comapDomain Subtype.val Subtype.val_injective.injOn)) h0
      rw [AddMonoidAlgebra.coeff_zero] at hc
      change (((MvPolynomial.optionEquivLeft K_H σ_j)
        (MvPolynomial.rename (optionSubtypeNeEquiv j).symm G_K)).coeff (α j)).coeff
          (α.comapDomain Subtype.val Subtype.val_injective.injOn) = 0 at hc
      rw [optionEquivLeft_rename_coeff_at] at hc
      exact (MvPolynomial.mem_support_iff.mp hα_supp) hc
    have hle : α j ≤ g_S.natDegree := Polynomial.le_natDegree_of_ne_zero hcoeff_ne
    omega
  have ⟨hgu_prime, hgu_ndvd_fu⟩ := prime_map_fractionRing_poly hgS_prime hgS_pos hfS_ndvd
  -- Bézout in the PID `Polynomial L_j`
  have hcop : IsCoprime (Polynomial.map (algebraMap S_j L_j) g_S)
      (Polynomial.map (algebraMap S_j L_j) f_S) :=
    hgu_prime.irreducible.coprime_iff_not_dvd.mpr hgu_ndvd_fu
  rcases hcop with ⟨au, bu, hab⟩
  rcases poly_clear_denom au with ⟨sa, a', hsa, ha'⟩
  rcases poly_clear_denom bu with ⟨sb, b', hsb, hb'⟩
  have hbez_S : (Polynomial.C sb * a') * g_S + (Polynomial.C sa * b') * f_S =
      Polynomial.C (sa * sb) := by
    apply Polynomial.map_injective _ (IsFractionRing.injective S_j L_j)
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
    rw [← ha', ← hb']
    calc Polynomial.C (algebraMap S_j L_j sb) * (Polynomial.C (algebraMap S_j L_j sa) * au) *
            Polynomial.map (algebraMap S_j L_j) g_S +
          Polynomial.C (algebraMap S_j L_j sa) * (Polynomial.C (algebraMap S_j L_j sb) * bu) *
            Polynomial.map (algebraMap S_j L_j) f_S
        = Polynomial.C (algebraMap S_j L_j (sa * sb)) *
            (au * Polynomial.map (algebraMap S_j L_j) g_S +
             bu * Polynomial.map (algebraMap S_j L_j) f_S) := by
          rw [map_mul, map_mul]; ring
      _ = Polynomial.C (algebraMap S_j L_j (sa * sb)) := by rw [hab, mul_one]
  -- Pull back to `MvPolynomial (Fin b_len) K_H`
  let A_K := φ_j.symm (Polynomial.C sb * a')
  let B_K := φ_j.symm (Polynomial.C sa * b')
  let D_K := φ_j.symm (Polynomial.C (sa * sb))
  have hbez_K : A_K * G_K + B_K * F_K = D_K := by
    apply φ_j.injective
    simpa [A_K, B_K, D_K, g_S, f_S, map_add, map_mul] using hbez_S
  have hDK_ne : D_K ≠ 0 := by
    intro h0
    have h1 : Polynomial.C (sa * sb) = 0 := by simpa [D_K] using congrArg φ_j h0
    exact mul_ne_zero hsa hsb (Polynomial.C_eq_zero.mp h1)
  have hDK_degj : D_K.degreeOf j = 0 := by
    rw [MvPolynomial.degreeOf_eq_sup]
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro α hα
    by_contra hpos
    have hc : (Polynomial.C (sa * sb)).coeff (α j) = 0 :=
      Polynomial.coeff_C_of_ne_zero (by omega)
    have hφDK : φ_j D_K = Polynomial.C (sa * sb) := φ_j.apply_symm_apply _
    rw [← hφDK] at hc
    have hc' := congrArg (fun p : MvPolynomial σ_j K_H =>
      p.coeff (α.comapDomain Subtype.val Subtype.val_injective.injOn)) hc
    rw [AddMonoidAlgebra.coeff_zero] at hc'
    change (((MvPolynomial.optionEquivLeft K_H σ_j)
      (MvPolynomial.rename (optionSubtypeNeEquiv j).symm D_K)).coeff (α j)).coeff
        (α.comapDomain Subtype.val Subtype.val_injective.injOn) = 0 at hc'
    rw [optionEquivLeft_rename_coeff_at] at hc'
    exact (MvPolynomial.mem_support_iff.mp hα) hc'
  -- Clear denominators from `K_H` back to `R_H`
  rcases mvPoly_clear_denom A_K with ⟨sA, A_R0, hsA, hAR0⟩
  rcases mvPoly_clear_denom B_K with ⟨sB, B_R0, hsB, hBR0⟩
  rcases mvPoly_clear_denom D_K with ⟨sD, D_R0, hsD, hDR0⟩
  let A_R := MvPolynomial.C (sB * sD) * A_R0
  let B_R := MvPolynomial.C (sA * sD) * B_R0
  let D_R := MvPolynomial.C (sA * sB) * D_R0
  have hbez_R : A_R * G_R + B_R * F_R = D_R := by
    apply hι_inj
    simp only [A_R, B_R, D_R, ι, map_add, map_mul, MvPolynomial.map_C]
    rw [← hAR0, ← hBR0, ← hDR0]
    change MvPolynomial.C (algebraMap R_H K_H sB) * MvPolynomial.C (algebraMap R_H K_H sD) *
          (MvPolynomial.C (algebraMap R_H K_H sA) * A_K) * G_K +
        MvPolynomial.C (algebraMap R_H K_H sA) * MvPolynomial.C (algebraMap R_H K_H sD) *
          (MvPolynomial.C (algebraMap R_H K_H sB) * B_K) * F_K =
      MvPolynomial.C (algebraMap R_H K_H sA) * MvPolynomial.C (algebraMap R_H K_H sB) *
        (MvPolynomial.C (algebraMap R_H K_H sD) * D_K)
    rw [← hbez_K]
    ring
  have hιDR : ι D_R = MvPolynomial.C (algebraMap R_H K_H (sA * sB * sD)) * D_K := by
    simp only [D_R, ι, map_mul, MvPolynomial.map_C]
    rw [← hDR0]
    ring
  have hDR_ne : D_R ≠ 0 := by
    intro h0
    have h1 : MvPolynomial.C (algebraMap R_H K_H (sA * sB * sD)) * D_K = 0 := by
      rw [← hιDR, h0, map_zero]
    have hs_ne : algebraMap R_H K_H (sA * sB * sD) ≠ 0 :=
      fun h => mul_ne_zero (mul_ne_zero hsA hsB) hsD
        (IsFractionRing.injective R_H K_H (by simpa using h))
    exact hDK_ne (mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr hs_ne) (by simpa using h1))
  have hDR_degj : D_R.degreeOf j = 0 := by
    rw [MvPolynomial.degreeOf_eq_sup]
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro α hα
    have hα_K : α ∈ D_K.support := by
      rw [MvPolynomial.mem_support_iff] at hα ⊢
      intro h0
      apply hα
      have h1 : (ι D_R).coeff α = 0 := by rw [hιDR, MvPolynomial.coeff_C_mul, h0, mul_zero]
      rw [MvPolynomial.coeff_map] at h1
      exact IsFractionRing.injective R_H K_H (by simpa using h1)
    have hle : α j ≤ D_K.degreeOf j := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun d : Fin b_len →₀ ℕ => d j) hα_K
    omega
  -- Lift `A_R, B_R, D_R` along surjective `π` and project `D_R` to `dropJ`
  rcases hπ_surj A_R with ⟨A_j, hAj⟩
  rcases hπ_surj B_R with ⟨B_j, hBj⟩
  rcases hπ_surj D_R with ⟨D_tmp, hDtmp⟩
  refine ⟨A_j, B_j, dropJ D_tmp, ?_, hdropJ_deg D_tmp, ?_⟩
  · rw [← hker_π, RingHom.mem_ker, map_sub, map_add, map_mul, map_mul,
      hAj, hBj, hdropJ_pi D_tmp (hDtmp ▸ hDR_degj), hDtmp, hbez_R, sub_self]
  · intro hmem
    rw [← hker_π, RingHom.mem_ker, hdropJ_pi D_tmp (hDtmp ▸ hDR_degj), hDtmp] at hmem
    exact hDR_ne hmem

/-- `gradedQuotMap` preserves homogeneous quotient forms of degree `dF`. -/
private lemma isQuotForm_gradedQuotMap {K : Type} [Field K] {N e m dF : ℕ}
    {U' : GradedSubspace K N e} {W : QuotGradedSubspace U'} (b : BasisLift W m)
    (γ : Fin m → K) {F : U'.quotRing} (hF : IsQuotForm U' dF F) :
    IsQuotForm (gradedQuotSpace U' b γ) dF (gradedQuotMap U' b γ F) := by
  rcases hF with ⟨P, hP, rfl⟩
  exact ⟨MvPolynomial.rename Fin.castSucc P,
    MvPolynomial.IsHomogeneous.rename_isHomogeneous hP, rfl⟩

/-- If `P ∈ K[W, X]` does not lie in `(H_poly)K[W, X]`, then some `X`-coefficient of `P`
does not lie in `(H_poly)K[W]`. -/
private lemma exists_coeff_notMem_span_H {K : Type} [Field K] {m b_len : ℕ}
    (H_poly : MvPolynomial (Fin m) K) (P : MvPolynomial (Fin m ⊕ Fin b_len) K)
    (hP : P ∉ Ideal.span ({MvPolynomial.rename Sum.inl H_poly} : Set _)) :
    ∃ α : Fin b_len →₀ ℕ,
      ((MvPolynomial.sumAlgEquiv K (Fin b_len) (Fin m))
        (MvPolynomial.rename (Equiv.sumComm (Fin m) (Fin b_len)) P)).coeff α ∉
        Ideal.span ({H_poly} : Set (MvPolynomial (Fin m) K)) := by
  classical
  let sw : MvPolynomial (Fin m ⊕ Fin b_len) K ≃ₐ[K]
      MvPolynomial (Fin b_len) (MvPolynomial (Fin m) K) :=
    (MvPolynomial.renameEquiv K (Equiv.sumComm (Fin m) (Fin b_len))).trans
      (MvPolynomial.sumAlgEquiv K (Fin b_len) (Fin m))
  by_contra hall
  push Not at hall
  have hdiv : ∀ α : Fin b_len →₀ ℕ, ∃ r : MvPolynomial (Fin m) K, (sw P).coeff α = H_poly * r :=
    fun α => Ideal.mem_span_singleton.mp (hall α)
  choose r hr using hdiv
  let q : MvPolynomial (Fin b_len) (MvPolynomial (Fin m) K) :=
    ∑ α ∈ (sw P).support, MvPolynomial.monomial α (r α)
  have hsw_eq : sw P = MvPolynomial.C H_poly * q := by
    conv_lhs => rw [(sw P).as_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [MvPolynomial.C_mul_monomial, ← hr α]
  have hsw_H : sw (MvPolynomial.rename Sum.inl H_poly) = MvPolynomial.C H_poly := by
    have hallH : ∀ p : MvPolynomial (Fin m) K, sw (MvPolynomial.rename Sum.inl p) = MvPolynomial.C p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        rw [MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
        rfl
      | add p q ihp ihq => rw [map_add, map_add, ihp, ihq, map_add]
      | mul_X p i ihp =>
        rw [map_mul, map_mul, ihp, MvPolynomial.rename_X, map_mul]
        congr 1
        simp [sw, MvPolynomial.sumAlgEquiv_X_inr]
    exact hallH H_poly
  have hP_eq : P = MvPolynomial.rename Sum.inl H_poly * sw.symm q := by
    apply sw.injective
    rw [map_mul, hsw_H, sw.apply_symm_apply, hsw_eq]
  exact hP (Ideal.mem_span_singleton.mpr ⟨sw.symm q, hP_eq⟩)

/-- A nonzero weighted-homogeneous polynomial `c_α` of weight `< d` cannot be divisible by a
nonzero weighted-homogeneous polynomial `H_poly` of weight `d`. -/
private lemma exists_nonzero_coeff_notMem_span_H_of_weight {K : Type} [Field K] {m b_len d degG : ℕ}
    {wW : Fin m → ℕ} {wX : Fin b_len → ℕ} (hwX : ∀ j, 1 ≤ wX j) (hdegG : degG ≤ d)
    {H_poly : MvPolynomial (Fin m) K} (hH_ne : H_poly ≠ 0)
    (hH_hom : H_poly.IsWeightedHomogeneous wW d)
    {P_G : MvPolynomial (Fin m ⊕ Fin b_len) K}
    (hPG_hom : P_G.IsWeightedHomogeneous (Sum.elim wW wX) degG)
    (hPG_nonconst : ∃ α : Fin b_len →₀ ℕ, α ≠ 0 ∧
      ((MvPolynomial.sumAlgEquiv K (Fin b_len) (Fin m))
        (MvPolynomial.rename (Equiv.sumComm (Fin m) (Fin b_len)) P_G)).coeff α ≠ 0) :
    ∃ α : Fin b_len →₀ ℕ, α ≠ 0 ∧
      ((MvPolynomial.sumAlgEquiv K (Fin b_len) (Fin m))
        (MvPolynomial.rename (Equiv.sumComm (Fin m) (Fin b_len)) P_G)).coeff α ∉
        Ideal.span ({H_poly} : Set (MvPolynomial (Fin m) K)) := by
  classical
  rcases hPG_nonconst with ⟨α, hα0, hc_ne⟩
  set c_α : MvPolynomial (Fin m) K :=
    ((MvPolynomial.sumAlgEquiv K (Fin b_len) (Fin m))
      (MvPolynomial.rename (Equiv.sumComm (Fin m) (Fin b_len)) P_G)).coeff α
  refine ⟨α, hα0, ?_⟩
  have hα_pos : 1 ≤ Finsupp.weight wX α := by
    have hex : ∃ j : Fin b_len, α j ≠ 0 := by
      by_contra hall; push Not at hall; exact hα0 (Finsupp.ext hall)
    rcases hex with ⟨j, hj⟩
    have hj_le : α j * wX j ≤ Finsupp.weight wX α := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      exact Finset.single_le_sum (f := fun x => α x * wX x) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hj)
    have h1 : 1 ≤ α j * wX j := Nat.mul_pos (Nat.pos_of_ne_zero hj) (hwX j)
    omega
  have hc_lt : ∀ β ∈ c_α.support, Finsupp.weight wW β < d := by
    intro β hβ
    have hcoeff_ne : P_G.coeff (β.mapDomain Sum.inl + α.mapDomain Sum.inr) ≠ 0 := by
      rw [← sumAlgEquiv_sumComm_coeff P_G α β]
      exact MvPolynomial.mem_support_iff.mp hβ
    have hwt := hPG_hom hcoeff_ne
    have hwt_split : Finsupp.weight (Sum.elim wW wX) (β.mapDomain Sum.inl + α.mapDomain Sum.inr) =
        Finsupp.weight wW β + Finsupp.weight wX α := by
      rw [map_add, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.weight_apply,
        Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
        Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
      rfl
    omega
  intro hmem
  rcases Ideal.mem_span_singleton.mp hmem with ⟨r, hr⟩
  change c_α = H_poly * r at hr
  have hr_ne : r ≠ 0 := fun h0 => hc_ne (by rw [hr, h0, mul_zero])
  have hr_supp : r.support.Nonempty := MvPolynomial.support_nonempty.mpr hr_ne
  let k := r.support.sup (Finsupp.weight wW)
  rcases Finset.exists_mem_eq_sup r.support hr_supp (Finsupp.weight wW) with ⟨δ₀, hδ₀_supp, hδ₀_wt⟩
  let r_k := MvPolynomial.weightedHomogeneousComponent wW k r
  have hrk_ne : r_k ≠ 0 := by
    intro h0
    have := congrArg (fun p : MvPolynomial (Fin m) K => p.coeff δ₀) h0
    rw [MvPolynomial.coeff_weightedHomogeneousComponent, AddMonoidAlgebra.coeff_zero] at this
    simp [k, hδ₀_wt] at this
    exact (MvPolynomial.mem_support_iff.mp hδ₀_supp) this
  have hprod_ne : H_poly * r_k ≠ 0 := mul_ne_zero hH_ne hrk_ne
  have hcomp_eq : MvPolynomial.weightedHomogeneousComponent wW (d + k) (H_poly * r) =
      H_poly * r_k := by
    let r_lt := r - r_k
    have hr_split : r = r_k + r_lt := by simp [r_lt]
    have hrlt_lt : ∀ δ ∈ r_lt.support, Finsupp.weight wW δ < k := by
      intro δ hδ
      have hδ_ne : (r - r_k).coeff δ ≠ 0 := MvPolynomial.mem_support_iff.mp hδ
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_weightedHomogeneousComponent] at hδ_ne
      by_cases hwt : Finsupp.weight wW δ = k
      · simp [hwt] at hδ_ne
      · simp only [hwt, ite_false, sub_zero] at hδ_ne
        have hle : Finsupp.weight wW δ ≤ k :=
          Finset.le_sup (f := Finsupp.weight wW) (MvPolynomial.mem_support_iff.mpr hδ_ne)
        omega
    have hcomp_lt : MvPolynomial.weightedHomogeneousComponent wW (d + k) (H_poly * r_lt) = 0 := by
      conv_lhs => rw [r_lt.as_sum, Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun δ hδ => ?_
      have hhom_δ : (H_poly * MvPolynomial.monomial δ (r_lt.coeff δ)).IsWeightedHomogeneous wW
          (d + Finsupp.weight wW δ) :=
        hH_hom.mul (MvPolynomial.isWeightedHomogeneous_monomial wW δ _ rfl)
      have hlt := hrlt_lt δ hδ
      ext μ
      rw [MvPolynomial.coeff_weightedHomogeneousComponent, AddMonoidAlgebra.coeff_zero]
      split_ifs with hμ
      · by_contra hne
        have := hhom_δ hne
        omega
      · rfl
    have hhom_k : (H_poly * r_k).IsWeightedHomogeneous wW (d + k) :=
      hH_hom.mul (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous k r)
    have hcomp_k : MvPolynomial.weightedHomogeneousComponent wW (d + k) (H_poly * r_k) =
        H_poly * r_k := by
      ext μ
      rw [MvPolynomial.coeff_weightedHomogeneousComponent]
      split_ifs with hμ
      · rfl
      · by_contra hne
        exact hμ (hhom_k (Ne.symm hne))
    calc MvPolynomial.weightedHomogeneousComponent wW (d + k) (H_poly * r)
        = MvPolynomial.weightedHomogeneousComponent wW (d + k) (H_poly * r_k + H_poly * r_lt) := by
          rw [hr_split, mul_add]
      _ = H_poly * r_k := by rw [map_add, hcomp_k, hcomp_lt, add_zero]
  have hcomp_c : MvPolynomial.weightedHomogeneousComponent wW (d + k) c_α = 0 := by
    ext μ
    rw [MvPolynomial.coeff_weightedHomogeneousComponent, AddMonoidAlgebra.coeff_zero]
    split_ifs with hμ
    · by_contra hne
      have hlt := hc_lt μ (MvPolynomial.mem_support_iff.mpr hne)
      omega
    · rfl
  rw [← hr, hcomp_c] at hcomp_eq
  exact hprod_ne hcomp_eq.symm

/-- `evalPolyOnQuot b γ (rename Sum.inl H_poly) = C (eval γ H_poly) * (X none)^d` for
weighted-homogeneous `H_poly` of weight `d`. -/
private lemma evalPolyOnQuot_rename_inl_weightedHomog {K : Type} [Field K] {N e m b_len d : ℕ}
    {U' : GradedSubspace K N e} {W : QuotGradedSubspace U'} (b : BasisLift W m)
    (γ : Fin m → K) (H_poly : MvPolynomial (Fin m) K)
    (hH_hom : H_poly.IsWeightedHomogeneous (fun i => (b.deg i).val + 1) d) :
    evalPolyOnQuot (b_len := b_len) b γ (MvPolynomial.rename Sum.inl H_poly) =
      MvPolynomial.C (MvPolynomial.eval γ H_poly) *
        (MvPolynomial.X (none : Option (Fin b_len))) ^ d := by
  rw [H_poly.as_sum, map_sum, map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hdeg : Finsupp.weight (fun i => (b.deg i).val + 1) μ = d :=
    hH_hom (MvPolynomial.mem_support_iff.mp hμ)
  rw [MvPolynomial.rename_monomial, evalPolyOnQuot, MvPolynomial.aeval_monomial,
    MvPolynomial.eval_monomial, map_mul,
    Finsupp.prod_mapDomain_index_inj Sum.inl_injective, Finsupp.prod, Finsupp.prod]
  simp only [Sum.elim_inl, mul_pow, Finset.prod_mul_distrib, ← pow_mul, map_prod, map_pow,
    MvPolynomial.algebraMap_eq]
  rw [Finset.prod_pow_eq_pow_sum]
  have hsum : ∑ x ∈ μ.support, ((b.deg x).val + 1) * μ x = d := by
    rw [← hdeg, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun x _ => Nat.mul_comm _ _
  rw [hsum]
  ring

/-- `evalPolyOnQuot b γ` preserves `degreeOf = 0` on any `X`-variable `j : Fin b_len`. -/
private lemma evalPolyOnQuot_degreeOf_zero {K : Type} [Field K] {N e m b_len : ℕ}
    {U' : GradedSubspace K N e} {W : QuotGradedSubspace U'} (b : BasisLift W m)
    (γ : Fin m → K) (j : Fin b_len) (D : MvPolynomial (Fin m ⊕ Fin b_len) K)
    (hD : D.degreeOf (Sum.inr j) = 0) :
    (evalPolyOnQuot b γ D).degreeOf (some j) = 0 := by
  classical
  have hdeg_zero_mul : ∀ (p q : MvPolynomial (Option (Fin b_len)) K),
      p.degreeOf (some j) = 0 → q.degreeOf (some j) = 0 → (p * q).degreeOf (some j) = 0 := by
    intro p q hp hq
    exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le (some j) p q).trans (by omega))
  have hdeg_zero_pow : ∀ (p : MvPolynomial (Option (Fin b_len)) K) (n : ℕ),
      p.degreeOf (some j) = 0 → (p ^ n).degreeOf (some j) = 0 := by
    intro p n hp
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; exact hdeg_zero_mul _ _ ih hp
  have hdeg_zero_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Option (Fin b_len)) K),
      (∀ x ∈ s, (f x).degreeOf (some j) = 0) → (∑ x ∈ s, f x).degreeOf (some j) = 0 := by
    intro ι s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      have h1 := hf a (Finset.mem_insert_self a t)
      have h2 := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
      exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le (some j) _ _).trans (by omega))
  have hdeg_zero_prod : ∀ {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Option (Fin b_len)) K),
      (∀ x ∈ s, (f x).degreeOf (some j) = 0) → (∏ x ∈ s, f x).degreeOf (some j) = 0 := by
    intro ι s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha]
      exact hdeg_zero_mul _ _ (hf a (Finset.mem_insert_self a t))
        (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))
  rw [D.as_sum, map_sum]
  refine hdeg_zero_sum D.support _ fun μ hμ => ?_
  have hμj : μ (Sum.inr j) = 0 := by
    have hle : μ (Sum.inr j) ≤ D.degreeOf (Sum.inr j) := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun d : Fin m ⊕ Fin b_len →₀ ℕ => d (Sum.inr j)) hμ
    omega
  rw [evalPolyOnQuot, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  refine hdeg_zero_mul _ _ (by simp) ?_
  refine hdeg_zero_prod μ.support _ fun s hs => ?_
  refine hdeg_zero_pow _ _ ?_
  cases s with
  | inl i =>
    simp only [Sum.elim_inl]
    refine hdeg_zero_mul _ _ (by simp) (hdeg_zero_pow _ _ ?_)
    rw [MvPolynomial.degreeOf_X]
    simp
  | inr k =>
    simp only [Sum.elim_inr]
    have hkj : k ≠ j := by
      intro h; subst h
      exact (Finsupp.mem_support_iff.mp hs) hμj
    rw [MvPolynomial.degreeOf_X]
    simp [hkj.symm]

/-- Part (1) of Theorem 6.1: if `T` is a product of nonzero forms of degree `≤ d` and `H ∤ T`,
then `φ_γ(T) ≠ 0` for Zariski-general `γ ∈ Z(H)`. -/
private lemma targeted_part1 {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e d m : ℕ} (hN : 1 ≤ N) (hd : 2 ≤ d) (hde : d ≤ e)
    (hOS24 : OS24Theorem) {B : StrengthFn e} (hB : IsAHSufficient e B)
    {U' : GradedSubspace K N e} {W : QuotGradedSubspace U'} (b : BasisLift W m)
    (hW : W.IsLiftedStrong (regH (strengthTrans B (degBasisVec e 1)) (vecLeDeg e d 2)))
    (H_poly : MvPolynomial (Fin m) K) (hH_irred : Irreducible H_poly)
    {T : U'.quotRing}
    (hT_fac : ∃ L : List U'.quotRing, L.prod = T ∧
      ∀ p ∈ L, p ≠ 0 ∧ ∃ dp, dp ≤ d ∧ IsQuotForm U' dp p)
    (hH_ndvd : ¬ MvPolynomial.aeval (fun i => U'.quotMap (b.poly i)) H_poly ∣ T) :
    ForGeneralOn K H_poly fun γ => gradedQuotMap U' b γ T ≠ 0 := by
  classical
  let B1 : StrengthFn e := strengthTrans B (degBasisVec e 1)
  have hB1_asc : IsAscending B1 := isAscending_strengthTrans hB.1 _
  have hB_le_B1 : strengthLe B B1 := fun δ i => hB.1 δ _ (vecLe_add_left δ _) i
  have hB1_le_regH : strengthLe B1 (regH B1 (vecLeDeg e d 2)) :=
    (regPair_spec hB1_asc (vecLeDeg e d 2)).2.2.2.1
  have hW_B : W.IsLiftedStrong B :=
    quotGradedSubspace_isLiftedStrong_mono (fun δ i => le_trans (hB_le_B1 δ i) (hB1_le_regH δ i)) hW
  rcases hT_fac with ⟨L, hL_prod, hL_mem⟩
  have hfactor : ∀ p ∈ L.toFinset, ForGeneralOn K H_poly fun γ => gradedQuotMap U' b γ p ≠ 0 := by
    intro p hp_fin
    have hpL : p ∈ L := List.mem_toFinset.mp hp_fin
    rcases hL_mem p hpL with ⟨hp_ne, dp, hdp_le, hdp_hom⟩
    by_cases hdp0 : dp = 0
    · subst hdp0
      rcases (isQuotForm_zero_iff U' p).mp hdp_hom with ⟨c, rfl⟩
      have hc_ne : c ≠ 0 := fun h0 => hp_ne (by rw [h0, map_zero])
      refine ⟨1, fun h1 => hH_irred.not_isUnit (isUnit_of_dvd_one (Ideal.mem_span_singleton.mp h1)),
        fun γ _ _ => ?_⟩
      dsimp only
      rw [AlgHom.commutes]
      intro h0
      exact hc_ne (algebraMap_quotRing_injective (gradedQuotSpace U' b γ) (by simpa using h0))
    · have hdp1 : 1 ≤ dp := Nat.pos_of_ne_zero hdp0
      rcases exists_hull_two_forms (m := m) hN hdp1 hdp_le hdp1 hdp_le hde hB1_asc hW hdp_hom hdp_hom with
        ⟨X', b_len, bX, hDisj, hV_B1, hp_mem, _⟩
      let V := W.sup X'
      let bV := basisLift_sup b bX hDisj
      let v : Fin b_len → U'.quotRing := fun j => U'.quotMap (bX.poly j)
      have hV_sub_eq : V.subalgebra =
          (MvPolynomial.aeval (Sum.elim (fun i => U'.quotMap (b.poly i)) v)).range := by
        rw [← Algebra.adjoin_range_eq_range_aeval]
        have hrange : Set.range (Sum.elim (fun i => U'.quotMap (b.poly i)) v) =
            Set.range (fun k => U'.quotMap (bV.poly k)) := by
          ext x; constructor
          · rintro ⟨(i | j), rfl⟩
            · exact ⟨finSumFinEquiv (Sum.inl i), by simp [bV, basisLift_sup]⟩
            · exact ⟨finSumFinEquiv (Sum.inr j), by simp [bV, basisLift_sup, v]⟩
          · rintro ⟨k, rfl⟩
            cases h : finSumFinEquiv.symm k with
            | inl i => exact ⟨Sum.inl i, by simp [bV, basisLift_sup, h]⟩
            | inr j => exact ⟨Sum.inr j, by simp [bV, basisLift_sup, v, h]⟩
        rw [hrange, QuotGradedSubspace.subalgebra, ← bV.span_eq, Algebra.adjoin_span]
      rcases (hV_sub_eq ▸ hp_mem) with ⟨P_p, hPp⟩
      change MvPolynomial.aeval (Sum.elim (fun i => U'.quotMap (b.poly i)) v) P_p = p at hPp
      have hH_ndvd_p : ¬ MvPolynomial.aeval (fun i => U'.quotMap (b.poly i)) H_poly ∣ p := by
        intro hdvd
        apply hH_ndvd
        exact dvd_trans hdvd (hL_prod ▸ List.dvd_prod hpL)
      have hPp_notH : P_p ∉ Ideal.span ({MvPolynomial.rename Sum.inl H_poly} : Set _) := by
        intro hmem
        rcases Ideal.mem_span_singleton.mp hmem with ⟨Q, hQ⟩
        apply hH_ndvd_p
        refine ⟨MvPolynomial.aeval (Sum.elim (fun i => U'.quotMap (b.poly i)) v) Q, ?_⟩
        rw [← hPp, hQ, map_mul]
        congr 1
        have hcomp : (MvPolynomial.aeval (Sum.elim (fun i => U'.quotMap (b.poly i)) v)).comp
            (MvPolynomial.rename (R := K) Sum.inl) =
            MvPolynomial.aeval (fun i => U'.quotMap (b.poly i)) := by
          apply MvPolynomial.algHom_ext; intro i; simp
        exact AlgHom.congr_fun hcomp H_poly
      rcases exists_coeff_notMem_span_H H_poly P_p hPp_notH with ⟨α, hα⟩
      refine ⟨((MvPolynomial.sumAlgEquiv K (Fin b_len) (Fin m))
          (MvPolynomial.rename (Equiv.sumComm (Fin m) (Fin b_len)) P_p)).coeff α, hα, ?_⟩
      intro γ _ hγ
      have heval_ne : evalPolyOnQuot b γ P_p ≠ 0 := by
        intro h0
        have h1 := eval_y1_evalPolyOnQuot b γ P_p α
        rw [h0, map_zero, AddMonoidAlgebra.coeff_zero] at h1
        exact hγ h1.symm
      have hv_li : LinearIndependent K (Sum.elim (fun i => U'.quotMap (b.poly i)) v) := by
        refine LinearIndependent.sum_type b.linIndep bX.linIndep ?_
        rw [b.span_eq, bX.span_eq, disjoint_iff]
        exact quotGradedSubspace_toSubmodule_inf_eq_bot hDisj
      have hv_span : Submodule.span K (Set.range (Sum.elim (fun i => U'.quotMap (b.poly i)) v)) =
          V.toSubmodule := by
        have hrg : Set.range (Sum.elim (fun i => U'.quotMap (b.poly i)) v) =
            Set.range (fun i => U'.quotMap (b.poly i)) ∪ Set.range v := by
          ext x; simp [Sum.exists]
        rw [hrg, Submodule.span_union, b.span_eq, bX.span_eq]
        simp only [V, QuotGradedSubspace.toSubmodule, QuotGradedSubspace.sup, iSup_sup_eq]
      have hfc := factorial_closure_gradedQuot hN (by omega) hB b
        (fun i => le_sup_left) v bX.deg (fun j => Submodule.mem_sup_right (bX.mem_piece j))
        hv_li hv_span hV_B1 γ
      rw [← hPp, gradedQuotMap_aeval_sum]
      intro h0
      exact heval_ne ((algebraicIndependent_iff_injective_aeval.mp hfc.1) (by simpa using h0))
  rcases forGeneralOn_finset_all hH_irred L.toFinset _ hfactor with ⟨g, hg, hgen⟩
  refine ⟨g, hg, fun γ hγ0 hγ => ?_⟩
  have : IsDomain (gradedQuotSpace U' b γ).quotRing := by
    rcases hOS24.2 with ⟨_, _, _, _, _, h3a, _, _⟩
    have hst := (h3a K N e m hN (by omega) B hB U' W b hW_B γ).1
    exact (hB.2 K (N + 1) (by omega) (gradedQuotSpace U' b γ) hst).2.1
  dsimp only
  rw [← hL_prod, map_list_prod]
  exact List.prod_ne_zero (by
    intro hmem
    rcases List.mem_map.mp hmem with ⟨p, hpL, hp0⟩
    exact hgen γ hγ0 hγ p (List.mem_toFinset.mpr hpL) hp0)

/-- Part (2a) of Theorem 6.1: `φ_γ(G) ∉ K[y]` for Zariski-general `γ ∈ Z(H)`. -/
private lemma targeted_part2a {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e d m degG : ℕ} (hN : 1 ≤ N) (hd : 2 ≤ d) (hde : d ≤ e)
    (hdegG1 : 1 ≤ degG) (hdegG : degG ≤ d)
    {B : StrengthFn e} (hB : IsAHSufficient e B)
    {U' : GradedSubspace K N e} {W : QuotGradedSubspace U'} (b : BasisLift W m)
    (hW : W.IsLiftedStrong (regH (strengthTrans B (degBasisVec e 1)) (vecLeDeg e d 2)))
    (H_poly : MvPolynomial (Fin m) K) (hH_irred : Irreducible H_poly)
    (hH_hom : H_poly.IsWeightedHomogeneous (fun i => (b.deg i).val + 1) d)
    {G : U'.quotRing} (hG_hom : IsQuotForm U' degG G) (hG_notmem : G ∉ W.subalgebra) :
    ForGeneralOn K H_poly fun γ =>
      gradedQuotMap U' b γ G ∉ Algebra.adjoin K ({gradedQuotVar U' b γ} : Set _) := by
  classical
  let B1 : StrengthFn e := strengthTrans B (degBasisVec e 1)
  have hB1_asc : IsAscending B1 := isAscending_strengthTrans hB.1 _
  have hB_le_B1 : strengthLe B B1 := fun δ i => hB.1 δ _ (vecLe_add_left δ _) i
  rcases exists_hull_two_forms (m := m) hN hdegG1 hdegG hdegG1 hdegG hde hB1_asc hW hG_hom hG_hom with
    ⟨X', b_len, bX, hDisj, hV_B1, hG_mem, _⟩
  let V := W.sup X'
  let bV := basisLift_sup b bX hDisj
  let v : Fin b_len → U'.quotRing := fun j => U'.quotMap (bX.poly j)
  have hV_B : V.IsLiftedStrong B := quotGradedSubspace_isLiftedStrong_mono hB_le_B1 hV_B1
  have hV_sub_eq : V.subalgebra =
      (MvPolynomial.aeval (Sum.elim (fun i => U'.quotMap (b.poly i)) v)).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    have hrange : Set.range (Sum.elim (fun i => U'.quotMap (b.poly i)) v) =
        Set.range (fun k => U'.quotMap (bV.poly k)) := by
      ext x; constructor
      · rintro ⟨(i | j), rfl⟩
        · exact ⟨finSumFinEquiv (Sum.inl i), by simp [bV, basisLift_sup]⟩
        · exact ⟨finSumFinEquiv (Sum.inr j), by simp [bV, basisLift_sup, v]⟩
      · rintro ⟨k, rfl⟩
        cases h : finSumFinEquiv.symm k with
        | inl i => exact ⟨Sum.inl i, by simp [bV, basisLift_sup, h]⟩
        | inr j => exact ⟨Sum.inr j, by simp [bV, basisLift_sup, v, h]⟩
    rw [hrange, QuotGradedSubspace.subalgebra, ← bV.span_eq, Algebra.adjoin_span]
  rcases (hV_sub_eq ▸ hG_mem) with ⟨P_G, hPG⟩
  change MvPolynomial.aeval (Sum.elim (fun i => U'.quotMap (b.poly i)) v) P_G = G at hPG
  have hAlgIndep : AlgebraicIndependent K (Sum.elim (fun i => U'.quotMap (b.poly i)) v) := by
    have h1 := (prime_extension_and_factorial_closure hN (by omega) hB bV hV_B).1
    have hfun : Sum.elim (fun i => U'.quotMap (b.poly i)) v =
        (fun k => U'.quotMap (bV.poly k)) ∘ finSumFinEquiv := by
      ext (i | j) <;> simp [bV, basisLift_sup, v]
    rw [hfun]
    exact h1.comp finSumFinEquiv finSumFinEquiv.injective
  have hPG_hom : P_G.IsWeightedHomogeneous
      (Sum.elim (fun i => (b.deg i).val + 1) (fun j => (bX.deg j).val + 1)) degG := by
    refine isWeightedHomogeneous_of_aeval_isQuotForm hAlgIndep ?_ P_G (hPG.symm ▸ hG_hom)
    rintro (i | j)
    · exact ⟨b.poly i, b.isHomogeneous i, rfl⟩
    · exact ⟨bX.poly j, bX.isHomogeneous j, rfl⟩
  have hPG_nonconst : ∃ α : Fin b_len →₀ ℕ, α ≠ 0 ∧
      ((MvPolynomial.sumAlgEquiv K (Fin b_len) (Fin m))
        (MvPolynomial.rename (Equiv.sumComm (Fin m) (Fin b_len)) P_G)).coeff α ≠ 0 := by
    by_contra hall
    push Not at hall
    let c0 : MvPolynomial (Fin m) K :=
      ((MvPolynomial.sumAlgEquiv K (Fin b_len) (Fin m))
        (MvPolynomial.rename (Equiv.sumComm (Fin m) (Fin b_len)) P_G)).coeff 0
    have hP_eq : P_G = MvPolynomial.rename Sum.inl c0 := by
      let sw : MvPolynomial (Fin m ⊕ Fin b_len) K ≃ₐ[K]
          MvPolynomial (Fin b_len) (MvPolynomial (Fin m) K) :=
        (MvPolynomial.renameEquiv K (Equiv.sumComm (Fin m) (Fin b_len))).trans
          (MvPolynomial.sumAlgEquiv K (Fin b_len) (Fin m))
      apply sw.injective
      have hsw_c0 : sw (MvPolynomial.rename Sum.inl c0) = MvPolynomial.C c0 := by
        have hallH : ∀ p : MvPolynomial (Fin m) K, sw (MvPolynomial.rename Sum.inl p) = MvPolynomial.C p := by
          intro p
          induction p using MvPolynomial.induction_on with
          | C a => rw [MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]; rfl
          | add p q ihp ihq => rw [map_add, map_add, ihp, ihq, map_add]
          | mul_X p i ihp =>
            rw [map_mul, map_mul, ihp, MvPolynomial.rename_X, map_mul]
            congr 1; simp [sw, MvPolynomial.sumAlgEquiv_X_inr]
        exact hallH c0
      rw [hsw_c0]
      ext α β
      rw [MvPolynomial.coeff_C]
      by_cases hα : α = 0
      · subst hα
        simp only [ite_true]
        rfl
      · simp only [Ne.symm hα, ite_false]
        exact congrArg (fun p : MvPolynomial (Fin m) K => p.coeff β) (hall α hα)
    apply hG_notmem
    rw [← hPG, hP_eq]
    have hcomp : (MvPolynomial.aeval (Sum.elim (fun i => U'.quotMap (b.poly i)) v)).comp
        (MvPolynomial.rename (R := K) Sum.inl) =
        MvPolynomial.aeval (fun i => U'.quotMap (b.poly i)) := by
      apply MvPolynomial.algHom_ext; intro i; simp
    rw [← AlgHom.comp_apply, hcomp]
    have hW_eq : W.subalgebra = (MvPolynomial.aeval (fun i => U'.quotMap (b.poly i))).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval, QuotGradedSubspace.subalgebra, ← b.span_eq,
        Algebra.adjoin_span]
    rw [hW_eq]
    exact ⟨c0, rfl⟩
  rcases exists_nonzero_coeff_notMem_span_H_of_weight (fun j => Nat.succ_pos _) hdegG
    hH_irred.ne_zero hH_hom hPG_hom hPG_nonconst with ⟨α, hα0, hα⟩
  refine ⟨((MvPolynomial.sumAlgEquiv K (Fin b_len) (Fin m))
      (MvPolynomial.rename (Equiv.sumComm (Fin m) (Fin b_len)) P_G)).coeff α, hα, ?_⟩
  intro γ _ hγ hmem
  have hmem_range : gradedQuotMap U' b γ G ∈
      (Polynomial.aeval (R := K) (gradedQuotVar U' b γ)).range := by
    rwa [← Algebra.adjoin_singleton_eq_range_aeval]
  rcases hmem_range with ⟨r, hr⟩
  change Polynomial.aeval (gradedQuotVar U' b γ) r = gradedQuotMap U' b γ G at hr
  let gens : Option (Fin b_len) → (gradedQuotSpace U' b γ).quotRing :=
    Option.elim' (gradedQuotVar U' b γ) (fun j => gradedQuotMap U' b γ (v j))
  let r_mv : MvPolynomial (Option (Fin b_len)) K := Polynomial.aeval (MvPolynomial.X none) r
  have hr_eq : MvPolynomial.aeval gens r_mv = gradedQuotMap U' b γ G := by
    have hcomp : (MvPolynomial.aeval gens).comp (Polynomial.aeval (R := K) (MvPolynomial.X none)) =
        Polynomial.aeval (R := K) (gradedQuotVar U' b γ) := by
      apply Polynomial.algHom_ext
      simp [gens]
    change ((MvPolynomial.aeval gens).comp (Polynomial.aeval (R := K) (MvPolynomial.X none))) r = _
    rw [hcomp, hr]
  have hv_li : LinearIndependent K (Sum.elim (fun i => U'.quotMap (b.poly i)) v) := by
    refine LinearIndependent.sum_type b.linIndep bX.linIndep ?_
    rw [b.span_eq, bX.span_eq, disjoint_iff]
    exact quotGradedSubspace_toSubmodule_inf_eq_bot hDisj
  have hv_span : Submodule.span K (Set.range (Sum.elim (fun i => U'.quotMap (b.poly i)) v)) =
      V.toSubmodule := by
    have hrg : Set.range (Sum.elim (fun i => U'.quotMap (b.poly i)) v) =
        Set.range (fun i => U'.quotMap (b.poly i)) ∪ Set.range v := by
      ext x; simp [Sum.exists]
    rw [hrg, Submodule.span_union, b.span_eq, bX.span_eq]
    simp only [V, QuotGradedSubspace.toSubmodule, QuotGradedSubspace.sup, iSup_sup_eq]
  have hfc := factorial_closure_gradedQuot hN (by omega) hB b
    (fun i => le_sup_left) v bX.deg (fun j => Submodule.mem_sup_right (bX.mem_piece j))
    hv_li hv_span hV_B1 γ
  have hpoly_eq : evalPolyOnQuot b γ P_G = r_mv := by
    apply algebraicIndependent_iff_injective_aeval.mp hfc.1
    rw [hr_eq, ← hPG, gradedQuotMap_aeval_sum]
  have hy1 := eval_y1_evalPolyOnQuot b γ P_G α
  rw [hpoly_eq] at hy1
  have hr_y1 : MvPolynomial.aeval (Option.elim' (1 : MvPolynomial (Fin b_len) K) MvPolynomial.X) r_mv =
      MvPolynomial.C (Polynomial.eval 1 r) := by
    have hall_r : ∀ p : Polynomial K,
        MvPolynomial.aeval (Option.elim' (1 : MvPolynomial (Fin b_len) K) MvPolynomial.X)
          (Polynomial.aeval (MvPolynomial.X (none : Option (Fin b_len)) :
            MvPolynomial (Option (Fin b_len)) K) p) = MvPolynomial.C (Polynomial.eval 1 p) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, Polynomial.eval_add, map_add]
      | monomial n a =>
        simp [Polynomial.aeval_monomial, Polynomial.eval_monomial, MvPolynomial.algebraMap_eq]
    exact hall_r r
  rw [hr_y1, MvPolynomial.coeff_C, ite_eq_right (fun h => absurd h.symm hα0)] at hy1
  exact hγ hy1.symm

/-- Part (2b) single-factor avoidance: for a single `F₀ ∉ W.subalgebra` with `F₀ ∉ (H, G)`,
for Zariski-general `γ ∈ Z(H)` no non-`y` irreducible factor of `φ_γ(G)` divides `φ_γ(F₀)`. -/
private lemma targeted_part2b_single {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e d m degG dF : ℕ} (hN : 1 ≤ N) (hd : 2 ≤ d) (hde : d ≤ e)
    (hdegG1 : 1 ≤ degG) (hdegG : degG ≤ d) (hdF1 : 1 ≤ dF) (hdF : dF ≤ d)
    (hOS24 : OS24Theorem) {B : StrengthFn e} (hB : IsAHSufficient e B)
    {U' : GradedSubspace K N e} {W : QuotGradedSubspace U'} (b : BasisLift W m)
    (hW : W.IsLiftedStrong (regH (strengthTrans B (degBasisVec e 1)) (vecLeDeg e d 2)))
    (H_poly : MvPolynomial (Fin m) K) (hH_irred : Irreducible H_poly)
    (hH_hom : H_poly.IsWeightedHomogeneous (fun i => (b.deg i).val + 1) d)
    {G F₀ : U'.quotRing} (hG_hom : IsQuotForm U' degG G) (hG_notmem : G ∉ W.subalgebra)
    (hF_hom : IsQuotForm U' dF F₀)
    (hHG_prime : (Ideal.span
      ({MvPolynomial.aeval (fun i => U'.quotMap (b.poly i)) H_poly, G} : Set U'.quotRing)).IsPrime)
    (hF_notmem : F₀ ∉ Ideal.span
      ({MvPolynomial.aeval (fun i => U'.quotMap (b.poly i)) H_poly, G} : Set U'.quotRing)) :
    ForGeneralOn K H_poly fun γ =>
      let φ := gradedQuotMap U' b γ
      let y := gradedQuotVar U' b γ
      φ G ≠ 0 →
      ∀ Q : (gradedQuotSpace U' b γ).quotRing,
        Irreducible Q → Q ∣ φ G → ¬ Associated Q y → ¬ Q ∣ φ F₀ := by
  classical
  let B1 : StrengthFn e := strengthTrans B (degBasisVec e 1)
  have hB1_asc : IsAscending B1 := isAscending_strengthTrans hB.1 _
  have hB_le_B1 : strengthLe B B1 := fun δ i => hB.1 δ _ (vecLe_add_left δ _) i
  have hB1_le_regH : strengthLe B1 (regH B1 (vecLeDeg e d 2)) :=
    (regPair_spec hB1_asc (vecLeDeg e d 2)).2.2.2.1
  have hW_B : W.IsLiftedStrong B :=
    quotGradedSubspace_isLiftedStrong_mono (fun δ i => le_trans (hB_le_B1 δ i) (hB1_le_regH δ i)) hW
  rcases exists_hull_two_forms (m := m) hN hdegG1 hdegG hdF1 hdF hde hB1_asc hW hG_hom hF_hom with
    ⟨X', b_len, bX, hDisj, hV_B1, hG_mem, hF_mem⟩
  let V := W.sup X'
  let bV := basisLift_sup b bX hDisj
  let v : Fin b_len → U'.quotRing := fun j => U'.quotMap (bX.poly j)
  have hV_B : V.IsLiftedStrong B := quotGradedSubspace_isLiftedStrong_mono hB_le_B1 hV_B1
  have hPEFC := prime_extension_and_factorial_closure hN (by omega) hB bV hV_B
  let ev : MvPolynomial (Fin m ⊕ Fin b_len) K →ₐ[K] U'.quotRing :=
    MvPolynomial.aeval (Sum.elim (fun i => U'.quotMap (b.poly i)) v)
  have hAlgIndep : AlgebraicIndependent K (Sum.elim (fun i => U'.quotMap (b.poly i)) v) := by
    have hfun : Sum.elim (fun i => U'.quotMap (b.poly i)) v =
        (fun k => U'.quotMap (bV.poly k)) ∘ finSumFinEquiv := by
      ext (i | j) <;> simp [bV, basisLift_sup, v]
    rw [hfun]
    exact hPEFC.1.comp finSumFinEquiv finSumFinEquiv.injective
  have hV_sub_eq : V.subalgebra = ev.range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    have hrange : Set.range (Sum.elim (fun i => U'.quotMap (b.poly i)) v) =
        Set.range (fun k => U'.quotMap (bV.poly k)) := by
      ext x; constructor
      · rintro ⟨(i | j), rfl⟩
        · exact ⟨finSumFinEquiv (Sum.inl i), by simp [bV, basisLift_sup]⟩
        · exact ⟨finSumFinEquiv (Sum.inr j), by simp [bV, basisLift_sup, v]⟩
      · rintro ⟨k, rfl⟩
        cases h : finSumFinEquiv.symm k with
        | inl i => exact ⟨Sum.inl i, by simp [bV, basisLift_sup, h]⟩
        | inr j => exact ⟨Sum.inr j, by simp [bV, basisLift_sup, v, h]⟩
    rw [hrange, QuotGradedSubspace.subalgebra, ← bV.span_eq, Algebra.adjoin_span]
  rcases (hV_sub_eq ▸ hG_mem) with ⟨P_G, hPG⟩
  change MvPolynomial.aeval (Sum.elim (fun i => U'.quotMap (b.poly i)) v) P_G = G at hPG
  rcases (hV_sub_eq ▸ hF_mem) with ⟨P_F, hPF⟩
  change ev P_F = F₀ at hPF
  have hev_H : ev (MvPolynomial.rename Sum.inl H_poly) =
      MvPolynomial.aeval (fun i => U'.quotMap (b.poly i)) H_poly := by
    have hcomp : ev.comp (MvPolynomial.rename (R := K) Sum.inl) =
        MvPolynomial.aeval (fun i => U'.quotMap (b.poly i)) := by
      apply MvPolynomial.algHom_ext; intro i; simp [ev]
    exact AlgHom.congr_fun hcomp H_poly
  -- Pull back `(H, G)` primality and `F₀ ∉ (H, G)` to `K[W, X']` via ideal contraction
  let ev_sub : MvPolynomial (Fin m ⊕ Fin b_len) K →ₐ[K] V.subalgebra :=
    ev.codRestrict V.subalgebra (fun p => hV_sub_eq ▸ ⟨p, rfl⟩)
  have hev_sub_bij : Function.Bijective ev_sub := by
    refine ⟨fun p₁ p₂ h => (algebraicIndependent_iff_injective_aeval.mp hAlgIndep)
      (congrArg Subtype.val h), fun ⟨y, hy⟩ => ?_⟩
    rcases (hV_sub_eq ▸ hy) with ⟨p, hp⟩
    exact ⟨p, Subtype.ext hp⟩
  let eV : MvPolynomial (Fin m ⊕ Fin b_len) K ≃ₐ[K] V.subalgebra :=
    AlgEquiv.ofBijective ev_sub hev_sub_bij
  have hcomap_eq :
      (Ideal.span ({MvPolynomial.aeval (fun i => U'.quotMap (b.poly i)) H_poly, G} :
          Set U'.quotRing)).comap ev.toRingHom =
      Ideal.span ({MvPolynomial.rename Sum.inl H_poly, P_G} : Set _) := by
    let J_poly : Ideal (MvPolynomial (Fin m ⊕ Fin b_len) K) :=
      Ideal.span ({MvPolynomial.rename Sum.inl H_poly, P_G} : Set _)
    let J_V : Ideal V.subalgebra := J_poly.map eV.toRingHom
    have hJV_map : J_V.map V.subalgebra.val =
        Ideal.span ({MvPolynomial.aeval (fun i => U'.quotMap (b.poly i)) H_poly, G} :
          Set U'.quotRing) := by
      dsimp only [J_V, J_poly]
      rw [Ideal.map_span, Ideal.map_span, Set.image_pair, Set.image_pair]
      congr 1
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      have h1 : V.subalgebra.val (eV.toRingEquiv.toRingHom (MvPolynomial.rename Sum.inl H_poly)) =
          MvPolynomial.aeval (fun i => U'.quotMap (b.poly i)) H_poly := hev_H
      have h2 : V.subalgebra.val (eV.toRingEquiv.toRingHom P_G) = G := hPG
      rw [h1, h2]
    have hcomp_ring : ev.toRingHom = V.subalgebra.val.toRingHom.comp eV.toRingHom :=
      RingHom.ext fun _ => rfl
    have hcomap_eV : Ideal.comap eV.toRingHom J_V = J_poly :=
      Ideal.comap_map_of_bijective eV.toRingHom eV.bijective
    rw [hcomp_ring, ← Ideal.comap_comap, ← hJV_map]
    have hcontr := hPEFC.2.2.1 J_V
    change Ideal.comap eV.toRingHom (Ideal.comap V.subalgebra.val (Ideal.map V.subalgebra.val J_V)) = _
    rw [hcontr]
    exact hcomap_eV
  have hI_prime : (Ideal.span ({MvPolynomial.rename Sum.inl H_poly, P_G} : Set _)).IsPrime := by
    rw [← hcomap_eq]
    exact Ideal.IsPrime.comap ev.toRingHom
  have hPF_notmem : P_F ∉ Ideal.span ({MvPolynomial.rename Sum.inl H_poly, P_G} : Set _) := by
    rw [← hcomap_eq]
    intro hmem
    have hmem' : ev P_F ∈ Ideal.span ({MvPolynomial.aeval (fun i => U'.quotMap (b.poly i)) H_poly, G} : Set U'.quotRing) := hmem
    rw [hPF] at hmem'
    exact hF_notmem hmem'
  have hPG_hom : P_G.IsWeightedHomogeneous
      (Sum.elim (fun i => (b.deg i).val + 1) (fun j => (bX.deg j).val + 1)) degG := by
    refine isWeightedHomogeneous_of_aeval_isQuotForm hAlgIndep ?_ P_G (hPG.symm ▸ hG_hom)
    rintro (i | j)
    · exact ⟨b.poly i, b.isHomogeneous i, rfl⟩
    · exact ⟨bX.poly j, bX.isHomogeneous j, rfl⟩
  have hPG_nonconst : ∃ α : Fin b_len →₀ ℕ, α ≠ 0 ∧
      ((MvPolynomial.sumAlgEquiv K (Fin b_len) (Fin m))
        (MvPolynomial.rename (Equiv.sumComm (Fin m) (Fin b_len)) P_G)).coeff α ≠ 0 := by
    by_contra hall
    push Not at hall
    let c0 : MvPolynomial (Fin m) K :=
      ((MvPolynomial.sumAlgEquiv K (Fin b_len) (Fin m))
        (MvPolynomial.rename (Equiv.sumComm (Fin m) (Fin b_len)) P_G)).coeff 0
    have hP_eq : P_G = MvPolynomial.rename Sum.inl c0 := by
      let sw : MvPolynomial (Fin m ⊕ Fin b_len) K ≃ₐ[K]
          MvPolynomial (Fin b_len) (MvPolynomial (Fin m) K) :=
        (MvPolynomial.renameEquiv K (Equiv.sumComm (Fin m) (Fin b_len))).trans
          (MvPolynomial.sumAlgEquiv K (Fin b_len) (Fin m))
      apply sw.injective
      have hsw_c0 : sw (MvPolynomial.rename Sum.inl c0) = MvPolynomial.C c0 := by
        have hallH : ∀ p : MvPolynomial (Fin m) K, sw (MvPolynomial.rename Sum.inl p) = MvPolynomial.C p := by
          intro p
          induction p using MvPolynomial.induction_on with
          | C a => rw [MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]; rfl
          | add p q ihp ihq => rw [map_add, map_add, ihp, ihq, map_add]
          | mul_X p i ihp =>
            rw [map_mul, map_mul, ihp, MvPolynomial.rename_X, map_mul]
            congr 1; simp [sw, MvPolynomial.sumAlgEquiv_X_inr]
        exact hallH c0
      rw [hsw_c0]
      ext α β
      rw [MvPolynomial.coeff_C]
      by_cases hα : α = 0
      · subst hα
        simp only [ite_true]
        rfl
      · simp only [Ne.symm hα, ite_false]
        exact congrArg (fun p : MvPolynomial (Fin m) K => p.coeff β) (hall α hα)
    apply hG_notmem
    rw [← hPG, hP_eq]
    have hcomp : ev.comp (MvPolynomial.rename (R := K) Sum.inl) =
        MvPolynomial.aeval (fun i => U'.quotMap (b.poly i)) := by
      apply MvPolynomial.algHom_ext; intro i; simp [ev]
    rw [← AlgHom.comp_apply, hcomp]
    have hW_eq : W.subalgebra = (MvPolynomial.aeval (fun i => U'.quotMap (b.poly i))).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval, QuotGradedSubspace.subalgebra, ← b.span_eq,
        Algebra.adjoin_span]
    rw [hW_eq]
    exact ⟨c0, rfl⟩
  have hG_notW := exists_nonzero_coeff_notMem_span_H_of_weight (fun j => Nat.succ_pos _) hdegG
    hH_irred.ne_zero hH_hom hPG_hom hPG_nonconst
  -- For each `j : Fin b_len`, eliminate variable `j` modulo `H_poly`
  have helim_j : ∀ j ∈ (Finset.univ : Finset (Fin b_len)),
      ForGeneralOn K H_poly fun γ =>
        ∃ A B D : MvPolynomial (Option (Fin b_len)) K,
          A * evalPolyOnQuot b γ P_G + B * evalPolyOnQuot b γ P_F = D ∧
          D ≠ 0 ∧ D.degreeOf (some j) = 0 := by
    intro j _
    rcases coprime_elim_mod_H H_poly hH_irred P_G P_F hI_prime hPF_notmem hG_notW j with
      ⟨A_j, B_j, D_j, hcong, hDj_deg, hDj_notH⟩
    rcases Ideal.mem_span_singleton.mp hcong with ⟨Q_j, hQj⟩
    rcases exists_coeff_notMem_span_H H_poly D_j hDj_notH with ⟨α, hα⟩
    refine ⟨((MvPolynomial.sumAlgEquiv K (Fin b_len) (Fin m))
        (MvPolynomial.rename (Equiv.sumComm (Fin m) (Fin b_len)) D_j)).coeff α, hα, ?_⟩
    intro γ hγH hγc
    refine ⟨evalPolyOnQuot b γ A_j, evalPolyOnQuot b γ B_j, evalPolyOnQuot b γ D_j, ?_, ?_,
      evalPolyOnQuot_degreeOf_zero b γ j D_j hDj_deg⟩
    · have hsub : evalPolyOnQuot b γ (A_j * P_G + B_j * P_F - D_j) = 0 := by
        rw [hQj, map_mul, evalPolyOnQuot_rename_inl_weightedHomog b γ H_poly hH_hom,
          hγH, map_zero, zero_mul, zero_mul]
      rw [map_sub, map_add, map_mul, map_mul, sub_eq_zero] at hsub
      exact hsub
    · intro h0
      have h1 := eval_y1_evalPolyOnQuot b γ D_j α
      rw [h0, map_zero, AddMonoidAlgebra.coeff_zero] at h1
      exact hγc h1.symm
  rcases forGeneralOn_finset_all hH_irred Finset.univ _ helim_j with ⟨g, hg, hgen⟩
  refine ⟨g, hg, fun γ hγH hγg hφG_ne Q hQ_irred hQ_dvdG hQ_ny hQ_dvdF => ?_⟩
  let φ := gradedQuotMap U' b γ
  let y := gradedQuotVar U' b γ
  let gens : Option (Fin b_len) → (gradedQuotSpace U' b γ).quotRing :=
    Option.elim' y (fun j => φ (v j))
  have hv_li : LinearIndependent K (Sum.elim (fun i => U'.quotMap (b.poly i)) v) := by
    refine LinearIndependent.sum_type b.linIndep bX.linIndep ?_
    rw [b.span_eq, bX.span_eq, disjoint_iff]
    exact quotGradedSubspace_toSubmodule_inf_eq_bot hDisj
  have hv_span : Submodule.span K (Set.range (Sum.elim (fun i => U'.quotMap (b.poly i)) v)) =
      V.toSubmodule := by
    have hrg : Set.range (Sum.elim (fun i => U'.quotMap (b.poly i)) v) =
        Set.range (fun i => U'.quotMap (b.poly i)) ∪ Set.range v := by
      ext x; simp [Sum.exists]
    rw [hrg, Submodule.span_union, b.span_eq, bX.span_eq]
    simp only [V, QuotGradedSubspace.toSubmodule, QuotGradedSubspace.sup, iSup_sup_eq]
  have hfc := factorial_closure_gradedQuot hN (by omega) hB b
    (fun i => le_sup_left) v bX.deg (fun j => Submodule.mem_sup_right (bX.mem_piece j))
    hv_li hv_span hV_B1 γ
  have h3a : (gradedQuotSpace U' b γ).IsStrong B ∧ Prime y := by
    rcases hOS24.2 with ⟨_, _, _, _, _, h3a, _, _⟩
    have h := h3a K N e m hN (by omega) B hB U' W b hW_B γ
    exact ⟨h.1, h.2.2.1⟩
  have : IsDomain (gradedQuotSpace U' b γ).quotRing :=
    (hB.2 K (N + 1) (by omega) (gradedQuotSpace U' b γ) h3a.1).2.1
  have hy_prime : Prime y := h3a.2
  have hφG_eq : φ G = MvPolynomial.aeval gens (evalPolyOnQuot b γ P_G) := by
    rw [← hPG, gradedQuotMap_aeval_sum]
  have hφF_eq : φ F₀ = MvPolynomial.aeval gens (evalPolyOnQuot b γ P_F) := by
    rw [← hPF, gradedQuotMap_aeval_sum]
  have hφG_mem : φ G ∈ Algebra.adjoin K (Set.range gens) := by
    rw [hφG_eq, Algebra.adjoin_range_eq_range_aeval]; exact ⟨_, rfl⟩
  have hφF_mem : φ F₀ ∈ Algebra.adjoin K (Set.range gens) := by
    rw [hφF_eq, Algebra.adjoin_range_eq_range_aeval]; exact ⟨_, rfl⟩
  rcases hQ_dvdG with ⟨R_G, hRG⟩
  have hQ_RG := hfc.2 (φ G) Q R_G hφG_mem hφG_ne hRG ⟨degG, isQuotForm_gradedQuotMap b γ hG_hom⟩
  rcases (Algebra.adjoin_range_eq_range_aeval K gens ▸ hQ_RG.1) with ⟨q, hq⟩
  change MvPolynomial.aeval gens q = Q at hq
  rcases (Algebra.adjoin_range_eq_range_aeval K gens ▸ hQ_RG.2) with ⟨rG, hrG⟩
  change MvPolynomial.aeval gens rG = R_G at hrG
  have hq_dvd_G : q ∣ evalPolyOnQuot b γ P_G := by
    refine ⟨rG, (algebraicIndependent_iff_injective_aeval.mp hfc.1) ?_⟩
    rw [map_mul, hq, hrG, ← hRG, hφG_eq]
  have hq_dvd_F : q ∣ evalPolyOnQuot b γ P_F := by
    by_cases hφF0 : φ F₀ = 0
    · have hPF0 : evalPolyOnQuot b γ P_F = 0 :=
        (algebraicIndependent_iff_injective_aeval.mp hfc.1) (by rw [← hφF_eq, hφF0, map_zero])
      rw [hPF0]; exact dvd_zero q
    · rcases hQ_dvdF with ⟨R_F, hRF⟩
      have hQ_RF := hfc.2 (φ F₀) Q R_F hφF_mem hφF0 hRF ⟨dF, isQuotForm_gradedQuotMap b γ hF_hom⟩
      rcases (Algebra.adjoin_range_eq_range_aeval K gens ▸ hQ_RF.2) with ⟨rF, hrF⟩
      change MvPolynomial.aeval gens rF = R_F at hrF
      refine ⟨rF, (algebraicIndependent_iff_injective_aeval.mp hfc.1) ?_⟩
      rw [map_mul, hq, hrF, ← hRF, hφF_eq]
  -- Hence `q.degreeOf (some j) = 0` for every `j : Fin b_len`
  have hq_degj : ∀ j : Fin b_len, q.degreeOf (some j) = 0 := by
    intro j
    rcases hgen γ hγH hγg j (Finset.mem_univ j) with ⟨A, B, D, hABD, hD_ne, hD_deg⟩
    have hq_dvd_D : q ∣ D := by
      rw [← hABD]
      exact dvd_add (dvd_mul_of_dvd_right hq_dvd_G A) (dvd_mul_of_dvd_right hq_dvd_F B)
    exact mvPoly_degreeOf_eq_zero_of_dvd hq_dvd_D hD_ne (some j) hD_deg
  -- `Q` is homogeneous of some degree `dq ≥ 1`, so `q` is weighted-homogeneous of weight `dq ≥ 1`
  rcases isQuotForm_of_dvd (gradedQuotSpace U' b γ) (isQuotForm_gradedQuotMap b γ hG_hom) hφG_ne
    ⟨R_G, hRG⟩ with ⟨dq, _, hQ_hom⟩
  have hdq_pos : 1 ≤ dq := by
    by_contra h0
    have hdq0 : dq = 0 := by omega
    subst hdq0
    rcases (isQuotForm_zero_iff (gradedQuotSpace U' b γ) Q).mp hQ_hom with ⟨c, rfl⟩
    have hc_ne : c ≠ 0 := fun h => hQ_irred.ne_zero (by rw [h, map_zero])
    exact hQ_irred.not_isUnit ((isUnit_iff_ne_zero.mpr hc_ne).map (algebraMap K _))
  let wOpt : Option (Fin b_len) → ℕ := Option.elim' 1 (fun j => (bX.deg j).val + 1)
  have hq_hom : q.IsWeightedHomogeneous wOpt dq := by
    refine isWeightedHomogeneous_of_aeval_isQuotForm hfc.1 ?_ q (hq.symm ▸ hQ_hom)
    rintro (none | j)
    · exact ⟨MvPolynomial.X (Fin.last N), MvPolynomial.isHomogeneous_X K (Fin.last N), rfl⟩
    · exact isQuotForm_gradedQuotMap b γ ⟨bX.poly j, bX.isHomogeneous j, rfl⟩
  -- Every monomial in `q.support` is `Finsupp.single none dq`, so `y ∣ Q`, hence `Associated Q y`
  have hq_eq : q = MvPolynomial.C (q.coeff (Finsupp.single none dq)) *
      (MvPolynomial.X (none : Option (Fin b_len))) ^ dq := by
    conv_lhs => rw [q.as_sum]
    have hsub : q.support ⊆ {Finsupp.single (none : Option (Fin b_len)) dq} := by
      intro μ hμ
      rw [Finset.mem_singleton]
      have hμ_some : ∀ j : Fin b_len, μ (some j) = 0 := by
        intro j
        have hle : μ (some j) ≤ q.degreeOf (some j) := by
          rw [MvPolynomial.degreeOf_eq_sup]
          exact Finset.le_sup (f := fun d : Option (Fin b_len) →₀ ℕ => d (some j)) hμ
        have := hq_degj j
        omega
      have hwt := hq_hom (MvPolynomial.mem_support_iff.mp hμ)
      have hμ_none : μ none = dq := by
        rw [Finsupp.weight_apply, Finsupp.sum] at hwt
        simp only [smul_eq_mul] at hwt
        have hsum_eq : ∑ x ∈ μ.support, μ x * wOpt x = μ none := by
          by_cases h0 : none ∈ μ.support
          · rw [Finset.sum_eq_single none]
            · simp [wOpt]
            · intro x hx hne
              cases x with
              | none => exact absurd rfl hne
              | some j => simp [hμ_some j]
            · intro h; exact absurd h0 h
          · rw [Finsupp.notMem_support_iff.mp h0]
            refine Finset.sum_eq_zero fun x hx => ?_
            cases x with
            | none => exact absurd hx h0
            | some j => simp [hμ_some j]
        omega
      ext x
      cases x with
      | none => simp [hμ_none]
      | some j => simp [hμ_some j]
    by_cases hmem : Finsupp.single (none : Option (Fin b_len)) dq ∈ q.support
    · have hsupp_eq : q.support = {Finsupp.single none dq} :=
        Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmem)
      rw [hsupp_eq, Finset.sum_singleton, MvPolynomial.monomial_eq]
      simp [Finsupp.prod_single_index]
    · have hsupp_eq : q.support = ∅ := by
        ext μ; simp only [Finset.notMem_empty, iff_false]
        intro hμ; exact hmem (Finset.mem_singleton.mp (hsub hμ) ▸ hμ)
      rw [hsupp_eq, Finset.sum_empty, MvPolynomial.notMem_support_iff.mp hmem, map_zero, zero_mul]
  have hy_dvd_Q : y ∣ Q := by
    rw [← hq, hq_eq, map_mul, map_pow]
    have hX : MvPolynomial.aeval gens (MvPolynomial.X (none : Option (Fin b_len)) :
        MvPolynomial (Option (Fin b_len)) K) = y := by
      simp [gens]
    rw [hX]
    refine ⟨MvPolynomial.aeval gens (MvPolynomial.C (q.coeff (Finsupp.single none dq))) *
      y ^ (dq - 1), ?_⟩
    have hpow : y ^ dq = y * y ^ (dq - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hdq_pos, pow_succ, mul_comm]
    rw [hpow]; ring
  rcases hy_dvd_Q with ⟨u, hu⟩
  rcases hQ_irred.isUnit_or_isUnit hu with hy_u | hu_u
  · exact hy_prime.not_isUnit hy_u
  · exact hQ_ny ⟨hu_u.unit⁻¹, by rw [hu, mul_assoc, IsUnit.mul_val_inv hu_u, mul_one]⟩


/-- **Theorem 6.1 (Targeted-Quotient Factor Survival)**: Under primality of `(H, G)R'` and
condition `(N)`, for Zariski-general `γ ∈ Z(H)` every non-`y` irreducible factor of `φ_γ(G)`
survives in `symmDiffSet (φ_γ T'_i) (φ_γ T'_j)`, placing `φ_γ(G)` in the subalgebra generated by
`symmDiffSet (φ_γ T'_i) (φ_γ T'_j) ∪ {y}` as a product of at most `deg G` elements. -/
theorem targeted_quotient_survival {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e d m degG : ℕ} (hN : 1 ≤ N) (hd : 2 ≤ d) (hde : d ≤ e)
    (hdegG1 : 1 ≤ degG) (hdegG : degG ≤ d)
    (hOS24 : OS24Theorem) {B : StrengthFn e} (hB : IsAHSufficient e B)
    {U' : GradedSubspace K N e} {W : QuotGradedSubspace U'} (b : BasisLift W m)
    (hW : W.IsLiftedStrong (regH (strengthTrans B (degBasisVec e 1)) (vecLeDeg e d 2)))
    (H_poly : MvPolynomial (Fin m) K) (hH_irred : Irreducible H_poly)
    (hH_hom : IsQuotForm U' d (MvPolynomial.aeval (fun i => U'.quotMap (b.poly i)) H_poly))
    {T₁ T₂ G : U'.quotRing} (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0)
    (hT₁_fac : ∃ L : List U'.quotRing, L.prod = T₁ ∧
      ∀ p ∈ L, p ≠ 0 ∧ ∃ dp, dp ≤ d ∧ IsQuotForm U' dp p)
    (hT₂_fac : ∃ L : List U'.quotRing, L.prod = T₂ ∧
      ∀ p ∈ L, p ≠ 0 ∧ ∃ dp, dp ≤ d ∧ IsQuotForm U' dp p)
    (hH_ndvd₁ : ¬ MvPolynomial.aeval (fun i => U'.quotMap (b.poly i)) H_poly ∣ T₁)
    (hH_ndvd₂ : ¬ MvPolynomial.aeval (fun i => U'.quotMap (b.poly i)) H_poly ∣ T₂)
    (hG_diff : G ∈ symmDiffSet T₁ T₂)
    (hG_hom : IsQuotForm U' degG G)
    (hG_notmem : G ∉ W.subalgebra)
    (hHG_prime : (Ideal.span
      ({MvPolynomial.aeval (fun i => U'.quotMap (b.poly i)) H_poly, G} : Set U'.quotRing)).IsPrime)
    (hN_cond : ∀ F ∈ symmDiffSet T₁ T₂, F ∉ W.subalgebra → ¬ Associated F G →
      F ∉ Ideal.span
        ({MvPolynomial.aeval (fun i => U'.quotMap (b.poly i)) H_poly, G} : Set U'.quotRing)) :
    let H := MvPolynomial.aeval (fun i => U'.quotMap (b.poly i)) H_poly
    ForGeneralOn K H_poly fun γ =>
      let φ := gradedQuotMap U' b γ
      let y := gradedQuotVar U' b γ
      φ T₁ ≠ 0 ∧ φ T₂ ≠ 0 ∧
      φ G ∉ Algebra.adjoin K ({y} : Set _) ∧
      (∀ Q : (gradedQuotSpace U' b γ).quotRing,
        Irreducible Q → Q ∣ φ G → ¬ Associated Q y → Q ∈ symmDiffSet (φ T₁) (φ T₂)) := by
  classical
  let B1 : StrengthFn e := strengthTrans B (degBasisVec e 1)
  have hB1_asc : IsAscending B1 := isAscending_strengthTrans hB.1 _
  have hB_le_B1 : strengthLe B B1 := fun δ i => hB.1 δ _ (vecLe_add_left δ _) i
  have hB1_le_regH : strengthLe B1 (regH B1 (vecLeDeg e d 2)) :=
    (regPair_spec hB1_asc (vecLeDeg e d 2)).2.2.2.1
  have hW_B : W.IsLiftedStrong B :=
    quotGradedSubspace_isLiftedStrong_mono (fun δ i => le_trans (hB_le_B1 δ i) (hB1_le_regH δ i)) hW
  have hU'_strong : U'.IsStrong B := gradedSubspace_isStrong_of_liftedStrong b hB.1 hW_B
  have hU'_props := hB.2 K N hN U' hU'_strong
  have : IsDomain U'.quotRing := hU'_props.2.1
  have : UniqueFactorizationMonoid U'.quotRing := hU'_props.2.2.1
  let : NormalizationMonoid U'.quotRing :=
    (UniqueFactorizationMonoid.strongNormalizationMonoid (α := U'.quotRing)).toNormalizationMonoid
  have hW_indep : AlgebraicIndependent K (fun i => U'.quotMap (b.poly i)) :=
    (prime_extension_and_factorial_closure hN (by omega) hB b hW_B).1
  have hH_whom : H_poly.IsWeightedHomogeneous (fun i => (b.deg i).val + 1) d :=
    isWeightedHomogeneous_of_aeval_isQuotForm hW_indep
      (fun i => ⟨b.poly i, b.isHomogeneous i, rfl⟩) H_poly hH_hom
  -- Part (1): `φ T₁ ≠ 0` and `φ T₂ ≠ 0`
  have hP1₁ := targeted_part1 hN hd hde hOS24 hB b hW H_poly hH_irred hT₁_fac hH_ndvd₁
  have hP1₂ := targeted_part1 hN hd hde hOS24 hB b hW H_poly hH_irred hT₂_fac hH_ndvd₂
  -- Part (2a): `φ G ∉ K[y]`
  have hP2a := targeted_part2a hN hd hde hdegG1 hdegG hB b hW H_poly hH_irred hH_whom hG_hom hG_notmem
  -- Part (2b): factor avoidance over normalized irreducible factors of `T₁ * T₂` in `symmDiffSet T₁ T₂`
  let 𝒮 : Finset U'.quotRing :=
    (UniqueFactorizationMonoid.normalizedFactors (T₁ * T₂)).toFinset.filter
      (fun F₀ => F₀ ∈ symmDiffSet T₁ T₂ ∧ ¬ Associated F₀ G)
  have hS_avoid : ∀ F₀ ∈ 𝒮,
      ForGeneralOn K H_poly fun γ =>
        let φ := gradedQuotMap U' b γ
        let y := gradedQuotVar U' b γ
        φ T₁ ≠ 0 → φ T₂ ≠ 0 → φ G ≠ 0 →
        ∀ Q : (gradedQuotSpace U' b γ).quotRing,
          Irreducible Q → Q ∣ φ G → ¬ Associated Q y → ¬ Q ∣ φ F₀ := by
    intro F₀ hF₀_mem
    have hF₀_nf : F₀ ∈ UniqueFactorizationMonoid.normalizedFactors (T₁ * T₂) :=
      Multiset.mem_toFinset.mp (Finset.mem_filter.mp hF₀_mem).1
    have hF₀_diff : F₀ ∈ symmDiffSet T₁ T₂ := (Finset.mem_filter.mp hF₀_mem).2.1
    have hF₀_nassoc : ¬ Associated F₀ G := (Finset.mem_filter.mp hF₀_mem).2.2
    have hF₀_irred : Irreducible F₀ :=
      UniqueFactorizationMonoid.irreducible_of_normalized_factor F₀ hF₀_nf
    have hF₀_dvd : F₀ ∣ T₁ * T₂ :=
      UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hF₀_nf
    have hF₀_hom_ex : ∃ dF, 1 ≤ dF ∧ dF ≤ d ∧ IsQuotForm U' dF F₀ := by
      rcases hT₁_fac with ⟨L₁, hL₁_prod, hL₁⟩
      rcases hT₂_fac with ⟨L₂, hL₂_prod, hL₂⟩
      have hprod : (L₁ ++ L₂).prod = T₁ * T₂ := by rw [List.prod_append, hL₁_prod, hL₂_prod]
      have hF₀_prime : Prime F₀ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF₀_irred
      have hprime_list : ∀ L : List U'.quotRing, F₀ ∣ L.prod → ∃ p ∈ L, F₀ ∣ p := by
        intro L
        induction L with
        | nil => intro h1; exact absurd (isUnit_of_dvd_one h1) hF₀_prime.not_isUnit
        | cons a t ih =>
          rw [List.prod_cons]
          intro h
          rcases hF₀_prime.dvd_or_dvd h with ha | ht
          · exact ⟨a, List.mem_cons_self, ha⟩
          · rcases ih ht with ⟨p, hp, hFp⟩
            exact ⟨p, List.mem_cons_of_mem a hp, hFp⟩
      have hex_p : ∃ p ∈ L₁ ++ L₂, F₀ ∣ p :=
        hprime_list (L₁ ++ L₂) (hprod.symm ▸ hF₀_dvd)
      rcases hex_p with ⟨p, hpL, hF₀_p⟩
      have hp_info : p ≠ 0 ∧ ∃ dp, dp ≤ d ∧ IsQuotForm U' dp p := by
        rcases List.mem_append.mp hpL with h | h
        · exact hL₁ p h
        · exact hL₂ p h
      rcases hp_info with ⟨hp_ne, dp, hdp_le, hdp_hom⟩
      rcases isQuotForm_of_dvd U' hdp_hom hp_ne hF₀_p with ⟨dF, hdF_le, hdF_hom⟩
      have hdF1 : 1 ≤ dF := by
        by_contra h0
        have hdF0 : dF = 0 := by omega
        subst hdF0
        rcases (isQuotForm_zero_iff U' F₀).mp hdF_hom with ⟨c, rfl⟩
        have hc_ne : c ≠ 0 := fun h => hF₀_irred.ne_zero (by rw [h, map_zero])
        exact hF₀_irred.not_isUnit ((isUnit_iff_ne_zero.mpr hc_ne).map (algebraMap K _))
      exact ⟨dF, hdF1, le_trans hdF_le hdp_le, hdF_hom⟩
    rcases hF₀_hom_ex with ⟨dF, hdF1, hdF_le, hF₀_hom⟩
    by_cases hF₀_W : F₀ ∈ W.subalgebra
    · have hW_eq : W.subalgebra = (MvPolynomial.aeval (fun i => U'.quotMap (b.poly i))).range := by
        rw [← Algebra.adjoin_range_eq_range_aeval, QuotGradedSubspace.subalgebra, ← b.span_eq,
          Algebra.adjoin_span]
      rcases (hW_eq ▸ hF₀_W) with ⟨P_F0, hPF0⟩
      change MvPolynomial.aeval (fun i => U'.quotMap (b.poly i)) P_F0 = F₀ at hPF0
      have hPF0_whom : P_F0.IsWeightedHomogeneous (fun i => (b.deg i).val + 1) dF :=
        isWeightedHomogeneous_of_aeval_isQuotForm hW_indep
          (fun i => ⟨b.poly i, b.isHomogeneous i, rfl⟩) P_F0 (hPF0.symm ▸ hF₀_hom)
      refine ⟨1, fun h1 => hH_irred.not_isUnit (isUnit_of_dvd_one (Ideal.mem_span_singleton.mp h1)),
        fun γ _ _ hφ₁ hφ₂ _ Q hQ_irred _ hQ_ny hQ_dvdF => ?_⟩
      have h3a : (gradedQuotSpace U' b γ).IsStrong B ∧ Prime (gradedQuotVar U' b γ) := by
        rcases hOS24.2 with ⟨_, _, _, _, _, h3a, _, _⟩
        have h := h3a K N e m hN (by omega) B hB U' W b hW_B γ
        exact ⟨h.1, h.2.2.1⟩
      have : IsDomain (gradedQuotSpace U' b γ).quotRing :=
        (hB.2 K (N + 1) (by omega) (gradedQuotSpace U' b γ) h3a.1).2.1
      have : UniqueFactorizationMonoid (gradedQuotSpace U' b γ).quotRing :=
        (hB.2 K (N + 1) (by omega) (gradedQuotSpace U' b γ) h3a.1).2.2.1
      have hy_prime : Prime (gradedQuotVar U' b γ) := h3a.2
      have hφF_eq : gradedQuotMap U' b γ F₀ =
          algebraMap K _ (MvPolynomial.eval γ P_F0) * (gradedQuotVar U' b γ) ^ dF := by
        rw [← hPF0, gradedQuotMap_aeval_weightedHomog b γ P_F0 hPF0_whom]
      have hφF_ne : gradedQuotMap U' b γ F₀ ≠ 0 := by
        intro h0
        have hdvd12 : gradedQuotMap U' b γ F₀ ∣ gradedQuotMap U' b γ (T₁ * T₂) :=
          map_dvd (gradedQuotMap U' b γ) hF₀_dvd
        rw [h0, zero_dvd_iff, map_mul] at hdvd12
        exact mul_ne_zero hφ₁ hφ₂ hdvd12
      have hc_ne : MvPolynomial.eval γ P_F0 ≠ 0 := by
        intro h0
        rw [h0, map_zero, zero_mul] at hφF_eq
        exact hφF_ne hφF_eq
      have hQ_dvd_ypow : Q ∣ (gradedQuotVar U' b γ) ^ dF := by
        rw [hφF_eq] at hQ_dvdF
        have hu : IsUnit (algebraMap K (gradedQuotSpace U' b γ).quotRing (MvPolynomial.eval γ P_F0)) :=
          (isUnit_iff_ne_zero.mpr hc_ne).map (algebraMap K _)
        exact (hu.dvd_mul_left).mp hQ_dvdF
      have hQ_prime : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ_irred
      have hQ_dvd_y : Q ∣ gradedQuotVar U' b γ := hQ_prime.dvd_of_dvd_pow hQ_dvd_ypow
      rcases hQ_dvd_y with ⟨u, hu⟩
      rcases hy_prime.irreducible.isUnit_or_isUnit hu with hQu | huu
      · exact hQ_irred.not_isUnit hQu
      · exact hQ_ny ⟨huu.unit, hu.symm⟩
    · have hF₀_notHG := hN_cond F₀ hF₀_diff hF₀_W hF₀_nassoc
      rcases targeted_part2b_single hN hd hde hdegG1 hdegG hdF1 hdF_le hOS24 hB b hW H_poly
          hH_irred hH_whom hG_hom hG_notmem hF₀_hom hHG_prime hF₀_notHG with ⟨gF, hgF, hgenF⟩
      exact ⟨gF, hgF, fun γ hγH hγg _ _ hφG_ne Q hQ_irred hQ_dvdG hQ_ny =>
        hgenF γ hγH hγg hφG_ne Q hQ_irred hQ_dvdG hQ_ny⟩
  have hP2b := forGeneralOn_finset_all hH_irred 𝒮 _ hS_avoid
  have hAll := forGeneralOn_and hH_irred
    (forGeneralOn_and hH_irred hP1₁ hP1₂)
    (forGeneralOn_and hH_irred hP2a hP2b)
  rcases hAll with ⟨g, hg, hgen⟩
  refine ⟨g, hg, fun γ hγH hγg => ?_⟩
  rcases hgen γ hγH hγg with ⟨⟨hφ₁, hφ₂⟩, ⟨hφG_noty, hAvoid_S⟩⟩
  refine ⟨hφ₁, hφ₂, hφG_noty, fun Q hQ_irred hQ_dvdG hQ_ny => ?_⟩
  have h3a : (gradedQuotSpace U' b γ).IsStrong B := by
    rcases hOS24.2 with ⟨_, _, _, _, _, h3a, _, _⟩
    exact (h3a K N e m hN (by omega) B hB U' W b hW_B γ).1
  have : IsDomain (gradedQuotSpace U' b γ).quotRing :=
    (hB.2 K (N + 1) (by omega) (gradedQuotSpace U' b γ) h3a).2.1
  have : UniqueFactorizationMonoid (gradedQuotSpace U' b γ).quotRing :=
    (hB.2 K (N + 1) (by omega) (gradedQuotSpace U' b γ) h3a).2.2.1
  have hφG_ne : gradedQuotMap U' b γ G ≠ 0 :=
    fun h0 => hφG_noty (h0.symm ▸ Subalgebra.zero_mem _)
  refine multiplicity_transfer (gradedQuotMap U' b γ) (Q := G) hT₁ hT₂ hφ₁ hφ₂ hG_diff
    hQ_irred hQ_dvdG ?_
  intro F hF_diff hF_nassoc hQ_dvdF
  have hF_irred : Irreducible F := hF_diff.1
  have hF_dvd12 : F ∣ T₁ * T₂ := by
    rcases hF_diff.2 with ⟨n, hn⟩
    by_cases h1 : F ^ n ∣ T₁
    · have hn_pos : 1 ≤ n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        exact hn (by simp)
      have hF_dvd1 : F ∣ T₁ := dvd_trans (dvd_pow_self F (by omega)) h1
      exact dvd_mul_of_dvd_left hF_dvd1 T₂
    · have h2 : F ^ n ∣ T₂ := by tauto
      have hn_pos : 1 ≤ n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        exact hn (by simp)
      have hF_dvd2 : F ∣ T₂ := dvd_trans (dvd_pow_self F (by omega)) h2
      exact dvd_mul_of_dvd_right hF_dvd2 T₁
  rcases UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
      (mul_ne_zero hT₁ hT₂) hF_irred hF_dvd12 with ⟨F₀, hF₀_nf, hF₀_assoc⟩
  have hF₀_diff : F₀ ∈ symmDiffSet T₁ T₂ := by
    refine ⟨UniqueFactorizationMonoid.irreducible_of_normalized_factor F₀ hF₀_nf, ?_⟩
    rcases hF_diff.2 with ⟨n, hn⟩
    refine ⟨n, fun hiff => hn ?_⟩
    rcases hF₀_assoc with ⟨u, hu⟩
    have hpow : Associated (F ^ n) (F₀ ^ n) :=
      ⟨u ^ n, by rw [← hu, mul_pow, Units.val_pow_eq_pow_val]⟩
    exact (hpow.dvd_iff_dvd_left.trans hiff).trans hpow.dvd_iff_dvd_left.symm
  have hF₀_nassoc : ¬ Associated F₀ G := fun h => hF_nassoc (hF₀_assoc.trans h)
  have hF₀_S : F₀ ∈ 𝒮 :=
    Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hF₀_nf, hF₀_diff, hF₀_nassoc⟩
  have hQ_dvdF₀ : Q ∣ gradedQuotMap U' b γ F₀ := by
    have hmap_assoc := hF₀_assoc.map (gradedQuotMap U' b γ).toMonoidHom
    exact hmap_assoc.dvd_iff_dvd_right.mp hQ_dvdF
  exact hAvoid_S F₀ hF₀_S hφ₁ hφ₂ hφG_ne Q hQ_irred hQ_dvdG hQ_ny hQ_dvdF₀

end Depth4RankBound
