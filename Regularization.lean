module

public import Defs
public import Common
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Order.WellFounded

/-!
# Regularization: Ananyan–Hochster Hull Regularization, Single-Lift Transfer, and Pointwise Criterion

Formalizes Section 2.1 and Lemma 3.4 of the paper:
- `IsRegPair` and `exists_regPair` (`Lemma 2.1` + `Corollary 2.2`): self-contained regularization
  descent using the reverse lexicographic well-order on `(Fin e → ℕ)` (top degree first) and
  well-founded recursion on valid descent steps, producing lifted-strong hulls `V ⊕ X'` with
  controlled dimension `regC` and required strength `regH`.
- `isLiftedStrong_of_single_lift` (`OS24`, Proposition 5.14(3)): elementary proof that if
  `U ⊔ L` is `strengthPlusNorm G`-strong for a single graded lift `L` of `V`, then `V` is
  `G`-lifted strong over `U`.
- `isLiftedStrong_of_le` (`§2.1`, Remark (3)): subspaces inherit lifted strength from any
  ascending strength function.
- `pointwise_criterion` (`Lemma 3.4`): upgrades pointwise-in-`δ` strength/rank bounds to ascending
  `μ` and monotone `ξ`.
-/

@[expose] public section

namespace Depth4RankBound

/-! ## 1. Reverse Lexicographic Well-Order (`§2.1`) -/

/-- Reverse lexicographic strict order `τ(ν₁) <_{lex} τ(ν₂)` (top degree `e - 1` first, `§2.1`). -/
def revLexLt {e : ℕ} (ν₁ ν₂ : Fin e → ℕ) : Prop :=
  ∃ i : Fin e, ν₁ i < ν₂ i ∧ ∀ j : Fin e, i.val < j.val → ν₁ j = ν₂ j

/-- `revLexLt` is well-founded on `Fin e → ℕ`. -/
theorem wellFounded_revLexLt (e : ℕ) : WellFounded (@revLexLt e) := by
  induction e with
  | zero =>
    exact WellFounded.intro fun ν => Acc.intro ν fun _ ⟨i, _⟩ => i.elim0
  | succ e ih =>
    let f : (Fin (e + 1) → ℕ) → ℕ × (Fin e → ℕ) :=
      fun ν => (ν (Fin.last e), fun j : Fin e => ν j.castSucc)
    have hwf : WellFounded (InvImage (Prod.Lex (· < ·) (@revLexLt e)) f) :=
      InvImage.wf f (WellFounded.prod_lex wellFounded_lt ih)
    refine Subrelation.wf ?_ hwf
    intro ν₁ ν₂ ⟨i, hi_lt, hi_eq⟩
    revert hi_lt hi_eq
    refine Fin.lastCases ?_ ?_ i
    · intro hi_lt _
      exact Prod.Lex.left _ _ hi_lt
    · intro i' hi_lt hi_eq
      have hlast : ν₁ (Fin.last e) = ν₂ (Fin.last e) :=
        hi_eq (Fin.last e) i'.isLt
      have hsub : revLexLt (fun j : Fin e => ν₁ j.castSucc) (fun j : Fin e => ν₂ j.castSucc) :=
        ⟨i', hi_lt, fun j hj => hi_eq j.castSucc hj⟩
      change Prod.Lex (· < ·) (@revLexLt e) (ν₁ (Fin.last e), _) (ν₂ (Fin.last e), _)
      rw [hlast]
      exact Prod.Lex.right _ hsub

private lemma revLexLt_trans {e : ℕ} {ν₁ ν₂ ν₃ : Fin e → ℕ}
    (h12 : revLexLt ν₁ ν₂) (h23 : revLexLt ν₂ ν₃) : revLexLt ν₁ ν₃ := by
  rcases h12 with ⟨i, hi_lt, hi_eq⟩
  rcases h23 with ⟨k, hk_lt, hk_eq⟩
  rcases lt_trichotomy i.val k.val with hik | hik | hki
  · refine ⟨k, ?_, fun j hj => (hi_eq j (lt_trans hik hj)).trans (hk_eq j hj)⟩
    rwa [hi_eq k hik]
  · have hEq : i = k := Fin.ext hik
    subst hEq
    exact ⟨i, lt_trans hi_lt hk_lt, fun j hj => (hi_eq j hj).trans (hk_eq j hj)⟩
  · refine ⟨i, ?_, fun j hj => (hi_eq j hj).trans (hk_eq j (lt_trans hki hj))⟩
    rwa [← hk_eq i hki]

/-! ## 2. Quotient Graded Subspace Operations & Finite-Dimensionality Helpers -/

/-- Direct-sum condition `V ∩ X' = 0` componentwise for graded subspaces of `U.quotRing`. -/
def QuotGradedSubspace.Disjoint {K : Type} [Field K] {N e : ℕ} {U : GradedSubspace K N e}
    (V X : QuotGradedSubspace U) : Prop :=
  ∀ i : Fin e, V.piece i ⊓ X.piece i = ⊥

/-- Componentwise sum `V ⊔ X` of graded subspaces of `U.quotRing`. -/
noncomputable def QuotGradedSubspace.sup {K : Type} [Field K] {N e : ℕ} {U : GradedSubspace K N e}
    (V X : QuotGradedSubspace U) : QuotGradedSubspace U where
  piece i := V.piece i ⊔ X.piece i
  isQuotForm i r hr := by
    rw [Submodule.mem_sup] at hr
    rcases hr with ⟨v, hv, x, hx, rfl⟩
    rcases V.isQuotForm i v hv with ⟨Fv, hFv, rfl⟩
    rcases X.isQuotForm i x hx with ⟨Fx, hFx, rfl⟩
    exact ⟨Fv + Fx, hFv.add hFx, map_add _ _ _⟩

/-- The zero graded subspace `0 ⊆ U.quotRing`. -/
noncomputable def QuotGradedSubspace.bot {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) : QuotGradedSubspace U where
  piece _ := ⊥
  isQuotForm i r hr := by
    rw [Submodule.mem_bot] at hr
    subst hr
    exact ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, map_zero _⟩

private lemma finiteDimensional_homogeneousSubmodule (K : Type) [Field K] (N d : ℕ) :
    FiniteDimensional K (MvPolynomial.homogeneousSubmodule (Fin N) K d) :=
  Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin N) K d)

private lemma finiteDimensional_of_le_homogeneous {K : Type} [Field K] {N d : ℕ}
    (W : Submodule K (MvPolynomial (Fin N) K))
    (hW : ∀ F ∈ W, F.IsHomogeneous d) :
    FiniteDimensional K W := by
  have := finiteDimensional_homogeneousSubmodule K N d
  have hle : W ≤ MvPolynomial.homogeneousSubmodule (Fin N) K d := fun F hF => hW F hF
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private lemma finiteDimensional_gradedSubspace_piece {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) (i : Fin e) :
    FiniteDimensional K (U.piece i) :=
  finiteDimensional_of_le_homogeneous (U.piece i) (U.isHomogeneous i)

private lemma finiteDimensional_of_isQuotForm {K : Type} [Field K] {N e d : ℕ}
    {U : GradedSubspace K N e} (Q : Submodule K U.quotRing)
    (hQ : ∀ r ∈ Q, IsQuotForm U d r) :
    FiniteDimensional K Q := by
  have := finiteDimensional_homogeneousSubmodule K N d
  let M := Submodule.map U.quotMap.toLinearMap (MvPolynomial.homogeneousSubmodule (Fin N) K d)
  have : FiniteDimensional K M :=
    Module.Finite.map (MvPolynomial.homogeneousSubmodule (Fin N) K d) U.quotMap.toLinearMap
  have hle : Q ≤ M := by
    intro r hr
    rcases hQ r hr with ⟨F, hF, rfl⟩
    exact ⟨F, hF, rfl⟩
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private lemma finiteDimensional_quotGradedSubspace_piece {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} (V : QuotGradedSubspace U) (i : Fin e) :
    FiniteDimensional K (V.piece i) :=
  finiteDimensional_of_isQuotForm (V.piece i) (V.isQuotForm i)

private lemma finrank_sup_le_add {K : Type} [Field K] {M : Type*} [AddCommGroup M] [Module K M]
    (A B : Submodule K M) [FiniteDimensional K A] [FiniteDimensional K B] :
    Module.finrank K ↥(A ⊔ B) ≤ Module.finrank K A + Module.finrank K B := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq A B
  omega

/-- Every submodule `P ≤ Q` over a field admits a relative complement `C ≤ Q` with
`P ⊔ C = Q` and `P ⊓ C = ⊥`. -/
private lemma exists_submodule_compl_of_le {K : Type} [Field K] {M : Type*}
    [AddCommGroup M] [Module K M] {P Q : Submodule K M} (hle : P ≤ Q) :
    ∃ C : Submodule K M, C ≤ Q ∧ P ⊔ C = Q ∧ P ⊓ C = ⊥ := by
  let P' : Submodule K Q := P.comap Q.subtype
  obtain ⟨C', hcompl⟩ := Submodule.exists_isCompl P'
  refine ⟨C'.map Q.subtype, Submodule.map_subtype_le Q C', ?_, ?_⟩
  · have hPmap : P'.map Q.subtype = P := Submodule.map_comap_subtype Q P |>.trans (inf_eq_right.mpr hle)
    rw [← hPmap, ← Submodule.map_sup, hcompl.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
  · have hPmap : P'.map Q.subtype = P := Submodule.map_comap_subtype Q P |>.trans (inf_eq_right.mpr hle)
    rw [← hPmap, ← Submodule.map_inf _ (Submodule.injective_subtype Q), hcompl.inf_eq_bot,
      Submodule.map_bot]

/-- Every subspace `Q ⊆ R_d` admits a homogeneous lift `L ⊆ S_d` mapping onto `Q` with equal
`K`-dimension. -/
private lemma exists_piece_lift {K : Type} [Field K] {N e d : ℕ}
    {U : GradedSubspace K N e} (Q : Submodule K U.quotRing)
    (hQ : ∀ r ∈ Q, IsQuotForm U d r) :
    ∃ L : Submodule K (MvPolynomial (Fin N) K),
      (∀ F ∈ L, F.IsHomogeneous d) ∧
      Submodule.map U.quotMap.toLinearMap L = Q ∧
      Module.finrank K L = Module.finrank K Q := by
  classical
  have := finiteDimensional_of_isQuotForm Q hQ
  let b := Module.finBasis K Q
  have hlift : ∀ j : Fin (Module.finrank K Q),
      ∃ F : MvPolynomial (Fin N) K, F.IsHomogeneous d ∧ U.quotMap F = (b j : U.quotRing) :=
    fun j => hQ (b j : U.quotRing) (b j).2
  choose lift hlift_hom hlift_map using hlift
  let L : Submodule K (MvPolynomial (Fin N) K) := Submodule.span K (Set.range lift)
  have hL_hom : ∀ F ∈ L, F.IsHomogeneous d := by
    have hle : L ≤ MvPolynomial.homogeneousSubmodule (Fin N) K d :=
      Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hlift_hom j)
    exact fun F hF => hle hF
  have hL_map : Submodule.map U.quotMap.toLinearMap L = Q := by
    rw [Submodule.map_span, ← Set.range_comp]
    have hcomp : (U.quotMap.toLinearMap ∘ lift) = (fun j => (b j : U.quotRing)) := by
      ext j; exact hlift_map j
    rw [hcomp]
    have hspan_top : Submodule.span K (Set.range b) = ⊤ := b.span_eq
    have := congrArg (Submodule.map Q.subtype) hspan_top
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at this
    exact this
  have hli_Q : LinearIndependent K (fun j => (b j : U.quotRing)) :=
    b.linearIndependent.map' Q.subtype (Submodule.ker_subtype Q)
  have hli_L : LinearIndependent K lift := by
    refine LinearIndependent.of_comp U.quotMap.toLinearMap ?_
    have hcomp : (U.quotMap.toLinearMap ∘ lift) = (fun j => (b j : U.quotRing)) := by
      ext j; exact hlift_map j
    rw [hcomp]
    exact hli_Q
  have hL_dim : Module.finrank K L = Module.finrank K Q := by
    rw [finrank_span_eq_card hli_L, Fintype.card_fin]
  exact ⟨L, hL_hom, hL_map, hL_dim⟩

/-- If `L ⊆ S_d` is a lift of `Q ⊆ R_d` with matching `finrank`, then `U.quotMap` is injective on
`L` (`L ∩ ⟨U⟩ = 0`). -/
private lemma lift_piece_disjoint_ker {K : Type} [Field K] {N e d : ℕ}
    {U : GradedSubspace K N e} {L : Submodule K (MvPolynomial (Fin N) K)}
    {Q : Submodule K U.quotRing}
    (hL_hom : ∀ F ∈ L, F.IsHomogeneous d)
    (hmap : Submodule.map U.quotMap.toLinearMap L = Q)
    (hdim : Module.finrank K L = Module.finrank K Q) :
    L ⊓ LinearMap.ker U.quotMap.toLinearMap = ⊥ := by
  have := finiteDimensional_of_le_homogeneous L hL_hom
  let f : L →ₗ[K] U.quotRing := U.quotMap.toLinearMap.comp L.subtype
  have hrange : LinearMap.range f = Q := by
    rw [LinearMap.range_comp, Submodule.range_subtype, hmap]
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hdim] at hrk
  have hker0 : Module.finrank K (LinearMap.ker f) = 0 := by omega
  have hker_bot : LinearMap.ker f = ⊥ := Submodule.finrank_eq_zero.mp hker0
  rw [eq_bot_iff]
  intro x ⟨hxL, hxker⟩
  have hxf : (⟨x, hxL⟩ : L) ∈ LinearMap.ker f := hxker
  rw [hker_bot, Submodule.mem_bot] at hxf
  have : x = 0 := congrArg Subtype.val hxf
  simp [this]

/-- For any graded lift `L` of `V`, `(U.sup L).dimSeq = vecAdd U.dimSeq V.dimSeq`. -/
private lemma dimSeq_sup_lift {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} {V : QuotGradedSubspace U}
    (L : GradedSubspace K N e)
    (hmap : ∀ i, Submodule.map U.quotMap.toLinearMap (L.piece i) = V.piece i)
    (hdim : ∀ i, Module.finrank K (L.piece i) = Module.finrank K (V.piece i)) :
    (U.sup L).dimSeq = vecAdd U.dimSeq V.dimSeq := by
  ext i
  have := finiteDimensional_gradedSubspace_piece U i
  have := finiteDimensional_gradedSubspace_piece L i
  have hker : L.piece i ⊓ LinearMap.ker U.quotMap.toLinearMap = ⊥ :=
    lift_piece_disjoint_ker (L.isHomogeneous i) (hmap i) (hdim i)
  have hUker : U.piece i ≤ LinearMap.ker U.quotMap.toLinearMap := by
    intro u hu
    change U.quotMap u = 0
    rw [GradedSubspace.quotMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Submodule.mem_iSup_of_mem i hu)
  have hdisj : U.piece i ⊓ L.piece i = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxU, hxL⟩
    have : x ∈ L.piece i ⊓ LinearMap.ker U.quotMap.toLinearMap := ⟨hxL, hUker hxU⟩
    rwa [hker] at this
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (U.piece i) (L.piece i)
  rw [hdisj, finrank_bot, add_zero] at hsum
  change Module.finrank K ↥(U.piece i ⊔ L.piece i) =
    Module.finrank K (U.piece i) + Module.finrank K (V.piece i)
  have := hdim i
  omega

/-- Monotonicity of `HasCollapse d k F` in `k` for nonzero `F`. -/
private lemma hasCollapse_mono {K : Type} [Field K] {N d k₁ k₂ : ℕ}
    {F : MvPolynomial (Fin N) K} (hk : k₁ ≤ k₂) (hF : F ≠ 0)
    (hcol : HasCollapse d k₁ F) : HasCollapse d k₂ F := by
  rcases hcol with ⟨G, degG, hdeg, hmem⟩
  by_cases hk1 : k₁ = 0
  · subst hk1
    have hr : Set.range G = ∅ := Set.range_eq_empty G
    rw [hr, Ideal.span_empty, Ideal.mem_bot] at hmem
    exact absurd hmem hF
  · have hpos : 0 < k₁ := Nat.pos_of_ne_zero hk1
    let idx : Fin k₂ → Fin k₁ := fun j =>
      if hj : j.val < k₁ then ⟨j.val, hj⟩ else ⟨0, hpos⟩
    refine ⟨fun j => G (idx j), fun j => degG (idx j), fun j => hdeg (idx j), ?_⟩
    refine Ideal.span_mono ?_ hmem
    rintro _ ⟨j, rfl⟩
    refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩, ?_⟩
    simp [idx, j.isLt]

/-- Combining a `t`-collapse of `F'` with a difference `F' - F` in the ideal generated by `m`
lower-degree forms yields a `(t + m)`-collapse of `F`. -/
private lemma hasCollapse_of_sub_mem_span {K : Type} [Field K] {N d t m : ℕ}
    {F F' : MvPolynomial (Fin N) K}
    (hcol : HasCollapse d t F')
    (H : Fin m → MvPolynomial (Fin N) K) (degH : Fin m → ℕ)
    (hdegH : ∀ j, 1 ≤ degH j ∧ degH j < d ∧ (H j).IsHomogeneous (degH j))
    (hsub : F' - F ∈ Ideal.span (Set.range H)) :
    HasCollapse d (t + m) F := by
  rcases hcol with ⟨G_col, degG, hdegG, hF'_span⟩
  let G_comb : Fin (t + m) → MvPolynomial (Fin N) K := fun a =>
    if ha : a.val < t then G_col ⟨a.val, ha⟩ else H ⟨a.val - t, by omega⟩
  let deg_comb : Fin (t + m) → ℕ := fun a =>
    if ha : a.val < t then degG ⟨a.val, ha⟩ else degH ⟨a.val - t, by omega⟩
  refine ⟨G_comb, deg_comb, ?_, ?_⟩
  · intro a
    dsimp only [G_comb, deg_comb]
    split_ifs with ha
    · exact hdegG ⟨a.val, ha⟩
    · exact hdegH ⟨a.val - t, by omega⟩
  · have hF_eq : F = F' - (F' - F) := by ring
    rw [hF_eq]
    refine Ideal.sub_mem _ ?_ ?_
    · refine Ideal.span_mono ?_ hF'_span
      rintro _ ⟨j, rfl⟩
      refine ⟨⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩, ?_⟩
      simp only [G_comb, j.isLt, ↓reduceDIte]
    · refine Ideal.span_mono ?_ hsub
      rintro _ ⟨j, rfl⟩
      refine ⟨⟨t + j.val, by omega⟩, ?_⟩
      have hnot : ¬ (t + j.val < t) := by omega
      simp only [G_comb, hnot, ↓reduceDIte]
      congr 1
      exact Fin.ext (Nat.add_sub_cancel_left t j.val)

/-- Degree-`k` homogeneous component of `p * q` when `q` is homogeneous of degree `d`. -/
private lemma homogeneousComponent_mul_of_isHomogeneous {K : Type} [Field K] {N : ℕ}
    (k d : ℕ) (p q : MvPolynomial (Fin N) K) (hq : q.IsHomogeneous d) :
    MvPolynomial.homogeneousComponent k (p * q) =
      if d ≤ k then MvPolynomial.homogeneousComponent (k - d) p * q else 0 := by
  have hp_sum : p = ∑ j ∈ Finset.range (p.totalDegree + 1),
      MvPolynomial.homogeneousComponent j p :=
    (MvPolynomial.sum_homogeneousComponent p).symm
  have h1 : MvPolynomial.homogeneousComponent k (p * q) =
      ∑ j ∈ Finset.range (p.totalDegree + 1),
        if k = j + d then MvPolynomial.homogeneousComponent j p * q else 0 := by
    conv_lhs => rw [hp_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hhom : (MvPolynomial.homogeneousComponent j p * q).IsHomogeneous (j + d) :=
      (MvPolynomial.homogeneousComponent_isHomogeneous j p).mul hq
    exact MvPolynomial.homogeneousComponent_of_mem hhom
  rw [h1]
  split_ifs with hdk
  · by_cases hlt : k - d < p.totalDegree + 1
    · rw [Finset.sum_eq_single (k - d)]
      · rw [ite_eq_left]; omega
      · intro j _ hne
        rw [ite_eq_right]; omega
      · intro hnot
        exact absurd (Finset.mem_range.mpr hlt) hnot
    · have hzero : MvPolynomial.homogeneousComponent (k - d) p = 0 :=
        MvPolynomial.homogeneousComponent_eq_zero (k - d) p (by omega)
      rw [hzero, zero_mul]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [ite_eq_right]; omega
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right]; omega

/-! ## 3. Regularization Pairs (`Lemma 2.1` + `Corollary 2.2`) -/

/-- The coordinatewise box `{ν : Fin e → ℕ | ∀ i, ν i ≤ μ i}`. -/
private def vecBox {e : ℕ} (μ : Fin e → ℕ) : Finset (Fin e → ℕ) :=
  Fintype.piFinset fun i => Finset.range (μ i + 1)

private lemma mem_vecBox_iff {e : ℕ} {μ ν : Fin e → ℕ} :
    ν ∈ vecBox μ ↔ vecLe ν μ := by
  simp [vecBox, vecLe]

private lemma vecBox_mono {e : ℕ} {μ₁ μ₂ : Fin e → ℕ} (h : vecLe μ₁ μ₂) :
    vecBox μ₁ ⊆ vecBox μ₂ :=
  fun _ hν => mem_vecBox_iff.mpr (vecLe_trans (mem_vecBox_iff.mp hν) h)

/-- Valid one-step regularization targets from `ν` at pivot index `r`. -/
private def regStepAt {e : ℕ} (G : StrengthFn e) (δ ν : Fin e → ℕ) (r : Fin e) :
    Finset (Fin e → ℕ) :=
  if 1 ≤ ν r then
    Fintype.piFinset fun j : Fin e =>
      if j = r then {ν r - 1}
      else if r.val < j.val then {ν j}
      else Finset.range (ν j + 2 * G (vecAdd δ ν) r + 1)
  else ∅

/-- Finite set of all valid one-step regularization targets from `ν` in `Γ_{G, δ}`. -/
private def regStepSet {e : ℕ} (G : StrengthFn e) (δ ν : Fin e → ℕ) : Finset (Fin e → ℕ) :=
  Finset.univ.biUnion fun r => regStepAt G δ ν r

private lemma mem_regStepAt_iff {e : ℕ} {G : StrengthFn e} {δ ν ν' : Fin e → ℕ} {r : Fin e} :
    ν' ∈ regStepAt G δ ν r ↔
      1 ≤ ν r ∧
      ν' r = ν r - 1 ∧
      (∀ j : Fin e, r.val < j.val → ν' j = ν j) ∧
      (∀ j : Fin e, j.val < r.val → ν' j ≤ ν j + 2 * G (vecAdd δ ν) r) := by
  unfold regStepAt
  split_ifs with hr
  · simp only [Fintype.mem_piFinset]
    constructor
    · intro h
      refine ⟨hr, ?_, ?_, ?_⟩
      · simpa using h r
      · intro j hj
        have hne : j ≠ r := fun hEq => by subst hEq; exact lt_irrefl _ hj
        simpa [hne, hj] using h j
      · intro j hj
        have hne : j ≠ r := fun hEq => by subst hEq; exact lt_irrefl _ hj
        have hnot : ¬ r.val < j.val := by omega
        have := h j
        simp only [hne, hnot, ↓reduceIte, Finset.mem_range] at this
        omega
    · rintro ⟨_, hr', hgt, hlt⟩ j
      by_cases hjr : j = r
      · subst hjr; simp [hr']
      · by_cases hgt' : r.val < j.val
        · simp [hjr, hgt', hgt j hgt']
        · have hlt' : j.val < r.val := by
            have : j.val ≠ r.val := fun h => hjr (Fin.ext h)
            omega
          simp only [hjr, hgt', ↓reduceIte, Finset.mem_range]
          have := hlt j hlt'
          omega
  · simp [hr]

private lemma revLexLt_of_mem_regStepSet {e : ℕ} {G : StrengthFn e} {δ ν ν' : Fin e → ℕ}
    (h : ν' ∈ regStepSet G δ ν) : revLexLt ν' ν := by
  rw [regStepSet, Finset.mem_biUnion] at h
  rcases h with ⟨r, _, hr⟩
  rcases mem_regStepAt_iff.mp hr with ⟨hpos, hr', hgt, _⟩
  exact ⟨r, by omega, hgt⟩

private lemma regStepSet_mono {e : ℕ} {G₁ G₂ : StrengthFn e} {δ₁ δ₂ ν : Fin e → ℕ}
    (hG : ∀ r : Fin e, G₁ (vecAdd δ₁ ν) r ≤ G₂ (vecAdd δ₂ ν) r) :
    regStepSet G₁ δ₁ ν ⊆ regStepSet G₂ δ₂ ν := by
  intro ν' hν'
  rw [regStepSet, Finset.mem_biUnion] at hν' ⊢
  rcases hν' with ⟨r, _, hr⟩
  rcases mem_regStepAt_iff.mp hr with ⟨hpos, hr', hgt, hlt⟩
  refine ⟨r, Finset.mem_univ r, mem_regStepAt_iff.mpr ⟨hpos, hr', hgt, fun j hj => ?_⟩⟩
  have := hlt j hj
  have := hG r
  omega

/-- Coordinatewise maximum dimension vector reachable from `ν` in `Γ_{G, δ}`. -/
private noncomputable def reachC {e : ℕ} (G : StrengthFn e) (δ : Fin e → ℕ) :
    (Fin e → ℕ) → (Fin e → ℕ) :=
  WellFounded.fix (wellFounded_revLexLt e) fun ν rec =>
    fun i => max (ν i)
      ((regStepSet G δ ν).attach.sup fun x => rec x.1 (revLexLt_of_mem_regStepSet x.2) i)

/-- Coordinatewise maximum strength threshold `G(δ + ν')` over `ν'` reachable from `ν` in `Γ_{G, δ}`. -/
private noncomputable def reachH {e : ℕ} (G : StrengthFn e) (δ : Fin e → ℕ) :
    (Fin e → ℕ) → (Fin e → ℕ) :=
  WellFounded.fix (wellFounded_revLexLt e) fun ν rec =>
    fun i => max (G (vecAdd δ ν) i)
      ((regStepSet G δ ν).attach.sup fun x => rec x.1 (revLexLt_of_mem_regStepSet x.2) i)

private lemma reachC_eq {e : ℕ} (G : StrengthFn e) (δ ν : Fin e → ℕ) (i : Fin e) :
    reachC G δ ν i = max (ν i)
      ((regStepSet G δ ν).attach.sup fun x => reachC G δ x.1 i) := by
  conv_lhs => unfold reachC; rw [WellFounded.fix_eq]
  rfl

private lemma reachH_eq {e : ℕ} (G : StrengthFn e) (δ ν : Fin e → ℕ) (i : Fin e) :
    reachH G δ ν i = max (G (vecAdd δ ν) i)
      ((regStepSet G δ ν).attach.sup fun x => reachH G δ x.1 i) := by
  conv_lhs => unfold reachH; rw [WellFounded.fix_eq]
  rfl

private lemma self_le_reachC {e : ℕ} (G : StrengthFn e) (δ ν : Fin e → ℕ) :
    vecLe ν (reachC G δ ν) :=
  fun i => by rw [reachC_eq]; exact le_max_left _ _

private lemma self_le_reachH {e : ℕ} (G : StrengthFn e) (δ ν : Fin e → ℕ) :
    vecLe (G (vecAdd δ ν)) (reachH G δ ν) :=
  fun i => by rw [reachH_eq]; exact le_max_left _ _

private lemma reachC_step_le {e : ℕ} {G : StrengthFn e} {δ ν ν' : Fin e → ℕ}
    (h : ν' ∈ regStepSet G δ ν) : vecLe (reachC G δ ν') (reachC G δ ν) := by
  intro i
  conv_rhs => rw [reachC_eq]
  calc reachC G δ ν' i
      ≤ (regStepSet G δ ν).attach.sup (fun x => reachC G δ x.1 i) :=
        Finset.le_sup (f := fun x : {y // y ∈ regStepSet G δ ν} => reachC G δ x.1 i)
          (Finset.mem_attach _ ⟨ν', h⟩)
    _ ≤ max (ν i) ((regStepSet G δ ν).attach.sup fun x => reachC G δ x.1 i) := le_max_right _ _

private lemma reachH_step_le {e : ℕ} {G : StrengthFn e} {δ ν ν' : Fin e → ℕ}
    (h : ν' ∈ regStepSet G δ ν) : vecLe (reachH G δ ν') (reachH G δ ν) := by
  intro i
  conv_rhs => rw [reachH_eq]
  calc reachH G δ ν' i
      ≤ (regStepSet G δ ν).attach.sup (fun x => reachH G δ x.1 i) :=
        Finset.le_sup (f := fun x : {y // y ∈ regStepSet G δ ν} => reachH G δ x.1 i)
          (Finset.mem_attach _ ⟨ν', h⟩)
    _ ≤ max (G (vecAdd δ ν) i) ((regStepSet G δ ν).attach.sup fun x => reachH G δ x.1 i) :=
        le_max_right _ _

private lemma reachC_mono {e : ℕ} {G₁ G₂ : StrengthFn e} {δ₁ δ₂ : Fin e → ℕ}
    (hG : ∀ ν r, G₁ (vecAdd δ₁ ν) r ≤ G₂ (vecAdd δ₂ ν) r) (ν : Fin e → ℕ) :
    vecLe (reachC G₁ δ₁ ν) (reachC G₂ δ₂ ν) := by
  induction ν using (wellFounded_revLexLt e).induction with
  | h ν ih =>
    intro i
    rw [reachC_eq, reachC_eq]
    refine max_le_max le_rfl ?_
    refine Finset.sup_le fun x _ => ?_
    have hx₂ : x.1 ∈ regStepSet G₂ δ₂ ν := regStepSet_mono (hG ν) x.2
    exact le_trans (ih x.1 (revLexLt_of_mem_regStepSet x.2) i)
      (Finset.le_sup (f := fun y : {z // z ∈ regStepSet G₂ δ₂ ν} => reachC G₂ δ₂ y.1 i)
        (Finset.mem_attach _ ⟨x.1, hx₂⟩))

private lemma reachH_mono {e : ℕ} {G₁ G₂ : StrengthFn e} {δ₁ δ₂ : Fin e → ℕ}
    (hG : ∀ ν r, G₁ (vecAdd δ₁ ν) r ≤ G₂ (vecAdd δ₂ ν) r) (ν : Fin e → ℕ) :
    vecLe (reachH G₁ δ₁ ν) (reachH G₂ δ₂ ν) := by
  induction ν using (wellFounded_revLexLt e).induction with
  | h ν ih =>
    intro i
    rw [reachH_eq, reachH_eq]
    refine max_le_max (hG ν i) ?_
    refine Finset.sup_le fun x _ => ?_
    have hx₂ : x.1 ∈ regStepSet G₂ δ₂ ν := regStepSet_mono (hG ν) x.2
    exact le_trans (ih x.1 (revLexLt_of_mem_regStepSet x.2) i)
      (Finset.le_sup (f := fun y : {z // z ∈ regStepSet G₂ δ₂ ν} => reachH G₂ δ₂ y.1 i)
        (Finset.mem_attach _ ⟨x.1, hx₂⟩))

/-- Explicit canonical regularization dimension bound `C_{G, μ}`. -/
private noncomputable def regCFn {e : ℕ} (G : StrengthFn e) (μ : Fin e → ℕ) : StrengthFn e :=
  fun δ i => (vecBox μ).sup fun ν => reachC G δ ν i

/-- Explicit canonical regularization strength requirement `h_{G, μ}`. -/
private noncomputable def regHFn {e : ℕ} (G : StrengthFn e) (μ : Fin e → ℕ) : StrengthFn e :=
  fun δ i => (vecBox μ).sup fun ν => reachH G δ ν i

/-- Specification of a regularization pair `(C, h)` for `(e, G, μ)` (`Lemma 2.1`). -/
def IsRegPair (e : ℕ) (G : StrengthFn e) (μ : Fin e → ℕ) (C h : StrengthFn e) : Prop :=
  IsAscending C ∧ IsAscending h ∧
  (∀ δ, vecLe μ (C δ)) ∧
  strengthLe G h ∧
  ∀ (K : Type) [Field K] [CharZero K] (N : ℕ), 1 ≤ N →
    ∀ (U : GradedSubspace K N e) (V X : QuotGradedSubspace U),
      V.IsLiftedStrong h →
      vecLe X.dimSeq μ →
      ∃ X' : QuotGradedSubspace U,
        V.Disjoint X' ∧
        (V.sup X').IsLiftedStrong G ∧
        (V.sup X).subalgebra ≤ (V.sup X').subalgebra ∧
        vecLe X'.dimSeq (C (vecAdd U.dimSeq V.dimSeq)) ∧
        (revLexLt X'.dimSeq X.dimSeq ∨
          (X' = X ∧ V.Disjoint X ∧ (V.sup X).IsLiftedStrong G)) ∧
        (∀ r : ℕ, (∀ i : Fin e, r < i.val + 1 → X.piece i = ⊥) →
          (∀ i : Fin e, r < i.val + 1 → X'.piece i = ⊥))

/-- Helper: Case 1 descent step when `V ∩ X ≠ 0` (`Lemma 2.1`). -/
private lemma reg_step_case1 {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} {V X : QuotGradedSubspace U}
    {G : StrengthFn e} (hnotdisj : ¬ V.Disjoint X) :
    ∃ X₁ : QuotGradedSubspace U,
      X₁.dimSeq ∈ regStepSet G (vecAdd U.dimSeq V.dimSeq) X.dimSeq ∧
      (V.sup X).subalgebra ≤ (V.sup X₁).subalgebra ∧
      (∀ r : ℕ, (∀ i : Fin e, r < i.val + 1 → X.piece i = ⊥) →
        (∀ i : Fin e, r < i.val + 1 → X₁.piece i = ⊥)) := by
  classical
  rw [QuotGradedSubspace.Disjoint] at hnotdisj
  push Not at hnotdisj
  rcases hnotdisj with ⟨r, hr⟩
  obtain ⟨x, hxmem, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr
  rcases hxmem with ⟨hxV, hxX⟩
  have hspan_le : Submodule.span K ({x} : Set U.quotRing) ≤ X.piece r :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxX)
  obtain ⟨W_r, hW_le, hW_sup, hW_inf⟩ := exists_submodule_compl_of_le hspan_le
  let X₁ : QuotGradedSubspace U :=
    { piece := fun j => if j = r then W_r else X.piece j
      isQuotForm := fun j y hy => by
        by_cases hj : j = r
        · subst hj; simp only [↓reduceIte] at hy; exact X.isQuotForm j y (hW_le hy)
        · simp only [hj, ↓reduceIte] at hy; exact X.isQuotForm j y hy }
  have := finiteDimensional_quotGradedSubspace_piece X r
  have : FiniteDimensional K (Submodule.span K ({x} : Set U.quotRing)) :=
    Module.Finite.of_injective (Submodule.inclusion hspan_le) (Submodule.inclusion_injective hspan_le)
  have : FiniteDimensional K W_r :=
    Module.Finite.of_injective (Submodule.inclusion hW_le) (Submodule.inclusion_injective hW_le)
  have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K ({x} : Set U.quotRing)) W_r
  rw [hW_sup, hW_inf, finrank_bot, add_zero, finrank_span_singleton hxne] at hdim_sum
  have hstep : X₁.dimSeq ∈ regStepSet G (vecAdd U.dimSeq V.dimSeq) X.dimSeq := by
    rw [regStepSet, Finset.mem_biUnion]
    refine ⟨r, Finset.mem_univ r, mem_regStepAt_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · change 1 ≤ Module.finrank K (X.piece r); omega
    · have hp : X₁.piece r = W_r := by simp [X₁]
      change Module.finrank K (X₁.piece r) = Module.finrank K (X.piece r) - 1
      rw [hp]; omega
    · intro j hj
      have hne : j ≠ r := fun h => by subst h; exact lt_irrefl _ hj
      have hp : X₁.piece j = X.piece j := by simp [X₁, hne]
      change Module.finrank K (X₁.piece j) = Module.finrank K (X.piece j)
      rw [hp]
    · intro j hj
      have hne : j ≠ r := fun h => by subst h; exact lt_irrefl _ hj
      have hp : X₁.piece j = X.piece j := by simp [X₁, hne]
      change Module.finrank K (X₁.piece j) ≤ Module.finrank K (X.piece j) + _
      rw [hp]; exact Nat.le_add_right _ _
  have hsub : (V.sup X).subalgebra ≤ (V.sup X₁).subalgebra := by
    refine Algebra.adjoin_le fun y hy => ?_
    change y ∈ (V.sup X).toSubmodule at hy
    rw [QuotGradedSubspace.toSubmodule] at hy
    refine Submodule.iSup_induction (motive := fun z => z ∈ (V.sup X₁).subalgebra)
      (p := (V.sup X).piece) hy ?_ (zero_mem _) (fun _ _ => add_mem)
    intro j z hz
    change z ∈ V.piece j ⊔ X.piece j at hz
    rw [Submodule.mem_sup] at hz
    rcases hz with ⟨v, hv, w, hw, rfl⟩
    refine add_mem ?_ ?_
    · exact Algebra.subset_adjoin (Submodule.mem_iSup_of_mem j (Submodule.mem_sup_left hv))
    · by_cases hj : j = r
      · subst hj
        rw [← hW_sup, Submodule.mem_sup] at hw
        rcases hw with ⟨a, ha, b, hb, rfl⟩
        rw [Submodule.mem_span_singleton] at ha
        rcases ha with ⟨c, rfl⟩
        refine add_mem ?_ ?_
        · exact Algebra.subset_adjoin (Submodule.mem_iSup_of_mem j
            (Submodule.mem_sup_left (Submodule.smul_mem _ c hxV)))
        · exact Algebra.subset_adjoin (Submodule.mem_iSup_of_mem j
            (Submodule.mem_sup_right (by change b ∈ if j = j then W_r else X.piece j; simp [hb])))
      · exact Algebra.subset_adjoin (Submodule.mem_iSup_of_mem j
          (Submodule.mem_sup_right (by change w ∈ if j = r then W_r else X.piece j; simp [hj, hw])))
  have hdeg : ∀ r₀ : ℕ, (∀ i : Fin e, r₀ < i.val + 1 → X.piece i = ⊥) →
      ∀ i : Fin e, r₀ < i.val + 1 → X₁.piece i = ⊥ := by
    intro r₀ hX i hi
    change (if i = r then W_r else X.piece i) = ⊥
    split_ifs with hir
    · subst hir
      rw [eq_bot_iff]
      exact le_trans hW_le (by rw [hX i hi])
    · exact hX i hi
  exact ⟨X₁, hstep, hsub, hdeg⟩

/-- Helper: Case 2 descent step when `V ∩ X = 0` and `V ⊕ X` is not `G`-lifted strong (`Lemma 2.1`). -/
private lemma reg_step_case2 {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} {V X : QuotGradedSubspace U}
    {G h : StrengthFn e}
    (hV : V.IsLiftedStrong h)
    (hh : vecLe (G (vecAdd (vecAdd U.dimSeq V.dimSeq) X.dimSeq)) (h (vecAdd U.dimSeq V.dimSeq)))
    (hdisj : V.Disjoint X)
    (hnotstrong : ¬ (V.sup X).IsLiftedStrong G) :
    ∃ X₁ : QuotGradedSubspace U,
      X₁.dimSeq ∈ regStepSet G (vecAdd U.dimSeq V.dimSeq) X.dimSeq ∧
      (V.sup X).subalgebra ≤ (V.sup X₁).subalgebra ∧
      (∀ r : ℕ, (∀ i : Fin e, r < i.val + 1 → X.piece i = ⊥) →
        (∀ i : Fin e, r < i.val + 1 → X₁.piece i = ⊥)) := by
  classical
  set δ := vecAdd U.dimSeq V.dimSeq
  set ν := X.dimSeq
  rw [QuotGradedSubspace.IsLiftedStrong] at hnotstrong
  push Not at hnotstrong
  rcases hnotstrong with ⟨L, hL_map, hL_dim, hL_notstrong⟩
  -- Compute `(U.sup L).dimSeq = vecAdd δ ν`.
  have hdim_UL : (U.sup L).dimSeq = vecAdd δ ν := by
    rw [dimSeq_sup_lift L hL_map hL_dim]
    ext i
    have := finiteDimensional_quotGradedSubspace_piece V i
    have := finiteDimensional_quotGradedSubspace_piece X i
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (V.piece i) (X.piece i)
    rw [hdisj i, finrank_bot, add_zero] at hsum
    change U.dimSeq i + Module.finrank K ↥(V.piece i ⊔ X.piece i) =
      (U.dimSeq i + V.dimSeq i) + X.dimSeq i
    change Module.finrank K ↥(V.piece i ⊔ X.piece i) = V.dimSeq i + X.dimSeq i at hsum
    omega
  -- Extract degree `r` and nonzero `P ∈ (U.sup L).piece r` with a `t`-collapse.
  rw [GradedSubspace.IsStrong] at hL_notstrong
  push Not at hL_notstrong
  rcases hL_notstrong with ⟨r, hr_notstrong⟩
  rw [IsStrongSubspace, hdim_UL] at hr_notstrong
  have hr_hom : ∀ F ∈ (U.sup L).piece r, F.IsHomogeneous (r.val + 1) := (U.sup L).isHomogeneous r
  have hr_col : ∃ P ∈ (U.sup L).piece r, P ≠ 0 ∧ HasCollapse (r.val + 1) (G (vecAdd δ ν) r) P := by
    by_contra hall
    push Not at hall
    exact hr_notstrong ⟨hr_hom, hall⟩
  rcases hr_col with ⟨P, hP_mem, hP_ne, hP_col⟩
  set t := G (vecAdd δ ν) r
  -- Decompose `P = u + l` with `u ∈ U.piece r`, `l ∈ L.piece r`, and `quotMap l = v + x`.
  have hP_sup : P ∈ U.piece r ⊔ L.piece r := hP_mem
  rw [Submodule.mem_sup] at hP_sup
  rcases hP_sup with ⟨u, hu, l, hl, rfl⟩
  have hl_quot : U.quotMap l ∈ V.piece r ⊔ X.piece r := by
    have : U.quotMap l ∈ Submodule.map U.quotMap.toLinearMap (L.piece r) := ⟨l, hl, rfl⟩
    rwa [hL_map r] at this
  rw [Submodule.mem_sup] at hl_quot
  rcases hl_quot with ⟨v, hv, x, hx, hlvx⟩
  -- Prove `x ≠ 0` by restricting `L` to a lift `L_V` of `V`.
  have hx_ne : x ≠ 0 := by
    intro hx0
    subst hx0
    rw [add_zero] at hlvx
    let L_V : GradedSubspace K N e :=
      { piece := fun i => L.piece i ⊓ Submodule.comap U.quotMap.toLinearMap (V.piece i)
        isHomogeneous := fun i F hF => L.isHomogeneous i F hF.1 }
    have hLV_map : ∀ i, Submodule.map U.quotMap.toLinearMap (L_V.piece i) = V.piece i := by
      intro i
      ext y
      constructor
      · rintro ⟨F, ⟨_, hFV⟩, rfl⟩; exact hFV
      · intro hy
        have hy' : y ∈ (V.sup X).piece i := Submodule.mem_sup_left hy
        rw [← hL_map i] at hy'
        rcases hy' with ⟨F, hFL, rfl⟩
        exact ⟨F, ⟨hFL, hy⟩, rfl⟩
    have hLV_dim : ∀ i, Module.finrank K (L_V.piece i) = Module.finrank K (V.piece i) := by
      intro i
      have := finiteDimensional_gradedSubspace_piece L i
      have := finiteDimensional_gradedSubspace_piece L_V i
      have hker := lift_piece_disjoint_ker (L.isHomogeneous i) (hL_map i) (hL_dim i)
      let f : L_V.piece i →ₗ[K] U.quotRing := U.quotMap.toLinearMap.comp (L_V.piece i).subtype
      have hrange : LinearMap.range f = V.piece i := by
        rw [LinearMap.range_comp, Submodule.range_subtype, hLV_map i]
      have hker_f : LinearMap.ker f = ⊥ := by
        rw [eq_bot_iff]
        rintro ⟨F, hFL, _⟩ hF0
        have : F ∈ L.piece i ⊓ LinearMap.ker U.quotMap.toLinearMap := ⟨hFL, hF0⟩
        rw [hker, Submodule.mem_bot] at this
        exact Subtype.ext this
      have hrk := LinearMap.finrank_range_add_finrank_ker f
      rw [hrange, hker_f, finrank_bot, add_zero] at hrk
      exact hrk.symm
    have hLV_strong : (U.sup L_V).IsStrong h := hV L_V hLV_map hLV_dim
    have hdim_ULV : (U.sup L_V).dimSeq = δ := dimSeq_sup_lift L_V hLV_map hLV_dim
    have hP_in_ULV : u + l ∈ (U.sup L_V).piece r :=
      Submodule.add_mem _ (Submodule.mem_sup_left hu)
        (Submodule.mem_sup_right ⟨hl, by change U.quotMap l ∈ V.piece r; rw [← hlvx]; exact hv⟩)
    have hcol_h : HasCollapse (r.val + 1) (h (U.sup L_V).dimSeq r) (u + l) := by
      rw [hdim_ULV]
      exact hasCollapse_mono (hh r) hP_ne hP_col
    exact (hLV_strong r).2 (u + l) hP_in_ULV hP_ne hcol_h
  -- Extract homogeneous collapse `u + l = ∑ a : Fin t, B' a * A a` with `1 ≤ degA a, degB a < r + 1`.
  rcases hP_col with ⟨A, degA, hdegA, hP_span⟩
  rw [Ideal.mem_span_range_iff_exists_fun] at hP_span
  rcases hP_span with ⟨B, hB_eq⟩
  let degB : Fin t → ℕ := fun a => r.val + 1 - degA a
  let B' : Fin t → MvPolynomial (Fin N) K := fun a => MvPolynomial.homogeneousComponent (degB a) (B a)
  have hP_hom_eq : u + l = ∑ a : Fin t, B' a * A a := by
    have h1 := congrArg (MvPolynomial.homogeneousComponent (r.val + 1)) hB_eq.symm
    rw [MvPolynomial.homogeneousComponent_of_mem (hr_hom (u + l) hP_mem)] at h1
    simp only [↓reduceIte, map_sum] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hle : degA a ≤ r.val + 1 := le_of_lt (hdegA a).2.1
    rw [homogeneousComponent_mul_of_isHomogeneous (r.val + 1) (degA a) (B a) (A a) (hdegA a).2.2]
    simp only [hle, ↓reduceIte]
    rfl
  have hquot_eq : v + x = ∑ a : Fin t, U.quotMap (B' a) * U.quotMap (A a) := by
    have hu0 : U.quotMap u = 0 := by
      rw [GradedSubspace.quotMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Submodule.mem_iSup_of_mem r hu)
    have hq := congrArg U.quotMap hP_hom_eq
    rw [map_add, hu0, zero_add, ← hlvx, map_sum] at hq
    simpa [map_mul] using hq
  -- Replace `K ∙ x` in `X.piece r` by a complement `W_r` and adjoin collapse factors below `r`.
  have hspan_le : Submodule.span K ({x} : Set U.quotRing) ≤ X.piece r :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  obtain ⟨W_r, hW_le, hW_sup, hW_inf⟩ := exists_submodule_compl_of_le hspan_le
  let pieceAdd : Fin e → Submodule K U.quotRing := fun j =>
    Submodule.span K (Set.range fun a : Fin t => if degA a = j.val + 1 then U.quotMap (A a) else 0) ⊔
    Submodule.span K (Set.range fun a : Fin t => if degB a = j.val + 1 then U.quotMap (B' a) else 0)
  have hpieceAdd_quot : ∀ j, ∀ y ∈ pieceAdd j, IsQuotForm U (j.val + 1) y := by
    intro j y hy
    have hle : pieceAdd j ≤ Submodule.map U.quotMap.toLinearMap
        (MvPolynomial.homogeneousSubmodule (Fin N) K (j.val + 1)) := by
      refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨a, rfl⟩
        dsimp only
        split_ifs with ha
        · exact ⟨A a, ha ▸ (hdegA a).2.2, rfl⟩
        · exact ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, map_zero _⟩
      · rintro _ ⟨a, rfl⟩
        dsimp only
        split_ifs with hb
        · exact ⟨B' a, hb ▸ MvPolynomial.homogeneousComponent_isHomogeneous (degB a) (B a), rfl⟩
        · exact ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, map_zero _⟩
    rcases hle hy with ⟨F, hF, rfl⟩
    exact ⟨F, hF, rfl⟩
  let X₁ : QuotGradedSubspace U :=
    { piece := fun j =>
        if j = r then W_r
        else if j.val < r.val then X.piece j ⊔ pieceAdd j
        else X.piece j
      isQuotForm := fun j y hy => by
        by_cases hjr : j = r
        · subst hjr; simp only [↓reduceIte] at hy; exact X.isQuotForm j y (hW_le hy)
        · by_cases hlt : j.val < r.val
          · simp only [hjr, hlt, ↓reduceIte, Submodule.mem_sup] at hy
            rcases hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
            rcases X.isQuotForm j y₁ hy₁ with ⟨F₁, hF₁, rfl⟩
            rcases hpieceAdd_quot j y₂ hy₂ with ⟨F₂, hF₂, rfl⟩
            exact ⟨F₁ + F₂, hF₁.add hF₂, map_add _ _ _⟩
          · simp only [hjr, hlt, ↓reduceIte] at hy; exact X.isQuotForm j y hy }
  have := finiteDimensional_quotGradedSubspace_piece X r
  have : FiniteDimensional K (Submodule.span K ({x} : Set U.quotRing)) :=
    Module.Finite.of_injective (Submodule.inclusion hspan_le) (Submodule.inclusion_injective hspan_le)
  have : FiniteDimensional K W_r :=
    Module.Finite.of_injective (Submodule.inclusion hW_le) (Submodule.inclusion_injective hW_le)
  have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K ({x} : Set U.quotRing)) W_r
  rw [hW_sup, hW_inf, finrank_bot, add_zero, finrank_span_singleton hx_ne] at hdim_sum
  -- Verify `X₁.dimSeq ∈ regStepSet G δ ν`.
  have hstep : X₁.dimSeq ∈ regStepSet G δ ν := by
    rw [regStepSet, Finset.mem_biUnion]
    refine ⟨r, Finset.mem_univ r, mem_regStepAt_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · change 1 ≤ Module.finrank K (X.piece r); omega
    · have hp : X₁.piece r = W_r := by simp [X₁]
      change Module.finrank K (X₁.piece r) = Module.finrank K (X.piece r) - 1
      rw [hp]; omega
    · intro j hj
      have hne : j ≠ r := fun h => by subst h; exact lt_irrefl _ hj
      have hnot : ¬ j.val < r.val := by omega
      have hp : X₁.piece j = X.piece j := by simp [X₁, hne, hnot]
      change Module.finrank K (X₁.piece j) = Module.finrank K (X.piece j)
      rw [hp]
    · intro j hj
      have hne : j ≠ r := fun h => by subst h; exact lt_irrefl _ hj
      have := finiteDimensional_quotGradedSubspace_piece X j
      have := finiteDimensional_of_isQuotForm (pieceAdd j) (hpieceAdd_quot j)
      have hp : X₁.piece j = X.piece j ⊔ pieceAdd j := by simp [X₁, hne, hj]
      change Module.finrank K (X₁.piece j) ≤ Module.finrank K (X.piece j) + 2 * t
      rw [hp]
      have h1 : Module.finrank K ↥(X.piece j ⊔ pieceAdd j) ≤
          Module.finrank K (X.piece j) + Module.finrank K (pieceAdd j) :=
        finrank_sup_le_add _ _
      have hA_fin : Module.finrank K (Submodule.span K
          (Set.range fun a : Fin t => if degA a = j.val + 1 then U.quotMap (A a) else 0)) ≤ t :=
        le_trans (finrank_range_le_card _) (by simp)
      have hB_fin : Module.finrank K (Submodule.span K
          (Set.range fun a : Fin t => if degB a = j.val + 1 then U.quotMap (B' a) else 0)) ≤ t :=
        le_trans (finrank_range_le_card _) (by simp)
      have : FiniteDimensional K (Submodule.span K
          (Set.range fun a : Fin t => if degA a = j.val + 1 then U.quotMap (A a) else 0)) :=
        FiniteDimensional.span_of_finite K (Set.finite_range _)
      have : FiniteDimensional K (Submodule.span K
          (Set.range fun a : Fin t => if degB a = j.val + 1 then U.quotMap (B' a) else 0)) :=
        FiniteDimensional.span_of_finite K (Set.finite_range _)
      have h2 : Module.finrank K (pieceAdd j) ≤ t + t :=
        le_trans (finrank_sup_le_add _ _) (Nat.add_le_add hA_fin hB_fin)
      omega
  -- Verify `(V.sup X).subalgebra ≤ (V.sup X₁).subalgebra`.
  have hsub : (V.sup X).subalgebra ≤ (V.sup X₁).subalgebra := by
    have hx_in : x ∈ (V.sup X₁).subalgebra := by
      have hx_eq : x = -v + ∑ a : Fin t, U.quotMap (B' a) * U.quotMap (A a) := by
        rw [← hquot_eq]; ring
      rw [hx_eq]
      refine add_mem (neg_mem ?_) (sum_mem fun a _ => mul_mem ?_ ?_)
      · exact Algebra.subset_adjoin (Submodule.mem_iSup_of_mem r (Submodule.mem_sup_left hv))
      · have hdegA_pos : 1 ≤ degA a := (hdegA a).1
        have hdegA_lt : degA a < r.val + 1 := (hdegA a).2.1
        have hr_lt : r.val < e := r.isLt
        have hdegB_pos : 1 ≤ degB a := by dsimp only [degB]; omega
        have hdegB_lt : degB a < r.val + 1 := by dsimp only [degB]; omega
        let jB : Fin e := ⟨degB a - 1, by omega⟩
        have hjB_lt : jB.val < r.val := by change degB a - 1 < r.val; omega
        have hjB_ne : jB ≠ r := fun h => by rw [h] at hjB_lt; exact lt_irrefl _ hjB_lt
        have hjB_eq : degB a = jB.val + 1 := by change degB a = (degB a - 1) + 1; omega
        refine Algebra.subset_adjoin (Submodule.mem_iSup_of_mem jB (Submodule.mem_sup_right ?_))
        change U.quotMap (B' a) ∈ if jB = r then W_r else if jB.val < r.val then X.piece jB ⊔ pieceAdd jB else X.piece jB
        simp only [hjB_ne, hjB_lt, ↓reduceIte]
        refine Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.subset_span ?_))
        exact ⟨a, by simp [hjB_eq]⟩
      · have hdegA_pos : 1 ≤ degA a := (hdegA a).1
        have hdegA_lt : degA a < r.val + 1 := (hdegA a).2.1
        have hr_lt : r.val < e := r.isLt
        let jA : Fin e := ⟨degA a - 1, by omega⟩
        have hjA_lt : jA.val < r.val := by change degA a - 1 < r.val; omega
        have hjA_ne : jA ≠ r := fun h => by rw [h] at hjA_lt; exact lt_irrefl _ hjA_lt
        have hjA_eq : degA a = jA.val + 1 := by change degA a = (degA a - 1) + 1; omega
        refine Algebra.subset_adjoin (Submodule.mem_iSup_of_mem jA (Submodule.mem_sup_right ?_))
        change U.quotMap (A a) ∈ if jA = r then W_r else if jA.val < r.val then X.piece jA ⊔ pieceAdd jA else X.piece jA
        simp only [hjA_ne, hjA_lt, ↓reduceIte]
        refine Submodule.mem_sup_right (Submodule.mem_sup_left (Submodule.subset_span ?_))
        exact ⟨a, by simp [hjA_eq]⟩
    refine Algebra.adjoin_le fun y hy => ?_
    change y ∈ (V.sup X).toSubmodule at hy
    rw [QuotGradedSubspace.toSubmodule] at hy
    refine Submodule.iSup_induction (motive := fun z => z ∈ (V.sup X₁).subalgebra)
      (p := (V.sup X).piece) hy ?_ (zero_mem _) (fun _ _ => add_mem)
    intro j z hz
    change z ∈ V.piece j ⊔ X.piece j at hz
    rw [Submodule.mem_sup] at hz
    rcases hz with ⟨v', hv', w, hw, rfl⟩
    refine add_mem ?_ ?_
    · exact Algebra.subset_adjoin (Submodule.mem_iSup_of_mem j (Submodule.mem_sup_left hv'))
    · by_cases hjr : j = r
      · subst hjr
        rw [← hW_sup, Submodule.mem_sup] at hw
        rcases hw with ⟨a, ha, b, hb, rfl⟩
        rw [Submodule.mem_span_singleton] at ha
        rcases ha with ⟨c, rfl⟩
        refine add_mem (Subalgebra.smul_mem _ hx_in c) ?_
        exact Algebra.subset_adjoin (Submodule.mem_iSup_of_mem j
          (Submodule.mem_sup_right (by change b ∈ if j = j then W_r else _; simp [hb])))
      · refine Algebra.subset_adjoin (Submodule.mem_iSup_of_mem j (Submodule.mem_sup_right ?_))
        change w ∈ if j = r then W_r else if j.val < r.val then X.piece j ⊔ pieceAdd j else X.piece j
        simp only [hjr, ↓reduceIte]
        split_ifs
        · exact Submodule.mem_sup_left hw
        · exact hw
  -- Verify degree preservation.
  have hdeg : ∀ r₀ : ℕ, (∀ i : Fin e, r₀ < i.val + 1 → X.piece i = ⊥) →
      ∀ i : Fin e, r₀ < i.val + 1 → X₁.piece i = ⊥ := by
    intro r₀ hX i hi
    have hr_le : r.val + 1 ≤ r₀ := by
      by_contra hlt
      push Not at hlt
      have := hX r hlt
      rw [this, Submodule.mem_bot] at hx
      exact hx_ne hx
    have hne : i ≠ r := fun h => by subst h; omega
    have hnotlt : ¬ i.val < r.val := by omega
    change (if i = r then W_r else if i.val < r.val then X.piece i ⊔ pieceAdd i else X.piece i) = ⊥
    simp [hne, hnotlt, hX i hi]
  exact ⟨X₁, hstep, hsub, hdeg⟩

/-- Well-founded regularization descent along `revLexLt` (`Lemma 2.1(b)`). -/
private lemma reg_descent {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} {V : QuotGradedSubspace U}
    {G h : StrengthFn e} (hV : V.IsLiftedStrong h)
    (ν : Fin e → ℕ) :
    ∀ (X : QuotGradedSubspace U),
      X.dimSeq = ν →
      vecLe (reachH G (vecAdd U.dimSeq V.dimSeq) ν) (h (vecAdd U.dimSeq V.dimSeq)) →
      ∃ X' : QuotGradedSubspace U,
        V.Disjoint X' ∧
        (V.sup X').IsLiftedStrong G ∧
        (V.sup X).subalgebra ≤ (V.sup X').subalgebra ∧
        vecLe X'.dimSeq (reachC G (vecAdd U.dimSeq V.dimSeq) ν) ∧
        (revLexLt X'.dimSeq X.dimSeq ∨
          (X' = X ∧ V.Disjoint X ∧ (V.sup X).IsLiftedStrong G)) ∧
        (∀ r : ℕ, (∀ i : Fin e, r < i.val + 1 → X.piece i = ⊥) →
          (∀ i : Fin e, r < i.val + 1 → X'.piece i = ⊥)) := by
  induction ν using (wellFounded_revLexLt e).induction with
  | h ν ih =>
    intro X hXν hh
    by_cases hdone : V.Disjoint X ∧ (V.sup X).IsLiftedStrong G
    · refine ⟨X, hdone.1, hdone.2, le_rfl, ?_, Or.inr ⟨rfl, hdone.1, hdone.2⟩, fun _ h => h⟩
      rw [hXν]
      exact self_le_reachC G (vecAdd U.dimSeq V.dimSeq) ν
    · have hstep_ex : ∃ X₁ : QuotGradedSubspace U,
          X₁.dimSeq ∈ regStepSet G (vecAdd U.dimSeq V.dimSeq) X.dimSeq ∧
          (V.sup X).subalgebra ≤ (V.sup X₁).subalgebra ∧
          (∀ r : ℕ, (∀ i : Fin e, r < i.val + 1 → X.piece i = ⊥) →
            (∀ i : Fin e, r < i.val + 1 → X₁.piece i = ⊥)) := by
        by_cases hdisj : V.Disjoint X
        · have hnotstrong : ¬ (V.sup X).IsLiftedStrong G := fun hs => hdone ⟨hdisj, hs⟩
          have hG_le_h : vecLe (G (vecAdd (vecAdd U.dimSeq V.dimSeq) X.dimSeq))
              (h (vecAdd U.dimSeq V.dimSeq)) := by
            rw [hXν]
            exact vecLe_trans (self_le_reachH G (vecAdd U.dimSeq V.dimSeq) ν) hh
          exact reg_step_case2 hV hG_le_h hdisj hnotstrong
        · exact reg_step_case1 hdisj
      rcases hstep_ex with ⟨X₁, hstep, hsub₁, hdeg₁⟩
      rw [hXν] at hstep
      have hlt : revLexLt X₁.dimSeq ν := revLexLt_of_mem_regStepSet hstep
      have hh₁ : vecLe (reachH G (vecAdd U.dimSeq V.dimSeq) X₁.dimSeq)
          (h (vecAdd U.dimSeq V.dimSeq)) :=
        vecLe_trans (reachH_step_le hstep) hh
      rcases ih X₁.dimSeq hlt X₁ rfl hh₁ with
        ⟨X', hdisj', hstrong', hsub', hdim', hlex', hdeg'⟩
      refine ⟨X', hdisj', hstrong', le_trans hsub₁ hsub',
        vecLe_trans hdim' (reachC_step_le hstep), Or.inl ?_, fun r hr => hdeg' r (hdeg₁ r hr)⟩
      rw [hXν]
      rcases hlex' with hlt' | ⟨rfl, _, _⟩
      · exact revLexLt_trans hlt' hlt
      · exact hlt

/-- **Lemma 2.1 (Regularization)**: For every ascending `G` and bound vector `μ`, there exists a
regularization pair `(C, h)` satisfying all clauses of `IsRegPair`, monotone in `(G, μ)`. -/
theorem exists_regPair (e : ℕ) :
    ∃ (regC regH : StrengthFn e → (Fin e → ℕ) → StrengthFn e),
      (∀ G μ, IsAscending G → IsRegPair e G μ (regC G μ) (regH G μ)) ∧
      (∀ G₁ G₂ μ₁ μ₂, IsAscending G₁ → IsAscending G₂ → strengthLe G₁ G₂ → vecLe μ₁ μ₂ →
        strengthLe (regC G₁ μ₁) (regC G₂ μ₂) ∧ strengthLe (regH G₁ μ₁) (regH G₂ μ₂)) := by
  refine ⟨@regCFn e, @regHFn e, ?_, ?_⟩
  · intro G μ hG
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- `IsAscending (regCFn G μ)`
      intro δ₁ δ₂ hδ i
      refine Finset.sup_le fun ν hν => ?_
      exact le_trans (reachC_mono (fun ν' r => hG _ _ (vecAdd_mono hδ (vecLe_refl ν')) r) ν i)
        (Finset.le_sup (f := fun ν => reachC G δ₂ ν i) hν)
    · -- `IsAscending (regHFn G μ)`
      intro δ₁ δ₂ hδ i
      refine Finset.sup_le fun ν hν => ?_
      exact le_trans (reachH_mono (fun ν' r => hG _ _ (vecAdd_mono hδ (vecLe_refl ν')) r) ν i)
        (Finset.le_sup (f := fun ν => reachH G δ₂ ν i) hν)
    · -- `∀ δ, vecLe μ (regCFn G μ δ)`
      intro δ i
      exact le_trans (self_le_reachC G δ μ i)
        (Finset.le_sup (f := fun ν => reachC G δ ν i) (mem_vecBox_iff.mpr (vecLe_refl μ)))
    · -- `strengthLe G (regHFn G μ)`
      intro δ i
      have h0mem : (fun _ : Fin e => 0) ∈ vecBox μ :=
        mem_vecBox_iff.mpr (fun _ => Nat.zero_le _)
      have hadd0 : vecAdd δ (fun _ : Fin e => 0) = δ := by ext j; simp [vecAdd]
      calc G δ i = G (vecAdd δ (fun _ => 0)) i := by rw [hadd0]
        _ ≤ reachH G δ (fun _ => 0) i := self_le_reachH G δ (fun _ => 0) i
        _ ≤ regHFn G μ δ i := Finset.le_sup (f := fun ν => reachH G δ ν i) h0mem
    · -- Regularization descent
      intro K _ _ N _ U V X hV hXμ
      have hXmem : X.dimSeq ∈ vecBox μ := mem_vecBox_iff.mpr hXμ
      have hh : vecLe (reachH G (vecAdd U.dimSeq V.dimSeq) X.dimSeq)
          (regHFn G μ (vecAdd U.dimSeq V.dimSeq)) :=
        fun i => Finset.le_sup (f := fun ν => reachH G (vecAdd U.dimSeq V.dimSeq) ν i) hXmem
      rcases reg_descent hV X.dimSeq X rfl hh with
        ⟨X', hdisj', hstrong', hsub', hdim', hlex', hdeg'⟩
      refine ⟨X', hdisj', hstrong', hsub', ?_, hlex', hdeg'⟩
      exact vecLe_trans hdim'
        (fun i => Finset.le_sup (f := fun ν => reachC G (vecAdd U.dimSeq V.dimSeq) ν i) hXmem)
  · intro G₁ G₂ μ₁ μ₂ _ _ hG hμ
    constructor
    · intro δ i
      refine Finset.sup_le fun ν hν => ?_
      exact le_trans (reachC_mono (fun ν' r => hG (vecAdd δ ν') r) ν i)
        (Finset.le_sup (f := fun ν => reachC G₂ δ ν i) (vecBox_mono hμ hν))
    · intro δ i
      refine Finset.sup_le fun ν hν => ?_
      exact le_trans (reachH_mono (fun ν' r => hG (vecAdd δ ν') r) ν i)
        (Finset.le_sup (f := fun ν => reachH G₂ δ ν i) (vecBox_mono hμ hν))

/-- Chosen canonical regularization dimension bound `regC G μ`. -/
noncomputable def regC {e : ℕ} (G : StrengthFn e) (μ : Fin e → ℕ) : StrengthFn e :=
  (exists_regPair e).choose G μ

/-- Chosen canonical regularization strength requirement `regH G μ`. -/
noncomputable def regH {e : ℕ} (G : StrengthFn e) (μ : Fin e → ℕ) : StrengthFn e :=
  (exists_regPair e).choose_spec.choose G μ

lemma regPair_spec {e : ℕ} {G : StrengthFn e} (hG : IsAscending G) (μ : Fin e → ℕ) :
    IsRegPair e G μ (regC G μ) (regH G μ) :=
  (exists_regPair e).choose_spec.choose_spec.1 G μ hG

lemma regPair_mono {e : ℕ} {G₁ G₂ : StrengthFn e} {μ₁ μ₂ : Fin e → ℕ}
    (hG₁ : IsAscending G₁) (hG₂ : IsAscending G₂) (hG : strengthLe G₁ G₂) (hμ : vecLe μ₁ μ₂) :
    strengthLe (regC G₁ μ₁) (regC G₂ μ₂) ∧ strengthLe (regH G₁ μ₁) (regH G₂ μ₂) :=
  (exists_regPair e).choose_spec.choose_spec.2 G₁ G₂ μ₁ μ₂ hG₁ hG₂ hG hμ

/-! ## 4. Single-Lift Transfer (`OS24`, Prop 5.14(3)) and Subspace Inheritance (`§2.1`) -/

/-- **Single-lift to all-lift transfer (`OS24`, Proposition 5.14(3))**: If `U ⊔ L` is
`strengthPlusNorm G`-strong in `S` for a single graded lift `L` of `V ⊆ R = S / ⟨U⟩`, then `V` is
`G`-lifted strong over `U` (every graded lift `L'` gives `U ⊔ L'` `G`-strong). -/
theorem isLiftedStrong_of_single_lift {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} {V : QuotGradedSubspace U} {G : StrengthFn e}
    (hG : IsAscending G)
    (L : GradedSubspace K N e)
    (hmap : ∀ i, Submodule.map U.quotMap.toLinearMap (L.piece i) = V.piece i)
    (hdim : ∀ i, Module.finrank K (L.piece i) = Module.finrank K (V.piece i))
    (hStrong : (U.sup L).IsStrong (strengthPlusNorm G)) :
    V.IsLiftedStrong G := by
  classical
  let _ := hG
  intro L' hmap' hdim' i
  have hdim_eq : (U.sup L').dimSeq = (U.sup L).dimSeq := by
    rw [dimSeq_sup_lift L' hmap' hdim', dimSeq_sup_lift L hmap hdim]
  refine ⟨(U.sup L').isHomogeneous i, fun F' hF' hF'_ne hcol' => ?_⟩
  rw [hdim_eq] at hcol'
  -- Decompose `F' = u + l'` and find `l ∈ L.piece i` with `U.quotMap l = U.quotMap l'`.
  have hF'_sup : F' ∈ U.piece i ⊔ L'.piece i := hF'
  rw [Submodule.mem_sup] at hF'_sup
  rcases hF'_sup with ⟨u, hu, l', hl', rfl⟩
  have hl'_quot : U.quotMap l' ∈ V.piece i := by
    rw [← hmap' i]; exact ⟨l', hl', rfl⟩
  rw [← hmap i] at hl'_quot
  rcases hl'_quot with ⟨l, hl, hl_eq⟩
  have hl_eq' : U.quotMap l = U.quotMap l' := hl_eq
  have hdiff_mem : l' - l ∈ U.ideal := by
    have h0 : U.quotMap (l' - l) = 0 := by rw [map_sub, hl_eq', sub_self]
    rwa [GradedSubspace.quotMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at h0
  -- Choose a finite homogeneous basis of each `U.piece j` and expand `l' - l ∈ U.ideal`.
  have : ∀ j : Fin e, FiniteDimensional K (U.piece j) := finiteDimensional_gradedSubspace_piece U
  let basisU : ∀ j : Fin e, Module.Basis (Fin (U.dimSeq j)) K (U.piece j) :=
    fun j => Module.finBasis K (U.piece j)
  let ι := Σ j : Fin e, Fin (U.dimSeq j)
  let genU : ι → MvPolynomial (Fin N) K := fun p => (basisU p.1 p.2 : MvPolynomial (Fin N) K)
  have hspan_U : U.ideal = Ideal.span (Set.range genU) := by
    apply le_antisymm
    · rw [GradedSubspace.ideal, Ideal.span_le]
      intro q hq
      change q ∈ U.toSubmodule at hq
      rw [GradedSubspace.toSubmodule] at hq
      refine Submodule.iSup_induction (motive := fun z => z ∈ Ideal.span (Set.range genU))
        (p := U.piece) hq ?_ (Ideal.zero_mem _) (fun _ _ => Ideal.add_mem _)
      intro j z hz
      have hrep := (basisU j).sum_repr ⟨z, hz⟩
      have hz_eq : z = ∑ r : Fin (U.dimSeq j),
          MvPolynomial.C ((basisU j).repr ⟨z, hz⟩ r) * genU ⟨j, r⟩ := by
        have h1 : (⟨z, hz⟩ : U.piece j) =
            ∑ r : Fin (U.dimSeq j), ((basisU j).repr ⟨z, hz⟩ r) • basisU j r :=
          ((basisU j).sum_repr ⟨z, hz⟩).symm
        have h2 := congrArg (U.piece j).subtype h1
        rw [map_sum] at h2
        simpa only [Submodule.coe_subtype, SetLike.val_smul, ← MvPolynomial.C_mul'] using h2
      rw [hz_eq]
      exact Ideal.sum_mem _ fun r _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨j, r⟩, rfl⟩)
    · rw [Ideal.span_le]
      rintro _ ⟨⟨j, r⟩, rfl⟩
      exact Ideal.subset_span (Submodule.mem_iSup_of_mem j (basisU j r).2)
  rw [hspan_U, Ideal.mem_span_range_iff_exists_fun] at hdiff_mem
  rcases hdiff_mem with ⟨c, hc_eq⟩
  -- Take the degree-`(i.val + 1)` homogeneous component of `l' - l = ∑ p, c p * genU p`.
  have hdiff_hom : (l' - l).IsHomogeneous (i.val + 1) :=
    (L'.isHomogeneous i l' hl').sub (L.isHomogeneous i l hl)
  have hcomp_eq : l' - l = ∑ p : ι,
      if p.1.val ≤ i.val then
        MvPolynomial.homogeneousComponent (i.val - p.1.val) (c p) * genU p
      else 0 := by
    have h1 := congrArg (MvPolynomial.homogeneousComponent (i.val + 1)) hc_eq.symm
    rw [MvPolynomial.homogeneousComponent_of_mem hdiff_hom] at h1
    simp only [↓reduceIte, map_sum] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hgen_hom : (genU p).IsHomogeneous (p.1.val + 1) := U.isHomogeneous p.1 _ (basisU p.1 p.2).2
    rw [homogeneousComponent_mul_of_isHomogeneous (i.val + 1) (p.1.val + 1) (c p) (genU p) hgen_hom]
    have hiff : p.1.val + 1 ≤ i.val + 1 ↔ p.1.val ≤ i.val := by omega
    simp only [hiff, Nat.add_sub_add_right]
  -- Split the sum into `p.1 = i` (lying in `U.piece i`) and `p.1 < i` (a collapse of size `≤ ‖δ_U‖₁`).
  let u_i : MvPolynomial (Fin N) K :=
    ∑ r : Fin (U.dimSeq i), MvPolynomial.homogeneousComponent 0 (c ⟨i, r⟩) * genU ⟨i, r⟩
  have hu_i : u_i ∈ U.piece i := by
    refine Submodule.sum_mem _ fun r _ => ?_
    rw [MvPolynomial.homogeneousComponent_zero, MvPolynomial.C_mul']
    exact Submodule.smul_mem _ _ (basisU i r).2
  let ltSet : Finset ι := Finset.univ.filter fun p : ι => p.1.val < i.val
  have hdiff_split : l' - l = u_i +
      ∑ p ∈ ltSet, MvPolynomial.homogeneousComponent (i.val - p.1.val) (c p) * genU p := by
    rw [hcomp_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : ι => p.1 = i)]
    congr 1
    · trans ∑ r : Fin (U.dimSeq i),
          (if i.val ≤ i.val then
            MvPolynomial.homogeneousComponent (i.val - i.val) (c ⟨i, r⟩) * genU ⟨i, r⟩
          else 0)
      · refine Finset.sum_bij (fun p hp => by
          have hpi : p.1 = i := (Finset.mem_filter.mp hp).2
          exact hpi ▸ p.2) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 : p₁.1 = i := (Finset.mem_filter.mp hp₁).2
          have h2 : p₂.1 = i := (Finset.mem_filter.mp hp₂).2
          rcases p₁ with ⟨j₁, r₁⟩; rcases p₂ with ⟨j₂, r₂⟩
          dsimp at h1 h2 heq; subst h1; subst h2
          exact Sigma.ext rfl (heq_of_eq heq)
        · intro r _
          exact ⟨⟨i, r⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · intro p hp
          have h1 : p.1 = i := (Finset.mem_filter.mp hp).2
          rcases p with ⟨j, r⟩; dsimp at h1; subst h1; rfl
      · simp [u_i]
    · rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun p hp => ?_
      · ext p
        simp only [ltSet, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne, hle⟩
          have : p.1.val ≠ i.val := fun h => hne (Fin.ext h)
          omega
        · intro hlt
          exact ⟨fun h => by subst h; exact lt_irrefl _ hlt, le_of_lt hlt⟩
      · rfl
  -- Consider `F := (u + u_i) + l ∈ (U.sup L).piece i`.
  let F : MvPolynomial (Fin N) K := (u + u_i) + l
  have hF_mem : F ∈ (U.sup L).piece i :=
    Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.add_mem _ hu hu_i))
      (Submodule.mem_sup_right hl)
  by_cases hF0 : F = 0
  · -- If `F = 0`, then `l ∈ U.piece i ∩ L.piece i = 0`, hence `l' = 0`, so `F' = u ∈ (U.sup L).piece i`.
    have hl_in_ker : l ∈ L.piece i ⊓ LinearMap.ker U.quotMap.toLinearMap := by
      refine ⟨hl, ?_⟩
      have hl_eq_neg : l = -(u + u_i) := by
        have : (u + u_i) + l = 0 := hF0
        linear_combination this
      rw [hl_eq_neg]
      change U.quotMap (-(u + u_i)) = 0
      rw [GradedSubspace.quotMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact neg_mem (Ideal.subset_span (Submodule.mem_iSup_of_mem i (Submodule.add_mem _ hu hu_i)))
    have hkerL := lift_piece_disjoint_ker (L.isHomogeneous i) (hmap i) (hdim i)
    rw [hkerL, Submodule.mem_bot] at hl_in_ker
    have hl'_in_ker : l' ∈ L'.piece i ⊓ LinearMap.ker U.quotMap.toLinearMap := by
      refine ⟨hl', ?_⟩
      change U.quotMap l' = 0
      rw [← hl_eq', hl_in_ker, map_zero]
    have hkerL' := lift_piece_disjoint_ker (L'.isHomogeneous i) (hmap' i) (hdim' i)
    rw [hkerL', Submodule.mem_bot] at hl'_in_ker
    have hF'_in_UL : u + l' ∈ (U.sup L).piece i := by
      rw [hl'_in_ker, add_zero]
      exact Submodule.mem_sup_left hu
    have hcol_plus : HasCollapse (i.val + 1) (strengthPlusNorm G (U.sup L).dimSeq i) (u + l') :=
      hasCollapse_mono (Nat.le_add_right _ _) hF'_ne hcol'
    exact (hStrong i).2 (u + l') hF'_in_UL hF'_ne hcol_plus
  · -- Otherwise `F ≠ 0`, and `F = F' - ∑_{p ∈ ltSet} h_p * genU p` has a `(G + ‖δ_{U ⊔ L}‖₁)`-collapse.
    obtain ⟨eLt⟩ : Nonempty (Fin ltSet.card ≃ ltSet) := ⟨ltSet.equivFin.symm⟩
    let H : Fin ltSet.card → MvPolynomial (Fin N) K := fun k => genU (eLt k).1
    let degH : Fin ltSet.card → ℕ := fun k => (eLt k).1.1.val + 1
    have hdegH : ∀ k, 1 ≤ degH k ∧ degH k < i.val + 1 ∧ (H k).IsHomogeneous (degH k) := by
      intro k
      have hp : (eLt k).1 ∈ ltSet := (eLt k).2
      have hlt : (eLt k).1.1.val < i.val := (Finset.mem_filter.mp hp).2
      refine ⟨Nat.succ_pos _, ?_, U.isHomogeneous (eLt k).1.1 _ (basisU (eLt k).1.1 (eLt k).1.2).2⟩
      dsimp only [degH]; omega
    have hsub_span : (u + l') - F ∈ Ideal.span (Set.range H) := by
      have hsub_eq : (u + l') - F =
          ∑ p ∈ ltSet, MvPolynomial.homogeneousComponent (i.val - p.1.val) (c p) * genU p := by
        dsimp only [F]
        linear_combination hdiff_split
      rw [hsub_eq]
      refine Ideal.sum_mem _ fun p hp => Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
      refine ⟨eLt.symm ⟨p, hp⟩, ?_⟩
      change genU (eLt (eLt.symm ⟨p, hp⟩)).1 = genU p
      rw [eLt.apply_symm_apply]
    have hcol_comb : HasCollapse (i.val + 1) (G (U.sup L).dimSeq i + ltSet.card) F :=
      hasCollapse_of_sub_mem_span hcol' H degH hdegH hsub_span
    have hcard_le : ltSet.card ≤ vecNorm (U.sup L).dimSeq := by
      calc ltSet.card
          ≤ Fintype.card ι := Finset.card_le_univ ltSet
        _ = ∑ j : Fin e, U.dimSeq j := by simp [ι, Fintype.card_sigma]
        _ = vecNorm U.dimSeq := rfl
        _ ≤ vecNorm (U.sup L).dimSeq := by
            rw [dimSeq_sup_lift L hmap hdim]
            exact vecNorm_mono (vecLe_add_left _ _)
    have hcol_F : HasCollapse (i.val + 1) (strengthPlusNorm G (U.sup L).dimSeq i) F :=
      hasCollapse_mono (Nat.add_le_add_left hcard_le (G (U.sup L).dimSeq i)) hF0 hcol_comb
    exact (hStrong i).2 F hF_mem hF0 hcol_F

/-- Subspaces inherit lifted strength from any ascending strength function (`§2.1`, Remark (3)). -/
theorem isLiftedStrong_of_le {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} {V W : QuotGradedSubspace U} {G : StrengthFn e}
    (hG : IsAscending G) (hle : V.Le W) (hW : W.IsLiftedStrong G) :
    V.IsLiftedStrong G := by
  classical
  intro L_V hmap_V hdim_V
  -- For each `i`, pick a complement `C_i` of `V.piece i` in `W.piece i` and lift `C_i` to `L_C i`.
  have hex : ∀ i : Fin e,
      ∃ (C_i : Submodule K U.quotRing) (L_C : Submodule K (MvPolynomial (Fin N) K)),
        C_i ≤ W.piece i ∧ V.piece i ⊔ C_i = W.piece i ∧ V.piece i ⊓ C_i = ⊥ ∧
        (∀ F ∈ L_C, F.IsHomogeneous (i.val + 1)) ∧
        Submodule.map U.quotMap.toLinearMap L_C = C_i ∧
        Module.finrank K L_C = Module.finrank K C_i := by
    intro i
    obtain ⟨C_i, hC_le, hC_sup, hC_inf⟩ := exists_submodule_compl_of_le (hle i)
    obtain ⟨L_C, hLC_hom, hLC_map, hLC_dim⟩ :=
      exists_piece_lift C_i (fun r hr => W.isQuotForm i r (hC_le hr))
    exact ⟨C_i, L_C, hC_le, hC_sup, hC_inf, hLC_hom, hLC_map, hLC_dim⟩
  choose C L_C hC_le hC_sup hC_inf hLC_hom hLC_map hLC_dim using hex
  let L_W : GradedSubspace K N e :=
    { piece := fun i => L_V.piece i ⊔ L_C i
      isHomogeneous := fun i F hF => by
        have hle' : L_V.piece i ⊔ L_C i ≤ MvPolynomial.homogeneousSubmodule (Fin N) K (i.val + 1) :=
          sup_le (fun p hp => L_V.isHomogeneous i p hp) (fun p hp => hLC_hom i p hp)
        exact hle' hF }
  have hmap_W : ∀ i, Submodule.map U.quotMap.toLinearMap (L_W.piece i) = W.piece i := by
    intro i
    change Submodule.map U.quotMap.toLinearMap (L_V.piece i ⊔ L_C i) = W.piece i
    rw [Submodule.map_sup, hmap_V i, hLC_map i, hC_sup i]
  have hdim_W : ∀ i, Module.finrank K (L_W.piece i) = Module.finrank K (W.piece i) := by
    intro i
    have := finiteDimensional_gradedSubspace_piece L_V i
    have := finiteDimensional_of_le_homogeneous (L_C i) (hLC_hom i)
    have := finiteDimensional_gradedSubspace_piece L_W i
    have := finiteDimensional_quotGradedSubspace_piece V i
    have := finiteDimensional_of_isQuotForm (C i) (fun r hr => W.isQuotForm i r (hC_le i hr))
    have hge : Module.finrank K (W.piece i) ≤ Module.finrank K (L_W.piece i) := by
      let f : L_W.piece i →ₗ[K] U.quotRing := U.quotMap.toLinearMap.comp (L_W.piece i).subtype
      have hrange : LinearMap.range f = W.piece i := by
        rw [LinearMap.range_comp, Submodule.range_subtype, hmap_W i]
      have hrk := LinearMap.finrank_range_add_finrank_ker f
      rw [hrange] at hrk
      omega
    have hle_dim : Module.finrank K (L_W.piece i) ≤ Module.finrank K (W.piece i) := by
      have h1 : Module.finrank K ↥(L_V.piece i ⊔ L_C i) ≤
          Module.finrank K (L_V.piece i) + Module.finrank K (L_C i) :=
        finrank_sup_le_add _ _
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq (V.piece i) (C i)
      rw [hC_sup i, hC_inf i, finrank_bot, add_zero] at h2
      change Module.finrank K ↥(L_V.piece i ⊔ L_C i) ≤ Module.finrank K (W.piece i)
      rw [hdim_V i, hLC_dim i] at h1
      omega
    exact le_antisymm hle_dim hge
  have hStrongW : (U.sup L_W).IsStrong G := hW L_W hmap_W hdim_W
  have hdim_le : ∀ j, (U.sup L_V).dimSeq j ≤ (U.sup L_W).dimSeq j := by
    intro j
    have := finiteDimensional_gradedSubspace_piece (U.sup L_W) j
    exact Submodule.finrank_mono (sup_le_sup_left le_sup_left _)
  intro i
  have hsub_i : (U.sup L_V).piece i ≤ (U.sup L_W).piece i := sup_le_sup_left le_sup_left _
  have hG_le : G (U.sup L_V).dimSeq i ≤ G (U.sup L_W).dimSeq i := hG _ _ hdim_le i
  refine ⟨(U.sup L_V).isHomogeneous i, fun F hF hFne => ?_⟩
  exact (isStrongSubspace_mono hG_le (hStrongW i)).2 F (hsub_i hF) hFne

/-! ## 5. Pointwise Criterion (`Lemma 3.4`) -/

/-- **Lemma 3.4 (Pointwise Criterion)**: Pointwise-in-`δ` strength thresholds and rank bounds
upgrade to an ascending strength function `μ` (dominating `B`) and monotone rank function `ξ`. -/
theorem pointwise_criterion {e : ℕ} (B : StrengthFn e) (hB : IsAscending B)
    (m : (Fin e → ℕ) → (Fin e → ℕ)) (x : (Fin e → ℕ) → ℕ) :
    ∃ (μ : StrengthFn e) (ξ : (Fin e → ℕ) → ℕ),
      IsAscending μ ∧ IsMonotoneRank ξ ∧
      strengthLe B μ ∧
      (∀ δ i, m δ i ≤ μ δ i) ∧
      (∀ δ, x δ ≤ ξ δ) := by
  let μ : StrengthFn e := fun δ i => max (B δ i) ((vecBox δ).sup fun δ' => m δ' i)
  let ξ : (Fin e → ℕ) → ℕ := fun δ => (vecBox δ).sup x
  refine ⟨μ, ξ, ?_, ?_, ?_, ?_, ?_⟩
  · intro δ₁ δ₂ hδ i
    exact max_le_max (hB δ₁ δ₂ hδ i) (Finset.sup_mono (vecBox_mono hδ))
  · intro δ₁ δ₂ hδ
    exact Finset.sup_mono (vecBox_mono hδ)
  · intro δ i
    exact le_max_left _ _
  · intro δ i
    exact le_trans (Finset.le_sup (f := fun δ' => m δ' i) (mem_vecBox_iff.mpr (vecLe_refl δ)))
      (le_max_right _ _)
  · intro δ
    exact Finset.le_sup (f := x) (mem_vecBox_iff.mpr (vecLe_refl δ))

end Depth4RankBound
