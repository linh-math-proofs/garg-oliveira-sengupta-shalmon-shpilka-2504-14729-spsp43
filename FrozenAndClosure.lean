module

public import Defs
public import Common
public import Reduction
public import Regularization
public import StrongQuotients
public import PseudoDistance
public import DisjointBlocks
public import NonPrimeBound

/-!
# FrozenAndClosure: Frozen Output Construction, Lifted-Strength Transfer, Pairwise Dichotomy, and `ℬ𝒮(k, d)`

Formalizes Sections 5.2 and 6.3 of the paper:
- `frozen_output_termination` (`Proposition 5.2`): lexicographic descent over `Fin (d - 1) → ℕ`
  terminating either in Branch A (`badSet Y* C = ∅`) or with a frozen output `(Y*, Z_β, H₁..H_β)`
  having `β` disjoint lifted-strong blocks over `Y*`.
- `lifted_strength_transfer` (`Lemma 6.2`): passes from a frozen output to the general quotient
  `R'_θ = R[z₁] / I_{Y*, θ}`, transferring lifted strength to `V_all(θ) = K·z₁ ⊕ ⨁_s ψ(X_s)` via
  `isLiftedStrong_of_single_lift` (`OS24`, Prop. 5.14(3)).
- `unified_pairwise_dichotomy` (`Theorem 6.7`): in `R'_θ`, either `dim span (T_i △ T_j) ≤ ρ̃`
  (Branch B) or all but `≤ C_bad` anchors `H̃_s` preserve `> D'_target` symmetric difference span
  on a Zariski-open subset of `Z(H̃_s)` (Cases A and B via `DisjointBlocks`, `NonPrimeBound`,
  and `StrongQuotients.bounded_dim_factorial_closure`).
- `bounded_strength_theorem`: proves `BoundedStrengthBound k d e s0` for `2 ≤ d ≤ 3`, `3 ≤ k`,
  `d ≤ e`, `1 ≤ s0`, closing the double induction.
-/

@[expose] public section

namespace Depth4RankBound

/-! ## 1. Basic Algebra, Grading, Linear Algebra, and Order Helpers -/

section Helpers

private lemma strengthLe_refl {e : ℕ} (B : StrengthFn e) : strengthLe B B :=
  fun _ _ => le_rfl

private lemma strengthLe_trans {e : ℕ} {B₁ B₂ B₃ : StrengthFn e}
    (h12 : strengthLe B₁ B₂) (h23 : strengthLe B₂ B₃) : strengthLe B₁ B₃ :=
  fun δ i => le_trans (h12 δ i) (h23 δ i)

private lemma strengthLe_max_left {e : ℕ} (B₁ B₂ : StrengthFn e) :
    strengthLe B₁ (strengthMax B₁ B₂) :=
  fun _ _ => le_max_left _ _

private lemma strengthLe_max_right {e : ℕ} (B₁ B₂ : StrengthFn e) :
    strengthLe B₂ (strengthMax B₁ B₂) :=
  fun _ _ => le_max_right _ _

private lemma strengthLe_max_iff {e : ℕ} {B₁ B₂ B₃ : StrengthFn e} :
    strengthLe (strengthMax B₁ B₂) B₃ ↔ strengthLe B₁ B₃ ∧ strengthLe B₂ B₃ := by
  constructor
  · intro h
    exact ⟨fun δ i => le_trans (le_max_left _ _) (h δ i),
           fun δ i => le_trans (le_max_right _ _) (h δ i)⟩
  · rintro ⟨h₁, h₂⟩ δ i
    exact max_le (h₁ δ i) (h₂ δ i)

private lemma strengthLe_trans_self {e : ℕ} {B : StrengthFn e} (hB : IsAscending B) (μ : Fin e → ℕ) :
    strengthLe B (strengthTrans B μ) :=
  fun δ i => hB δ (vecAdd δ μ) (vecLe_add_left δ μ) i

private lemma strengthLe_plusNorm_self {e : ℕ} (B : StrengthFn e) :
    strengthLe B (strengthPlusNorm B) :=
  fun _ _ => Nat.le_add_right _ _

private lemma finsupp_degree_eq_sum {N : ℕ} (m : Fin N →₀ ℕ) :
    m.degree = ∑ i : Fin N, m i := by
  change ∑ i ∈ m.support, m i = ∑ i : Fin N, m i
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simpa using hi

private lemma finsupp_weight_one_eq_sum {N : ℕ} (m : Fin N →₀ ℕ) :
    (Finsupp.weight (R := ℕ) (1 : Fin N → ℕ)) m = ∑ i : Fin N, m i := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype]

private lemma finsupp_sum_eq_sum {N : ℕ} (m : Fin N →₀ ℕ) :
    (m.sum fun _ k => k) = ∑ i : Fin N, m i := by
  simp [Finsupp.sum_fintype]

/-- Finite set of exponent vectors of exact total degree `d` in `Fin N`. -/
private noncomputable def finsetExpsEq (N d : ℕ) : Finset (Fin N →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin N => Finset.range (d + 1)).filter
    (fun m => ∑ i : Fin N, m i = d)).image Finsupp.equivFunOnFinite.symm

private lemma mem_finsetExpsEq_iff {N d : ℕ} (m : Fin N →₀ ℕ) :
    m ∈ finsetExpsEq N d ↔ ∑ i : Fin N, m i = d := by
  simp only [finsetExpsEq, Finset.mem_image, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_range]
  constructor
  · rintro ⟨f, ⟨_, hf⟩, rfl⟩
    simpa using hf
  · intro hm
    refine ⟨Finsupp.equivFunOnFinite m, ⟨fun i => ?_, by simpa using hm⟩,
      Equiv.symm_apply_apply _ _⟩
    have hi : m i ≤ ∑ j : Fin N, m j :=
      Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    change m i < d + 1
    omega

/-- `MvPolynomial.homogeneousSubmodule (Fin N) K d` is finite-dimensional over `K`. -/
private lemma finiteDimensional_homogeneousSubmodule (K : Type) [Field K] (N d : ℕ) :
    FiniteDimensional K (MvPolynomial.homogeneousSubmodule (Fin N) K d) := by
  classical
  let S := finsetExpsEq N d
  have hle : MvPolynomial.homogeneousSubmodule (Fin N) K d ≤
      Submodule.span K ((fun m => MvPolynomial.monomial m (1 : K)) '' (S : Set (Fin N →₀ ℕ))) := by
    intro p hp
    rw [MvPolynomial.as_sum p]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hm_deg : ∑ i : Fin N, m i = d := by
      have h1 := hp (MvPolynomial.mem_support_iff.mp hm)
      rwa [finsupp_weight_one_eq_sum] at h1
    have hm_mem : m ∈ S := (mem_finsetExpsEq_iff m).mpr hm_deg
    have hmon : MvPolynomial.monomial m (p.coeff m) =
        p.coeff m • MvPolynomial.monomial m (1 : K) := by
      simp [MvPolynomial.smul_monomial]
    rw [hmon]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hm_mem, rfl⟩)
  have : FiniteDimensional K
      (Submodule.span K ((fun m => MvPolynomial.monomial m (1 : K)) '' (S : Set (Fin N →₀ ℕ)))) :=
    FiniteDimensional.span_of_finite K (Set.Finite.image _ S.finite_toSet)
  exact Submodule.finiteDimensional_of_le hle

private lemma finiteDimensional_gradedSubspace_piece {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) (i : Fin e) : FiniteDimensional K (U.piece i) := by
  have := finiteDimensional_homogeneousSubmodule K N (i.val + 1)
  exact Submodule.finiteDimensional_of_le
    (show U.piece i ≤ MvPolynomial.homogeneousSubmodule (Fin N) K (i.val + 1) from
      fun p hp => U.isHomogeneous i p hp)

private lemma finiteDimensional_quotGradedSubspace_piece {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} (V : QuotGradedSubspace U) (i : Fin e) :
    FiniteDimensional K (V.piece i) := by
  have hle : V.piece i ≤
      (MvPolynomial.homogeneousSubmodule (Fin N) K (i.val + 1)).map U.quotMap.toLinearMap := by
    intro r hr
    rcases V.isQuotForm i r hr with ⟨F, hF, rfl⟩
    exact ⟨F, hF, rfl⟩
  have := finiteDimensional_homogeneousSubmodule K N (i.val + 1)
  exact Submodule.finiteDimensional_of_le hle

/-- For any lift `L` of `V`, `(U.sup L).dimSeq = vecAdd U.dimSeq V.dimSeq`. -/
private lemma sup_dimSeq_of_lift {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} {V : QuotGradedSubspace U} (L : GradedSubspace K N e)
    (hmap : ∀ i, Submodule.map U.quotMap.toLinearMap (L.piece i) = V.piece i)
    (hdim : ∀ i, Module.finrank K (L.piece i) = Module.finrank K (V.piece i)) :
    (U.sup L).dimSeq = vecAdd U.dimSeq V.dimSeq := by
  funext i
  change Module.finrank K ↥(U.piece i ⊔ L.piece i) =
    Module.finrank K (U.piece i) + Module.finrank K (V.piece i)
  have := finiteDimensional_gradedSubspace_piece U i
  have := finiteDimensional_gradedSubspace_piece L i
  have := finiteDimensional_quotGradedSubspace_piece V i
  let f : L.piece i →ₗ[K] U.quotRing := U.quotMap.toLinearMap.comp (L.piece i).subtype
  have hrange : LinearMap.range f = V.piece i := by
    rw [← hmap i]
    ext x
    simp [f]
  have hker_zero : LinearMap.ker f = ⊥ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, hdim i] at hrn
    have h0 : Module.finrank K (LinearMap.ker f) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp h0
  have hdisj : U.piece i ⊓ L.piece i = ⊥ := by
    rw [eq_bot_iff]
    intro p ⟨hpU, hpL⟩
    have hker : (⟨p, hpL⟩ : L.piece i) ∈ LinearMap.ker f := by
      change U.quotMap p = 0
      rw [GradedSubspace.quotMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Submodule.mem_iSup_of_mem i hpU)
    rw [hker_zero, Submodule.mem_bot] at hker
    exact congrArg Subtype.val hker
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (U.piece i) (L.piece i)
  rw [hdisj, finrank_bot, add_zero, hdim i] at hsum
  exact hsum

/-- `QuotGradedSubspace.bot U` is `B`-lifted strong whenever `U` is `B`-strong. -/
private lemma bot_isLiftedStrong {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} {B : StrengthFn e} (hU : U.IsStrong B) :
    (QuotGradedSubspace.bot U).IsLiftedStrong B := by
  intro L _ hdim
  have hLbot : ∀ i, L.piece i = ⊥ := fun i => by
    have := finiteDimensional_gradedSubspace_piece L i
    have h0 : Module.finrank K (L.piece i) = 0 := by
      rw [hdim i]
      exact finrank_bot K U.quotRing
    exact Submodule.finrank_eq_zero.mp h0
  have heq : U.sup L = U := by
    cases U with | mk pU hU' =>
    cases L with | mk pL hL' =>
    simp only [GradedSubspace.sup]
    congr 1
    funext i
    have hi : pL i = ⊥ := hLbot i
    rw [hi, sup_bot_eq]
  rw [heq]
  exact hU

/-- `V.IsLiftedStrong B` implies `U.IsStrong B` for ascending `B`. -/
private lemma isStrong_of_isLiftedStrong {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} {V : QuotGradedSubspace U} {B : StrengthFn e}
    (hB : IsAscending B) (hV : V.IsLiftedStrong B) : U.IsStrong B := by
  have hbot : (QuotGradedSubspace.bot U).IsLiftedStrong B :=
    isLiftedStrong_of_le hB (fun _ => bot_le) hV
  let L0 : GradedSubspace K N e :=
    { piece := fun _ => ⊥
      isHomogeneous := fun _ _ h => by
        rw [Submodule.mem_bot] at h; rw [h]; exact MvPolynomial.isHomogeneous_zero _ _ _ }
  have hL := hbot L0 (fun _ => by simp [L0, QuotGradedSubspace.bot])
    (fun _ => by change Module.finrank K ↥(⊥ : Submodule K _) = Module.finrank K ↥(⊥ : Submodule K _); rw [finrank_bot, finrank_bot])
  have heq : U.sup L0 = U := by
    cases U; simp only [GradedSubspace.sup, L0]; congr 1; funext i; exact sup_bot_eq _
  rwa [heq] at hL

/-- Multiplying by a degree-`d₂` form shifts `quotHomogComp` by `d₂`. -/
private lemma quotHomogComp_mul_of_isQuotForm {K : Type} [Field K] {N e d d₂ : ℕ}
    (U : GradedSubspace K N e) (hd : d₂ ≤ d) (a : U.quotRing) {b : U.quotRing}
    (hb : IsQuotForm U d₂ b) :
    quotHomogComp U d (a * b) = quotHomogComp U (d - d₂) a * b := by
  rcases Ideal.Quotient.mk_surjective a with ⟨A, rfl⟩
  rcases hb with ⟨B, hB, rfl⟩
  change quotHomogComp U d (U.quotMap (A * B)) =
    quotHomogComp U (d - d₂) (U.quotMap A) * U.quotMap B
  rw [quotHomogComp_quotMap, quotHomogComp_quotMap, ← map_mul]
  congr 1
  have hA : A = ∑ j ∈ Finset.range (A.totalDegree + 1), MvPolynomial.homogeneousComponent j A :=
    (MvPolynomial.sum_homogeneousComponent A).symm
  conv_lhs => rw [hA, Finset.sum_mul, map_sum]
  have hterm : ∀ j, MvPolynomial.homogeneousComponent d (MvPolynomial.homogeneousComponent j A * B) =
      if j + d₂ = d then MvPolynomial.homogeneousComponent j A * B else 0 := by
    intro j
    have hhom : (MvPolynomial.homogeneousComponent j A * B).IsHomogeneous (j + d₂) :=
      (MvPolynomial.homogeneousComponent_isHomogeneous j A).mul hB
    rw [MvPolynomial.homogeneousComponent_of_mem hhom]
    split_ifs <;> first | rfl | omega
  simp_rw [hterm]
  by_cases hmem : d - d₂ ∈ Finset.range (A.totalDegree + 1)
  · rw [Finset.sum_eq_single (d - d₂)]
    · split_ifs <;> first | rfl | omega
    · intro j _ hne
      split_ifs <;> first | rfl | omega
    · intro habs; exact absurd hmem habs
  · have hzero : MvPolynomial.homogeneousComponent (d - d₂) A = 0 := by
      rw [Finset.mem_range, not_lt] at hmem
      exact MvPolynomial.homogeneousComponent_eq_zero (d - d₂) A (by omega)
    rw [hzero, zero_mul]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [Finset.mem_range, not_lt] at hmem
    split_ifs <;> first | rfl | omega

/-- Reverse-lexicographic weak order `revLexLe`. -/
private def revLexLe {m : ℕ} (ν₁ ν₂ : Fin m → ℕ) : Prop :=
  revLexLt ν₁ ν₂ ∨ ν₁ = ν₂

private lemma revLexLt_irrefl {m : ℕ} (ν : Fin m → ℕ) : ¬ revLexLt ν ν := by
  rintro ⟨i, hi, _⟩
  exact lt_irrefl _ hi

private lemma revLexLt_trans {m : ℕ} {a b c : Fin m → ℕ}
    (hab : revLexLt a b) (hbc : revLexLt b c) : revLexLt a c := by
  rcases hab with ⟨i, hi, hia⟩
  rcases hbc with ⟨j, hj, hjb⟩
  rcases lt_trichotomy i.val j.val with hij | hij | hji
  · refine ⟨j, ?_, fun l hl => by rw [hia l (lt_trans hij hl), hjb l hl]⟩
    rwa [hia j hij]
  · have hij' : i = j := Fin.ext hij
    subst hij'
    exact ⟨i, lt_trans hi hj, fun l hl => by rw [hia l hl, hjb l hl]⟩
  · refine ⟨i, ?_, fun l hl => by rw [hia l hl, hjb l (lt_trans hji hl)]⟩
    rwa [← hjb i hji]

private lemma revLexLt_total {m : ℕ} (a b : Fin m → ℕ) :
    revLexLt a b ∨ a = b ∨ revLexLt b a := by
  by_cases hab : a = b
  · exact Or.inr (Or.inl hab)
  · have hne : ∃ i : Fin m, a i ≠ b i := by
      by_contra h
      push Not at h
      exact hab (funext h)
    let S : Finset (Fin m) := Finset.univ.filter (fun i => a i ≠ b i)
    have hS : S.Nonempty := by
      rcases hne with ⟨i, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i := S.max' hS
    have hiS : i ∈ S := Finset.max'_mem S hS
    have hi_ne : a i ≠ b i := (Finset.mem_filter.mp hiS).2
    have hgt : ∀ j : Fin m, i.val < j.val → a j = b j := by
      intro j hj
      by_contra hne_j
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩
      have hle : j ≤ i := Finset.le_max' S j hjS
      exact not_lt_of_ge hle hj
    rcases lt_or_gt_of_ne hi_ne with hlt | hgt'
    · exact Or.inl ⟨i, hlt, hgt⟩
    · exact Or.inr (Or.inr ⟨i, hgt', fun j hj => (hgt j hj).symm⟩)

private lemma revLexLe_of_vecLe {m : ℕ} {a b : Fin m → ℕ} (h : vecLe a b) : revLexLe a b := by
  rcases revLexLt_total a b with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr heq
  · rcases hgt with ⟨i, hi, _⟩
    exact absurd (h i) (not_le_of_gt hi)

private lemma revLexLt_of_revLexLt_of_revLexLe {m : ℕ} {a b c : Fin m → ℕ}
    (hab : revLexLt a b) (hbc : revLexLe b c) : revLexLt a c := by
  rcases hbc with hlt | rfl
  · exact revLexLt_trans hab hlt
  · exact hab

private lemma revLexLt_of_revLexLe_of_revLexLt {m : ℕ} {a b c : Fin m → ℕ}
    (hab : revLexLe a b) (hbc : revLexLt b c) : revLexLt a c := by
  rcases hab with hlt | rfl
  · exact revLexLt_trans hlt hbc
  · exact hbc

/-- Every nonempty finite set of vectors in `Fin m → ℕ` has a `revLexLt`-maximum. -/
private lemma exists_max_revLexLt {m : ℕ} (S : Finset (Fin m → ℕ)) (hS : S.Nonempty) :
    ∃ ω ∈ S, ∀ ν ∈ S, revLexLe ν ω := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · rcases ih ht with ⟨ω, hωt, hmax⟩
      rcases revLexLt_total a ω with hlt | heq | hgt
      · refine ⟨ω, Finset.mem_insert_of_mem hωt, fun ν hν => ?_⟩
        rcases Finset.mem_insert.mp hν with rfl | hνt
        · exact Or.inl hlt
        · exact hmax ν hνt
      · refine ⟨ω, Finset.mem_insert_of_mem hωt, fun ν hν => ?_⟩
        rcases Finset.mem_insert.mp hν with rfl | hνt
        · exact Or.inr heq
        · exact hmax ν hνt
      · refine ⟨a, Finset.mem_insert_self a t, fun ν hν => ?_⟩
        rcases Finset.mem_insert.mp hν with rfl | hνt
        · exact Or.inr rfl
        · exact Or.inl (revLexLt_of_revLexLe_of_revLexLt (hmax ν hνt) hgt)
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      exact ⟨a, Finset.mem_singleton_self a, fun ν hν => Or.inr (Finset.mem_singleton.mp hν)⟩

/-- Double counting for Theorem 6.7 (both Case A and Case B): if each `v ∈ Fin M` avoids all but
at most `C` anchors `s ∈ Fin β` (`|B_v| ≤ C`), and `M = (C + 1) * T + 1`, then at most `C`
anchors `s ∈ Fin β` have `≤ T` good indices `v`. -/
lemma double_counting_bad_anchors {β M C T : ℕ}
    (B_bad : Fin M → Finset (Fin β))
    (hB_card : ∀ v, (B_bad v).card ≤ C)
    (hM : M = (C + 1) * T + 1) :
    let E : Finset (Fin β) :=
      Finset.univ.filter fun s => (Finset.univ.filter fun v : Fin M => s ∉ B_bad v).card ≤ T
    E.card ≤ C := by
  intro E
  by_contra hgt
  push Not at hgt
  have hE_ge : C + 1 ≤ E.card := hgt
  have h1 : ∀ s ∈ E, M - T ≤ (Finset.univ.filter fun v : Fin M => s ∈ B_bad v).card := by
    intro s hs
    have hsT : (Finset.univ.filter fun v : Fin M => s ∉ B_bad v).card ≤ T :=
      (Finset.mem_filter.mp hs).2
    have hsplit : (Finset.univ.filter fun v : Fin M => s ∈ B_bad v).card +
        (Finset.univ.filter fun v : Fin M => s ∉ B_bad v).card = M := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
        (p := fun v => s ∈ B_bad v)
      simpa using this
    omega
  have hLHS : E.card * (M - T) ≤
      ∑ s ∈ E, (Finset.univ.filter fun v : Fin M => s ∈ B_bad v).card := by
    calc E.card * (M - T) = ∑ _s ∈ E, (M - T) := by simp
      _ ≤ ∑ s ∈ E, (Finset.univ.filter fun v : Fin M => s ∈ B_bad v).card :=
        Finset.sum_le_sum h1
  have hSwap : ∑ s ∈ E, (Finset.univ.filter fun v : Fin M => s ∈ B_bad v).card =
      ∑ v : Fin M, (E.filter fun s => s ∈ B_bad v).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hRHS : ∑ v : Fin M, (E.filter fun s => s ∈ B_bad v).card ≤ M * C := by
    calc ∑ v : Fin M, (E.filter fun s => s ∈ B_bad v).card
        ≤ ∑ v : Fin M, (B_bad v).card := by
          refine Finset.sum_le_sum fun v _ => Finset.card_le_card fun s hs => (Finset.mem_filter.mp hs).2
      _ ≤ ∑ _v : Fin M, C := Finset.sum_le_sum fun v _ => hB_card v
      _ = M * C := by simp
  have hineq : (C + 1) * (M - T) ≤ M * C := by
    calc (C + 1) * (M - T) ≤ E.card * (M - T) := Nat.mul_le_mul_right _ hE_ge
      _ ≤ M * C := le_trans hLHS (hSwap ▸ hRHS)
  have hMT : M - T = C * T + 1 := by
    rw [hM]; ring_nf; omega
  rw [hMT, hM] at hineq
  nlinarith

/-- Stars-and-bars cardinality of exponent tuples of total degree `≤ r` in `D` variables. -/
private lemma card_finsupp_sum_le (D r : ℕ) :
    ((Fintype.piFinset fun _ : Fin D => Finset.range (r + 1)).filter
      (fun m => ∑ i : Fin D, m i ≤ r)).card = (D + r).choose r := by
  induction D generalizing r with
  | zero =>
    simp [Finset.filter_true_of_mem]
  | succ D ih =>
    let S (D' r' : ℕ) : Finset (Fin D' → ℕ) :=
      (Fintype.piFinset fun _ : Fin D' => Finset.range (r' + 1)).filter
        (fun m => ∑ i : Fin D', m i ≤ r')
    change (S (D + 1) r).card = (D + 1 + r).choose r
    have hbij : (S (D + 1) r).card = ∑ a ∈ Finset.range (r + 1), (S D (r - a)).card := by
      have hpart : S (D + 1) r =
          (Finset.range (r + 1)).biUnion fun a =>
            (S D (r - a)).image (Fin.cons a) := by
        ext m
        simp only [S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
          Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨hm, hsum⟩
          have h0 : m 0 ≤ r := by
            have := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
            omega
          have htail : m 0 + ∑ j : Fin D, m j.succ = ∑ j : Fin (D + 1), m j :=
            (Fin.sum_univ_succ m).symm
          refine ⟨m 0, by omega, fun i => m i.succ, ⟨fun i => ?_, ?_⟩, ?_⟩
          · have hi : m i.succ ≤ ∑ j : Fin D, m j.succ :=
              Finset.single_le_sum (f := fun j => m j.succ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            dsimp only
            omega
          · dsimp only
            omega
          · ext i; cases i using Fin.cases <;> rfl
        · rintro ⟨a, ha, m', ⟨hm', hsum'⟩, rfl⟩
          refine ⟨fun i => ?_, ?_⟩
          · cases i using Fin.cases with
            | zero => simpa using ha
            | succ j =>
              have hj := hm' j
              simp only [Fin.cons_succ]
              omega
          · rw [Fin.sum_univ_succ]; simp; omega
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun a _ => Finset.card_image_of_injective _ ?_
        intro x y hxy
        ext i
        have := congrFun hxy i.succ
        simpa using this
      · intro a _ b _ hab
        let fcons : ℕ → (Fin D → ℕ) → (Fin (D + 1) → ℕ) := fun x m => Fin.cons x m
        change Disjoint ((S D (r - a)).image (fcons a)) ((S D (r - b)).image (fcons b))
        rw [Finset.disjoint_left]
        rintro _ h1 h2
        rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨y, _, hy⟩
        have := congrFun hy 0
        simp [fcons] at this
        exact hab this.symm
    rw [hbij]
    have hsum_ih : ∑ a ∈ Finset.range (r + 1), (S D (r - a)).card =
        ∑ a ∈ Finset.range (r + 1), (D + (r - a)).choose (r - a) :=
      Finset.sum_congr rfl fun a _ => ih (r - a)
    rw [hsum_ih]
    have hrev : ∑ a ∈ Finset.range (r + 1), (D + (r - a)).choose (r - a) =
        ∑ k ∈ Finset.range (r + 1), (D + k).choose k := by
      simpa using (Finset.sum_range_reflect (fun k => (D + k).choose k) (r + 1))
    rw [hrev]
    clear hbij hsum_ih hrev ih S
    induction r with
    | zero => simp
    | succ r ih_r =>
      rw [Finset.sum_range_succ, ih_r]
      have h1 : D + 1 + r = D + r + 1 := by omega
      have h2 : D + 1 + (r + 1) = (D + r + 1) + 1 := by omega
      have h3 : D + (r + 1) = D + r + 1 := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ (D + r + 1) r]

/-- If every element of `ℱ ⊆ R` is a product of at most `r` elements from a subspace `W ⊆ R`
of dimension `≤ D`, then `span K ℱ` is finite-dimensional of dimension `≤ (D + r).choose r`. -/
lemma finrank_span_products_le {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (W : Submodule K R) [FiniteDimensional K W] {D r : ℕ} (hD : Module.finrank K W ≤ D)
    (ℱ : Set R)
    (hℱ : ∀ f ∈ ℱ, ∃ (L : List R), L.length ≤ r ∧ (∀ p ∈ L, p ∈ W) ∧ L.prod = f) :
    FiniteDimensional K (Submodule.span K ℱ) ∧
    Module.finrank K (Submodule.span K ℱ) ≤ (D + r).choose r := by
  classical
  let bW := Module.finBasis K W
  let dW := Module.finrank K W
  let gen : Fin D → R := fun i =>
    if hi : i.val < dW then (bW ⟨i.val, hi⟩ : R) else 0
  let φ : MvPolynomial (Fin D) K →ₐ[K] R := MvPolynomial.aeval gen
  have hW_in : ∀ p ∈ W, ∃ P : MvPolynomial (Fin D) K, P.totalDegree ≤ 1 ∧ φ P = p := by
    intro p hp
    let c := bW.repr ⟨p, hp⟩
    refine ⟨∑ j : Fin dW, MvPolynomial.C (c j) * MvPolynomial.X ⟨j.val, lt_of_lt_of_le j.isLt hD⟩, ?_, ?_⟩
    · refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    · simp only [φ, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, gen]
      have hsum : ∑ j : Fin dW, (algebraMap K R) (c j) * (bW j : R) = p := by
        have hrepr : ∑ j : Fin dW, c j • bW j = ⟨p, hp⟩ := bW.sum_repr ⟨p, hp⟩
        have hval := congrArg Subtype.val hrepr
        simp only [Submodule.coe_sum, SetLike.val_smul] at hval
        simpa [Algebra.smul_def] using hval
      convert hsum using 2 with j
      simp [j.isLt]
  let M_set : Finset (Fin D → ℕ) :=
    (Fintype.piFinset fun _ : Fin D => Finset.range (r + 1)).filter
      (fun m => ∑ i : Fin D, m i ≤ r)
  let monImg : Finset R := M_set.image fun m =>
    φ (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m) (1 : K))
  have hLpoly_all : ∀ (L : List R), (∀ p ∈ L, p ∈ W) →
      ∃ P : MvPolynomial (Fin D) K, P.totalDegree ≤ L.length ∧ φ P = L.prod := by
    intro L
    induction L with
    | nil => intro _; exact ⟨1, by simp, by simp⟩
    | cons a t iht =>
      intro hLW
      rcases hW_in a (hLW a List.mem_cons_self) with ⟨Pa, hPa_deg, hPa_eq⟩
      rcases iht (fun p hp => hLW p (List.mem_cons_of_mem a hp)) with ⟨Pt, hPt_deg, hPt_eq⟩
      refine ⟨Pa * Pt, ?_, by rw [map_mul, hPa_eq, hPt_eq, List.prod_cons]⟩
      exact le_trans (MvPolynomial.totalDegree_mul Pa Pt) (by simp; omega)
  have hle : Submodule.span K ℱ ≤ Submodule.span K (monImg : Set R) := by
    refine Submodule.span_le.mpr fun f hf => ?_
    rcases hℱ f hf with ⟨L, hLlen, hLW, rfl⟩
    rcases hLpoly_all L hLW with ⟨P, hPdeg, hPeq⟩
    rw [← hPeq, MvPolynomial.as_sum P, map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hm_deg : ∑ i : Fin D, m i ≤ r := by
      rw [← finsupp_sum_eq_sum]
      exact le_trans (MvPolynomial.le_totalDegree hm) (le_trans hPdeg hLlen)
    have hm_mem : Finsupp.equivFunOnFinite m ∈ M_set := by
      rw [Finset.mem_filter]
      refine ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, by simpa using hm_deg⟩
      have hi : m i ≤ ∑ j : Fin D, m j :=
        Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      change m i < r + 1
      omega
    have hmon : φ (MvPolynomial.monomial m (P.coeff m)) =
        P.coeff m • φ (MvPolynomial.monomial m (1 : K)) := by
      rw [← map_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmon]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨Finsupp.equivFunOnFinite m, hm_mem, by simp⟩
  have hfd_big : FiniteDimensional K (Submodule.span K (monImg : Set R)) :=
    FiniteDimensional.span_of_finite K monImg.finite_toSet
  have hfd : FiniteDimensional K (Submodule.span K ℱ) := Submodule.finiteDimensional_of_le hle
  refine ⟨hfd, ?_⟩
  calc Module.finrank K (Submodule.span K ℱ)
      ≤ Module.finrank K (Submodule.span K (monImg : Set R)) := Submodule.finrank_mono hle
    _ ≤ (monImg : Set R).toFinset.card := finrank_span_le_card (monImg : Set R)
    _ = monImg.card := by simp
    _ ≤ M_set.card := Finset.card_image_le
    _ = (D + r).choose r := card_finsupp_sum_le D r

/-- In a UFD `U.quotRing`, every `QuotCircuit` has a finite set of pairwise non-associate
irreducible representatives spanning `C.irredSet`. -/
lemma exists_irred_finset_reps {K : Type} [Field K] {N e k d : ℕ}
    {U : GradedSubspace K N e} [IsDomain U.quotRing] [UniqueFactorizationMonoid U.quotRing]
    (C : QuotCircuit U k d) :
    ∃ ℐ : Finset U.quotRing,
      (∀ q ∈ ℐ, q ∈ C.irredSet) ∧
      (∀ q₁ ∈ ℐ, ∀ q₂ ∈ ℐ, q₁ ≠ q₂ → ¬ Associated q₁ q₂) ∧
      (∀ q ∈ C.irredSet, ∃ q' ∈ ℐ, Associated q q') ∧
      Submodule.span K (ℐ : Set U.quotRing) = Submodule.span K C.irredSet := by
  classical
  have hterm_ne : ∀ i : Fin k, C.term i ≠ 0 := fun i =>
    List.prod_ne_zero fun h0 => C.factor_ne_zero i 0 h0 rfl
  let raw : Finset U.quotRing :=
    Finset.univ.biUnion fun i : Fin k => (UniqueFactorizationMonoid.factors (C.term i)).toFinset
  have hdedup : ∀ S : Finset U.quotRing,
      ∃ S' : Finset U.quotRing, S' ⊆ S ∧
        (∀ q₁ ∈ S', ∀ q₂ ∈ S', q₁ ≠ q₂ → ¬ Associated q₁ q₂) ∧
        (∀ q ∈ S, ∃ q' ∈ S', Associated q q') := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    | @insert a t ha ih =>
      rcases ih with ⟨t', ht'sub, ht'na, ht'cov⟩
      by_cases hex : ∃ q' ∈ t', Associated a q'
      · refine ⟨t', Finset.Subset.trans ht'sub (Finset.subset_insert a t), ht'na, fun q hq => ?_⟩
        rcases Finset.mem_insert.mp hq with rfl | hqt
        · exact hex
        · exact ht'cov q hqt
      · refine ⟨insert a t', Finset.insert_subset_insert a ht'sub, ?_, fun q hq => ?_⟩
        · intro q₁ h₁ q₂ h₂ hne hass
          rcases Finset.mem_insert.mp h₁ with h₁eq | h₁' <;>
          rcases Finset.mem_insert.mp h₂ with h₂eq | h₂'
          · exact hne (h₁eq.trans h₂eq.symm)
          · exact hex ⟨q₂, h₂', h₁eq ▸ hass⟩
          · exact hex ⟨q₁, h₁', (h₂eq ▸ hass).symm⟩
          · exact ht'na q₁ h₁' q₂ h₂' hne hass
        · rcases Finset.mem_insert.mp hq with rfl | hqt
          · exact ⟨q, Finset.mem_insert_self q t', Associated.refl q⟩
          · rcases ht'cov q hqt with ⟨q', hq', hass⟩
            exact ⟨q', Finset.mem_insert_of_mem hq', hass⟩
  rcases hdedup raw with ⟨ℐ, hℐ_sub, hℐ_na, hℐ_cov⟩
  have hraw_mem : ∀ q ∈ raw, q ∈ C.irredSet := by
    intro q hq
    rw [Finset.mem_biUnion] at hq
    rcases hq with ⟨i, _, hqi⟩
    rw [Multiset.mem_toFinset] at hqi
    refine ⟨UniqueFactorizationMonoid.irreducible_of_factor q hqi, i, ?_⟩
    have hprod := UniqueFactorizationMonoid.factors_prod (hterm_ne i)
    exact dvd_trans (Multiset.dvd_prod hqi) hprod.dvd
  have hcov_all : ∀ q ∈ C.irredSet, ∃ q' ∈ ℐ, Associated q q' := by
    intro q ⟨hq_irred, i, hdvd⟩
    rcases UniqueFactorizationMonoid.exists_mem_factors_of_dvd (hterm_ne i) hq_irred hdvd with
      ⟨r, hr_mem, hass⟩
    have hr_raw : r ∈ raw :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Multiset.mem_toFinset.mpr hr_mem⟩
    rcases hℐ_cov r hr_raw with ⟨q', hq', hass'⟩
    exact ⟨q', hq', hass.trans hass'⟩
  refine ⟨ℐ, fun q hq => hraw_mem q (hℐ_sub hq), hℐ_na, hcov_all, ?_⟩
  refine le_antisymm (Submodule.span_mono fun q hq => hraw_mem q (hℐ_sub hq)) ?_
  refine Submodule.span_le.mpr fun q hq => ?_
  rcases hcov_all q hq with ⟨q', hq', hass⟩
  rcases hass.symm with ⟨u, hu⟩
  rcases (isUnit_quotRing_iff U u.val).mp u.isUnit with ⟨c, _, hc⟩
  have hq_eq : q = c • q' := by
    rw [Algebra.smul_def c q', mul_comm, hc, hu]
  rw [hq_eq]
  exact Submodule.smul_mem _ c (Submodule.subset_span hq')

/-- Linear algebra over a fraction field: if `v : α → K` is not in the `Frac(Kt)`-span of
`w : ι → α → Kt`, then there exists `a : α → Kt` orthogonal to all `w idx` with `∑ μ, C (v μ) * a μ ≠ 0`. -/
private lemma exists_orth_poly_vector {K : Type} [Field K] {m : ℕ}
    {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (v : α → K) (w : ι → α → MvPolynomial (Fin m) K)
    (hnotmem : (fun μ => algebraMap (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K))
        (MvPolynomial.C (v μ))) ∉
      Submodule.span (FractionRing (MvPolynomial (Fin m) K))
        (Set.range fun idx μ => algebraMap (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K))
          (w idx μ))) :
    ∃ a : α → MvPolynomial (Fin m) K,
      (∑ μ : α, MvPolynomial.C (v μ) * a μ) ≠ 0 ∧
      ∀ idx : ι, ∑ μ : α, w idx μ * a μ = 0 := by
  classical
  let Kt := MvPolynomial (Fin m) K
  let Ft := FractionRing Kt
  let toFt : Kt →+* Ft := algebraMap Kt Ft
  let vFt : α → Ft := fun μ => toFt (MvPolynomial.C (v μ))
  let wFt : ι → α → Ft := fun idx μ => toFt (w idx μ)
  let S_sub : Submodule Ft (α → Ft) := Submodule.span Ft (Set.range wFt)
  -- Pick a complement `T` of `S_sub` and a linear functional `ℓ` vanishing on `S_sub` with `ℓ vFt ≠ 0`.
  rcases Submodule.exists_isCompl S_sub with ⟨T, hST⟩
  let eST := Submodule.prodEquivOfIsCompl S_sub T hST
  let projT : (α → Ft) →ₗ[Ft] T := (LinearMap.snd Ft S_sub T).comp eST.symm.toLinearMap
  have hproj_S : ∀ x ∈ S_sub, projT x = 0 := by
    intro x hx
    have h1 : eST (⟨x, hx⟩, 0) = x := by
      change (⟨x, hx⟩ : S_sub).1 + (0 : T).1 = x
      simp
    have h2 : eST.symm x = (⟨x, hx⟩, 0) := (LinearEquiv.symm_apply_eq eST).mpr h1.symm
    simp [projT, h2]
  have hproj_v : projT vFt ≠ 0 := by
    intro h0
    apply hnotmem
    have hpair : (eST.symm vFt).1.1 + (eST.symm vFt).2.1 = vFt := eST.apply_symm_apply vFt
    have h2 : (eST.symm vFt).2 = 0 := h0
    have hv_eq : vFt = ((eST.symm vFt).1 : α → Ft) := by
      rw [h2] at hpair
      simpa using hpair.symm
    change vFt ∈ S_sub
    rw [hv_eq]
    exact (eST.symm vFt).1.2
  -- Extract a coordinate of `projT vFt` in a basis of `T`.
  let bT := Module.Basis.ofVectorSpace Ft T
  have hcoord_ne : ∃ j, bT.repr (projT vFt) j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hproj_v
    apply bT.repr.injective
    ext j
    simp [hall j]
  rcases hcoord_ne with ⟨j0, hj0⟩
  let ℓ : (α → Ft) →ₗ[Ft] Ft := (Finsupp.lapply j0).comp (bT.repr.toLinearMap.comp projT)
  have hℓv : ℓ vFt ≠ 0 := hj0
  have hℓw : ∀ idx : ι, ℓ (wFt idx) = 0 := fun idx => by
    simp only [ℓ, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hproj_S (wFt idx) (Submodule.subset_span ⟨idx, rfl⟩), map_zero, map_zero]
  let aFt : α → Ft := fun μ => ℓ (Pi.single μ 1)
  have hℓ_eval : ∀ x : α → Ft, ℓ x = ∑ μ, x μ * aFt μ := by
    intro x
    have hx : x = ∑ μ, x μ • Pi.single μ (1 : Ft) := by
      ext μ; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    simp_rw [map_smul, smul_eq_mul, aFt]
  -- Clear denominators of `aFt`.
  let dA (μ : α) : Kt := (IsLocalization.sec (nonZeroDivisors Kt) (aFt μ)).2.1
  let nA (μ : α) : Kt := (IsLocalization.sec (nonZeroDivisors Kt) (aFt μ)).1
  let dAll : Kt := ∏ μ : α, dA μ
  have hdAll_ne : dAll ≠ 0 := Finset.prod_ne_zero_iff.mpr fun μ _ =>
    nonZeroDivisors.ne_zero (IsLocalization.sec (nonZeroDivisors Kt) (aFt μ)).2.2
  let aKt (μ : α) : Kt := nA μ * (Finset.univ.erase μ).prod dA
  have haKt_eq : ∀ μ, toFt (aKt μ) = toFt dAll * aFt μ := by
    intro μ
    have hsec : toFt (nA μ) = toFt (dA μ) * aFt μ := by
      have h : aFt μ * toFt (dA μ) = toFt (nA μ) := IsLocalization.sec_spec (nonZeroDivisors Kt) (aFt μ)
      rw [mul_comm] at h
      exact h.symm
    have hsplit : dAll = dA μ * (Finset.univ.erase μ).prod dA :=
      (Finset.mul_prod_erase Finset.univ dA (Finset.mem_univ μ)).symm
    calc toFt (aKt μ) = toFt (nA μ) * toFt ((Finset.univ.erase μ).prod dA) := map_mul _ _ _
      _ = (toFt (dA μ) * aFt μ) * toFt ((Finset.univ.erase μ).prod dA) := by rw [hsec]
      _ = (toFt (dA μ) * toFt ((Finset.univ.erase μ).prod dA)) * aFt μ := by ring
      _ = toFt dAll * aFt μ := by rw [← map_mul, ← hsplit]
  refine ⟨aKt, ?_, ?_⟩
  · intro hg0
    apply hℓv
    have h0 : toFt (∑ μ : α, MvPolynomial.C (v μ) * aKt μ) = 0 := by rw [hg0, map_zero]
    rw [map_sum] at h0
    have h1 : toFt dAll * ∑ μ : α, vFt μ * aFt μ = 0 := by
      rw [Finset.mul_sum]
      refine Eq.trans ?_ h0
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [map_mul, haKt_eq μ]
      ring
    have hdAll_ft : toFt dAll ≠ 0 := fun h =>
      hdAll_ne (IsFractionRing.injective Kt Ft (by rwa [map_zero]))
    rw [hℓ_eval]
    exact (mul_eq_zero.mp h1).resolve_left hdAll_ft
  · intro idx
    apply IsFractionRing.injective Kt Ft
    rw [map_zero, map_sum]
    have h1 : ∑ μ : α, toFt (w idx μ * aKt μ) = toFt dAll * ∑ μ : α, wFt idx μ * aFt μ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [map_mul, haKt_eq μ]
      ring
    rw [h1, ← hℓ_eval, hℓw idx, mul_zero]

/-- For any `B`-lifted-strong `V` with `BasisLift` `b` and any nonzero `P ∈ U.quotRing` (of
arbitrary degree!), `gradedQuotMap U b α P ≠ 0` for Zariski-general `α ∈ K^m`. -/
lemma forGeneral_gradedQuotMap_ne_zero {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e m : ℕ} (hN : 1 ≤ N) (he : 1 ≤ e)
    {B : StrengthFn e} (hB : IsAHSufficient e B)
    {U : GradedSubspace K N e} {V : QuotGradedSubspace U} (b : BasisLift V m)
    (hV : V.IsLiftedStrong B)
    {P : U.quotRing} (hP : P ≠ 0) :
    ForGeneral K m fun α => gradedQuotMap U b α P ≠ 0 := by
  classical
  have hU_strong : U.IsStrong B := isStrong_of_isLiftedStrong hB.1 hV
  have : IsDomain U.quotRing := (hB.2 K N hN U hU_strong).2.1
  have hAlgInd : AlgebraicIndependent K (fun j => U.quotMap (b.poly j)) :=
    (prime_extension_and_factorial_closure hN he hB b hV).1
  rcases Ideal.Quotient.mk_surjective P with ⟨F0, hF0⟩
  have hcomp_ne : ∃ D : ℕ, quotHomogComp U D P ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hP
    rw [← hF0]
    change U.quotMap F0 = 0
    rw [← MvPolynomial.sum_homogeneousComponent F0, map_sum]
    refine Finset.sum_eq_zero fun D _ => ?_
    have := hall D
    rw [← hF0] at this
    exact this
  rcases hcomp_ne with ⟨D, hPD⟩
  suffices hgen : ForGeneral K m fun α => gradedQuotMap U b α (quotHomogComp U D P) ≠ 0 by
    rcases hgen with ⟨g, hg, hα⟩
    refine ⟨g, hg, fun α hαg hzero => hα α hαg ?_⟩
    have hcomm : quotHomogComp (gradedQuotSpace U b α) D (gradedQuotMap U b α P) =
        gradedQuotMap U b α (quotHomogComp U D P) := by
      rw [← hF0]
      change quotHomogComp (gradedQuotSpace U b α) D
          ((gradedQuotSpace U b α).quotMap (MvPolynomial.rename Fin.castSucc F0)) =
        (gradedQuotSpace U b α).quotMap
          (MvPolynomial.rename Fin.castSucc (MvPolynomial.homogeneousComponent D F0))
      rw [quotHomogComp_quotMap]
      congr 1
      have hsum : F0 = ∑ j ∈ Finset.range (F0.totalDegree + 1), MvPolynomial.homogeneousComponent j F0 :=
        (MvPolynomial.sum_homogeneousComponent F0).symm
      conv_lhs => rw [hsum, map_sum, map_sum]
      have hterm : ∀ j, MvPolynomial.homogeneousComponent D
          (MvPolynomial.rename Fin.castSucc (MvPolynomial.homogeneousComponent j F0)) =
          if D = j then MvPolynomial.rename Fin.castSucc (MvPolynomial.homogeneousComponent j F0) else 0 := by
        intro j
        exact MvPolynomial.homogeneousComponent_of_mem
          (MvPolynomial.IsHomogeneous.rename_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous j F0))
      simp_rw [hterm]
      by_cases hDmem : D ∈ Finset.range (F0.totalDegree + 1)
      · rw [Finset.sum_eq_single D]
        · simp
        · intro j _ hne; simp [hne.symm]
        · intro h; exact absurd hDmem h
      · rw [Finset.mem_range, not_lt] at hDmem
        rw [MvPolynomial.homogeneousComponent_eq_zero D F0 (by omega), map_zero]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_range] at hj
        simp [show D ≠ j by omega]
    rw [← hcomm, hzero, map_zero]
  set F : MvPolynomial (Fin N) K := MvPolynomial.homogeneousComponent D F0
  have hF_hom : F.IsHomogeneous D := MvPolynomial.homogeneousComponent_isHomogeneous D F0
  have hF_eq : U.quotMap F = quotHomogComp U D P := by rw [← hF0]; rfl
  let MonD := finsetExpsEq (N + 1) D
  let uBasis (i : Fin e) : Module.Basis (Fin (Module.finrank K (U.piece i))) K (U.piece i) :=
    have := finiteDimensional_gradedSubspace_piece U i
    Module.finBasis K (U.piece i)
  let IdxU := Σ (i : Fin e) (_ : Fin (Module.finrank K (U.piece i))), { μ // μ ∈ finsetExpsEq (N + 1) (D - (i.val + 1)) }
  let IdxB := Σ (j : Fin m), { μ // μ ∈ finsetExpsEq (N + 1) (D - ((b.deg j).val + 1)) }
  let Idx := IdxU ⊕ IdxB
  let Kt := MvPolynomial (Fin m) K
  let Ft := FractionRing Kt
  let vVec : { μ // μ ∈ MonD } → K := fun μ => (MvPolynomial.rename Fin.castSucc F).coeff μ.1
  let wVec : Idx → ({ μ // μ ∈ MonD } → Kt) := fun idx μ =>
    match idx with
    | Sum.inl ⟨i, l, ν⟩ =>
      if i.val + 1 ≤ D then
        MvPolynomial.C ((MvPolynomial.monomial ν.1 (1 : K) *
          MvPolynomial.rename Fin.castSucc (uBasis i l : MvPolynomial (Fin N) K)).coeff μ.1)
      else 0
    | Sum.inr ⟨j, ν⟩ =>
      if (b.deg j).val + 1 ≤ D then
        MvPolynomial.C ((MvPolynomial.monomial ν.1 (1 : K) * MvPolynomial.rename Fin.castSucc (b.poly j)).coeff μ.1) -
        MvPolynomial.X j * MvPolynomial.C ((MvPolynomial.monomial ν.1 (1 : K) *
          (MvPolynomial.X (Fin.last N) : MvPolynomial (Fin (N + 1)) K) ^ ((b.deg j).val + 1)).coeff μ.1)
      else 0
  let toFt : Kt →+* Ft := algebraMap Kt Ft
  have hv_notmem : (fun μ => toFt (MvPolynomial.C (vVec μ))) ∉
      Submodule.span Ft (Set.range fun idx μ => toFt (wVec idx μ)) := by
    intro hmem
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    rcases hmem with ⟨c, hc⟩
    let denom (idx : Idx) : Kt := (IsLocalization.sec (nonZeroDivisors Kt) (c idx)).2.1
    let numer (idx : Idx) : Kt := (IsLocalization.sec (nonZeroDivisors Kt) (c idx)).1
    let q : Kt := ∏ idx : Idx, denom idx
    have hq_ne : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun idx _ =>
      nonZeroDivisors.ne_zero (IsLocalization.sec (nonZeroDivisors Kt) (c idx)).2.2
    let cKt (idx : Idx) : Kt := numer idx * (Finset.univ.erase idx).prod denom
    have hcKt_eq : ∀ idx, toFt (cKt idx) = toFt q * c idx := by
      intro idx
      have hsec : toFt (numer idx) = toFt (denom idx) * c idx := by
        have h : c idx * toFt (denom idx) = toFt (numer idx) := IsLocalization.sec_spec (nonZeroDivisors Kt) (c idx)
        rw [mul_comm] at h
        exact h.symm
      have hq_split : q = denom idx * (Finset.univ.erase idx).prod denom :=
        (Finset.mul_prod_erase Finset.univ denom (Finset.mem_univ idx)).symm
      calc toFt (cKt idx) = toFt (numer idx) * toFt ((Finset.univ.erase idx).prod denom) := map_mul _ _ _
        _ = (toFt (denom idx) * c idx) * toFt ((Finset.univ.erase idx).prod denom) := by rw [hsec]
        _ = (toFt (denom idx) * toFt ((Finset.univ.erase idx).prod denom)) * c idx := by ring
        _ = toFt q * c idx := by rw [← map_mul, ← hq_split]
    have hcoord : ∀ μ : { μ // μ ∈ MonD },
        q * MvPolynomial.C (vVec μ) = ∑ idx : Idx, cKt idx * wVec idx μ := by
      intro μ
      apply IsFractionRing.injective Kt Ft
      rw [map_mul, map_sum]
      have h1 : ∑ idx : Idx, toFt (cKt idx * wVec idx μ) =
          toFt q * ∑ idx : Idx, c idx * toFt (wVec idx μ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [map_mul, hcKt_eq idx, mul_assoc]
      rw [h1]
      have hμ := congrFun hc μ
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hμ
      rw [hμ]
    let evT : Kt →ₐ[K] U.quotRing := MvPolynomial.aeval (fun j => U.quotMap (b.poly j))
    have hevT_C : ∀ a : K, evT (MvPolynomial.C a) = algebraMap K U.quotRing a :=
      fun a => MvPolynomial.aeval_C _ a
    have hevT_X : ∀ j : Fin m, evT (MvPolynomial.X j) = U.quotMap (b.poly j) :=
      fun j => MvPolynomial.aeval_X _ j
    let evXZ : MvPolynomial (Fin (N + 1)) K →ₐ[K] U.quotRing :=
      MvPolynomial.aeval (Fin.snoc (fun i : Fin N => U.quotMap (MvPolynomial.X i)) (1 : U.quotRing))
    have hevXZ_rename : ∀ p : MvPolynomial (Fin N) K, evXZ (MvPolynomial.rename Fin.castSucc p) = U.quotMap p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a => simp [evXZ]
      | add a b ha hb => simp [ha, hb]
      | mul_X a i ha =>
        simp only [map_mul, ha, MvPolynomial.rename_X, evXZ, MvPolynomial.aeval_X, Fin.snoc_castSucc]
    have hevXZ_last : evXZ (MvPolynomial.X (Fin.last N)) = 1 := by simp [evXZ]
    have hmon_sum : ∀ G : MvPolynomial (Fin (N + 1)) K, G.IsHomogeneous D →
        ∑ μ : { μ // μ ∈ MonD }, (algebraMap K U.quotRing (G.coeff μ.1)) *
          evXZ (MvPolynomial.monomial μ.1 (1 : K)) = evXZ G := by
      intro G hG
      have h1 : ∀ μ : { μ // μ ∈ MonD },
          algebraMap K U.quotRing (G.coeff μ.1) * evXZ (MvPolynomial.monomial μ.1 (1 : K)) =
          evXZ (MvPolynomial.monomial μ.1 (G.coeff μ.1)) := by
        intro μ
        rw [← Algebra.smul_def, ← map_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      simp_rw [h1]
      rw [Finset.sum_coe_sort MonD (fun μ => evXZ (MvPolynomial.monomial μ (G.coeff μ)))]
      conv_rhs => rw [MvPolynomial.as_sum G, map_sum]
      symm
      refine Finset.sum_subset (fun μ hμ => ?_) (fun μ _ hμ => ?_)
      · rw [mem_finsetExpsEq_iff, ← finsupp_weight_one_eq_sum]
        exact hG (MvPolynomial.mem_support_iff.mp hμ)
      · rw [MvPolynomial.notMem_support_iff.mp hμ, MvPolynomial.monomial_zero, map_zero]
    have hprod_zero : evT q * U.quotMap F = 0 := by
      have hLHS : ∑ μ : { μ // μ ∈ MonD },
          evT (q * MvPolynomial.C (vVec μ)) * evXZ (MvPolynomial.monomial μ.1 (1 : K)) =
          evT q * U.quotMap F := by
        simp_rw [map_mul, hevT_C, mul_assoc, ← Finset.mul_sum]
        rw [hmon_sum (MvPolynomial.rename Fin.castSucc F) (MvPolynomial.IsHomogeneous.rename_isHomogeneous hF_hom),
            hevXZ_rename]
      have hRHS : ∑ μ : { μ // μ ∈ MonD },
          evT (∑ idx : Idx, cKt idx * wVec idx μ) * evXZ (MvPolynomial.monomial μ.1 (1 : K)) = 0 := by
        simp_rw [map_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun idx _ => ?_
        simp_rw [map_mul, mul_assoc, ← Finset.mul_sum]
        suffices h0 : ∑ μ : { μ // μ ∈ MonD }, evT (wVec idx μ) * evXZ (MvPolynomial.monomial μ.1 (1 : K)) = 0 by
          rw [h0, mul_zero]
        cases idx with
        | inl idxU =>
          rcases idxU with ⟨i, l, ν⟩
          dsimp only [wVec]
          split_ifs with hiD
          · simp_rw [hevT_C]
            have hν_deg : ν.1.degree = D - (i.val + 1) := by
              rw [finsupp_degree_eq_sum]; exact (mem_finsetExpsEq_iff ν.1).mp ν.2
            have hhom : (MvPolynomial.monomial ν.1 (1 : K) *
                MvPolynomial.rename Fin.castSucc (uBasis i l : MvPolynomial (Fin N) K)).IsHomogeneous D := by
              have h1 : (MvPolynomial.monomial ν.1 (1 : K)).IsHomogeneous (D - (i.val + 1)) :=
                MvPolynomial.isHomogeneous_monomial (1 : K) hν_deg
              have h2 : (MvPolynomial.rename Fin.castSucc (uBasis i l : MvPolynomial (Fin N) K)).IsHomogeneous (i.val + 1) :=
                MvPolynomial.IsHomogeneous.rename_isHomogeneous (U.isHomogeneous i _ (uBasis i l).2)
              simpa [Nat.sub_add_cancel hiD] using h1.mul h2
            rw [hmon_sum _ hhom, map_mul, hevXZ_rename]
            have hu0 : U.quotMap (uBasis i l : MvPolynomial (Fin N) K) = 0 := by
              rw [GradedSubspace.quotMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
              exact Ideal.subset_span (Submodule.mem_iSup_of_mem i (uBasis i l).2)
            rw [hu0, mul_zero]
          · simp
        | inr idxB =>
          rcases idxB with ⟨j, ν⟩
          dsimp only [wVec]
          split_ifs with hjD
          · simp_rw [map_sub, map_mul, hevT_C, hevT_X, sub_mul,
              Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
            have hν_deg : ν.1.degree = D - ((b.deg j).val + 1) := by
              rw [finsupp_degree_eq_sum]; exact (mem_finsetExpsEq_iff ν.1).mp ν.2
            have h1 : (MvPolynomial.monomial ν.1 (1 : K)).IsHomogeneous (D - ((b.deg j).val + 1)) :=
              MvPolynomial.isHomogeneous_monomial (1 : K) hν_deg
            have hhom1 : (MvPolynomial.monomial ν.1 (1 : K) *
                MvPolynomial.rename Fin.castSucc (b.poly j)).IsHomogeneous D := by
              simpa [Nat.sub_add_cancel hjD] using
                h1.mul (MvPolynomial.IsHomogeneous.rename_isHomogeneous (b.isHomogeneous j))
            have hhom2 : (MvPolynomial.monomial ν.1 (1 : K) *
                (MvPolynomial.X (Fin.last N) : MvPolynomial (Fin (N + 1)) K) ^ ((b.deg j).val + 1)).IsHomogeneous D := by
              simpa [Nat.sub_add_cancel hjD] using
                h1.mul ((MvPolynomial.isHomogeneous_X K (Fin.last N)).pow ((b.deg j).val + 1))
            rw [hmon_sum _ hhom1, hmon_sum _ hhom2, map_mul, map_mul, hevXZ_rename,
                map_pow, hevXZ_last, one_pow, mul_one, mul_comm, sub_self]
          · simp
      rw [← hLHS, ← hRHS]
      refine Finset.sum_congr rfl fun μ _ => by rw [hcoord μ]
    rw [hF_eq] at hprod_zero
    have hev0 : evT q = 0 := (mul_eq_zero.mp hprod_zero).resolve_right hPD
    exact hq_ne ((algebraicIndependent_iff.mp hAlgInd) q hev0)
  rcases exists_orth_poly_vector vVec wVec hv_notmem with ⟨aKt, hg_ne, hw_orth⟩
  refine ⟨∑ μ : { μ // μ ∈ MonD }, MvPolynomial.C (vVec μ) * aKt μ, hg_ne, fun α hαg hzero => ?_⟩
  rw [← hF_eq] at hzero
  change (gradedQuotSpace U b α).quotMap (MvPolynomial.rename Fin.castSucc F) = 0 at hzero
  rw [GradedSubspace.quotMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hzero
  let Lα : MvPolynomial (Fin (N + 1)) K →ₗ[K] K :=
    ∑ μ : { μ // μ ∈ MonD }, (MvPolynomial.eval α (aKt μ)) • MvPolynomial.lcoeff K μ.1
  have hLα_F : Lα (MvPolynomial.rename Fin.castSucc F) =
      MvPolynomial.eval α (∑ μ : { μ // μ ∈ MonD }, MvPolynomial.C (vVec μ) * aKt μ) := by
    simp only [Lα, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      MvPolynomial.lcoeff_apply, map_sum, map_mul, MvPolynomial.eval_C, vVec]
    exact Finset.sum_congr rfl fun μ _ => mul_comm _ _
  have hLα_ideal : ∀ p ∈ (gradedQuotSpace U b α).ideal, ∀ q : MvPolynomial (Fin (N + 1)) K,
      Lα (q * p) = 0 := by
    intro p hp
    rw [GradedSubspace.ideal] at hp
    refine Submodule.span_induction (p := fun p _ => ∀ q : MvPolynomial (Fin (N + 1)) K, Lα (q * p) = 0)
      ?_ (fun _ => by simp)
      (fun a b _ _ ha hb q => by rw [mul_add, map_add, ha q, hb q, add_zero])
      (fun a b _ hb q => by rw [smul_eq_mul, ← mul_assoc]; exact hb (q * a)) hp
    intro x hx q
    rw [GradedSubspace.toSubmodule] at hx
    refine Submodule.iSup_induction (motive := fun y => Lα (q * y) = 0)
      (p := (gradedQuotSpace U b α).piece) hx ?_ (by simp)
      (fun a b ha hb => by rw [mul_add, map_add, ha, hb, add_zero])
    intro i y hy
    rw [MvPolynomial.as_sum q, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun ν _ => ?_
    have hmon : MvPolynomial.monomial ν (q.coeff ν) * y =
        q.coeff ν • (MvPolynomial.monomial ν (1 : K) * y) := by
      rw [← smul_mul_assoc, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmon, map_smul]
    suffices h0 : Lα (MvPolynomial.monomial ν (1 : K) * y) = 0 by rw [h0, smul_zero]
    by_cases hdeg : (∑ t : Fin (N + 1), ν t) + (i.val + 1) = D
    · have hiD : i.val + 1 ≤ D := by omega
      have hν_mem : ν ∈ finsetExpsEq (N + 1) (D - (i.val + 1)) :=
        (mem_finsetExpsEq_iff ν).mpr (by omega)
      rw [gradedQuotSpace, Submodule.mem_sup] at hy
      rcases hy with ⟨yU, hyU, yB, hyB, rfl⟩
      rw [mul_add, map_add]
      have hyU0 : Lα (MvPolynomial.monomial ν (1 : K) * yU) = 0 := by
        rcases hyU with ⟨u, hu, rfl⟩
        have hu_exp : u = ∑ l, (uBasis i).repr ⟨u, hu⟩ l • (uBasis i l : MvPolynomial (Fin N) K) := by
          have h := congrArg Subtype.val ((uBasis i).sum_repr ⟨u, hu⟩)
          simp only [Submodule.coe_sum, SetLike.val_smul] at h
          exact h.symm
        rw [hu_exp, map_sum, Finset.mul_sum, map_sum]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [map_smul, mul_smul_comm, map_smul]
        have h0 := congrArg (MvPolynomial.eval α) (hw_orth (Sum.inl ⟨i, l, ⟨ν, hν_mem⟩⟩))
        rw [map_zero, map_sum] at h0
        have hEq : Lα (MvPolynomial.monomial ν (1 : K) * (MvPolynomial.rename Fin.castSucc).toLinearMap (uBasis i l : MvPolynomial (Fin N) K)) =
            ∑ μ : { μ // μ ∈ MonD }, MvPolynomial.eval α (wVec (Sum.inl ⟨i, l, ⟨ν, hν_mem⟩⟩) μ * aKt μ) := by
          simp only [Lα, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
            MvPolynomial.lcoeff_apply, AlgHom.toLinearMap_apply, wVec, hiD, ↓reduceIte, map_mul,
            MvPolynomial.eval_C]
          exact Finset.sum_congr rfl fun μ _ => mul_comm _ _
        rw [hEq, h0, smul_zero]
      have hyB0 : Lα (MvPolynomial.monomial ν (1 : K) * yB) = 0 := by
        refine Submodule.span_induction (p := fun z _ => Lα (MvPolynomial.monomial ν (1 : K) * z) = 0)
          ?_ (by simp) (fun a b _ _ ha hb => by rw [mul_add, map_add, ha, hb, add_zero])
          (fun c a _ ha => by rw [mul_smul_comm, map_smul, ha, smul_zero]) hyB
        rintro _ ⟨j, hj, rfl⟩
        subst hj
        have h0 := congrArg (MvPolynomial.eval α) (hw_orth (Sum.inr ⟨j, ⟨ν, hν_mem⟩⟩))
        rw [map_zero, map_sum] at h0
        have hEq : Lα (MvPolynomial.monomial ν (1 : K) *
            (MvPolynomial.rename Fin.castSucc (b.poly j) -
             MvPolynomial.C (α j) * (MvPolynomial.X (Fin.last N)) ^ ((b.deg j).val + 1))) =
            ∑ μ : { μ // μ ∈ MonD }, MvPolynomial.eval α (wVec (Sum.inr ⟨j, ⟨ν, hν_mem⟩⟩) μ * aKt μ) := by
          rw [mul_sub, map_sub]
          have hCmul : MvPolynomial.monomial ν (1 : K) *
              (MvPolynomial.C (α j) * (MvPolynomial.X (Fin.last N) : MvPolynomial (Fin (N + 1)) K) ^ ((b.deg j).val + 1)) =
              MvPolynomial.C (α j) * (MvPolynomial.monomial ν (1 : K) *
                (MvPolynomial.X (Fin.last N) : MvPolynomial (Fin (N + 1)) K) ^ ((b.deg j).val + 1)) := by
            ring
          rw [hCmul]
          simp only [Lα, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
            MvPolynomial.lcoeff_apply, wVec, hiD, ↓reduceIte, map_mul, map_sub,
            MvPolynomial.eval_C, MvPolynomial.eval_X, MvPolynomial.coeff_C_mul]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun μ _ => by ring
        rw [hEq, h0]
      rw [hyU0, hyB0, add_zero]
    · have h1 : (MvPolynomial.monomial ν (1 : K)).IsHomogeneous (∑ t : Fin (N + 1), ν t) :=
        MvPolynomial.isHomogeneous_monomial (1 : K) (finsupp_degree_eq_sum ν)
      have hhom : (MvPolynomial.monomial ν (1 : K) * y).IsHomogeneous ((∑ t : Fin (N + 1), ν t) + (i.val + 1)) :=
        h1.mul ((gradedQuotSpace U b α).isHomogeneous i y hy)
      simp only [Lα, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        MvPolynomial.lcoeff_apply]
      refine Finset.sum_eq_zero fun μ _ => ?_
      have hμ_deg : ∑ t : Fin (N + 1), μ.1 t = D := (mem_finsetExpsEq_iff μ.1).mp μ.2
      have hc0 : (MvPolynomial.monomial ν (1 : K) * y).coeff μ.1 = 0 := by
        by_contra hc_ne
        have h1 := hhom hc_ne
        rw [finsupp_weight_one_eq_sum] at h1
        omega
      rw [hc0, mul_zero]
  have h1 := hLα_ideal _ hzero 1
  rw [one_mul, hLα_F] at h1
  exact hαg h1

end Helpers

/-! ## 2. Parameters, Ladder, and Frozen Output Termination (`Proposition 5.2`) -/

section FrozenOutput

/-- Componentwise supremum of a finite family of `QuotGradedSubspace`s. -/
noncomputable def quotSupFamily {K : Type} [Field K] {N e m : ℕ}
    {U : GradedSubspace K N e} (X : Fin m → QuotGradedSubspace U) : QuotGradedSubspace U where
  piece i := ⨆ r : Fin m, (X r).piece i
  isQuotForm i r hr := by
    refine Submodule.iSup_induction (motive := fun y => IsQuotForm U (i.val + 1) y)
      (p := fun r => (X r).piece i) hr ?_ ?_ ?_
    · intro s y hy; exact (X s).isQuotForm i y hy
    · exact ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, map_zero _⟩
    · intro a b ⟨Fa, hFa, ha⟩ ⟨Fb, hFb, hb⟩
      exact ⟨Fa + Fb, hFa.add hFb, by rw [map_add, ha, hb]⟩

/-- Truncation of a dimension vector `Fin e → ℕ` to `Fin (d - 1) → ℕ`. -/
def truncVec {e d : ℕ} (hde : d ≤ e) (δ : Fin e → ℕ) : Fin (d - 1) → ℕ :=
  fun j => δ ⟨j.val, by omega⟩

/-- If two subspaces lie in degrees `≤ d - 1` (`piece i = ⊥` for `d - 1 < i + 1`), then
`revLexLt` on their full `Fin e → ℕ` dimension vectors matches `revLexLt` on `truncVec`. -/
private lemma revLexLt_trunc_of_deg_le {e d : ℕ} (hde : d ≤ e) {a b : Fin e → ℕ}
    (ha : ∀ i : Fin e, d - 1 < i.val + 1 → a i = 0)
    (hb : ∀ i : Fin e, d - 1 < i.val + 1 → b i = 0)
    (h : revLexLt a b) : revLexLt (truncVec hde a) (truncVec hde b) := by
  rcases h with ⟨i, hi_lt, hi_eq⟩
  have hi_le : i.val < d - 1 := by
    by_contra hge
    have h1 : d - 1 < i.val + 1 := by omega
    rw [ha i h1, hb i h1] at hi_lt
    exact lt_irrefl 0 hi_lt
  refine ⟨⟨i.val, hi_le⟩, hi_lt, fun j hj => hi_eq ⟨j.val, by omega⟩ hj⟩

/-- One upward step of the regularization ladder: `δ' ↦ regH G (regC G Mbar δ') δ'`. -/
noncomputable def ladderStep {e : ℕ} (Mbar : Fin e → ℕ) (G : StrengthFn e) : StrengthFn e :=
  fun δ' => regH G (regC G Mbar δ') δ'

private lemma isAscending_ladderStep {e : ℕ} {G : StrengthFn e} (hG : IsAscending G)
    (Mbar : Fin e → ℕ) : IsAscending (ladderStep Mbar G) := by
  intro δ₁ δ₂ hle i
  have hspec := regPair_spec hG Mbar
  have hC_le : vecLe (regC G Mbar δ₁) (regC G Mbar δ₂) := hspec.1 δ₁ δ₂ hle
  have h1 : regH G (regC G Mbar δ₁) δ₁ i ≤ regH G (regC G Mbar δ₂) δ₁ i :=
    (regPair_mono hG hG (strengthLe_refl G) hC_le).2 δ₁ i
  have h2 : regH G (regC G Mbar δ₂) δ₁ i ≤ regH G (regC G Mbar δ₂) δ₂ i :=
    (regPair_spec hG (regC G Mbar δ₂)).2.1 δ₁ δ₂ hle i
  exact le_trans h1 h2

private lemma strengthLe_self_ladderStep {e : ℕ} {G : StrengthFn e} (hG : IsAscending G)
    (Mbar : Fin e → ℕ) : strengthLe G (ladderStep Mbar G) :=
  fun δ' i => (regPair_spec hG (regC G Mbar δ')).2.2.2.1 δ' i

private lemma strengthLe_regH_ladderStep {e : ℕ} {G : StrengthFn e} (hG : IsAscending G)
    (Mbar : Fin e → ℕ) : strengthLe (regH G Mbar) (ladderStep Mbar G) :=
  fun δ' i => (regPair_mono hG hG (strengthLe_refl G) ((regPair_spec hG Mbar).2.2.1 δ')).2 δ' i

/-- Iterated upward ladder `ladderUp B0 Mbar r`: `B^{(s)}_t = ladderUp B0 (Mbar t) (β - s)`. -/
noncomputable def ladderUp {e : ℕ} (B0 : StrengthFn e) (Mbar : Fin e → ℕ) : ℕ → StrengthFn e
  | 0 => B0
  | r + 1 => ladderStep Mbar (ladderUp B0 Mbar r)

private lemma isAscending_ladderUp {e : ℕ} {B0 : StrengthFn e} (hB0 : IsAscending B0)
    (Mbar : Fin e → ℕ) : ∀ r, IsAscending (ladderUp B0 Mbar r)
  | 0 => hB0
  | r + 1 => isAscending_ladderStep (isAscending_ladderUp hB0 Mbar r) Mbar

private lemma strengthLe_ladderUp_mono {e : ℕ} {B0 : StrengthFn e} (hB0 : IsAscending B0)
    (Mbar : Fin e → ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    strengthLe (ladderUp B0 Mbar r₁) (ladderUp B0 Mbar r₂) := by
  induction h with
  | refl => exact strengthLe_refl _
  | @step m hm ih =>
    exact strengthLe_trans ih (strengthLe_self_ladderStep (isAscending_ladderUp hB0 Mbar m) Mbar)

/-- If `Z` is `ladderStep Mbar G`-lifted strong, then `Z` is `regH G (regC G Mbar (δ_U + δ_Z))`-lifted strong. -/
private lemma isLiftedStrong_regH_of_ladderStep {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} {Z : QuotGradedSubspace U} {G : StrengthFn e}
    (Mbar : Fin e → ℕ) (hZ : Z.IsLiftedStrong (ladderStep Mbar G)) :
    Z.IsLiftedStrong (regH G (regC G Mbar (vecAdd U.dimSeq Z.dimSeq))) := by
  intro L hmap hdim
  have hS := hZ L hmap hdim
  have hseq := sup_dimSeq_of_lift L hmap hdim
  intro i
  have hi := hS i
  rw [ladderStep, hseq] at hi
  rwa [hseq]

/-- Recursive round bounds `(Ybar t, Mbar t)` for Proposition 5.2 at fixed `δ_U`. -/
noncomputable def roundZbar {e : ℕ} (B0 : StrengthFn e) (β : ℕ) (δ_U Yb Mb : Fin e → ℕ) :
    ℕ → (Fin e → ℕ)
  | 0 => regC (ladderUp B0 Mb β) Yb δ_U
  | s + 1 =>
    let YbStar := regC (ladderUp B0 Mb β) Yb δ_U
    vecAdd (roundZbar B0 β δ_U Yb Mb s)
      (regC (ladderUp B0 Mb (β - (s + 1))) Mb (vecAdd δ_U YbStar))

private lemma roundZbar_mono {e : ℕ} (B0 : StrengthFn e) (β : ℕ) (δ_U Yb Mb : Fin e → ℕ)
    {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    vecLe (roundZbar B0 β δ_U Yb Mb s₁) (roundZbar B0 β δ_U Yb Mb s₂) := by
  induction h with
  | refl => exact vecLe_refl _
  | @step m _ ih => exact vecLe_trans ih (vecLe_add_left _ _)

noncomputable def roundBounds {e : ℕ} (B0 : StrengthFn e) (κ0 : Fin e → ℕ) (β : ℕ)
    (δ_U : Fin e → ℕ) : ℕ → (Fin e → ℕ) × (Fin e → ℕ)
  | 0 => (fun _ => 0, κ0)
  | t + 1 =>
    let (Yb, Mb) := roundBounds B0 κ0 β δ_U t
    let Ynext := roundZbar B0 β δ_U Yb Mb (β - 1)
    let Mnext : Fin e → ℕ := fun i =>
      (Finset.range β).sup fun s =>
        let Zs := roundZbar B0 β δ_U Yb Mb s
        let Bs1 := ladderUp B0 Mb (β - (s + 1))
        regC Bs1 (regC Bs1 Mb (vecAdd δ_U Zs)) (vecAdd δ_U Zs) i
    (Ynext, Mnext)

/-- Maximum terminating round starting from `(t, ω)` along `revLexLt`-decreasing sequences
bounded by `M_bound`. -/
noncomputable def maxEnd {d : ℕ} (M_bound : ℕ → (Fin (d - 1) → ℕ)) :
    (Fin (d - 1) → ℕ) → ℕ → ℕ :=
  open Classical in
  (wellFounded_revLexLt (d - 1)).fix fun ω ih t =>
    let box : Finset (Fin (d - 1) → ℕ) :=
      Fintype.piFinset fun j => Finset.range (M_bound (t + 1) j + 1)
    max t (box.sup fun ω' => if h : revLexLt ω' ω then ih ω' h (t + 1) else 0)

private lemma le_maxEnd {d : ℕ} (M_bound : ℕ → (Fin (d - 1) → ℕ)) (ω : Fin (d - 1) → ℕ) (t : ℕ) :
    t ≤ maxEnd M_bound ω t := by
  rw [maxEnd, WellFounded.fix_eq]
  exact le_max_left _ _

private lemma maxEnd_step {d : ℕ} (M_bound : ℕ → (Fin (d - 1) → ℕ))
    {ω' ω : Fin (d - 1) → ℕ} {t : ℕ}
    (hlt : revLexLt ω' ω) (hbound : vecLe ω' (M_bound (t + 1))) :
    maxEnd M_bound ω' (t + 1) ≤ maxEnd M_bound ω t := by
  open Classical in
  conv_rhs => rw [maxEnd, WellFounded.fix_eq]
  refine le_trans ?_ (le_max_right _ _)
  let box : Finset (Fin (d - 1) → ℕ) :=
    Fintype.piFinset fun j => Finset.range (M_bound (t + 1) j + 1)
  have hmem : ω' ∈ box :=
    Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound j))
  have hle : (if _ : revLexLt ω' ω then maxEnd M_bound ω' (t + 1) else 0) ≤
      box.sup fun ν => if _ : revLexLt ν ω then maxEnd M_bound ν (t + 1) else 0 :=
    Finset.le_sup (s := box)
      (f := fun ν => if _ : revLexLt ν ω then maxEnd M_bound ν (t + 1) else 0) hmem
  exact le_trans (by simp [hlt]) hle

/-- Uniform parameters for Proposition 5.2 at fixed `(B0, κ0, β, δ_U)`. -/
noncomputable def frozenTmax {e d : ℕ} (hde : d ≤ e) (B0 : StrengthFn e)
    (κ0 : Fin e → ℕ) (β : ℕ) (δ_U : Fin e → ℕ) : ℕ :=
  let M_bound : ℕ → (Fin (d - 1) → ℕ) := fun t => truncVec hde (roundBounds B0 κ0 β δ_U t).2
  let box0 : Finset (Fin (d - 1) → ℕ) :=
    Fintype.piFinset fun j => Finset.range (M_bound 0 j + 1)
  box0.sup fun ω => maxEnd M_bound ω 0

noncomputable def frozenYbarMax {e d : ℕ} (hde : d ≤ e) (B0 : StrengthFn e)
    (κ0 : Fin e → ℕ) (β : ℕ) (δ_U : Fin e → ℕ) : Fin e → ℕ :=
  let T := frozenTmax hde B0 κ0 β δ_U
  fun i => (Finset.range (T + 1)).sup fun t =>
    let (Yb, Mb) := roundBounds B0 κ0 β δ_U t
    roundZbar B0 β δ_U Yb Mb 0 i

noncomputable def frozenZbarMax {e d : ℕ} (hde : d ≤ e) (B0 : StrengthFn e)
    (κ0 : Fin e → ℕ) (β : ℕ) (δ_U : Fin e → ℕ) : Fin e → ℕ :=
  let T := frozenTmax hde B0 κ0 β δ_U
  fun i => (Finset.range (T + 1)).sup fun t =>
    let (Yb, Mb) := roundBounds B0 κ0 β δ_U t
    roundZbar B0 β δ_U Yb Mb β i

noncomputable def frozenMAlg {e d : ℕ} (hde : d ≤ e) (B0 : StrengthFn e)
    (κ0 : Fin e → ℕ) (β : ℕ) (δ_U : Fin e → ℕ) : Fin e → ℕ :=
  let T := frozenTmax hde B0 κ0 β δ_U
  fun i => max (B0 δ_U i) ((Finset.range (T + 1)).sup fun t =>
    let (Yb, Mb) := roundBounds B0 κ0 β δ_U t
    regH (ladderUp B0 Mb β) Yb δ_U i)

/-- Outcome of `frozen_output_termination` (`Proposition 5.2`): either Branch A (`badSet Y* C = ∅`)
or a frozen output `(Y*, X_1..X_β, H_1..H_β)` satisfying `(F1)–(F2)`. -/
structure FrozenOutcome {K : Type} [Field K] {N e k d : ℕ}
    {U : GradedSubspace K N e} (C : QuotCircuit U k d) (β : ℕ)
    (B0 : StrengthFn e) (YbarMax ZbarMax : Fin e → ℕ) where
  Ystar : QuotGradedSubspace U
  hY_strong : Ystar.IsLiftedStrong B0
  hY_deg : ∀ i : Fin e, d - 1 < i.val + 1 → Ystar.piece i = ⊥
  hY_dim : vecLe Ystar.dimSeq YbarMax
  X : Fin β → QuotGradedSubspace U
  hX_deg : ∀ s : Fin β, ∀ i : Fin e, d - 1 < i.val + 1 → (X s).piece i = ⊥
  hZ_strong : (Ystar.sup (quotSupFamily X)).IsLiftedStrong B0
  hDisj : ∀ i : Fin e, Ystar.piece i ⊓ (⨆ s : Fin β, (X s).piece i) = ⊥
  hX_indep : ∀ i : Fin e, iSupIndep (fun s : Fin β => (X s).piece i)
  hZ_dim : vecLe (Ystar.sup (quotSupFamily X)).dimSeq ZbarMax
  H : Fin β → U.quotRing
  hH_bad : ∀ s : Fin β, H s ∈ badSet Ystar C
  hH_mem : ∀ s : Fin β, H s ∈ (Ystar.sup (X s)).subalgebra
  hH_na : ∀ s₁ s₂ : Fin β, s₁ ≠ s₂ → ¬ Associated (H s₁) (H s₂)

/-- Helper: given an `s0`-collapse of `F ∈ R_d`, build a graded subspace `X ⊆ R_{≤ d-1}` with
`X.dimSeq ≤ vecLtDeg e d (2 * s0)` and `F ∈ X.subalgebra`. -/
private lemma exists_collapse_subspace {K : Type} [Field K] {N e d s0 : ℕ}
    (hd : 2 ≤ d) (hde : d ≤ e) {U : GradedSubspace K N e}
    {F : U.quotRing} (hF_hom : IsQuotForm U d F) (hCol : HasQuotCollapse U d s0 F) :
    ∃ X : QuotGradedSubspace U,
      (∀ i : Fin e, d - 1 < i.val + 1 → X.piece i = ⊥) ∧
      vecLe X.dimSeq (vecLtDeg e d (2 * s0)) ∧
      F ∈ X.subalgebra := by
  classical
  rcases hCol with ⟨G, degG, hdegG, hmem⟩
  rw [Ideal.mem_span_range_iff_exists_fun] at hmem
  rcases hmem with ⟨A, hA⟩
  -- Replace each `A j` by its homogeneous component of degree `d - degG j`.
  let B_comp : Fin s0 → U.quotRing := fun j => quotHomogComp U (d - degG j) (A j)
  have hB_hom : ∀ j, IsQuotForm U (d - degG j) (B_comp j) := fun j => by
    rw [isQuotForm_iff_quotHomogComp]
    rcases Ideal.Quotient.mk_surjective (A j) with ⟨p, hp⟩
    dsimp only [B_comp]
    rw [← hp]
    change quotHomogComp U (d - degG j) (U.quotMap (MvPolynomial.homogeneousComponent (d - degG j) p)) =
      U.quotMap (MvPolynomial.homogeneousComponent (d - degG j) p)
    rw [quotHomogComp_quotMap,
      MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.homogeneousComponent_isHomogeneous _ _)]
    simp
  have hF_sum : F = ∑ j : Fin s0, B_comp j * G j := by
    have h1 := (isQuotForm_iff_quotHomogComp U d F).mp hF_hom
    rw [← h1, ← hA, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact quotHomogComp_mul_of_isQuotForm U (le_of_lt (hdegG j).2.1) (A j) (hdegG j).2.2
  let gens (i : Fin e) : Finset U.quotRing :=
    (Finset.univ.filter fun j : Fin s0 => degG j = i.val + 1).image G ∪
    (Finset.univ.filter fun j : Fin s0 => d - degG j = i.val + 1).image B_comp
  let X : QuotGradedSubspace U :=
    { piece := fun i => Submodule.span K (gens i : Set U.quotRing)
      isQuotForm := fun i r hr => by
        refine Submodule.span_induction (p := fun y _ => IsQuotForm U (i.val + 1) y)
          ?_ ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, map_zero _⟩
          (fun a b _ _ ⟨Fa, hFa, ha⟩ ⟨Fb, hFb, hb⟩ => ⟨Fa + Fb, hFa.add hFb, by rw [map_add, ha, hb]⟩)
          (fun c a _ ⟨Fa, hFa, ha⟩ => ⟨c • Fa, by
            have hC := MvPolynomial.isHomogeneous_C (Fin N) c
            simpa [MvPolynomial.smul_eq_C_mul] using hC.mul hFa, by rw [map_smul, ha]⟩) hr
        intro y hy
        rw [Finset.mem_coe, Finset.mem_union] at hy
        rcases hy with hy1 | hy2
        · rcases Finset.mem_image.mp hy1 with ⟨j, hj, rfl⟩
          have hj' := (Finset.mem_filter.mp hj).2
          exact hj' ▸ (hdegG j).2.2
        · rcases Finset.mem_image.mp hy2 with ⟨j, hj, rfl⟩
          have hj' := (Finset.mem_filter.mp hj).2
          exact hj' ▸ hB_hom j }
  refine ⟨X, ?_, ?_, ?_⟩
  · intro i hi
    have hempty : gens i = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      rw [Finset.mem_union] at hy
      rcases hy with hy1 | hy2
      · rcases Finset.mem_image.mp hy1 with ⟨j, hj, _⟩
        have := (Finset.mem_filter.mp hj).2
        have := (hdegG j).2.1
        omega
      · rcases Finset.mem_image.mp hy2 with ⟨j, hj, _⟩
        have := (Finset.mem_filter.mp hj).2
        have := (hdegG j).1
        omega
    change Submodule.span K (gens i : Set U.quotRing) = ⊥
    rw [hempty, Finset.coe_empty, Submodule.span_empty]
  · intro i
    dsimp only [vecLtDeg]
    split_ifs with hi
    · calc X.dimSeq i = Module.finrank K (Submodule.span K (gens i : Set U.quotRing)) := rfl
        _ ≤ (gens i : Set U.quotRing).toFinset.card := finrank_span_le_card _
        _ = (gens i).card := by simp
        _ ≤ ((Finset.univ.filter fun j : Fin s0 => degG j = i.val + 1).image G).card +
            ((Finset.univ.filter fun j : Fin s0 => d - degG j = i.val + 1).image B_comp).card :=
          Finset.card_union_le _ _
        _ ≤ (Finset.univ.filter fun j : Fin s0 => degG j = i.val + 1).card +
            (Finset.univ.filter fun j : Fin s0 => d - degG j = i.val + 1).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ s0 + s0 := Nat.add_le_add (le_trans (Finset.card_filter_le _ _) (by simp))
            (le_trans (Finset.card_filter_le _ _) (by simp))
        _ = 2 * s0 := by omega
    · have hempty : gens i = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        rw [Finset.mem_union] at hy
        rcases hy with hy1 | hy2
        · rcases Finset.mem_image.mp hy1 with ⟨j, hj, _⟩
          have := (Finset.mem_filter.mp hj).2; have := (hdegG j).2.1; omega
        · rcases Finset.mem_image.mp hy2 with ⟨j, hj, _⟩
          have := (Finset.mem_filter.mp hj).2; have := (hdegG j).1; omega
      change Module.finrank K (Submodule.span K (gens i : Set U.quotRing)) ≤ 0
      rw [hempty, Finset.coe_empty, Submodule.span_empty, finrank_bot]
  · rw [hF_sum]
    refine Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ ?_ ?_
    · have hlt : d - degG j - 1 < e := by have := (hdegG j).1; omega
      let iB : Fin e := ⟨d - degG j - 1, hlt⟩
      have hiB : d - degG j = iB.val + 1 := by dsimp [iB]; have := (hdegG j).2.1; omega
      refine Algebra.subset_adjoin (Submodule.mem_iSup_of_mem iB (Submodule.subset_span ?_))
      rw [Finset.mem_coe, Finset.mem_union]
      exact Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hiB⟩, rfl⟩)
    · have hlt : degG j - 1 < e := by have := (hdegG j).2.1; omega
      let iG : Fin e := ⟨degG j - 1, hlt⟩
      have hiG : degG j = iG.val + 1 := by dsimp [iG]; have := (hdegG j).1; omega
      refine Algebra.subset_adjoin (Submodule.mem_iSup_of_mem iG (Submodule.subset_span ?_))
      rw [Finset.mem_coe, Finset.mem_union]
      exact Or.inl (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hiG⟩, rfl⟩)

/-- Helper: `iSupIndep` for submodules implies each summand of a vanishing finite sum is `0`. -/
private lemma iSupIndep_finset_sum_eq_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ι : Type*} [DecidableEq ι] {p : ι → Submodule K V} (hp : iSupIndep p)
    (S : Finset ι) (f : ι → V) (hf : ∀ i ∈ S, f i ∈ p i) (hsum : ∑ i ∈ S, f i = 0) :
    ∀ i ∈ S, f i = 0 := by
  intro i hi
  have h1 : f i = - ∑ j ∈ S.erase i, f j :=
    eq_neg_of_add_eq_zero_left ((Finset.add_sum_erase S f hi).trans hsum)
  have hmem2 : f i ∈ ⨆ (j : ι) (_ : j ≠ i), p j := by
    rw [h1]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_)
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hne (hf j (Finset.mem_of_mem_erase hj)))
  have hbot : f i ∈ p i ⊓ ⨆ (j : ι) (_ : j ≠ i), p j := ⟨hf i hi, hmem2⟩
  rw [(hp i).eq_bot, Submodule.mem_bot] at hbot
  exact hbot

private lemma iSup_fin_snoc {α : Type*} [CompleteLattice α] {s : ℕ}
    (f : Fin s → α) (a : α) :
    (⨆ r : Fin (s + 1), Fin.snoc f a r) = (⨆ r : Fin s, f r) ⊔ a := by
  refine le_antisymm (iSup_le fun r => Fin.lastCases ?_ (fun r' => ?_) r)
    (sup_le (iSup_le fun r' => le_trans (by simp) (le_iSup (fun r => Fin.snoc f a r) r'.castSucc))
      (le_trans (by simp) (le_iSup (fun r => Fin.snoc f a r) (Fin.last s))))
  · simp [le_sup_right]
  · simp only [Fin.snoc_castSucc]; exact le_trans (le_iSup f r') le_sup_left

/-- Helper: in a direct sum `Y* ⊕ ⨁_{s : Fin β} X_s` that is `B`-lifted strong (`B` AH-sufficient),
forms `H_s ∈ K[Y* ⊕ X_s]_d \ Y*.ideal` are pairwise non-associate. -/
private lemma pairwise_non_associate_disjoint_blocks {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e d β : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d) (hde : d ≤ e)
    {B : StrengthFn e} (hB : IsAHSufficient e B)
    {U : GradedSubspace K N e}
    (Ystar : QuotGradedSubspace U) (X : Fin β → QuotGradedSubspace U)
    (hZ_strong : (Ystar.sup (quotSupFamily X)).IsLiftedStrong B)
    (hDisj : ∀ i : Fin e, Ystar.piece i ⊓ (⨆ s : Fin β, (X s).piece i) = ⊥)
    (hX_indep : ∀ i : Fin e, iSupIndep (fun s : Fin β => (X s).piece i))
    (H : Fin β → U.quotRing)
    (hH_hom : ∀ s, IsQuotForm U d (H s))
    (hH_nid : ∀ s, H s ∉ Ystar.ideal)
    (hH_mem : ∀ s, H s ∈ (Ystar.sup (X s)).subalgebra) :
    ∀ s₁ s₂ : Fin β, s₁ ≠ s₂ → ¬ Associated (H s₁) (H s₂) := by
  classical
  have hU_strong : U.IsStrong B := isStrong_of_isLiftedStrong hB.1 hZ_strong
  have : IsDomain U.quotRing := (hB.2 K N hN U hU_strong).2.1
  -- Build a `BasisLift` for `Ystar` and each `X s`, then combine into a `BasisLift` for `Z = Y* ⊕ ⨁ X_s`.
  have hexY := exists_basisLift U Ystar
  rcases hexY with ⟨mY, bY, _⟩
  have hexX : ∀ s : Fin β, ∃ (ms : ℕ) (bs : BasisLift (X s) ms), ms = vecNorm (X s).dimSeq :=
    fun s => exists_basisLift U (X s)
  let ms : Fin β → ℕ := fun s => (hexX s).choose
  let bs : (s : Fin β) → BasisLift (X s) (ms s) := fun s => (hexX s).choose_spec.choose
  -- Combine `Fin mY ⊕ (Σ s : Fin β, Fin (ms s))` via `Fintype.equivFin`.
  let ι := Fin mY ⊕ Σ s : Fin β, Fin (ms s)
  let eqv : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let polyFn : ι → MvPolynomial (Fin N) K :=
    Sum.elim bY.poly (fun p => (bs p.1).poly p.2)
  let degFn : ι → Fin e :=
    Sum.elim bY.deg (fun p => (bs p.1).deg p.2)
  -- Linear independence of `U.quotMap ∘ polyFn` from `hDisj`, `hX_indep`, and grading!
  have hLI_ι : LinearIndependent K (fun x : ι => U.quotMap (polyFn x)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    -- Project `hc` to each degree `i : Fin e` using `quotHomogComp U (i.val + 1)`.
    have hdeg_zero : ∀ i : Fin e,
        (∑ j : Fin mY, if bY.deg j = i then c (Sum.inl j) • U.quotMap (bY.poly j) else 0) +
        (∑ s : Fin β, ∑ j : Fin (ms s),
          if (bs s).deg j = i then c (Sum.inr ⟨s, j⟩) • U.quotMap ((bs s).poly j) else 0) = 0 := by
      intro i
      have hproj := congrArg (quotHomogComp U (i.val + 1)) hc
      rw [map_zero, map_sum, Fintype.sum_sum_type, Fintype.sum_sigma] at hproj
      have hterm_Y : ∀ j : Fin mY,
          quotHomogComp U (i.val + 1) (c (Sum.inl j) • U.quotMap (bY.poly j)) =
          if bY.deg j = i then c (Sum.inl j) • U.quotMap (bY.poly j) else 0 := by
        intro j
        rw [map_smul, quotHomogComp_quotMap,
          MvPolynomial.homogeneousComponent_of_mem (bY.isHomogeneous j)]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; apply h2; exact Fin.ext (by omega)
        · exfalso; apply h1; rw [h2]
        · simp
      have hterm_X : ∀ (s : Fin β) (j : Fin (ms s)),
          quotHomogComp U (i.val + 1) (c (Sum.inr ⟨s, j⟩) • U.quotMap ((bs s).poly j)) =
          if (bs s).deg j = i then c (Sum.inr ⟨s, j⟩) • U.quotMap ((bs s).poly j) else 0 := by
        intro s j
        rw [map_smul, quotHomogComp_quotMap,
          MvPolynomial.homogeneousComponent_of_mem ((bs s).isHomogeneous j)]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; apply h2; exact Fin.ext (by omega)
        · exfalso; apply h1; rw [h2]
        · simp
      simpa [polyFn, hterm_Y, hterm_X, map_sum] using hproj
    -- Split `Ystar.piece i` and `⨆ s, (X s).piece i` using `hDisj i`.
    have hY_zero : ∀ i : Fin e,
        (∑ j : Fin mY, if bY.deg j = i then c (Sum.inl j) • U.quotMap (bY.poly j) else 0) = 0 := by
      intro i
      set y_i := ∑ j : Fin mY, if bY.deg j = i then c (Sum.inl j) • U.quotMap (bY.poly j) else 0
      set x_i := ∑ s : Fin β, ∑ j : Fin (ms s),
        if (bs s).deg j = i then c (Sum.inr ⟨s, j⟩) • U.quotMap ((bs s).poly j) else 0
      have hy_mem : y_i ∈ Ystar.piece i := Submodule.sum_mem _ fun j _ => by
        split_ifs with hj
        · exact Submodule.smul_mem _ _ (hj ▸ bY.mem_piece j)
        · exact Submodule.zero_mem _
      have hx_mem : x_i ∈ ⨆ s : Fin β, (X s).piece i := Submodule.sum_mem _ fun s _ =>
        Submodule.mem_iSup_of_mem s (Submodule.sum_mem _ fun j _ => by
          split_ifs with hj
          · exact Submodule.smul_mem _ _ (hj ▸ (bs s).mem_piece j)
          · exact Submodule.zero_mem _)
      have hneg : y_i = -x_i := eq_neg_of_add_eq_zero_left (hdeg_zero i)
      have hy_in_inf : y_i ∈ Ystar.piece i ⊓ ⨆ s : Fin β, (X s).piece i :=
        ⟨hy_mem, hneg ▸ Submodule.neg_mem _ hx_mem⟩
      rw [hDisj i, Submodule.mem_bot] at hy_in_inf
      exact hy_in_inf
    have hX_zero : ∀ (i : Fin e) (s : Fin β),
        (∑ j : Fin (ms s), if (bs s).deg j = i then c (Sum.inr ⟨s, j⟩) • U.quotMap ((bs s).poly j) else 0) = 0 := by
      intro i s
      have hsum_X : ∑ s' : Fin β, ∑ j : Fin (ms s'),
          (if (bs s').deg j = i then c (Sum.inr ⟨s', j⟩) • U.quotMap ((bs s').poly j) else 0) = 0 := by
        have := hdeg_zero i
        rw [hY_zero i, zero_add] at this
        exact this
      have hmem_s : ∀ s' : Fin β,
          (∑ j : Fin (ms s'), if (bs s').deg j = i then c (Sum.inr ⟨s', j⟩) • U.quotMap ((bs s').poly j) else 0) ∈
          (X s').piece i := fun s' => Submodule.sum_mem _ fun j _ => by
        split_ifs with hj
        · exact Submodule.smul_mem _ _ (hj ▸ (bs s').mem_piece j)
        · exact Submodule.zero_mem _
      exact iSupIndep_finset_sum_eq_zero (hX_indep i) Finset.univ
        (fun s' => ∑ j : Fin (ms s'), if (bs s').deg j = i then c (Sum.inr ⟨s', j⟩) • U.quotMap ((bs s').poly j) else 0)
        (fun s' _ => hmem_s s') hsum_X s (Finset.mem_univ s)
    intro x
    cases x with
    | inl j =>
      have hsum : ∑ j' : Fin mY, c (Sum.inl j') • U.quotMap (bY.poly j') = 0 := by
        have hsum_i := Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin e))) (fun i _ => hY_zero i)
        rw [Finset.sum_comm] at hsum_i
        simpa [Finset.sum_ite_eq'] using hsum_i
      exact Fintype.linearIndependent_iff.mp bY.linIndep (fun j' => c (Sum.inl j')) hsum j
    | inr p =>
      rcases p with ⟨s, j⟩
      have hsum : ∑ j' : Fin (ms s), c (Sum.inr ⟨s, j'⟩) • U.quotMap ((bs s).poly j') = 0 := by
        have hsum_i := Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin e))) (fun i _ => hX_zero i s)
        rw [Finset.sum_comm] at hsum_i
        simpa [Finset.sum_ite_eq'] using hsum_i
      exact Fintype.linearIndependent_iff.mp (bs s).linIndep (fun j' => c (Sum.inr ⟨s, j'⟩)) hsum j
  -- Build `bZ : BasisLift (Ystar.sup (quotSupFamily X)) (Fintype.card ι)`.
  let bZ : BasisLift (Ystar.sup (quotSupFamily X)) (Fintype.card ι) :=
    { poly := fun idx => polyFn (eqv.symm idx)
      deg := fun idx => degFn (eqv.symm idx)
      isHomogeneous := fun idx => by
        cases h : eqv.symm idx with
        | inl j => exact bY.isHomogeneous j
        | inr p => exact (bs p.1).isHomogeneous p.2
      mem_piece := fun idx => by
        cases h : eqv.symm idx with
        | inl j => exact Submodule.mem_sup_left (bY.mem_piece j)
        | inr p => exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem p.1 ((bs p.1).mem_piece p.2))
      linIndep := hLI_ι.comp eqv.symm eqv.symm.injective
      span_eq := by
        have hrange : Set.range (fun idx => U.quotMap (polyFn (eqv.symm idx))) =
            Set.range (fun j => U.quotMap (bY.poly j)) ∪
            ⋃ s : Fin β, Set.range (fun j => U.quotMap ((bs s).poly j)) := by
          ext r
          simp only [Set.mem_range, Set.mem_union, Set.mem_iUnion]
          constructor
          · rintro ⟨idx, rfl⟩
            cases eqv.symm idx with
            | inl j => exact Or.inl ⟨j, rfl⟩
            | inr p => exact Or.inr ⟨p.1, p.2, rfl⟩
          · rintro (⟨j, rfl⟩ | ⟨s, j, rfl⟩)
            · exact ⟨eqv (Sum.inl j), by simp [polyFn]⟩
            · exact ⟨eqv (Sum.inr ⟨s, j⟩), by simp [polyFn]⟩
        rw [hrange, Submodule.span_union, Submodule.span_iUnion, bY.span_eq]
        simp_rw [(bs _).span_eq]
        change Ystar.toSubmodule ⊔ ⨆ s, (X s).toSubmodule = (Ystar.sup (quotSupFamily X)).toSubmodule
        simp only [QuotGradedSubspace.toSubmodule, QuotGradedSubspace.sup, quotSupFamily]
        rw [iSup_sup_eq, iSup_comm] }
  have hAlgInd := (prime_extension_and_factorial_closure hN (by omega) hB bZ hZ_strong).1
  -- Convert `hAlgInd` to `ι`.
  have hAlgInd_ι : AlgebraicIndependent K (fun x : ι => U.quotMap (polyFn x)) := by
    have h1 := hAlgInd.comp eqv eqv.injective
    have heq : ((fun j => U.quotMap (bZ.poly j)) ∘ eqv) = fun x : ι => U.quotMap (polyFn x) := by
      funext x; simp [bZ]
    rwa [heq] at h1
  -- Now prove pairwise non-association!
  intro s₁ s₂ hne hass
  rcases hass.symm with ⟨u, hu⟩
  rcases (isUnit_quotRing_iff U u.val).mp u.isUnit with ⟨c, hc0, hc⟩
  have hH_eq : H s₁ = c • H s₂ := by rw [Algebra.smul_def c (H s₂), mul_comm, hc, hu]
  -- Represent `H s` as `MvPolynomial.aeval (U.quotMap ∘ polyFn) P_s` where `P_s` uses only `inl` and `inr ⟨s, _⟩`.
  have hrep : ∀ s : Fin β, ∃ P : MvPolynomial ι K,
      MvPolynomial.aeval (fun x : ι => U.quotMap (polyFn x)) P = H s ∧
      ∀ v ∈ P.vars, (∃ j, v = Sum.inl j) ∨ (∃ j, v = Sum.inr ⟨s, j⟩) := by
    intro s
    have hsub : (Ystar.sup (X s)).subalgebra ≤
        Algebra.adjoin K (Set.range fun x : Fin mY ⊕ Fin (ms s) =>
          U.quotMap (Sum.elim bY.poly (bs s).poly x)) := by
      rw [QuotGradedSubspace.subalgebra, Algebra.adjoin_le_iff]
      intro r hr
      have hr_span : r ∈ Submodule.span K (Set.range fun x : Fin mY ⊕ Fin (ms s) =>
          U.quotMap (Sum.elim bY.poly (bs s).poly x)) := by
        have hrange : Set.range (fun x : Fin mY ⊕ Fin (ms s) => U.quotMap (Sum.elim bY.poly (bs s).poly x)) =
            Set.range (fun j => U.quotMap (bY.poly j)) ∪ Set.range (fun j => U.quotMap ((bs s).poly j)) := by
          ext y; simp only [Set.mem_range, Set.mem_union]
          exact ⟨fun ⟨x, hx⟩ => by cases x with | inl j => exact Or.inl ⟨j, hx⟩ | inr j => exact Or.inr ⟨j, hx⟩,
                 fun h => h.elim (fun ⟨j, hj⟩ => ⟨Sum.inl j, hj⟩) (fun ⟨j, hj⟩ => ⟨Sum.inr j, hj⟩)⟩
        rw [hrange, Submodule.span_union, bY.span_eq, (bs s).span_eq]
        change r ∈ Ystar.toSubmodule ⊔ (X s).toSubmodule
        simp only [QuotGradedSubspace.toSubmodule, QuotGradedSubspace.sup] at hr ⊢
        rwa [iSup_sup_eq] at hr
      refine Submodule.span_induction (p := fun y _ => y ∈ Algebra.adjoin K _)
        (fun y hy => Algebra.subset_adjoin hy) (Subalgebra.zero_mem _) (fun _ _ _ _ ha hb => add_mem ha hb)
        (fun a _ _ hb => Subalgebra.smul_mem _ hb a) hr_span
    have hmem' := hsub (hH_mem s)
    rw [Algebra.adjoin_range_eq_range_aeval] at hmem'
    rcases hmem' with ⟨Q, hQ⟩
    let emb : Fin mY ⊕ Fin (ms s) → ι := Sum.elim Sum.inl (fun j => Sum.inr ⟨s, j⟩)
    refine ⟨MvPolynomial.rename emb Q, ?_, ?_⟩
    · rw [MvPolynomial.aeval_rename]
      have hcomp : (fun x : ι => U.quotMap (polyFn x)) ∘ emb =
          fun x : Fin mY ⊕ Fin (ms s) => U.quotMap (Sum.elim bY.poly (bs s).poly x) := by
        funext x; cases x <;> rfl
      rw [hcomp]
      exact hQ
    · intro v hv
      rcases Finset.mem_image.mp (MvPolynomial.vars_rename emb Q hv) with ⟨x, _, rfl⟩
      cases x with
      | inl j => exact Or.inl ⟨j, rfl⟩
      | inr j => exact Or.inr ⟨j, rfl⟩
  rcases hrep s₁ with ⟨P₁, hP₁_eq, hP₁_vars⟩
  rcases hrep s₂ with ⟨P₂, hP₂_eq, hP₂_vars⟩
  have hP_eq : P₁ = MvPolynomial.C c * P₂ := by
    apply (algebraicIndependent_iff_injective_aeval.mp hAlgInd_ι)
    rw [map_mul, MvPolynomial.aeval_C, ← Algebra.smul_def, hP₁_eq, hP₂_eq, hH_eq]
  -- Therefore every variable of `P₁` must be `Sum.inl j` (cannot be `Sum.inr ⟨s₁, _⟩` since `P₂` has none!).
  have hP₁_inl : ∀ v ∈ P₁.vars, ∃ j : Fin mY, v = Sum.inl j := by
    intro v hv
    rcases hP₁_vars v hv with h | ⟨j, rfl⟩
    · exact h
    · exfalso
      rw [hP_eq] at hv
      have hv2 : Sum.inr ⟨s₁, j⟩ ∈ P₂.vars := by
        have hsub := MvPolynomial.vars_mul (MvPolynomial.C c) P₂ hv
        rw [Finset.mem_union] at hsub
        rcases hsub with hC | h2
        · simp [MvPolynomial.vars_C] at hC
        · exact h2
      rcases hP₂_vars _ hv2 with ⟨_, h⟩ | ⟨_, h⟩
      · cases h
      · injection h with hsig
        exact hne (congrArg Sigma.fst hsig)
  apply hH_nid s₁
  rw [← hP₁_eq, MvPolynomial.as_sum P₁, map_sum]
  have hcoeff0 : P₁.coeff 0 = 0 := by
    have h0 := congrArg (quotHomogComp U 0) hP₁_eq
    have hH0 : quotHomogComp U 0 (H s₁) = 0 := by
      rcases hH_hom s₁ with ⟨F, hF, hFeq⟩
      rw [← hFeq, quotHomogComp_quotMap, MvPolynomial.homogeneousComponent_of_mem hF,
        ite_eq_right (fun h => by omega), map_zero]
    rw [hH0, MvPolynomial.as_sum P₁, map_sum, map_sum] at h0
    have hterm : ∀ m ∈ P₁.support,
        quotHomogComp U 0 (MvPolynomial.aeval (fun x : ι => U.quotMap (polyFn x)) (MvPolynomial.monomial m (P₁.coeff m))) =
        if m = 0 then algebraMap K U.quotRing (P₁.coeff 0) else 0 := by
      intro m _
      rw [MvPolynomial.aeval_monomial]
      by_cases hm : m = 0
      · subst hm; simp only [Finsupp.prod_zero_index, mul_one, ↓reduceIte]
        exact (isQuotForm_iff_quotHomogComp U 0 _).mp ((isQuotForm_zero_iff U _).mpr ⟨P₁.coeff 0, rfl⟩)
      · rw [ite_eq_right (fun h => absurd h hm)]
        have hdeg_pos : 0 < m.sum (fun x k => k * ((degFn x).val + 1)) := by
          rcases Finsupp.support_nonempty_iff.mpr hm with ⟨x, hx⟩
          have hxpos : 0 < m x := Finsupp.mem_support_iff.mp hx |> Nat.pos_of_ne_zero
          rw [Finsupp.sum]
          have hle := Finset.single_le_sum (f := fun y => m y * ((degFn y).val + 1))
            (fun _ _ => Nat.zero_le _) hx
          have : 0 < m x * ((degFn x).val + 1) := Nat.mul_pos hxpos (Nat.succ_pos _)
          omega
        have hhom_mon : IsQuotForm U (m.sum fun x k => k * ((degFn x).val + 1))
            (algebraMap K U.quotRing (P₁.coeff m) * m.prod fun x k => U.quotMap (polyFn x) ^ k) := by
          refine ⟨MvPolynomial.C (P₁.coeff m) * m.prod (fun x k => (polyFn x) ^ k), ?_, ?_⟩
          · have hC := MvPolynomial.isHomogeneous_C (Fin N) (P₁.coeff m)
            have hP : (m.prod fun x k => (polyFn x) ^ k).IsHomogeneous (m.sum fun x k => k * ((degFn x).val + 1)) := by
              rw [Finsupp.prod, Finsupp.sum]
              refine Finset.induction_on m.support ?_ ?_
              · simp [MvPolynomial.isHomogeneous_one]
              · intro x t hx iht
                rw [Finset.prod_insert hx, Finset.sum_insert hx]
                have hx_hom : (polyFn x).IsHomogeneous ((degFn x).val + 1) := by
                  cases x with
                  | inl j => exact bY.isHomogeneous j
                  | inr p => exact (bs p.1).isHomogeneous p.2
                have hx_pow : ((polyFn x) ^ (m x)).IsHomogeneous (m x * ((degFn x).val + 1)) := by
                  simpa [mul_comm] using hx_hom.pow (m x)
                exact hx_pow.mul iht
            simpa using hC.mul hP
          · simp [map_mul, map_pow]
        rcases hhom_mon with ⟨G, hG, hGeq⟩
        rw [← hGeq, quotHomogComp_quotMap, MvPolynomial.homogeneousComponent_of_mem hG,
          ite_eq_right (fun h => by omega), map_zero]
    rw [Finset.sum_congr rfl hterm] at h0
    by_cases h0mem : (0 : ι →₀ ℕ) ∈ P₁.support
    · rw [Finset.sum_ite_eq' P₁.support 0] at h0
      simp only [h0mem, ↓reduceIte] at h0
      exact algebraMap_quotRing_injective U (h0.trans (map_zero (algebraMap K U.quotRing)).symm)
    · exact MvPolynomial.notMem_support_iff.mp h0mem
  refine Ideal.sum_mem _ fun m hm => ?_
  have hm_ne : m ≠ 0 := fun h => by subst h; exact MvPolynomial.mem_support_iff.mp hm hcoeff0
  rcases Finsupp.support_nonempty_iff.mpr hm_ne with ⟨v, hv⟩
  have hv_vars : v ∈ P₁.vars := by
    rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.mem_degrees]
    exact ⟨m, MvPolynomial.mem_support_iff.mp hm, hv⟩
  rcases hP₁_inl v hv_vars with ⟨j, rfl⟩
  rw [MvPolynomial.aeval_monomial]
  refine Ideal.mul_mem_left _ _ ?_
  rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hv]
  have hpos : 0 < m (Sum.inl j) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  rw [hk, pow_succ]
  refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ?_)
  exact Ideal.subset_span (Submodule.mem_iSup_of_mem (bY.deg j) (bY.mem_piece j))

/-- **Proposition 5.2 (Frozen Output Termination)**: Under `U.piece i` having strength
`≥ frozenMAlg hde B0 κ0 β U.dimSeq i`, the lexicographic descent terminates either in Branch A
(`badSet Y* C = ∅`) or with a `FrozenOutcome` satisfying `(F1)–(F2)`. -/
theorem frozen_output_termination {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e k d s0 β : ℕ} (hN : 1 ≤ N) (hd : 2 ≤ d) (hde : d ≤ e) (hs0 : 1 ≤ s0) (hβ : 1 ≤ β)
    (hOS24 : OS24Theorem) (hGOS : GOSTheorem)
    {B B0 : StrengthFn e} (hB : IsAHSufficient e B) (hB0_asc : IsAscending B0)
    (hB_B0 : strengthLe (regH B (vecLeDeg e d 1)) B0)
    {U : GradedSubspace K N e} (C : QuotCircuit U k d)
    (hCol : ∀ F ∈ C.irredSet, IsQuotForm U d F → HasQuotCollapse U d s0 F)
    (hU_alg : ∀ i : Fin e,
      IsStrongSubspace (i.val + 1) (frozenMAlg hde B0 (vecLtDeg e d (2 * s0)) β U.dimSeq i) (U.piece i)) :
    (∃ Ystar : QuotGradedSubspace U,
      Ystar.IsLiftedStrong B0 ∧
      (∀ i : Fin e, d - 1 < i.val + 1 → Ystar.piece i = ⊥) ∧
      vecLe Ystar.dimSeq (frozenZbarMax hde B0 (vecLtDeg e d (2 * s0)) β U.dimSeq) ∧
      badSet Ystar C = ∅) ∨
    Nonempty (FrozenOutcome C β B0
      (frozenYbarMax hde B0 (vecLtDeg e d (2 * s0)) β U.dimSeq)
      (frozenZbarMax hde B0 (vecLtDeg e d (2 * s0)) β U.dimSeq)) := by
  classical
  let κ0 := vecLtDeg e d (2 * s0)
  let T := frozenTmax hde B0 κ0 β U.dimSeq
  let YbarMax := frozenYbarMax hde B0 κ0 β U.dimSeq
  let ZbarMax := frozenZbarMax hde B0 κ0 β U.dimSeq
  let M_bound : ℕ → (Fin (d - 1) → ℕ) := fun t => truncVec hde (roundBounds B0 κ0 β U.dimSeq t).2
  have hB_le_B0 : strengthLe B B0 :=
    strengthLe_trans (regPair_spec hB.1 (vecLeDeg e d 1)).2.2.2.1 hB_B0
  have hU_B0 : U.IsStrong B0 := fun i =>
    isStrongSubspace_mono (le_max_left _ _) (hU_alg i)
  have hU_reg : ∀ t ≤ T,
      U.IsStrong (regH (ladderUp B0 (roundBounds B0 κ0 β U.dimSeq t).2 β)
        (roundBounds B0 κ0 β U.dimSeq t).1) := by
    intro t ht i
    have hmem : t ∈ Finset.range (T + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le ht)
    have hle : regH (ladderUp B0 (roundBounds B0 κ0 β U.dimSeq t).2 β)
        (roundBounds B0 κ0 β U.dimSeq t).1 U.dimSeq i ≤
        frozenMAlg hde B0 κ0 β U.dimSeq i :=
      le_trans (Finset.le_sup (f := fun t' =>
        regH (ladderUp B0 (roundBounds B0 κ0 β U.dimSeq t').2 β)
          (roundBounds B0 κ0 β U.dimSeq t').1 U.dimSeq i) hmem) (le_max_right _ _)
    exact isStrongSubspace_mono hle (hU_alg i)
  -- Well-founded induction on `ω : Fin (d - 1) → ℕ`!
  have hMain : ∀ (ω : Fin (d - 1) → ℕ) (t : ℕ)
      (Yt : QuotGradedSubspace U)
      (Xt : U.quotRing → QuotGradedSubspace U),
      maxEnd M_bound ω t ≤ T →
      Yt.IsLiftedStrong B0 →
      (∀ i : Fin e, d - 1 < i.val + 1 → Yt.piece i = ⊥) →
      vecLe Yt.dimSeq (roundBounds B0 κ0 β U.dimSeq t).1 →
      (∀ F ∈ badSet Yt C,
        (∀ i : Fin e, d - 1 < i.val + 1 → (Xt F).piece i = ⊥) ∧
        vecLe (Xt F).dimSeq (roundBounds B0 κ0 β U.dimSeq t).2 ∧
        F ∈ (Yt.sup (Xt F)).subalgebra ∧
        revLexLe (truncVec hde (Xt F).dimSeq) ω) →
      (∃ Ystar : QuotGradedSubspace U,
        Ystar.IsLiftedStrong B0 ∧
        (∀ i : Fin e, d - 1 < i.val + 1 → Ystar.piece i = ⊥) ∧
        vecLe Ystar.dimSeq ZbarMax ∧
        badSet Ystar C = ∅) ∨
      Nonempty (FrozenOutcome C β B0 YbarMax ZbarMax) := by
    intro ω
    induction ω using (wellFounded_revLexLt (d - 1)).induction with
    | h ω ih =>
      intro t Yt Xt hmaxEnd hYt_str hYt_deg hYt_dim hXt_inv
      have ht_le : t ≤ T := le_trans (le_maxEnd M_bound ω t) hmaxEnd
      let Yb := (roundBounds B0 κ0 β U.dimSeq t).1
      let Mb := (roundBounds B0 κ0 β U.dimSeq t).2
      let BYstar := ladderUp B0 Mb β
      have hBYstar_asc : IsAscending BYstar := isAscending_ladderUp hB0_asc Mb β
      -- Step 1: Take `BYstar`-hull `Y*` of `Yt` over `bot U`.
      have hbot_str : (QuotGradedSubspace.bot U).IsLiftedStrong (regH BYstar Yb) :=
        bot_isLiftedStrong (hU_reg t ht_le)
      have hregY := (regPair_spec hBYstar_asc Yb).2.2.2.2 K N hN U (QuotGradedSubspace.bot U) Yt
        hbot_str hYt_dim
      rcases hregY with ⟨Ystar, _, hYstar_bot_str, hYstar_sub, hYstar_dim0, _, hYstar_deg0⟩
      -- Note `bot.sup Ystar = Ystar`.
      have hbot_sup : ∀ V : QuotGradedSubspace U, (QuotGradedSubspace.bot U).sup V = V := by
        intro V; cases V; simp only [QuotGradedSubspace.sup, QuotGradedSubspace.bot]
        congr 1; funext i; exact bot_sup_eq _
      rw [hbot_sup] at hYstar_bot_str
      rw [hbot_sup, hbot_sup] at hYstar_sub
      have hYstar_deg : ∀ i : Fin e, d - 1 < i.val + 1 → Ystar.piece i = ⊥ :=
        hYstar_deg0 (d - 1) hYt_deg
      have hYstar_dim : vecLe Ystar.dimSeq (roundZbar B0 β U.dimSeq Yb Mb 0) := by
        intro i
        have h1 := hYstar_dim0 i
        have hbot0 : (QuotGradedSubspace.bot U).dimSeq = fun _ => 0 := by
          funext j; exact finrank_bot K U.quotRing
        have hadd0 : vecAdd U.dimSeq (QuotGradedSubspace.bot U).dimSeq = U.dimSeq := by
          funext j; simp [vecAdd, hbot0]
        rwa [hadd0] at h1
      have hYstar_B0 : Ystar.IsLiftedStrong B0 :=
        quotGradedSubspace_isLiftedStrong_mono (strengthLe_ladderUp_mono hB0_asc Mb (Nat.zero_le β))
          hYstar_bot_str
      have hBad_sub : badSet Ystar C ⊆ badSet Yt C :=
        badSet_antitone hN (by omega) hde hOS24 hGOS hB
          (quotGradedSubspace_isLiftedStrong_mono hB_B0 hYt_str)
          (quotGradedSubspace_isLiftedStrong_mono hB_B0 hYstar_B0) hYstar_sub C
      -- If `badSet Ystar C = ∅`, stop in Branch A!
      by_cases hBadEmpty : badSet Ystar C = ∅
      · left
        refine ⟨Ystar, hYstar_B0, hYstar_deg, ?_, hBadEmpty⟩
        intro i
        have ht_mem : t ∈ Finset.range (T + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le ht_le)
        calc Ystar.dimSeq i ≤ roundZbar B0 β U.dimSeq Yb Mb 0 i := hYstar_dim i
          _ ≤ roundZbar B0 β U.dimSeq Yb Mb β i := roundZbar_mono B0 β U.dimSeq Yb Mb (Nat.zero_le β) i
          _ ≤ ZbarMax i := Finset.le_sup (f := fun t' =>
              roundZbar B0 β U.dimSeq (roundBounds B0 κ0 β U.dimSeq t').1
                (roundBounds B0 κ0 β U.dimSeq t').2 β i) ht_mem
      -- Step 2: Build up to `β` disjoint blocks `X_0, ..., X_{β-1}` by induction on `s ≤ β`.
      -- Track prefix `(X_pref : Fin s → QuotGradedSubspace U, H_pref : Fin s → U.quotRing)` or restart!
      have hStep2 : ∀ s : ℕ, s ≤ β →
          (∃ Ystar' : QuotGradedSubspace U,
            Ystar'.IsLiftedStrong B0 ∧
            (∀ i : Fin e, d - 1 < i.val + 1 → Ystar'.piece i = ⊥) ∧
            vecLe Ystar'.dimSeq ZbarMax ∧
            badSet Ystar' C = ∅) ∨
          Nonempty (FrozenOutcome C β B0 YbarMax ZbarMax) ∨
          ∃ (Xs : Fin s → QuotGradedSubspace U) (Hs : Fin s → U.quotRing),
            (∀ r, ∀ i : Fin e, d - 1 < i.val + 1 → (Xs r).piece i = ⊥) ∧
            (Ystar.sup (quotSupFamily Xs)).IsLiftedStrong (ladderUp B0 Mb (β - s)) ∧
            (∀ i : Fin e, Ystar.piece i ⊓ (⨆ r : Fin s, (Xs r).piece i) = ⊥) ∧
            (∀ i : Fin e, iSupIndep (fun r : Fin s => (Xs r).piece i)) ∧
            vecLe (Ystar.sup (quotSupFamily Xs)).dimSeq (roundZbar B0 β U.dimSeq Yb Mb s) ∧
            (∀ r, Hs r ∈ badSet Ystar C) ∧
            (∀ r, Hs r ∈ (Ystar.sup (Xs r)).subalgebra) := by
        intro s hs
        induction s with
        | zero =>
          right; right
          refine ⟨Fin.elim0, Fin.elim0, fun r => Fin.elim0 r, ?_, ?_, ?_, ?_,
            fun r => Fin.elim0 r, fun r => Fin.elim0 r⟩
          · have heq : Ystar.sup (quotSupFamily (U := U) Fin.elim0) = Ystar := by
              cases Ystar; simp only [QuotGradedSubspace.sup, quotSupFamily]
              congr 1; funext i; simp
            rw [heq]; exact hYstar_bot_str
          · intro i; simp
          · intro i; intro r; exact Fin.elim0 r
          · have heq : Ystar.sup (quotSupFamily (U := U) Fin.elim0) = Ystar := by
              cases Ystar; simp only [QuotGradedSubspace.sup, quotSupFamily]
              congr 1; funext i; simp
            rw [heq]; exact hYstar_dim
        | succ s ihs =>
          rcases ihs (Nat.le_of_succ_le hs) with hBrA | hFroz |
            ⟨Xs, Hs, hXs_deg, hZs_str, hZs_disj, hXs_indep, hZs_dim, hHs_bad, hHs_mem⟩
          · exact Or.inl hBrA
          · exact Or.inr (Or.inl hFroz)
          · -- At step `s < β`, define `Bs1 := ladderUp B0 Mb (β - (s + 1))`.
            let Bs1 := ladderUp B0 Mb (β - (s + 1))
            have hBs1_asc : IsAscending Bs1 := isAscending_ladderUp hB0_asc Mb (β - (s + 1))
            have hsub_eq : β - s = (β - (s + 1)) + 1 := by omega
            -- For each `F ∈ badSet Ystar C`, regularize `(Ystar, Xt F, Bs1, Mb)`.
            have hYstar_regBs1 : Ystar.IsLiftedStrong (regH Bs1 Mb) := by
              have h1 : strengthLe (regH Bs1 Mb) (ladderStep Mb Bs1) :=
                strengthLe_regH_ladderStep hBs1_asc Mb
              have h2 : strengthLe (ladderStep Mb Bs1) BYstar := by
                have hle_idx : (β - (s + 1)) + 1 ≤ β := by omega
                exact strengthLe_ladderUp_mono hB0_asc Mb hle_idx
              exact quotGradedSubspace_isLiftedStrong_mono (strengthLe_trans h1 h2) hYstar_bot_str
            have hXc : ∀ F ∈ badSet Ystar C,
                ∃ Xc : QuotGradedSubspace U,
                  Ystar.Disjoint Xc ∧
                  (Ystar.sup Xc).IsLiftedStrong Bs1 ∧
                  (Ystar.sup (Xt F)).subalgebra ≤ (Ystar.sup Xc).subalgebra ∧
                  vecLe Xc.dimSeq (regC Bs1 Mb (vecAdd U.dimSeq Ystar.dimSeq)) ∧
                  (revLexLt Xc.dimSeq (Xt F).dimSeq ∨ Xc = Xt F) ∧
                  (∀ i : Fin e, d - 1 < i.val + 1 → Xc.piece i = ⊥) := by
              intro F hF
              have hinv := hXt_inv F (hBad_sub hF)
              rcases (regPair_spec hBs1_asc Mb).2.2.2.2 K N hN U Ystar (Xt F) hYstar_regBs1 hinv.2.1 with
                ⟨Xc, hdisj, hstr, hsub, hdim, hlex, hdeg⟩
              refine ⟨Xc, hdisj, hstr, hsub, hdim, ?_, hdeg (d - 1) hinv.1⟩
              rcases hlex with hlt | ⟨heq, _, _⟩
              · exact Or.inl hlt
              · exact Or.inr heq
            let Zs := Ystar.sup (quotSupFamily Xs)
            -- Check if some `H_new ∈ badSet Ystar C` has `Zs.Disjoint Xc` and `(Zs.sup Xc).IsLiftedStrong Bs1`.
            by_cases hex : ∃ (H_new : U.quotRing) (hH : H_new ∈ badSet Ystar C),
                let Xc := (hXc H_new hH).choose
                Zs.Disjoint Xc ∧ (Zs.sup Xc).IsLiftedStrong Bs1
            · -- Extend `Xs` and `Hs` by `(Xc, H_new)`!
              rcases hex with ⟨H_new, hH_new, hDisj_new, hStr_new⟩
              let X_new := (hXc H_new hH_new).choose
              have hX_new_spec := (hXc H_new hH_new).choose_spec
              let Xs_next : Fin (s + 1) → QuotGradedSubspace U := Fin.snoc Xs X_new
              let Hs_next : Fin (s + 1) → U.quotRing := Fin.snoc Hs H_new
              have hpiece_snoc : ∀ i : Fin e, (fun r : Fin (s + 1) => (Xs_next r).piece i) =
                  Fin.snoc (fun r : Fin s => (Xs r).piece i) (X_new.piece i) := fun i => by
                funext r; refine Fin.lastCases (by simp [Xs_next]) (fun r' => by simp [Xs_next]) r
              have hsup_eq : Ystar.sup (quotSupFamily Xs_next) = Zs.sup X_new := by
                cases Ystar; simp only [QuotGradedSubspace.sup, quotSupFamily, Zs]
                congr 1; funext i
                rw [sup_assoc, hpiece_snoc i]
                congr 1
                exact iSup_fin_snoc (fun r => (Xs r).piece i) (X_new.piece i)
              right; right
              refine ⟨Xs_next, Hs_next, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro r i hi
                refine Fin.lastCases ?_ (fun r' => ?_) r
                · simpa [Xs_next, X_new] using hX_new_spec.2.2.2.2.2 i hi
                · simpa [Xs_next] using hXs_deg r' i hi
              · rw [hsup_eq]; exact hStr_new
              · intro i
                rw [hpiece_snoc i, iSup_fin_snoc (fun r => (Xs r).piece i) (X_new.piece i)]
                rw [eq_bot_iff]
                intro x ⟨hxY, hxS⟩
                rw [SetLike.mem_coe, Submodule.mem_sup] at hxS
                rcases hxS with ⟨a, ha, b, hb, rfl⟩
                have hb_in : b ∈ Zs.piece i ⊓ X_new.piece i :=
                  ⟨Submodule.mem_sup.mpr ⟨a + b, hxY, -a, Submodule.neg_mem _ ha, by abel⟩, hb⟩
                rw [hDisj_new i, Submodule.mem_bot] at hb_in
                subst hb_in
                rw [add_zero] at hxY ⊢
                have ha_in : a ∈ Ystar.piece i ⊓ ⨆ r, (Xs r).piece i := ⟨hxY, ha⟩
                rw [hZs_disj i, Submodule.mem_bot] at ha_in
                exact ha_in
              · intro i
                intro r
                rw [disjoint_iff, eq_bot_iff]
                intro x ⟨hxr, hxrest⟩
                refine Fin.lastCases (motive := fun r =>
                  x ∈ (Xs_next r).piece i →
                  x ∈ ⨆ (j : Fin (s + 1)) (_ : j ≠ r), (Xs_next j).piece i →
                  x ∈ (⊥ : Submodule K U.quotRing)) ?_ (fun r' hx1 hx2 => ?_) r hxr hxrest
                · intro hx1 hx2
                  simp only [Xs_next, Fin.snoc_last] at hx1
                  have hx_Zs : x ∈ Zs.piece i := by
                    refine Submodule.mem_sup_right ?_
                    have hle : (⨆ (j : Fin (s + 1)) (_ : j ≠ Fin.last s), (Xs_next j).piece i) ≤
                        ⨆ r' : Fin s, (Xs r').piece i := by
                      refine iSup_le fun j => iSup_le fun hne => ?_
                      obtain ⟨r', rfl⟩ := Fin.exists_castSucc_eq.mpr hne
                      simp only [Xs_next, Fin.snoc_castSucc]
                      exact le_iSup (fun r' => (Xs r').piece i) r'
                    exact hle hx2
                  have hbot : x ∈ Zs.piece i ⊓ X_new.piece i := ⟨hx_Zs, hx1⟩
                  rwa [hDisj_new i] at hbot
                · simp only [Xs_next, Fin.snoc_castSucc] at hx1
                  have hle : (⨆ (j : Fin (s + 1)) (_ : j ≠ r'.castSucc), (Xs_next j).piece i) ≤
                      (⨆ (j' : Fin s) (_ : j' ≠ r'), (Xs j').piece i) ⊔ X_new.piece i := by
                    refine iSup_le fun j => iSup_le fun hne => ?_
                    refine Fin.lastCases ?_ (fun j' hne' => ?_) j hne
                    · intro _; simp only [Xs_next, Fin.snoc_last]; exact le_sup_right
                    · simp only [Xs_next, Fin.snoc_castSucc]
                      have hjne : j' ≠ r' := fun h => hne' (congrArg Fin.castSucc h)
                      exact le_trans (le_iSup₂ (f := fun j' (_ : j' ≠ r') => (Xs j').piece i) j' hjne) le_sup_left
                  rcases Submodule.mem_sup.mp (hle hx2) with ⟨a, ha, b, hb, hEq⟩
                  have hb_Zs : b ∈ Zs.piece i := by
                    have hbx : b = x - a := by rw [← hEq]; abel
                    rw [hbx]
                    refine Submodule.mem_sup_right (Submodule.sub_mem _ (Submodule.mem_iSup_of_mem r' hx1) ?_)
                    exact (iSup_le fun j' => iSup_le fun _ => le_iSup (fun j' => (Xs j').piece i) j') ha
                  have hb0 : b = 0 := by
                    have hbot : b ∈ Zs.piece i ⊓ X_new.piece i := ⟨hb_Zs, hb⟩
                    rwa [hDisj_new i, Submodule.mem_bot] at hbot
                  rw [hb0, add_zero] at hEq
                  have hx_bot : x ∈ (Xs r').piece i ⊓ ⨆ (j' : Fin s) (_ : j' ≠ r'), (Xs j').piece i :=
                    ⟨hx1, hEq ▸ ha⟩
                  rwa [(hXs_indep i r').eq_bot] at hx_bot
              · rw [hsup_eq]
                intro i
                have := finiteDimensional_quotGradedSubspace_piece Zs i
                have := finiteDimensional_quotGradedSubspace_piece X_new i
                have hfin := Submodule.finrank_sup_add_finrank_inf_eq (Zs.piece i) (X_new.piece i)
                rw [hDisj_new i, finrank_bot, add_zero] at hfin
                change Module.finrank K ↥(Zs.piece i ⊔ X_new.piece i) ≤
                  roundZbar B0 β U.dimSeq Yb Mb s i +
                  regC Bs1 Mb (vecAdd U.dimSeq (roundZbar B0 β U.dimSeq Yb Mb 0)) i
                rw [hfin]
                refine Nat.add_le_add (hZs_dim i) ?_
                exact le_trans (hX_new_spec.2.2.2.1 i)
                  ((regPair_spec hBs1_asc Mb).1 _ _ (vecAdd_mono (vecLe_refl _) hYstar_dim) i)
              · intro r
                refine Fin.lastCases ?_ (fun r' => ?_) r
                · simpa [Hs_next] using hH_new
                · simpa [Hs_next] using hHs_bad r'
              · intro r
                refine Fin.lastCases ?_ (fun r' => ?_) r
                · simp only [Hs_next, Xs_next, Fin.snoc_last]
                  have hsub1 : (Ystar.sup (Xt H_new)).subalgebra ≤ (Ystar.sup X_new).subalgebra :=
                    hX_new_spec.2.2.1
                  have hsub0 : (Yt.sup (Xt H_new)).subalgebra ≤ (Ystar.sup (Xt H_new)).subalgebra := by
                    rw [QuotGradedSubspace.subalgebra, Algebra.adjoin_le_iff]
                    intro y hy
                    change y ∈ (Yt.sup (Xt H_new)).toSubmodule at hy
                    rw [QuotGradedSubspace.toSubmodule, QuotGradedSubspace.sup, iSup_sup_eq] at hy
                    rw [Submodule.mem_sup] at hy
                    rcases hy with ⟨a, ha, b, hb, rfl⟩
                    have hleL : Ystar.toSubmodule ≤ (Ystar.sup (Xt H_new)).toSubmodule := by
                      simp only [QuotGradedSubspace.toSubmodule, QuotGradedSubspace.sup, iSup_sup_eq]
                      exact le_sup_left
                    have hleR : (Xt H_new).toSubmodule ≤ (Ystar.sup (Xt H_new)).toSubmodule := by
                      simp only [QuotGradedSubspace.toSubmodule, QuotGradedSubspace.sup, iSup_sup_eq]
                      exact le_sup_right
                    exact add_mem (Algebra.adjoin_mono hleL (hYstar_sub (Algebra.subset_adjoin ha)))
                      (Algebra.subset_adjoin (hleR hb))
                  exact hsub1 (hsub0 (hXt_inv H_new (hBad_sub hH_new)).2.2.1)
                · simpa [Hs_next, Xs_next] using hHs_mem r'
            · -- **Restart** at `Y^{(t+1)} := Zs`!
              push Not at hex
              have hZs_B0 : Zs.IsLiftedStrong B0 :=
                quotGradedSubspace_isLiftedStrong_mono
                  (strengthLe_ladderUp_mono hB0_asc Mb (Nat.zero_le (β - s))) hZs_str
              have hZs_deg : ∀ i : Fin e, d - 1 < i.val + 1 → Zs.piece i = ⊥ := fun i hi => by
                change Ystar.piece i ⊔ ⨆ r, (Xs r).piece i = ⊥
                rw [hYstar_deg i hi, bot_sup_eq, iSup_eq_bot]
                exact fun r => hXs_deg r i hi
              -- If `badSet Zs C = ∅`, stop in Branch A right at `Zs`!
              by_cases hBadZ : badSet Zs C = ∅
              · left
                refine ⟨Zs, hZs_B0, hZs_deg, ?_, hBadZ⟩
                intro i
                have ht_mem : t ∈ Finset.range (T + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le ht_le)
                calc Zs.dimSeq i ≤ roundZbar B0 β U.dimSeq Yb Mb s i := hZs_dim i
                  _ ≤ roundZbar B0 β U.dimSeq Yb Mb β i := roundZbar_mono B0 β U.dimSeq Yb Mb (Nat.le_of_succ_le hs) i
                  _ ≤ ZbarMax i := Finset.le_sup (f := fun t' =>
                      roundZbar B0 β U.dimSeq (roundBounds B0 κ0 β U.dimSeq t').1
                        (roundBounds B0 κ0 β U.dimSeq t').2 β i) ht_mem
              -- Otherwise `badSet Zs C ≠ ∅`: build `X^{(t+1)}_F` for every `F ∈ badSet Zs C` with strict descent!
              have hBadZ_sub : badSet Zs C ⊆ badSet Ystar C :=
                badSet_antitone hN (by omega) hde hOS24 hGOS hB
                  (quotGradedSubspace_isLiftedStrong_mono hB_B0 hYstar_B0)
                  (quotGradedSubspace_isLiftedStrong_mono hB_B0 hZs_B0)
                  (Algebra.adjoin_mono (show (Ystar.toSubmodule : Set U.quotRing) ⊆ Zs.toSubmodule from by
                    intro z hz
                    change z ∈ (Ystar.sup (quotSupFamily Xs)).toSubmodule
                    rw [QuotGradedSubspace.toSubmodule, QuotGradedSubspace.sup, iSup_sup_eq]
                    exact Submodule.mem_sup_left hz)) C
              have hZs_reg : Zs.IsLiftedStrong (regH Bs1 (regC Bs1 Mb (vecAdd U.dimSeq Zs.dimSeq))) := by
                rw [hsub_eq] at hZs_str
                exact isLiftedStrong_regH_of_ladderStep Mb hZs_str
              have hXnext : ∀ F ∈ badSet Zs C,
                  ∃ X' : QuotGradedSubspace U,
                    (∀ i : Fin e, d - 1 < i.val + 1 → X'.piece i = ⊥) ∧
                    vecLe X'.dimSeq (roundBounds B0 κ0 β U.dimSeq (t + 1)).2 ∧
                    F ∈ (Zs.sup X').subalgebra ∧
                    revLexLt (truncVec hde X'.dimSeq) ω := by
                intro F hFZ
                have hFY := hBadZ_sub hFZ
                let Xc := (hXc F hFY).choose
                have hXc_spec := (hXc F hFY).choose_spec
                have hYstar_le_Zs : vecLe Ystar.dimSeq Zs.dimSeq := fun i => by
                  have := finiteDimensional_quotGradedSubspace_piece Zs i
                  exact Submodule.finrank_mono le_sup_left
                have hXc_dim' : vecLe Xc.dimSeq (regC Bs1 Mb (vecAdd U.dimSeq Zs.dimSeq)) :=
                  vecLe_trans hXc_spec.2.2.2.1
                    ((regPair_spec hBs1_asc Mb).1 _ _ (vecAdd_mono (vecLe_refl _) hYstar_le_Zs))
                rcases (regPair_spec hBs1_asc (regC Bs1 Mb (vecAdd U.dimSeq Zs.dimSeq))).2.2.2.2
                    K N hN U Zs Xc hZs_reg hXc_dim' with
                  ⟨X', _, _, hX'_sub, hX'_dim, hX'_lex, hX'_deg⟩
                have hX'_lt : revLexLt X'.dimSeq Xc.dimSeq := by
                  rcases hX'_lex with hlt | ⟨_, hdisj, hstr⟩
                  · exact hlt
                  · exact absurd ⟨hdisj, hstr⟩ (hex F hFY)
                have hX'_deg' : ∀ i : Fin e, d - 1 < i.val + 1 → X'.piece i = ⊥ :=
                  hX'_deg (d - 1) hXc_spec.2.2.2.2.2
                have hXt_deg' := (hXt_inv F (hBad_sub hFY)).1
                have hX'_trunc_lt : revLexLt (truncVec hde X'.dimSeq) ω := by
                  have h1 : revLexLt (truncVec hde X'.dimSeq) (truncVec hde Xc.dimSeq) :=
                    revLexLt_trunc_of_deg_le hde
                      (fun i hi => by change Module.finrank K ↥(X'.piece i) = 0; rw [hX'_deg' i hi, finrank_bot])
                      (fun i hi => by change Module.finrank K ↥(Xc.piece i) = 0; rw [hXc_spec.2.2.2.2.2 i hi, finrank_bot])
                      hX'_lt
                  have h2 : revLexLe (truncVec hde Xc.dimSeq) (truncVec hde (Xt F).dimSeq) := by
                    rcases hXc_spec.2.2.2.2.1 with hlt | heq
                    · exact Or.inl (revLexLt_trunc_of_deg_le hde
                        (fun i hi => by change Module.finrank K ↥(Xc.piece i) = 0; rw [hXc_spec.2.2.2.2.2 i hi, finrank_bot])
                        (fun i hi => by change Module.finrank K ↥((Xt F).piece i) = 0; rw [hXt_deg' i hi, finrank_bot])
                        hlt)
                    · exact Or.inr (congrArg (fun V => truncVec hde V.dimSeq) heq)
                  exact revLexLt_of_revLexLt_of_revLexLe
                    (revLexLt_of_revLexLt_of_revLexLe h1 h2) (hXt_inv F (hBad_sub hFY)).2.2.2
                have hX'_dim_next : vecLe X'.dimSeq (roundBounds B0 κ0 β U.dimSeq (t + 1)).2 := by
                  intro i
                  have hZs_le_Zbar : vecLe (vecAdd U.dimSeq Zs.dimSeq)
                      (vecAdd U.dimSeq (roundZbar B0 β U.dimSeq Yb Mb s)) :=
                    vecAdd_mono (vecLe_refl _) hZs_dim
                  have hC_le : vecLe (regC Bs1 Mb (vecAdd U.dimSeq Zs.dimSeq))
                      (regC Bs1 Mb (vecAdd U.dimSeq (roundZbar B0 β U.dimSeq Yb Mb s))) :=
                    (regPair_spec hBs1_asc Mb).1 _ _ hZs_le_Zbar
                  have h1 : X'.dimSeq i ≤ regC Bs1 (regC Bs1 Mb (vecAdd U.dimSeq Zs.dimSeq))
                      (vecAdd U.dimSeq Zs.dimSeq) i := hX'_dim i
                  have h2 : regC Bs1 (regC Bs1 Mb (vecAdd U.dimSeq Zs.dimSeq)) (vecAdd U.dimSeq Zs.dimSeq) i ≤
                      regC Bs1 (regC Bs1 Mb (vecAdd U.dimSeq (roundZbar B0 β U.dimSeq Yb Mb s)))
                        (vecAdd U.dimSeq (roundZbar B0 β U.dimSeq Yb Mb s)) i :=
                    le_trans ((regPair_mono hBs1_asc hBs1_asc (strengthLe_refl Bs1) hC_le).1 _ i)
                      ((regPair_spec hBs1_asc _).1 _ _ hZs_le_Zbar i)
                  exact le_trans (le_trans h1 h2)
                    (Finset.le_sup (f := fun s' =>
                      let Zs' := roundZbar B0 β U.dimSeq Yb Mb s'
                      let Bs1' := ladderUp B0 Mb (β - (s' + 1))
                      regC Bs1' (regC Bs1' Mb (vecAdd U.dimSeq Zs')) (vecAdd U.dimSeq Zs') i)
                      (Finset.mem_range.mpr (by omega)))
                have hF_in_next : F ∈ (Zs.sup X').subalgebra := by
                  have hF0 := (hXt_inv F (hBad_sub hFY)).2.2.1
                  have hsub0 : (Yt.sup (Xt F)).subalgebra ≤ (Ystar.sup (Xt F)).subalgebra := by
                    rw [QuotGradedSubspace.subalgebra, Algebra.adjoin_le_iff]
                    intro y hy
                    change y ∈ (Yt.sup (Xt F)).toSubmodule at hy
                    rw [QuotGradedSubspace.toSubmodule, QuotGradedSubspace.sup, iSup_sup_eq] at hy
                    rw [Submodule.mem_sup] at hy
                    rcases hy with ⟨a, ha, b, hb, rfl⟩
                    have hleL : Ystar.toSubmodule ≤ (Ystar.sup (Xt F)).toSubmodule := by
                      simp only [QuotGradedSubspace.toSubmodule, QuotGradedSubspace.sup, iSup_sup_eq]; exact le_sup_left
                    have hleR : (Xt F).toSubmodule ≤ (Ystar.sup (Xt F)).toSubmodule := by
                      simp only [QuotGradedSubspace.toSubmodule, QuotGradedSubspace.sup, iSup_sup_eq]; exact le_sup_right
                    exact add_mem (Algebra.adjoin_mono hleL (hYstar_sub (Algebra.subset_adjoin ha)))
                      (Algebra.subset_adjoin (hleR hb))
                  have hsub1 : (Ystar.sup Xc).subalgebra ≤ (Zs.sup Xc).subalgebra :=
                    Algebra.adjoin_mono fun z hz => by
                      change z ∈ (Ystar.sup Xc).toSubmodule at hz
                      rw [QuotGradedSubspace.toSubmodule, QuotGradedSubspace.sup, iSup_sup_eq] at hz
                      change z ∈ (Zs.sup Xc).toSubmodule
                      rw [QuotGradedSubspace.toSubmodule, QuotGradedSubspace.sup, iSup_sup_eq]
                      rw [Submodule.mem_sup] at hz ⊢
                      rcases hz with ⟨a, ha, b, hb, rfl⟩
                      refine ⟨a, ?_, b, hb, rfl⟩
                      change a ∈ (Ystar.sup (quotSupFamily Xs)).toSubmodule
                      rw [QuotGradedSubspace.toSubmodule, QuotGradedSubspace.sup, iSup_sup_eq]
                      exact Submodule.mem_sup_left ha
                  exact hX'_sub (hsub1 (hXc_spec.2.2.1 (hsub0 hF0)))
                exact ⟨X', hX'_deg', hX'_dim_next, hF_in_next, hX'_trunc_lt⟩
              let Xt1 : U.quotRing → QuotGradedSubspace U := fun F =>
                if hF : F ∈ badSet Zs C then (hXnext F hF).choose else QuotGradedSubspace.bot U
              -- Pick `ω'` as the `revLexLt`-max of `{ trunc (Xt1 F).dimSeq | F ∈ badSet Zs C }`.
              let box1 : Finset (Fin (d - 1) → ℕ) :=
                Fintype.piFinset fun j => Finset.range (M_bound (t + 1) j + 1)
              let S_ω : Finset (Fin (d - 1) → ℕ) :=
                box1.filter fun ν => ∃ F ∈ badSet Zs C, truncVec hde (Xt1 F).dimSeq = ν
              have hS_ne : S_ω.Nonempty := by
                rcases Set.nonempty_iff_ne_empty.mpr hBadZ with ⟨F0, hF0⟩
                refine ⟨truncVec hde (Xt1 F0).dimSeq, Finset.mem_filter.mpr ⟨?_, ⟨F0, hF0, rfl⟩⟩⟩
                refine Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr ?_
                have hspec := (hXnext F0 hF0).choose_spec
                have : (Xt1 F0).dimSeq ⟨j.val, by omega⟩ ≤ (roundBounds B0 κ0 β U.dimSeq (t + 1)).2 ⟨j.val, by omega⟩ := by
                  simpa [Xt1, hF0] using hspec.2.1 ⟨j.val, by omega⟩
                exact Nat.lt_succ_of_le this
              rcases exists_max_revLexLt S_ω hS_ne with ⟨ω', hω'_mem, hω'_max⟩
              rcases (Finset.mem_filter.mp hω'_mem).2 with ⟨F_max, hF_max, hω'_eq⟩
              have hω'_lt : revLexLt ω' ω := by
                rw [← hω'_eq]
                simpa [Xt1, hF_max] using (hXnext F_max hF_max).choose_spec.2.2.2
              have hω'_bound : vecLe ω' (M_bound (t + 1)) := fun j => by
                have := Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hω'_mem).1 j)
                omega
              have hZs_dim_next : vecLe Zs.dimSeq (roundBounds B0 κ0 β U.dimSeq (t + 1)).1 :=
                vecLe_trans hZs_dim (roundZbar_mono B0 β U.dimSeq Yb Mb (by omega))
              -- Recurse via `ih ω' hω'_lt`!
              rcases ih ω' hω'_lt (t + 1) Zs Xt1
                  (le_trans (maxEnd_step M_bound hω'_lt hω'_bound) hmaxEnd)
                  hZs_B0 hZs_deg hZs_dim_next (fun F hF => by
                    have hspec := (hXnext F hF).choose_spec
                    refine ⟨by simpa [Xt1, hF] using hspec.1,
                            by simpa [Xt1, hF] using hspec.2.1,
                            by simpa [Xt1, hF] using hspec.2.2.1,
                            hω'_max _ (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j =>
                              Finset.mem_range.mpr (Nat.lt_succ_of_le
                                (by simpa [Xt1, hF, truncVec, M_bound] using hspec.2.1 ⟨j.val, by omega⟩)),
                              ⟨F, hF, rfl⟩⟩)⟩) with hBrA | hFroz
              · exact Or.inl hBrA
              · exact Or.inr (Or.inl hFroz)
      -- Apply `hStep2 β le_rfl`!
      rcases hStep2 β le_rfl with hBrA | hFroz | ⟨X, H, hX_deg, hZ_str, hDisj, hX_indep, hZ_dim, hH_bad, hH_mem⟩
      · exact Or.inl hBrA
      · exact Or.inr hFroz
      · right
        have ht_mem : t ∈ Finset.range (T + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le ht_le)
        have hZ_B0 : (Ystar.sup (quotSupFamily X)).IsLiftedStrong B0 := by
          simpa [Nat.sub_self, ladderUp] using hZ_str
        refine ⟨⟨Ystar, hYstar_B0, hYstar_deg, ?_, X, hX_deg, hZ_B0, hDisj, hX_indep, ?_, H,
          hH_bad, hH_mem, ?_⟩⟩
        · intro i
          exact le_trans (hYstar_dim i) (Finset.le_sup (f := fun t' =>
            roundZbar B0 β U.dimSeq (roundBounds B0 κ0 β U.dimSeq t').1
              (roundBounds B0 κ0 β U.dimSeq t').2 0 i) ht_mem)
        · intro i
          exact le_trans (hZ_dim i) (Finset.le_sup (f := fun t' =>
            roundZbar B0 β U.dimSeq (roundBounds B0 κ0 β U.dimSeq t').1
              (roundBounds B0 κ0 β U.dimSeq t').2 β i) ht_mem)
        · exact pairwise_non_associate_disjoint_blocks hN (by omega) hde hB Ystar X
            (quotGradedSubspace_isLiftedStrong_mono hB_le_B0 hZ_B0) hDisj hX_indep H
            (fun s => (hH_bad s).2.1) (fun s => (hH_bad s).2.2.1) hH_mem
  -- Kick off `hMain` at `t = 0`, `Yt = bot U`, `ω = M_bound 0`!
  let ω0 : Fin (d - 1) → ℕ := M_bound 0
  have hω0_le : maxEnd M_bound ω0 0 ≤ T := by
    refine Finset.le_sup (f := fun ω => maxEnd M_bound ω 0) ?_
    exact Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr (Nat.lt_succ_self _)
  let Xt0 : U.quotRing → QuotGradedSubspace U := fun F =>
    if hF : F ∈ C.irredSet ∧ IsQuotForm U d F then
      (exists_collapse_subspace hd hde hF.2 (hCol F hF.1 hF.2)).choose
    else QuotGradedSubspace.bot U
  refine hMain ω0 0 (QuotGradedSubspace.bot U) Xt0 hω0_le (bot_isLiftedStrong hU_B0)
    (fun _ _ => rfl) (fun i => by change Module.finrank K ↥(⊥ : Submodule K U.quotRing) ≤ 0; rw [finrank_bot])
    (fun F hF => ?_)
  have hF' : F ∈ C.irredSet ∧ IsQuotForm U d F := ⟨hF.1, hF.2.1⟩
  have hspec := (exists_collapse_subspace hd hde hF.2.1 (hCol F hF.1 hF.2.1)).choose_spec
  refine ⟨by simpa [Xt0, hF'] using hspec.1, by simpa [Xt0, hF', roundBounds, κ0] using hspec.2.1, ?_, ?_⟩
  · have hbot_sup : (QuotGradedSubspace.bot U).sup (Xt0 F) = Xt0 F := by
      cases Xt0 F; simp only [QuotGradedSubspace.sup, QuotGradedSubspace.bot]
      congr 1; funext i; exact bot_sup_eq _
    rw [hbot_sup]
    simpa [Xt0, hF'] using hspec.2.2
  · refine revLexLe_of_vecLe fun j => ?_
    simpa [Xt0, hF', truncVec, ω0, M_bound, roundBounds] using hspec.2.1 ⟨j.val, by omega⟩

end FrozenOutput

/-! ## 3. Lifted-Strength Transfer Across `ψ_{Y*, θ}` (`Lemma 6.2`) -/

section LiftedStrengthTransfer

/-- Specialization homomorphism `S[z₁] →ₐ[K] S` sending `X (Fin.castSucc i) ↦ X i` and
`X (Fin.last N) ↦ 0`. -/
private noncomputable def evalZeroHom (K : Type) [Field K] (N : ℕ) :
    MvPolynomial (Fin (N + 1)) K →ₐ[K] MvPolynomial (Fin N) K :=
  MvPolynomial.aeval (Fin.snoc (fun i : Fin N => MvPolynomial.X i) (0 : MvPolynomial (Fin N) K))

private lemma evalZeroHom_rename {K : Type} [Field K] {N : ℕ} (p : MvPolynomial (Fin N) K) :
    evalZeroHom K N (MvPolynomial.rename Fin.castSucc p) = p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [evalZeroHom]
  | add a b ha hb => simp [ha, hb]
  | mul_X a i ha =>
    rw [map_mul, map_mul, ha, MvPolynomial.rename_X]
    simp [evalZeroHom]

private lemma evalZeroHom_last {K : Type} [Field K] {N : ℕ} :
    evalZeroHom K N (MvPolynomial.X (Fin.last N)) = 0 := by
  simp [evalZeroHom]

private lemma evalZeroHom_isHomogeneous {K : Type} [Field K] {N d : ℕ}
    {F : MvPolynomial (Fin (N + 1)) K} (hF : F.IsHomogeneous d) :
    (evalZeroHom K N F).IsHomogeneous d := by
  rw [MvPolynomial.as_sum F, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hdeg : ∑ i : Fin (N + 1), m i = d := by
    have h1 := hF (MvPolynomial.mem_support_iff.mp hm)
    rwa [finsupp_weight_one_eq_sum] at h1
  rw [evalZeroHom, MvPolynomial.aeval_monomial]
  by_cases hlast : m (Fin.last N) = 0
  · let snocX : Fin (N + 1) → MvPolynomial (Fin N) K :=
      Fin.snoc (fun j : Fin N => MvPolynomial.X j) 0
    have hprod : (m.prod fun i k => (snocX i) ^ k) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j : Fin N => m j.castSucc) (1 : K) := by
      rw [Finsupp.prod, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
      have h1 : ∏ i ∈ m.support, (snocX i) ^ (m i) = ∏ i : Fin (N + 1), (snocX i) ^ (m i) := by
        refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
        have hm0 : m i = 0 := by simpa using hi
        rw [hm0, pow_zero]
      have h2 : ∏ j ∈ (Finsupp.equivFunOnFinite.symm fun j : Fin N => m j.castSucc).support,
          (MvPolynomial.X j : MvPolynomial (Fin N) K) ^ (m j.castSucc) =
          ∏ j : Fin N, (MvPolynomial.X j : MvPolynomial (Fin N) K) ^ (m j.castSucc) := by
        refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
        have hm0 : m j.castSucc = 0 := by simpa using hj
        rw [hm0, pow_zero]
      rw [h1, Fin.prod_univ_castSucc, hlast, pow_zero, mul_one]
      simpa [snocX] using h2.symm
    rw [hprod]
    have hdeg' : (Finsupp.equivFunOnFinite.symm fun j : Fin N => m j.castSucc).degree = d := by
      rw [finsupp_degree_eq_sum]
      have := Fin.sum_univ_castSucc (fun i : Fin (N + 1) => m i)
      rw [hlast, add_zero] at this
      simpa [← this] using hdeg
    have h1 : (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j : Fin N => m j.castSucc) (1 : K)).IsHomogeneous d :=
      MvPolynomial.isHomogeneous_monomial (1 : K) hdeg'
    have hC := MvPolynomial.isHomogeneous_C (Fin N) (F.coeff m)
    simpa [Algebra.algebraMap_eq_smul_one, MvPolynomial.C_eq_smul_one] using hC.mul h1
  · have hmem : Fin.last N ∈ m.support := Finsupp.mem_support_iff.mpr hlast
    rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hmem, Fin.snoc_last,
      zero_pow hlast, zero_mul, mul_zero]
    exact MvPolynomial.isHomogeneous_zero _ _ _

/-- Quotient map `R'_θ →ₐ[K] R / (Y*)` induced by `z₁ ↦ 0`. -/
private noncomputable def quotModZ1 {K : Type} [Field K] {N e mY : ℕ}
    (U : GradedSubspace K N e) {Ystar : QuotGradedSubspace U} (bY : BasisLift Ystar mY)
    (θ : Fin mY → K) :
    (gradedQuotSpace U bY θ).quotRing →ₐ[K] (U.quotRing ⧸ Ystar.ideal) :=
  Ideal.Quotient.liftₐ (gradedQuotSpace U bY θ).ideal
    ((Ideal.Quotient.mkₐ K Ystar.ideal).comp (U.quotMap.comp (evalZeroHom K N)))
    (by
      intro a ha
      change Ideal.Quotient.mk Ystar.ideal (U.quotMap (evalZeroHom K N a)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      rw [GradedSubspace.ideal] at ha
      refine Submodule.span_induction (p := fun p _ => U.quotMap (evalZeroHom K N p) ∈ Ystar.ideal)
        ?_ (by simp)
        (fun x y _ _ hx hy => by rw [map_add, map_add]; exact Ideal.add_mem _ hx hy)
        (fun x y _ hy => by rw [smul_eq_mul, map_mul, map_mul]; exact Ideal.mul_mem_left _ _ hy) ha
      intro x hx
      rw [GradedSubspace.toSubmodule] at hx
      refine Submodule.iSup_induction (motive := fun y => U.quotMap (evalZeroHom K N y) ∈ Ystar.ideal)
        (p := (gradedQuotSpace U bY θ).piece) hx ?_ (by simp)
        (fun a b ha hb => by rw [map_add, map_add]; exact Ideal.add_mem _ ha hb)
      intro i y hy
      rw [gradedQuotSpace, Submodule.mem_sup] at hy
      rcases hy with ⟨yU, hyU, yB, hyB, rfl⟩
      rw [map_add, map_add]
      refine Ideal.add_mem _ ?_ ?_
      · rcases hyU with ⟨u, hu, rfl⟩
        change U.quotMap (evalZeroHom K N (MvPolynomial.rename Fin.castSucc u)) ∈ Ystar.ideal
        rw [evalZeroHom_rename]
        have hu0 : U.quotMap u = 0 := by
          rw [GradedSubspace.quotMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span (Submodule.mem_iSup_of_mem i hu)
        rw [hu0]; exact Ideal.zero_mem _
      · refine Submodule.span_induction (p := fun z _ => U.quotMap (evalZeroHom K N z) ∈ Ystar.ideal)
          ?_ (by simp)
          (fun a b _ _ ha hb => by rw [map_add, map_add]; exact Ideal.add_mem _ ha hb)
          (fun c a _ ha => by rw [map_smul, map_smul]; exact (Ystar.ideal.restrictScalars K).smul_mem c ha) hyB
        rintro _ ⟨j, hj, rfl⟩
        rw [map_sub, evalZeroHom_rename, map_mul, map_pow, evalZeroHom_last,
          zero_pow (Nat.succ_ne_zero _), mul_zero, sub_zero]
        exact Ideal.subset_span (Submodule.mem_iSup_of_mem (bY.deg j) (bY.mem_piece j)))

private lemma quotModZ1_z1 {K : Type} [Field K] {N e mY : ℕ}
    (U : GradedSubspace K N e) {Ystar : QuotGradedSubspace U} (bY : BasisLift Ystar mY)
    (θ : Fin mY → K) :
    quotModZ1 U bY θ (gradedQuotVar U bY θ) = 0 := by
  change Ideal.Quotient.mk Ystar.ideal (U.quotMap (evalZeroHom K N (MvPolynomial.X (Fin.last N)))) = 0
  rw [evalZeroHom_last, map_zero, map_zero]

private lemma quotModZ1_gradedQuotMap {K : Type} [Field K] {N e mY : ℕ}
    (U : GradedSubspace K N e) {Ystar : QuotGradedSubspace U} (bY : BasisLift Ystar mY)
    (θ : Fin mY → K) (r : U.quotRing) :
    quotModZ1 U bY θ (gradedQuotMap U bY θ r) = Ideal.Quotient.mk Ystar.ideal r := by
  rcases Ideal.Quotient.mk_surjective r with ⟨p, rfl⟩
  change Ideal.Quotient.mk Ystar.ideal (U.quotMap (evalZeroHom K N (MvPolynomial.rename Fin.castSucc p))) =
    Ideal.Quotient.mk Ystar.ideal (U.quotMap p)
  rw [evalZeroHom_rename]

/-- The 1-dimensional degree-1 graded subspace `K·z₁ ⊆ R'_θ`. -/
noncomputable def z1Subspace {K : Type} [Field K] {N e mY : ℕ}
    (U : GradedSubspace K N e) {Ystar : QuotGradedSubspace U} (bY : BasisLift Ystar mY)
    (θ : Fin mY → K) : QuotGradedSubspace (gradedQuotSpace U bY θ) where
  piece i := if i.val = 0 then Submodule.span K ({gradedQuotVar U bY θ} : Set _) else ⊥
  isQuotForm i r hr := by
    split_ifs at hr with hi
    · rw [Submodule.mem_span_singleton] at hr
      rcases hr with ⟨c, rfl⟩
      refine ⟨MvPolynomial.C c * MvPolynomial.X (Fin.last N), ?_, ?_⟩
      · have hC := MvPolynomial.isHomogeneous_C (Fin (N + 1)) c
        have hX := MvPolynomial.isHomogeneous_X K (Fin.last N)
        simpa [hi] using hC.mul hX
      · rw [← MvPolynomial.smul_eq_C_mul, map_smul]; rfl
    · rw [Submodule.mem_bot] at hr
      subst hr
      exact ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, map_zero _⟩

/-- Pushforward of a `QuotGradedSubspace U` along `gradedQuotMap U bY θ`. -/
noncomputable def mapQuotSubspace {K : Type} [Field K] {N e mY : ℕ}
    (U : GradedSubspace K N e) {Ystar : QuotGradedSubspace U} (bY : BasisLift Ystar mY)
    (θ : Fin mY → K) (X : QuotGradedSubspace U) : QuotGradedSubspace (gradedQuotSpace U bY θ) where
  piece i := (X.piece i).map (gradedQuotMap U bY θ).toLinearMap
  isQuotForm i r hr := by
    rcases hr with ⟨x, hx, rfl⟩
    rcases X.isQuotForm i x hx with ⟨F, hF, rfl⟩
    exact ⟨MvPolynomial.rename Fin.castSucc F, MvPolynomial.IsHomogeneous.rename_isHomogeneous hF, rfl⟩

/-- Build a `GradedSubspace` lift `L` of `V` directly from a `BasisLift V m`, with matching
piece images, piece dimensions, and injectivity of `U.quotMap` on `L.toSubmodule`. -/
private lemma gradedSubspace_of_basisLift {K : Type} [Field K] {N e m : ℕ}
    {U : GradedSubspace K N e} {V : QuotGradedSubspace U} (b : BasisLift V m) :
    let L : GradedSubspace K N e :=
      { piece := fun i => Submodule.span K { F | ∃ j : Fin m, b.deg j = i ∧ F = b.poly j }
        isHomogeneous := fun i F hF => by
          have hle : Submodule.span K { G | ∃ j : Fin m, b.deg j = i ∧ G = b.poly j } ≤
              MvPolynomial.homogeneousSubmodule (Fin N) K (i.val + 1) := by
            refine Submodule.span_le.mpr ?_
            rintro _ ⟨j, hj, rfl⟩
            exact hj ▸ b.isHomogeneous j
          exact hle hF }
    (∀ i, Submodule.map U.quotMap.toLinearMap (L.piece i) = V.piece i) ∧
    (∀ i, Module.finrank K (L.piece i) = Module.finrank K (V.piece i)) ∧
    (∀ x ∈ L.toSubmodule, U.quotMap x = 0 → x = 0) := by
  classical
  dsimp only
  let L : GradedSubspace K N e :=
    { piece := fun i => Submodule.span K { F | ∃ j : Fin m, b.deg j = i ∧ F = b.poly j }
      isHomogeneous := fun i F hF => by
        have hle : Submodule.span K { G | ∃ j : Fin m, b.deg j = i ∧ G = b.poly j } ≤
            MvPolynomial.homogeneousSubmodule (Fin N) K (i.val + 1) := by
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨j, hj, rfl⟩
          exact hj ▸ b.isHomogeneous j
        exact hle hF }
  have hL_span : Submodule.span K (Set.range b.poly) = L.toSubmodule := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      exact Submodule.mem_iSup_of_mem (b.deg j) (Submodule.subset_span ⟨j, rfl, rfl⟩)
    · refine iSup_le fun i => Submodule.span_le.mpr ?_
      rintro _ ⟨j, _, rfl⟩
      exact Submodule.subset_span ⟨j, rfl⟩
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
    · intro r hr
      have hr_mem : r ∈ Submodule.span K (Set.range fun j : Fin m => U.quotMap (b.poly j)) := by
        rw [b.span_eq]
        exact Submodule.mem_iSup_of_mem i hr
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hr_mem
      rcases hr_mem with ⟨c, hc⟩
      have hr_hom : quotHomogComp U (i.val + 1) r = r :=
        (isQuotForm_iff_quotHomogComp U (i.val + 1) r).mp (V.isQuotForm i r hr)
      have hproj := congrArg (quotHomogComp U (i.val + 1)) hc
      rw [hr_hom, Finsupp.sum, map_sum] at hproj
      have hterm : ∀ j : Fin m,
          quotHomogComp U (i.val + 1) (c j • U.quotMap (b.poly j)) =
          if b.deg j = i then c j • U.quotMap (b.poly j) else 0 := by
        intro j
        rw [map_smul, quotHomogComp_quotMap,
          MvPolynomial.homogeneousComponent_of_mem (b.isHomogeneous j)]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; exact h2 (Fin.ext (by omega))
        · exfalso; exact h1 (by rw [h2])
        · simp
      let p : MvPolynomial (Fin N) K :=
        ∑ j ∈ c.support, if b.deg j = i then c j • b.poly j else 0
      refine ⟨p, ?_, ?_⟩
      · refine Submodule.sum_mem _ fun j _ => ?_
        split_ifs with hj
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
        · exact Submodule.zero_mem _
      · rw [← hproj]
        simp only [p, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hterm j]
        split_ifs with hj
        · exact map_smul U.quotMap (c j) (b.poly j)
        · exact map_zero U.quotMap
  have hL_dim : ∀ i, Module.finrank K (L.piece i) = Module.finrank K (V.piece i) := by
    intro i
    have := finiteDimensional_gradedSubspace_piece L i
    have := finiteDimensional_quotGradedSubspace_piece V i
    let f : L.piece i →ₗ[K] U.quotRing := U.quotMap.toLinearMap.comp (L.piece i).subtype
    have hrange : LinearMap.range f = V.piece i := by
      rw [← hL_map i]
      ext x
      simp [f]
    have hker : LinearMap.ker f = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot]
      exact Subtype.ext (hL_inj x.val (Submodule.mem_iSup_of_mem i x.property) hx)
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, hker, finrank_bot, add_zero] at hrn
    exact hrn.symm
  exact ⟨hL_map, hL_dim, hL_inj⟩

/-- Helper 1 for Lemma 6.2: From a frozen outcome `(Y*, X_1..X_β, H_1..H_β)`, `M = ⨁ X_s` meets
`Y*.ideal` trivially, and `H_{s₁} - c • H_{s₂} ∉ Y*.ideal` for `s₁ ≠ s₂` and any `c : K`. -/
private lemma frozen_ideal_disjoint_and_anchor_diff {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e k d β mY : ℕ} (hN : 1 ≤ N) (hd : 2 ≤ d) (hde : d ≤ e)
    {B0 : StrengthFn e} (hB0_AH : IsAHSufficient e B0)
    {U : GradedSubspace K N e} {C : QuotCircuit U k d} {YbarMax ZbarMax : Fin e → ℕ}
    (froz : FrozenOutcome C β B0 YbarMax ZbarMax)
    (bY : BasisLift froz.Ystar mY) :
    (∀ x ∈ (quotSupFamily froz.X).toSubmodule, x ∈ froz.Ystar.ideal → x = 0) ∧
    (∀ s₁ s₂ : Fin β, s₁ ≠ s₂ → ∀ c : K, froz.H s₁ - c • froz.H s₂ ∉ froz.Ystar.ideal) := by
  classical
  let M := quotSupFamily froz.X
  let Z := froz.Ystar.sup M
  have hexX : ∀ s : Fin β, ∃ (ms : ℕ) (bs : BasisLift (froz.X s) ms), ms = vecNorm (froz.X s).dimSeq :=
    fun s => exists_basisLift U (froz.X s)
  let ms : Fin β → ℕ := fun s => (hexX s).choose
  let bs : (s : Fin β) → BasisLift (froz.X s) (ms s) := fun s => (hexX s).choose_spec.choose
  let ι := Fin mY ⊕ Σ s : Fin β, Fin (ms s)
  let eqv : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let polyFn : ι → MvPolynomial (Fin N) K := Sum.elim bY.poly (fun p => (bs p.1).poly p.2)
  let degFn : ι → Fin e := Sum.elim bY.deg (fun p => (bs p.1).deg p.2)
  have hLI_ι : LinearIndependent K (fun x : ι => U.quotMap (polyFn x)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hdeg_zero : ∀ i : Fin e,
        (∑ j : Fin mY, if bY.deg j = i then c (Sum.inl j) • U.quotMap (bY.poly j) else 0) +
        (∑ s : Fin β, ∑ j : Fin (ms s),
          if (bs s).deg j = i then c (Sum.inr ⟨s, j⟩) • U.quotMap ((bs s).poly j) else 0) = 0 := by
      intro i
      have hproj := congrArg (quotHomogComp U (i.val + 1)) hc
      rw [map_zero, map_sum, Fintype.sum_sum_type, Fintype.sum_sigma] at hproj
      have hterm_Y : ∀ j : Fin mY,
          quotHomogComp U (i.val + 1) (c (Sum.inl j) • U.quotMap (bY.poly j)) =
          if bY.deg j = i then c (Sum.inl j) • U.quotMap (bY.poly j) else 0 := by
        intro j
        rw [map_smul, quotHomogComp_quotMap,
          MvPolynomial.homogeneousComponent_of_mem (bY.isHomogeneous j)]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; exact h2 (Fin.ext (by omega))
        · exfalso; exact h1 (by rw [h2])
        · simp
      have hterm_X : ∀ (s : Fin β) (j : Fin (ms s)),
          quotHomogComp U (i.val + 1) (c (Sum.inr ⟨s, j⟩) • U.quotMap ((bs s).poly j)) =
          if (bs s).deg j = i then c (Sum.inr ⟨s, j⟩) • U.quotMap ((bs s).poly j) else 0 := by
        intro s j
        rw [map_smul, quotHomogComp_quotMap,
          MvPolynomial.homogeneousComponent_of_mem ((bs s).isHomogeneous j)]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; exact h2 (Fin.ext (by omega))
        · exfalso; exact h1 (by rw [h2])
        · simp
      simpa [polyFn, hterm_Y, hterm_X, map_sum] using hproj
    have hY_zero : ∀ i : Fin e,
        (∑ j : Fin mY, if bY.deg j = i then c (Sum.inl j) • U.quotMap (bY.poly j) else 0) = 0 := by
      intro i
      set y_i := ∑ j : Fin mY, if bY.deg j = i then c (Sum.inl j) • U.quotMap (bY.poly j) else 0
      set x_i := ∑ s : Fin β, ∑ j : Fin (ms s),
        if (bs s).deg j = i then c (Sum.inr ⟨s, j⟩) • U.quotMap ((bs s).poly j) else 0
      have hy_mem : y_i ∈ froz.Ystar.piece i := Submodule.sum_mem _ fun j _ => by
        split_ifs with hj
        · exact Submodule.smul_mem _ _ (hj ▸ bY.mem_piece j)
        · exact Submodule.zero_mem _
      have hx_mem : x_i ∈ ⨆ s : Fin β, (froz.X s).piece i := Submodule.sum_mem _ fun s _ =>
        Submodule.mem_iSup_of_mem s (Submodule.sum_mem _ fun j _ => by
          split_ifs with hj
          · exact Submodule.smul_mem _ _ (hj ▸ (bs s).mem_piece j)
          · exact Submodule.zero_mem _)
      have hneg : y_i = -x_i := eq_neg_of_add_eq_zero_left (hdeg_zero i)
      have hy_in_inf : y_i ∈ froz.Ystar.piece i ⊓ ⨆ s : Fin β, (froz.X s).piece i :=
        ⟨hy_mem, hneg ▸ Submodule.neg_mem _ hx_mem⟩
      rw [froz.hDisj i, Submodule.mem_bot] at hy_in_inf
      exact hy_in_inf
    have hX_zero : ∀ (i : Fin e) (s : Fin β),
        (∑ j : Fin (ms s), if (bs s).deg j = i then c (Sum.inr ⟨s, j⟩) • U.quotMap ((bs s).poly j) else 0) = 0 := by
      intro i s
      have hsum_X : ∑ s' : Fin β, ∑ j : Fin (ms s'),
          (if (bs s').deg j = i then c (Sum.inr ⟨s', j⟩) • U.quotMap ((bs s').poly j) else 0) = 0 := by
        have := hdeg_zero i
        rw [hY_zero i, zero_add] at this
        exact this
      have hmem_s : ∀ s' : Fin β,
          (∑ j : Fin (ms s'), if (bs s').deg j = i then c (Sum.inr ⟨s', j⟩) • U.quotMap ((bs s').poly j) else 0) ∈
          (froz.X s').piece i := fun s' => Submodule.sum_mem _ fun j _ => by
        split_ifs with hj
        · exact Submodule.smul_mem _ _ (hj ▸ (bs s').mem_piece j)
        · exact Submodule.zero_mem _
      exact iSupIndep_finset_sum_eq_zero (froz.hX_indep i) Finset.univ
        (fun s' => ∑ j : Fin (ms s'), if (bs s').deg j = i then c (Sum.inr ⟨s', j⟩) • U.quotMap ((bs s').poly j) else 0)
        (fun s' _ => hmem_s s') hsum_X s (Finset.mem_univ s)
    intro x
    cases x with
    | inl j =>
      have hsum : ∑ j' : Fin mY, c (Sum.inl j') • U.quotMap (bY.poly j') = 0 := by
        have hsum_i := Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin e))) (fun i _ => hY_zero i)
        rw [Finset.sum_comm] at hsum_i
        simpa [Finset.sum_ite_eq'] using hsum_i
      exact Fintype.linearIndependent_iff.mp bY.linIndep (fun j' => c (Sum.inl j')) hsum j
    | inr p =>
      rcases p with ⟨s, j⟩
      have hsum : ∑ j' : Fin (ms s), c (Sum.inr ⟨s, j'⟩) • U.quotMap ((bs s).poly j') = 0 := by
        have hsum_i := Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin e))) (fun i _ => hX_zero i s)
        rw [Finset.sum_comm] at hsum_i
        simpa [Finset.sum_ite_eq'] using hsum_i
      exact Fintype.linearIndependent_iff.mp (bs s).linIndep (fun j' => c (Sum.inr ⟨s, j'⟩)) hsum j
  let bZ : BasisLift Z (Fintype.card ι) :=
    { poly := fun idx => polyFn (eqv.symm idx)
      deg := fun idx => degFn (eqv.symm idx)
      isHomogeneous := fun idx => by
        cases h : eqv.symm idx with
        | inl j => exact bY.isHomogeneous j
        | inr p => exact (bs p.1).isHomogeneous p.2
      mem_piece := fun idx => by
        cases h : eqv.symm idx with
        | inl j => exact Submodule.mem_sup_left (bY.mem_piece j)
        | inr p => exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem p.1 ((bs p.1).mem_piece p.2))
      linIndep := hLI_ι.comp eqv.symm eqv.symm.injective
      span_eq := by
        have hrange : Set.range (fun idx => U.quotMap (polyFn (eqv.symm idx))) =
            Set.range (fun j => U.quotMap (bY.poly j)) ∪
            ⋃ s : Fin β, Set.range (fun j => U.quotMap ((bs s).poly j)) := by
          ext r
          simp only [Set.mem_range, Set.mem_union, Set.mem_iUnion]
          constructor
          · rintro ⟨idx, rfl⟩
            cases eqv.symm idx with
            | inl j => exact Or.inl ⟨j, rfl⟩
            | inr p => exact Or.inr ⟨p.1, p.2, rfl⟩
          · rintro (⟨j, rfl⟩ | ⟨s, j, rfl⟩)
            · exact ⟨eqv (Sum.inl j), by simp [polyFn]⟩
            · exact ⟨eqv (Sum.inr ⟨s, j⟩), by simp [polyFn]⟩
        rw [hrange, Submodule.span_union, Submodule.span_iUnion, bY.span_eq]
        simp_rw [(bs _).span_eq]
        change froz.Ystar.toSubmodule ⊔ ⨆ s, (froz.X s).toSubmodule = Z.toSubmodule
        simp only [Z, M, QuotGradedSubspace.toSubmodule, QuotGradedSubspace.sup, quotSupFamily]
        rw [iSup_sup_eq, iSup_comm] }
  have hPE := prime_extension_and_factorial_closure hN (by omega) hB0_AH bZ froz.hZ_strong
  have hAlgInd_ι : AlgebraicIndependent K (fun x : ι => U.quotMap (polyFn x)) := by
    have h1 := hPE.1.comp eqv eqv.injective
    have heq : ((fun j => U.quotMap (bZ.poly j)) ∘ eqv) = fun x : ι => U.quotMap (polyFn x) := by
      funext x; simp [bZ]
    rwa [heq] at h1
  have hContract : ∀ I : Ideal Z.subalgebra, (I.map Z.subalgebra.val).comap Z.subalgebra.val = I := hPE.2.2.1
  let φ : MvPolynomial ι K →ₐ[K] U.quotRing := MvPolynomial.aeval (fun x : ι => U.quotMap (polyFn x))
  have hφ_inj : Function.Injective φ := algebraicIndependent_iff_injective_aeval.mp hAlgInd_ι
  have hgen_mem : ∀ x : ι, U.quotMap (polyFn x) ∈ Z.subalgebra := fun x => by
    refine Algebra.subset_adjoin ?_
    change U.quotMap (polyFn x) ∈ Z.toSubmodule
    rw [← bZ.span_eq]
    exact Submodule.subset_span ⟨eqv x, by simp [bZ]⟩
  let φSub : MvPolynomial ι K →ₐ[K] Z.subalgebra :=
    MvPolynomial.aeval (fun x : ι => (⟨U.quotMap (polyFn x), hgen_mem x⟩ : Z.subalgebra))
  have hφSub_val : ∀ P : MvPolynomial ι K, Z.subalgebra.val (φSub P) = φ P := fun P => by
    have hcomp : Z.subalgebra.val.comp φSub = φ := by
      apply MvPolynomial.algHom_ext
      intro x
      simp [φSub, φ]
    exact AlgHom.congr_fun hcomp P
  have hφSub_inj : Function.Injective φSub := fun P Q hPQ =>
    hφ_inj (by rw [← hφSub_val, ← hφSub_val, hPQ])
  have hφSub_surj : Function.Surjective φSub := by
    rintro ⟨z, hz⟩
    have hsub : Z.subalgebra ≤ Algebra.adjoin K (Set.range fun x : ι => U.quotMap (polyFn x)) := by
      rw [QuotGradedSubspace.subalgebra, Algebra.adjoin_le_iff]
      intro r hr
      have hr_span : r ∈ Submodule.span K (Set.range fun x : ι => U.quotMap (polyFn x)) := by
        have hrange : Set.range (fun x : ι => U.quotMap (polyFn x)) =
            Set.range (fun idx => U.quotMap (bZ.poly idx)) := by
          ext y; simp only [Set.mem_range]
          exact ⟨fun ⟨x, hx⟩ => ⟨eqv x, by simpa [bZ] using hx⟩,
                 fun ⟨idx, hidx⟩ => ⟨eqv.symm idx, hidx⟩⟩
        rw [hrange, bZ.span_eq]
        exact hr
      refine Submodule.span_induction (p := fun y _ => y ∈ Algebra.adjoin K _)
        (fun y hy => Algebra.subset_adjoin hy) (Subalgebra.zero_mem _)
        (fun _ _ _ _ ha hb => add_mem ha hb)
        (fun a _ _ hb => Subalgebra.smul_mem _ hb a) hr_span
    have hz' := hsub hz
    rw [Algebra.adjoin_range_eq_range_aeval] at hz'
    rcases hz' with ⟨P, hP⟩
    exact ⟨P, Subtype.ext ((hφSub_val P).trans hP)⟩
  let I_Y_poly : Ideal (MvPolynomial ι K) :=
    Ideal.span (Set.range fun j : Fin mY => (MvPolynomial.X (Sum.inl j) : MvPolynomial ι K))
  let I_Y_sub : Ideal Z.subalgebra := I_Y_poly.map φSub.toRingHom
  have hIY_map : I_Y_sub.map Z.subalgebra.val = froz.Ystar.ideal := by
    have hcomp : (I_Y_poly.map φSub.toRingHom).map Z.subalgebra.val.toRingHom = I_Y_poly.map φ.toRingHom := by
      rw [Ideal.map_map]
      congr 1
      exact RingHom.ext fun P => hφSub_val P
    change (I_Y_poly.map φSub.toRingHom).map Z.subalgebra.val.toRingHom = froz.Ystar.ideal
    rw [hcomp, Ideal.map_span]
    have himg : φ.toRingHom '' Set.range (fun j : Fin mY => (MvPolynomial.X (Sum.inl j) : MvPolynomial ι K)) =
        Set.range (fun j : Fin mY => U.quotMap (bY.poly j)) := by
      ext r
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨j, by simp [φ, polyFn]⟩
      · rintro ⟨j, rfl⟩
        exact ⟨MvPolynomial.X (Sum.inl j), ⟨j, rfl⟩, by simp [φ, polyFn]⟩
    rw [himg, QuotGradedSubspace.ideal]
    apply le_antisymm
    · refine Ideal.span_mono ?_
      rw [← bY.span_eq]
      exact Submodule.subset_span
    · rw [Ideal.span_le]
      intro r hr
      rw [← bY.span_eq] at hr
      refine Submodule.span_induction (p := fun y _ => y ∈ Ideal.span (Set.range fun j => U.quotMap (bY.poly j)))
        (fun y hy => Ideal.subset_span hy) (Ideal.zero_mem _)
        (fun _ _ _ _ ha hb => Ideal.add_mem _ ha hb)
        (fun a _ _ hb => (Ideal.span _ |>.restrictScalars K).smul_mem a hb) hr
  let ev0 : MvPolynomial ι K →ₐ[K] MvPolynomial (Σ s : Fin β, Fin (ms s)) K :=
    MvPolynomial.aeval (Sum.elim (fun _ => (0 : MvPolynomial (Σ s : Fin β, Fin (ms s)) K))
      (fun p => MvPolynomial.X p))
  have hEv0_zero_of_mem : ∀ P : MvPolynomial ι K, φ P ∈ froz.Ystar.ideal → ev0 P = 0 := by
    intro P hP
    have hP_sub : φSub P ∈ I_Y_sub := by
      rw [← hContract I_Y_sub, Ideal.mem_comap, hIY_map, hφSub_val]
      exact hP
    rw [show I_Y_sub = I_Y_poly.map φSub.toRingHom from rfl,
      Ideal.mem_map_iff_of_surjective φSub.toRingHom hφSub_surj] at hP_sub
    rcases hP_sub with ⟨Q, hQ_mem, hQP⟩
    have hP_mem : P ∈ I_Y_poly := (hφSub_inj hQP) ▸ hQ_mem
    have hle : I_Y_poly ≤ RingHom.ker ev0.toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      simp [ev0]
    exact hle hP_mem
  have hev_mon_eval : ∀ (n : ι →₀ ℕ) (a : K),
      ev0 (MvPolynomial.monomial n a) =
      if ∀ j : Fin mY, n (Sum.inl j) = 0 then
        MvPolynomial.monomial (n.comapDomain Sum.inr (Sum.inr_injective.injOn)) a
      else 0 := by
    intro n a
    dsimp only [ev0]
    rw [MvPolynomial.aeval_monomial]
    by_cases hnY : ∀ j : Fin mY, n (Sum.inl j) = 0
    · simp only [hnY, implies_true, ↓reduceIte]
      let n' : (Σ s : Fin β, Fin (ms s)) →₀ ℕ :=
        n.comapDomain Sum.inr (Sum.inr_injective.injOn)
      have hprod : (n.prod fun x k =>
          (Sum.elim (fun _ => (0 : MvPolynomial (Σ s : Fin β, Fin (ms s)) K)) MvPolynomial.X x) ^ k) =
          MvPolynomial.monomial n' (1 : K) := by
        rw [Finsupp.prod, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
        refine Finset.prod_bij (fun x hx => match x with
          | Sum.inl j => absurd (hnY j) (Finsupp.mem_support_iff.mp hx)
          | Sum.inr p => p) ?_ ?_ ?_ ?_
        · intro x hx
          cases x with
          | inl j => exact absurd (hnY j) (Finsupp.mem_support_iff.mp hx)
          | inr p =>
            rw [Finsupp.mem_support_iff] at hx ⊢
            simpa [n'] using hx
        · intro x₁ hx₁ x₂ hx₂ heq
          cases x₁ with
          | inl j => exact absurd (hnY j) (Finsupp.mem_support_iff.mp hx₁)
          | inr p₁ =>
            cases x₂ with
            | inl j => exact absurd (hnY j) (Finsupp.mem_support_iff.mp hx₂)
            | inr p₂ => exact congrArg Sum.inr heq
        · intro p hp
          refine ⟨Sum.inr p, ?_, rfl⟩
          rw [Finsupp.mem_support_iff] at hp ⊢
          simpa [n'] using hp
        · intro x hx
          cases x with
          | inl j => exact absurd (hnY j) (Finsupp.mem_support_iff.mp hx)
          | inr p => simp [n']
      rw [hprod, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one,
        MvPolynomial.C_mul_monomial, mul_one]
    · rw [ite_eq_right (fun h => absurd h hnY)]
      push Not at hnY
      rcases hnY with ⟨j, hj⟩
      have hmem_j : Sum.inl j ∈ n.support := Finsupp.mem_support_iff.mpr hj
      rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hmem_j, Sum.elim_inl,
        zero_pow hj, zero_mul, mul_zero]
  have hMem_ideal_of_ev0_zero : ∀ P : MvPolynomial ι K, ev0 P = 0 → φ P ∈ froz.Ystar.ideal := by
    intro P hP0
    have hterm_mem : ∀ m ∈ P.support, ∃ j : Fin mY, m (Sum.inl j) ≠ 0 := by
      intro m hm
      by_contra hno
      push Not at hno
      let m' : (Σ s : Fin β, Fin (ms s)) →₀ ℕ :=
        m.comapDomain Sum.inr (Sum.inr_injective.injOn)
      have hev_mon : ∀ n : ι →₀ ℕ,
          (ev0 (MvPolynomial.monomial n (P.coeff n))).coeff m' =
          if n = m then P.coeff m else 0 := by
        intro n
        rw [hev_mon_eval]
        by_cases hnY : ∀ j : Fin mY, n (Sum.inl j) = 0
        · simp only [hnY, implies_true, ↓reduceIte, MvPolynomial.coeff_monomial]
          by_cases hnm : n = m
          · subst hnm
            simp [m']
          · have hne' : n.comapDomain Sum.inr (Sum.inr_injective.injOn) ≠ m' := by
              intro heq
              apply hnm
              ext x
              cases x with
              | inl j => rw [hnY j, hno j]
              | inr p => exact congrArg (fun f => f p) heq
            simp [hne', hnm]
        · have hne : n ≠ m := fun h => hnY (fun j => h ▸ hno j)
          simp [hnY, hne]
      have h0 : (ev0 P).coeff m' = 0 := by simp [hP0]
      rw [MvPolynomial.as_sum P, map_sum, MvPolynomial.coeff_sum] at h0
      rw [Finset.sum_congr rfl (fun n _ => hev_mon n), Finset.sum_ite_eq' P.support m] at h0
      simp only [hm, ↓reduceIte] at h0
      exact MvPolynomial.mem_support_iff.mp hm h0
    rw [MvPolynomial.as_sum P, map_sum]
    refine Ideal.sum_mem _ fun m hm => ?_
    rcases hterm_mem m hm with ⟨j, hj⟩
    have hv : Sum.inl j ∈ m.support := Finsupp.mem_support_iff.mpr hj
    dsimp only [φ]
    rw [MvPolynomial.aeval_monomial]
    refine Ideal.mul_mem_left _ _ ?_
    rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hv]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [hk, pow_succ]
    refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ?_)
    exact Ideal.subset_span (Submodule.mem_iSup_of_mem (bY.deg j) (bY.mem_piece j))
  refine ⟨?_, ?_⟩
  · -- Part 1: `M.toSubmodule ∩ froz.Ystar.ideal = ⊥`
    intro x hxM hxI
    have hx_span : x ∈ Submodule.span K
        (Set.range fun p : Σ s : Fin β, Fin (ms s) => U.quotMap ((bs p.1).poly p.2)) := by
      have hrange : Set.range (fun p : Σ s : Fin β, Fin (ms s) => U.quotMap ((bs p.1).poly p.2)) =
          ⋃ s : Fin β, Set.range (fun j => U.quotMap ((bs s).poly j)) := by
        ext r; simp only [Set.mem_range, Set.mem_iUnion]
        exact ⟨fun ⟨⟨s, j⟩, h⟩ => ⟨s, j, h⟩, fun ⟨s, j, h⟩ => ⟨⟨s, j⟩, h⟩⟩
      rw [hrange, Submodule.span_iUnion]
      simp_rw [(bs _).span_eq]
      change x ∈ ⨆ s, (froz.X s).toSubmodule
      simp only [QuotGradedSubspace.toSubmodule, quotSupFamily] at hxM ⊢
      rwa [iSup_comm] at hxM
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx_span
    rcases hx_span with ⟨c, rfl⟩
    let P : MvPolynomial ι K := c.sum fun p a => MvPolynomial.C a * MvPolynomial.X (Sum.inr p)
    have hφP : φ P = c.sum fun p a => a • U.quotMap ((bs p.1).poly p.2) := by
      simp [P, φ, polyFn, Finsupp.sum, map_sum, map_mul, ← Algebra.smul_def]
    have hevP : ev0 P = 0 := hEv0_zero_of_mem P (hφP.symm ▸ hxI)
    have hc0 : ∀ p, c p = 0 := fun p => by
      have hcoeff : (ev0 P).coeff (Finsupp.single p 1) = 0 := by simp [hevP]
      have hsum_ev : ev0 P = c.sum fun q a => MvPolynomial.C a * MvPolynomial.X q := by
        simp [P, ev0, Finsupp.sum, map_sum, map_mul]
      rw [hsum_ev, Finsupp.sum, MvPolynomial.coeff_sum] at hcoeff
      have hterm : ∀ q ∈ c.support,
          (MvPolynomial.C (c q) * MvPolynomial.X q).coeff (Finsupp.single p 1) =
          if q = p then c p else 0 := by
        intro q _
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        by_cases hqp : q = p
        · subst hqp; simp
        · have hne : Finsupp.single q (1 : ℕ) ≠ Finsupp.single p 1 := fun h =>
            hqp (by have := congrArg (fun f => f q) h; simp [hqp] at this)
          simp [hqp, hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' c.support p] at hcoeff
      by_cases hp : p ∈ c.support
      · simpa [hp] using hcoeff
      · exact Finsupp.notMem_support_iff.mp hp
    have hc_eq : c = 0 := Finsupp.ext hc0
    simp [hc_eq]
  · -- Part 2: `∀ s₁ ≠ s₂, ∀ c : K, froz.H s₁ - c • froz.H s₂ ∉ froz.Ystar.ideal`
    have hrep : ∀ s : Fin β, ∃ P : MvPolynomial ι K,
        φ P = froz.H s ∧
        ∀ v ∈ P.vars, (∃ j, v = Sum.inl j) ∨ (∃ j, v = Sum.inr ⟨s, j⟩) := by
      intro s
      have hsub : (froz.Ystar.sup (froz.X s)).subalgebra ≤
          Algebra.adjoin K (Set.range fun x : Fin mY ⊕ Fin (ms s) =>
            U.quotMap (Sum.elim bY.poly (bs s).poly x)) := by
        rw [QuotGradedSubspace.subalgebra, Algebra.adjoin_le_iff]
        intro r hr
        have hr_span : r ∈ Submodule.span K (Set.range fun x : Fin mY ⊕ Fin (ms s) =>
            U.quotMap (Sum.elim bY.poly (bs s).poly x)) := by
          have hrange : Set.range (fun x : Fin mY ⊕ Fin (ms s) => U.quotMap (Sum.elim bY.poly (bs s).poly x)) =
              Set.range (fun j => U.quotMap (bY.poly j)) ∪ Set.range (fun j => U.quotMap ((bs s).poly j)) := by
            ext y; simp only [Set.mem_range, Set.mem_union]
            exact ⟨fun ⟨x, hx⟩ => by cases x with | inl j => exact Or.inl ⟨j, hx⟩ | inr j => exact Or.inr ⟨j, hx⟩,
                   fun h => h.elim (fun ⟨j, hj⟩ => ⟨Sum.inl j, hj⟩) (fun ⟨j, hj⟩ => ⟨Sum.inr j, hj⟩)⟩
          rw [hrange, Submodule.span_union, bY.span_eq, (bs s).span_eq]
          change r ∈ froz.Ystar.toSubmodule ⊔ (froz.X s).toSubmodule
          simp only [QuotGradedSubspace.toSubmodule, QuotGradedSubspace.sup] at hr ⊢
          rwa [iSup_sup_eq] at hr
        refine Submodule.span_induction (p := fun y _ => y ∈ Algebra.adjoin K _)
          (fun y hy => Algebra.subset_adjoin hy) (Subalgebra.zero_mem _)
          (fun _ _ _ _ ha hb => add_mem ha hb)
          (fun a _ _ hb => Subalgebra.smul_mem _ hb a) hr_span
      have hmem' := hsub (froz.hH_mem s)
      rw [Algebra.adjoin_range_eq_range_aeval] at hmem'
      rcases hmem' with ⟨Q, hQ⟩
      let emb : Fin mY ⊕ Fin (ms s) → ι := Sum.elim Sum.inl (fun j => Sum.inr ⟨s, j⟩)
      refine ⟨MvPolynomial.rename emb Q, ?_, ?_⟩
      · dsimp only [φ]
        rw [MvPolynomial.aeval_rename]
        have hcomp : (fun x : ι => U.quotMap (polyFn x)) ∘ emb =
            fun x : Fin mY ⊕ Fin (ms s) => U.quotMap (Sum.elim bY.poly (bs s).poly x) := by
          funext x; cases x <;> rfl
        rw [hcomp]
        exact hQ
      · intro v hv
        rcases Finset.mem_image.mp (MvPolynomial.vars_rename emb Q hv) with ⟨x, _, rfl⟩
        cases x with
        | inl j => exact Or.inl ⟨j, rfl⟩
        | inr j => exact Or.inr ⟨j, rfl⟩
    intro s₁ s₂ hne c hdiff
    rcases hrep s₁ with ⟨P₁, hP₁_eq, hP₁_vars⟩
    rcases hrep s₂ with ⟨P₂, hP₂_eq, hP₂_vars⟩
    have hφ_diff : φ (P₁ - MvPolynomial.C c * P₂) = froz.H s₁ - c • froz.H s₂ := by
      rw [map_sub, map_mul, MvPolynomial.aeval_C, ← Algebra.smul_def, hP₁_eq, hP₂_eq]
    have hev_eq : ev0 P₁ = MvPolynomial.C c * ev0 P₂ := by
      have h0 := hEv0_zero_of_mem (P₁ - MvPolynomial.C c * P₂) (hφ_diff.symm ▸ hdiff)
      rw [map_sub, map_mul, MvPolynomial.aeval_C] at h0
      exact sub_eq_zero.mp h0
    have hvars_ev : ∀ (s : Fin β) (P : MvPolynomial ι K),
        (∀ v ∈ P.vars, (∃ j, v = Sum.inl j) ∨ (∃ j, v = Sum.inr ⟨s, j⟩)) →
        ∀ p ∈ (ev0 P).vars, p.1 = s := by
      intro s P hP p hp
      rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.mem_degrees] at hp
      rcases hp with ⟨m', hm'_supp, hpm'⟩
      have hm'_ne : (ev0 P).coeff m' ≠ 0 := hm'_supp
      rw [MvPolynomial.as_sum P, map_sum, MvPolynomial.coeff_sum] at hm'_ne
      rcases Finset.exists_ne_zero_of_sum_ne_zero hm'_ne with ⟨m, hmP, hm_ne⟩
      rw [hev_mon_eval] at hm_ne
      by_cases hmY : ∀ j : Fin mY, m (Sum.inl j) = 0
      · simp only [hmY, implies_true, ↓reduceIte, MvPolynomial.coeff_monomial] at hm_ne
        split_ifs at hm_ne with hmeq
        · have hmp : m (Sum.inr p) ≠ 0 := by
            have := Finsupp.mem_support_iff.mp hpm'
            rw [← hmeq] at this
            simpa using this
          have hvP : Sum.inr p ∈ P.vars := by
            rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.mem_degrees]
            exact ⟨m, MvPolynomial.mem_support_iff.mp hmP, Finsupp.mem_support_iff.mpr hmp⟩
          rcases hP _ hvP with ⟨_, h⟩ | ⟨_, h⟩
          · cases h
          · injection h with hp_eq
            rw [hp_eq]
        · exact absurd rfl hm_ne
      · simp [hmY] at hm_ne
    have hvars_empty : (ev0 P₁).vars = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have h1 : p.1 = s₁ := hvars_ev s₁ P₁ hP₁_vars p hp
      rw [hev_eq] at hp
      have hp2 : p ∈ (ev0 P₂).vars := by
        have hsub := MvPolynomial.vars_mul (MvPolynomial.C c) (ev0 P₂) hp
        rw [Finset.mem_union] at hsub
        rcases hsub with hC | h2
        · simp [MvPolynomial.vars_C] at hC
        · exact h2
      have h2 : p.1 = s₂ := hvars_ev s₂ P₂ hP₂_vars p hp2
      exact hne (h1.symm.trans h2)
    have hcoeff0 : P₁.coeff 0 = 0 := by
      have h0 := congrArg (quotHomogComp U 0) hP₁_eq
      have hH0 : quotHomogComp U 0 (froz.H s₁) = 0 := by
        rcases (froz.hH_bad s₁).2.1 with ⟨F, hF, hFeq⟩
        rw [← hFeq, quotHomogComp_quotMap, MvPolynomial.homogeneousComponent_of_mem hF,
          ite_eq_right (fun h => by omega), map_zero]
      rw [hH0, MvPolynomial.as_sum P₁, map_sum, map_sum] at h0
      have hterm : ∀ m ∈ P₁.support,
          quotHomogComp U 0 (φ (MvPolynomial.monomial m (P₁.coeff m))) =
          if m = 0 then algebraMap K U.quotRing (P₁.coeff 0) else 0 := by
        intro m _
        dsimp only [φ]
        rw [MvPolynomial.aeval_monomial]
        by_cases hm : m = 0
        · subst hm; simp only [Finsupp.prod_zero_index, mul_one, ↓reduceIte]
          exact (isQuotForm_iff_quotHomogComp U 0 _).mp ((isQuotForm_zero_iff U _).mpr ⟨P₁.coeff 0, rfl⟩)
        · rw [ite_eq_right (fun h => absurd h hm)]
          have hdeg_pos : 0 < m.sum (fun x k => k * ((degFn x).val + 1)) := by
            rcases Finsupp.support_nonempty_iff.mpr hm with ⟨x, hx⟩
            have hxpos : 0 < m x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
            rw [Finsupp.sum]
            have hle := Finset.single_le_sum (f := fun y => m y * ((degFn y).val + 1))
              (fun _ _ => Nat.zero_le _) hx
            have : 0 < m x * ((degFn x).val + 1) := Nat.mul_pos hxpos (Nat.succ_pos _)
            omega
          have hhom_mon : IsQuotForm U (m.sum fun x k => k * ((degFn x).val + 1))
              (algebraMap K U.quotRing (P₁.coeff m) * m.prod fun x k => U.quotMap (polyFn x) ^ k) := by
            refine ⟨MvPolynomial.C (P₁.coeff m) * m.prod (fun x k => (polyFn x) ^ k), ?_, ?_⟩
            · have hC := MvPolynomial.isHomogeneous_C (Fin N) (P₁.coeff m)
              have hP : (m.prod fun x k => (polyFn x) ^ k).IsHomogeneous (m.sum fun x k => k * ((degFn x).val + 1)) := by
                rw [Finsupp.prod, Finsupp.sum]
                refine Finset.induction_on m.support ?_ ?_
                · simp [MvPolynomial.isHomogeneous_one]
                · intro x t hx iht
                  rw [Finset.prod_insert hx, Finset.sum_insert hx]
                  have hx_hom : (polyFn x).IsHomogeneous ((degFn x).val + 1) := by
                    cases x with
                    | inl j => exact bY.isHomogeneous j
                    | inr p => exact (bs p.1).isHomogeneous p.2
                  have hx_pow : ((polyFn x) ^ (m x)).IsHomogeneous (m x * ((degFn x).val + 1)) := by
                    simpa [mul_comm] using hx_hom.pow (m x)
                  exact hx_pow.mul iht
              simpa using hC.mul hP
            · simp [map_mul, map_pow]
          rcases hhom_mon with ⟨G, hG, hGeq⟩
          rw [← hGeq, quotHomogComp_quotMap, MvPolynomial.homogeneousComponent_of_mem hG,
            ite_eq_right (fun h => by omega), map_zero]
      rw [Finset.sum_congr rfl hterm] at h0
      by_cases h0mem : (0 : ι →₀ ℕ) ∈ P₁.support
      · rw [Finset.sum_ite_eq' P₁.support 0] at h0
        simp only [h0mem, ↓reduceIte] at h0
        exact algebraMap_quotRing_injective U (h0.trans (map_zero (algebraMap K U.quotRing)).symm)
      · exact MvPolynomial.notMem_support_iff.mp h0mem
    have hev0_P1 : ev0 P₁ = 0 := by
      have hconst : ev0 P₁ = MvPolynomial.C ((ev0 P₁).coeff 0) := by
        rw [MvPolynomial.as_sum (ev0 P₁)]
        have hsupp : ∀ m ∈ (ev0 P₁).support, m = 0 := fun m hm => by
          by_contra hm0
          rcases Finsupp.support_nonempty_iff.mpr hm0 with ⟨p, hp⟩
          have hpv : p ∈ (ev0 P₁).vars := by
            rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.mem_degrees]
            exact ⟨m, MvPolynomial.mem_support_iff.mp hm, hp⟩
          rw [hvars_empty] at hpv
          exact Finset.notMem_empty p hpv
        by_cases h0m : (0 : (Σ s : Fin β, Fin (ms s)) →₀ ℕ) ∈ (ev0 P₁).support
        · rw [Finset.sum_eq_single 0]
          · rw [MvPolynomial.C_apply, MvPolynomial.coeff_monomial]
            simp
          · intro m hm hne; exact absurd (hsupp m hm) hne
          · intro h; exact absurd h0m h
        · have hsupp_e : (ev0 P₁).support = ∅ :=
            Finset.eq_empty_iff_forall_notMem.mpr fun m hm => h0m (hsupp m hm ▸ hm)
          rw [hsupp_e, Finset.sum_empty]
          simp
      have heval0 : ∀ Q : MvPolynomial ι K, MvPolynomial.eval 0 (ev0 Q) = MvPolynomial.eval 0 Q := by
        intro Q
        induction Q using MvPolynomial.induction_on with
        | C a => simp [ev0]
        | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
        | mul_X a x ha =>
          cases x with
          | inl j => simp [ev0]
          | inr p => simp [ev0]
      have h0coeff : (ev0 P₁).coeff 0 = 0 := by
        rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero, heval0 P₁,
          MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, hcoeff0]
      rw [hconst, h0coeff, map_zero]
    exact (froz.hH_bad s₁).2.2.1 (hP₁_eq ▸ hMem_ideal_of_ev0_zero P₁ hev0_P1)

/-- Helper 2 for Lemma 6.2: Disjointness, independence, dimension preservation, and `OS24 (3a)`
properties in `R'_θ = R[z₁] / I_{Y*, θ}`. -/
private lemma quot_disjoint_of_frozen {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e k d β mY : ℕ} (hN : 1 ≤ N) (hd : 2 ≤ d) (hde : d ≤ e)
    (hOS24 : OS24Theorem) {B0 : StrengthFn e} (hB0_AH : IsAHSufficient e B0)
    {U : GradedSubspace K N e} {C : QuotCircuit U k d} {YbarMax ZbarMax : Fin e → ℕ}
    (froz : FrozenOutcome C β B0 YbarMax ZbarMax)
    (bY : BasisLift froz.Ystar mY)
    (hM_disj_ideal : ∀ x ∈ (quotSupFamily froz.X).toSubmodule, x ∈ froz.Ystar.ideal → x = 0)
    (θ : Fin mY → K) :
    let U' := gradedQuotSpace U bY θ
    let z₁ := gradedQuotVar U bY θ
    let Z1 := z1Subspace U bY θ
    let X' : Fin β → QuotGradedSubspace U' := fun s => mapQuotSubspace U bY θ (froz.X s)
    let V_all : QuotGradedSubspace U' := Z1.sup (quotSupFamily X')
    U'.IsStrong B0 ∧
    (∀ i, U'.dimSeq i = U.dimSeq i + froz.Ystar.dimSeq i) ∧
    Prime z₁ ∧
    (∀ i, Z1.piece i ⊓ (⨆ s, (X' s).piece i) = ⊥) ∧
    (∀ i, iSupIndep (fun s => (X' s).piece i)) ∧
    (∀ s i, (X' s).dimSeq i = (froz.X s).dimSeq i) ∧
    (∀ i, Z1.dimSeq i = degBasisVec e 1 i) ∧
    vecLe V_all.dimSeq (vecAdd (degBasisVec e 1) ZbarMax) := by
  classical
  rcases hOS24.2 with ⟨_, _, _, _, _, h3a, _, _⟩
  rcases h3a K N e mY hN (by omega) B0 hB0_AH U froz.Ystar bY froz.hY_strong θ with
    ⟨hU'_strong, hU'_dim, hz1_prime, _⟩
  let U' := gradedQuotSpace U bY θ
  let ψ := gradedQuotMap U bY θ
  let z₁ := gradedQuotVar U bY θ
  let Z1 := z1Subspace U bY θ
  let M := quotSupFamily froz.X
  let X' : Fin β → QuotGradedSubspace U' := fun s => mapQuotSubspace U bY θ (froz.X s)
  let V_all : QuotGradedSubspace U' := Z1.sup (quotSupFamily X')
  have hψ_inj_M : ∀ x ∈ M.toSubmodule, ψ x = 0 → x = 0 := by
    intro x hxM hψ0
    have hq0 : Ideal.Quotient.mk froz.Ystar.ideal x = 0 := by
      rw [← quotModZ1_gradedQuotMap U bY θ x, show gradedQuotMap U bY θ x = ψ x from rfl, hψ0, map_zero]
    exact hM_disj_ideal x hxM (Ideal.Quotient.eq_zero_iff_mem.mp hq0)
  have hX'_iSup : ∀ i, (⨆ s : Fin β, (X' s).piece i) = (M.piece i).map ψ.toLinearMap := fun i => by
    change (⨆ s : Fin β, ((froz.X s).piece i).map ψ.toLinearMap) =
      (⨆ s : Fin β, (froz.X s).piece i).map ψ.toLinearMap
    exact (Submodule.map_iSup _ _).symm
  have hZ1_disj : ∀ i, Z1.piece i ⊓ (⨆ s, (X' s).piece i) = ⊥ := by
    intro i
    rw [eq_bot_iff]
    rintro r ⟨hrZ1, hrX⟩
    rw [hX'_iSup i] at hrX
    rcases hrX with ⟨x, hxM, rfl⟩
    rw [Submodule.mem_bot]
    change ψ x ∈ Z1.piece i at hrZ1
    by_cases hi : i.val = 0
    · have hp : Z1.piece i = Submodule.span K ({z₁} : Set _) := by simp [Z1, z1Subspace, hi, z₁]
      rw [hp, Submodule.mem_span_singleton] at hrZ1
      rcases hrZ1 with ⟨c, hc⟩
      have hq : Ideal.Quotient.mk froz.Ystar.ideal x = 0 := by
        rw [← quotModZ1_gradedQuotMap U bY θ x, show gradedQuotMap U bY θ x = ψ x from rfl, ← hc,
          map_smul, quotModZ1_z1, smul_zero]
      have hx0 : x = 0 :=
        hM_disj_ideal x (Submodule.mem_iSup_of_mem i hxM) (Ideal.Quotient.eq_zero_iff_mem.mp hq)
      rw [hx0, map_zero]
    · have hp : Z1.piece i = ⊥ := by simp [Z1, z1Subspace, hi]
      rw [hp, Submodule.mem_bot] at hrZ1
      exact hrZ1
  have hX'_indep : ∀ i, iSupIndep (fun s => (X' s).piece i) := by
    intro i
    rw [iSupIndep_def]
    intro s
    rw [disjoint_iff, eq_bot_iff]
    rintro r ⟨⟨x, hx, rfl⟩, hr_rest⟩
    rw [Submodule.mem_bot]
    have hrest_eq : (⨆ (t : Fin β) (_ : t ≠ s), (X' t).piece i) =
        (⨆ (t : Fin β) (_ : t ≠ s), (froz.X t).piece i).map ψ.toLinearMap := by
      rw [Submodule.map_iSup]
      refine iSup_congr fun t => ?_
      rw [Submodule.map_iSup]
      rfl
    rw [hrest_eq] at hr_rest
    rcases hr_rest with ⟨y, hy, hy_eq⟩
    dsimp only [AlgHom.toLinearMap_apply] at hy_eq
    have hxy_M : x - y ∈ M.toSubmodule := by
      refine Submodule.mem_iSup_of_mem i (Submodule.sub_mem _ (Submodule.mem_iSup_of_mem s hx) ?_)
      exact (iSup_le fun t => iSup_le fun _ => le_iSup (fun t => (froz.X t).piece i) t) hy
    have hxy0 : x - y = 0 := hψ_inj_M (x - y) hxy_M (by rw [map_sub, hy_eq, sub_self])
    have hxy : x = y := sub_eq_zero.mp hxy0
    have hx_bot : x ∈ (froz.X s).piece i ⊓ ⨆ (t : Fin β) (_ : t ≠ s), (froz.X t).piece i :=
      ⟨hx, hxy ▸ hy⟩
    rw [(froz.hX_indep i s).eq_bot, Submodule.mem_bot] at hx_bot
    rw [hx_bot, map_zero]
  have hdim_map_eq : ∀ (i : Fin e) (W : Submodule K U.quotRing), W ≤ M.piece i →
      Module.finrank K (W.map ψ.toLinearMap) = Module.finrank K W := by
    intro i W hW
    have := finiteDimensional_quotGradedSubspace_piece M i
    have := Submodule.finiteDimensional_of_le hW
    let f : W →ₗ[K] U'.quotRing := ψ.toLinearMap.comp W.subtype
    have hrange : LinearMap.range f = W.map ψ.toLinearMap := by
      ext y; simp [f]
    have hker : LinearMap.ker f = ⊥ := by
      rw [eq_bot_iff]
      intro w hw
      rw [Submodule.mem_bot]
      exact Subtype.ext (hψ_inj_M w.val (Submodule.mem_iSup_of_mem i (hW w.property)) hw)
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, hker, finrank_bot, add_zero] at hrn
    exact hrn
  have hX'_dim : ∀ s i, (X' s).dimSeq i = (froz.X s).dimSeq i := fun s i =>
    hdim_map_eq i ((froz.X s).piece i) (le_iSup (fun t => (froz.X t).piece i) s)
  have hZ1_dim : ∀ i, Z1.dimSeq i = degBasisVec e 1 i := fun i => by
    have hz1_ne : z₁ ≠ 0 := hz1_prime.ne_zero
    by_cases hi : i.val = 0
    · have hp : Z1.piece i = Submodule.span K ({z₁} : Set _) := by simp [Z1, z1Subspace, hi, z₁]
      have hd1 : degBasisVec e 1 i = 1 := by simp [degBasisVec, hi]
      rw [QuotGradedSubspace.dimSeq, hp, hd1]
      exact finrank_span_singleton hz1_ne
    · have hp : Z1.piece i = ⊥ := by simp [Z1, z1Subspace, hi]
      have hd0 : degBasisVec e 1 i = 0 := by simp [degBasisVec, hi]
      rw [QuotGradedSubspace.dimSeq, hp, hd0]
      exact finrank_bot K U'.quotRing
  have hZ1_disj' : ∀ i, Z1.piece i ⊓ (quotSupFamily X').piece i = ⊥ := hZ1_disj
  have hVall_dim : vecLe V_all.dimSeq (vecAdd (degBasisVec e 1) ZbarMax) := fun i => by
    have := finiteDimensional_quotGradedSubspace_piece Z1 i
    have := finiteDimensional_quotGradedSubspace_piece (quotSupFamily X') i
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (Z1.piece i) ((quotSupFamily X').piece i)
    rw [hZ1_disj' i, finrank_bot, add_zero] at hsum
    change Module.finrank K ↥(Z1.piece i ⊔ (quotSupFamily X').piece i) ≤ degBasisVec e 1 i + ZbarMax i
    rw [hsum, show Module.finrank K ↥(Z1.piece i) = Z1.dimSeq i from rfl, hZ1_dim i]
    refine Nat.add_le_add_left ?_ _
    rw [show (quotSupFamily X').piece i = ⨆ s, (X' s).piece i from rfl, hX'_iSup i,
      hdim_map_eq i (M.piece i) le_rfl]
    have : FiniteDimensional K ↥(froz.Ystar.piece i ⊔ M.piece i) :=
      finiteDimensional_quotGradedSubspace_piece (froz.Ystar.sup M) i
    exact le_trans (Submodule.finrank_mono (le_sup_right : M.piece i ≤ froz.Ystar.piece i ⊔ M.piece i))
      (froz.hZ_dim i)
  exact ⟨hU'_strong, hU'_dim, hz1_prime, hZ1_disj, hX'_indep, hX'_dim, hZ1_dim, hVall_dim⟩

/-- Helper 3 for Lemma 6.2: Construct one single lift `L_all` of `V_all = Z1 ⊕ ⨁ X'_s` in `S[z₁]`,
transfer strength via `evalZeroHom`, and deduce lifted strength of `V_all` and `V_s`. -/
private lemma single_lift_strong_of_frozen {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e k d β mY : ℕ}
    {μStar B_base B0 : StrengthFn e}
    (hμStar : IsAscending μStar) (hBbase : IsAscending B_base)
    (hLift_B0 : strengthLe (strengthTrans (strengthPlusNorm (strengthMax μStar B_base)) (degBasisVec e 1)) B0)
    {U : GradedSubspace K N e} {C : QuotCircuit U k d} {YbarMax ZbarMax : Fin e → ℕ}
    (froz : FrozenOutcome C β B0 YbarMax ZbarMax)
    (bY : BasisLift froz.Ystar mY)
    (hM_disj_ideal : ∀ x ∈ (quotSupFamily froz.X).toSubmodule, x ∈ froz.Ystar.ideal → x = 0)
    (θ : Fin mY → K)
    (hU'_dim : ∀ i, (gradedQuotSpace U bY θ).dimSeq i = U.dimSeq i + froz.Ystar.dimSeq i)
    (hZ1_disj : ∀ i, (z1Subspace U bY θ).piece i ⊓ (⨆ s, (mapQuotSubspace U bY θ (froz.X s)).piece i) = ⊥)
    (hZ1_dim : ∀ i, (z1Subspace U bY θ).dimSeq i = degBasisVec e 1 i) :
    let U' := gradedQuotSpace U bY θ
    let Z1 := z1Subspace U bY θ
    let X' : Fin β → QuotGradedSubspace U' := fun s => mapQuotSubspace U bY θ (froz.X s)
    let V_all : QuotGradedSubspace U' := Z1.sup (quotSupFamily X')
    let V_s : Fin β → QuotGradedSubspace U' := fun s => Z1.sup (X' s)
    V_all.IsLiftedStrong (strengthMax μStar B_base) ∧
    (∀ s, (V_s s).IsLiftedStrong μStar) := by
  classical
  let G := strengthMax μStar B_base
  have hG_asc : IsAscending G := isAscending_strengthMax hμStar hBbase
  let U' := gradedQuotSpace U bY θ
  let ψ := gradedQuotMap U bY θ
  let Z1 := z1Subspace U bY θ
  let M := quotSupFamily froz.X
  let X' : Fin β → QuotGradedSubspace U' := fun s => mapQuotSubspace U bY θ (froz.X s)
  let V_all : QuotGradedSubspace U' := Z1.sup (quotSupFamily X')
  let V_s : Fin β → QuotGradedSubspace U' := fun s => Z1.sup (X' s)
  -- Lift `froz.Ystar` via `bY` and `M` via `exists_basisLift U M`.
  let L_Ystar : GradedSubspace K N e :=
    { piece := fun i => Submodule.span K { F | ∃ j : Fin mY, bY.deg j = i ∧ F = bY.poly j }
      isHomogeneous := fun i F hF => by
        have hle : Submodule.span K { G | ∃ j : Fin mY, bY.deg j = i ∧ G = bY.poly j } ≤
            MvPolynomial.homogeneousSubmodule (Fin N) K (i.val + 1) := by
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨j, hj, rfl⟩
          exact hj ▸ bY.isHomogeneous j
        exact hle hF }
  have hLY := gradedSubspace_of_basisLift bY
  rcases exists_basisLift U M with ⟨mM, bM, _⟩
  let L_M : GradedSubspace K N e :=
    { piece := fun i => Submodule.span K { F | ∃ j : Fin mM, bM.deg j = i ∧ F = bM.poly j }
      isHomogeneous := fun i F hF => by
        have hle : Submodule.span K { G | ∃ j : Fin mM, bM.deg j = i ∧ G = bM.poly j } ≤
            MvPolynomial.homogeneousSubmodule (Fin N) K (i.val + 1) := by
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨j, hj, rfl⟩
          exact hj ▸ bM.isHomogeneous j
        exact hle hF }
  have hLM := gradedSubspace_of_basisLift bM
  -- `L_Ystar.sup L_M` lifts `froz.Ystar.sup M`, hence `U.sup (L_Ystar.sup L_M)` is `B0`-strong!
  have hLYM_map : ∀ i, Submodule.map U.quotMap.toLinearMap ((L_Ystar.sup L_M).piece i) =
      (froz.Ystar.sup M).piece i := fun i => by
    change Submodule.map U.quotMap.toLinearMap (L_Ystar.piece i ⊔ L_M.piece i) =
      froz.Ystar.piece i ⊔ M.piece i
    rw [Submodule.map_sup, hLY.1 i, hLM.1 i]
  have hDisjM : ∀ i, froz.Ystar.piece i ⊓ M.piece i = ⊥ := froz.hDisj
  have hZ1_disj' : ∀ i, Z1.piece i ⊓ (quotSupFamily X').piece i = ⊥ := hZ1_disj
  have hLYM_dim : ∀ i, Module.finrank K ((L_Ystar.sup L_M).piece i) =
      Module.finrank K ((froz.Ystar.sup M).piece i) := fun i => by
    have := finiteDimensional_gradedSubspace_piece L_Ystar i
    have := finiteDimensional_gradedSubspace_piece L_M i
    have := finiteDimensional_quotGradedSubspace_piece froz.Ystar i
    have := finiteDimensional_quotGradedSubspace_piece M i
    have hdisj_L : L_Ystar.piece i ⊓ L_M.piece i = ⊥ := by
      rw [eq_bot_iff]
      intro p ⟨hpY, hpM⟩
      rw [Submodule.mem_bot]
      have hqY : U.quotMap p ∈ froz.Ystar.piece i := by rw [← hLY.1 i]; exact ⟨p, hpY, rfl⟩
      have hqM : U.quotMap p ∈ M.piece i := by rw [← hLM.1 i]; exact ⟨p, hpM, rfl⟩
      have hq0 : U.quotMap p = 0 := by
        have hbot : U.quotMap p ∈ froz.Ystar.piece i ⊓ M.piece i := ⟨hqY, hqM⟩
        rwa [hDisjM i, Submodule.mem_bot] at hbot
      exact hLY.2.2 p (Submodule.mem_iSup_of_mem i hpY) hq0
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (L_Ystar.piece i) (L_M.piece i)
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (froz.Ystar.piece i) (M.piece i)
    rw [hdisj_L, finrank_bot, add_zero] at h1
    rw [hDisjM i, finrank_bot, add_zero] at h2
    change Module.finrank K ↥(L_Ystar.piece i ⊔ L_M.piece i) =
      Module.finrank K ↥(froz.Ystar.piece i ⊔ M.piece i)
    rw [h1, h2, hLY.2.1 i, hLM.2.1 i]
  have hUZ_strong : (U.sup (L_Ystar.sup L_M)).IsStrong B0 :=
    froz.hZ_strong (L_Ystar.sup L_M) hLYM_map hLYM_dim
  have hUZ_dim : ∀ i, (U.sup (L_Ystar.sup L_M)).dimSeq i =
      U.dimSeq i + froz.Ystar.dimSeq i + M.dimSeq i := fun i => by
    have h1 := congrFun (sup_dimSeq_of_lift (L_Ystar.sup L_M) hLYM_map hLYM_dim) i
    have := finiteDimensional_quotGradedSubspace_piece froz.Ystar i
    have := finiteDimensional_quotGradedSubspace_piece M i
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (froz.Ystar.piece i) (M.piece i)
    rw [hDisjM i, finrank_bot, add_zero] at h2
    change (U.sup (L_Ystar.sup L_M)).dimSeq i = U.dimSeq i + froz.Ystar.dimSeq i + M.dimSeq i
    rw [h1]
    change U.dimSeq i + Module.finrank K ↥(froz.Ystar.piece i ⊔ M.piece i) =
      U.dimSeq i + Module.finrank K ↥(froz.Ystar.piece i) + Module.finrank K ↥(M.piece i)
    rw [h2]
    omega
  -- Construct the single lift `L_all` of `V_all` in `S[z₁]`.
  let z1PolySub (i : Fin e) : Submodule K (MvPolynomial (Fin (N + 1)) K) :=
    if i.val = 0 then Submodule.span K ({MvPolynomial.X (Fin.last N)} : Set _) else ⊥
  let L_all : GradedSubspace K (N + 1) e :=
    { piece := fun i => z1PolySub i ⊔ (L_M.piece i).map (MvPolynomial.rename (R := K) Fin.castSucc).toLinearMap
      isHomogeneous := fun i F hF => by
        have hle : z1PolySub i ⊔ (L_M.piece i).map (MvPolynomial.rename (R := K) Fin.castSucc).toLinearMap ≤
            MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K (i.val + 1) := by
          refine sup_le ?_ ?_
          · dsimp only [z1PolySub]
            split_ifs with hi
            · refine Submodule.span_le.mpr ?_
              rintro _ rfl
              simpa [hi] using MvPolynomial.isHomogeneous_X K (Fin.last N)
            · exact bot_le
          · rintro _ ⟨p, hp, rfl⟩
            exact MvPolynomial.IsHomogeneous.rename_isHomogeneous (L_M.isHomogeneous i p hp)
        exact hle hF }
  have hψ_comp : ∀ p : MvPolynomial (Fin N) K,
      U'.quotMap (MvPolynomial.rename Fin.castSucc p) = ψ (U.quotMap p) := fun _ => rfl
  have hX'_iSup : ∀ i, (quotSupFamily X').piece i = (M.piece i).map ψ.toLinearMap := fun i => by
    change (⨆ s : Fin β, ((froz.X s).piece i).map ψ.toLinearMap) =
      (⨆ s : Fin β, (froz.X s).piece i).map ψ.toLinearMap
    exact (Submodule.map_iSup _ _).symm
  have hLall_map : ∀ i, Submodule.map U'.quotMap.toLinearMap (L_all.piece i) = V_all.piece i := by
    intro i
    change Submodule.map U'.quotMap.toLinearMap
      (z1PolySub i ⊔ (L_M.piece i).map (MvPolynomial.rename (R := K) Fin.castSucc).toLinearMap) =
      Z1.piece i ⊔ (quotSupFamily X').piece i
    rw [Submodule.map_sup]
    congr 1
    · dsimp only [z1PolySub, Z1, z1Subspace]
      split_ifs with hi
      · rw [Submodule.map_span, Set.image_singleton]
        rfl
      · exact Submodule.map_bot _
    · rw [hX'_iSup i, ← hLM.1 i]
      change ((L_M.piece i).map (MvPolynomial.rename (R := K) Fin.castSucc).toLinearMap).map U'.quotMap.toLinearMap =
        ((L_M.piece i).map U.quotMap.toLinearMap).map ψ.toLinearMap
      rw [← Submodule.map_comp, ← Submodule.map_comp]
      congr 1
  have hψ_inj_M : ∀ x ∈ M.toSubmodule, ψ x = 0 → x = 0 := by
    intro x hxM hψ0
    have hq0 : Ideal.Quotient.mk froz.Ystar.ideal x = 0 := by
      rw [← quotModZ1_gradedQuotMap U bY θ x, show gradedQuotMap U bY θ x = ψ x from rfl, hψ0, map_zero]
    exact hM_disj_ideal x hxM (Ideal.Quotient.eq_zero_iff_mem.mp hq0)
  have hdim_X'_iSup : ∀ i, Module.finrank K ((quotSupFamily X').piece i) = M.dimSeq i := by
    intro i
    rw [hX'_iSup i]
    have := finiteDimensional_quotGradedSubspace_piece M i
    let f : M.piece i →ₗ[K] U'.quotRing := ψ.toLinearMap.comp (M.piece i).subtype
    have hrange : LinearMap.range f = (M.piece i).map ψ.toLinearMap := by ext y; simp [f]
    have hker : LinearMap.ker f = ⊥ := by
      rw [eq_bot_iff]
      intro w hw
      rw [Submodule.mem_bot]
      exact Subtype.ext (hψ_inj_M w.val (Submodule.mem_iSup_of_mem i w.property) hw)
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, hker, finrank_bot, add_zero] at hrn
    exact hrn
  have hLall_dim : ∀ i, Module.finrank K (L_all.piece i) = Module.finrank K (V_all.piece i) := by
    intro i
    have := finiteDimensional_gradedSubspace_piece L_M i
    have := finiteDimensional_gradedSubspace_piece L_all i
    have := finiteDimensional_quotGradedSubspace_piece Z1 i
    have := finiteDimensional_quotGradedSubspace_piece (quotSupFamily X') i
    have hren_inj : Function.Injective (MvPolynomial.rename (R := K) (Fin.castSucc : Fin N → Fin (N + 1))) :=
      fun p q h => by have := congrArg (evalZeroHom K N) h; simpa [evalZeroHom_rename] using this
    have hren_dim : Module.finrank K
        ((L_M.piece i).map (MvPolynomial.rename (R := K) Fin.castSucc).toLinearMap) = M.dimSeq i := by
      let f : L_M.piece i →ₗ[K] MvPolynomial (Fin (N + 1)) K :=
        (MvPolynomial.rename (R := K) Fin.castSucc).toLinearMap.comp (L_M.piece i).subtype
      have hrange : LinearMap.range f =
          (L_M.piece i).map (MvPolynomial.rename (R := K) Fin.castSucc).toLinearMap := by ext y; simp [f]
      have hker : LinearMap.ker f = ⊥ := by
        rw [eq_bot_iff]
        intro w hw
        rw [Submodule.mem_bot]
        exact Subtype.ext (hren_inj (hw.trans (map_zero _).symm))
      have hrn := LinearMap.finrank_range_add_finrank_ker f
      rw [hrange, hker, finrank_bot, add_zero] at hrn
      exact hrn.trans (hLM.2.1 i)
    have hdisj_Lall : z1PolySub i ⊓
        (L_M.piece i).map (MvPolynomial.rename (R := K) Fin.castSucc).toLinearMap = ⊥ := by
      rw [eq_bot_iff]
      rintro p ⟨hp1, ⟨q, _, rfl⟩⟩
      rw [Submodule.mem_bot]
      have hq0 : q = 0 := by
        rw [← evalZeroHom_rename (K := K) (N := N) q]
        change MvPolynomial.rename Fin.castSucc q ∈ z1PolySub i at hp1
        by_cases hi : i.val = 0
        · have hp : z1PolySub i = Submodule.span K ({MvPolynomial.X (Fin.last N)} : Set _) := by
            simp [z1PolySub, hi]
          rw [hp, Submodule.mem_span_singleton] at hp1
          rcases hp1 with ⟨c, hc⟩
          rw [← hc, map_smul, evalZeroHom_last, smul_zero]
        · have hp : z1PolySub i = ⊥ := by simp [z1PolySub, hi]
          rw [hp, Submodule.mem_bot] at hp1
          rw [hp1, map_zero]
      rw [hq0, map_zero]
    have hfinL : FiniteDimensional K (z1PolySub i) :=
      Submodule.finiteDimensional_of_le (le_sup_left : z1PolySub i ≤ L_all.piece i)
    have hfinR : FiniteDimensional K ((L_M.piece i).map (MvPolynomial.rename (R := K) Fin.castSucc).toLinearMap) :=
      Submodule.finiteDimensional_of_le (le_sup_right : _ ≤ L_all.piece i)
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (z1PolySub i)
      ((L_M.piece i).map (MvPolynomial.rename (R := K) Fin.castSucc).toLinearMap)
    rw [hdisj_Lall, finrank_bot, add_zero] at h1
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (Z1.piece i) ((quotSupFamily X').piece i)
    rw [hZ1_disj' i, finrank_bot, add_zero] at h2
    have hz1_pdim : Module.finrank K (z1PolySub i) = degBasisVec e 1 i := by
      by_cases hi : i.val = 0
      · have hp : z1PolySub i = Submodule.span K ({MvPolynomial.X (Fin.last N)} : Set _) := by
          simp [z1PolySub, hi]
        have hd1 : degBasisVec e 1 i = 1 := by simp [degBasisVec, hi]
        rw [hp, hd1]
        exact finrank_span_singleton (MvPolynomial.X_ne_zero (Fin.last N))
      · have hp : z1PolySub i = ⊥ := by simp [z1PolySub, hi]
        have hd0 : degBasisVec e 1 i = 0 := by simp [degBasisVec, hi]
        rw [hp, hd0]
        exact finrank_bot K _
    change Module.finrank K ↥(z1PolySub i ⊔ (L_M.piece i).map (MvPolynomial.rename (R := K) Fin.castSucc).toLinearMap) =
      Module.finrank K ↥(Z1.piece i ⊔ (quotSupFamily X').piece i)
    rw [h1, h2, hz1_pdim, hren_dim, show Module.finrank K ↥(Z1.piece i) = Z1.dimSeq i from rfl,
      hZ1_dim i, hdim_X'_iSup i]
  -- Compute `(U'.sup L_all).dimSeq = vecAdd (U.sup (L_Ystar.sup L_M)).dimSeq (degBasisVec e 1)`.
  have hdim_U'_Lall : (U'.sup L_all).dimSeq =
      vecAdd (U.sup (L_Ystar.sup L_M)).dimSeq (degBasisVec e 1) := by
    funext i
    have h1 := congrFun (sup_dimSeq_of_lift L_all hLall_map hLall_dim) i
    have := finiteDimensional_quotGradedSubspace_piece Z1 i
    have := finiteDimensional_quotGradedSubspace_piece (quotSupFamily X') i
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (Z1.piece i) ((quotSupFamily X').piece i)
    rw [hZ1_disj' i, finrank_bot, add_zero] at h2
    rw [h1]
    change U'.dimSeq i + Module.finrank K ↥(Z1.piece i ⊔ (quotSupFamily X').piece i) =
      (U.sup (L_Ystar.sup L_M)).dimSeq i + degBasisVec e 1 i
    rw [hU'_dim i, h2, show Module.finrank K ↥(Z1.piece i) = Z1.dimSeq i from rfl,
      hZ1_dim i, hdim_X'_iSup i, hUZ_dim i]
    omega
  -- Prove `(U'.sup L_all).IsStrong (strengthPlusNorm G)` via `evalZeroHom`.
  have hU'_Lall_strong : (U'.sup L_all).IsStrong (strengthPlusNorm G) := by
    intro i
    refine ⟨(U'.sup L_all).isHomogeneous i, fun F hF hF0 hcol => ?_⟩
    by_cases hi0 : i.val = 0
    · -- Degree 1: no nonzero form can have a `HasCollapse 1 t`.
      rcases hcol with ⟨G_col, degG, hdegG, hmem⟩
      by_cases ht0 : strengthPlusNorm G (U'.sup L_all).dimSeq i = 0
      · have hr : Set.range G_col = ∅ := Set.range_eq_empty_iff.mpr (by rw [ht0]; exact Fin.isEmpty)
        rw [hr, Ideal.span_empty, Ideal.mem_bot] at hmem
        exact hF0 hmem
      · have h0 := hdegG ⟨0, Nat.pos_of_ne_zero ht0⟩
        omega
    · -- Degree `i.val + 1 ≥ 2`: `z1PolySub i = ⊥`, so `evalZeroHom K N` maps `(U'.sup L_all).piece i`
      -- injectively into `(U.sup (L_Ystar.sup L_M)).piece i` and preserves `HasCollapse`.
      have hF_sup : F ∈ U'.piece i ⊔ (L_M.piece i).map (MvPolynomial.rename (R := K) Fin.castSucc).toLinearMap := by
        have hz_bot : z1PolySub i = ⊥ := by simp [z1PolySub, hi0]
        change F ∈ U'.piece i ⊔ (z1PolySub i ⊔ (L_M.piece i).map (MvPolynomial.rename (R := K) Fin.castSucc).toLinearMap) at hF
        rwa [hz_bot, bot_sup_eq] at hF
      rw [Submodule.mem_sup] at hF_sup
      rcases hF_sup with ⟨fU', hfU', fM, ⟨l, hlM, rfl⟩, rfl⟩
      rw [show U'.piece i =
          (U.piece i).map (MvPolynomial.rename (R := K) Fin.castSucc).toLinearMap ⊔
          Submodule.span K { F | ∃ j : Fin mY, bY.deg j = i ∧
            F = MvPolynomial.rename Fin.castSucc (bY.poly j) -
                MvPolynomial.C (θ j) * (MvPolynomial.X (Fin.last N)) ^ (i.val + 1) } from rfl,
        Submodule.mem_sup] at hfU'
      rcases hfU' with ⟨fU, ⟨u, huU, rfl⟩, fB, hfB, rfl⟩
      -- Expand `fB` as a linear combination of the `bY` generators at degree `i`.
      have hgen_eq : { G : MvPolynomial (Fin (N + 1)) K | ∃ j : Fin mY, bY.deg j = i ∧
          G = MvPolynomial.rename Fin.castSucc (bY.poly j) -
              MvPolynomial.C (θ j) * (MvPolynomial.X (Fin.last N)) ^ (i.val + 1) } =
          Set.range (fun j : { j : Fin mY // bY.deg j = i } =>
            MvPolynomial.rename Fin.castSucc (bY.poly j.val) -
              MvPolynomial.C (θ j.val) * (MvPolynomial.X (Fin.last N)) ^ (i.val + 1)) := by
        ext G; simp only [Set.mem_ofPred_eq, Set.mem_range, Subtype.exists]
        exact ⟨fun ⟨j, hj, hG⟩ => ⟨j, hj, hG.symm⟩, fun ⟨j, hj, hG⟩ => ⟨j, hj, hG.symm⟩⟩
      rw [hgen_eq, Finsupp.mem_span_range_iff_exists_finsupp] at hfB
      rcases hfB with ⟨c, rfl⟩
      let y : MvPolynomial (Fin N) K := c.sum fun j a => a • bY.poly j.val
      have hy_mem : y ∈ L_Ystar.piece i := Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.val, j.property, rfl⟩)
      have hev_F : evalZeroHom K N (MvPolynomial.rename Fin.castSucc u +
          (c.sum fun j a => a • (MvPolynomial.rename Fin.castSucc (bY.poly j.val) -
            MvPolynomial.C (θ j.val) * (MvPolynomial.X (Fin.last N)) ^ (i.val + 1))) +
          MvPolynomial.rename Fin.castSucc l) = u + y + l := by
        rw [map_add, map_add, evalZeroHom_rename, evalZeroHom_rename]
        congr 1; congr 1
        simp only [y, Finsupp.sum, map_sum, map_smul, map_sub, evalZeroHom_rename,
          map_mul, map_pow, evalZeroHom_last, zero_pow (Nat.succ_ne_zero _), mul_zero, sub_zero]
      have hF0_mem : u + y + l ∈ (U.sup (L_Ystar.sup L_M)).piece i :=
        Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.mem_sup_left huU)
          (Submodule.mem_sup_right (Submodule.mem_sup_left hy_mem)))
          (Submodule.mem_sup_right (Submodule.mem_sup_right hlM))
      have hF0_ne : u + y + l ≠ 0 := by
        intro hzero
        have hq0 : U.quotMap y + U.quotMap l = 0 := by
          have hu0 : U.quotMap u = 0 := by
            rw [GradedSubspace.quotMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.subset_span (Submodule.mem_iSup_of_mem i huU)
          have := congrArg U.quotMap hzero
          rw [map_add, map_add, hu0, zero_add, map_zero] at this
          exact this
        have hqY_mem : U.quotMap y ∈ froz.Ystar.piece i := by rw [← hLY.1 i]; exact ⟨y, hy_mem, rfl⟩
        have hqM_mem : U.quotMap l ∈ M.piece i := by rw [← hLM.1 i]; exact ⟨l, hlM, rfl⟩
        have hqY_zero : U.quotMap y = 0 := by
          have hbot : U.quotMap y ∈ froz.Ystar.piece i ⊓ M.piece i :=
            ⟨hqY_mem, (eq_neg_of_add_eq_zero_left hq0) ▸ Submodule.neg_mem _ hqM_mem⟩
          rwa [hDisjM i, Submodule.mem_bot] at hbot
        have hc0 : c = 0 := by
          let cFull : Fin mY →₀ K := c.mapDomain Subtype.val
          have hsum_full : cFull.sum (fun j a => a • U.quotMap (bY.poly j)) = 0 := by
            rw [Finsupp.sum_mapDomain_index (by simp) (fun _ _ _ => add_smul _ _ _)]
            simpa [y, Finsupp.sum, map_sum, map_smul] using hqY_zero
          have hcf0 : cFull = 0 := (linearIndependent_iff.mp bY.linIndep) cFull hsum_full
          ext j
          have hcfj : cFull j.val = 0 := congrArg (fun f : Fin mY →₀ K => f j.val) hcf0
          have happ : cFull j.val = c j := by
            rw [show cFull = c.mapDomain Subtype.val from rfl, Finsupp.mapDomain_apply, Finsupp.sum]
            rw [Finset.sum_eq_single j]
            · simp
            · intro j' _ hne; exact Finsupp.single_eq_of_ne (fun h => hne (Subtype.ext h.symm))
            · intro hj; simp [Finsupp.notMem_support_iff.mp hj]
          exact happ.symm.trans hcfj
        have hy0 : y = 0 := by simp [y, hc0]
        have hul0 : u + l = 0 := by simpa [hy0] using hzero
        apply hF0
        simp only [hc0, Finsupp.sum_zero_index, add_zero]
        change MvPolynomial.rename Fin.castSucc u + MvPolynomial.rename Fin.castSucc l = 0
        rw [← map_add, hul0, map_zero]
      -- Transfer `HasCollapse` through `evalZeroHom K N`!
      have hcol0 : HasCollapse (i.val + 1) (strengthPlusNorm G (U'.sup L_all).dimSeq i) (u + y + l) := by
        rcases hcol with ⟨G_col, degG, hdegG, hmem⟩
        refine ⟨fun j => evalZeroHom K N (G_col j), degG,
          fun j => ⟨(hdegG j).1, (hdegG j).2.1, evalZeroHom_isHomogeneous (hdegG j).2.2⟩, ?_⟩
        rw [← hev_F]
        rw [Ideal.mem_span_range_iff_exists_fun] at hmem ⊢
        rcases hmem with ⟨A, hA⟩
        refine ⟨fun j => evalZeroHom K N (A j), ?_⟩
        dsimp only [AlgHom.toLinearMap_apply] at hA
        rw [← hA, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact (map_mul (evalZeroHom K N) (A j) (G_col j)).symm
      have ht_le : strengthPlusNorm G (U'.sup L_all).dimSeq i ≤
          B0 (U.sup (L_Ystar.sup L_M)).dimSeq i := by
        rw [hdim_U'_Lall]
        exact hLift_B0 (U.sup (L_Ystar.sup L_M)).dimSeq i
      have hstr_i := isStrongSubspace_mono ht_le (hUZ_strong i)
      exact hstr_i.2 (u + y + l) hF0_mem hF0_ne hcol0
  have hVall_str : V_all.IsLiftedStrong G :=
    isLiftedStrong_of_single_lift hG_asc L_all hLall_map hLall_dim hU'_Lall_strong
  have hVs_str : ∀ s : Fin β, (V_s s).IsLiftedStrong μStar := fun s =>
    quotGradedSubspace_isLiftedStrong_mono (strengthLe_max_left μStar B_base)
      (isLiftedStrong_of_le (W := V_all) hG_asc
        (fun i => sup_le_sup_left (le_iSup (fun t => (X' t).piece i) s) (Z1.piece i))
        hVall_str)
  exact ⟨hVall_str, hVs_str⟩

/-- Helper 4 for Lemma 6.2: Anchor membership `ψ(H_s) ∈ K[V_s(θ)]_d \ (z₁)` and pairwise
non-association in `R'_θ`. -/
private lemma anchor_props_of_frozen {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e k d β mY : ℕ} (hN : 1 ≤ N) (hd : 2 ≤ d) (hde : d ≤ e)
    {B0 : StrengthFn e} (hB0_AH : IsAHSufficient e B0)
    {U : GradedSubspace K N e} {C : QuotCircuit U k d} {YbarMax ZbarMax : Fin e → ℕ}
    (froz : FrozenOutcome C β B0 YbarMax ZbarMax)
    (bY : BasisLift froz.Ystar mY)
    (hDiff_nid : ∀ s₁ s₂ : Fin β, s₁ ≠ s₂ → ∀ c : K, froz.H s₁ - c • froz.H s₂ ∉ froz.Ystar.ideal)
    (θ : Fin mY → K)
    (hU'_strong : (gradedQuotSpace U bY θ).IsStrong B0) :
    let U' := gradedQuotSpace U bY θ
    let ψ := gradedQuotMap U bY θ
    let z₁ := gradedQuotVar U bY θ
    let Z1 := z1Subspace U bY θ
    let X' : Fin β → QuotGradedSubspace U' := fun s => mapQuotSubspace U bY θ (froz.X s)
    let V_s : Fin β → QuotGradedSubspace U' := fun s => Z1.sup (X' s)
    (∀ s, ψ (froz.H s) ∈ (V_s s).subalgebra ∧ IsQuotForm U' d (ψ (froz.H s)) ∧ ¬ (z₁ ∣ ψ (froz.H s))) ∧
    (∀ s₁ s₂, s₁ ≠ s₂ → ¬ Associated (ψ (froz.H s₁)) (ψ (froz.H s₂))) := by
  let U' := gradedQuotSpace U bY θ
  have : IsDomain U'.quotRing := (hB0_AH.2 K (N + 1) (by omega) U' hU'_strong).2.1
  let ψ := gradedQuotMap U bY θ
  let z₁ := gradedQuotVar U bY θ
  let Z1 := z1Subspace U bY θ
  let X' : Fin β → QuotGradedSubspace U' := fun s => mapQuotSubspace U bY θ (froz.X s)
  let V_s : Fin β → QuotGradedSubspace U' := fun s => Z1.sup (X' s)
  have hz1_mem : ∀ s : Fin β, z₁ ∈ (V_s s).subalgebra := fun s => by
    refine Algebra.subset_adjoin ?_
    change z₁ ∈ (V_s s).toSubmodule
    refine Submodule.mem_iSup_of_mem ⟨0, by omega⟩ (Submodule.mem_sup_left ?_)
    change z₁ ∈ Z1.piece ⟨0, by omega⟩
    simp only [Z1, z1Subspace, ↓reduceIte]
    exact Submodule.subset_span (Set.mem_singleton z₁)
  have hY_mem_Vs : ∀ (s : Fin β) (j : Fin mY), ψ (U.quotMap (bY.poly j)) ∈ (V_s s).subalgebra := by
    intro s j
    have hrel : U'.quotMap (MvPolynomial.rename Fin.castSucc (bY.poly j) -
        MvPolynomial.C (θ j) * (MvPolynomial.X (Fin.last N)) ^ ((bY.deg j).val + 1)) = 0 := by
      rw [GradedSubspace.quotMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      refine Ideal.subset_span (Submodule.mem_iSup_of_mem (bY.deg j) (Submodule.mem_sup_right ?_))
      exact Submodule.subset_span ⟨j, rfl, rfl⟩
    have heq : ψ (U.quotMap (bY.poly j)) = (θ j) • z₁ ^ ((bY.deg j).val + 1) := by
      change U'.quotMap (MvPolynomial.rename Fin.castSucc (bY.poly j)) = _
      rw [map_sub, ← MvPolynomial.smul_eq_C_mul, map_smul, map_pow] at hrel
      simpa [z₁, gradedQuotVar, sub_eq_zero] using hrel
    rw [heq]
    exact Subalgebra.smul_mem _ (pow_mem (hz1_mem s) _) (θ j)
  refine ⟨fun s => ⟨?_, ?_, ?_⟩, ?_⟩
  · -- `ψ (froz.H s) ∈ (V_s s).subalgebra`
    have hsub : (froz.Ystar.sup (froz.X s)).subalgebra ≤ (V_s s).subalgebra.comap ψ := by
      rw [QuotGradedSubspace.subalgebra, Algebra.adjoin_le_iff]
      intro r hr
      change ψ r ∈ (V_s s).subalgebra
      change r ∈ (froz.Ystar.sup (froz.X s)).toSubmodule at hr
      rw [QuotGradedSubspace.toSubmodule, QuotGradedSubspace.sup, iSup_sup_eq, Submodule.mem_sup] at hr
      rcases hr with ⟨y, hy, x, hx, rfl⟩
      rw [map_add]
      refine add_mem ?_ ?_
      · change y ∈ froz.Ystar.toSubmodule at hy
        rw [← bY.span_eq] at hy
        refine Submodule.span_induction (p := fun w _ => ψ w ∈ (V_s s).subalgebra)
          (by rintro _ ⟨j, rfl⟩; exact hY_mem_Vs s j)
          (by rw [map_zero]; exact Subalgebra.zero_mem _)
          (fun _ _ _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
          (fun c _ _ hb => by rw [map_smul]; exact Subalgebra.smul_mem _ hb c) hy
      · refine Algebra.subset_adjoin ?_
        change ψ x ∈ (V_s s).toSubmodule
        refine Submodule.iSup_induction (motive := fun w => ψ w ∈ (V_s s).toSubmodule)
          (p := (froz.X s).piece) hx ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
          (fun _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
        intro i w hw
        exact Submodule.mem_iSup_of_mem i (Submodule.mem_sup_right ⟨w, hw, rfl⟩)
    exact hsub (froz.hH_mem s)
  · -- `IsQuotForm U' d (ψ (froz.H s))`
    rcases (froz.hH_bad s).2.1 with ⟨F, hF, hFeq⟩
    refine ⟨MvPolynomial.rename Fin.castSucc F, MvPolynomial.IsHomogeneous.rename_isHomogeneous hF, ?_⟩
    rw [← hFeq]
    rfl
  · -- `¬ (z₁ ∣ ψ (froz.H s))`
    rintro ⟨r, hr⟩
    have hq : Ideal.Quotient.mk froz.Ystar.ideal (froz.H s) = 0 := by
      rw [← quotModZ1_gradedQuotMap U bY θ (froz.H s),
        show gradedQuotMap U bY θ (froz.H s) = ψ (froz.H s) from rfl,
        hr, map_mul, quotModZ1_z1]
      exact zero_mul (quotModZ1 U bY θ r)
    exact (froz.hH_bad s).2.2.1 (Ideal.Quotient.eq_zero_iff_mem.mp hq)
  · -- Pairwise non-association
    intro s₁ s₂ hne hass
    rcases hass.symm with ⟨u, hu⟩
    rcases (isUnit_quotRing_iff U' u.val).mp u.isUnit with ⟨c, _, hc⟩
    have hEq : ψ (froz.H s₁) = c • ψ (froz.H s₂) := by
      rw [Algebra.smul_def c (ψ (froz.H s₂)), mul_comm, hc, hu]
    have hq : Ideal.Quotient.mk froz.Ystar.ideal (froz.H s₁ - c • froz.H s₂) = 0 := by
      change Ideal.Quotient.mkₐ K froz.Ystar.ideal (froz.H s₁ - c • froz.H s₂) = 0
      rw [map_sub, map_smul]
      change Ideal.Quotient.mk froz.Ystar.ideal (froz.H s₁) -
        c • Ideal.Quotient.mk froz.Ystar.ideal (froz.H s₂) = 0
      rw [← quotModZ1_gradedQuotMap U bY θ (froz.H s₁),
        ← quotModZ1_gradedQuotMap U bY θ (froz.H s₂),
        show gradedQuotMap U bY θ (froz.H s₁) = ψ (froz.H s₁) from rfl,
        show gradedQuotMap U bY θ (froz.H s₂) = ψ (froz.H s₂) from rfl,
        hEq, map_smul, sub_self]
    exact hDiff_nid s₁ s₂ hne c (Ideal.Quotient.eq_zero_iff_mem.mp hq)

/-- **Lemma 6.2 (Lifted-Strength Transfer Across `ψ_{Y*, θ}`)**: For every `θ : Fin mY → K`,
`V_all(θ) = K·z₁ ⊕ ⨁_s ψ(X_s)` is direct, `max(μStar, B_base)`-lifted strong over `U'_θ`, each
`V_s(θ) = K·z₁ ⊕ ψ(X_s)` is `μStar`-lifted strong, `H̃_s = ψ(H_s) ∈ K[V_s(θ)]_d \ (z₁)` are
pairwise non-associate, and for Zariski-general `θ` all `H̃_s` are irreducible in `R'_θ`. -/
theorem lifted_strength_transfer {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e k d β mY : ℕ} (hN : 1 ≤ N) (hd : 2 ≤ d) (hde : d ≤ e)
    (hOS24 : OS24Theorem) {B μStar B_base B0 : StrengthFn e}
    (hB : IsAHSufficient e B) (hμStar : IsAscending μStar) (hBbase : IsAscending B_base)
    (hB0_asc : IsAscending B0)
    (hB_B0 : strengthLe B B0)
    (hLift_B0 : strengthLe (strengthTrans (strengthPlusNorm (strengthMax μStar B_base)) (degBasisVec e 1)) B0)
    {U : GradedSubspace K N e} {C : QuotCircuit U k d} {YbarMax ZbarMax : Fin e → ℕ}
    (froz : FrozenOutcome C β B0 YbarMax ZbarMax)
    (bY : BasisLift froz.Ystar mY) :
    (∀ θ : Fin mY → K,
      let U' := gradedQuotSpace U bY θ
      let ψ := gradedQuotMap U bY θ
      let z₁ := gradedQuotVar U bY θ
      let Z1 := z1Subspace U bY θ
      let X' : Fin β → QuotGradedSubspace U' := fun s => mapQuotSubspace U bY θ (froz.X s)
      let V_all : QuotGradedSubspace U' := Z1.sup (quotSupFamily X')
      let V_s : Fin β → QuotGradedSubspace U' := fun s => Z1.sup (X' s)
      U'.IsStrong B0 ∧
      (∀ i, U'.dimSeq i = U.dimSeq i + froz.Ystar.dimSeq i) ∧
      Prime z₁ ∧
      (∀ i, Z1.piece i ⊓ (⨆ s, (X' s).piece i) = ⊥) ∧
      (∀ i, iSupIndep (fun s => (X' s).piece i)) ∧
      (∀ s i, (X' s).dimSeq i = (froz.X s).dimSeq i) ∧
      (∀ i, Z1.dimSeq i = degBasisVec e 1 i) ∧
      V_all.IsLiftedStrong (strengthMax μStar B_base) ∧
      (∀ s, (V_s s).IsLiftedStrong μStar) ∧
      vecLe V_all.dimSeq (vecAdd (degBasisVec e 1) ZbarMax) ∧
      (∀ s, ψ (froz.H s) ∈ (V_s s).subalgebra ∧ IsQuotForm U' d (ψ (froz.H s)) ∧ ¬ (z₁ ∣ ψ (froz.H s))) ∧
      (∀ s₁ s₂, s₁ ≠ s₂ → ¬ Associated (ψ (froz.H s₁)) (ψ (froz.H s₂)))) ∧
    (ForGeneral K mY fun θ => ∀ s : Fin β, Irreducible (gradedQuotMap U bY θ (froz.H s))) := by
  classical
  -- Part 2 (ForGeneral irreducibility of all `H̃_s`) is immediate from `froz.hH_bad`!
  have hGenIrred : ForGeneral K mY fun θ => ∀ s : Fin β, Irreducible (gradedQuotMap U bY θ (froz.H s)) := by
    have h1 := forGeneral_finset_all (Finset.univ : Finset (Fin β))
      (fun s θ => Irreducible (gradedQuotMap U bY θ (froz.H s)))
      (fun s _ => (froz.hH_bad s).2.2.2 mY bY)
    rcases h1 with ⟨g, hg, h⟩
    exact ⟨g, hg, fun θ hθ s => h θ hθ s (Finset.mem_univ s)⟩
  have hB0_AH : IsAHSufficient e B0 := isAHSufficient_of_le hB hB0_asc hB_B0
  rcases frozen_ideal_disjoint_and_anchor_diff hN hd hde hB0_AH froz bY with
    ⟨hM_disj_ideal, hDiff_nid⟩
  refine ⟨fun θ => ?_, hGenIrred⟩
  rcases quot_disjoint_of_frozen hN hd hde hOS24 hB0_AH froz bY hM_disj_ideal θ with
    ⟨hU'_strong, hU'_dim, hz1_prime, hZ1_disj, hX'_indep, hX'_dim, hZ1_dim, hVall_dim⟩
  rcases single_lift_strong_of_frozen hμStar hBbase hLift_B0 froz bY hM_disj_ideal θ
      hU'_dim hZ1_disj hZ1_dim with
    ⟨hVall_str, hVs_str⟩
  rcases anchor_props_of_frozen hN hd hde hB0_AH froz bY hDiff_nid θ hU'_strong with
    ⟨hAnc_mem, hAnc_na⟩
  exact ⟨hU'_strong, hU'_dim, hz1_prime, hZ1_disj, hX'_indep, hX'_dim, hZ1_dim,
    hVall_str, hVs_str, hVall_dim, hAnc_mem, hAnc_na⟩

end LiftedStrengthTransfer

end Depth4RankBound
