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
public import BoundedStrength
public import BoundedStrengthCaseB

/-!
# BoundedStrengthClosure: Branches A, B, C & Bounded-Strength Theorem `ℬ𝒮(k, d)` (`§5.2`, `§6.3`)

Formalizes the top-level bounded-strength closure `ℬ𝒮(k, d)` for `2 ≤ d ≤ 3`, `3 ≤ k`, `d ≤ e`,
and `1 ≤ s0`:
- `bs_pushforward_simplify`: pushes `C` forward along `ψ = gradedQuotMap U bY θ` when all proper
  nonempty sub-sums stay nonzero and distinct representatives in `ℐ_C` stay coprime away from `z₁`,
  then simplifies via `Reduction.gcd_simplify_circuit` (`Lemma 1.5`) while preserving `s0`-collapses
  and keeping irreducible non-`z₁`-divisible anchors inside `C'.irredSet`.
- `bs_branch_B_span_le`: bounds `finrank K (span K (ψ '' ℱ_ij))` by `(D_0 + d + 1).choose d` at
  any general `θ` where the non-`z₁` symmetric difference span has dimension `≤ D_0`, via
  `Reduction.multiplicity_transfer`, `BoundedStrength.bs_form_prod_of_irred_factors`, and
  `FrozenAndClosure.finrank_span_products_le`.
- `bs_branch_C_contradiction`: derives a contradiction in Branch C (`§6.3`) via Theorem 6.7
  (`BoundedStrengthCaseB.unified_pairwise_dichotomy`), pigeonhole over `β = k.choose 2 * C_bad + 1`
  anchors, `BoundedStrength.bs_exists_subalgebra_poly_rep`, `ForGeneralOn` intersection on `Z(H)`,
  and `PseudoDistance.surviving_minimal_subcircuit` (`Lemma 3.6`).
- `bounded_strength_theorem`: assembles `BoundedStrengthBound k d e s0` via
  `Regularization.pointwise_criterion` (`Lemma 3.4`), `FrozenAndClosure.frozen_output_termination`
  (`Proposition 5.2`), `FrozenAndClosure.lifted_strength_transfer` (`Lemma 6.2`), and Branches A, B,
  and C (`PseudoDistance.general_quotient_degree_drop`, `StrongQuotients.eval_lifting_general`,
  `PseudoDistance.general_quotient_merge`, `bs_branch_C_contradiction`).
-/

@[expose] public section

namespace Depth4RankBound

/-! ## 1. Small Algebraic and Combinatorial Helpers -/

private lemma symmDiffSet_comm {R : Type*} [CommMonoid R] (T₁ T₂ : R) :
    symmDiffSet T₁ T₂ = symmDiffSet T₂ T₁ := by
  ext q
  simp only [symmDiffSet, Set.mem_ofPred_eq]
  exact and_congr_right fun _ => exists_congr fun _ => not_congr Iff.comm

private lemma quotGradedSubspace_bot_sup {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} (W : QuotGradedSubspace U) :
    (QuotGradedSubspace.bot U).sup W = W := by
  cases W
  simp [QuotGradedSubspace.sup, QuotGradedSubspace.bot]

private lemma quotGradedSubspace_bot_dimSeq {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) :
    (QuotGradedSubspace.bot U).dimSeq = fun _ => 0 := by
  ext l
  change Module.finrank K (⊥ : Submodule K U.quotRing) = 0
  exact finrank_bot K U.quotRing

private lemma quotGradedSubspace_piece_fd {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} (V : QuotGradedSubspace U) (l : Fin e) :
    FiniteDimensional K (V.piece l) := by
  rcases exists_basisLift U V with ⟨m, b, _⟩
  have hfd_tot : FiniteDimensional K (⨆ i : Fin e, V.piece i : Submodule K U.quotRing) := by
    change FiniteDimensional K V.toSubmodule
    rw [← b.span_eq]
    exact FiniteDimensional.span_of_finite K (Set.finite_range _)
  exact Submodule.finiteDimensional_of_le (le_iSup V.piece l)

private lemma finset_lt_pairs_card_le (k : ℕ) :
    (Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2).card ≤ k.choose 2 := by
  classical
  let pairs := Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2
  let f : Fin k × Fin k → Finset (Fin k) := fun p => ({p.1, p.2} : Finset (Fin k))
  have hinj : Set.InjOn f (pairs : Set (Fin k × Fin k)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
    have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
    have hmem1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin k)) := by
      change p₁.1 ∈ f p₂; rw [← heq]; simp [f]
    have hmem2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin k)) := by
      change p₁.2 ∈ f p₂; rw [← heq]; simp [f]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    rcases hmem1 with h11 | h12 <;> rcases hmem2 with h21 | h22
    · exfalso; rw [h11, h21] at h1; exact lt_irrefl _ h1
    · exact Prod.ext h11 h22
    · exfalso; rw [h12, h21] at h1; exact lt_asymm h1 h2
    · exfalso; rw [h12, h22] at h1; exact lt_irrefl _ h1
  have hsub : pairs.image f ⊆ (Finset.univ : Finset (Fin k)).powersetCard 2 := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨p, hp, rfl⟩
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hlt)⟩
  calc pairs.card
      = (pairs.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.univ : Finset (Fin k)).powersetCard 2).card := Finset.card_le_card hsub
    _ = k.choose 2 := by simp [Finset.card_powersetCard]

private lemma vecAdd_zero_right {e : ℕ} (δ : Fin e → ℕ) :
    vecAdd δ (fun _ => 0) = δ := by
  ext i; simp [vecAdd]

private lemma isQuotForm_zero_elt {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) (m : ℕ) : IsQuotForm U m (0 : U.quotRing) :=
  ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, map_zero _⟩

private lemma strengthLe_trans {e : ℕ} {B₁ B₂ B₃ : StrengthFn e}
    (h12 : strengthLe B₁ B₂) (h23 : strengthLe B₂ B₃) : strengthLe B₁ B₃ :=
  fun δ i => le_trans (h12 δ i) (h23 δ i)

private lemma strengthLe_refl {e : ℕ} (B : StrengthFn e) : strengthLe B B :=
  fun _ _ => le_rfl

/-! ## 2. Pushforward and GCD Simplification (`bs_pushforward_simplify`) -/

/-- Pushing a `QuotCircuit U k d` forward along `ψ = gradedQuotMap U bY θ` when every nonempty
proper sub-sum stays nonzero, then simplifying via `gcd_simplify_circuit`. -/
private lemma bs_pushforward_simplify {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e k d s0 mY : ℕ} (hk : 3 ≤ k) (_hd : 2 ≤ d)
    {U : GradedSubspace K N e} {Ystar : QuotGradedSubspace U} (bY : BasisLift Ystar mY)
    (θ : Fin mY → K)
    [IsDomain U.quotRing] [UniqueFactorizationMonoid U.quotRing]
    [IsDomain (gradedQuotSpace U bY θ).quotRing]
    [UniqueFactorizationMonoid (gradedQuotSpace U bY θ).quotRing]
    (C : QuotCircuit U k d) (hSimple : C.IsSimple) (_hMin : C.IsMinimal) (hEval : C.eval = 0)
    (hCol : ∀ F ∈ C.irredSet, IsQuotForm U d F → HasQuotCollapse U d s0 F)
    (ℐ_C : Finset U.quotRing)
    (_hℐ_sub : ∀ q ∈ ℐ_C, q ∈ C.irredSet)
    (_hℐ_na : ∀ q₁ ∈ ℐ_C, ∀ q₂ ∈ ℐ_C, q₁ ≠ q₂ → ¬ Associated q₁ q₂)
    (hℐ_cov : ∀ q ∈ C.irredSet, ∃ q' ∈ ℐ_C, Associated q q')
    (_hF_nz : ∀ F ∈ ℐ_C, gradedQuotMap U bY θ F ≠ 0)
    (hSub_nz : ∀ S : Finset (Fin k), S.Nonempty → S ≠ Finset.univ →
      gradedQuotMap U bY θ (∑ l ∈ S, C.term l) ≠ 0)
    (hCoprime : ∀ F₁ ∈ ℐ_C, ∀ F₂ ∈ ℐ_C, F₁ ≠ F₂ →
      ∀ q : (gradedQuotSpace U bY θ).quotRing, Irreducible q →
        q ∣ gradedQuotMap U bY θ F₁ → q ∣ gradedQuotMap U bY θ F₂ →
        Associated q (gradedQuotVar U bY θ)) :
    let U' := gradedQuotSpace U bY θ
    let ψ := gradedQuotMap U bY θ
    let z₁ := gradedQuotVar U bY θ
    ∃ (C' : QuotCircuit U' k d) (G : U'.quotRing),
      G ≠ 0 ∧ C'.IsSimple ∧ C'.IsMinimal ∧ C'.eval = 0 ∧
      (∀ l : Fin k, G * C'.term l = ψ (C.term l)) ∧
      (∀ i j : Fin k, symmDiffSet (C'.term i) (C'.term j) = symmDiffSet (ψ (C.term i)) (ψ (C.term j))) ∧
      (∀ F' ∈ C'.irredSet, IsQuotForm U' d F' → HasQuotCollapse U' d s0 F') ∧
      (∀ H ∈ C.irredSet, Irreducible (ψ H) → ¬ z₁ ∣ ψ H → ψ H ∈ C'.irredSet) := by
  classical
  dsimp only
  let U' := gradedQuotSpace U bY θ
  let ψ := gradedQuotMap U bY θ
  let z₁ := gradedQuotVar U bY θ
  -- Every single gate stays nonzero under `ψ` because `{l}` is nonempty and proper (`3 ≤ k`).
  have hterm_ψ_nz : ∀ l : Fin k, ψ (C.term l) ≠ 0 := by
    intro l
    have hne : ({l} : Finset (Fin k)) ≠ Finset.univ := by
      intro heq
      have hcard := congrArg Finset.card heq
      simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    simpa [Finset.sum_singleton] using hSub_nz {l} (Finset.singleton_nonempty l) hne
  have hterm_nz : ∀ l : Fin k, C.term l ≠ 0 := fun l h0 =>
    hterm_ψ_nz l (by rw [h0, map_zero])
  -- Push the raw circuit `C` forward along `ψ`.
  let C_raw : QuotCircuit U' k d :=
    { factors := fun l => (C.factors l).map ψ
      factor_ne_zero := fun l p' hp' => by
        rcases List.mem_map.mp hp' with ⟨p, hp, rfl⟩
        intro h0
        apply hterm_ψ_nz l
        rw [QuotCircuit.term, map_list_prod]
        exact List.prod_eq_zero (List.mem_map.mpr ⟨p, hp, h0⟩)
      factor_homog := fun l p' hp' => by
        rcases List.mem_map.mp hp' with ⟨p, hp, rfl⟩
        rcases C.factor_homog l p hp with ⟨dp, hdp, hphom⟩
        exact ⟨dp, hdp, bs_gradedQuotMap_isQuotForm U bY θ hphom⟩ }
  have hraw_term : ∀ l : Fin k, C_raw.term l = ψ (C.term l) := by
    intro l
    simp only [C_raw, QuotCircuit.term, map_list_prod]
  have hraw_min : C_raw.IsMinimal := by
    intro S hSne hSnu
    have hsum : ∑ l ∈ S, C_raw.term l = ψ (∑ l ∈ S, C.term l) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun l _ => hraw_term l
    rw [hsum]
    exact hSub_nz S hSne hSnu
  have hraw_eval : C_raw.eval = 0 := by
    simp only [QuotCircuit.eval, hraw_term, ← map_sum]
    change ψ C.eval = 0
    rw [hEval, map_zero]
  -- Simplify `C_raw` by `gcd_simplify_circuit`.
  rcases gcd_simplify_circuit (by omega : 2 ≤ k) C_raw hraw_min hraw_eval with
    ⟨C', G, hG_ne, hC'_simple, hC'_min, hC'_eval, hC'_mul, hC'_sd, _⟩
  have hC'_mul' : ∀ l : Fin k, G * C'.term l = ψ (C.term l) := fun l =>
    (hC'_mul l).trans (hraw_term l)
  have hC'_sd' : ∀ i j : Fin k,
      symmDiffSet (C'.term i) (C'.term j) = symmDiffSet (ψ (C.term i)) (ψ (C.term j)) :=
    fun i j => by rw [hC'_sd i j, hraw_term i, hraw_term j]
  -- Helper: any prime `q ∈ U'.quotRing` dividing `ψ (C.term l)` divides `ψ F` for some `F ∈ C.irredSet`
  -- with `F ∣ C.term l`.
  have hprime_dvd_factor : ∀ (l : Fin k) (q : U'.quotRing), Prime q → q ∣ ψ (C.term l) →
      ∃ F : U.quotRing, Irreducible F ∧ F ∣ C.term l ∧ q ∣ ψ F := by
    intro l q hq_p hq_dvd
    have hfac_ass : Associated (UniqueFactorizationMonoid.factors (C.term l)).prod (C.term l) :=
      UniqueFactorizationMonoid.factors_prod (hterm_nz l)
    rcases hfac_ass with ⟨u, hu⟩
    let L : List U.quotRing := (UniqueFactorizationMonoid.factors (C.term l)).toList
    have hL_prod : L.prod = (UniqueFactorizationMonoid.factors (C.term l)).prod :=
      Multiset.prod_toList _
    have hψu : IsUnit (ψ (u : U.quotRing)) := u.isUnit.map ψ
    have hq_prod : q ∣ (L.map ψ).prod := by
      rw [← map_list_prod]
      have hmul : ψ L.prod * ψ (u : U.quotRing) = ψ (C.term l) := by
        rw [← map_mul, hL_prod, hu]
      rw [← hmul] at hq_dvd
      exact (hq_p.dvd_or_dvd hq_dvd).resolve_right fun hdu => hq_p.not_isUnit (isUnit_of_dvd_unit hdu hψu)
    rcases bs_prime_dvd_list_prod hq_p hq_prod with ⟨x, hx_mem, hqx⟩
    rcases List.mem_map.mp hx_mem with ⟨F, hF_mem, rfl⟩
    have hF_fac : F ∈ UniqueFactorizationMonoid.factors (C.term l) :=
      (Multiset.mem_toList (s := UniqueFactorizationMonoid.factors (C.term l))).mp hF_mem
    have hF_irr : Irreducible F := UniqueFactorizationMonoid.irreducible_of_factor _ hF_fac
    have hF_dvd : F ∣ C.term l := by
      rw [← hu, ← hL_prod]
      exact dvd_mul_of_dvd_left (List.dvd_prod hF_mem) _
    exact ⟨F, hF_irr, hF_dvd, hqx⟩
  -- Collapse preservation for degree-`d` irreducible factors of `C'`.
  have hC'_col : ∀ F' ∈ C'.irredSet, IsQuotForm U' d F' → HasQuotCollapse U' d s0 F' := by
    intro F' hF'_mem hF'_hom
    rcases hF'_mem with ⟨hF'_irr, l, hF'_dvd_C'⟩
    have hF'_p : Prime F' := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF'_irr
    have hF'_dvd_ψ : F' ∣ ψ (C.term l) := by
      rw [← hC'_mul' l]
      exact dvd_mul_of_dvd_right hF'_dvd_C' G
    rcases hprime_dvd_factor l F' hF'_p hF'_dvd_ψ with ⟨F, hF_irr, hF_dvd_l, hF'_dvd_ψF⟩
    have hF_in : F ∈ C.irredSet := ⟨hF_irr, l, hF_dvd_l⟩
    rcases bs_irred_deg_of_dvd_term C hF_in with ⟨dF, _, hdF_le, hF_hom⟩
    have hψF_ne : ψ F ≠ 0 := by
      intro h0
      apply hterm_ψ_nz l
      rcases hF_dvd_l with ⟨r, hr⟩
      rw [hr, map_mul, h0, zero_mul]
    have hψF_hom : IsQuotForm U' dF (ψ F) := bs_gradedQuotMap_isQuotForm U bY θ hF_hom
    rcases isQuotForm_of_dvd U' hψF_hom hψF_ne hF'_dvd_ψF with ⟨d', hd'_le, hF'_hom'⟩
    have hd'_eq : d' = d := by
      by_contra hne
      exact hF'_irr.ne_zero (isQuotForm_eq_zero_of_ne U' hne hF'_hom' hF'_hom)
    have hdF_eq : dF = d := by omega
    subst dF
    -- Show `Associated F' (ψ F)` by degree comparison of the cofactor `r`.
    rcases hF'_dvd_ψF with ⟨r, hr⟩
    have hr_ne : r ≠ 0 := fun h0 => hψF_ne (by rw [hr, h0, mul_zero])
    have hr_dvd : r ∣ ψ F := ⟨F', by rw [hr, mul_comm]⟩
    rcases isQuotForm_of_dvd U' hψF_hom hψF_ne hr_dvd with ⟨dr, _, hr_hom⟩
    have hmul_hom : IsQuotForm U' (d + dr) (ψ F) := by
      rw [hr]; exact bs_isQuotForm_mul hF'_hom hr_hom
    have hdr_eq : d + dr = d := by
      by_contra hne
      exact hψF_ne (isQuotForm_eq_zero_of_ne U' hne hmul_hom hψF_hom)
    have hdr0 : dr = 0 := by omega
    subst dr
    rcases (isQuotForm_zero_iff U' r).mp hr_hom with ⟨c, hc⟩
    have hc_ne : c ≠ 0 := fun h0 => hr_ne (by rw [← hc, h0, map_zero])
    have hr_unit : IsUnit r := (isUnit_quotRing_iff U' r).mpr ⟨c, hc_ne, hc⟩
    -- Project the `s0`-collapse of `F` in `U` along `ψ`.
    rcases hCol F hF_in hF_hom with ⟨Gcol, degG, hGcol_deg, hF_span⟩
    refine ⟨fun j => ψ (Gcol j), degG,
      fun j => ⟨(hGcol_deg j).1, (hGcol_deg j).2.1, bs_gradedQuotMap_isQuotForm U bY θ (hGcol_deg j).2.2⟩,
      ?_⟩
    have hψF_in : ψ F ∈ Ideal.span (Set.range fun j => ψ (Gcol j)) := by
      have hmap : ψ F ∈ (Ideal.span (Set.range Gcol)).map ψ.toRingHom :=
        Ideal.mem_map_of_mem ψ.toRingHom hF_span
      rw [Ideal.map_span, ← Set.range_comp] at hmap
      exact hmap
    rcases hr_unit with ⟨u, hu⟩
    have hF'_eq : F' = ψ F * (u⁻¹ : U'.quotRingˣ) := by
      rw [hr, ← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [hF'_eq]
    exact Ideal.mul_mem_right _ _ hψF_in
  -- Anchor survival: every `H ∈ C.irredSet` with `Irreducible (ψ H)` and `¬ z₁ ∣ ψ H` stays in `C'.irredSet`.
  have hAnchor_surv : ∀ H ∈ C.irredSet, Irreducible (ψ H) → ¬ z₁ ∣ ψ H → ψ H ∈ C'.irredSet := by
    intro H hH_mem hψH_irr hψH_nz1
    rcases hH_mem with ⟨hH_irr, l₁, hH_dvd_l₁⟩
    have hψH_p : Prime (ψ H) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hψH_irr
    have hndvd_G : ¬ ψ H ∣ G := by
      intro hdvd_G
      have hnotall : ∃ l₀ : Fin k, ¬ H ∣ C.term l₀ := by
        by_contra hall
        push Not at hall
        exact hH_irr.not_isUnit (hSimple H hall)
      rcases hnotall with ⟨l₀, hl₀⟩
      have hdvd_l₀ : ψ H ∣ ψ (C.term l₀) := by
        rw [← hC'_mul' l₀]
        exact dvd_mul_of_dvd_left hdvd_G _
      rcases hprime_dvd_factor l₀ (ψ H) hψH_p hdvd_l₀ with ⟨F, hF_irr, hF_dvd_l₀, hψH_dvd_ψF⟩
      rcases hℐ_cov H ⟨hH_irr, l₁, hH_dvd_l₁⟩ with ⟨H₀, hH₀_mem, hH_ass⟩
      rcases hℐ_cov F ⟨hF_irr, l₀, hF_dvd_l₀⟩ with ⟨F₀, hF₀_mem, hF_ass⟩
      have hH₀_ne_F₀ : H₀ ≠ F₀ := by
        intro heq
        subst heq
        have hHF : Associated H F := hH_ass.trans hF_ass.symm
        exact hl₀ (dvd_trans hHF.dvd hF_dvd_l₀)
      have hdvd_H₀ : ψ H ∣ ψ H₀ := (hH_ass.map ψ.toRingHom).dvd
      have hdvd_F₀ : ψ H ∣ ψ F₀ := dvd_trans hψH_dvd_ψF (hF_ass.map ψ.toRingHom).dvd
      have hass_z₁ : Associated (ψ H) z₁ :=
        hCoprime H₀ hH₀_mem F₀ hF₀_mem hH₀_ne_F₀ (ψ H) hψH_irr hdvd_H₀ hdvd_F₀
      exact hψH_nz1 hass_z₁.symm.dvd
    have hdvd_mul : ψ H ∣ G * C'.term l₁ := by
      rw [hC'_mul' l₁]
      exact map_dvd ψ hH_dvd_l₁
    have hdvd_C' : ψ H ∣ C'.term l₁ := (hψH_p.dvd_or_dvd hdvd_mul).resolve_left hndvd_G
    exact ⟨hψH_irr, l₁, hdvd_C'⟩
  exact ⟨C', G, hG_ne, hC'_simple, hC'_min, hC'_eval, hC'_mul', hC'_sd', hC'_col, hAnchor_surv⟩

/-! ## 3. Branch B Fiber Span Bound (`bs_branch_B_span_le`) -/

open Classical in
/-- At any general `θ` where `ℐ_C` stays nonzero and pairwise coprime away from `z₁` and the
non-`z₁` symmetric difference span has dimension `≤ D_0`, the image `ψ '' ℱ_ij` of
`ℱ_ij = ℐ_C ∩ (T_i △ T_j)` spans a subspace of dimension `≤ (D_0 + d + 1).choose d`. -/
private lemma bs_branch_B_span_le {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e k d mY D_0 : ℕ}
    {U : GradedSubspace K N e} {Ystar : QuotGradedSubspace U} (bY : BasisLift Ystar mY)
    (θ : Fin mY → K)
    [IsDomain U.quotRing] [UniqueFactorizationMonoid U.quotRing]
    [IsDomain (gradedQuotSpace U bY θ).quotRing]
    [UniqueFactorizationMonoid (gradedQuotSpace U bY θ).quotRing]
    (C : QuotCircuit U k d) (ℐ_C : Finset U.quotRing)
    (hℐ_sub : ∀ q ∈ ℐ_C, q ∈ C.irredSet)
    (hℐ_cov : ∀ q ∈ C.irredSet, ∃ q' ∈ ℐ_C, Associated q q')
    (hF_nz : ∀ F ∈ ℐ_C, gradedQuotMap U bY θ F ≠ 0)
    (hCoprime : ∀ F₁ ∈ ℐ_C, ∀ F₂ ∈ ℐ_C, F₁ ≠ F₂ →
      ∀ q : (gradedQuotSpace U bY θ).quotRing, Irreducible q →
        q ∣ gradedQuotMap U bY θ F₁ → q ∣ gradedQuotMap U bY θ F₂ →
        Associated q (gradedQuotVar U bY θ))
    {i j : Fin k}
    (hTi_nz : C.term i ≠ 0) (hTj_nz : C.term j ≠ 0)
    (hψTi_nz : gradedQuotMap U bY θ (C.term i) ≠ 0)
    (hψTj_nz : gradedQuotMap U bY θ (C.term j) ≠ 0)
    (hLe : Module.finrank K (Submodule.span K
      { q ∈ symmDiffSet (gradedQuotMap U bY θ (C.term i)) (gradedQuotMap U bY θ (C.term j)) |
        ¬ Associated q (gradedQuotVar U bY θ) }) ≤ D_0) :
    let ℱ_ij : Finset U.quotRing := ℐ_C.filter fun F => F ∈ symmDiffSet (C.term i) (C.term j)
    Module.finrank K
      (Submodule.span K ((gradedQuotMap U bY θ) '' (ℱ_ij : Set U.quotRing))) ≤
      (D_0 + d + 1).choose d := by
  classical
  dsimp only
  let U' := gradedQuotSpace U bY θ
  let ψ := gradedQuotMap U bY θ
  let z₁ := gradedQuotVar U bY θ
  let ℱ_ij : Finset U.quotRing := ℐ_C.filter fun F => F ∈ symmDiffSet (C.term i) (C.term j)
  let 𝒟 : Set U'.quotRing :=
    { q ∈ symmDiffSet (ψ (C.term i)) (ψ (C.term j)) | ¬ Associated q z₁ }
  let W_θ : Submodule K U'.quotRing :=
    Submodule.span K 𝒟 ⊔ Submodule.span K ({z₁} : Set U'.quotRing)
  have hfd_sd : FiniteDimensional K (Submodule.span K (symmDiffSet (ψ (C.term i)) (ψ (C.term j)))) :=
    bs_symmDiffSet_fd hψTi_nz hψTj_nz
  have hfd_𝒟 : FiniteDimensional K (Submodule.span K 𝒟) :=
    Submodule.finiteDimensional_of_le (Submodule.span_mono fun _ hq => hq.1)
  have hfd_z₁ : FiniteDimensional K (Submodule.span K ({z₁} : Set U'.quotRing)) :=
    FiniteDimensional.span_of_finite K (Set.finite_singleton z₁)
  have hfd_W : FiniteDimensional K W_θ := Submodule.finiteDimensional_sup _ _
  have hdim_z₁ : Module.finrank K (Submodule.span K ({z₁} : Set U'.quotRing)) ≤ 1 := by
    by_cases hz : z₁ = 0
    · rw [hz, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]; omega
    · rw [finrank_span_singleton hz]
  have hdim_W : Module.finrank K W_θ ≤ D_0 + 1 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K 𝒟)
      (Submodule.span K ({z₁} : Set U'.quotRing))
    have h𝒟_le : Module.finrank K (Submodule.span K 𝒟) ≤ D_0 := hLe
    have hW_eq : Module.finrank K W_θ =
        Module.finrank K ((Submodule.span K 𝒟 ⊔ Submodule.span K ({z₁} : Set U'.quotRing) :
          Submodule K U'.quotRing)) := rfl
    omega
  have hprod_each : ∀ f ∈ ψ '' (ℱ_ij : Set U.quotRing),
      ∃ L : List U'.quotRing, L.length ≤ d ∧ (∀ p ∈ L, p ∈ W_θ) ∧ L.prod = f := by
    rintro _ ⟨F, hF_mem, rfl⟩
    have hF_ℐ : F ∈ ℐ_C := (Finset.mem_filter.mp hF_mem).1
    have hF_sd : F ∈ symmDiffSet (C.term i) (C.term j) := (Finset.mem_filter.mp hF_mem).2
    rcases bs_irred_deg_of_dvd_term C (hℐ_sub F hF_ℐ) with ⟨dF, hdF1, hdFd, hF_hom⟩
    refine bs_form_prod_of_irred_factors hdF1 hdFd W_θ (hF_nz F hF_ℐ)
      (bs_gradedQuotMap_isQuotForm U bY θ hF_hom) ?_
    intro Q hQ_irr hQ_dvd
    by_cases hQz : Associated Q z₁
    · rcases hQz.symm with ⟨u, hu⟩
      rcases (isUnit_quotRing_iff U' (u : U'.quotRing)).mp u.isUnit with ⟨c, _, hc⟩
      have hQ_eq : Q = c • z₁ := by
        rw [← hu, ← hc, mul_comm, ← Algebra.smul_def]
      rw [hQ_eq]
      exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton z₁)))
    · have hQ_sd : Q ∈ symmDiffSet (ψ (C.term i)) (ψ (C.term j)) := by
        refine multiplicity_transfer (Q := (0 : U.quotRing)) ψ hTi_nz hTj_nz hψTi_nz hψTj_nz
          hF_sd hQ_irr hQ_dvd ?_
        intro F₂ hF₂_sd hF₂_na hQ_dvd₂
        have hF₂_in : F₂ ∈ C.irredSet := by
          rcases hF₂_sd with ⟨hF₂_irr, n, hn⟩
          refine ⟨hF₂_irr, ?_⟩
          by_cases hn0 : n = 0
          · subst hn0; simp at hn
          · have h1 : 1 ≤ n := by omega
            by_cases hd1 : F₂ ^ n ∣ C.term i
            · exact ⟨i, dvd_trans (dvd_pow_self F₂ hn0) hd1⟩
            · have hd2 : F₂ ^ n ∣ C.term j := by tauto
              exact ⟨j, dvd_trans (dvd_pow_self F₂ hn0) hd2⟩
        rcases hℐ_cov F₂ hF₂_in with ⟨F₂', hF₂'_ℐ, hF₂_ass⟩
        have hne : F ≠ F₂' := by
          intro heq
          subst heq
          exact hF₂_na hF₂_ass
        have hQ_dvd₂' : Q ∣ ψ F₂' := dvd_trans hQ_dvd₂ (hF₂_ass.map ψ.toRingHom).dvd
        exact hQz (hCoprime F hF_ℐ F₂' hF₂'_ℐ hne Q hQ_irr hQ_dvd hQ_dvd₂')
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨hQ_sd, hQz⟩)
  have hres := (finrank_span_products_le W_θ hdim_W (ψ '' (ℱ_ij : Set U.quotRing)) hprod_each).2
  simpa [add_assoc, add_comm, add_left_comm] using hres

/-! ## 4. Branch C Contradiction (`bs_branch_C_contradiction`) -/

/-- Branch C (`§6.3`): at a fixed general `θ_*` where `D_0 < finrank (span 𝒟_ij)` for every
`i < j`, Theorem 6.7 (`unified_pairwise_dichotomy`) + pigeonhole over `β = k.choose 2 * C_bad + 1`
anchors + hypersurface quotient on `Z(H_{s_*})` + `surviving_minimal_subcircuit` contradict the
inductive bound `MainQuotBound r d e` (`3 ≤ r < k`). -/
private lemma bs_branch_C_contradiction {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e k d s0 mY D'_target : ℕ}
    (hN : 1 ≤ N) (_hk : 3 ≤ k) (hd : 2 ≤ d) (hd3 : d ≤ 3) (hde : d ≤ e) (hs0 : 1 ≤ s0)
    (hOS24 : OS24Theorem) {B μStar B_base B0 : StrengthFn e}
    (hB : IsAHSufficient e B) (hμStar_asc : IsAscending μStar)
    (hB_le_μStar : strengthLe B μStar)
    (hBsharp_le_μStar : strengthLe (regH (strengthTrans B (degBasisVec e 1)) (vecLeDeg e d 2)) μStar)
    (hCol_le_Bbase : strengthLe (regH B (vecLtDeg e d (4 * s0))) B_base)
    (hReg1_le_Bbase : strengthLe (regH B (vecLeDeg e d 1)) B_base)
    (hB_le_B0 : strengthLe B B0)
    (μ_k : Fin k → StrengthFn e) (ξ_k : Fin k → ((Fin e → ℕ) → ℕ))
    (hξ_k_mono : ∀ r : Fin k, IsMonotoneRank (ξ_k r))
    (hμk_le_μStar : ∀ r : Fin k, strengthLe (μ_k r) μStar)
    (hMain_k : ∀ r : Fin k, 2 ≤ r.val →
      ∀ (K' : Type) [Field K'] [CharZero K'] [IsAlgClosed K'] (N' : ℕ), 1 ≤ N' →
        ∀ (U'' : GradedSubspace K' N' e) (C'' : QuotCircuit U'' r.val d),
          U''.IsStrong (μ_k r) → C''.IsSimple → C''.IsMinimal → C''.eval = 0 →
          FiniteDimensional K' (Submodule.span K' C''.irredSet) ∧
          Module.finrank K' (Submodule.span K' C''.irredSet) ≤ ξ_k r U''.dimSeq)
    {U : GradedSubspace K N e} {C : QuotCircuit U k d} {YbarMax ZbarMax : Fin e → ℕ}
    (hD'_target : ∀ r : Fin k,
      ξ_k r (vecAdd (vecAdd U.dimSeq YbarMax) (vecAdd (degBasisVec e 1) ZbarMax)) ≤ D'_target)
    (froz : FrozenOutcome C (k.choose 2 * (4 * s0 + cIB d) + 1) B0 YbarMax ZbarMax)
    (bY : BasisLift froz.Ystar mY)
    (θ : Fin mY → K)
    (hU'_B0 : (gradedQuotSpace U bY θ).IsStrong B0)
    (hU'_dim : ∀ l, (gradedQuotSpace U bY θ).dimSeq l = U.dimSeq l + froz.Ystar.dimSeq l)
    (hz1_prime : Prime (gradedQuotVar U bY θ))
    (hDisj : ∀ l, (z1Subspace U bY θ).piece l ⊓
      (⨆ s, (mapQuotSubspace U bY θ (froz.X s)).piece l) = ⊥)
    (hX'_indep : ∀ l, iSupIndep fun s => (mapQuotSubspace U bY θ (froz.X s)).piece l)
    (hVall_strong : ((z1Subspace U bY θ).sup
      (quotSupFamily fun s => mapQuotSubspace U bY θ (froz.X s))).IsLiftedStrong
      (strengthMax μStar B_base))
    (hVs_strong : ∀ s, ((z1Subspace U bY θ).sup
      (mapQuotSubspace U bY θ (froz.X s))).IsLiftedStrong μStar)
    (hVall_dim : vecLe ((z1Subspace U bY θ).sup
      (quotSupFamily fun s => mapQuotSubspace U bY θ (froz.X s))).dimSeq
      (vecAdd (degBasisVec e 1) ZbarMax))
    (hH_props : ∀ s,
      gradedQuotMap U bY θ (froz.H s) ∈
        ((z1Subspace U bY θ).sup (mapQuotSubspace U bY θ (froz.X s))).subalgebra ∧
      IsQuotForm (gradedQuotSpace U bY θ) d (gradedQuotMap U bY θ (froz.H s)) ∧
      ¬ gradedQuotVar U bY θ ∣ gradedQuotMap U bY θ (froz.H s))
    (hH_irred : ∀ s, Irreducible (gradedQuotMap U bY θ (froz.H s)))
    (C' : QuotCircuit (gradedQuotSpace U bY θ) k d)
    (hC'_simple : C'.IsSimple) (hC'_eval : C'.eval = 0)
    (hC'_col : ∀ F' ∈ C'.irredSet, IsQuotForm (gradedQuotSpace U bY θ) d F' →
      HasQuotCollapse (gradedQuotSpace U bY θ) d s0 F')
    (hH_in_C' : ∀ s, gradedQuotMap U bY θ (froz.H s) ∈ C'.irredSet)
    (hBig_all : ∀ i j : Fin k, i < j →
      let N_all := 1 + vecNorm ZbarMax
      let C_bad := 4 * s0 + cIB d
      let N_d := (N_all + d).choose d
      let N_dm1 := (N_all + (d - 1)).choose (d - 1)
      let T1 := N_d * (D'_target + d + 1).choose d
      let M1 := (C_bad + 1) * T1 + 1
      let K_d := N_d + M1
      let D_Zhat := vecNorm (regC B (vecAdd (vecAdd U.dimSeq YbarMax) (vecLeDeg e d (N_all + K_d))) (fun _ => 0))
      let K_red := (D_Zhat + (d - 1)).choose (d - 1)
      let T0 := N_dm1 * (D'_target + d).choose (d - 1)
      let M0 := (cIB d + 1) * T0 + 1
      let D_0 := K_d + K_red + M0
      D_0 < Module.finrank K (Submodule.span K
        { q ∈ symmDiffSet (C'.term i) (C'.term j) | ¬ Associated q (gradedQuotVar U bY θ) })) :
    False := by
  classical
  have he : 1 ≤ e := le_trans (by omega : 1 ≤ d) hde
  let C_bad := 4 * s0 + cIB d
  let β := k.choose 2 * C_bad + 1
  let U' := gradedQuotSpace U bY θ
  let ψ := gradedQuotMap U bY θ
  let Z1 := z1Subspace U bY θ
  let X' : Fin β → QuotGradedSubspace U' := fun s => mapQuotSubspace U bY θ (froz.X s)
  let V_all : QuotGradedSubspace U' := Z1.sup (quotSupFamily X')
  let V_s : Fin β → QuotGradedSubspace U' := fun s => Z1.sup (X' s)
  let Htilde : Fin β → U'.quotRing := fun s => ψ (froz.H s)
  have hU'_B : U'.IsStrong B := gradedSubspace_isStrong_mono hB_le_B0 hU'_B0
  have hX'_deg : ∀ s : Fin β, ∀ l : Fin e, d - 1 < l.val + 1 → (X' s).piece l = ⊥ := by
    intro s l hl
    change ((froz.X s).piece l).map ψ.toLinearMap = ⊥
    rw [froz.hX_deg s l hl, Submodule.map_bot]
  have hVall_col : V_all.IsLiftedStrong (regH B (vecLtDeg e d (4 * s0))) :=
    quotGradedSubspace_isLiftedStrong_mono
      (strengthLe_trans hCol_le_Bbase (fun _ _ => le_max_right _ _)) hVall_strong
  have hVall_reg1 : V_all.IsLiftedStrong (regH B (vecLeDeg e d 1)) :=
    quotGradedSubspace_isLiftedStrong_mono
      (strengthLe_trans hReg1_le_Bbase (fun _ _ => le_max_right _ _)) hVall_strong
  have hVs_sharp : ∀ s : Fin β,
      (V_s s).IsLiftedStrong (regH (strengthTrans B (degBasisVec e 1)) (vecLeDeg e d 2)) :=
    fun s => quotGradedSubspace_isLiftedStrong_mono hBsharp_le_μStar (hVs_strong s)
  -- For every pair `i < j`, invoke Theorem 6.7 (`unified_pairwise_dichotomy`) to get bad anchors `E_ij`.
  have hPair_bad : ∀ i j : Fin k, i < j →
      ∃ E : Finset (Fin β), E.card ≤ C_bad ∧
        ∀ s : Fin β, s ∉ E → ¬ Htilde s ∣ C'.term i → ¬ Htilde s ∣ C'.term j →
          ∀ (m_s : ℕ) (b_s : BasisLift (V_s s) m_s) (H_poly : MvPolynomial (Fin m_s) K),
            MvPolynomial.aeval (fun l => U'.quotMap (b_s.poly l)) H_poly = Htilde s →
            Irreducible H_poly →
            ForGeneralOn K H_poly fun γ =>
              let φ := gradedQuotMap U' b_s γ
              φ (C'.term i) ≠ 0 ∧ φ (C'.term j) ≠ 0 ∧
              D'_target < Module.finrank K
                (Submodule.span K (symmDiffSet (φ (C'.term i)) (φ (C'.term j)))) := by
    intro i j hij
    exact unified_pairwise_dichotomy hN hd hd3 hde hs0 hOS24 hB bY froz.hY_dim θ X' hX'_deg
      hU'_B hU'_dim hz1_prime hDisj hX'_indep hVall_col hVall_reg1 hVs_sharp hVall_dim
      Htilde (fun s => (hH_props s).1) (fun s => (hH_props s).2.1) (fun s => (hH_props s).2.2)
      hH_irred C' hC'_col (hBig_all i j hij)
  -- Pigeonhole over `β = k.choose 2 * C_bad + 1` anchors to find a globally good anchor `s_*`.
  let pairs : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 < p.2
  let E_of : Fin k × Fin k → Finset (Fin β) := fun p =>
    if h : p.1 < p.2 then (hPair_bad p.1 p.2 h).choose else ∅
  let E_all : Finset (Fin β) := pairs.biUnion E_of
  have hE_card : E_all.card < β := by
    have h1 : E_all.card ≤ ∑ p ∈ pairs, (E_of p).card := Finset.card_biUnion_le
    have h2 : ∑ p ∈ pairs, (E_of p).card ≤ ∑ _p ∈ pairs, C_bad := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      simp only [E_of, hlt, ↓reduceDIte]
      exact (hPair_bad p.1 p.2 hlt).choose_spec.1
    rw [Finset.sum_const, smul_eq_mul] at h2
    have h3 : pairs.card * C_bad ≤ k.choose 2 * C_bad :=
      Nat.mul_le_mul_right C_bad (finset_lt_pairs_card_le k)
    omega
  have hnot_univ : E_all ≠ Finset.univ := by
    intro heq
    rw [heq, Finset.card_univ, Fintype.card_fin] at hE_card
    exact lt_irrefl _ hE_card
  have hex_s : ∃ s : Fin β, s ∉ E_all := by
    by_contra hall
    push Not at hall
    apply hnot_univ
    ext s
    simp [hall s]
  rcases hex_s with ⟨s_star, hs_star⟩
  have hs_good : ∀ i j : Fin k, i < j → ¬ Htilde s_star ∣ C'.term i → ¬ Htilde s_star ∣ C'.term j →
      ∀ (m_s : ℕ) (b_s : BasisLift (V_s s_star) m_s) (H_poly : MvPolynomial (Fin m_s) K),
        MvPolynomial.aeval (fun l => U'.quotMap (b_s.poly l)) H_poly = Htilde s_star →
        Irreducible H_poly →
        ForGeneralOn K H_poly fun γ =>
          let φ := gradedQuotMap U' b_s γ
          φ (C'.term i) ≠ 0 ∧ φ (C'.term j) ≠ 0 ∧
          D'_target < Module.finrank K
            (Submodule.span K (symmDiffSet (φ (C'.term i)) (φ (C'.term j)))) := by
    intro i j hij hni hnj m_s b_s H_poly haeval hHirr
    have hs_notE : s_star ∉ (hPair_bad i j hij).choose := by
      intro hmem
      apply hs_star
      rw [Finset.mem_biUnion]
      refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, ?_⟩
      simpa [E_of, hij] using hmem
    exact (hPair_bad i j hij).choose_spec.2 s_star hs_notE hni hnj m_s b_s H_poly haeval hHirr
  -- Analyze the surviving gate set `S_surv = { l | ¬ Htilde s_* ∣ C'.term l }`.
  have hKill_ex : ∃ l_kill : Fin k, Htilde s_star ∣ C'.term l_kill := (hH_in_C' s_star).2
  let S_surv : Finset (Fin k) := Finset.univ.filter fun l => ¬ Htilde s_star ∣ C'.term l
  have hSurv_ne : S_surv.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hall_dvd : ∀ l : Fin k, Htilde s_star ∣ C'.term l := by
      intro l
      by_contra hndvd
      have : l ∈ S_surv := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hndvd⟩
      rw [hempty] at this
      exact Finset.notMem_empty l this
    exact (hH_irred s_star).not_isUnit (hC'_simple (Htilde s_star) hall_dvd)
  have hSurv_ge2 : 2 ≤ S_surv.card := by
    by_contra hlt
    have hcard1 : S_surv.card = 1 := by
      have hpos : 0 < S_surv.card := Finset.card_pos.mpr hSurv_ne
      omega
    rcases Finset.card_eq_one.mp hcard1 with ⟨l₀, hl₀_eq⟩
    have hl₀_ndvd : ¬ Htilde s_star ∣ C'.term l₀ := by
      have : l₀ ∈ S_surv := by rw [hl₀_eq]; exact Finset.mem_singleton_self l₀
      exact (Finset.mem_filter.mp this).2
    have hothers : ∀ l : Fin k, l ≠ l₀ → Htilde s_star ∣ C'.term l := by
      intro l hne
      by_contra hndvd
      have : l ∈ S_surv := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hndvd⟩
      rw [hl₀_eq, Finset.mem_singleton] at this
      exact hne this
    have hsum_dvd : Htilde s_star ∣ ∑ l ∈ Finset.univ.erase l₀, C'.term l :=
      Finset.dvd_sum fun l hl => hothers l (Finset.ne_of_mem_erase hl)
    have hl₀_eq_neg : C'.term l₀ = -(∑ l ∈ Finset.univ.erase l₀, C'.term l) := by
      have hsplit : C'.term l₀ + ∑ l ∈ Finset.univ.erase l₀, C'.term l = 0 := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ l₀)]
        exact hC'_eval
      exact eq_neg_of_add_eq_zero_left hsplit
    exact hl₀_ndvd (by rw [hl₀_eq_neg]; exact dvd_neg.mpr hsum_dvd)
  -- Build a `BasisLift` of `V_s s_*` and a polynomial representative `H_poly` of `Htilde s_*`.
  rcases exists_basisLift U' (V_s s_star) with ⟨m_s, b_s, _⟩
  have hVs_B : (V_s s_star).IsLiftedStrong B :=
    quotGradedSubspace_isLiftedStrong_mono hB_le_μStar (hVs_strong s_star)
  rcases bs_exists_subalgebra_poly_rep (by omega : 1 ≤ N + 1) he hB b_s hVs_B
      (hH_props s_star).1 (hH_props s_star).2.1 (hH_irred s_star) with
    ⟨H_poly, hH_aeval, hH_wh, hH_poly_irr⟩
  -- Intersect `ForGeneralOn K H_poly` over all surviving pairs `i < j`.
  let S_pairs : Finset (Fin k × Fin k) :=
    pairs.filter fun p => ¬ Htilde s_star ∣ C'.term p.1 ∧ ¬ Htilde s_star ∣ C'.term p.2
  have hGen_all : ForGeneralOn K H_poly fun γ =>
      ∀ p ∈ S_pairs,
        let φ := gradedQuotMap U' b_s γ
        φ (C'.term p.1) ≠ 0 ∧ φ (C'.term p.2) ≠ 0 ∧
        D'_target < Module.finrank K
          (Submodule.span K (symmDiffSet (φ (C'.term p.1)) (φ (C'.term p.2)))) := by
    refine forGeneralOn_finset_all hH_poly_irr S_pairs _ fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨hp_pairs, hni, hnj⟩
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp_pairs).2
    exact hs_good p.1 p.2 hlt hni hnj m_s b_s H_poly hH_aeval hH_poly_irr
  rcases forGeneralOn_exists hH_poly_irr hGen_all with ⟨γ_star, hγ_H0, hγ_pairs⟩
  -- Set up `U'' = gradedQuotSpace U' b_s γ_*` and `φ = gradedQuotMap U' b_s γ_*`.
  let U'' := gradedQuotSpace U' b_s γ_star
  let φ := gradedQuotMap U' b_s γ_star
  rcases hOS24.2 with ⟨_, _, _, _, _, hOS3a, _, _⟩
  have hμStar_AH : IsAHSufficient e μStar := isAHSufficient_of_le hB hμStar_asc hB_le_μStar
  have hU''_props := hOS3a K (N + 1) e m_s (by omega) he μStar hμStar_AH U' (V_s s_star) b_s
    (hVs_strong s_star) γ_star
  have hU''_μStar : U''.IsStrong μStar := hU''_props.1
  have hU''_dim : ∀ l, U''.dimSeq l = U'.dimSeq l + (V_s s_star).dimSeq l := hU''_props.2.1
  have hU''_B : U''.IsStrong B := gradedSubspace_isStrong_mono hB_le_μStar hU''_μStar
  have : IsDomain U''.quotRing := (hB.2 K (N + 1 + 1) (by omega) U'' hU''_B).2.1
  have : UniqueFactorizationMonoid U''.quotRing := (hB.2 K (N + 1 + 1) (by omega) U'' hU''_B).2.2.1
  -- Show `φ (Htilde s_*) = 0`, so every killed gate vanishes under `φ`.
  have hφ_H0 : φ (Htilde s_star) = 0 := by
    dsimp only [Htilde, ψ]
    rw [← hH_aeval, bs_gradedQuotMap_aeval_weightedHomog b_s γ_star H_poly hH_wh, hγ_H0,
      map_zero, zero_mul]
  have hKill_φ : ∃ l : Fin k, φ (C'.term l) = 0 := by
    rcases hKill_ex with ⟨l_kill, hl_kill⟩
    rcases hl_kill with ⟨r, hr⟩
    exact ⟨l_kill, by rw [hr, map_mul, hφ_H0, zero_mul]⟩
  have hSurv_φ : ∃ l : Fin k, φ (C'.term l) ≠ 0 := by
    rcases Finset.one_lt_card.mp (by omega : 1 < S_surv.card) with ⟨a, ha, b, hb, hab⟩
    have ha' : ¬ Htilde s_star ∣ C'.term a := (Finset.mem_filter.mp ha).2
    have hb' : ¬ Htilde s_star ∣ C'.term b := (Finset.mem_filter.mp hb).2
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hp : (a, b) ∈ S_pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ha', hb'⟩
      exact ⟨a, (hγ_pairs (a, b) hp).1⟩
    · have hp : (b, a) ∈ S_pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hb', ha'⟩
      exact ⟨b, (hγ_pairs (b, a) hp).1⟩
  have hPair_φ : ∀ i j : Fin k, i ≠ j → φ (C'.term i) ≠ 0 → φ (C'.term j) ≠ 0 →
      D'_target < Module.finrank K (Submodule.span K (symmDiffSet (φ (C'.term i)) (φ (C'.term j)))) := by
    intro i j hij hφi hφj
    have hni : ¬ Htilde s_star ∣ C'.term i := by
      rintro ⟨r, hr⟩; exact hφi (by rw [hr, map_mul, hφ_H0, zero_mul])
    have hnj : ¬ Htilde s_star ∣ C'.term j := by
      rintro ⟨r, hr⟩; exact hφj (by rw [hr, map_mul, hφ_H0, zero_mul])
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hp : (i, j) ∈ S_pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hni, hnj⟩
      exact (hγ_pairs (i, j) hp).2.2
    · have hp : (j, i) ∈ S_pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hnj, hni⟩
      rw [symmDiffSet_comm]
      exact (hγ_pairs (j, i) hp).2.2
  -- Extract a simple minimal surviving sub-circuit `C''` of fan-in `3 ≤ r < k` with rank `> D'_target`.
  rcases surviving_minimal_subcircuit φ (fun _ _ hr => bs_gradedQuotMap_isQuotForm U' b_s γ_star hr)
      C' hC'_eval hKill_φ hSurv_φ hPair_φ with
    ⟨r, C'', hr3, hrk, hC''_simple, hC''_min, hC''_eval, hC''_gt⟩
  -- Bound `U''.dimSeq ≤ (U.dimSeq + YbarMax) + (e_1 + ZbarMax)` and contradict `hMain_k`.
  have hU''_dim_le : vecLe U''.dimSeq
      (vecAdd (vecAdd U.dimSeq YbarMax) (vecAdd (degBasisVec e 1) ZbarMax)) := by
    intro l
    have hVs_le_Vall : (V_s s_star).dimSeq l ≤ V_all.dimSeq l := by
      have := quotGradedSubspace_piece_fd V_all l
      refine Submodule.finrank_mono ?_
      change Z1.piece l ⊔ (X' s_star).piece l ≤ Z1.piece l ⊔ ⨆ s, (X' s).piece l
      exact sup_le_sup_left (le_iSup (fun s => (X' s).piece l) s_star) _
    have h1 := hU''_dim l
    have h2 := hU'_dim l
    have h3 := froz.hY_dim l
    have h4 : V_all.dimSeq l ≤ degBasisVec e 1 l + ZbarMax l := hVall_dim l
    have hU'_le : U'.dimSeq l ≤ U.dimSeq l + YbarMax l := by
      rw [h2]; exact Nat.add_le_add_left h3 _
    calc U''.dimSeq l
        = U'.dimSeq l + (V_s s_star).dimSeq l := h1
      _ ≤ (U.dimSeq l + YbarMax l) + (degBasisVec e 1 l + ZbarMax l) :=
          Nat.add_le_add hU'_le (le_trans hVs_le_Vall h4)
  let r_fin : Fin k := ⟨r, hrk⟩
  have hU''_μr : U''.IsStrong (μ_k r_fin) :=
    gradedSubspace_isStrong_mono (hμk_le_μStar r_fin) hU''_μStar
  have hbound := (hMain_k r_fin (by change 2 ≤ r; omega) K (N + 1 + 1) (by omega) U'' C''
    hU''_μr hC''_simple hC''_min hC''_eval).2
  have hle_D' : Module.finrank K (Submodule.span K C''.irredSet) ≤ D'_target :=
    le_trans hbound (le_trans (hξ_k_mono r_fin _ _ hU''_dim_le) (hD'_target r_fin))
  omega

/-! ## 5. Main Bounded-Strength Theorem `ℬ𝒮(k, d)` (`§5.2`, `§6.3`) -/

/-- **Bounded-Strength Theorem `ℬ𝒮(k, d)` (`§5.2`, `§6.3`)**: For `2 ≤ d ≤ 3`, `3 ≤ k`, `d ≤ e`,
and `1 ≤ s0`, given `MainQuotBound r d e` (`2 ≤ r < k`) and `MainQuotBound k (d - 1) e`,
`BoundedStrengthBound k d e s0` holds. -/
theorem bounded_strength_theorem {k d e s0 : ℕ}
    (hk : 3 ≤ k) (hd : 2 ≤ d) (hd3 : d ≤ 3) (hde : d ≤ e) (hs0 : 1 ≤ s0)
    (hAH20 : AH20Theorem) (hOS24 : OS24Theorem) (hGOS : GOSTheorem)
    (hLowerK : ∀ r, 2 ≤ r → r < k → MainQuotBound r d e)
    (hLowerD : MainQuotBound k (d - 1) e) :
    BoundedStrengthBound k d e s0 := by
  classical
  have he : 1 ≤ e := le_trans (by omega : 1 ≤ d) hde
  -- 1. Unpack AH20, OS24, and the lower-`(k, d)` inductive hypotheses.
  rcases hAH20 e he with ⟨B, hB⟩
  rcases hOS24.2 with ⟨_C_os, h_os, hAsc_os, _, _, hOS3a, hOS3b, _⟩
  rcases hLowerD with ⟨μ_d, ξ_d, hμ_d_asc, hξ_d_mono, hMain_d⟩
  let μ_k : Fin k → StrengthFn e := fun r =>
    if hr : 2 ≤ r.val then (hLowerK r.val hr r.isLt).choose else B
  let ξ_k : Fin k → ((Fin e → ℕ) → ℕ) := fun r =>
    if hr : 2 ≤ r.val then (hLowerK r.val hr r.isLt).choose_spec.choose else fun _ => 0
  have hμ_k_asc : ∀ r : Fin k, IsAscending (μ_k r) := by
    intro r
    dsimp [μ_k]
    split_ifs with hr
    · exact (hLowerK r.val hr r.isLt).choose_spec.choose_spec.1
    · exact hB.1
  have hξ_k_mono : ∀ r : Fin k, IsMonotoneRank (ξ_k r) := by
    intro r
    dsimp [ξ_k]
    split_ifs with hr
    · exact (hLowerK r.val hr r.isLt).choose_spec.choose_spec.2.1
    · intro _ _ _; exact le_rfl
  have hMain_k : ∀ r : Fin k, 2 ≤ r.val →
      ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (N : ℕ), 1 ≤ N →
        ∀ (U : GradedSubspace K N e) (C : QuotCircuit U r.val d),
          U.IsStrong (μ_k r) → C.IsSimple → C.IsMinimal → C.eval = 0 →
          FiniteDimensional K (Submodule.span K C.irredSet) ∧
          Module.finrank K (Submodule.span K C.irredSet) ≤ ξ_k r U.dimSeq := by
    intro r hr K _ _ _ N hN U C hU hS hM hE
    have hspec := (hLowerK r.val hr r.isLt).choose_spec.choose_spec.2.2 K N hN U C
    simp only [μ_k, ξ_k, hr, ↓reduceDIte] at hU ⊢
    exact hspec hU hS hM hE
  -- 2. Construct the ascending strength thresholds `Bsharp`, `μStar`, `B_base`, `B_lift`, `B0`.
  let Bsharp : StrengthFn e := regH (strengthTrans B (degBasisVec e 1)) (vecLeDeg e d 2)
  have hBsharp_asc : IsAscending Bsharp :=
    (regPair_spec (isAscending_strengthTrans hB.1 (degBasisVec e 1)) (vecLeDeg e d 2)).2.1
  have hB_le_Bsharp : strengthLe B Bsharp :=
    strengthLe_trans
      (fun δ i => hB.1 δ (vecAdd δ (degBasisVec e 1)) (vecLe_add_left _ _) i)
      (regPair_spec (isAscending_strengthTrans hB.1 (degBasisVec e 1)) (vecLeDeg e d 2)).2.2.2.1
  let μStar : StrengthFn e := fun δ i =>
    max (Bsharp δ i) (Finset.univ.sup fun r : Fin k => μ_k r δ i)
  have hμStar_asc : IsAscending μStar := by
    intro δ₁ δ₂ hle i
    refine max_le_max (hBsharp_asc δ₁ δ₂ hle i) ?_
    refine Finset.sup_le fun r _ => ?_
    exact le_trans (hμ_k_asc r δ₁ δ₂ hle i)
      (Finset.le_sup (f := fun r' : Fin k => μ_k r' δ₂ i) (Finset.mem_univ r))
  have hBsharp_le_μStar : strengthLe Bsharp μStar := fun _ _ => le_max_left _ _
  have hB_le_μStar : strengthLe B μStar := strengthLe_trans hB_le_Bsharp hBsharp_le_μStar
  have hμk_le_μStar : ∀ r : Fin k, strengthLe (μ_k r) μStar := fun r δ i =>
    le_trans (Finset.le_sup (f := fun r' : Fin k => μ_k r' δ i) (Finset.mem_univ r))
      (le_max_right _ _)
  have hμStar_AH : IsAHSufficient e μStar := isAHSufficient_of_le hB hμStar_asc hB_le_μStar
  let B_col : StrengthFn e := regH B (vecLtDeg e d (4 * s0))
  let B_reg1 : StrengthFn e := regH B (vecLeDeg e d 1)
  have hB_col_asc : IsAscending B_col := (regPair_spec hB.1 _).2.1
  have hB_reg1_asc : IsAscending B_reg1 := (regPair_spec hB.1 _).2.1
  let B_base : StrengthFn e := strengthMax (strengthMax B_col B_reg1) Bsharp
  have hB_base_asc : IsAscending B_base :=
    isAscending_strengthMax (isAscending_strengthMax hB_col_asc hB_reg1_asc) hBsharp_asc
  let B_lift : StrengthFn e :=
    strengthTrans (strengthPlusNorm (strengthMax μStar B_base)) (degBasisVec e 1)
  have hB_lift_asc : IsAscending B_lift :=
    isAscending_strengthTrans
      (isAscending_strengthPlusNorm (isAscending_strengthMax hμStar_asc hB_base_asc))
      (degBasisVec e 1)
  let G_d : StrengthFn e := strengthMax B μ_d
  have hGd_asc : IsAscending G_d := isAscending_strengthMax hB.1 hμ_d_asc
  have hB_le_Gd : strengthLe B G_d := fun _ _ => le_max_left _ _
  have hμd_le_Gd : strengthLe μ_d G_d := fun _ _ => le_max_right _ _
  have hGd_AH : IsAHSufficient e G_d := isAHSufficient_of_le hB hGd_asc hB_le_Gd
  let B_coprime : StrengthFn e := fun δ i => h_os e B (translateFn 2 δ) i
  have hB_coprime_asc : IsAscending B_coprime := fun δ₁ δ₂ hle i =>
    (hAsc_os e B hB.1).2 (translateFn 2 δ₁) (translateFn 2 δ₂)
      (fun j => Nat.add_le_add_right (hle j) 2) i
  let B0 : StrengthFn e :=
    strengthMax (strengthMax (strengthMax B_lift B_reg1) (strengthMax G_d Bsharp)) B_coprime
  have hB0_asc : IsAscending B0 :=
    isAscending_strengthMax
      (isAscending_strengthMax
        (isAscending_strengthMax hB_lift_asc hB_reg1_asc)
        (isAscending_strengthMax hGd_asc hBsharp_asc))
      hB_coprime_asc
  have hLift_B0 : strengthLe B_lift B0 := fun _ _ =>
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hReg1_B0 : strengthLe B_reg1 B0 := fun _ _ =>
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hGdSharp_B0 : strengthLe (strengthMax G_d Bsharp) B0 := fun _ _ =>
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hCoprime_B0 : strengthLe B_coprime B0 := fun _ _ => le_max_right _ _
  have hB_B0 : strengthLe B B0 :=
    strengthLe_trans (regPair_spec hB.1 (vecLeDeg e d 1)).2.2.2.1 hReg1_B0
  -- 3. Define pointwise-in-`δ_U` strength threshold `m_fn` and rank bound `x_fn` for `pointwise_criterion`.
  let κ0 : Fin e → ℕ := vecLtDeg e d (2 * s0)
  let C_bad : ℕ := 4 * s0 + cIB d
  let β : ℕ := k.choose 2 * C_bad + 1
  have hβ : 1 ≤ β := by omega
  let D'_of : (Fin e → ℕ) → ℕ := fun δ_U =>
    let YbarMax := frozenYbarMax hde B0 κ0 β δ_U
    let ZbarMax := frozenZbarMax hde B0 κ0 β δ_U
    let bound_C := vecAdd (vecAdd δ_U YbarMax) (vecAdd (degBasisVec e 1) ZbarMax)
    Finset.univ.sup fun r : Fin k => ξ_k r bound_C
  let D0_of : (Fin e → ℕ) → ℕ := fun δ_U =>
    let YbarMax := frozenYbarMax hde B0 κ0 β δ_U
    let ZbarMax := frozenZbarMax hde B0 κ0 β δ_U
    let D'_target := D'_of δ_U
    let N_all := 1 + vecNorm ZbarMax
    let N_d := (N_all + d).choose d
    let N_dm1 := (N_all + (d - 1)).choose (d - 1)
    let T1 := N_d * (D'_target + d + 1).choose d
    let M1 := (C_bad + 1) * T1 + 1
    let K_d := N_d + M1
    let D_Zhat := vecNorm (regC B (vecAdd (vecAdd δ_U YbarMax) (vecLeDeg e d (N_all + K_d))) (fun _ => 0))
    let K_red := (D_Zhat + (d - 1)).choose (d - 1)
    let T0 := N_dm1 * (D'_target + d).choose (d - 1)
    let M0 := (cIB d + 1) * T0 + 1
    K_d + K_red + M0
  let ρtilde_of : (Fin e → ℕ) → ℕ := fun δ_U =>
    let YbarMax := frozenYbarMax hde B0 κ0 β δ_U
    let D_0 := D0_of δ_U
    d ^ 2 * (1 + d) ^ (2 * vecNorm YbarMax + 2) * ((D_0 + d + 1).choose d) *
      (∏ l : Fin e, (l.val + 1) ^ (δ_U l)) * e ^ (vecNorm YbarMax)
  let m_fn : (Fin e → ℕ) → (Fin e → ℕ) := fun δ_U l =>
    max (frozenMAlg hde B0 κ0 β δ_U l) (regH μStar (vecLeDeg e d (ρtilde_of δ_U)) δ_U l)
  let x_fn : (Fin e → ℕ) → ℕ := fun δ_U =>
    let ZbarMax := frozenZbarMax hde B0 κ0 β δ_U
    let D'_A := ξ_d (vecAdd δ_U ZbarMax)
    let bound_A :=
      d ^ 2 * (1 + d) ^ (2 * vecNorm ZbarMax + 2) * ((D'_A + d + 1).choose d) *
        (∏ l : Fin e, (l.val + 1) ^ (δ_U l)) * e ^ (vecNorm ZbarMax)
    let C1 := regC μStar (vecLeDeg e d (ρtilde_of δ_U)) δ_U
    let D'_B := ξ_k ⟨k - 1, by omega⟩ (vecAdd δ_U C1)
    let bound_B :=
      d ^ 2 * (1 + d) ^ (2 * vecNorm C1 + 2) * ((D'_B + d + 1).choose d) *
        (∏ l : Fin e, (l.val + 1) ^ (δ_U l)) * e ^ (vecNorm C1)
    max bound_A bound_B
  -- 4. Upgrade `(m_fn, x_fn)` via `Regularization.pointwise_criterion`.
  rcases pointwise_criterion B hB.1 m_fn x_fn with ⟨μ, ξ, hμ_asc, hξ_mono, hB_le_μ, hm_le, hx_le⟩
  refine ⟨μ, ξ, hμ_asc, hξ_mono, ?_⟩
  intro K _ _ _ N hN U C hU_μ hSimple hMin hEval hCol
  have hU_B : U.IsStrong B := gradedSubspace_isStrong_mono hB_le_μ hU_μ
  have : IsDomain U.quotRing := (hB.2 K N hN U hU_B).2.1
  have : UniqueFactorizationMonoid U.quotRing := (hB.2 K N hN U hU_B).2.2.1
  have hU_alg : ∀ i : Fin e,
      IsStrongSubspace (i.val + 1) (frozenMAlg hde B0 κ0 β U.dimSeq i) (U.piece i) := fun i =>
    isStrongSubspace_mono (le_trans (le_max_left _ _) (hm_le U.dimSeq i)) (hU_μ i)
  have hU_regB : U.IsStrong (regH μStar (vecLeDeg e d (ρtilde_of U.dimSeq))) := fun i =>
    isStrongSubspace_mono (le_trans (le_max_right _ _) (hm_le U.dimSeq i)) (hU_μ i)
  -- 5. Dispatch on Proposition 5.2 (`frozen_output_termination`).
  rcases frozen_output_termination hN hd hde hs0 hβ hOS24 hGOS hB hB0_asc hReg1_B0 C hCol hU_alg with
    ⟨Ystar, hY_strong, _hY_deg, hY_dim, hBadEmpty⟩ | hfroz
  · -- **Branch A (`badSet Y* C = ∅`)**: Degree drop via `general_quotient_degree_drop`.
    let ZbarMax := frozenZbarMax hde B0 κ0 β U.dimSeq
    rcases exists_basisLift U Ystar with ⟨mY, bY, hmY⟩
    have hY_GdSharp : Ystar.IsLiftedStrong (strengthMax G_d Bsharp) :=
      quotGradedSubspace_isLiftedStrong_mono hGdSharp_B0 hY_strong
    have hY_Gd : Ystar.IsLiftedStrong G_d :=
      quotGradedSubspace_isLiftedStrong_mono (fun _ _ => le_max_left _ _) hY_GdSharp
    have hDrop := general_quotient_degree_drop hN (by omega : 2 ≤ k) hd hde hOS24 hGOS hB
      hGd_asc hB_le_Gd bY hY_GdSharp C hSimple hMin hEval hBadEmpty
      (D' := ξ_d (vecAdd U.dimSeq ZbarMax))
      (fun α C' hC'_s hC'_m hC'_e => by
        have hα_props := hOS3a K N e mY hN he G_d hGd_AH U Ystar bY hY_Gd α
        have hα_μd : (gradedQuotSpace U bY α).IsStrong μ_d :=
          gradedSubspace_isStrong_mono hμd_le_Gd hα_props.1
        have hres := hMain_d K (N + 1) (by omega) (gradedQuotSpace U bY α) C' hα_μd hC'_s hC'_m hC'_e
        have hdim_le : vecLe (gradedQuotSpace U bY α).dimSeq (vecAdd U.dimSeq ZbarMax) := fun l => by
          rw [hα_props.2.1 l]
          exact Nat.add_le_add_left (hY_dim l) _
        exact ⟨hres.1, le_trans hres.2 (hξ_d_mono _ _ hdim_le)⟩)
    refine ⟨hDrop.1, le_trans hDrop.2 (le_trans ?_ (le_trans (le_max_left _ _) (hx_le U.dimSeq)))⟩
    have hmY_le : mY ≤ vecNorm ZbarMax := by rw [hmY]; exact vecNorm_mono hY_dim
    have hpow1 : (1 + d) ^ (2 * mY + 2) ≤ (1 + d) ^ (2 * vecNorm ZbarMax + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hprod_le : (∏ l : Fin mY, ((bY.deg l).val + 1)) ≤ e ^ (vecNorm ZbarMax) := by
      calc (∏ l : Fin mY, ((bY.deg l).val + 1))
          ≤ ∏ _l : Fin mY, e := Finset.prod_le_prod fun l _ => (bY.deg l).isLt
        _ = e ^ mY := by simp
        _ ≤ e ^ (vecNorm ZbarMax) := Nat.pow_le_pow_right he hmY_le
    exact Nat.mul_le_mul
      (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow1)))
      hprod_le
  · -- **Frozen outcome (`froz`)**: Apply Lemma 6.2 (`lifted_strength_transfer`) and build `𝒰₁`.
    rcases hfroz with ⟨froz⟩
    let YbarMax := frozenYbarMax hde B0 κ0 β U.dimSeq
    let ZbarMax := frozenZbarMax hde B0 κ0 β U.dimSeq
    rcases exists_basisLift U froz.Ystar with ⟨mY, bY, hmY⟩
    have hLifted := lifted_strength_transfer hN hd hde hOS24 hB hμStar_asc hB_base_asc hB0_asc
      hB_B0 hLift_B0 froz bY
    rcases exists_irred_finset_reps C with ⟨ℐ_C, hℐ_sub, hℐ_na, hℐ_cov, _⟩
    have hY_B : froz.Ystar.IsLiftedStrong B :=
      quotGradedSubspace_isLiftedStrong_mono hB_B0 froz.hY_strong
    have hY_cop : froz.Ystar.IsLiftedStrong B_coprime :=
      quotGradedSubspace_isLiftedStrong_mono hCoprime_B0 froz.hY_strong
    -- Build the Zariski-general locus `𝒰₁`:
    -- (a) all `F ∈ ℐ_C` stay nonzero,
    have hGen_a : ForGeneral K mY fun θ => ∀ F ∈ ℐ_C, gradedQuotMap U bY θ F ≠ 0 :=
      forGeneral_finset_all ℐ_C _ fun F hF =>
        forGeneral_gradedQuotMap_ne_zero hN he hB bY hY_B (hℐ_sub F hF).1.ne_zero
    -- (b) all proper nonempty sub-sums stay nonzero,
    let properSubsets : Finset (Finset (Fin k)) :=
      Finset.univ.filter fun S => S.Nonempty ∧ S ≠ Finset.univ
    have hGen_b : ForGeneral K mY fun θ =>
        ∀ S ∈ properSubsets, gradedQuotMap U bY θ (∑ l ∈ S, C.term l) ≠ 0 :=
      forGeneral_finset_all properSubsets _ fun S hS => by
        rcases (Finset.mem_filter.mp hS).2 with ⟨hSne, hSnu⟩
        exact forGeneral_gradedQuotMap_ne_zero hN he hB bY hY_B (hMin S hSne hSnu)
    -- (c) distinct `F₁, F₂ ∈ ℐ_C` stay coprime away from `z₁` (via `OS24` Prop 6.6),
    let diffPairs : Finset (U.quotRing × U.quotRing) := (ℐ_C ×ˢ ℐ_C).filter fun p => p.1 ≠ p.2
    have hGen_c : ForGeneral K mY fun θ =>
        ∀ p ∈ diffPairs, ∀ q : (gradedQuotSpace U bY θ).quotRing, Irreducible q →
          q ∣ gradedQuotMap U bY θ p.1 → q ∣ gradedQuotMap U bY θ p.2 →
          Associated q (gradedQuotVar U bY θ) := by
      refine forGeneral_finset_all diffPairs _ fun p hp => ?_
      rcases Finset.mem_filter.mp hp with ⟨hp_prod, hne⟩
      rcases Finset.mem_product.mp hp_prod with ⟨h1, h2⟩
      rcases bs_irred_deg_of_dvd_term C (hℐ_sub p.1 h1) with ⟨d1, hd11, hd1d, hp1_hom⟩
      rcases bs_irred_deg_of_dvd_term C (hℐ_sub p.2 h2) with ⟨d2, hd21, hd2d, hp2_hom⟩
      have hcop : ∀ r : U.quotRing, r ∣ p.1 → r ∣ p.2 → IsUnit r := by
        intro r hr1 hr2
        by_contra hnu
        have hass1 : Associated p.1 r :=
          ((hℐ_sub p.1 h1).1.dvd_iff.mp hr1).resolve_left hnu
        have hp1_dvd_p2 : p.1 ∣ p.2 := dvd_trans hass1.dvd hr2
        have hass12 : Associated p.2 p.1 :=
          ((hℐ_sub p.2 h2).1.dvd_iff.mp hp1_dvd_p2).resolve_left (hℐ_sub p.1 h1).1.not_isUnit
        exact hℐ_na p.1 h1 p.2 h2 hne hass12.symm
      have h3b := (hOS3b K N e mY hN he B hB U froz.Ystar bY hY_cop d1 d2 hd11 (le_trans hd1d hde)
        hd21 (le_trans hd2d hde) p.1 p.2 hp1_hom hp2_hom (hℐ_sub p.1 h1).1.ne_zero
        (hℐ_sub p.2 h2).1.ne_zero).1 hcop
      rcases h3b with ⟨g, hg, hα⟩
      exact ⟨g, hg, fun θ hθ => (hα θ hθ).1⟩
    -- (d) all `β` anchors stay irreducible (from `lifted_strength_transfer.2`).
    let P_𝒰₁ : (Fin mY → K) → Prop := fun θ =>
      (∀ F ∈ ℐ_C, gradedQuotMap U bY θ F ≠ 0) ∧
      (∀ S ∈ properSubsets, gradedQuotMap U bY θ (∑ l ∈ S, C.term l) ≠ 0) ∧
      (∀ p ∈ diffPairs, ∀ q : (gradedQuotSpace U bY θ).quotRing, Irreducible q →
        q ∣ gradedQuotMap U bY θ p.1 → q ∣ gradedQuotMap U bY θ p.2 →
        Associated q (gradedQuotVar U bY θ)) ∧
      (∀ s : Fin β, Irreducible (gradedQuotMap U bY θ (froz.H s)))
    have hGen_𝒰₁ : ForGeneral K mY P_𝒰₁ :=
      forGeneral_and hGen_a (forGeneral_and hGen_b (forGeneral_and hGen_c hLifted.2))
    -- Define the low-rank locus `𝒰_le(i, j)` for each pair `i < j`.
    let D_0 := D0_of U.dimSeq
    let 𝒰_le : Fin k → Fin k → Set (Fin mY → K) := fun i j =>
      { θ | P_𝒰₁ θ ∧ Module.finrank K (Submodule.span K
        { q ∈ symmDiffSet (gradedQuotMap U bY θ (C.term i)) (gradedQuotMap U bY θ (C.term j)) |
          ¬ Associated q (gradedQuotVar U bY θ) }) ≤ D_0 }
    by_cases hBranchB : ∃ i j : Fin k, i < j ∧ IsZariskiDense K mY (𝒰_le i j)
    · -- **Branch B**: Some pair `i < j` has Zariski-dense low-rank locus `𝒰_le i j`.
      rcases hBranchB with ⟨i, j, hij, hDense⟩
      let ℱ_ij : Finset U.quotRing := ℐ_C.filter fun F => F ∈ symmDiffSet (C.term i) (C.term j)
      have hTi_nz : C.term i ≠ 0 := List.prod_ne_zero fun h0 => C.factor_ne_zero i 0 h0 rfl
      have hTj_nz : C.term j ≠ 0 := List.prod_ne_zero fun h0 => C.factor_ne_zero j 0 h0 rfl
      have hBound_θ : ∀ θ ∈ 𝒰_le i j,
          Module.finrank K (Submodule.span K ((gradedQuotMap U bY θ) '' (ℱ_ij : Set U.quotRing))) ≤
            (D_0 + d + 1).choose d := by
        intro θ hθ
        rcases hθ with ⟨⟨ha, hb, hc, _⟩, hLe_θ⟩
        have hU'_B : (gradedQuotSpace U bY θ).IsStrong B :=
          gradedSubspace_isStrong_mono hB_B0 (hLifted.1 θ).1
        have : IsDomain (gradedQuotSpace U bY θ).quotRing :=
          (hB.2 K (N + 1) (by omega) _ hU'_B).2.1
        have : UniqueFactorizationMonoid (gradedQuotSpace U bY θ).quotRing :=
          (hB.2 K (N + 1) (by omega) _ hU'_B).2.2.1
        have hsing_ne : ∀ l : Fin k, ({l} : Finset (Fin k)) ∈ properSubsets := fun l =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty l, fun heq => by
            have hcard := congrArg Finset.card heq
            simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hcard
            omega⟩
        have hψi : gradedQuotMap U bY θ (C.term i) ≠ 0 := by
          simpa [Finset.sum_singleton] using hb {i} (hsing_ne i)
        have hψj : gradedQuotMap U bY θ (C.term j) ≠ 0 := by
          simpa [Finset.sum_singleton] using hb {j} (hsing_ne j)
        have hCop : ∀ F₁ ∈ ℐ_C, ∀ F₂ ∈ ℐ_C, F₁ ≠ F₂ →
            ∀ q : (gradedQuotSpace U bY θ).quotRing, Irreducible q →
              q ∣ gradedQuotMap U bY θ F₁ → q ∣ gradedQuotMap U bY θ F₂ →
              Associated q (gradedQuotVar U bY θ) := fun F₁ h1 F₂ h2 hne =>
          hc (F₁, F₂) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hne⟩)
        exact bs_branch_B_span_le bY θ C ℐ_C hℐ_sub hℐ_cov ha hCop hTi_nz hTj_nz hψi hψj hLe_θ
      have hℱ_hom : ∀ F ∈ ℱ_ij, ∃ dF, dF ≤ d ∧ IsQuotForm U dF F := by
        intro F hF
        rcases bs_irred_deg_of_dvd_term C (hℐ_sub F (Finset.mem_filter.mp hF).1) with
          ⟨dF, _, hdFd, hhom⟩
        exact ⟨dF, hdFd, hhom⟩
      have hLift_dim := eval_lifting_general hN (by omega : 1 ≤ d) hde hOS24 hB bY hY_B
        ℱ_ij (𝒰_le i j) hℱ_hom hDense hBound_θ
      have hρ_le : Module.finrank K (Submodule.span K (ℱ_ij : Set U.quotRing)) ≤ ρtilde_of U.dimSeq := by
        have hmY_le : mY ≤ vecNorm YbarMax := by rw [hmY]; exact vecNorm_mono froz.hY_dim
        have hpow1 : (1 + d) ^ (2 * mY + 2) ≤ (1 + d) ^ (2 * vecNorm YbarMax + 2) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hprod_le : (∏ l : Fin mY, ((bY.deg l).val + 1)) ≤ e ^ (vecNorm YbarMax) := by
          calc (∏ l : Fin mY, ((bY.deg l).val + 1))
              ≤ ∏ _l : Fin mY, e := Finset.prod_le_prod fun l _ => (bY.deg l).isLt
            _ = e ^ mY := by simp
            _ ≤ e ^ (vecNorm YbarMax) := Nat.pow_le_pow_right he hmY_le
        refine le_trans hLift_dim ?_
        exact Nat.mul_le_mul
          (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow1)))
          hprod_le
      -- Show `span K (symmDiffSet (C.term i) (C.term j)) = span K ℱ_ij`.
      have hsd_span : Submodule.span K (symmDiffSet (C.term i) (C.term j)) =
          Submodule.span K (ℱ_ij : Set U.quotRing) := by
        refine le_antisymm ?_ (Submodule.span_mono fun F hF => (Finset.mem_filter.mp hF).2)
        refine Submodule.span_le.mpr fun q hq => ?_
        have hq_in : q ∈ C.irredSet := by
          rcases hq with ⟨hq_irr, n, hn⟩
          refine ⟨hq_irr, ?_⟩
          by_cases hn0 : n = 0
          · subst hn0; simp at hn
          · by_cases hd1 : q ^ n ∣ C.term i
            · exact ⟨i, dvd_trans (dvd_pow_self q hn0) hd1⟩
            · have hd2 : q ^ n ∣ C.term j := by tauto
              exact ⟨j, dvd_trans (dvd_pow_self q hn0) hd2⟩
        rcases hℐ_cov q hq_in with ⟨F, hF_ℐ, hqF⟩
        have hF_sd : F ∈ symmDiffSet (C.term i) (C.term j) := by
          rcases hq with ⟨_, n, hn⟩
          refine ⟨(hℐ_sub F hF_ℐ).1, n, ?_⟩
          rcases hqF with ⟨u, hu⟩
          have hpow : Associated (q ^ n) (F ^ n) :=
            ⟨u ^ n, by rw [← hu, mul_pow, Units.val_pow_eq_pow_val]⟩
          intro hiff
          exact hn ⟨fun h1 => dvd_trans hpow.dvd (hiff.mp (dvd_trans hpow.symm.dvd h1)),
                    fun h2 => dvd_trans hpow.dvd (hiff.mpr (dvd_trans hpow.symm.dvd h2))⟩
        have hF_mem : F ∈ ℱ_ij := Finset.mem_filter.mpr ⟨hF_ℐ, hF_sd⟩
        rcases hqF.symm with ⟨u, hu⟩
        rcases (isUnit_quotRing_iff U (u : U.quotRing)).mp u.isUnit with ⟨c, _, hc⟩
        have hq_eq : q = c • F := by rw [← hu, ← hc, mul_comm, ← Algebra.smul_def]
        rw [hq_eq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span hF_mem)
      -- Build the graded subspace `X_diff` spanned by `symmDiffSet (C.term i) (C.term j)` and regularize it.
      let X_diff : QuotGradedSubspace U :=
        { piece := fun l =>
            if l.val + 1 ≤ d then
              Submodule.span K { q ∈ symmDiffSet (C.term i) (C.term j) | IsQuotForm U (l.val + 1) q }
            else ⊥
          isQuotForm := fun l r hr => by
            split_ifs at hr with hl
            · refine Submodule.span_induction
                (s := { q ∈ symmDiffSet (C.term i) (C.term j) | IsQuotForm U (l.val + 1) q })
                (p := fun x _ => IsQuotForm U (l.val + 1) x)
                (fun x hx => hx.2) (isQuotForm_zero_elt U _)
                (fun _ _ _ _ ha hb => bs_isQuotForm_add ha hb)
                (fun c _ _ ha => bs_isQuotForm_smul c ha) hr
            · rw [Submodule.mem_bot] at hr; subst hr; exact isQuotForm_zero_elt U _ }
      have hX_diff_dim : vecLe X_diff.dimSeq (vecLeDeg e d (ρtilde_of U.dimSeq)) := by
        intro l
        change Module.finrank K (X_diff.piece l) ≤ if l.val + 1 ≤ d then ρtilde_of U.dimSeq else 0
        split_ifs with hl
        · have : FiniteDimensional K (Submodule.span K (ℱ_ij : Set U.quotRing)) :=
            FiniteDimensional.span_of_finite K ℱ_ij.finite_toSet
          have hle_span : X_diff.piece l ≤ Submodule.span K (ℱ_ij : Set U.quotRing) := by
            rw [← hsd_span]
            simp only [X_diff, hl, ↓reduceIte]
            exact Submodule.span_mono fun _ hq => hq.1
          exact le_trans (Submodule.finrank_mono hle_span) hρ_le
        · have hbot : X_diff.piece l = ⊥ := by simp [X_diff, hl]
          rw [hbot, finrank_bot]
      have hsd_sub_Xdiff : symmDiffSet (C.term i) (C.term j) ⊆ (X_diff.subalgebra : Set U.quotRing) := by
        intro q hq
        have hq_in : q ∈ C.irredSet := by
          rcases hq with ⟨hq_irr, n, hn⟩
          refine ⟨hq_irr, ?_⟩
          by_cases hn0 : n = 0
          · subst hn0; simp at hn
          · by_cases hd1 : q ^ n ∣ C.term i
            · exact ⟨i, dvd_trans (dvd_pow_self q hn0) hd1⟩
            · have hd2 : q ^ n ∣ C.term j := by tauto
              exact ⟨j, dvd_trans (dvd_pow_self q hn0) hd2⟩
        rcases bs_irred_deg_of_dvd_term C hq_in with ⟨dq, hdq1, hdqd, hq_hom⟩
        let l : Fin e := ⟨dq - 1, by omega⟩
        have hl_eq : l.val + 1 = dq := by dsimp [l]; omega
        refine Algebra.subset_adjoin (Submodule.mem_iSup_of_mem l ?_)
        simp only [X_diff, hl_eq, hdqd, ↓reduceIte]
        exact Submodule.subset_span ⟨hq, hq_hom⟩
      have hReg := regPair_spec hμStar_asc (vecLeDeg e d (ρtilde_of U.dimSeq))
      rcases hReg.2.2.2.2 K N hN U (QuotGradedSubspace.bot U) X_diff
          (bs_bot_isLiftedStrong hU_regB) hX_diff_dim with
        ⟨W, _hDisjW, hW_strong_bot, hSubW, hW_dim_bot, _, _⟩
      rw [quotGradedSubspace_bot_sup] at hW_strong_bot
      rw [quotGradedSubspace_bot_sup, quotGradedSubspace_bot_sup] at hSubW
      rw [quotGradedSubspace_bot_dimSeq, vecAdd_zero_right] at hW_dim_bot
      have hsd_sub_W : symmDiffSet (C.term i) (C.term j) ⊆ (W.subalgebra : Set U.quotRing) :=
        Set.Subset.trans hsd_sub_Xdiff fun x hx => hSubW hx
      rcases exists_basisLift U W with ⟨mW, bW, hmW⟩
      have hW_max : W.IsLiftedStrong (strengthMax μStar Bsharp) :=
        quotGradedSubspace_isLiftedStrong_mono (fun δ l => max_le le_rfl (hBsharp_le_μStar δ l))
          hW_strong_bot
      let C1 := regC μStar (vecLeDeg e d (ρtilde_of U.dimSeq)) U.dimSeq
      let km1 : Fin k := ⟨k - 1, by omega⟩
      have hMerge := general_quotient_merge hN hk (by omega : 1 ≤ d) hde hOS24 hGOS hB
        hμStar_asc hB_le_μStar bW hW_max C hSimple hMin hEval (ne_of_lt hij) hsd_sub_W
        (D' := ξ_k km1 (vecAdd U.dimSeq C1))
        (fun α C' hC'_s hC'_m hC'_e => by
          have hα_props := hOS3a K N e mW hN he μStar hμStar_AH U W bW hW_strong_bot α
          have hα_μ : (gradedQuotSpace U bW α).IsStrong (μ_k km1) :=
            gradedSubspace_isStrong_mono (hμk_le_μStar km1) hα_props.1
          have hres := hMain_k km1 (by change 2 ≤ k - 1; omega) K (N + 1) (by omega)
            (gradedQuotSpace U bW α) C' hα_μ hC'_s hC'_m hC'_e
          have hdim_le : vecLe (gradedQuotSpace U bW α).dimSeq (vecAdd U.dimSeq C1) := fun l => by
            rw [hα_props.2.1 l]
            exact Nat.add_le_add_left (hW_dim_bot l) _
          exact ⟨hres.1, le_trans hres.2 (hξ_k_mono km1 _ _ hdim_le)⟩)
      refine ⟨hMerge.1, le_trans hMerge.2 (le_trans ?_ (le_trans (le_max_right _ _) (hx_le U.dimSeq)))⟩
      have hmW_le : mW ≤ vecNorm C1 := by rw [hmW]; exact vecNorm_mono hW_dim_bot
      have hpow1 : (1 + d) ^ (2 * mW + 2) ≤ (1 + d) ^ (2 * vecNorm C1 + 2) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hprod_le : (∏ l : Fin mW, ((bW.deg l).val + 1)) ≤ e ^ (vecNorm C1) := by
        calc (∏ l : Fin mW, ((bW.deg l).val + 1))
            ≤ ∏ _l : Fin mW, e := Finset.prod_le_prod fun l _ => (bW.deg l).isLt
          _ = e ^ mW := by simp
          _ ≤ e ^ (vecNorm C1) := Nat.pow_le_pow_right he hmW_le
      exact Nat.mul_le_mul
        (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow1)))
        hprod_le
    · -- **Branch C**: Every pair `i < j` has non-Zariski-dense `𝒰_le i j`; derive `False`.
      push Not at hBranchB
      let ltPairs : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 < p.2
      have hGen_notLe : ForGeneral K mY fun θ => ∀ p ∈ ltPairs, θ ∉ 𝒰_le p.1 p.2 := by
        refine forGeneral_finset_all ltPairs _ fun p hp => ?_
        have hnotDense := hBranchB p.1 p.2 (Finset.mem_filter.mp hp).2
        unfold IsZariskiDense at hnotDense
        push Not at hnotDense
        rcases hnotDense with ⟨g, hg, hvan⟩
        exact ⟨g, hg, fun θ hθ hmem => hθ (hvan θ hmem)⟩
      rcases forGeneral_exists (forGeneral_and hGen_𝒰₁ hGen_notLe) with
        ⟨θ_star, hθ_𝒰₁, hθ_notLe⟩
      rcases hθ_𝒰₁ with ⟨hF_nz, hSub_nz_fin, hCop_fin, hH_irred⟩
      have hLθ := hLifted.1 θ_star
      have hU'_B : (gradedQuotSpace U bY θ_star).IsStrong B :=
        gradedSubspace_isStrong_mono hB_B0 hLθ.1
      have : IsDomain (gradedQuotSpace U bY θ_star).quotRing :=
        (hB.2 K (N + 1) (by omega) _ hU'_B).2.1
      have : UniqueFactorizationMonoid (gradedQuotSpace U bY θ_star).quotRing :=
        (hB.2 K (N + 1) (by omega) _ hU'_B).2.2.1
      have hSub_nz : ∀ S : Finset (Fin k), S.Nonempty → S ≠ Finset.univ →
          gradedQuotMap U bY θ_star (∑ l ∈ S, C.term l) ≠ 0 := fun S h1 h2 =>
        hSub_nz_fin S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, h1, h2⟩)
      have hCoprime : ∀ F₁ ∈ ℐ_C, ∀ F₂ ∈ ℐ_C, F₁ ≠ F₂ →
          ∀ q : (gradedQuotSpace U bY θ_star).quotRing, Irreducible q →
            q ∣ gradedQuotMap U bY θ_star F₁ → q ∣ gradedQuotMap U bY θ_star F₂ →
            Associated q (gradedQuotVar U bY θ_star) := fun F₁ h1 F₂ h2 hne =>
        hCop_fin (F₁, F₂) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hne⟩)
      rcases bs_pushforward_simplify hk hd bY θ_star C hSimple hMin hEval hCol ℐ_C hℐ_sub hℐ_na
          hℐ_cov hF_nz hSub_nz hCoprime with
        ⟨C', _G, _hG_ne, hC'_simple, _hC'_min, hC'_eval, _hC'_mul, hC'_sd, hC'_col, hAnchor_surv⟩
      have hH_in_C' : ∀ s : Fin β, gradedQuotMap U bY θ_star (froz.H s) ∈ C'.irredSet := fun s =>
        hAnchor_surv (froz.H s) (froz.hH_bad s).1 (hH_irred s) (hLθ.2.2.2.2.2.2.2.2.2.2.1 s).2.2
      have hBig_all : ∀ i j : Fin k, i < j →
          D_0 < Module.finrank K (Submodule.span K
            { q ∈ symmDiffSet (C'.term i) (C'.term j) | ¬ Associated q (gradedQuotVar U bY θ_star) }) := by
        intro i j hij
        have hnot := hθ_notLe (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
        rw [hC'_sd i j]
        by_contra hle
        push Not at hle
        exact hnot ⟨⟨hF_nz, hSub_nz_fin, hCop_fin, hH_irred⟩, hle⟩
      have hCol_le_Bbase : strengthLe B_col B_base := fun _ _ =>
        le_trans (le_max_left _ _) (le_max_left _ _)
      have hReg1_le_Bbase : strengthLe B_reg1 B_base := fun _ _ =>
        le_trans (le_max_right _ _) (le_max_left _ _)
      have hD'_target : ∀ r : Fin k,
          ξ_k r (vecAdd (vecAdd U.dimSeq YbarMax) (vecAdd (degBasisVec e 1) ZbarMax)) ≤
            D'_of U.dimSeq := fun r =>
        Finset.le_sup (f := fun r' : Fin k =>
          ξ_k r' (vecAdd (vecAdd U.dimSeq YbarMax) (vecAdd (degBasisVec e 1) ZbarMax)))
          (Finset.mem_univ r)
      exact False.elim (bs_branch_C_contradiction hN hk hd hd3 hde hs0 hOS24 hB hμStar_asc
        hB_le_μStar hBsharp_le_μStar hCol_le_Bbase hReg1_le_Bbase hB_B0
        μ_k ξ_k hξ_k_mono hμk_le_μStar hMain_k hD'_target froz bY θ_star
        hLθ.1 hLθ.2.1 hLθ.2.2.1 hLθ.2.2.2.1 hLθ.2.2.2.2.1
        hLθ.2.2.2.2.2.2.2.1 hLθ.2.2.2.2.2.2.2.2.1 hLθ.2.2.2.2.2.2.2.2.2.1
        hLθ.2.2.2.2.2.2.2.2.2.2.1 hH_irred C' hC'_simple hC'_eval hC'_col hH_in_C' hBig_all)

end Depth4RankBound
