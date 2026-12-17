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

/-!
# BoundedStrengthCaseB: Theorem 6.7 Case B & Unified Pairwise Dichotomy Assembly

Formalizes:
- `unified_dichotomy_caseB`: Case B of Theorem 6.7 (`dim span 𝒟_{ij,d} ≤ K_d`,
  `dim span 𝒟_{ij,<d} > K_red + M_0`) via Lemma 2.7 (`StrongQuotients.bounded_dim_factorial_closure`),
  `BoundedStrength.bs_nonprime_anchors_card_le`, double counting, and
  `BoundedStrength.bs_dichotomy_lift_lower_bound`.
- `unified_pairwise_dichotomy`: full Theorem 6.7 assembling Case A (`BoundedStrength.unified_dichotomy_caseA`)
  and Case B (`unified_dichotomy_caseB`).
-/

@[expose] public section

namespace Depth4RankBound

/-- Any element of `symmDiffSet (C'.term i) (C'.term j)` divides either `C'.term i` or `C'.term j`
and hence lies in `C'.irredSet`. -/
private lemma symmDiffSet_mem_dvd_or_dvd {R : Type*} [CommMonoid R] {T₁ T₂ q : R}
    (hq : q ∈ symmDiffSet T₁ T₂) : q ∣ T₁ ∨ q ∣ T₂ := by
  rcases hq with ⟨_, n, hne⟩
  have hn : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    exact hne (by simp)
  by_cases h1 : q ^ n ∣ T₁
  · exact Or.inl (dvd_trans (dvd_pow_self q (by omega)) h1)
  · have h2 : q ^ n ∣ T₂ := by
      by_contra h2
      exact hne ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    exact Or.inr (dvd_trans (dvd_pow_self q (by omega)) h2)

/-- Every element of `symmDiffSet (C'.term i) (C'.term j)` lies in `C'.irredSet`. -/
private lemma symmDiffSet_subset_irredSet {K : Type} [Field K] {N e k d : ℕ}
    {U : GradedSubspace K N e} (C' : QuotCircuit U k d) {i j : Fin k} :
    symmDiffSet (C'.term i) (C'.term j) ⊆ C'.irredSet := by
  intro q hq
  refine ⟨hq.1, ?_⟩
  rcases symmDiffSet_mem_dvd_or_dvd hq with h1 | h2
  · exact ⟨i, h1⟩
  · exact ⟨j, h2⟩

/-- In `U'.quotRing`, the degree-`m` homogeneous component of `B * P` (for `P` homogeneous of degree
`dq`) is divisible by `P`. -/
private lemma dvd_quotHomogComp_mul_of_isQuotForm {K : Type} [Field K] {N e m dq : ℕ}
    (U' : GradedSubspace K N e) (B P : U'.quotRing) (hP : IsQuotForm U' dq P) :
    P ∣ quotHomogComp U' m (B * P) := by
  rw [bs_quotHomogComp_mul]
  refine Finset.dvd_sum fun p _ => ?_
  rw [bs_quotHomogComp_of_isQuotForm U' hP]
  split_ifs
  · exact dvd_mul_left P _
  · rw [mul_zero]; exact dvd_zero P

/-- In `U'.quotRing`, if `H` is homogeneous of degree `d` and `m < d`, then
`quotHomogComp U' m (A * H) = 0`. -/
private lemma quotHomogComp_mul_eq_zero_of_lt {K : Type} [Field K] {N e m d : ℕ}
    (U' : GradedSubspace K N e) (A H : U'.quotRing) (hH : IsQuotForm U' d H) (hmd : m < d) :
    quotHomogComp U' m (A * H) = 0 := by
  rw [bs_quotHomogComp_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp2 : p.2 ≤ m := by
    have := Finset.mem_antidiagonal.mp hp
    omega
  rw [bs_quotHomogComp_of_isQuotForm U' hH]
  simp [show d ≠ p.2 by omega]

/-- In `U'.quotRing`, if `H` is homogeneous of degree `d`, then
`quotHomogComp U' d (A * H) = c • H` for some `c : K`. -/
private lemma exists_smul_quotHomogComp_mul_eq {K : Type} [Field K] {N e d : ℕ}
    (U' : GradedSubspace K N e) (A H : U'.quotRing) (hH : IsQuotForm U' d H) :
    ∃ c : K, quotHomogComp U' d (A * H) = c • H := by
  rw [bs_quotHomogComp_mul]
  have hsum :
      ∑ p ∈ Finset.antidiagonal d, quotHomogComp U' p.1 A * quotHomogComp U' p.2 H =
        quotHomogComp U' 0 A * H := by
    rw [Finset.sum_eq_single (0, d)]
    · rw [bs_quotHomogComp_of_isQuotForm U' hH]
      simp
    · intro p hp hne
      have hpd : p.2 ≠ d := by
        intro h2
        have h1 : p.1 = 0 := by
          have := Finset.mem_antidiagonal.mp hp
          omega
        exact hne (Prod.ext h1 h2)
      rw [bs_quotHomogComp_of_isQuotForm U' hH]
      simp [Ne.symm hpd]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (zero_add d)) hnot
  rw [hsum]
  have hA0 : IsQuotForm U' 0 (quotHomogComp U' 0 A) := by
    rcases Ideal.Quotient.mk_surjective A with ⟨FA, rfl⟩
    exact ⟨MvPolynomial.homogeneousComponent 0 FA,
      MvPolynomial.homogeneousComponent_isHomogeneous 0 FA, rfl⟩
  rcases (isQuotForm_zero_iff U' _).mp hA0 with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  rw [← hc]
  exact (Algebra.smul_def c H).symm

/-- `vecNorm (vecAdd (degBasisVec e 1) ZbarMax) = 1 + vecNorm ZbarMax` whenever `1 ≤ e`. -/
private lemma vecNorm_add_degBasisVec_one {e : ℕ} (he : 1 ≤ e) (ZbarMax : Fin e → ℕ) :
    vecNorm (vecAdd (degBasisVec e 1) ZbarMax) = 1 + vecNorm ZbarMax := by
  simp only [vecNorm, vecAdd, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin e)]
  · simp [degBasisVec]
  · intro i _ hi
    have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [degBasisVec, hi0]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

/-- **Theorem 6.7, Case B (Small Degree-`d` Span, Large Degree-`< d` Span)**: When
`finrank (span 𝒟_{ij,d}) ≤ K_d` and `K_red + M_0 < finrank (span 𝒟_{ij,<d})`, Lemma 2.7
factorial closure + Theorem 6.6 + double counting + Theorem 6.1 + Lemma 2.4(ii) yield a
bad-anchor set `E` of size `≤ cIB d` outside which `finrank (span (φ T'_i △ φ T'_j)) > D'_target`
for general `γ ∈ Z(H_poly_s)`. -/
theorem unified_dichotomy_caseB {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e k d s0 β mY D'_target : ℕ}
    (hN : 1 ≤ N) (hd : 2 ≤ d) (hd3 : d ≤ 3) (hde : d ≤ e) (hs0 : 1 ≤ s0)
    (hOS24 : OS24Theorem) {B : StrengthFn e} (hB : IsAHSufficient e B)
    {U : GradedSubspace K N e} {Ystar : QuotGradedSubspace U} (bY : BasisLift Ystar mY)
    {YbarMax ZbarMax : Fin e → ℕ}
    (hY_dim : vecLe Ystar.dimSeq YbarMax)
    (θ : Fin mY → K)
    (X' : Fin β → QuotGradedSubspace (gradedQuotSpace U bY θ))
    (hX'_deg : ∀ s : Fin β, ∀ l : Fin e, d - 1 < l.val + 1 → (X' s).piece l = ⊥)
    (hU'_B : (gradedQuotSpace U bY θ).IsStrong B)
    (hU'_dim : ∀ l : Fin e, (gradedQuotSpace U bY θ).dimSeq l = U.dimSeq l + Ystar.dimSeq l)
    (hz1_prime : Prime (gradedQuotVar U bY θ))
    (hDisj : ∀ l : Fin e, (z1Subspace U bY θ).piece l ⊓ (⨆ s : Fin β, (X' s).piece l) = ⊥)
    (hX'_indep : ∀ l : Fin e, iSupIndep (fun s : Fin β => (X' s).piece l))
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
    {i j : Fin k}
    (hLeKd :
      let N_all := 1 + vecNorm ZbarMax
      let C_bad := 4 * s0 + cIB d
      let N_d := (N_all + d).choose d
      let T1 := N_d * (D'_target + d + 1).choose d
      let M1 := (C_bad + 1) * T1 + 1
      let K_d := N_d + M1
      Module.finrank K (Submodule.span K
        { q ∈ symmDiffSet (C'.term i) (C'.term j) |
          ¬ Associated q (gradedQuotVar U bY θ) ∧
          IsQuotForm (gradedQuotSpace U bY θ) d q }) ≤ K_d)
    (hCaseB :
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
      K_red + M0 < Module.finrank K (Submodule.span K
        { q ∈ symmDiffSet (C'.term i) (C'.term j) |
          ¬ Associated q (gradedQuotVar U bY θ) ∧
          ∃ dq, 1 ≤ dq ∧ dq < d ∧ IsQuotForm (gradedQuotSpace U bY θ) dq q })) :
    ∃ E : Finset (Fin β), E.card ≤ cIB d ∧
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
  have _ := hs0
  let U' := gradedQuotSpace U bY θ
  let z₁ := gradedQuotVar U bY θ
  let Z1 := z1Subspace U bY θ
  let V_all : QuotGradedSubspace U' := Z1.sup (quotSupFamily X')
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
  have hAH' := hB.2 K (N + 1) (by omega) U' hU'_B
  have : IsDomain U'.quotRing := hAH'.2.1
  have : UniqueFactorizationMonoid U'.quotRing := hAH'.2.2.1
  have hTi_ne : C'.term i ≠ 0 := List.prod_ne_zero fun h0 => C'.factor_ne_zero i 0 h0 rfl
  have hTj_ne : C'.term j ≠ 0 := List.prod_ne_zero fun h0 => C'.factor_ne_zero j 0 h0 rfl
  have hSD_fd : FiniteDimensional K (Submodule.span K (symmDiffSet (C'.term i) (C'.term j))) :=
    bs_symmDiffSet_fd hTi_ne hTj_ne
  let 𝒟_d : Set U'.quotRing :=
    { q ∈ symmDiffSet (C'.term i) (C'.term j) | ¬ Associated q z₁ ∧ IsQuotForm U' d q }
  let 𝒟_lt : Set U'.quotRing :=
    { q ∈ symmDiffSet (C'.term i) (C'.term j) |
      ¬ Associated q z₁ ∧ ∃ dq, 1 ≤ dq ∧ dq < d ∧ IsQuotForm U' dq q }
  have hDd_fd : FiniteDimensional K (Submodule.span K 𝒟_d) :=
    Submodule.finiteDimensional_of_le (Submodule.span_mono fun _ hq => hq.1)
  have hDlt_fd : FiniteDimensional K (Submodule.span K 𝒟_lt) :=
    Submodule.finiteDimensional_of_le (Submodule.span_mono fun _ hq => hq.1)
  -- Step 1: Bound `dim V_all.toSubmodule ≤ N_all` and form `ℱ = (⋃ l, V_all.piece l) ∪ 𝒟_d`.
  rcases exists_basisLift U' V_all with ⟨mV, bV, hmV⟩
  have hVall_fd : FiniteDimensional K V_all.toSubmodule := by
    rw [← bV.span_eq]
    exact FiniteDimensional.span_of_finite K (Set.finite_range _)
  have hVall_rk : Module.finrank K V_all.toSubmodule ≤ N_all := by
    calc Module.finrank K V_all.toSubmodule
        = Module.finrank K (Submodule.span K (Set.range fun l => U'.quotMap (bV.poly l))) := by
            rw [bV.span_eq]
      _ = mV := by rw [finrank_span_eq_card bV.linIndep, Fintype.card_fin]
      _ = vecNorm V_all.dimSeq := hmV
      _ ≤ vecNorm (vecAdd (degBasisVec e 1) ZbarMax) := vecNorm_mono hVall_dim
      _ = N_all := vecNorm_add_degBasisVec_one (by omega) ZbarMax
  let ℱ : Set U'.quotRing := (⋃ l : Fin e, (V_all.piece l : Set U'.quotRing)) ∪ 𝒟_d
  have hℱ_hom : ∀ F ∈ ℱ, ∃ dF, dF ≤ d ∧ IsQuotForm U' dF F := by
    rintro F (hV | hD)
    · rcases Set.mem_iUnion.mp hV with ⟨l, hl⟩
      by_cases hld : l.val + 1 ≤ d
      · exact ⟨l.val + 1, hld, V_all.isQuotForm l F hl⟩
      · have hl0 : l.val ≠ 0 := by omega
        have hZ1_bot : Z1.piece l = ⊥ := by
          change (if l.val = 0 then _ else ⊥) = ⊥
          simp [hl0]
        have hX_bot : (quotSupFamily X').piece l = ⊥ := by
          change (⨆ s : Fin β, (X' s).piece l) = ⊥
          exact iSup_eq_bot.mpr fun s => hX'_deg s l (by omega)
        have hVall_bot : V_all.piece l = ⊥ := by
          change Z1.piece l ⊔ (quotSupFamily X').piece l = ⊥
          rw [hZ1_bot, hX_bot, bot_sup_eq]
        rw [hVall_bot] at hl
        have hF0 : F = 0 := (Submodule.mem_bot K).mp hl
        rw [hF0]
        exact ⟨0, Nat.zero_le d, ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, map_zero _⟩⟩
    · exact ⟨d, le_rfl, hD.2.2⟩
  have hℱ_span : Submodule.span K ℱ = V_all.toSubmodule ⊔ Submodule.span K 𝒟_d := by
    rw [Submodule.span_union, Submodule.span_iUnion]
    congr 1
    exact iSup_congr fun l => Submodule.span_eq (V_all.piece l)
  have hℱ_fd : FiniteDimensional K (Submodule.span K ℱ) := by
    rw [hℱ_span]
    exact Submodule.finiteDimensional_sup _ _
  have hℱ_dim : Module.finrank K (Submodule.span K ℱ) ≤ N_all + K_d := by
    rw [hℱ_span]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq V_all.toSubmodule (Submodule.span K 𝒟_d)
    have hKd : Module.finrank K (Submodule.span K 𝒟_d) ≤ K_d := hLeKd
    omega
  -- Step 2: Apply Lemma 2.7 (`bounded_dim_factorial_closure`) to `ℱ`.
  rcases bounded_dim_factorial_closure (N := N + 1) (e := e) (d := d) (m := N_all + K_d)
      (by omega) (by omega) hde hB hU'_B ℱ hℱ_hom hℱ_fd hℱ_dim with
    ⟨A_ℱ, hℱ_sub, hA_fac, hA_deg⟩
  have hVall_sub_A : V_all.subalgebra ≤ A_ℱ := by
    rw [QuotGradedSubspace.subalgebra, Algebra.adjoin_le_iff]
    intro x hx
    have hx_span : x ∈ Submodule.span K (⋃ l : Fin e, (V_all.piece l : Set U'.quotRing)) := by
      rw [Submodule.span_iUnion]
      simpa [QuotGradedSubspace.toSubmodule] using hx
    refine Submodule.span_induction (p := fun y _ => y ∈ A_ℱ) ?_ (zero_mem A_ℱ)
      (fun a b _ _ ha hb => add_mem ha hb)
      (fun c a _ ha => A_ℱ.smul_mem ha c)
      hx_span
    intro y hy
    exact hℱ_sub (Or.inl hy)
  have hVs_le_Vall : ∀ s : Fin β, (Z1.sup (X' s)).toSubmodule ≤ V_all.toSubmodule := fun s => by
    refine iSup_mono fun l => sup_le_sup_left (le_iSup (fun r => (X' r).piece l) s) _
  have hVs_sub_Vall : ∀ s : Fin β, (Z1.sup (X' s)).subalgebra ≤ V_all.subalgebra := fun s =>
    Algebra.adjoin_mono (hVs_le_Vall s)
  have hH_in_A : ∀ s : Fin β, Htilde s ∈ A_ℱ := fun s =>
    hVall_sub_A (hVs_sub_Vall s (hH_mem s))
  -- Bound the degree-`≤ d - 1` part `A_lt` of `A_ℱ` by `K_red`.
  let A_lt : Submodule K U'.quotRing :=
    A_ℱ.toSubmodule ⊓ Submodule.span K { F : U'.quotRing | ∃ dF, dF ≤ d - 1 ∧ IsQuotForm U' dF F }
  have hA_lt_spec := hA_deg (d - 1)
  have hA_lt_fd : FiniteDimensional K A_lt := hA_lt_spec.1
  have hD_le :
      vecNorm (regC B (vecAdd U'.dimSeq (vecLeDeg e d (N_all + K_d))) (fun _ => 0)) ≤ D_Zhat := by
    apply vecNorm_mono
    have hμ_le : vecLe (vecAdd U'.dimSeq (vecLeDeg e d (N_all + K_d)))
        (vecAdd (vecAdd U.dimSeq YbarMax) (vecLeDeg e d (N_all + K_d))) := by
      intro l
      simp only [vecAdd]
      have h1 : U'.dimSeq l = U.dimSeq l + Ystar.dimSeq l := hU'_dim l
      have h2 : Ystar.dimSeq l ≤ YbarMax l := hY_dim l
      omega
    exact (regPair_mono hB.1 hB.1 (fun _ _ => le_rfl) hμ_le).1 (fun _ => 0)
  have hA_lt_rk : Module.finrank K A_lt ≤ K_red :=
    le_trans hA_lt_spec.2 (Nat.choose_le_choose (d - 1) (Nat.add_le_add_right hD_le (d - 1)))
  -- Step 3: Pick `M0` elements `Q u ∈ 𝒟_lt` linearly independent modulo `A_lt`.
  have hM0_dim : Module.finrank K A_lt + M0 ≤ Module.finrank K (Submodule.span K 𝒟_lt) := by
    have hCB : K_red + M0 < Module.finrank K (Submodule.span K 𝒟_lt) := hCaseB
    omega
  rcases bs_exists_linIndep_mod A_lt 𝒟_lt hM0_dim with ⟨Q, hQ_mem, hQ_li_mod⟩
  have hQ_li : LinearIndependent K Q := by
    rw [Fintype.linearIndependent_iff]
    intro c hc u
    exact congr_fun (hQ_li_mod c (hc ▸ zero_mem A_lt)) u
  have hQ_notA : ∀ u : Fin M0, Q u ∉ A_ℱ := by
    intro u huA
    rcases (hQ_mem u).2.2 with ⟨dq, _, hdq_lt, hQ_hom⟩
    have hu_lt : Q u ∈ A_lt :=
      ⟨huA, Submodule.subset_span ⟨dq, by omega, hQ_hom⟩⟩
    have hsum : (∑ v : Fin M0, (Pi.single u (1 : K) : Fin M0 → K) v • Q v) ∈ A_lt := by
      simpa [Pi.single_apply] using hu_lt
    have hzero := hQ_li_mod (Pi.single u (1 : K) : Fin M0 → K) hsum
    have h1 : (1 : K) = 0 := by simpa using congr_fun hzero u
    exact one_ne_zero h1
  have hQ_notVall : ∀ u : Fin M0, Q u ∉ V_all.subalgebra := fun u hu =>
    hQ_notA u (hVall_sub_A hu)
  -- Step 4: Bound bad anchors `N_bad u` by `cIB d` via `bs_nonprime_anchors_card_le`.
  have hz1_hom : IsQuotForm U' 1 z₁ :=
    ⟨MvPolynomial.X (Fin.last N), MvPolynomial.isHomogeneous_X K (Fin.last N), rfl⟩
  let N_bad : Fin M0 → Finset (Fin β) := fun u =>
    Finset.univ.filter fun s => ¬ (Ideal.span ({Htilde s, Q u} : Set U'.quotRing)).IsPrime
  have hN_card : ∀ u : Fin M0, (N_bad u).card ≤ cIB d := fun u => by
    rcases (hQ_mem u).2.2 with ⟨dq, hdq1, hdq_lt, hQ_hom⟩
    exact bs_nonprime_anchors_card_le (N := N + 1) (by omega) hd hd3 hde hdq1 (by omega)
      hB Z1 z₁ (fun _ => rfl) hz1_hom hz1_prime.ne_zero X' hX'_deg hDisj hX'_indep hVall_reg1
      Htilde hH_mem hH_hom hH_irred hH_nz1 hQ_hom (hQ_mem u).1.1 (hQ_notVall u)
      (N_bad u) (fun s hs => (Finset.mem_filter.mp hs).2)
  -- Step 5: Double count bad anchors to get `E` with `E.card ≤ cIB d`.
  let E : Finset (Fin β) :=
    Finset.univ.filter fun s => (Finset.univ.filter fun u : Fin M0 => s ∉ N_bad u).card ≤ T0
  have hE_card : E.card ≤ cIB d :=
    double_counting_bad_anchors N_bad hN_card rfl
  refine ⟨E, hE_card, ?_⟩
  -- Step 6: For each good surviving anchor `s ∉ E`, apply `bs_dichotomy_lift_lower_bound`.
  intro s hs_notE hs_ndvd_i hs_ndvd_j m_s b_s H_poly hH_eq hH_poly_irred
  have hm_s : m_s ≤ N_all := by
    calc m_s
        = Module.finrank K (Submodule.span K (Set.range fun l => U'.quotMap (b_s.poly l))) := by
            rw [finrank_span_eq_card b_s.linIndep, Fintype.card_fin]
      _ = Module.finrank K (Z1.sup (X' s)).toSubmodule := by rw [b_s.span_eq]
      _ ≤ Module.finrank K V_all.toSubmodule := Submodule.finrank_mono (hVs_le_Vall s)
      _ ≤ N_all := hVall_rk
  let good_s : Finset (Fin M0) := Finset.univ.filter fun u : Fin M0 => s ∉ N_bad u
  have hgood_gt : T0 < good_s.card := by
    have : ¬ good_s.card ≤ T0 := fun hle => hs_notE (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hle⟩)
    omega
  let idx : Fin (T0 + 1) → Fin M0 := fun r => (good_s.equivFin.symm ⟨r.val, by omega⟩).val
  have hidx_inj : Function.Injective idx := by
    intro r₁ r₂ heq
    have hsub : good_s.equivFin.symm ⟨r₁.val, by omega⟩ =
        good_s.equivFin.symm ⟨r₂.val, by omega⟩ := Subtype.ext heq
    have hfin := good_s.equivFin.symm.injective hsub
    exact Fin.ext (congrArg (fun x : Fin good_s.card => x.val) hfin)
  have hidx_mem : ∀ r : Fin (T0 + 1), idx r ∈ good_s := fun r =>
    (good_s.equivFin.symm ⟨r.val, by omega⟩).property
  let P_vec : Fin (T0 + 1) → U'.quotRing := fun r => Q (idx r)
  have hP_li : LinearIndependent K P_vec := hQ_li.comp idx hidx_inj
  have hP_deg : ∀ r : Fin (T0 + 1),
      ∃ degP, 1 ≤ degP ∧ degP ≤ d - 1 ∧ IsQuotForm U' degP (P_vec r) := fun r => by
    rcases (hQ_mem (idx r)).2.2 with ⟨dq, hdq1, hdq_lt, hQ_hom⟩
    exact ⟨dq, hdq1, by omega, hQ_hom⟩
  have hP_disj : Submodule.span K (Set.range P_vec) ⊓
      Submodule.span K ({MvPolynomial.aeval (fun l => U'.quotMap (b_s.poly l)) H_poly} :
        Set U'.quotRing) = ⊥ := by
    rw [hH_eq, eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    have hx_comp : quotHomogComp U' d x = 0 := by
      refine Submodule.span_induction (p := fun y _ => quotHomogComp U' d y = 0)
        ?_ (map_zero _) (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun c a _ ha => by rw [map_smul, ha, smul_zero]) hx.1
      rintro _ ⟨r, rfl⟩
      rcases hP_deg r with ⟨dq, _, hdq_le, hQ_hom⟩
      rw [bs_quotHomogComp_of_isQuotForm U' hQ_hom]
      simp [show dq ≠ d by omega]
    rcases Submodule.mem_span_singleton.mp hx.2 with ⟨c, rfl⟩
    rw [map_smul, bs_quotHomogComp_of_isQuotForm U' (hH_hom s)] at hx_comp
    simpa using hx_comp
  have hP_prime : ∀ r : Fin (T0 + 1),
      (Ideal.span ({MvPolynomial.aeval (fun l => U'.quotMap (b_s.poly l)) H_poly, P_vec r} :
        Set U'.quotRing)).IsPrime := fun r => by
    rw [hH_eq]
    have hnot := (Finset.mem_filter.mp (hidx_mem r)).2
    by_contra hnp
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hnp⟩)
  have hP_N : ∀ r : Fin (T0 + 1), ∀ F ∈ symmDiffSet (C'.term i) (C'.term j),
      F ∉ (Z1.sup (X' s)).subalgebra → ¬ Associated F (P_vec r) →
      F ∉ Ideal.span ({MvPolynomial.aeval (fun l => U'.quotMap (b_s.poly l)) H_poly, P_vec r} :
        Set U'.quotRing) := by
    intro r F hF_sd _ hF_nassoc hF_span
    rw [hH_eq] at hF_span
    rcases Ideal.mem_span_pair.mp hF_span with ⟨A, B, hAB⟩
    rcases bs_irred_deg_of_dvd_term C' (symmDiffSet_subset_irredSet C' hF_sd) with
      ⟨degF, hdegF1, hdegFd, hF_hom⟩
    rcases hP_deg r with ⟨dq, _, hdq_le, hP_hom⟩
    by_cases hlt : degF < d
    · -- Subcase `degF < d`: degree-`degF` projection kills `A * Htilde s`, leaving `P_vec r ∣ F`.
      have hcomp := congrArg (quotHomogComp U' degF) hAB.symm
      rw [bs_quotHomogComp_of_isQuotForm U' hF_hom, map_add,
        quotHomogComp_mul_eq_zero_of_lt U' A (Htilde s) (hH_hom s) hlt, zero_add] at hcomp
      simp only [↓reduceIte] at hcomp
      have hdvd : P_vec r ∣ F := hcomp ▸ dvd_quotHomogComp_mul_of_isQuotForm U' B (P_vec r) hP_hom
      rcases hdvd with ⟨u, hu⟩
      rcases hF_sd.1.isUnit_or_isUnit hu with hPu | huu
      · exact (hQ_mem (idx r)).1.1.not_isUnit hPu
      · exact hF_nassoc (Associated.symm ⟨huu.unit, by simpa using hu.symm⟩)
    · -- Subcase `degF = d`: `F ∈ 𝒟_d ⊆ A_ℱ`, and `F - c • Htilde s ∈ A_ℱ` is divisible by `P_vec r`.
      have hdeg_eq : degF = d := by omega
      subst degF
      have hF_nz1 : ¬ Associated F z₁ := by
        rintro ⟨u, hu⟩
        rcases (isUnit_quotRing_iff U' u.val).mp u.isUnit with ⟨c, hc0, hceq⟩
        have hz1_d : IsQuotForm U' d z₁ := by
          rw [← hu]
          have : F * u.val = c • F := by
            rw [← hceq, mul_comm]
            exact (Algebra.smul_def c F).symm
          rw [this]
          exact bs_isQuotForm_smul c hF_hom
        exact hz1_prime.ne_zero (isQuotForm_eq_zero_of_ne U' (by omega : d ≠ 1) hz1_d hz1_hom)
      have hF_in_A : F ∈ A_ℱ := hℱ_sub (Or.inr ⟨hF_sd, hF_nz1, hF_hom⟩)
      have hcomp := congrArg (quotHomogComp U' d) hAB.symm
      rw [bs_quotHomogComp_of_isQuotForm U' hF_hom, map_add] at hcomp
      simp only [↓reduceIte] at hcomp
      rcases exists_smul_quotHomogComp_mul_eq U' A (Htilde s) (hH_hom s) with ⟨c, hc⟩
      rw [hc] at hcomp
      have hsub_eq : F - c • Htilde s = quotHomogComp U' d (B * P_vec r) := by
        rw [hcomp, add_sub_cancel_left]
      rcases dvd_quotHomogComp_mul_of_isQuotForm U' B (P_vec r) hP_hom with ⟨B', hB'⟩
      have hfac_eq : F - c • Htilde s = P_vec r * B' := hsub_eq.trans hB'
      have hsub_in_A : F - c • Htilde s ∈ A_ℱ :=
        sub_mem hF_in_A (A_ℱ.smul_mem (hH_in_A s) c)
      have hsub_ne : F - c • Htilde s ≠ 0 := by
        intro h0
        have hFeq : F = c • Htilde s := sub_eq_zero.mp h0
        have hHdvdF : Htilde s ∣ F := ⟨algebraMap K U'.quotRing c, by
          rw [hFeq, mul_comm]
          exact Algebra.smul_def c (Htilde s)⟩
        rcases symmDiffSet_mem_dvd_or_dvd hF_sd with hi | hj
        · exact hs_ndvd_i (dvd_trans hHdvdF hi)
        · exact hs_ndvd_j (dvd_trans hHdvdF hj)
      have hsub_hom : IsQuotForm U' d (F - c • Htilde s) :=
        bs_isQuotForm_sub hF_hom (bs_isQuotForm_smul c (hH_hom s))
      have hPinA : P_vec r ∈ A_ℱ :=
        (hA_fac (F - c • Htilde s) (P_vec r) B' hsub_in_A hsub_ne hfac_eq ⟨d, hsub_hom⟩).1
      exact hQ_notA (idx r) hPinA
  have hT0_eq : T0 = (N_all + (d - 1)).choose (d - 1) * (D'_target + (d - 1) + 1).choose (d - 1) := by
    dsimp only [T0, N_dm1]
    congr 1; congr 1; omega
  exact bs_dichotomy_lift_lower_bound (N := N + 1) (m := d - 1) (N_all := N_all)
    (by omega) hd hde (by omega) (by omega) hm_s hOS24 hB b_s (hVs_sharp s)
    H_poly hH_poly_irred (hH_eq.symm ▸ hH_hom s) C'
    (hH_eq.symm ▸ hs_ndvd_i) (hH_eq.symm ▸ hs_ndvd_j)
    T0 hT0_eq P_vec hP_li hP_disj hP_deg
    (fun r => (hQ_mem (idx r)).1)
    (fun r hr => hQ_notVall (idx r) (hVs_sub_Vall s hr))
    hP_prime hP_N

/-- **Theorem 6.7 (Unified Pairwise Dichotomy in `R'_θ`)**: At a fixed general `θ` where
`C' = sim(ψ(C))` is simple minimal and `D_0 < finrank (span 𝒟_ij)`, there is a bad-anchor set
`E ⊆ Fin β` of size `≤ 4 * s0 + cIB d` outside which every surviving anchor `Htilde s` gives
`finrank (span (symmDiffSet (φ T'_i) (φ T'_j))) > D'_target` for general `γ ∈ Z(H_poly_s)`. -/
theorem unified_pairwise_dichotomy {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e k d s0 β mY D'_target : ℕ}
    (hN : 1 ≤ N) (hd : 2 ≤ d) (hd3 : d ≤ 3) (hde : d ≤ e) (hs0 : 1 ≤ s0)
    (hOS24 : OS24Theorem) {B : StrengthFn e} (hB : IsAHSufficient e B)
    {U : GradedSubspace K N e} {Ystar : QuotGradedSubspace U} (bY : BasisLift Ystar mY)
    {YbarMax ZbarMax : Fin e → ℕ}
    (hY_dim : vecLe Ystar.dimSeq YbarMax)
    (θ : Fin mY → K)
    (X' : Fin β → QuotGradedSubspace (gradedQuotSpace U bY θ))
    (hX'_deg : ∀ s : Fin β, ∀ l : Fin e, d - 1 < l.val + 1 → (X' s).piece l = ⊥)
    (hU'_B : (gradedQuotSpace U bY θ).IsStrong B)
    (hU'_dim : ∀ l : Fin e, (gradedQuotSpace U bY θ).dimSeq l = U.dimSeq l + Ystar.dimSeq l)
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
    (hBig :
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
  have _ := hs0
  let U' := gradedQuotSpace U bY θ
  let z₁ := gradedQuotVar U bY θ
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
  have hAH' := hB.2 K (N + 1) (by omega) U' hU'_B
  have : IsDomain U'.quotRing := hAH'.2.1
  have : UniqueFactorizationMonoid U'.quotRing := hAH'.2.2.1
  have hTi_ne : C'.term i ≠ 0 := List.prod_ne_zero fun h0 => C'.factor_ne_zero i 0 h0 rfl
  have hTj_ne : C'.term j ≠ 0 := List.prod_ne_zero fun h0 => C'.factor_ne_zero j 0 h0 rfl
  have hSD_fd : FiniteDimensional K (Submodule.span K (symmDiffSet (C'.term i) (C'.term j))) :=
    bs_symmDiffSet_fd hTi_ne hTj_ne
  let 𝒟_ij : Set U'.quotRing :=
    { q ∈ symmDiffSet (C'.term i) (C'.term j) | ¬ Associated q z₁ }
  let 𝒟_d : Set U'.quotRing :=
    { q ∈ symmDiffSet (C'.term i) (C'.term j) | ¬ Associated q z₁ ∧ IsQuotForm U' d q }
  let 𝒟_lt : Set U'.quotRing :=
    { q ∈ symmDiffSet (C'.term i) (C'.term j) |
      ¬ Associated q z₁ ∧ ∃ dq, 1 ≤ dq ∧ dq < d ∧ IsQuotForm U' dq q }
  have hDd_fd : FiniteDimensional K (Submodule.span K 𝒟_d) :=
    Submodule.finiteDimensional_of_le (Submodule.span_mono fun _ hq => hq.1)
  have hDlt_fd : FiniteDimensional K (Submodule.span K 𝒟_lt) :=
    Submodule.finiteDimensional_of_le (Submodule.span_mono fun _ hq => hq.1)
  have hsub : 𝒟_ij ⊆ 𝒟_d ∪ 𝒟_lt := by
    intro q ⟨hq_sd, hq_nz1⟩
    rcases bs_irred_deg_of_dvd_term C' (symmDiffSet_subset_irredSet C' hq_sd) with
      ⟨dq, hdq1, hdqd, hq_hom⟩
    by_cases hlt : dq < d
    · exact Or.inr ⟨hq_sd, hq_nz1, dq, hdq1, hlt, hq_hom⟩
    · have hdeq : dq = d := by omega
      subst hdeq
      exact Or.inl ⟨hq_sd, hq_nz1, hq_hom⟩
  have hle_span : Submodule.span K 𝒟_ij ≤ Submodule.span K 𝒟_d ⊔ Submodule.span K 𝒟_lt := by
    rw [← Submodule.span_union]
    exact Submodule.span_mono hsub
  have hsplit_rk : Module.finrank K (Submodule.span K 𝒟_ij) ≤
      Module.finrank K (Submodule.span K 𝒟_d) + Module.finrank K (Submodule.span K 𝒟_lt) := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K 𝒟_d) (Submodule.span K 𝒟_lt)
    have hmono := Submodule.finrank_mono hle_span
    omega
  by_cases hA : K_d < Module.finrank K (Submodule.span K 𝒟_d)
  · exact unified_dichotomy_caseA hN hd hd3 hde hs0 hOS24 hB bY θ X' hX'_deg hU'_B hz1_prime
      hDisj hX'_indep hVall_col hVall_reg1 hVs_sharp hVall_dim Htilde hH_mem hH_hom hH_nz1
      hH_irred C' hC'_col hA
  · have hLeKd : Module.finrank K (Submodule.span K 𝒟_d) ≤ K_d := by omega
    have hCaseB : K_red + M0 < Module.finrank K (Submodule.span K 𝒟_lt) := by
      have hB' : K_d + K_red + M0 < Module.finrank K (Submodule.span K 𝒟_ij) := hBig
      omega
    rcases unified_dichotomy_caseB hN hd hd3 hde hs0 hOS24 hB bY hY_dim θ X' hX'_deg hU'_B
        hU'_dim hz1_prime hDisj hX'_indep hVall_reg1 hVs_sharp hVall_dim Htilde hH_mem hH_hom
        hH_nz1 hH_irred C' hLeKd hCaseB with
      ⟨E, hE_card, hE_prop⟩
    exact ⟨E, by omega, hE_prop⟩

end Depth4RankBound
