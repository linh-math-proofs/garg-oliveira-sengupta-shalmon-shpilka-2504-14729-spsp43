module

public import Defs
public import Common
public import Reduction
public import Regularization
public import StrongQuotients
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# PseudoDistance: Base Case `k = 2`, Projective Covering, and Circuit-Reduction Lemmas

Formalizes Section 3 of the paper:
- `mainQuotBound_two` (`Proposition 3.2`): `𝒯(2, d, e)` with `ξ = 0`.
- `psDistLt_*`: basic properties `(P1)–(P4)` of degree-`d` pseudo-distance.
- `projective_psDist_covering` (`Proposition 3.3`): covering bound on finite projective sets with
  no `M'`-far isolated `b'`-tuple, proved from robust linear Sylvester–Gallai (`OS24Theorem (1)`).
- `general_quotient_merge`, `general_quotient_degree_drop`, `general_quotient_strength_drop`
  (`Lemma 3.5(i), (ii-a), (ii-b), (iii)`): passing to general graded quotients and lifting span.
- `surviving_minimal_subcircuit` (`Lemma 3.6`): extracting a `3 ≤ |J| ≤ k - 1` simple minimal
  sub-circuit when a graded homomorphism kills some gate while keeping all surviving pairwise
  symmetric-difference spans `> D`.
-/

@[expose] public section

namespace Depth4RankBound

/-! ## Helper Lemmas for Graded Forms, Collapses, and Finite Irreducible Representatives -/

private lemma isQuotForm_zero {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) (d : ℕ) : IsQuotForm U d 0 :=
  ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, map_zero _⟩

private lemma isQuotForm_add {K : Type} [Field K] {N e d : ℕ}
    {U : GradedSubspace K N e} {a b : U.quotRing}
    (ha : IsQuotForm U d a) (hb : IsQuotForm U d b) : IsQuotForm U d (a + b) := by
  rcases ha with ⟨Fa, hFa, rfl⟩
  rcases hb with ⟨Fb, hFb, rfl⟩
  exact ⟨Fa + Fb, hFa.add hFb, map_add _ _ _⟩

private lemma isQuotForm_smul {K : Type} [Field K] {N e d : ℕ}
    {U : GradedSubspace K N e} (c : K) {a : U.quotRing}
    (ha : IsQuotForm U d a) : IsQuotForm U d (c • a) := by
  rcases ha with ⟨Fa, hFa, rfl⟩
  refine ⟨c • Fa, ?_, map_smul _ _ _⟩
  simpa [MvPolynomial.smul_eq_C_mul] using (MvPolynomial.isHomogeneous_C (Fin N) c).mul hFa

private lemma isQuotForm_sub {K : Type} [Field K] {N e d : ℕ}
    {U : GradedSubspace K N e} {a b : U.quotRing}
    (ha : IsQuotForm U d a) (hb : IsQuotForm U d b) : IsQuotForm U d (a - b) := by
  rw [sub_eq_add_neg, ← neg_one_smul K b]
  exact isQuotForm_add ha (isQuotForm_smul (-1) hb)

private lemma isQuotForm_mul {K : Type} [Field K] {N e d₁ d₂ : ℕ}
    {U : GradedSubspace K N e} {a b : U.quotRing}
    (ha : IsQuotForm U d₁ a) (hb : IsQuotForm U d₂ b) : IsQuotForm U (d₁ + d₂) (a * b) := by
  rcases ha with ⟨Fa, hFa, rfl⟩
  rcases hb with ⟨Fb, hFb, rfl⟩
  exact ⟨Fa * Fb, hFa.mul hFb, map_mul _ _ _⟩

private lemma hasQuotCollapse_mono_pos {K : Type} [Field K] {N e d t₁ t₂ : ℕ}
    {U : GradedSubspace K N e} {F : U.quotRing}
    (ht1 : 1 ≤ t₁) (hle : t₁ ≤ t₂) (h : HasQuotCollapse U d t₁ F) :
    HasQuotCollapse U d t₂ F := by
  rcases h with ⟨G, degG, hdeg, hmem⟩
  let idx : Fin t₂ → Fin t₁ := fun j =>
    if hj : j.val < t₁ then ⟨j.val, hj⟩ else ⟨0, ht1⟩
  refine ⟨fun j => G (idx j), fun j => degG (idx j), fun j => hdeg (idx j), ?_⟩
  refine Ideal.span_mono ?_ hmem
  rintro _ ⟨j, rfl⟩
  refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hle⟩, ?_⟩
  simp [idx, j.isLt]

private lemma hasQuotCollapse_zero_eq_zero {K : Type} [Field K] {N e d : ℕ}
    {U : GradedSubspace K N e} {F : U.quotRing}
    (h : HasQuotCollapse U d 0 F) : F = 0 := by
  rcases h with ⟨G, _, _, hmem⟩
  have hr : Set.range G = ∅ := Set.range_eq_empty G
  rw [hr, Ideal.span_empty, Ideal.mem_bot] at hmem
  exact hmem

private lemma hasQuotCollapse_smul {K : Type} [Field K] {N e d t : ℕ}
    {U : GradedSubspace K N e} {F : U.quotRing} (c : K)
    (h : HasQuotCollapse U d t F) : HasQuotCollapse U d t (c • F) := by
  rcases h with ⟨G, degG, hdeg, hmem⟩
  refine ⟨G, degG, hdeg, ?_⟩
  rw [Algebra.smul_def c F]
  exact Ideal.mul_mem_left _ _ hmem

private lemma quotCircuit_term_ne_zero {K : Type} [Field K] {N e k d : ℕ}
    {U : GradedSubspace K N e} [IsDomain U.quotRing]
    (C : QuotCircuit U k d) (i : Fin k) : C.term i ≠ 0 := by
  rw [QuotCircuit.term]
  exact List.prod_ne_zero (fun h0 => C.factor_ne_zero i 0 h0 rfl)

private lemma quotCircuit_irredSet_finset_reps {K : Type} [Field K] {N e k d : ℕ}
    {U : GradedSubspace K N e} [IsDomain U.quotRing] [UniqueFactorizationMonoid U.quotRing]
    (C : QuotCircuit U k d) :
    ∃ ℱ : Finset U.quotRing,
      (ℱ : Set U.quotRing) ⊆ C.irredSet ∧
      Submodule.span K (ℱ : Set U.quotRing) = Submodule.span K C.irredSet := by
  classical
  let ℱ : Finset U.quotRing :=
    Finset.univ.biUnion fun i : Fin k =>
      (UniqueFactorizationMonoid.factors (C.term i)).toFinset
  refine ⟨ℱ, ?_, le_antisymm ?_ ?_⟩
  · intro q hq
    simp only [ℱ, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Multiset.mem_toFinset] at hq
    rcases hq with ⟨i, hi⟩
    have hti : C.term i ≠ 0 := quotCircuit_term_ne_zero C i
    refine ⟨UniqueFactorizationMonoid.irreducible_of_factor q hi, i,
      (UniqueFactorizationMonoid.factors_prod hti).dvd_iff_dvd_right.mp (Multiset.dvd_prod hi)⟩
  · refine Submodule.span_mono ?_
    intro q hq
    simp only [ℱ, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Multiset.mem_toFinset] at hq
    rcases hq with ⟨i, hi⟩
    have hti : C.term i ≠ 0 := quotCircuit_term_ne_zero C i
    exact ⟨UniqueFactorizationMonoid.irreducible_of_factor q hi, i,
      (UniqueFactorizationMonoid.factors_prod hti).dvd_iff_dvd_right.mp (Multiset.dvd_prod hi)⟩
  · refine Submodule.span_le.mpr ?_
    rintro q ⟨hq_irr, i, hq_dvd⟩
    have hti : C.term i ≠ 0 := quotCircuit_term_ne_zero C i
    rcases UniqueFactorizationMonoid.exists_mem_factors_of_dvd hti hq_irr hq_dvd with
      ⟨p, hp_mem, hp_assoc⟩
    rcases hp_assoc with ⟨u, hu⟩
    rcases (isUnit_quotRing_iff U (u : U.quotRing)).mp u.isUnit with ⟨c, hc0, hc⟩
    have hq_eq : q = c⁻¹ • p := by
      rw [← hu, Algebra.smul_def c⁻¹ (q * ↑u), ← hc, mul_left_comm, ← map_mul,
        inv_mul_cancel₀ hc0, map_one, mul_one]
    rw [hq_eq]
    refine Submodule.smul_mem _ c⁻¹ (Submodule.subset_span ?_)
    simp only [ℱ, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Multiset.mem_toFinset]
    exact ⟨i, hp_mem⟩

private lemma quotCircuit_irredSet_finiteDimensional {K : Type} [Field K] {N e k d : ℕ}
    {U : GradedSubspace K N e} [IsDomain U.quotRing] [UniqueFactorizationMonoid U.quotRing]
    (C : QuotCircuit U k d) :
    FiniteDimensional K (Submodule.span K C.irredSet) := by
  rcases quotCircuit_irredSet_finset_reps C with ⟨ℱ, _, hspan⟩
  rw [← hspan]
  exact FiniteDimensional.span_of_finite K ℱ.finite_toSet

/-- **Proposition 3.2 (`𝒯(2, d, e)`)**: Base case `k = 2` for all `1 ≤ d ≤ e`, with `ξ = 0`. -/
theorem mainQuotBound_two {d e : ℕ} (hd : 1 ≤ d) (hde : d ≤ e) (hAH20 : AH20Theorem) :
    MainQuotBound 2 d e := by
  rcases hAH20 e (le_trans hd hde) with ⟨B, hB⟩
  refine ⟨B, fun _ => 0, hB.1, fun _ _ _ => le_rfl, ?_⟩
  intro K _ _ _ N hN U C hU hSimple _ hEval
  have hsum : C.term 0 + C.term 1 = 0 := by
    simpa [QuotCircuit.eval, Fin.sum_univ_two] using hEval
  have h1 : C.term 1 = -C.term 0 := eq_neg_of_add_eq_zero_right hsum
  have hdiv : ∀ i : Fin 2, C.term 0 ∣ C.term i := by
    intro i
    fin_cases i
    · exact dvd_refl _
    · change C.term 0 ∣ C.term 1
      rw [h1]; exact dvd_neg.mpr (dvd_refl (C.term 0))
  have hu0 : IsUnit (C.term 0) := hSimple (C.term 0) hdiv
  have hu1 : IsUnit (C.term 1) := by rw [h1]; exact hu0.neg
  have hempty : C.irredSet = ∅ := by
    ext q
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hq_irr, i, hq_dvd⟩
    have hui : IsUnit (C.term i) := by fin_cases i <;> assumption
    exact hq_irr.not_isUnit (isUnit_of_dvd_unit hq_dvd hui)
  rw [hempty, Submodule.span_empty]
  exact ⟨inferInstance, by simp⟩

/-- Subadditivity of `PsDistLt` (`§3.2`, `(P2)`). -/
theorem psDistLt_add {K : Type} [Field K] {N e d s₁ s₂ : ℕ}
    {U : GradedSubspace K N e} {V : QuotGradedSubspace U} {F₁ F₂ : U.quotRing}
    (h₁ : PsDistLt d s₁ F₁ V) (h₂ : PsDistLt d s₂ F₂ V) :
    PsDistLt d (s₁ + s₂) (F₁ + F₂) V := by
  rcases h₁ with ⟨hs₁, Q₁, hQ₁V, hQ₁d, hc₁⟩
  rcases h₂ with ⟨hs₂, Q₂, hQ₂V, hQ₂d, hc₂⟩
  refine ⟨by omega, Q₁ + Q₂, V.subalgebra.add_mem hQ₁V hQ₂V, isQuotForm_add hQ₁d hQ₂d, ?_⟩
  have hsub : (F₁ + F₂) - (Q₁ + Q₂) = (F₁ - Q₁) + (F₂ - Q₂) := by ring
  rcases hc₁ with rfl | hc₁
  · rcases hc₂ with rfl | hc₂
    · exact Or.inl rfl
    · by_cases ht₂ : s₂ - 1 = 0
      · rw [ht₂] at hc₂
        have hF₂ : F₂ = Q₂ := sub_eq_zero.mp (hasQuotCollapse_zero_eq_zero hc₂)
        exact Or.inl (by rw [hF₂])
      · refine Or.inr ?_
        rw [hsub, sub_self, zero_add]
        exact hasQuotCollapse_mono_pos (by omega) (by omega) hc₂
  · rcases hc₂ with rfl | hc₂
    · by_cases ht₁ : s₁ - 1 = 0
      · rw [ht₁] at hc₁
        have hF₁ : F₁ = Q₁ := sub_eq_zero.mp (hasQuotCollapse_zero_eq_zero hc₁)
        exact Or.inl (by rw [hF₁])
      · refine Or.inr ?_
        rw [hsub, sub_self, add_zero]
        exact hasQuotCollapse_mono_pos (by omega) (by omega) hc₁
    · by_cases ht₁ : s₁ - 1 = 0
      · rw [ht₁] at hc₁
        have hF₁ : F₁ = Q₁ := sub_eq_zero.mp (hasQuotCollapse_zero_eq_zero hc₁)
        by_cases ht₂ : s₂ - 1 = 0
        · rw [ht₂] at hc₂
          have hF₂ : F₂ = Q₂ := sub_eq_zero.mp (hasQuotCollapse_zero_eq_zero hc₂)
          exact Or.inl (by rw [hF₁, hF₂])
        · refine Or.inr ?_
          rw [hsub, hF₁, sub_self, zero_add]
          exact hasQuotCollapse_mono_pos (by omega) (by omega) hc₂
      · by_cases ht₂ : s₂ - 1 = 0
        · rw [ht₂] at hc₂
          have hF₂ : F₂ = Q₂ := sub_eq_zero.mp (hasQuotCollapse_zero_eq_zero hc₂)
          refine Or.inr ?_
          rw [hsub, hF₂, sub_self, add_zero]
          exact hasQuotCollapse_mono_pos (by omega) (by omega) hc₁
        · refine Or.inr ?_
          rcases hc₁ with ⟨G₁, degG₁, hdeg₁, hmem₁⟩
          rcases hc₂ with ⟨G₂, degG₂, hdeg₂, hmem₂⟩
          have hcomb : HasQuotCollapse U d ((s₁ - 1) + (s₂ - 1)) ((F₁ + F₂) - (Q₁ + Q₂)) := by
            refine ⟨Fin.addCases G₁ G₂, Fin.addCases degG₁ degG₂, ?_, ?_⟩
            · intro j
              refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
              · simpa using hdeg₁ j₁
              · simpa using hdeg₂ j₂
            · rw [hsub]
              refine Ideal.add_mem _ (Ideal.span_mono ?_ hmem₁) (Ideal.span_mono ?_ hmem₂)
              · rintro _ ⟨j₁, rfl⟩
                exact ⟨Fin.castAdd (s₂ - 1) j₁, by simp⟩
              · rintro _ ⟨j₂, rfl⟩
                exact ⟨Fin.natAdd (s₁ - 1) j₂, by simp⟩
          exact hasQuotCollapse_mono_pos (by omega) (by omega) hcomb

/-- Monotonicity of `PsDistLt` in `V.subalgebra` (`§3.2`, `(P3)`). -/
theorem psDistLt_mono_subalgebra {K : Type} [Field K] {N e d s : ℕ}
    {U : GradedSubspace K N e} {V V' : QuotGradedSubspace U} {F : U.quotRing}
    (hSub : V.subalgebra ≤ V'.subalgebra) (h : PsDistLt d s F V) :
    PsDistLt d s F V' := by
  rcases h with ⟨hs, Q, hQ, hQd, hcol⟩
  exact ⟨hs, Q, hSub hQ, hQd, hcol⟩

/-- An `s`-collapse implies `PsDistLt d (s + 1) F V` (`§3.2`, `(P3)`). -/
theorem psDistLt_of_collapse {K : Type} [Field K] {N e d s : ℕ}
    {U : GradedSubspace K N e} {V : QuotGradedSubspace U} {F : U.quotRing}
    (h : HasQuotCollapse U d s F) : PsDistLt d (s + 1) F V := by
  refine ⟨Nat.le_add_left 1 s, 0, V.subalgebra.zero_mem, isQuotForm_zero U d, Or.inr ?_⟩
  simpa using h

/-- **Proposition 3.3 (Projective Pseudo-Distance Covering)**: Given a finite set `𝒢` of nonzero
degree-`d` forms in `R_d` outside `K[V_core]_d` (pairwise linearly independent modulo
`K[V_core]_d`) such that no `b'`-tuple of `𝒢` is both `M'`-far over `V_base` (modulo `K[V_core]_d`)
and projectively isolated in `𝒢`, there exists a subset `H' ⊆ 𝒢` of size bounded solely by a
constant `coverSize b'` (using `OS24Theorem (1)` with constant `12 / δ`) such that every `F ∈ 𝒢`
satisfies `PsDistLt d (3 ^ b' * M') F (V_base ⊔ span H')`. -/
def coverSize (b' : ℕ) : ℕ :=
  12 * 4 ^ (b' + 1) + b' ^ 3

/-! ## Abstract Projective Pseudo-Distance Covering (`Proposition 3.3`) -/

private lemma fin_sum_split {K Q : Type*} [Field K] [AddCommGroup Q] [Module K Q]
    {m n : ℕ} (hmn : m + 1 = n) (T : Fin m → Q) (g : Q) (c : Fin n → K) :
    ∑ j : Fin n, c j • (if hj : j.val < m then T ⟨j.val, hj⟩ else g) =
    (∑ j : Fin m, c ⟨j.val, by omega⟩ • T j) + c ⟨m, by omega⟩ • g := by
  subst hmn
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [j.isLt]; rfl
  · simp; rfl

private lemma finset_span_subset_card_le_finrank {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (S : Finset V) :
    ∃ B : Finset V, B ⊆ S ∧
      Submodule.span K (B : Set V) = Submodule.span K (S : Set V) ∧
      B.card ≤ Module.finrank K (Submodule.span K (S : Set V)) := by
  classical
  rcases exists_linearIndependent K (S : Set V) with ⟨t, htS, hspan, hli⟩
  have ht_fin : t.Finite := S.finite_toSet.subset htS
  let B : Finset V := ht_fin.toFinset
  have hB_coe : (B : Set V) = t := ht_fin.coe_toFinset
  refine ⟨B, ?_, by rw [hB_coe, hspan], ?_⟩
  · intro x hx
    exact Finset.mem_coe.mp (htS (hB_coe ▸ Finset.mem_coe.mpr hx))
  · have hliB : LinearIndependent K (fun x : B => (x : V)) := by
      have : LinearIndependent K (fun x : t => (x : V)) := hli
      exact this.comp (fun x : B => ⟨x.val, hB_coe ▸ x.property⟩) (fun x y h =>
        Subtype.ext (by simpa using congrArg Subtype.val h))
    have hrange : Set.range (fun x : B => (x : V)) = (B : Set V) := by
      ext v; simp
    have hcard : B.card = Module.finrank K (Submodule.span K (B : Set V)) := by
      have h1 := finrank_span_eq_card hliB
      rw [hrange, Fintype.card_coe] at h1
      exact h1.symm
    rw [hcard, hB_coe, hspan]

private lemma linearIndependent_pair_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {u v : V} (hu : u ≠ 0) :
    LinearIndependent K ![u, v] ↔ v ∉ Submodule.span K ({u} : Set V) := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hli hv
    rw [Submodule.mem_span_singleton] at hv
    rcases hv with ⟨c, hc⟩
    have h0 : ∑ i : Fin 2, (![c, -1] i) • (![u, v] i) = 0 := by
      simp [Fin.sum_univ_two, hc]
    have h1 := hli ![c, -1] h0 1
    simp at h1
  · intro hv c hc i
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    by_cases hc1 : c 1 = 0
    · rw [hc1, zero_smul, add_zero] at hc
      have hc0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right hu
      fin_cases i <;> assumption
    · exfalso
      apply hv
      rw [Submodule.mem_span_singleton]
      refine ⟨-(c 1)⁻¹ * c 0, ?_⟩
      have h1 : c 1 • v = -(c 0 • u) := eq_neg_of_add_eq_zero_right hc
      have h2 := congrArg (fun x => (c 1)⁻¹ • x) h1
      simp only [smul_smul, inv_mul_cancel₀ hc1, one_smul, smul_neg] at h2
      rw [h2, neg_mul, neg_smul]

private lemma four_pow_ge_sixteen_mul (b : ℕ) (hb : 2 ≤ b) : 16 * (b - 1) ≤ 4 ^ b := by
  induction b with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 1
    · subst hn; norm_num
    · have hn2 : 2 ≤ n := by omega
      have h1 := ih hn2
      rw [pow_succ]
      omega

private def coverRec (b : ℕ) : ℕ :=
  match b with
  | 0 => 0
  | 1 => 0
  | n + 2 => coverRec (n + 1) + (n + 2) + 6 * 4 ^ (n + 2) + 2 * (n + 1) ^ 2

private lemma coverRec_le_aux (b : ℕ) (hb : 1 ≤ b) : coverRec b ≤ 8 * 4 ^ b + b ^ 3 := by
  induction b with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [coverRec]
    | succ m =>
      have h1 := ih (by omega)
      simp only [coverRec]
      have hpow : 4 ^ (m + 2) = 4 * 4 ^ (m + 1) := by ring
      have hcube : (m + 1) ^ 3 + (m + 2) + 2 * (m + 1) ^ 2 ≤ (m + 2) ^ 3 := by nlinarith
      linarith

private lemma coverRec_le_coverSize (b : ℕ) (hb : 1 ≤ b) : coverRec b ≤ coverSize b := by
  have h1 := coverRec_le_aux b hb
  unfold coverSize
  have hpow : 4 ^ (b + 1) = 4 * 4 ^ b := by ring
  omega

/-- Predicate `D_lt_Y D_lt Y s x`: `x` is within pseudo-distance `< s` of the subspace `Y`. -/
private def DltY {K Q : Type*} [Field K] [AddCommGroup Q] [Module K Q]
    (D_lt : ℕ → Q → Prop) (Y : Submodule K Q) (s : ℕ) (x : Q) : Prop :=
  ∃ y ∈ Y, D_lt s (x - y)

private lemma dltY_of_mem {K Q : Type*} [Field K] [AddCommGroup Q] [Module K Q]
    {D_lt : ℕ → Q → Prop} (hD0 : ∀ s, 1 ≤ s → D_lt s 0)
    {Y : Submodule K Q} {s : ℕ} (hs : 1 ≤ s) {x : Q} (hx : x ∈ Y) :
    DltY D_lt Y s x :=
  ⟨x, hx, by simpa using hD0 s hs⟩

private lemma dltY_mono_sub {K Q : Type*} [Field K] [AddCommGroup Q] [Module K Q]
    {D_lt : ℕ → Q → Prop} {Y₁ Y₂ : Submodule K Q} (hY : Y₁ ≤ Y₂) {s : ℕ} {x : Q}
    (h : DltY D_lt Y₁ s x) : DltY D_lt Y₂ s x := by
  rcases h with ⟨y, hy, hD⟩
  exact ⟨y, hY hy, hD⟩

private lemma dltY_smul {K Q : Type*} [Field K] [AddCommGroup Q] [Module K Q]
    {D_lt : ℕ → Q → Prop} (hDsmul : ∀ s (c : K) x, c ≠ 0 → D_lt s x → D_lt s (c • x))
    {Y : Submodule K Q} {s : ℕ} {c : K} (hc : c ≠ 0) {x : Q}
    (h : DltY D_lt Y s x) : DltY D_lt Y s (c • x) := by
  rcases h with ⟨y, hy, hD⟩
  refine ⟨c • y, Y.smul_mem c hy, ?_⟩
  rw [← smul_sub]
  exact hDsmul s c (x - y) hc hD

private lemma dltY_add {K Q : Type*} [Field K] [AddCommGroup Q] [Module K Q]
    {D_lt : ℕ → Q → Prop} (hDadd : ∀ s₁ s₂ x₁ x₂, D_lt s₁ x₁ → D_lt s₂ x₂ → D_lt (s₁ + s₂) (x₁ + x₂))
    {Y : Submodule K Q} {s₁ s₂ : ℕ} {x₁ x₂ : Q}
    (h₁ : DltY D_lt Y s₁ x₁) (h₂ : DltY D_lt Y s₂ x₂) :
    DltY D_lt Y (s₁ + s₂) (x₁ + x₂) := by
  rcases h₁ with ⟨y₁, hy₁, hD₁⟩
  rcases h₂ with ⟨y₂, hy₂, hD₂⟩
  refine ⟨y₁ + y₂, Y.add_mem hy₁ hy₂, ?_⟩
  have heq : (x₁ + x₂) - (y₁ + y₂) = (x₁ - y₁) + (x₂ - y₂) := by abel
  rw [heq]
  exact hDadd s₁ s₂ _ _ hD₁ hD₂

private lemma dltY_mono_s {K Q : Type*} [Field K] [AddCommGroup Q] [Module K Q]
    {D_lt : ℕ → Q → Prop} (hDmono : ∀ s₁ s₂ x, s₁ ≤ s₂ → D_lt s₁ x → D_lt s₂ x)
    {Y : Submodule K Q} {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) {x : Q}
    (h : DltY D_lt Y s₁ x) : DltY D_lt Y s₂ x := by
  rcases h with ⟨y, hy, hD⟩
  exact ⟨y, hy, hDmono s₁ s₂ _ hs hD⟩

private lemma dltY_sup {K Q : Type*} [Field K] [AddCommGroup Q] [Module K Q]
    {D_lt : ℕ → Q → Prop} {Y₁ Y₂ : Submodule K Q} {s : ℕ} {x : Q} :
    DltY (DltY D_lt Y₁) Y₂ s x ↔ DltY D_lt (Y₁ ⊔ Y₂) s x := by
  constructor
  · rintro ⟨y₂, hy₂, y₁, hy₁, hD⟩
    refine ⟨y₁ + y₂, Submodule.add_mem_sup hy₁ hy₂, ?_⟩
    have heq : x - (y₁ + y₂) = x - y₂ - y₁ := by abel
    rwa [heq]
  · rintro ⟨y, hy, hD⟩
    rw [Submodule.mem_sup] at hy
    rcases hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    refine ⟨y₂, hy₂, y₁, hy₁, ?_⟩
    have heq : x - y₂ - y₁ = x - (y₁ + y₂) := by abel
    rwa [heq]

/-- Step 1 of Proposition 3.3: dense covered subset when `b' ≥ 2` and `𝒢_w = ∅`. -/
private lemma abstract_covering_step1 {K Q : Type} [Field K] [CharZero K]
    [AddCommGroup Q] [Module K Q]
    {D_lt : ℕ → Q → Prop}
    (hD0 : ∀ s, 1 ≤ s → D_lt s 0)
    (hDsmul : ∀ s (c : K) x, c ≠ 0 → D_lt s x → D_lt s (c • x))
    (hOS24_1 : ∀ (V : Type) [AddCommGroup V] [Module K V]
      (r δ_num δ_den : ℕ), 1 ≤ δ_num → δ_num ≤ δ_den →
      ∀ (U : Submodule K V) [FiniteDimensional K U], Module.finrank K U ≤ r →
      ∀ (F : Finset V),
        (∀ v ∈ F, v ≠ 0) →
        (∀ u ∈ F, ∀ v ∈ F, u ≠ v → LinearIndependent K ![u, v]) →
        (∀ v ∈ F, v ∉ U →
          ∃ S : Finset V, S ⊆ F ∧
            δ_num * (F.card - 1) ≤ δ_den * S.card ∧
            ∀ w ∈ S, w ≠ v ∧ w ∉ U ∧
              ((∃ x ∈ F, x ≠ v ∧ x ≠ w ∧ x ∈ Submodule.span K ({v, w} : Set V)) ∨
               (∃ u ∈ U, u ≠ 0 ∧ u ∈ Submodule.span K ({v, w} : Set V)))) →
        Module.finrank K (Submodule.span K (F : Set V)) ≤ r + (12 * δ_den) / δ_num)
    {M' b' : ℕ} (hM' : 1 ≤ M') (hb' : 2 ≤ b')
    (𝒢 : Finset Q) (h𝒢_ne : 𝒢.Nonempty)
    (h𝒢_nz : ∀ g ∈ 𝒢, g ≠ 0)
    (h𝒢_pind : ∀ g₁ ∈ 𝒢, ∀ g₂ ∈ 𝒢, g₁ ≠ g₂ → LinearIndependent K ![g₁, g₂])
    (h𝒢_far : ∀ g ∈ 𝒢, ¬ D_lt M' g)
    (hNoFarIso : ∀ (T : Fin b' → Q),
      (∀ j, T j ∈ 𝒢) → LinearIndependent K T →
      (∀ c : Fin b' → K, c ≠ 0 → ¬ D_lt M' (∑ j, c j • T j)) →
      ∃ g ∈ 𝒢, (∀ j, g ≠ T j) ∧ g ∈ Submodule.span K (Set.range T)) :
    ∃ H : Finset Q, H ⊆ 𝒢 ∧ H.card ≤ b' + 6 * 4 ^ b' ∧
      ∃ 𝒢_c : Finset Q, 𝒢_c ⊆ 𝒢 ∧ 𝒢.card ≤ 4 ^ (b' - 1) * 𝒢_c.card ∧
        ∀ g ∈ 𝒢_c, DltY D_lt (Submodule.span K (H : Set Q)) M' g := by
  classical
  by_cases hsmall : 𝒢.card ≤ 4 ^ b'
  · refine ⟨𝒢, Finset.Subset.refl _, ?_, 𝒢, Finset.Subset.refl _, ?_, fun g hg =>
      dltY_of_mem hD0 hM' (Submodule.subset_span (Finset.mem_coe.mpr hg))⟩
    · omega
    · exact Nat.le_mul_of_pos_left _ (by positivity)
  push Not at hsmall
  have h16 : 16 * (b' - 1) < 𝒢.card := lt_of_le_of_lt (four_pow_ge_sixteen_mul b' hb') hsmall
  -- Define `IsFarTuple t T` and `depSet t T` for any `t`-tuple `T : Fin t → Q`.
  let IsFarTuple : ∀ (t : ℕ), (Fin t → Q) → Prop := fun t T =>
    (∀ j, T j ∈ 𝒢) ∧ LinearIndependent K T ∧
    (∀ c : Fin t → K, c ≠ 0 → ¬ D_lt M' (∑ j, c j • T j))
  let depSet : ∀ (t : ℕ), (Fin t → Q) → Finset Q := fun t T =>
    let Y := Submodule.span K (Set.range T)
    (𝒢 \ Finset.univ.image T).filter fun h =>
      DltY D_lt Y M' h ∨ t + 1 < (𝒢.filter fun p => p ∈ Y ⊔ Submodule.span K ({h} : Set Q)).card
  -- For `r = 1`, the empty `0`-tuple is `M'`-far with `depSet = ∅`.
  let P_sparse : ℕ → Prop := fun r =>
    1 ≤ r ∧ r ≤ b' - 1 ∧
    ∃ T : Fin (r - 1) → Q, IsFarTuple (r - 1) T ∧ 4 ^ (b' - r) * (depSet (r - 1) T).card < 𝒢.card
  have hP1 : P_sparse 1 := by
    refine ⟨le_rfl, by omega, (Fin.elim0 : Fin 0 → Q), ⟨fun j => j.elim0,
      (linearIndependent_empty_type : LinearIndependent K (Fin.elim0 : Fin 0 → Q)),
      fun c hc => absurd (funext fun j => j.elim0) hc⟩, ?_⟩
    have hdep0 : depSet 0 Fin.elim0 = ∅ := by
      ext h
      simp only [depSet, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ,
        true_and, Finset.notMem_empty, iff_false, not_and, not_or, not_lt]
      rintro ⟨hmem, _⟩
      have hY0 : Submodule.span K (Set.range (Fin.elim0 : Fin 0 → Q)) = ⊥ := by simp
      refine ⟨?_, ?_⟩
      · rintro ⟨y, hy, hD⟩
        rw [hY0, Submodule.mem_bot] at hy
        subst hy
        rw [sub_zero] at hD
        exact h𝒢_far h hmem hD
      · rw [hY0, bot_sup_eq]
        have hsub : (𝒢.filter fun p => p ∈ Submodule.span K ({h} : Set Q)) ⊆ {h} := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hp𝒢, hpspan⟩
          rw [Finset.mem_singleton]
          by_contra hne
          exact ((linearIndependent_pair_iff (h𝒢_nz h hmem)).mp (h𝒢_pind h hmem p hp𝒢 (Ne.symm hne))) hpspan
        exact le_trans (Finset.card_le_card hsub) (by simp)
    change 4 ^ (b' - 1) * (depSet 0 Fin.elim0).card < 𝒢.card
    rw [hdep0, Finset.card_empty, mul_zero]
    exact Finset.card_pos.mpr h𝒢_ne
  -- Choose the maximal `r ∈ {1, ..., b' - 1}` satisfying `P_sparse r`.
  let S_r : Finset ℕ := (Finset.Icc 1 (b' - 1)).filter P_sparse
  have hS_ne : S_r.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hP1⟩⟩
  let r := S_r.max' hS_ne
  have hr_mem : r ∈ S_r := Finset.max'_mem S_r hS_ne
  have hr_spec : P_sparse r := (Finset.mem_filter.mp hr_mem).2
  rcases hr_spec with ⟨hr1, hrb, T, hT_far, hT_sparse⟩
  have hr_max : ∀ r', r < r' → r' ≤ b' - 1 → ¬ P_sparse r' := by
    intro r' hlt hle hPr'
    have hmem' : r' ∈ S_r := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, hPr'⟩
    exact not_le_of_gt hlt (Finset.le_max' S_r r' hmem')
  let d_r := 4 ^ (b' - r)
  have hd_r_ge4 : 4 ≤ d_r := by
    have h1 : 1 ≤ b' - r := by omega
    calc 4 = 4 ^ 1 := by ring
      _ ≤ 4 ^ (b' - r) := Nat.pow_le_pow_right (by norm_num) h1
  -- Every `M'`-far `r`-tuple `T'` satisfies `4 * (𝒢.card - r) ≤ d_r * (depSet r T').card`.
  have hEveryR : ∀ T' : Fin r → Q, IsFarTuple r T' →
      4 * (𝒢.card - r) ≤ d_r * (depSet r T').card := by
    intro T' hT'_far
    by_cases htop : r = b' - 1
    · -- At `r = b' - 1`, `d_r = 4` and every `h ∈ 𝒢 \ image T'` is `T'`-dependent.
      have hdr4 : d_r = 4 := by
        dsimp [d_r]
        have : b' - r = 1 := by omega
        rw [this, pow_one]
      have hdep_all : depSet r T' = 𝒢 \ Finset.univ.image T' := by
        ext h
        simp only [depSet, Finset.mem_filter, and_iff_left_iff_imp]
        intro hh
        rcases Finset.mem_sdiff.mp hh with ⟨hh𝒢, hhNotT'⟩
        by_cases hclose : DltY D_lt (Submodule.span K (Set.range T')) M' h
        · exact Or.inl hclose
        · right
          -- Extend `T'` by `h` to an `M'`-far `b'`-tuple `T''`.
          have hbr : r + 1 = b' := by omega
          let T'' : Fin b' → Q := fun j =>
            if hj : j.val < r then T' ⟨j.val, hj⟩ else h
          have hT''_mem : ∀ j, T'' j ∈ 𝒢 := by
            intro j; dsimp [T'']; split_ifs with hj
            · exact hT'_far.1 _
            · exact hh𝒢
          have hT''_li : LinearIndependent K T'' := by
            rw [Fintype.linearIndependent_iff]
            intro c hc
            let c_last : K := c ⟨r, by omega⟩
            have hsum : (∑ j : Fin r, c ⟨j.val, by omega⟩ • T' j) + c_last • h = 0 := by
              rw [← fin_sum_split hbr T' h c]; exact hc
            by_cases hcl : c_last = 0
            · rw [hcl, zero_smul, add_zero] at hsum
              have hc' := Fintype.linearIndependent_iff.mp hT'_far.2.1 (fun j => c ⟨j.val, by omega⟩) hsum
              intro j
              by_cases hj : j.val < r
              · exact hc' ⟨j.val, hj⟩
              · have hjr : j = ⟨r, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
                rw [hjr]; exact hcl
            · exfalso
              apply hclose
              refine ⟨-(c_last⁻¹ • ∑ j : Fin r, c ⟨j.val, by omega⟩ • T' j), ?_, ?_⟩
              · exact Submodule.neg_mem _ (Submodule.smul_mem _ _
                  (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
                    (Submodule.subset_span ⟨j, rfl⟩)))
              · have hh_eq : h = -(c_last⁻¹ • ∑ j : Fin r, c ⟨j.val, by omega⟩ • T' j) := by
                  have h1 : c_last • h = -(∑ j : Fin r, c ⟨j.val, by omega⟩ • T' j) :=
                    eq_neg_of_add_eq_zero_right hsum
                  have h2 := congrArg (fun x => c_last⁻¹ • x) h1
                  simp only [smul_smul, inv_mul_cancel₀ hcl, one_smul, smul_neg] at h2
                  exact h2
                rw [hh_eq, sub_self]
                exact hD0 M' hM'
          have hT''_far : ∀ c : Fin b' → K, c ≠ 0 → ¬ D_lt M' (∑ j, c j • T'' j) := by
            intro c hc hD
            let c_last : K := c ⟨r, by omega⟩
            rw [fin_sum_split hbr T' h c] at hD
            by_cases hcl : c_last = 0
            · change (∑ j : Fin r, c ⟨j.val, by omega⟩ • T' j) + c_last • h |> D_lt M' at hD
              rw [hcl, zero_smul, add_zero] at hD
              have hc' : (fun j : Fin r => c ⟨j.val, by omega⟩) ≠ 0 := by
                intro h0
                apply hc; ext j
                by_cases hj : j.val < r
                · exact congrFun h0 ⟨j.val, hj⟩
                · have hjr : j = ⟨r, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
                  rw [hjr]; exact hcl
              exact hT'_far.2.2 _ hc' hD
            · apply hclose
              refine ⟨-(c_last⁻¹ • ∑ j : Fin r, c ⟨j.val, by omega⟩ • T' j),
                Submodule.neg_mem _ (Submodule.smul_mem _ _
                  (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
                    (Submodule.subset_span ⟨j, rfl⟩))), ?_⟩
              have hD' := hDsmul M' c_last⁻¹ _ (inv_ne_zero hcl) hD
              have heq : h - -(c_last⁻¹ • ∑ j : Fin r, c ⟨j.val, by omega⟩ • T' j) =
                  c_last⁻¹ • ((∑ j : Fin r, c ⟨j.val, by omega⟩ • T' j) + c_last • h) := by
                rw [smul_add, smul_smul, inv_mul_cancel₀ hcl, one_smul, sub_neg_eq_add, add_comm]
              rw [heq]; exact hD'
          rcases hNoFarIso T'' hT''_mem hT''_li hT''_far with ⟨g, hg𝒢, hg_ne, hg_span⟩
          -- `image T' ∪ {h, g}` has cardinality `r + 2` and lies in `𝒢.filter (· ∈ span T' ⊔ span {h})`.
          have hsub_span : Submodule.span K (Set.range T'') ≤
              Submodule.span K (Set.range T') ⊔ Submodule.span K ({h} : Set Q) := by
            refine Submodule.span_le.mpr ?_
            rintro _ ⟨j, rfl⟩
            dsimp [T'']; split_ifs with hj
            · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨j.val, hj⟩, rfl⟩)
            · exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton h))
          let S_big : Finset Q := insert g (insert h (Finset.univ.image T'))
          have hS_big_sub : S_big ⊆ 𝒢.filter (fun p => p ∈ Submodule.span K (Set.range T') ⊔
              Submodule.span K ({h} : Set Q)) := by
            intro p hp
            rw [Finset.mem_filter]
            rcases Finset.mem_insert.mp hp with rfl | hp
            · exact ⟨hg𝒢, hsub_span hg_span⟩
            · rcases Finset.mem_insert.mp hp with rfl | hp
              · exact ⟨hh𝒢, Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))⟩
              · rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
                exact ⟨hT'_far.1 j, Submodule.mem_sup_left (Submodule.subset_span ⟨j, rfl⟩)⟩
          have hg_not_h : g ≠ h := by
            have := hg_ne ⟨r, by omega⟩
            simpa [T''] using this
          have hg_not_T' : g ∉ Finset.univ.image T' := by
            rw [Finset.mem_image]
            rintro ⟨j, _, hjeq⟩
            have := hg_ne ⟨j.val, by omega⟩
            simp [T'', j.isLt, hjeq] at this
          have hT'_card : (Finset.univ.image T').card = r := by
            rw [Finset.card_image_of_injective _ hT'_far.2.1.injective, Finset.card_fin]
          have hS_big_card : S_big.card = r + 2 := by
            dsimp [S_big]
            rw [Finset.card_insert_of_notMem (by simp [hg_not_h, hg_not_T']),
              Finset.card_insert_of_notMem hhNotT', hT'_card]
          have hle := Finset.card_le_card hS_big_sub
          omega
      rw [hdr4, hdep_all]
      have hcard_sdiff : 𝒢.card - r ≤ (𝒢 \ Finset.univ.image T').card := by
        have h1 := Finset.le_card_sdiff (Finset.univ.image T') 𝒢
        have h2 : (Finset.univ.image T').card ≤ r := by
          calc (Finset.univ.image T').card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
            _ = r := Finset.card_fin r
        omega
      omega
    · -- `r < b' - 1`: by maximality of `r`, `¬ P_sparse (r + 1)`.
      have hnot := hr_max (r + 1) (by omega) (by omega)
      have hge : 𝒢.card ≤ 4 ^ (b' - (r + 1)) * (depSet r T').card := by
        by_contra hlt
        push Not at hlt
        exact hnot ⟨by omega, by omega, T', hT'_far, hlt⟩
      have hdr_eq : d_r = 4 * 4 ^ (b' - (r + 1)) := by
        dsimp [d_r]
        have heq : b' - r = (b' - (r + 1)) + 1 := by omega
        rw [heq, pow_succ']
      rw [hdr_eq, mul_assoc]
      have : 4 * (𝒢.card - r) ≤ 4 * 𝒢.card := Nat.mul_le_mul_left 4 (Nat.sub_le _ _)
      linarith
  -- Now set `Y := span T`, `E := depSet (r - 1) T`, `𝒢₁ := 𝒢 \ (E ∪ image T)`.
  let Y := Submodule.span K (Set.range T)
  let E := depSet (r - 1) T
  let 𝒢₁ := 𝒢 \ (E ∪ Finset.univ.image T)
  have hT_sparse' : d_r * E.card < 𝒢.card := hT_sparse
  have h𝒢₁_sub : 𝒢₁ ⊆ 𝒢 := Finset.sdiff_subset
  have hT_img_card : (Finset.univ.image T).card = r - 1 := by
    rw [Finset.card_image_of_injective _ hT_far.2.1.injective, Finset.card_fin]
  have hE_card_4 : 4 * E.card < 𝒢.card := by
    have : 4 * E.card ≤ d_r * E.card := Nat.mul_le_mul_right _ hd_r_ge4
    omega
  have h𝒢₁_card : 11 * 𝒢.card ≤ 16 * 𝒢₁.card := by
    have h1 : 𝒢.card - (E ∪ Finset.univ.image T).card ≤ 𝒢₁.card :=
      Finset.le_card_sdiff (E ∪ Finset.univ.image T) 𝒢
    have h2 : (E ∪ Finset.univ.image T).card ≤ E.card + (r - 1) := by
      calc (E ∪ Finset.univ.image T).card ≤ E.card + (Finset.univ.image T).card := Finset.card_union_le _ _
        _ = E.card + (r - 1) := by rw [hT_img_card]
    omega
  have h𝒢₁_dense : 𝒢.card ≤ 4 ^ (b' - 1) * 𝒢₁.card := by
    have h4 : 4 ≤ 4 ^ (b' - 1) := by
      calc 4 = 4 ^ 1 := by ring
        _ ≤ 4 ^ (b' - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 4 * 𝒢₁.card ≤ 4 ^ (b' - 1) * 𝒢₁.card := Nat.mul_le_mul_right _ h4
    omega
  -- Key property of `g ∈ 𝒢₁`: `¬ DltY D_lt Y M' g`, `(Y ⊔ span {g}) ∩ 𝒢 = image T ∪ {g}`,
  -- and extending `T` by `g` gives an `M'`-far `r`-tuple `extT g`.
  let extT : Q → Fin r → Q := fun g j =>
    if hj : j.val < r - 1 then T ⟨j.val, hj⟩ else g
  have h𝒢₁_not_T : ∀ g ∈ 𝒢₁, g ∉ Finset.univ.image T := fun g hg hmem =>
    (Finset.mem_sdiff.mp hg).2 (Finset.mem_union_right _ hmem)
  have h𝒢₁_not_E : ∀ g ∈ 𝒢₁, g ∉ E := fun g hg hmem =>
    (Finset.mem_sdiff.mp hg).2 (Finset.mem_union_left _ hmem)
  have h𝒢₁_not_close : ∀ g ∈ 𝒢₁, ¬ DltY D_lt Y M' g := by
    intro g hg hcl
    apply h𝒢₁_not_E g hg
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨h𝒢₁_sub hg, h𝒢₁_not_T g hg⟩, Or.inl hcl⟩
  have h𝒢₁_span_eq : ∀ g ∈ 𝒢₁,
      𝒢.filter (fun p => p ∈ Y ⊔ Submodule.span K ({g} : Set Q)) = insert g (Finset.univ.image T) := by
    intro g hg
    have hle_card : (𝒢.filter fun p => p ∈ Y ⊔ Submodule.span K ({g} : Set Q)).card ≤ r := by
      by_contra hgt
      push Not at hgt
      apply h𝒢₁_not_E g hg
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨h𝒢₁_sub hg, h𝒢₁_not_T g hg⟩, Or.inr ?_⟩
      change (r - 1) + 1 < (𝒢.filter fun p => p ∈ Y ⊔ Submodule.span K ({g} : Set Q)).card
      omega
    have hsub : insert g (Finset.univ.image T) ⊆
        𝒢.filter (fun p => p ∈ Y ⊔ Submodule.span K ({g} : Set Q)) := by
      intro p hp
      rw [Finset.mem_filter]
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact ⟨h𝒢₁_sub hg, Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))⟩
      · rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
        exact ⟨hT_far.1 j, Submodule.mem_sup_left (Submodule.subset_span ⟨j, rfl⟩)⟩
    have hcard_ins : (insert g (Finset.univ.image T)).card = r := by
      rw [Finset.card_insert_of_notMem (h𝒢₁_not_T g hg), hT_img_card]; omega
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hExtFar : ∀ g ∈ 𝒢₁, IsFarTuple r (extT g) := by
    intro g hg
    have hcl := h𝒢₁_not_close g hg
    have hr_eq : (r - 1) + 1 = r := by omega
    refine ⟨fun j => by dsimp [extT]; split_ifs with hj; exact hT_far.1 _; exact h𝒢₁_sub hg, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [fin_sum_split hr_eq T g c] at hc
      by_cases hclast : c ⟨r - 1, by omega⟩ = 0
      · rw [hclast, zero_smul, add_zero] at hc
        have hc' := Fintype.linearIndependent_iff.mp hT_far.2.1 (fun j => c ⟨j.val, by omega⟩) hc
        intro j
        by_cases hj : j.val < r - 1
        · exact hc' ⟨j.val, hj⟩
        · have : j = ⟨r - 1, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
          rw [this]; exact hclast
      · exfalso; apply hcl
        refine ⟨-((c ⟨r - 1, by omega⟩)⁻¹ • ∑ j : Fin (r - 1), c ⟨j.val, by omega⟩ • T j),
          Submodule.neg_mem _ (Submodule.smul_mem _ _
            (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))), ?_⟩
        have h1 : c ⟨r - 1, by omega⟩ • g = -(∑ j : Fin (r - 1), c ⟨j.val, by omega⟩ • T j) :=
          eq_neg_of_add_eq_zero_right hc
        have h2 := congrArg (fun x => (c ⟨r - 1, by omega⟩)⁻¹ • x) h1
        simp only [smul_smul, inv_mul_cancel₀ hclast, one_smul, smul_neg] at h2
        rw [h2, sub_self]; exact hD0 M' hM'
    · intro c hc hD
      rw [fin_sum_split hr_eq T g c] at hD
      by_cases hclast : c ⟨r - 1, by omega⟩ = 0
      · rw [hclast, zero_smul, add_zero] at hD
        have hc' : (fun j : Fin (r - 1) => c ⟨j.val, by omega⟩) ≠ 0 := by
          intro h0; apply hc; ext j
          by_cases hj : j.val < r - 1
          · exact congrFun h0 ⟨j.val, hj⟩
          · have : j = ⟨r - 1, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
            rw [this]; exact hclast
        exact hT_far.2.2 _ hc' hD
      · apply hcl
        refine ⟨-((c ⟨r - 1, by omega⟩)⁻¹ • ∑ j : Fin (r - 1), c ⟨j.val, by omega⟩ • T j),
          Submodule.neg_mem _ (Submodule.smul_mem _ _
            (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))), ?_⟩
        have hD' := hDsmul M' (c ⟨r - 1, by omega⟩)⁻¹ _ (inv_ne_zero hclast) hD
        have heq : g - -((c ⟨r - 1, by omega⟩)⁻¹ • ∑ j : Fin (r - 1), c ⟨j.val, by omega⟩ • T j) =
            (c ⟨r - 1, by omega⟩)⁻¹ • ((∑ j : Fin (r - 1), c ⟨j.val, by omega⟩ • T j) +
              c ⟨r - 1, by omega⟩ • g) := by
          rw [smul_add, smul_smul, inv_mul_cancel₀ hclast, one_smul, sub_neg_eq_add, add_comm]
        rw [heq]; exact hD'
  -- Check if some `g ∈ 𝒢₁` already covers `≥ 𝒢.card / d_r` points of `𝒢`.
  by_cases hEarly : ∃ g ∈ 𝒢₁, 𝒢.card ≤ d_r * (𝒢.filter fun p =>
      DltY D_lt (Y ⊔ Submodule.span K ({g} : Set Q)) M' p).card
  · rcases hEarly with ⟨g, hg, hcov⟩
    let H : Finset Q := insert g (Finset.univ.image T)
    have hH_sub : H ⊆ 𝒢 := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact h𝒢₁_sub hg
      · rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩; exact hT_far.1 j
    have hH_card : H.card ≤ b' + 6 * 4 ^ b' := by
      have : H.card = r := by rw [Finset.card_insert_of_notMem (h𝒢₁_not_T g hg), hT_img_card]; omega
      omega
    have hH_span : Submodule.span K (H : Set Q) = Y ⊔ Submodule.span K ({g} : Set Q) := by
      simp only [H, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Submodule.span_insert, Y, sup_comm]
    refine ⟨H, hH_sub, hH_card, 𝒢.filter fun p => DltY D_lt (Y ⊔ Submodule.span K ({g} : Set Q)) M' p,
      Finset.filter_subset _ _, ?_, fun p hp => by rw [hH_span]; exact (Finset.mem_filter.mp hp).2⟩
    have hdr_le : d_r ≤ 4 ^ (b' - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans hcov (Nat.mul_le_mul_right _ hdr_le)
  -- Otherwise, project `𝒢₁` to `Q ⧸ Y` and apply `hOS24_1` (robust linear SG with `U = ⊥`).
  push Not at hEarly
  let π := Submodule.mkQ Y
  have hπ_zero : ∀ x : Q, π x = 0 ↔ x ∈ Y := fun x => Submodule.Quotient.mk_eq_zero Y
  have hπ_nz : ∀ g ∈ 𝒢₁, π g ≠ 0 := by
    intro g hg h0
    have hmemY : g ∈ Y := (hπ_zero g).mp h0
    exact h𝒢₁_not_close g hg (dltY_of_mem hD0 hM' hmemY)
  have hπ_pind : ∀ g₁ ∈ 𝒢₁, ∀ g₂ ∈ 𝒢₁, g₁ ≠ g₂ → LinearIndependent K ![π g₁, π g₂] := by
    intro g₁ hg₁ g₂ hg₂ hne
    rw [linearIndependent_pair_iff (hπ_nz g₁ hg₁)]
    intro hmem
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have hdiff : g₂ - c • g₁ ∈ Y := by
      exact (hπ_zero _).mp (by rw [map_sub, map_smul, hc, sub_self])
    have hg₂_in : g₂ ∈ Y ⊔ Submodule.span K ({g₁} : Set Q) := by
      have : g₂ = (g₂ - c • g₁) + c • g₁ := by abel
      rw [this]
      exact Submodule.add_mem_sup hdiff (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton g₁)))
    have hmem_filt : g₂ ∈ 𝒢.filter (fun p => p ∈ Y ⊔ Submodule.span K ({g₁} : Set Q)) :=
      Finset.mem_filter.mpr ⟨h𝒢₁_sub hg₂, hg₂_in⟩
    rw [h𝒢₁_span_eq g₁ hg₁] at hmem_filt
    rcases Finset.mem_insert.mp hmem_filt with rfl | hTmem
    · exact hne rfl
    · exact h𝒢₁_not_T g₂ hg₂ hTmem
  have hπ_inj : Set.InjOn π (𝒢₁ : Set Q) := by
    intro g₁ hg₁ g₂ hg₂ heq
    by_contra hne
    have hli := hπ_pind g₁ (Finset.mem_coe.mp hg₁) g₂ (Finset.mem_coe.mp hg₂) hne
    have h0 := (linearIndependent_pair_iff (hπ_nz g₁ (Finset.mem_coe.mp hg₁))).mp hli
    exact h0 (by rw [← heq]; exact Submodule.subset_span (Set.mem_singleton _))
  let F_img : Finset (Q ⧸ Y) := 𝒢₁.image π
  have hF_card : F_img.card = 𝒢₁.card := Finset.card_image_of_injOn hπ_inj
  have hF_nz : ∀ v ∈ F_img, v ≠ 0 := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨g, hg, rfl⟩; exact hπ_nz g hg
  have hF_pind : ∀ u ∈ F_img, ∀ v ∈ F_img, u ≠ v → LinearIndependent K ![u, v] := by
    intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨g₁, hg₁, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨g₂, hg₂, rfl⟩
    exact hπ_pind g₁ hg₁ g₂ hg₂ (fun h => huv (congrArg π h))
  -- Verify the `(1 / (2 * d_r))`-linear SG condition on `F_img`.
  have hSG : ∀ v ∈ F_img, v ∉ (⊥ : Submodule K (Q ⧸ Y)) →
      ∃ S : Finset (Q ⧸ Y), S ⊆ F_img ∧
        1 * (F_img.card - 1) ≤ (2 * d_r) * S.card ∧
        ∀ w ∈ S, w ≠ v ∧ w ∉ (⊥ : Submodule K (Q ⧸ Y)) ∧
          ((∃ x ∈ F_img, x ≠ v ∧ x ≠ w ∧ x ∈ Submodule.span K ({v, w} : Set (Q ⧸ Y))) ∨
           (∃ u ∈ (⊥ : Submodule K (Q ⧸ Y)), u ≠ 0 ∧ u ∈ Submodule.span K ({v, w} : Set (Q ⧸ Y)))) := by
    intro v hv _
    rcases Finset.mem_image.mp hv with ⟨g, hg, rfl⟩
    have hrange_ext : Set.range (extT g) = insert g (Set.range T) := by
      ext x; simp only [Set.mem_range, Set.mem_insert_iff]
      constructor
      · rintro ⟨j, rfl⟩; dsimp [extT]; split_ifs with hj
        · exact Or.inr ⟨⟨j.val, hj⟩, rfl⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨⟨r - 1, by omega⟩, by simp [extT]⟩
        · exact ⟨⟨j.val, by omega⟩, by simp [extT, j.isLt]⟩
    have hspan_ext : Submodule.span K (Set.range (extT g)) = Y ⊔ Submodule.span K ({g} : Set Q) := by
      rw [hrange_ext, Submodule.span_insert, sup_comm]
    have himg_ext : Finset.univ.image (extT g) = insert g (Finset.univ.image T) := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨j, rfl⟩; dsimp [extT]; split_ifs with hj
        · exact Or.inr ⟨⟨j.val, hj⟩, rfl⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨⟨r - 1, by omega⟩, by simp [extT]⟩
        · exact ⟨⟨j.val, by omega⟩, by simp [extT, j.isLt]⟩
    let Dg := depSet r (extT g)
    have hDg_card : 4 * (𝒢.card - r) ≤ d_r * Dg.card := hEveryR (extT g) (hExtFar g hg)
    let Cg := 𝒢.filter fun p => DltY D_lt (Y ⊔ Submodule.span K ({g} : Set Q)) M' p
    have hCg_card : d_r * Cg.card < 𝒢.card := hEarly g hg
    let Bg := (Dg \ Cg) \ E
    have hBg_sub : Bg ⊆ 𝒢₁.erase g := by
      intro g' hg'
      rcases Finset.mem_sdiff.mp hg' with ⟨hg'1, hg'E⟩
      rcases Finset.mem_sdiff.mp hg'1 with ⟨hg'D, _⟩
      rcases Finset.mem_filter.mp hg'D with ⟨hg's, _⟩
      rcases Finset.mem_sdiff.mp hg's with ⟨hg'𝒢, hg'notExt⟩
      rw [himg_ext] at hg'notExt
      have hne : g' ≠ g := fun h => hg'notExt (by rw [h]; exact Finset.mem_insert_self g _)
      have hnotT : g' ∉ Finset.univ.image T := fun h => hg'notExt (Finset.mem_insert_of_mem h)
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_sdiff.mpr ⟨hg'𝒢, by simp [hg'E, hnotT]⟩⟩
    have hBg_card : 2 * 𝒢.card - 4 * r ≤ d_r * Bg.card := by
      have h1 : Dg.card ≤ Bg.card + Cg.card + E.card := by
        have hsub : Dg ⊆ Bg ∪ Cg ∪ E := by
          intro x hx; by_cases hE : x ∈ E
          · exact Finset.mem_union_right _ hE
          · by_cases hC : x ∈ Cg
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ hC)
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hx, hC⟩, hE⟩))
        calc Dg.card ≤ (Bg ∪ Cg ∪ E).card := Finset.card_le_card hsub
          _ ≤ (Bg ∪ Cg).card + E.card := Finset.card_union_le _ _
          _ ≤ Bg.card + Cg.card + E.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      have h2 : d_r * Dg.card ≤ d_r * Bg.card + d_r * Cg.card + d_r * E.card := by
        have := Nat.mul_le_mul_left d_r h1; linarith
      omega
    -- Every `g' ∈ Bg` has a third point `p ∈ 𝒢 \ (image T ∪ {g, g'})` in `Y ⊔ span {g, g'}`.
    have hBg_third : ∀ g' ∈ Bg, ∃ p ∈ 𝒢, p ∉ insert g' (insert g (Finset.univ.image T)) ∧
        p ∈ Y ⊔ Submodule.span K ({g, g'} : Set Q) := by
      intro g' hg'
      rcases Finset.mem_sdiff.mp hg' with ⟨hg'1, _⟩
      rcases Finset.mem_sdiff.mp hg'1 with ⟨hg'D, hg'C⟩
      rcases Finset.mem_filter.mp hg'D with ⟨hg's, hdep⟩
      rcases Finset.mem_sdiff.mp hg's with ⟨hg'𝒢, hg'notExt⟩
      have hnotCl : ¬ DltY D_lt (Submodule.span K (Set.range (extT g))) M' g' := by
        rw [hspan_ext]
        intro hcl; exact hg'C (Finset.mem_filter.mpr ⟨hg'𝒢, hcl⟩)
      have hgt : r + 1 < (𝒢.filter fun p =>
          p ∈ Submodule.span K (Set.range (extT g)) ⊔ Submodule.span K ({g'} : Set Q)).card :=
        hdep.resolve_left hnotCl
      have hsup_eq : Submodule.span K (Set.range (extT g)) ⊔ Submodule.span K ({g'} : Set Q) =
          Y ⊔ Submodule.span K ({g, g'} : Set Q) := by
        rw [hspan_ext, sup_assoc]
        congr 1
        rw [← Submodule.span_union, Set.singleton_union]
      rw [hsup_eq] at hgt
      have hcard_ins : (insert g' (insert g (Finset.univ.image T))).card ≤ r + 1 := by
        calc (insert g' (insert g (Finset.univ.image T))).card
            ≤ (insert g (Finset.univ.image T)).card + 1 := Finset.card_insert_le _ _
          _ ≤ (Finset.univ.image T).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = r + 1 := by rw [hT_img_card]; omega
      have hne_sdiff : ((𝒢.filter fun p => p ∈ Y ⊔ Submodule.span K ({g, g'} : Set Q)) \
          insert g' (insert g (Finset.univ.image T))).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : (𝒢.filter fun p => p ∈ Y ⊔ Submodule.span K ({g, g'} : Set Q)) ⊆
            insert g' (insert g (Finset.univ.image T)) := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub
        omega
      rcases hne_sdiff with ⟨p, hp⟩
      rcases Finset.mem_sdiff.mp hp with ⟨hpF, hpNot⟩
      rcases Finset.mem_filter.mp hpF with ⟨hp𝒢, hpSpan⟩
      exact ⟨p, hp𝒢, hpNot, hpSpan⟩
    -- Partition `Bg` into `Good` (third point can be chosen in `𝒢₁`) and `Bad` (otherwise in `E`).
    let Good := Bg.filter fun g' =>
      ∃ p ∈ 𝒢₁, p ≠ g ∧ p ≠ g' ∧ p ∈ Y ⊔ Submodule.span K ({g, g'} : Set Q)
    let Bad := Bg \ Good
    -- For `g' ∈ Bad`, every third point `p` must lie in `E`, and the map `g' ↦ p(g') ∈ E` is injective.
    have hBad_ex : ∀ g' ∈ Bad, ∃ p ∈ E, p ∉ insert g' (insert g (Finset.univ.image T)) ∧
        p ∈ Y ⊔ Submodule.span K ({g, g'} : Set Q) := by
      intro g' hg'
      rcases Finset.mem_sdiff.mp hg' with ⟨hg'B, hg'NotGood⟩
      rcases hBg_third g' hg'B with ⟨p, hp𝒢, hpNot, hpSpan⟩
      have hpE : p ∈ E := by
        by_contra hpNotE
        have hpNotT : p ∉ Finset.univ.image T := fun h => hpNot (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
        have hp𝒢₁ : p ∈ 𝒢₁ := Finset.mem_sdiff.mpr ⟨hp𝒢, by simp [hpNotE, hpNotT]⟩
        have hpg : p ≠ g := fun h => hpNot (Finset.mem_insert_of_mem (by rw [h]; exact Finset.mem_insert_self g _))
        have hpg' : p ≠ g' := fun h => hpNot (by rw [h]; exact Finset.mem_insert_self g' _)
        exact hg'NotGood (Finset.mem_filter.mpr ⟨hg'B, p, hp𝒢₁, hpg, hpg', hpSpan⟩)
      exact ⟨p, hpE, hpNot, hpSpan⟩
    have hBad_le_E : Bad.card ≤ E.card := by
      choose pfn hpfn using fun (x : Bad) => hBad_ex x.val x.property
      have hinj : Function.Injective (fun x : Bad => (⟨pfn x, (hpfn x).1⟩ : E)) := by
        intro x₁ x₂ heq
        by_contra hne
        have hne_val : x₁.val ≠ x₂.val := fun h => hne (Subtype.ext h)
        have hp_eq : pfn x₁ = pfn x₂ := congrArg Subtype.val heq
        let p := pfn x₁
        have hp1 : p ∈ Y ⊔ Submodule.span K ({g, x₁.val} : Set Q) := (hpfn x₁).2.2
        have hp2 : p ∈ Y ⊔ Submodule.span K ({g, x₂.val} : Set Q) := by
          dsimp [p]; rw [hp_eq]; exact (hpfn x₂).2.2
        -- In `Q ⧸ Y`, `π p ∈ span {π g, π x₁}` and `π p ∈ span {π g, π x₂}`.
        -- Also `π p ∉ span {π g}` (else `p ∈ Y ⊔ span {g} ∩ 𝒢 = insert g (image T)`, impossible).
        have hp_not_span_g : π p ∉ Submodule.span K ({π g} : Set (Q ⧸ Y)) := by
          intro hmem
          rw [Submodule.mem_span_singleton] at hmem
          rcases hmem with ⟨c, hc⟩
          have hdiff : p - c • g ∈ Y := (hπ_zero _).mp (by rw [map_sub, map_smul, hc, sub_self])
          have hp_in : p ∈ Y ⊔ Submodule.span K ({g} : Set Q) := by
            have : p = (p - c • g) + c • g := by abel
            rw [this]
            exact Submodule.add_mem_sup hdiff (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton g)))
          have hp𝒢 : p ∈ 𝒢 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hpfn x₁).1).1).1
          have hmf : p ∈ 𝒢.filter (fun q => q ∈ Y ⊔ Submodule.span K ({g} : Set Q)) :=
            Finset.mem_filter.mpr ⟨hp𝒢, hp_in⟩
          rw [h𝒢₁_span_eq g hg] at hmf
          exact (hpfn x₁).2.1 (Finset.mem_insert_of_mem hmf)
        -- Express `π p = a₁ • π g + b₁ • π x₁` and `π p = a₂ • π g + b₂ • π x₂` with `b₁ ≠ 0, b₂ ≠ 0`.
        have hmem_pair : ∀ (x : Q), p ∈ Y ⊔ Submodule.span K ({g, x} : Set Q) →
            ∃ a b : K, b ≠ 0 ∧ π p = a • π g + b • π x := by
          intro x hpx
          rw [Submodule.mem_sup] at hpx
          rcases hpx with ⟨y, hy, z, hz, hyz⟩
          rw [Submodule.mem_span_pair] at hz
          rcases hz with ⟨a, b, rfl⟩
          have hπp : π p = a • π g + b • π x := by
            rw [← hyz, map_add, (hπ_zero y).mpr hy, zero_add, map_add, map_smul, map_smul]
          have hb0 : b ≠ 0 := by
            intro hb0; subst hb0
            rw [zero_smul, add_zero] at hπp
            exact hp_not_span_g (by rw [hπp]; exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton _)))
          exact ⟨a, b, hb0, hπp⟩
        rcases hmem_pair x₁.val hp1 with ⟨a₁, b₁, hb₁, hπ1⟩
        rcases hmem_pair x₂.val hp2 with ⟨a₂, b₂, hb₂, hπ2⟩
        -- Then `π x₂ ∈ span {π g, π x₁}`, so `x₂ ∈ Y ⊔ span {g, x₁}`, making `x₁` Good!
        have hx₂_span : x₂.val ∈ Y ⊔ Submodule.span K ({g, x₁.val} : Set Q) := by
          have hπx₂ : π x₂.val = (b₂⁻¹ * (a₁ - a₂)) • π g + (b₂⁻¹ * b₁) • π x₁.val := by
            have h12 : a₂ • π g + b₂ • π x₂.val = a₁ • π g + b₁ • π x₁.val := hπ2.symm.trans hπ1
            have h1 : b₂ • π x₂.val = (a₁ - a₂) • π g + b₁ • π x₁.val := by
              rw [sub_smul]
              have := eq_sub_of_add_eq' h12
              rw [this]; abel
            have h2 := congrArg (fun z => b₂⁻¹ • z) h1
            simp only [smul_smul, inv_mul_cancel₀ hb₂, one_smul, smul_add] at h2
            exact h2
          have hdiff : x₂.val - ((b₂⁻¹ * (a₁ - a₂)) • g + (b₂⁻¹ * b₁) • x₁.val) ∈ Y :=
            (hπ_zero _).mp (by rw [map_sub, map_add, map_smul, map_smul, hπx₂, sub_self])
          have : x₂.val = (x₂.val - ((b₂⁻¹ * (a₁ - a₂)) • g + (b₂⁻¹ * b₁) • x₁.val)) +
              ((b₂⁻¹ * (a₁ - a₂)) • g + (b₂⁻¹ * b₁) • x₁.val) := by abel
          rw [this]
          exact Submodule.add_mem_sup hdiff (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert g _)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem g (Set.mem_singleton _)))))
        have hx₂_er := hBg_sub (Finset.mem_sdiff.mp x₂.property).1
        have hx₂_ne_g : x₂.val ≠ g := (Finset.mem_erase.mp hx₂_er).1
        have hx₂_𝒢₁ : x₂.val ∈ 𝒢₁ := (Finset.mem_erase.mp hx₂_er).2
        have hx₁_not_good := (Finset.mem_sdiff.mp x₁.property).2
        exact hx₁_not_good (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp x₁.property).1,
          x₂.val, hx₂_𝒢₁, hx₂_ne_g, hne_val.symm, hx₂_span⟩)
      simpa using Fintype.card_le_of_injective _ hinj
    have hGood_card : 𝒢.card - 4 * r ≤ d_r * Good.card := by
      have h1 : Bg.card = Good.card + Bad.card := by
        have hsub : Good ⊆ Bg := Finset.filter_subset _ _
        rw [← Finset.card_sdiff_add_card_eq_card hsub, add_comm]
      have h2 : d_r * Bg.card = d_r * Good.card + d_r * Bad.card := by rw [h1, mul_add]
      have h3 : d_r * Bad.card ≤ d_r * E.card := Nat.mul_le_mul_left d_r hBad_le_E
      omega
    let S_img : Finset (Q ⧸ Y) := Good.image π
    have hGood_sub_𝒢₁ : Good ⊆ 𝒢₁ := (Finset.filter_subset _ _).trans (hBg_sub.trans (Finset.erase_subset _ _))
    have hS_card : S_img.card = Good.card :=
      Finset.card_image_of_injOn (hπ_inj.mono (Finset.coe_subset.mpr hGood_sub_𝒢₁))
    refine ⟨S_img, Finset.image_subset_image hGood_sub_𝒢₁, ?_, ?_⟩
    · rw [hF_card, hS_card, one_mul]
      have h𝒢₁_le : 𝒢₁.card ≤ 𝒢.card := Finset.card_le_card h𝒢₁_sub
      have hr16 : 16 * r ≤ 16 * (b' - 1) := Nat.mul_le_mul_left 16 hrb
      have h2mul : 2 * d_r * Good.card = 2 * (d_r * Good.card) := by ring
      omega
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨g', hg'Good, rfl⟩
      rcases Finset.mem_filter.mp hg'Good with ⟨hg'Bg, p, hp𝒢₁, hpg, hpg', hpSpan⟩
      have hg'er := hBg_sub hg'Bg
      have hg'ne : g' ≠ g := (Finset.mem_erase.mp hg'er).1
      have hg'𝒢₁ : g' ∈ 𝒢₁ := (Finset.mem_erase.mp hg'er).2
      refine ⟨fun h => hg'ne (hπ_inj hg'𝒢₁ hg h),
        fun h => hπ_nz g' hg'𝒢₁ ((Submodule.mem_bot K).mp h), Or.inl ?_⟩
      refine ⟨π p, Finset.mem_image_of_mem π hp𝒢₁,
        fun h => hpg (hπ_inj hp𝒢₁ hg h),
        fun h => hpg' (hπ_inj hp𝒢₁ hg'𝒢₁ h), ?_⟩
      rw [Submodule.mem_sup] at hpSpan
      rcases hpSpan with ⟨y, hy, z, hz, hyz⟩
      rw [Submodule.mem_span_pair] at hz
      rcases hz with ⟨a, b, rfl⟩
      rw [← hyz, map_add, (hπ_zero y).mpr hy, zero_add, map_add, map_smul, map_smul]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ b (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  -- Apply `hOS24_1` to `F_img` with `U = ⊥`, `r = 0`, `δ_num = 1`, `δ_den = 2 * d_r`.
  have hfinrank := hOS24_1 (Q ⧸ Y) 0 1 (2 * d_r) le_rfl (by omega) ⊥ (by simp) F_img hF_nz hF_pind hSG
  have hfinrank_le : Module.finrank K (Submodule.span K (F_img : Set (Q ⧸ Y))) ≤ 6 * 4 ^ b' := by
    have hdr_le : d_r ≤ 4 ^ (b' - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow : 4 ^ b' = 4 * 4 ^ (b' - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ b'), pow_succ']
    have h12 : 0 + 12 * (2 * d_r) / 1 = 24 * d_r := by omega
    rw [h12] at hfinrank
    omega
  -- Extract a basis subset `B_img ⊆ F_img` of size `≤ 6 * 4 ^ b'` and lift to `H₀ ⊆ 𝒢₁`.
  rcases finset_span_subset_card_le_finrank (K := K) F_img with ⟨B_img, hB_sub, hB_span, hB_card⟩
  let H₀ := 𝒢₁.filter fun g => π g ∈ B_img
  have hH₀_img : H₀.image π = B_img := by
    ext v; simp only [H₀, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨g, ⟨_, hv⟩, rfl⟩; exact hv
    · intro hv
      rcases Finset.mem_image.mp (hB_sub hv) with ⟨g, hg, rfl⟩
      exact ⟨g, ⟨hg, hv⟩, rfl⟩
  have hH₀_card : H₀.card ≤ 6 * 4 ^ b' := by
    have hinj : H₀.card = B_img.card := by
      rw [← hH₀_img]
      exact (Finset.card_image_of_injOn (hπ_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))).symm
    omega
  let H : Finset Q := Finset.univ.image T ∪ H₀
  have hH_sub : H ⊆ 𝒢 := by
    refine Finset.union_subset ?_ ((Finset.filter_subset _ _).trans h𝒢₁_sub)
    intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact hT_far.1 j
  have hH_card : H.card ≤ b' + 6 * 4 ^ b' := by
    calc H.card ≤ (Finset.univ.image T).card + H₀.card := Finset.card_union_le _ _
      _ ≤ (r - 1) + 6 * 4 ^ b' := Nat.add_le_add (le_of_eq hT_img_card) hH₀_card
      _ ≤ b' + 6 * 4 ^ b' := by omega
  refine ⟨H, hH_sub, hH_card, 𝒢₁, h𝒢₁_sub, h𝒢₁_dense, fun g hg => ?_⟩
  refine dltY_of_mem hD0 hM' ?_
  -- `π g ∈ span B_img = span (π '' H₀)`, so `g ∈ Y ⊔ span H₀ = span H`.
  have hπg_mem : π g ∈ Submodule.span K (B_img : Set (Q ⧸ Y)) := by
    rw [hB_span]; exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem π hg))
  rw [← hH₀_img, Finset.coe_image, ← Submodule.map_span] at hπg_mem
  rcases hπg_mem with ⟨h, hh, hπh⟩
  have hdiff : g - h ∈ Y := (hπ_zero _).mp (by rw [map_sub, hπh, sub_self])
  have hY_le : Y ≤ Submodule.span K (H : Set Q) := by
    refine Submodule.span_mono ?_
    rintro _ ⟨j, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem T (Finset.mem_univ j)))
  have hH₀_le : Submodule.span K (H₀ : Set Q) ≤ Submodule.span K (H : Set Q) :=
    Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_right)
  have : g = (g - h) + h := by abel
  rw [this]
  exact Submodule.add_mem _ (hY_le hdiff) (hH₀_le hh)

/-- Doubling loop of Step 2 of Proposition 3.3. -/
private lemma abstract_covering_doubling {K Q : Type} [Field K] [CharZero K]
    [AddCommGroup Q] [Module K Q]
    {D_lt : ℕ → Q → Prop}
    (hD0 : ∀ s, 1 ≤ s → D_lt s 0)
    (hDsmul : ∀ s (c : K) x, c ≠ 0 → D_lt s x → D_lt s (c • x))
    (hDadd : ∀ s₁ s₂ x₁ x₂, D_lt s₁ x₁ → D_lt s₂ x₂ → D_lt (s₁ + s₂) (x₁ + x₂))
    (hDmono : ∀ s₁ s₂ x, s₁ ≤ s₂ → D_lt s₁ x → D_lt s₂ x)
    {M' b' : ℕ} (hM' : 1 ≤ M') (hb' : 2 ≤ b')
    (𝒢_s : Finset Q)
    (h𝒢_nz : ∀ g ∈ 𝒢_s, g ≠ 0)
    (h𝒢_pind : ∀ g₁ ∈ 𝒢_s, ∀ g₂ ∈ 𝒢_s, g₁ ≠ g₂ → LinearIndependent K ![g₁, g₂])
    (h𝒢_far : ∀ g ∈ 𝒢_s, ¬ D_lt M' g)
    (hNoFarIso : ∀ (T : Fin b' → Q),
      (∀ j, T j ∈ 𝒢_s) → LinearIndependent K T →
      (∀ c : Fin b' → K, c ≠ 0 → ¬ D_lt M' (∑ j, c j • T j)) →
      ∃ g ∈ 𝒢_s, (∀ j, g ≠ T j) ∧ g ∈ Submodule.span K (Set.range T)) :
    ∀ (k_rem : ℕ) (H_acc : Finset Q),
      H_acc ⊆ 𝒢_s →
      (∀ [DecidablePred (fun g => DltY D_lt (Submodule.span K (H_acc : Set Q)) M' g)],
        𝒢_s.card ≤ 2 ^ k_rem * (𝒢_s.filter fun g => DltY D_lt (Submodule.span K (H_acc : Set Q)) M' g).card) →
      ∃ H_top : Finset Q, H_acc ⊆ H_top ∧ H_top ⊆ 𝒢_s ∧
        H_top.card ≤ H_acc.card + k_rem * (b' - 1) ∧
        let V := Submodule.span K (H_top : Set Q)
        ∀ (T : Fin (b' - 1) → Q),
          (∀ j, T j ∈ 𝒢_s ∧ ¬ DltY D_lt V M' (T j)) → LinearIndependent K T →
          (∀ c : Fin (b' - 1) → K, c ≠ 0 → ¬ DltY D_lt V (3 * M') (∑ j, c j • T j)) →
          ∃ g ∈ 𝒢_s, ¬ DltY D_lt V M' g ∧ (∀ j, g ≠ T j) ∧ g ∈ Submodule.span K (Set.range T) := by
  classical
  intro k_rem
  induction k_rem with
  | zero =>
    intro H_acc hH_sub hcov
    have hcov0 := hcov
    refine ⟨H_acc, Finset.Subset.refl _, hH_sub, by simp, ?_⟩
    intro V T hT_mem _ _
    have hcov_eq : 𝒢_s.filter (fun g => DltY D_lt V M' g) = 𝒢_s :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simpa using hcov0)
    have hmem := hT_mem ⟨0, by omega⟩
    have hgIn : T ⟨0, by omega⟩ ∈ 𝒢_s.filter (fun g => DltY D_lt V M' g) := by
      rw [hcov_eq]; exact hmem.1
    exact absurd (Finset.mem_filter.mp hgIn).2 hmem.2
  | succ k ih =>
    intro H_acc hH_sub hcov
    have hcov_inst := hcov
    let V := Submodule.span K (H_acc : Set Q)
    let 𝒢_cov := 𝒢_s.filter fun g => DltY D_lt V M' g
    let J := 𝒢_s.filter fun g => ¬ DltY D_lt V M' g
    by_cases hDone : ∀ (T : Fin (b' - 1) → Q),
        (∀ j, T j ∈ 𝒢_s ∧ ¬ DltY D_lt V M' (T j)) → LinearIndependent K T →
        (∀ c : Fin (b' - 1) → K, c ≠ 0 → ¬ DltY D_lt V (3 * M') (∑ j, c j • T j)) →
        ∃ g ∈ 𝒢_s, ¬ DltY D_lt V M' g ∧ (∀ j, g ≠ T j) ∧ g ∈ Submodule.span K (Set.range T)
    · exact ⟨H_acc, Finset.Subset.refl _, hH_sub, Nat.le_add_right _ _, hDone⟩
    push Not at hDone
    rcases hDone with ⟨T, hT_mem0, hT_li, hT_far, hT_iso0⟩
    have hT_mem : ∀ j, T j ∈ J := fun j => Finset.mem_filter.mpr (hT_mem0 j)
    have hT_iso : ∀ g ∈ J, (∀ j, g ≠ T j) → g ∉ Submodule.span K (Set.range T) := fun g hg =>
      hT_iso0 g (Finset.mem_filter.mp hg).1 (Finset.mem_filter.mp hg).2
    -- Adjoin `T` to `H_acc` and show `𝒢_cov'` doubles `𝒢_cov`.
    let H_next := H_acc ∪ Finset.univ.image T
    let V_next := Submodule.span K (H_next : Set Q)
    let Y := Submodule.span K (Set.range T)
    have hV_next_eq : V_next = V ⊔ Y := by
      simp [V_next, H_next, V, Y, Submodule.span_union]
    have hH_next_sub : H_next ⊆ 𝒢_s := by
      refine Finset.union_subset hH_sub ?_
      intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact (Finset.mem_filter.mp (hT_mem j)).1
    have hH_next_card : H_next.card ≤ H_acc.card + (b' - 1) := by
      calc H_next.card ≤ H_acc.card + (Finset.univ.image T).card := Finset.card_union_le _ _
        _ ≤ H_acc.card + (b' - 1) := Nat.add_le_add_left
            (le_trans Finset.card_image_le (by simp)) _
    -- For every `g ∈ 𝒢_cov`, `(T, g)` is `M'`-far, yielding `p_g ∈ J` covered by `V_next`.
    have hMap : ∀ g ∈ 𝒢_cov, ∃ p ∈ J, DltY D_lt V_next M' p ∧
        ∃ (y : Q) (lam : K), y ∈ Y ∧ lam ≠ 0 ∧ p = y + lam • g := by
      intro g hg
      rcases Finset.mem_filter.mp hg with ⟨hg𝒢, hgCl⟩
      -- First show `¬ DltY D_lt Y M' g` (else `y ∈ Y` has `DltY D_lt V (2 * M') y`, forcing `y = 0`, contradicting `h𝒢_far`).
      have hg_not_Y : ∀ c : Fin (b' - 1) → K, ∀ lam : K, (c ≠ 0 ∨ lam ≠ 0) →
          ¬ D_lt M' ((∑ j, c j • T j) + lam • g) := by
        intro c lam hne hD
        by_cases hc : c = 0
        · subst hc
          have hlam : lam ≠ 0 := hne.resolve_left (not_not.mpr rfl)
          simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add] at hD
          have hD' := hDsmul M' lam⁻¹ _ (inv_ne_zero hlam) hD
          rw [smul_smul, inv_mul_cancel₀ hlam, one_smul] at hD'
          exact h𝒢_far g hg𝒢 hD'
        · -- `y := ∑ c j • T j` satisfies `DltY D_lt V (2 * M') y`, contradicting `hT_far`.
          have hD_V : DltY D_lt V M' ((∑ j, c j • T j) + lam • g) := ⟨0, V.zero_mem, by simpa using hD⟩
          have hlam_g : DltY D_lt V M' (-(lam • g)) := by
            by_cases hlam : lam = 0
            · subst hlam; simp; exact dltY_of_mem hD0 hM' V.zero_mem
            · rw [← neg_smul]; exact dltY_smul hDsmul (neg_ne_zero.mpr hlam) hgCl
          have hsum := dltY_add hDadd hD_V hlam_g
          have heq : (∑ j, c j • T j) + lam • g + -(lam • g) = ∑ j, c j • T j := by abel
          rw [heq] at hsum
          exact hT_far c hc (dltY_mono_s hDmono (by omega) hsum)
      -- Build `T' : Fin b' → Q` extending `T` by `g`.
      have hbr : (b' - 1) + 1 = b' := by omega
      let T' : Fin b' → Q := fun j => if hj : j.val < b' - 1 then T ⟨j.val, hj⟩ else g
      have hT'_mem : ∀ j, T' j ∈ 𝒢_s := fun j => by
        dsimp [T']; split_ifs with hj
        · exact (Finset.mem_filter.mp (hT_mem _)).1
        · exact hg𝒢
      have hT'_split : ∀ c : Fin b' → K,
          ∑ j : Fin b', c j • T' j =
            (∑ j : Fin (b' - 1), c ⟨j.val, by omega⟩ • T j) + c ⟨b' - 1, by omega⟩ • g :=
        fun c => fin_sum_split hbr T g c
      have hT'_far : ∀ c : Fin b' → K, c ≠ 0 → ¬ D_lt M' (∑ j, c j • T' j) := by
        intro c hc
        rw [hT'_split]
        refine hg_not_Y _ _ ?_
        by_contra hboth
        push Not at hboth
        apply hc; ext j
        by_cases hj : j.val < b' - 1
        · exact congrFun hboth.1 ⟨j.val, hj⟩
        · have : j = ⟨b' - 1, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
          rw [this]; exact hboth.2
      have hT'_li : LinearIndependent K T' := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        by_contra hne
        have hc0 : c ≠ 0 := fun h => hne (fun j => congrFun h j)
        exact hT'_far c hc0 (hc ▸ hD0 M' hM')
      rcases hNoFarIso T' hT'_mem hT'_li hT'_far with ⟨p, hp𝒢, hp_ne, hp_span⟩
      -- Write `p = ∑ c j • T' j = y + lam • g`.
      rw [Submodule.mem_span_range_iff_exists_fun] at hp_span
      rcases hp_span with ⟨c, hc⟩
      rw [hT'_split] at hc
      let y := ∑ j : Fin (b' - 1), c ⟨j.val, by omega⟩ • T j
      let lam := c ⟨b' - 1, by omega⟩
      have hy_mem : y ∈ Y := Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      have hlam_ne : lam ≠ 0 := by
        intro hlam0
        have hp_eq : p = y := by
          dsimp [lam] at hlam0
          rw [← hc, hlam0, zero_smul, add_zero]
        have hc_ne : (fun j : Fin (b' - 1) => c ⟨j.val, by omega⟩) ≠ 0 := by
          intro h0
          have h0j : ∀ j : Fin (b' - 1), c ⟨j.val, by omega⟩ = 0 := fun j => congrFun h0 j
          have hp0 : p = 0 := by rw [hp_eq]; simp [y, h0j]
          exact h𝒢_far p hp𝒢 (hp0 ▸ hD0 M' hM')
        have hp_J : p ∈ J := by
          refine Finset.mem_filter.mpr ⟨hp𝒢, fun hcl => ?_⟩
          have hcl' : DltY D_lt V (3 * M') y := hp_eq ▸ dltY_mono_s hDmono (by omega) hcl
          exact hT_far _ hc_ne hcl'
        have hp_ne_T : ∀ j : Fin (b' - 1), p ≠ T j := fun j => by
          have := hp_ne ⟨j.val, by omega⟩
          simpa [T', j.isLt] using this
        exact hT_iso p hp_J hp_ne_T (hp_eq ▸ hy_mem)
      have hc_ne : (fun j : Fin (b' - 1) => c ⟨j.val, by omega⟩) ≠ 0 := by
        intro h0
        have h0j : ∀ j : Fin (b' - 1), c ⟨j.val, by omega⟩ = 0 := fun j => congrFun h0 j
        have hp_eq : p = lam • g := by rw [← hc]; simp [lam, h0j]
        have hpg : p ≠ g := by
          have := hp_ne ⟨b' - 1, by omega⟩
          simpa [T'] using this
        have hli := (linearIndependent_pair_iff (h𝒢_nz g hg𝒢)).mp (h𝒢_pind g hg𝒢 p hp𝒢 hpg.symm)
        exact hli (by rw [hp_eq]; exact Submodule.smul_mem _ lam (Submodule.subset_span (Set.mem_singleton g)))
      -- Check `p ∈ J` and `DltY D_lt V_next M' p`.
      have hp_J : p ∈ J := by
        refine Finset.mem_filter.mpr ⟨hp𝒢, fun hpCl => ?_⟩
        have hlam_g : DltY D_lt V M' (-(lam • g)) := by
          rw [← neg_smul]; exact dltY_smul hDsmul (neg_ne_zero.mpr hlam_ne) hgCl
        have hsum := dltY_add hDadd hpCl hlam_g
        have heq : p + -(lam • g) = y := by rw [← hc]; abel
        rw [heq] at hsum
        exact hT_far _ hc_ne (dltY_mono_s hDmono (by omega) hsum)
      have hp_cov : DltY D_lt V_next M' p := by
        rw [hV_next_eq, ← dltY_sup]
        refine ⟨y, hy_mem, ?_⟩
        have heq : p - y = lam • g := by rw [← hc]; abel
        rw [heq]
        exact dltY_smul hDsmul hlam_ne hgCl
      exact ⟨p, hp_J, hp_cov, y, lam, hy_mem, hlam_ne, hc.symm⟩
    -- Choose `p_g ∈ J ∩ 𝒢_cov_next` for each `g ∈ 𝒢_cov`, and show `g ↦ p_g` is injective.
    choose pfn hpfn using fun (x : 𝒢_cov) => hMap x.val x.property
    let 𝒢_cov_next := 𝒢_s.filter fun g => DltY D_lt V_next M' g
    have h𝒢_cov_sub : 𝒢_cov ⊆ 𝒢_cov_next := by
      intro g hg
      rcases Finset.mem_filter.mp hg with ⟨hg𝒢, hgCl⟩
      exact Finset.mem_filter.mpr ⟨hg𝒢, dltY_mono_sub (by rw [hV_next_eq]; exact le_sup_left) hgCl⟩
    have hImg_sub : Finset.univ.image pfn ⊆ 𝒢_cov_next \ 𝒢_cov := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
      rcases hpfn x with ⟨hpJ, hpCov, _⟩
      rcases Finset.mem_filter.mp hpJ with ⟨hp𝒢, hpNotCl⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hp𝒢, hpCov⟩,
        fun hmem => hpNotCl (Finset.mem_filter.mp hmem).2⟩
    have hpfn_inj : Function.Injective pfn := by
      intro x₁ x₂ heq
      by_contra hne
      have hne_val : x₁.val ≠ x₂.val := fun h => hne (Subtype.ext h)
      rcases hpfn x₁ with ⟨_, _, y₁, lam₁, hy₁, hlam₁, hp₁⟩
      rcases hpfn x₂ with ⟨_, _, y₂, lam₂, hy₂, hlam₂, hp₂⟩
      have heq_y : y₁ - y₂ = lam₂ • x₂.val + -(lam₁ • x₁.val) := by
        have h12 : y₁ + lam₁ • x₁.val = y₂ + lam₂ • x₂.val := by rw [← hp₁, ← hp₂, heq]
        have h13 : y₁ - y₂ = lam₂ • x₂.val - lam₁ • x₁.val := sub_eq_sub_iff_add_eq_add.mpr (by
          calc y₁ + lam₁ • x₁.val = y₂ + lam₂ • x₂.val := h12
            _ = lam₂ • x₂.val + y₂ := add_comm _ _)
        rw [h13, sub_eq_add_neg]
      have hy_nz : y₁ - y₂ ≠ 0 := by
        intro h0
        have hdep : lam₂ • x₂.val = lam₁ • x₁.val := by
          apply sub_eq_zero.mp
          rw [sub_eq_add_neg, ← heq_y, h0]
        have hx₁𝒢 := (Finset.mem_filter.mp x₁.property).1
        have hx₂𝒢 := (Finset.mem_filter.mp x₂.property).1
        have hli := (linearIndependent_pair_iff (h𝒢_nz _ hx₁𝒢)).mp (h𝒢_pind _ hx₁𝒢 _ hx₂𝒢 hne_val)
        apply hli
        have h2 := congrArg (fun z => lam₂⁻¹ • z) hdep
        simp only [smul_smul, inv_mul_cancel₀ hlam₂, one_smul] at h2
        rw [h2]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      have h1_cl : DltY D_lt V M' (lam₂ • x₂.val) :=
        dltY_smul hDsmul hlam₂ (Finset.mem_filter.mp x₂.property).2
      have h2_cl : DltY D_lt V M' (-(lam₁ • x₁.val)) := by
        rw [← neg_smul]; exact dltY_smul hDsmul (neg_ne_zero.mpr hlam₁) (Finset.mem_filter.mp x₁.property).2
      have hsum_cl : DltY D_lt V (2 * M') (y₁ - y₂) := by
        rw [heq_y, two_mul]; exact dltY_add hDadd h1_cl h2_cl
      have hy_mem : y₁ - y₂ ∈ Y := Y.sub_mem hy₁ hy₂
      rw [Submodule.mem_span_range_iff_exists_fun] at hy_mem
      rcases hy_mem with ⟨c, hc⟩
      have hc_ne : c ≠ 0 := by
        intro h0; subst h0; simp at hc; exact hy_nz hc.symm
      exact hT_far c hc_ne (hc ▸ dltY_mono_s hDmono (by omega) hsum_cl)
    have hDouble : 2 * 𝒢_cov.card ≤ 𝒢_cov_next.card := by
      have hcard_img : (Finset.univ.image pfn).card = 𝒢_cov.card := by
        rw [Finset.card_image_of_injective _ hpfn_inj, Finset.card_univ, Fintype.card_coe]
      have hcard_sdiff := Finset.card_sdiff_add_card_eq_card h𝒢_cov_sub
      have hle := Finset.card_le_card hImg_sub
      omega
    have hcov_next : ∀ [DecidablePred (fun g => DltY D_lt (Submodule.span K (H_next : Set Q)) M' g)],
        𝒢_s.card ≤ 2 ^ k * (𝒢_s.filter fun g => DltY D_lt (Submodule.span K (H_next : Set Q)) M' g).card := by
      intro _
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
      have hcov' : 𝒢_s.card ≤ 2 ^ (k + 1) * 𝒢_cov.card := by convert hcov_inst
      rw [hpow, mul_assoc] at hcov'
      have heq_f : (𝒢_s.filter fun g => DltY D_lt (Submodule.span K (H_next : Set Q)) M' g).card =
          𝒢_cov_next.card := by congr 1; ext x; simp [𝒢_cov_next, V_next]
      rw [heq_f]
      exact le_trans hcov' (Nat.mul_le_mul_left _ hDouble)
    rcases ih H_next hH_next_sub hcov_next with ⟨H_top, hH_next_top, hH_top_sub, hH_top_card, hDone'⟩
    refine ⟨H_top, Finset.Subset.trans Finset.subset_union_left hH_next_top, hH_top_sub, ?_, hDone'⟩
    have : (k + 1) * (b' - 1) = (b' - 1) + k * (b' - 1) := by ring
    omega

/-- Abstract Proposition 3.3 by induction on `b' ≥ 1`. -/
private lemma abstract_psDist_covering {K Q : Type} [Field K] [CharZero K]
    [AddCommGroup Q] [Module K Q]
    (hOS24_1 : ∀ (V : Type) [AddCommGroup V] [Module K V]
      (r δ_num δ_den : ℕ), 1 ≤ δ_num → δ_num ≤ δ_den →
      ∀ (U : Submodule K V) [FiniteDimensional K U], Module.finrank K U ≤ r →
      ∀ (F : Finset V),
        (∀ v ∈ F, v ≠ 0) →
        (∀ u ∈ F, ∀ v ∈ F, u ≠ v → LinearIndependent K ![u, v]) →
        (∀ v ∈ F, v ∉ U →
          ∃ S : Finset V, S ⊆ F ∧
            δ_num * (F.card - 1) ≤ δ_den * S.card ∧
            ∀ w ∈ S, w ≠ v ∧ w ∉ U ∧
              ((∃ x ∈ F, x ≠ v ∧ x ≠ w ∧ x ∈ Submodule.span K ({v, w} : Set V)) ∨
               (∃ u ∈ U, u ≠ 0 ∧ u ∈ Submodule.span K ({v, w} : Set V)))) →
        Module.finrank K (Submodule.span K (F : Set V)) ≤ r + (12 * δ_den) / δ_num) :
    ∀ (b' : ℕ), 1 ≤ b' →
      ∀ (M' : ℕ), 1 ≤ M' →
      ∀ (D_lt : ℕ → Q → Prop),
        (∀ s, 1 ≤ s → D_lt s 0) →
        (∀ s (c : K) x, c ≠ 0 → D_lt s x → D_lt s (c • x)) →
        (∀ s₁ s₂ x₁ x₂, D_lt s₁ x₁ → D_lt s₂ x₂ → D_lt (s₁ + s₂) (x₁ + x₂)) →
        (∀ s₁ s₂ x, s₁ ≤ s₂ → D_lt s₁ x → D_lt s₂ x) →
        ∀ (𝒢 : Finset Q),
          (∀ g ∈ 𝒢, g ≠ 0) →
          (∀ g₁ ∈ 𝒢, ∀ g₂ ∈ 𝒢, g₁ ≠ g₂ → LinearIndependent K ![g₁, g₂]) →
          (∀ (T : Fin b' → Q),
            (∀ j, T j ∈ 𝒢) → LinearIndependent K T →
            (∀ c : Fin b' → K, c ≠ 0 → ¬ D_lt M' (∑ j, c j • T j)) →
            ∃ g ∈ 𝒢, (∀ j, g ≠ T j) ∧ g ∈ Submodule.span K (Set.range T)) →
          ∃ H' : Finset Q, H' ⊆ 𝒢 ∧ H'.card ≤ coverRec b' ∧
            ∀ g ∈ 𝒢, DltY D_lt (Submodule.span K (H' : Set Q)) (3 ^ (b' - 1) * M') g := by
  classical
  intro b'
  induction b' with
  | zero => intro h; omega
  | succ n ih =>
    intro _ M' hM' D_lt hD0 hDsmul hDadd hDmono 𝒢 h𝒢_nz h𝒢_pind hNoFarIso
    cases n with
    | zero =>
      -- Base case `b' = 1`: every `g ∈ 𝒢` must satisfy `D_lt M' g`, so `H' = ∅` works.
      refine ⟨∅, Finset.empty_subset _, by simp [coverRec], fun g hg => ?_⟩
      refine ⟨0, Submodule.zero_mem _, ?_⟩
      rw [sub_zero, Nat.sub_self, pow_zero, one_mul]
      by_contra hfar
      let T : Fin 1 → Q := fun _ => g
      have hT_li : LinearIndependent K T := by
        rw [Fintype.linearIndependent_iff]
        intro c hc i
        have hc0 : c 0 • g = 0 := by simpa [T] using hc
        have : c 0 = 0 := (smul_eq_zero.mp hc0).resolve_right (h𝒢_nz g hg)
        fin_cases i; exact this
      have hT_far : ∀ c : Fin 1 → K, c ≠ 0 → ¬ D_lt M' (∑ j, c j • T j) := by
        intro c hc hD
        have hc0 : c 0 ≠ 0 := by
          intro h0; apply hc; ext j; fin_cases j; exact h0
        simp only [Fin.sum_univ_one, T] at hD
        have hD' := hDsmul M' (c 0)⁻¹ _ (inv_ne_zero hc0) hD
        rw [smul_smul, inv_mul_cancel₀ hc0, one_smul] at hD'
        exact hfar hD'
      rcases hNoFarIso T (fun _ => hg) hT_li hT_far with ⟨g', hg'𝒢, hg'_ne, hg'_span⟩
      have hne : g' ≠ g := hg'_ne 0
      have hspan1 : Submodule.span K (Set.range T) = Submodule.span K ({g} : Set Q) := by
        congr 1; ext x; simp [T]
      rw [hspan1] at hg'_span
      exact (linearIndependent_pair_iff (h𝒢_nz g hg)).mp (h𝒢_pind g hg g' hg'𝒢 hne.symm) hg'_span
    | succ m =>
      -- Inductive step `b' = m + 2 ≥ 2`.
      let b' := m + 2
      let 𝒢_s := 𝒢.filter fun g => ¬ D_lt M' g
      by_cases hGs_empty : 𝒢_s = ∅
      · refine ⟨∅, Finset.empty_subset _, by simp, fun g hg => ?_⟩
        refine ⟨0, Submodule.zero_mem _, ?_⟩
        rw [sub_zero]
        have hnot : g ∉ 𝒢_s := by rw [hGs_empty]; exact Finset.notMem_empty _
        have hcl : D_lt M' g := by
          by_contra hfar
          exact hnot (Finset.mem_filter.mpr ⟨hg, hfar⟩)
        exact hDmono M' (3 ^ (b' - 1) * M') g (Nat.le_mul_of_pos_left _ (by positivity)) hcl
      have hGs_ne : 𝒢_s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hGs_empty
      have hGs_sub : 𝒢_s ⊆ 𝒢 := Finset.filter_subset _ _
      have hGs_nz : ∀ g ∈ 𝒢_s, g ≠ 0 := fun g hg => h𝒢_nz g (hGs_sub hg)
      have hGs_pind : ∀ g₁ ∈ 𝒢_s, ∀ g₂ ∈ 𝒢_s, g₁ ≠ g₂ → LinearIndependent K ![g₁, g₂] :=
        fun g₁ hg₁ g₂ hg₂ hne => h𝒢_pind g₁ (hGs_sub hg₁) g₂ (hGs_sub hg₂) hne
      have hGs_far : ∀ g ∈ 𝒢_s, ¬ D_lt M' g := fun g hg => (Finset.mem_filter.mp hg).2
      have hGs_noFarIso : ∀ (T : Fin b' → Q),
          (∀ j, T j ∈ 𝒢_s) → LinearIndependent K T →
          (∀ c : Fin b' → K, c ≠ 0 → ¬ D_lt M' (∑ j, c j • T j)) →
          ∃ g ∈ 𝒢_s, (∀ j, g ≠ T j) ∧ g ∈ Submodule.span K (Set.range T) := by
        intro T hT_mem hT_li hT_far
        rcases hNoFarIso T (fun j => hGs_sub (hT_mem j)) hT_li hT_far with ⟨g, hg𝒢, hg_ne, hg_span⟩
        have hg_far : ¬ D_lt M' g := by
          rw [Submodule.mem_span_range_iff_exists_fun] at hg_span
          rcases hg_span with ⟨c, hc⟩
          have hc_ne : c ≠ 0 := by
            intro h0; subst h0; simp at hc; exact h𝒢_nz g hg𝒢 hc.symm
          exact hc ▸ hT_far c hc_ne
        exact ⟨g, Finset.mem_filter.mpr ⟨hg𝒢, hg_far⟩, hg_ne, hg_span⟩
      -- Step 1 on `𝒢_s`.
      rcases abstract_covering_step1 hD0 hDsmul hOS24_1 hM' (by omega : 2 ≤ b')
          𝒢_s hGs_ne hGs_nz hGs_pind hGs_far hGs_noFarIso with
        ⟨H₁, hH₁_sub, hH₁_card, 𝒢_c, h𝒢_c_sub, h𝒢_c_card, h𝒢_c_cov⟩
      -- Doubling loop with `k_rem = 2 * (b' - 1)`.
      have hcov1 : 𝒢_s.card ≤ 2 ^ (2 * (b' - 1)) *
          (𝒢_s.filter fun g => DltY D_lt (Submodule.span K (H₁ : Set Q)) M' g).card := by
        have hsub : 𝒢_c ⊆ 𝒢_s.filter (fun g => DltY D_lt (Submodule.span K (H₁ : Set Q)) M' g) :=
          fun g hg => Finset.mem_filter.mpr ⟨h𝒢_c_sub hg, h𝒢_c_cov g hg⟩
        have hpow : 2 ^ (2 * (b' - 1)) = 4 ^ (b' - 1) := by
          rw [pow_mul]; norm_num
        rw [hpow]
        exact le_trans h𝒢_c_card (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))
      rcases abstract_covering_doubling hD0 hDsmul hDadd hDmono hM' (by omega : 2 ≤ b')
          𝒢_s hGs_nz hGs_pind hGs_far hGs_noFarIso (2 * (b' - 1)) H₁ hH₁_sub
          (fun [_] => by convert hcov1) with
        ⟨H_top, _, hH_top_sub, hH_top_card, hJ_noFarIso0⟩
      -- Induction at `m + 1 = b' - 1`, `3 * M'`, `D_lt' := DltY D_lt (span H_top)` on `J_top`.
      let V_top := Submodule.span K (H_top : Set Q)
      let J_top := 𝒢_s.filter fun g => ¬ DltY D_lt V_top M' g
      have hJ_sub : J_top ⊆ 𝒢_s := Finset.filter_subset _ _
      have hJ_noFarIso : ∀ (T : Fin (m + 1) → Q),
          (∀ j, T j ∈ J_top) → LinearIndependent K T →
          (∀ c : Fin (m + 1) → K, c ≠ 0 → ¬ DltY D_lt V_top (3 * M') (∑ j, c j • T j)) →
          ∃ g ∈ J_top, (∀ j, g ≠ T j) ∧ g ∈ Submodule.span K (Set.range T) := by
        intro T hT_mem hT_li hT_far
        rcases hJ_noFarIso0 T (fun j => Finset.mem_filter.mp (hT_mem j)) hT_li hT_far with
          ⟨g, hg𝒢, hgNot, hg_ne, hg_span⟩
        exact ⟨g, Finset.mem_filter.mpr ⟨hg𝒢, hgNot⟩, hg_ne, hg_span⟩
      rcases ih (by omega : 1 ≤ m + 1) (3 * M') (by omega)
          (DltY D_lt V_top)
          (fun s hs => dltY_of_mem hD0 hs V_top.zero_mem)
          (fun s c x hc h => dltY_smul hDsmul hc h)
          (fun s₁ s₂ x₁ x₂ h₁ h₂ => dltY_add hDadd h₁ h₂)
          (fun s₁ s₂ x hs h => dltY_mono_s hDmono hs h)
          J_top
          (fun g hg => hGs_nz g (hJ_sub hg))
          (fun g₁ hg₁ g₂ hg₂ hne => hGs_pind g₁ (hJ_sub hg₁) g₂ (hJ_sub hg₂) hne)
          hJ_noFarIso with
        ⟨H'', hH''_sub, hH''_card, hH''_cov⟩
      -- Combine `H' := H_top ∪ H''`.
      let H' := H_top ∪ H''
      have hH'_sub : H' ⊆ 𝒢 :=
        Finset.union_subset (hH_top_sub.trans hGs_sub) (hH''_sub.trans (hJ_sub.trans hGs_sub))
      have hH'_card : H'.card ≤ coverRec b' := by
        have h1 : H'.card ≤ H_top.card + H''.card := Finset.card_union_le _ _
        have h2 : 2 * (b' - 1) * (b' - 1) = 2 * (m + 1) ^ 2 := by dsimp [b']; ring
        have h3 : coverRec b' = coverRec (m + 1) + b' + 6 * 4 ^ b' + 2 * (m + 1) ^ 2 := rfl
        omega
      refine ⟨H', hH'_sub, hH'_card, fun g hg => ?_⟩
      have hspan_eq : Submodule.span K (H' : Set Q) = V_top ⊔ Submodule.span K (H'' : Set Q) := by
        simp [H', V_top, Submodule.span_union]
      rw [hspan_eq]
      by_cases hg_s : g ∈ 𝒢_s
      · by_cases hg_J : g ∈ J_top
        · have hcov := hH''_cov g hg_J
          rw [dltY_sup] at hcov
          have hpow : 3 ^ (m + 1 - 1) * (3 * M') = 3 ^ (b' - 1) * M' := by
            dsimp [b']
            show 3 ^ m * (3 * M') = 3 ^ (m + 1) * M'
            rw [pow_succ']
            ring
          rwa [hpow] at hcov
        · have hg_top : DltY D_lt V_top M' g := by
            by_contra hnot
            exact hg_J (Finset.mem_filter.mpr ⟨hg_s, hnot⟩)
          exact dltY_mono_sub le_sup_left
            (dltY_mono_s hDmono (Nat.le_mul_of_pos_left _ (by positivity)) hg_top)
      · have hg_w : D_lt M' g := by
          by_contra hfar
          exact hg_s (Finset.mem_filter.mpr ⟨hg, hfar⟩)
        exact ⟨0, Submodule.zero_mem _, by
          rw [sub_zero]
          exact hDmono M' (3 ^ (b' - 1) * M') g (Nat.le_mul_of_pos_left _ (by positivity)) hg_w⟩

theorem projective_psDist_covering {K : Type} [Field K] [CharZero K]
    {N e d M' b' : ℕ} (hd : 1 ≤ d) (hde : d ≤ e) (hM' : 1 ≤ M') (hb' : 1 ≤ b')
    (hOS24 : OS24Theorem)
    {U : GradedSubspace K N e}
    (V_core V_base : QuotGradedSubspace U) (hLe : V_core.Le V_base)
    (𝒢 : Finset U.quotRing)
    (h𝒢_hom : ∀ F ∈ 𝒢, IsQuotForm U d F)
    (h𝒢_notmem : ∀ F ∈ 𝒢, F ∉ V_core.subalgebra)
    (h𝒢_pind : ∀ F₁ ∈ 𝒢, ∀ F₂ ∈ 𝒢, F₁ ≠ F₂ →
      ∀ c₁ c₂ : K, c₁ • F₁ + c₂ • F₂ ∈ V_core.subalgebra → c₁ = 0 ∧ c₂ = 0)
    (hNoFarIso : ∀ (T : Fin b' → U.quotRing),
      (∀ j, T j ∈ 𝒢) →
      (∀ (c : Fin b' → K), (∑ j, c j • T j) ∈ V_core.subalgebra → c = 0) →
      (∀ (c : Fin b' → K), c ≠ 0 → ¬ PsDistLt d M' (∑ j, c j • T j) V_base) →
      ∃ F ∈ 𝒢, (∀ j, F ≠ T j) ∧
        ∃ (c : Fin b' → K), F - ∑ j, c j • T j ∈ V_core.subalgebra) :
    ∃ (H' : Finset U.quotRing) (hH' : H' ⊆ 𝒢), H'.card ≤ coverSize b' ∧
      let W : QuotGradedSubspace U :=
        { piece := fun i =>
            if i.val + 1 = d then V_base.piece i ⊔ Submodule.span K (H' : Set U.quotRing)
            else V_base.piece i
          isQuotForm := fun i r hr => by
            split_ifs at hr with hi
            · rw [Submodule.mem_sup] at hr
              rcases hr with ⟨v, hv, x, hx, rfl⟩
              rcases V_base.isQuotForm i v hv with ⟨Fv, hFv, rfl⟩
              have hx_hom : IsQuotForm U (i.val + 1) x := by
                refine Submodule.span_induction (p := fun y _ => IsQuotForm U (i.val + 1) y)
                  ?_ ?_ ?_ ?_ hx
                · intro y hy; rw [hi]; exact h𝒢_hom y (hH' hy)
                · exact ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, map_zero _⟩
                · intro a b _ _ ⟨Fa, hFa, ha⟩ ⟨Fb, hFb, hb⟩
                  exact ⟨Fa + Fb, hFa.add hFb, by rw [map_add, ha, hb]⟩
                · intro c a _ ⟨Fa, hFa, ha⟩
                  refine ⟨c • Fa, ?_, by rw [map_smul, ha]⟩
                  have hC := MvPolynomial.isHomogeneous_C (Fin N) c
                  simpa [MvPolynomial.smul_eq_C_mul] using hC.mul hFa
              rcases hx_hom with ⟨Fx, hFx, rfl⟩
              exact ⟨Fv + Fx, hFv.add hFx, map_add _ _ _⟩
            · exact V_base.isQuotForm i r hr }
      ∀ F ∈ 𝒢, PsDistLt d (3 ^ b' * M') F W := by
  classical
  -- Work in the quotient `Q := R_d ⧸ (V_core.subalgebra ∩ R_d)`.
  let Rd : Submodule K U.quotRing :=
    { carrier := { F | IsQuotForm U d F }
      zero_mem' := isQuotForm_zero U d
      add_mem' := fun ha hb => isQuotForm_add ha hb
      smul_mem' := fun c _ ha => isQuotForm_smul c ha }
  let Kcore : Submodule K Rd := V_core.subalgebra.toSubmodule.comap Rd.subtype
  let Q := Rd ⧸ Kcore
  let π : Rd →ₗ[K] Q := Submodule.mkQ Kcore
  have hVcore_le_Vbase : V_core.subalgebra ≤ V_base.subalgebra := by
    refine Algebra.adjoin_mono ?_
    exact iSup_le fun i => le_trans (hLe i) (le_iSup V_base.piece i)
  -- `PsDistLt` depends only on the coset in `Q`.
  have hPs_shift : ∀ (F₁ F₂ : Rd) (s : ℕ), π F₁ = π F₂ →
      PsDistLt d s F₁.val V_base → PsDistLt d s F₂.val V_base := by
    intro F₁ F₂ s hπ h1
    have hdiff : F₁.val - F₂.val ∈ V_core.subalgebra := by
      have : F₁ - F₂ ∈ Kcore := (Submodule.Quotient.eq Kcore).mp hπ
      exact this
    rcases h1 with ⟨hs, Q₁, hQ₁V, hQ₁d, hcol⟩
    refine ⟨hs, Q₁ - (F₁.val - F₂.val),
      V_base.subalgebra.sub_mem hQ₁V (hVcore_le_Vbase hdiff),
      isQuotForm_sub hQ₁d (isQuotForm_sub F₁.property F₂.property), ?_⟩
    have heq : F₂.val - (Q₁ - (F₁.val - F₂.val)) = F₁.val - Q₁ := by ring
    rcases hcol with hEq | hCol
    · exact Or.inl (by rw [hEq]; ring)
    · exact Or.inr (heq ▸ hCol)
  let D_lt : ℕ → Q → Prop := fun s x => ∃ F : Rd, π F = x ∧ PsDistLt d s F.val V_base
  have hD_iff : ∀ (s : ℕ) (F : Rd), D_lt s (π F) ↔ PsDistLt d s F.val V_base := by
    intro s F
    exact ⟨fun ⟨F', hπ, h⟩ => hPs_shift F' F s hπ h, fun h => ⟨F, rfl, h⟩⟩
  have hD0 : ∀ s, 1 ≤ s → D_lt s 0 := fun s hs =>
    ⟨0, map_zero π, hs, 0, V_base.subalgebra.zero_mem, isQuotForm_zero U d, Or.inl rfl⟩
  have hDsmul : ∀ s (c : K) x, c ≠ 0 → D_lt s x → D_lt s (c • x) := by
    rintro s c _ hc ⟨F, rfl, hs, Q₁, hQ₁V, hQ₁d, hcol⟩
    refine ⟨c • F, map_smul π c F, hs, c • Q₁, Subalgebra.smul_mem _ hQ₁V c,
      isQuotForm_smul c hQ₁d, ?_⟩
    rcases hcol with hEq | hCol
    · exact Or.inl (by change c • F.val = c • Q₁; rw [hEq])
    · refine Or.inr ?_
      change HasQuotCollapse U d (s - 1) (c • F.val - c • Q₁)
      rw [← smul_sub]
      exact hasQuotCollapse_smul c hCol
  have hDadd : ∀ s₁ s₂ x₁ x₂, D_lt s₁ x₁ → D_lt s₂ x₂ → D_lt (s₁ + s₂) (x₁ + x₂) := by
    rintro s₁ s₂ _ _ ⟨F₁, rfl, h₁⟩ ⟨F₂, rfl, h₂⟩
    exact ⟨F₁ + F₂, map_add π F₁ F₂, psDistLt_add h₁ h₂⟩
  have hDmono : ∀ s₁ s₂ x, s₁ ≤ s₂ → D_lt s₁ x → D_lt s₂ x := by
    rintro s₁ s₂ _ hs ⟨F, rfl, hs₁, Q₁, hQ₁V, hQ₁d, hcol⟩
    refine ⟨F, rfl, le_trans hs₁ hs, Q₁, hQ₁V, hQ₁d, ?_⟩
    rcases hcol with hEq | hCol
    · exact Or.inl hEq
    · by_cases ht : s₁ - 1 = 0
      · rw [ht] at hCol
        exact Or.inl (sub_eq_zero.mp (hasQuotCollapse_zero_eq_zero hCol))
      · exact Or.inr (hasQuotCollapse_mono_pos (by omega) (by omega) hCol)
  -- Embed `𝒢` into `Q` injectively via `toQ`.
  let toRd : U.quotRing → Rd := fun F =>
    if h : F ∈ 𝒢 then ⟨F, h𝒢_hom F h⟩ else 0
  let toQ : U.quotRing → Q := fun F => π (toRd F)
  have htoQ_inj : Set.InjOn toQ (𝒢 : Set U.quotRing) := by
    intro F₁ hF₁ F₂ hF₂ heq
    by_contra hne
    have hdiff : F₁ - F₂ ∈ V_core.subalgebra := by
      have h1 : toRd F₁ - toRd F₂ ∈ Kcore := (Submodule.Quotient.eq Kcore).mp heq
      have h2 : (toRd F₁ - toRd F₂).val ∈ V_core.subalgebra := h1
      simpa [toRd, Finset.mem_coe.mp hF₁, Finset.mem_coe.mp hF₂] using h2
    have hlin : (1 : K) • F₁ + (-1 : K) • F₂ ∈ V_core.subalgebra := by
      simpa [sub_eq_add_neg] using hdiff
    have h0 := (h𝒢_pind F₁ (Finset.mem_coe.mp hF₁) F₂ (Finset.mem_coe.mp hF₂) hne 1 (-1) hlin).1
    exact one_ne_zero h0
  let 𝒢_Q : Finset Q := 𝒢.image toQ
  have h𝒢_Q_nz : ∀ g ∈ 𝒢_Q, g ≠ 0 := by
    intro g hg h0
    rcases Finset.mem_image.mp hg with ⟨F, hF, rfl⟩
    have hmem : toRd F ∈ Kcore := (Submodule.Quotient.mk_eq_zero Kcore).mp h0
    have hmem' : (toRd F).val ∈ V_core.subalgebra := hmem
    have : F ∈ V_core.subalgebra := by simpa [toRd, hF] using hmem'
    exact h𝒢_notmem F hF this
  have h𝒢_Q_pind : ∀ g₁ ∈ 𝒢_Q, ∀ g₂ ∈ 𝒢_Q, g₁ ≠ g₂ → LinearIndependent K ![g₁, g₂] := by
    intro g₁ hg₁ g₂ hg₂ hne
    rcases Finset.mem_image.mp hg₁ with ⟨F₁, hF₁, rfl⟩
    rcases Finset.mem_image.mp hg₂ with ⟨F₂, hF₂, rfl⟩
    have hFne : F₁ ≠ F₂ := fun h => hne (congrArg toQ h)
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum0 : π (c 0 • toRd F₁ + c 1 • toRd F₂) = 0 := by
      simpa [Fin.sum_univ_two, toQ, map_add, map_smul] using hc
    have hmem : c 0 • F₁ + c 1 • F₂ ∈ V_core.subalgebra := by
      have h1 : c 0 • toRd F₁ + c 1 • toRd F₂ ∈ Kcore :=
        (Submodule.Quotient.mk_eq_zero Kcore).mp hsum0
      have h2 : (c 0 • toRd F₁ + c 1 • toRd F₂).val ∈ V_core.subalgebra := h1
      simpa [toRd, hF₁, hF₂] using h2
    rcases h𝒢_pind F₁ hF₁ F₂ hF₂ hFne (c 0) (c 1) hmem with ⟨hc0, hc1⟩
    fin_cases i <;> assumption
  have h𝒢_Q_noFarIso : ∀ (T : Fin b' → Q),
      (∀ j, T j ∈ 𝒢_Q) → LinearIndependent K T →
      (∀ c : Fin b' → K, c ≠ 0 → ¬ D_lt M' (∑ j, c j • T j)) →
      ∃ g ∈ 𝒢_Q, (∀ j, g ≠ T j) ∧ g ∈ Submodule.span K (Set.range T) := by
    intro T hT_mem hT_li hT_far
    choose T_R hTR_mem hTR_eq using fun j => Finset.mem_image.mp (hT_mem j)
    have hTR_li : ∀ c : Fin b' → K, (∑ j, c j • T_R j) ∈ V_core.subalgebra → c = 0 := by
      intro c hmem
      have hπ0 : ∑ j, c j • T j = 0 := by
        have h1 : ∑ j, c j • toRd (T_R j) ∈ Kcore := by
          change (∑ j, c j • toRd (T_R j)).val ∈ V_core.subalgebra
          simpa [toRd, hTR_mem] using hmem
        have h2 : π (∑ j, c j • toRd (T_R j)) = 0 := (Submodule.Quotient.mk_eq_zero Kcore).mpr h1
        simpa [map_sum, map_smul, toQ, hTR_eq] using h2
      ext j
      exact Fintype.linearIndependent_iff.mp hT_li c hπ0 j
    have hTR_far : ∀ c : Fin b' → K, c ≠ 0 → ¬ PsDistLt d M' (∑ j, c j • T_R j) V_base := by
      intro c hc hPs
      apply hT_far c hc
      have hRd : π (∑ j, c j • toRd (T_R j)) = ∑ j, c j • T j := by
        simp [map_sum, map_smul, toQ, hTR_eq]
      rw [← hRd, hD_iff]
      simpa [toRd, hTR_mem] using hPs
    rcases hNoFarIso T_R hTR_mem hTR_li hTR_far with ⟨F, hF𝒢, hF_ne, c, hc_mem⟩
    refine ⟨toQ F, Finset.mem_image_of_mem toQ hF𝒢, fun j hEq => ?_, ?_⟩
    · exact hF_ne j (htoQ_inj (Finset.mem_coe.mpr hF𝒢) (Finset.mem_coe.mpr (hTR_mem j)) (hEq.trans (hTR_eq j).symm))
    · have hπeq : toQ F = ∑ j, c j • T j := by
        have hdiff : toRd F - ∑ j, c j • toRd (T_R j) ∈ Kcore := by
          change (toRd F - ∑ j, c j • toRd (T_R j)).val ∈ V_core.subalgebra
          simpa [toRd, hF𝒢, hTR_mem] using hc_mem
        have h0 : π (toRd F - ∑ j, c j • toRd (T_R j)) = 0 :=
          (Submodule.Quotient.mk_eq_zero Kcore).mpr hdiff
        rw [map_sub, map_sum] at h0
        have h1 : π (toRd F) = ∑ j, π (c j • toRd (T_R j)) := sub_eq_zero.mp h0
        simpa [toQ, map_smul, hTR_eq] using h1
      rw [hπeq]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  -- Apply `abstract_psDist_covering`.
  rcases abstract_psDist_covering (hOS24.1 K) b' hb' M' hM' D_lt hD0 hDsmul hDadd hDmono
      𝒢_Q h𝒢_Q_nz h𝒢_Q_pind h𝒢_Q_noFarIso with ⟨H'_Q, hH'_Q_sub, hH'_Q_card, hH'_Q_cov⟩
  let H' : Finset U.quotRing := 𝒢.filter fun F => toQ F ∈ H'_Q
  have hH'_sub : H' ⊆ 𝒢 := Finset.filter_subset _ _
  have hH'_img : H'.image toQ = H'_Q := by
    ext g; simp only [H', Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨F, ⟨_, hg⟩, rfl⟩; exact hg
    · intro hg
      rcases Finset.mem_image.mp (hH'_Q_sub hg) with ⟨F, hF, rfl⟩
      exact ⟨F, ⟨hF, hg⟩, rfl⟩
  have hH'_card : H'.card ≤ coverSize b' := by
    have hcard : H'.card = H'_Q.card := by
      rw [← hH'_img]
      exact (Finset.card_image_of_injOn (htoQ_inj.mono (Finset.coe_subset.mpr hH'_sub))).symm
    exact le_trans (le_of_eq hcard) (le_trans hH'_Q_card (coverRec_le_coverSize b' hb'))
  refine ⟨H', hH'_sub, hH'_card, ?_⟩
  intro W F hF𝒢
  have hcov := hH'_Q_cov (toQ F) (Finset.mem_image_of_mem toQ hF𝒢)
  rcases hcov with ⟨y, hy_span, hD⟩
  rw [← hH'_img, Finset.coe_image] at hy_span
  have hy_map : y ∈ (Submodule.span K (toRd '' (H' : Set U.quotRing))).map π := by
    rw [Submodule.map_span, ← Set.image_comp]; exact hy_span
  rcases hy_map with ⟨h_rd, hh_span, rfl⟩
  have hPs_diff : PsDistLt d (3 ^ (b' - 1) * M') (F - h_rd.val) V_base := by
    have h1 : D_lt (3 ^ (b' - 1) * M') (π (toRd F - h_rd)) := by
      rwa [map_sub]
    rw [hD_iff] at h1
    simpa [toRd, hF𝒢] using h1
  -- Show `h_rd.val ∈ W.subalgebra` and `IsQuotForm U d h_rd.val`.
  have hW_base : V_base.subalgebra ≤ W.subalgebra := by
    refine Algebra.adjoin_mono ?_
    refine iSup_le fun i => le_trans ?_ (le_iSup W.piece i)
    dsimp [W]; split_ifs
    · exact le_sup_left
    · exact le_rfl
  have hh_in_W : h_rd.val ∈ W.subalgebra := by
    have hspan_val : h_rd.val ∈ Submodule.span K (H' : Set U.quotRing) := by
      have hmem : h_rd.val ∈ (Submodule.span K (toRd '' (H' : Set U.quotRing))).map Rd.subtype :=
        ⟨h_rd, hh_span, rfl⟩
      rw [Submodule.map_span] at hmem
      refine Submodule.span_mono ?_ hmem
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hx𝒢 : x ∈ 𝒢 := hH'_sub (Finset.mem_coe.mp hx)
      simpa [toRd, hx𝒢] using hx
    refine Algebra.subset_adjoin ?_
    refine Submodule.mem_iSup_of_mem ⟨d - 1, by omega⟩ ?_
    dsimp [W]
    have hd1 : (⟨d - 1, by omega⟩ : Fin e).val + 1 = d := by dsimp; omega
    simp only [hd1, ↓reduceIte]
    exact Submodule.mem_sup_right hspan_val
  rcases hPs_diff with ⟨hs, Q₁, hQ₁V, hQ₁d, hcol⟩
  have hpow_le : 3 ^ (b' - 1) * M' ≤ 3 ^ b' * M' :=
    Nat.mul_le_mul_right M' (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  refine ⟨le_trans hs hpow_le, Q₁ + h_rd.val, W.subalgebra.add_mem (hW_base hQ₁V) hh_in_W,
    isQuotForm_add hQ₁d h_rd.property, ?_⟩
  have heq : F - (Q₁ + h_rd.val) = (F - h_rd.val) - Q₁ := by ring
  rcases hcol with hEq | hCol
  · exact Or.inl (eq_add_of_sub_eq hEq)
  · by_cases ht : 3 ^ (b' - 1) * M' - 1 = 0
    · rw [ht] at hCol
      exact Or.inl (by rw [← sub_eq_zero, heq]; exact hasQuotCollapse_zero_eq_zero hCol)
    · exact Or.inr (heq ▸ hasQuotCollapse_mono_pos (by omega) (by omega) hCol)

/-! ## General Graded Quotient Helpers (`Lemma 3.5`, `(I4)` Coprimality Away From `y`, and Span Lifting) -/

private lemma isStrong_of_isLiftedStrong_pd {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} {V : QuotGradedSubspace U} {B : StrengthFn e}
    (hAsc : IsAscending B) (hV : V.IsLiftedStrong B) : U.IsStrong B := by
  have hbot : (QuotGradedSubspace.bot U).IsLiftedStrong B :=
    isLiftedStrong_of_le hAsc (fun _ => bot_le) hV
  let Lbot : GradedSubspace K N e :=
    { piece := fun _ => ⊥
      isHomogeneous := fun _ _ hx => by
        rw [Submodule.mem_bot] at hx
        subst hx
        exact MvPolynomial.isHomogeneous_zero _ _ _ }
  have hsup_eq : U.sup Lbot = U := by
    cases U
    simp only [GradedSubspace.sup, Lbot, sup_bot_eq]
  have hstrong := hbot Lbot (fun i => by simp [Lbot, QuotGradedSubspace.bot])
    (fun i => by
      change Module.finrank K (⊥ : Submodule K _) = Module.finrank K (⊥ : Submodule K _)
      rw [finrank_bot, finrank_bot])
  rwa [hsup_eq] at hstrong

private lemma finsupp_degree_eq_sum_pd {N : ℕ} (m : Fin N →₀ ℕ) :
    m.degree = ∑ i : Fin N, m i := by
  change ∑ i ∈ m.support, m i = ∑ i : Fin N, m i
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simpa using hi

private lemma finsupp_weight_one_eq_sum_pd {N : ℕ} (m : Fin N →₀ ℕ) :
    (Finsupp.weight (R := ℕ) (1 : Fin N → ℕ)) m = ∑ i : Fin N, m i := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype]

private lemma finsupp_sum_eq_sum_pd {N : ℕ} (m : Fin N →₀ ℕ) :
    (m.sum fun _ k => k) = ∑ i : Fin N, m i := by
  simp [Finsupp.sum_fintype]

private noncomputable def finsetExpsEq_pd (N d : ℕ) : Finset (Fin N →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin N => Finset.range (d + 1)).filter
    (fun m => ∑ i : Fin N, m i = d)).image Finsupp.equivFunOnFinite.symm

private lemma mem_finsetExpsEq_pd_iff {N d : ℕ} (m : Fin N →₀ ℕ) :
    m ∈ finsetExpsEq_pd N d ↔ ∑ i : Fin N, m i = d := by
  simp only [finsetExpsEq_pd, Finset.mem_image, Finset.mem_filter, Fintype.mem_piFinset,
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

private lemma finiteDimensional_homogeneousSubmodule_pd (K : Type) [Field K] (N d : ℕ) :
    FiniteDimensional K (MvPolynomial.homogeneousSubmodule (Fin N) K d) := by
  classical
  let S := finsetExpsEq_pd N d
  have hle : MvPolynomial.homogeneousSubmodule (Fin N) K d ≤
      Submodule.span K ((fun m => MvPolynomial.monomial m (1 : K)) '' (S : Set (Fin N →₀ ℕ))) := by
    intro p hp
    rw [MvPolynomial.as_sum p]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hm_deg : ∑ i : Fin N, m i = d := by
      have h1 := hp (MvPolynomial.mem_support_iff.mp hm)
      rwa [finsupp_weight_one_eq_sum_pd] at h1
    have hm_mem : m ∈ S := (mem_finsetExpsEq_pd_iff m).mpr hm_deg
    have hmon : MvPolynomial.monomial m (p.coeff m) =
        p.coeff m • MvPolynomial.monomial m (1 : K) := by
      simp [MvPolynomial.smul_monomial]
    rw [hmon]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hm_mem, rfl⟩)
  have : FiniteDimensional K
      (Submodule.span K ((fun m => MvPolynomial.monomial m (1 : K)) '' (S : Set (Fin N →₀ ℕ)))) :=
    FiniteDimensional.span_of_finite K (Set.Finite.image _ S.finite_toSet)
  exact Submodule.finiteDimensional_of_le hle

private lemma finiteDimensional_gradedSubspace_piece_pd {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) (i : Fin e) : FiniteDimensional K (U.piece i) := by
  have := finiteDimensional_homogeneousSubmodule_pd K N (i.val + 1)
  exact Submodule.finiteDimensional_of_le
    (show U.piece i ≤ MvPolynomial.homogeneousSubmodule (Fin N) K (i.val + 1) from
      fun p hp => U.isHomogeneous i p hp)

private lemma card_finsupp_sum_le_pd (D r : ℕ) :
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

private lemma finrank_span_products_le_pd {K R : Type*} [Field K] [CommRing R] [Algebra K R]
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
      rw [← finsupp_sum_eq_sum_pd]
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
    _ = (D + r).choose r := card_finsupp_sum_le_pd D r

private lemma exists_irred_finset_reps_pd {K : Type} [Field K] {N e k d : ℕ}
    {U : GradedSubspace K N e} [IsDomain U.quotRing] [UniqueFactorizationMonoid U.quotRing]
    (C : QuotCircuit U k d) :
    ∃ ℐ : Finset U.quotRing,
      (∀ q ∈ ℐ, q ∈ C.irredSet) ∧
      (∀ q₁ ∈ ℐ, ∀ q₂ ∈ ℐ, q₁ ≠ q₂ → ¬ Associated q₁ q₂) ∧
      (∀ q ∈ C.irredSet, ∃ q' ∈ ℐ, Associated q q') ∧
      Submodule.span K (ℐ : Set U.quotRing) = Submodule.span K C.irredSet := by
  classical
  have hterm_ne : ∀ i : Fin k, C.term i ≠ 0 := quotCircuit_term_ne_zero C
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

private lemma exists_orth_poly_vector_pd {K : Type} [Field K] {m : ℕ}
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

/-- Arbitrary-degree `ForGeneral` nonvanishing along `gradedQuotMap`. -/
private lemma forGeneral_gradedQuotMap_ne_zero_pd {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e m : ℕ} (hN : 1 ≤ N) (he : 1 ≤ e)
    {B : StrengthFn e} (hB : IsAHSufficient e B)
    {U : GradedSubspace K N e} {V : QuotGradedSubspace U} (b : BasisLift V m)
    (hV : V.IsLiftedStrong B)
    {P : U.quotRing} (hP : P ≠ 0) :
    ForGeneral K m fun α => gradedQuotMap U b α P ≠ 0 := by
  classical
  have hU_strong : U.IsStrong B := isStrong_of_isLiftedStrong_pd hB.1 hV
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
  let MonD := finsetExpsEq_pd (N + 1) D
  let uBasis (i : Fin e) : Module.Basis (Fin (Module.finrank K (U.piece i))) K (U.piece i) :=
    have := finiteDimensional_gradedSubspace_piece_pd U i
    Module.finBasis K (U.piece i)
  let IdxU := Σ (i : Fin e) (_ : Fin (Module.finrank K (U.piece i))), { μ // μ ∈ finsetExpsEq_pd (N + 1) (D - (i.val + 1)) }
  let IdxB := Σ (j : Fin m), { μ // μ ∈ finsetExpsEq_pd (N + 1) (D - ((b.deg j).val + 1)) }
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
      · rw [mem_finsetExpsEq_pd_iff, ← finsupp_weight_one_eq_sum_pd]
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
              rw [finsupp_degree_eq_sum_pd]; exact (mem_finsetExpsEq_pd_iff ν.1).mp ν.2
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
              rw [finsupp_degree_eq_sum_pd]; exact (mem_finsetExpsEq_pd_iff ν.1).mp ν.2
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
  rcases exists_orth_poly_vector_pd vVec wVec hv_notmem with ⟨aKt, hg_ne, hw_orth⟩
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
      have hν_mem : ν ∈ finsetExpsEq_pd (N + 1) (D - (i.val + 1)) :=
        (mem_finsetExpsEq_pd_iff ν).mpr (by omega)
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
        MvPolynomial.isHomogeneous_monomial (1 : K) (finsupp_degree_eq_sum_pd ν)
      have hhom : (MvPolynomial.monomial ν (1 : K) * y).IsHomogeneous ((∑ t : Fin (N + 1), ν t) + (i.val + 1)) :=
        h1.mul ((gradedQuotSpace U b α).isHomogeneous i y hy)
      simp only [Lα, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        MvPolynomial.lcoeff_apply]
      refine Finset.sum_eq_zero fun μ _ => ?_
      have hμ_deg : ∑ t : Fin (N + 1), μ.1 t = D := (mem_finsetExpsEq_pd_iff μ.1).mp μ.2
      have hc0 : (MvPolynomial.monomial ν (1 : K) * y).coeff μ.1 = 0 := by
        by_contra hc_ne
        have h1 := hhom hc_ne
        rw [finsupp_weight_one_eq_sum_pd] at h1
        omega
      rw [hc0, mul_zero]
  have h1 := hLα_ideal _ hzero 1
  rw [one_mul, hLα_F] at h1
  exact hαg h1

/-- Bézout elimination of a variable `l` for two coprime polynomials in `K[σ]`. -/
private lemma exists_bezout_elim_var_pair {K : Type} [Field K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P₁ P₂ : MvPolynomial σ K) (hP₁ : P₁ ≠ 0) (_hP₂ : P₂ ≠ 0)
    (hCop : ∀ g : MvPolynomial σ K, g ∣ P₁ → g ∣ P₂ → IsUnit g) (l : σ) :
    ∃ (A B D : MvPolynomial σ K), D ≠ 0 ∧ D.degreeOf l = 0 ∧ A * P₁ + B * P₂ = D := by
  classical
  let e : σ ≃ Option {j : σ // j ≠ l} :=
    { toFun := fun j => if h : j = l then none else some ⟨j, h⟩
      invFun := Option.elim' l Subtype.val
      left_inv := fun j => by by_cases h : j = l <;> simp [h]
      right_inv := fun o => by
        cases o with
        | none => simp
        | some j => simp [j.2] }
  let A_ring := MvPolynomial {j : σ // j ≠ l} K
  let F_field := FractionRing A_ring
  let : StrongNormalizationMonoid A_ring := UniqueFactorizationMonoid.strongNormalizationMonoid
  let : NormalizedGCDMonoid A_ring := UniqueFactorizationMonoid.toNormalizedGCDMonoid A_ring
  let ψ : MvPolynomial σ K ≃ₐ[K] Polynomial A_ring :=
    (MvPolynomial.renameEquiv K e).trans (MvPolynomial.optionEquivLeft K {j : σ // j ≠ l})
  let ιF : Polynomial A_ring →+* Polynomial F_field := Polynomial.mapRingHom (algebraMap A_ring F_field)
  have hιF_inj : Function.Injective ιF :=
    Polynomial.map_injective (algebraMap A_ring F_field) (IsFractionRing.injective A_ring F_field)
  let I : Ideal (Polynomial F_field) := Ideal.span ({ιF (ψ P₁), ιF (ψ P₂)} : Set (Polynomial F_field))
  let g : Polynomial F_field := Submodule.IsPrincipal.generator I
  have hg_span : Ideal.span ({g} : Set (Polynomial F_field)) = I :=
    Submodule.IsPrincipal.span_singleton_generator I
  have hg_dvd₁ : g ∣ ιF (ψ P₁) :=
    Ideal.mem_span_singleton.mp (hg_span ▸ Ideal.subset_span (Set.mem_insert _ _))
  have hg_dvd₂ : g ∣ ιF (ψ P₂) :=
    Ideal.mem_span_singleton.mp (hg_span ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have hg_ne : g ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hg_dvd₁
    have hψ0 : ψ P₁ = 0 := hιF_inj (hg_dvd₁.trans (map_zero ιF).symm)
    exact hP₁ (ψ.injective (hψ0.trans (map_zero ψ).symm))
  have hg_unit : IsUnit g := by
    let pA : Polynomial A_ring := IsLocalization.integerNormalization (nonZeroDivisors A_ring) g
    obtain ⟨c₀, hc₀, hpA_spec⟩ :=
      IsLocalization.integerNormalization_spec (nonZeroDivisors A_ring) g
    have hc₀_ne : c₀ ≠ 0 := nonZeroDivisors.ne_zero hc₀
    have hpA_map : ιF pA = Polynomial.C (algebraMap A_ring F_field c₀) * g := by
      change Polynomial.map (algebraMap A_ring F_field) pA = _
      rw [hpA_spec, Algebra.smul_def]
      rfl
    have hpA_ne : pA ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hpA_map
      have hcF : (Polynomial.C (algebraMap A_ring F_field c₀) : Polynomial F_field) ≠ 0 :=
        Polynomial.C_ne_zero.mpr (fun h => hc₀_ne ((IsFractionRing.injective A_ring F_field) (by simpa using h)))
      exact mul_ne_zero hcF hg_ne hpA_map.symm
    let qA : Polynomial A_ring := pA.primPart
    have hqA_prim : qA.IsPrimitive := Polynomial.isPrimitive_primPart pA
    have hcontent_ne : pA.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hpA_ne
    have hqA_assoc : Associated (ιF qA) g := by
      have h1 : ιF pA = Polynomial.C (algebraMap A_ring F_field pA.content) * ιF qA := by
        have := congrArg ιF (Polynomial.eq_C_content_mul_primPart pA)
        simpa [ιF, Polynomial.map_mul, Polynomial.map_C] using this
      have hcF : IsUnit (Polynomial.C (algebraMap A_ring F_field c₀) : Polynomial F_field) :=
        Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h =>
          hc₀_ne ((IsFractionRing.injective A_ring F_field) (by simpa using h))))
      have hcntF : IsUnit (Polynomial.C (algebraMap A_ring F_field pA.content) : Polynomial F_field) :=
        Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h =>
          hcontent_ne ((IsFractionRing.injective A_ring F_field) (by simpa using h))))
      have h_a1 : Associated (ιF qA) (ιF pA) := by
        rcases hcntF with ⟨u, hu⟩
        exact ⟨u, by rw [hu, mul_comm, ← h1]⟩
      have h_a2 : Associated (ιF pA) g := by
        rcases hcF with ⟨u, hu⟩
        exact ⟨u⁻¹, by rw [hpA_map, ← hu, mul_comm (u : Polynomial F_field) g, mul_assoc, Units.mul_inv, mul_one]⟩
      exact h_a1.trans h_a2
    have hqA_dvd₁ : qA ∣ ψ P₁ :=
      (Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map F_field hqA_prim).mpr
        (hqA_assoc.dvd_iff_dvd_left.mpr hg_dvd₁)
    have hqA_dvd₂ : qA ∣ ψ P₂ :=
      (Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map F_field hqA_prim).mpr
        (hqA_assoc.dvd_iff_dvd_left.mpr hg_dvd₂)
    have hψqA_dvd₁ : ψ.symm qA ∣ P₁ := by
      rcases hqA_dvd₁ with ⟨r, hr⟩
      exact ⟨ψ.symm r, by rw [← map_mul, ← hr, ψ.symm_apply_apply]⟩
    have hψqA_dvd₂ : ψ.symm qA ∣ P₂ := by
      rcases hqA_dvd₂ with ⟨r, hr⟩
      exact ⟨ψ.symm r, by rw [← map_mul, ← hr, ψ.symm_apply_apply]⟩
    have hunit_qA : IsUnit qA := by
      simpa using (hCop (ψ.symm qA) hψqA_dvd₁ hψqA_dvd₂).map ψ
    exact hqA_assoc.isUnit_iff.mp (hunit_qA.map ιF)
  have h1_mem : (1 : Polynomial F_field) ∈ I := by
    rw [← hg_span, Ideal.mem_span_singleton]
    exact hg_unit.dvd
  rw [Ideal.mem_span_pair] at h1_mem
  rcases h1_mem with ⟨b₁, b₂, hb⟩
  obtain ⟨s₁, hs₁, hspec₁⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A_ring) b₁
  obtain ⟨s₂, hs₂, hspec₂⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A_ring) b₂
  let bA₁ := IsLocalization.integerNormalization (nonZeroDivisors A_ring) b₁
  let bA₂ := IsLocalization.integerNormalization (nonZeroDivisors A_ring) b₂
  have hs₁_ne : s₁ ≠ 0 := nonZeroDivisors.ne_zero hs₁
  have hs₂_ne : s₂ ≠ 0 := nonZeroDivisors.ne_zero hs₂
  have hbA₁ : ιF bA₁ = Polynomial.C (algebraMap A_ring F_field s₁) * b₁ := by
    change Polynomial.map (algebraMap A_ring F_field) bA₁ = _; rw [hspec₁, Algebra.smul_def]; rfl
  have hbA₂ : ιF bA₂ = Polynomial.C (algebraMap A_ring F_field s₂) * b₂ := by
    change Polynomial.map (algebraMap A_ring F_field) bA₂ = _; rw [hspec₂, Algebra.smul_def]; rfl
  let S : A_ring := s₁ * s₂
  have hS_ne : S ≠ 0 := mul_ne_zero hs₁_ne hs₂_ne
  let aA₁ : Polynomial A_ring := Polynomial.C s₂ * bA₁
  let aA₂ : Polynomial A_ring := Polynomial.C s₁ * bA₂
  have hsum_F : ιF (aA₁ * ψ P₁ + aA₂ * ψ P₂) = ιF (Polynomial.C S) := by
    rw [map_add, map_mul, map_mul, map_mul, map_mul, hbA₁, hbA₂]
    have hC1 : ιF (Polynomial.C s₂) = Polynomial.C (algebraMap A_ring F_field s₂) :=
      Polynomial.map_C (algebraMap A_ring F_field)
    have hC2 : ιF (Polynomial.C s₁) = Polynomial.C (algebraMap A_ring F_field s₁) :=
      Polynomial.map_C (algebraMap A_ring F_field)
    have hCS : ιF (Polynomial.C S) = Polynomial.C (algebraMap A_ring F_field s₁) *
        Polynomial.C (algebraMap A_ring F_field s₂) := by
      change Polynomial.map _ (Polynomial.C (s₁ * s₂)) = _
      rw [Polynomial.map_C, map_mul, Polynomial.C_mul]
    rw [hC1, hC2, hCS]
    calc Polynomial.C (algebraMap A_ring F_field s₂) *
            (Polynomial.C (algebraMap A_ring F_field s₁) * b₁) * ιF (ψ P₁) +
          Polynomial.C (algebraMap A_ring F_field s₁) *
            (Polynomial.C (algebraMap A_ring F_field s₂) * b₂) * ιF (ψ P₂)
        = Polynomial.C (algebraMap A_ring F_field s₁) *
            Polynomial.C (algebraMap A_ring F_field s₂) * (b₁ * ιF (ψ P₁) + b₂ * ιF (ψ P₂)) := by ring
      _ = Polynomial.C (algebraMap A_ring F_field s₁) *
            Polynomial.C (algebraMap A_ring F_field s₂) * 1 := by rw [hb]
      _ = _ := mul_one _
  have hsum_A : aA₁ * ψ P₁ + aA₂ * ψ P₂ = Polynomial.C S := hιF_inj hsum_F
  refine ⟨ψ.symm aA₁, ψ.symm aA₂, ψ.symm (Polynomial.C S), ?_, ?_, ?_⟩
  · intro h0
    exact hS_ne (Polynomial.C_eq_zero.mp (ψ.symm.injective (h0.trans (map_zero ψ.symm).symm)))
  · have hrename : ψ.symm (Polynomial.C S) = MvPolynomial.rename Subtype.val S := by
      apply ψ.injective
      rw [ψ.apply_symm_apply]
      symm
      change MvPolynomial.optionEquivLeft K _ (MvPolynomial.rename e (MvPolynomial.rename Subtype.val S)) =
        Polynomial.C S
      rw [MvPolynomial.rename_rename]
      have hcomp : e ∘ Subtype.val = Option.some := by funext j; simp [e, j.2]
      rw [hcomp]
      induction S using MvPolynomial.induction_on with
      | C c => simp
      | add p q ihp ihq => simp [ihp, ihq]
      | mul_X p j ih => simp [ih]
    rw [hrename, MvPolynomial.degreeOf_eq_sup]
    apply Nat.eq_zero_of_le_zero
    refine Finset.sup_le fun m hm => ?_
    rw [MvPolynomial.mem_support_iff] at hm
    by_contra hml
    have hml' : m l ≠ 0 := by omega
    have hcoeff0 : (MvPolynomial.rename Subtype.val S).coeff m = 0 := by
      rw [MvPolynomial.coeff_rename_eq_zero]
      intro d hd
      have h1 := congrArg (fun f : σ →₀ ℕ => f l) hd
      have hnot : l ∉ Set.range (Subtype.val : {j : σ // j ≠ l} → σ) := by
        rintro ⟨⟨j, hj⟩, h⟩; exact hj h
      exact absurd (h1.symm.trans (Finsupp.mapDomain_of_notMem_range d l hnot)) hml'
    exact hm hcoeff0
  · calc ψ.symm aA₁ * P₁ + ψ.symm aA₂ * P₂
        = ψ.symm (aA₁ * ψ P₁) + ψ.symm (aA₂ * ψ P₂) := by
          congr 1
          · symm; rw [map_mul, ψ.symm_apply_apply]
          · symm; rw [map_mul, ψ.symm_apply_apply]
      _ = ψ.symm (aA₁ * ψ P₁ + aA₂ * ψ P₂) := (map_add ψ.symm _ _).symm
      _ = ψ.symm (Polynomial.C S) := by rw [hsum_A]

/-- If `g ∣ h` in `K[σ]` with `h ≠ 0` and `h.degreeOf l = 0`, then `g.degreeOf l = 0`. -/
private lemma degreeOf_eq_zero_of_dvd_pd {K : Type} [Field K] {σ : Type*} [DecidableEq σ]
    {g h : MvPolynomial σ K} (hdvd : g ∣ h) (hh : h ≠ 0) (l : σ)
    (hl : h.degreeOf l = 0) : g.degreeOf l = 0 := by
  classical
  let e : σ ≃ Option {j : σ // j ≠ l} :=
    { toFun := fun j => if hj : j = l then none else some ⟨j, hj⟩
      invFun := Option.elim' l Subtype.val
      left_inv := fun j => by by_cases hj : j = l <;> simp [hj]
      right_inv := fun o => by
        cases o with
        | none => simp
        | some j => simp [j.2] }
  let ψ : MvPolynomial σ K ≃ₐ[K] Polynomial (MvPolynomial {j : σ // j ≠ l} K) :=
    (MvPolynomial.renameEquiv K e).trans (MvPolynomial.optionEquivLeft K {j : σ // j ≠ l})
  have hψ_rename : ∀ p : MvPolynomial {j : σ // j ≠ l} K,
      ψ (MvPolynomial.rename Subtype.val p) = Polynomial.C p := by
    intro p
    change MvPolynomial.optionEquivLeft K _ (MvPolynomial.rename e (MvPolynomial.rename Subtype.val p)) =
      Polynomial.C p
    rw [MvPolynomial.rename_rename]
    have hcomp : e ∘ Subtype.val = Option.some := by funext j; simp [e, j.2]
    rw [hcomp]
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add a b iha ihb => simp [iha, ihb]
    | mul_X a j ih => simp [ih]
  have hdeg_h : (ψ h).natDegree = 0 := by
    have hC : ∃ h' : MvPolynomial {j : σ // j ≠ l} K, MvPolynomial.rename Subtype.val h' = h := by
      refine ⟨∑ s ∈ h.support, MvPolynomial.monomial
        (s.comapDomain Subtype.val Subtype.val_injective.injOn) (h.coeff s), ?_⟩
      simp only [map_sum, MvPolynomial.rename_monomial]
      conv_rhs => rw [h.as_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      congr 2
      ext j
      by_cases hj : j = l
      · subst hj
        have hml : s j = 0 := by
          have := MvPolynomial.monomial_le_degreeOf j hs
          omega
        rw [hml]
        apply Finsupp.mapDomain_of_notMem_range
        rintro ⟨⟨i, hi⟩, h⟩; exact hi h
      · have h1 := Finsupp.mapDomain_apply' Set.univ
          (s.comapDomain Subtype.val Subtype.val_injective.injOn)
          (Set.subset_univ _) Subtype.val_injective.injOn
          (Set.mem_univ (⟨j, hj⟩ : {i // i ≠ l}))
        simpa [Finsupp.comapDomain_apply] using h1
    rcases hC with ⟨h', hh'⟩
    rw [← hh', hψ_rename, Polynomial.natDegree_C]
  rcases hdvd with ⟨q, rfl⟩
  have hg_ne : ψ g ≠ 0 := fun h0 => hh (by
    have : g = 0 := ψ.injective (by simpa using h0)
    rw [this, zero_mul])
  have hq_ne : ψ q ≠ 0 := fun h0 => hh (by
    have : q = 0 := ψ.injective (by simpa using h0)
    rw [this, mul_zero])
  have hdeg_g : (ψ g).natDegree = 0 := by
    rw [map_mul, Polynomial.natDegree_mul hg_ne hq_ne] at hdeg_h
    omega
  have hg_C : ψ g = Polynomial.C ((ψ g).coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg_g
  have hg_ren : g = MvPolynomial.rename Subtype.val ((ψ g).coeff 0) := by
    apply ψ.injective
    exact hg_C.trans (hψ_rename _).symm
  rw [hg_ren, MvPolynomial.degreeOf_eq_sup]
  apply Nat.eq_zero_of_le_zero
  refine Finset.sup_le fun m hm => ?_
  rw [MvPolynomial.mem_support_iff] at hm
  by_contra hml
  have hml' : m l ≠ 0 := by omega
  have hcoeff0 : (MvPolynomial.rename Subtype.val ((ψ g).coeff 0)).coeff m = 0 := by
    rw [MvPolynomial.coeff_rename_eq_zero]
    intro d hd
    have h1 := congrArg (fun f : σ →₀ ℕ => f l) hd
    have hnot : l ∉ Set.range (Subtype.val : {j : σ // j ≠ l} → σ) := by
      rintro ⟨⟨j, hj⟩, h⟩; exact hj h
    exact absurd (h1.symm.trans (Finsupp.mapDomain_of_notMem_range d l hnot)) hml'
  exact hm hcoeff0

private lemma gradedQuotMap_isQuotForm {K : Type} [Field K] {N e m r : ℕ}
    {U : GradedSubspace K N e} {W : QuotGradedSubspace U} (b : BasisLift W m)
    (α : Fin m → K) {F : U.quotRing} (hF : IsQuotForm U r F) :
    IsQuotForm (gradedQuotSpace U b α) r (gradedQuotMap U b α F) := by
  rcases hF with ⟨P, hP, rfl⟩
  exact ⟨MvPolynomial.rename Fin.castSucc P, hP.rename_isHomogeneous, rfl⟩

private lemma gradedQuotVar_isQuotForm {K : Type} [Field K] {N e m : ℕ}
    (U : GradedSubspace K N e) {W : QuotGradedSubspace U} (b : BasisLift W m)
    (α : Fin m → K) :
    IsQuotForm (gradedQuotSpace U b α) 1 (gradedQuotVar U b α) :=
  ⟨MvPolynomial.X (Fin.last N), MvPolynomial.isHomogeneous_X K (Fin.last N), rfl⟩

private lemma gradedQuotMap_basis_eq {K : Type} [Field K] {N e m : ℕ}
    (U : GradedSubspace K N e) {W : QuotGradedSubspace U} (b : BasisLift W m)
    (α : Fin m → K) (j : Fin m) :
    gradedQuotMap U b α (U.quotMap (b.poly j)) =
      algebraMap K (gradedQuotSpace U b α).quotRing (α j) *
        (gradedQuotVar U b α) ^ ((b.deg j).val + 1) := by
  have hmem : MvPolynomial.rename Fin.castSucc (b.poly j) -
      MvPolynomial.C (α j) * (MvPolynomial.X (Fin.last N) : MvPolynomial (Fin (N + 1)) K) ^ ((b.deg j).val + 1) ∈
      (gradedQuotSpace U b α).ideal := by
    refine Ideal.subset_span (Submodule.mem_iSup_of_mem (b.deg j) ?_)
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl, rfl⟩)
  have h0 : (gradedQuotSpace U b α).quotMap
      (MvPolynomial.rename Fin.castSucc (b.poly j) -
        MvPolynomial.C (α j) * (MvPolynomial.X (Fin.last N) : MvPolynomial (Fin (N + 1)) K) ^ ((b.deg j).val + 1)) = 0 := by
    rw [GradedSubspace.quotMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact hmem
  rw [map_sub, map_mul, map_pow] at h0
  have hsub := sub_eq_zero.mp h0
  change (gradedQuotSpace U b α).quotMap (MvPolynomial.rename Fin.castSucc (b.poly j)) = _
  rw [hsub]
  simp [gradedQuotVar, GradedSubspace.quotMap]

private lemma gradedQuotMap_mem_adjoin_y {K : Type} [Field K] {N e m : ℕ}
    (U : GradedSubspace K N e) {W : QuotGradedSubspace U} (b : BasisLift W m)
    (α : Fin m → K) {x : U.quotRing} (hx : x ∈ W.subalgebra) :
    gradedQuotMap U b α x ∈ Algebra.adjoin K ({gradedQuotVar U b α} : Set _) := by
  refine Algebra.adjoin_induction
    (p := fun z _ => gradedQuotMap U b α z ∈ Algebra.adjoin K ({gradedQuotVar U b α} : Set _))
    ?_ (fun c => by rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c)
    (fun a c _ _ ha hc => by rw [map_add]; exact Subalgebra.add_mem _ ha hc)
    (fun a c _ _ ha hc => by rw [map_mul]; exact Subalgebra.mul_mem _ ha hc) hx
  intro v hv
  rw [← b.span_eq] at hv
  refine Submodule.span_induction
    (p := fun z _ => gradedQuotMap U b α z ∈ Algebra.adjoin K ({gradedQuotVar U b α} : Set _))
    ?_ (by rw [map_zero]; exact Subalgebra.zero_mem _)
    (fun a c _ _ ha hc => by rw [map_add]; exact Subalgebra.add_mem _ ha hc)
    (fun c a _ ha => by rw [map_smul]; exact Subalgebra.smul_mem _ ha c) hv
  rintro _ ⟨j, rfl⟩
  rw [gradedQuotMap_basis_eq]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) _)

private lemma mem_adjoin_y_eq_pow {K : Type} [Field K] {N e m r : ℕ}
    (U : GradedSubspace K N e) {W : QuotGradedSubspace U} (b : BasisLift W m)
    (α : Fin m → K) {z : (gradedQuotSpace U b α).quotRing}
    (hz_hom : IsQuotForm (gradedQuotSpace U b α) r z)
    (hz_mem : z ∈ Algebra.adjoin K ({gradedQuotVar U b α} : Set _)) :
    ∃ c : K, z = algebraMap K (gradedQuotSpace U b α).quotRing c * (gradedQuotVar U b α) ^ r := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz_mem
  rcases hz_mem with ⟨p, hp_raw⟩
  have hp : Polynomial.aeval (gradedQuotVar U b α) p = z := hp_raw
  refine ⟨p.coeff r, ?_⟩
  have hcomp_z : quotHomogComp (gradedQuotSpace U b α) r z = z :=
    (isQuotForm_iff_quotHomogComp _ r z).mp hz_hom
  rw [← hcomp_z, ← hp]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p, map_sum, map_sum]
  have hterm : ∀ k : ℕ,
      quotHomogComp (gradedQuotSpace U b α) r
        (Polynomial.aeval (gradedQuotVar U b α) (Polynomial.C (p.coeff k) * Polynomial.X ^ k)) =
      if k = r then algebraMap K _ (p.coeff k) * (gradedQuotVar U b α) ^ k else 0 := by
    intro k
    have hpow : IsQuotForm (gradedQuotSpace U b α) k
        (algebraMap K _ (p.coeff k) * (gradedQuotVar U b α) ^ k) := by
      refine ⟨MvPolynomial.C (p.coeff k) * (MvPolynomial.X (Fin.last N)) ^ k, ?_, ?_⟩
      · simpa using (MvPolynomial.isHomogeneous_C (Fin (N + 1)) (p.coeff k)).mul
          ((MvPolynomial.isHomogeneous_X K (Fin.last N)).pow k)
      · rw [map_mul, map_pow]
        have hC : (gradedQuotSpace U b α).quotMap (MvPolynomial.C (p.coeff k)) =
            algebraMap K _ (p.coeff k) := AlgHom.commutes _ (p.coeff k)
        rw [hC]; rfl
    have hval : Polynomial.aeval (gradedQuotVar U b α) (Polynomial.C (p.coeff k) * Polynomial.X ^ k) =
        algebraMap K _ (p.coeff k) * (gradedQuotVar U b α) ^ k := by
      simp
    rw [hval]
    split_ifs with hkr
    · subst hkr
      exact (isQuotForm_iff_quotHomogComp _ k _).mp hpow
    · rcases hpow with ⟨P, hP, hPeq⟩
      rw [← hPeq, quotHomogComp_quotMap, MvPolynomial.homogeneousComponent_of_mem hP]
      simp [Ne.symm hkr]
  simp_rw [hterm]
  by_cases hr : r ∈ Finset.range (p.natDegree + 1)
  · rw [Finset.sum_eq_single r]
    · simp
    · intro k _ hne; simp [hne]
    · intro h; exact absurd hr h
  · rw [Finset.mem_range, not_lt] at hr
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hne : k ≠ r := by omega
    simp only [hne, ↓reduceIte]

private lemma gradedQuotMap_mem_subalgebra_eq_pow {K : Type} [Field K] {N e m r : ℕ}
    (U : GradedSubspace K N e) {W : QuotGradedSubspace U} (b : BasisLift W m)
    (α : Fin m → K) {F : U.quotRing} (hF_mem : F ∈ W.subalgebra) (hF_hom : IsQuotForm U r F) :
    ∃ c : K, gradedQuotMap U b α F =
      algebraMap K (gradedQuotSpace U b α).quotRing c * (gradedQuotVar U b α) ^ r :=
  mem_adjoin_y_eq_pow U b α (gradedQuotMap_isQuotForm b α hF_hom)
    (gradedQuotMap_mem_adjoin_y U b α hF_mem)

private lemma associated_gradedQuotVar_of_dvd_pow {K : Type} [Field K] {N e m r : ℕ}
    (U : GradedSubspace K N e) {W : QuotGradedSubspace U} (b : BasisLift W m)
    (α : Fin m → K) [IsDomain (gradedQuotSpace U b α).quotRing]
    [UniqueFactorizationMonoid (gradedQuotSpace U b α).quotRing]
    (hy_prime : Prime (gradedQuotVar U b α))
    {c : K} (hc : c ≠ 0) {q : (gradedQuotSpace U b α).quotRing}
    (hq_irr : Irreducible q)
    (hdvd : q ∣ algebraMap K (gradedQuotSpace U b α).quotRing c * (gradedQuotVar U b α) ^ r) :
    Associated q (gradedQuotVar U b α) := by
  have hu : IsUnit (algebraMap K (gradedQuotSpace U b α).quotRing c) :=
    (isUnit_quotRing_iff (gradedQuotSpace U b α) _).mpr ⟨c, hc, rfl⟩
  have hdvd_pow : q ∣ (gradedQuotVar U b α) ^ r := by
    rcases hu with ⟨u, hu_eq⟩
    rw [← hu_eq] at hdvd
    exact (Units.dvd_mul_left.mp hdvd)
  have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  have hq_dvd_y : q ∣ gradedQuotVar U b α := hq_prime.dvd_of_dvd_pow hdvd_pow
  exact ((hy_prime.irreducible.dvd_iff.mp hq_dvd_y).resolve_left hq_irr.not_isUnit).symm

private lemma gradedQuotVar_dvd_of_mem_ideal {K : Type} [Field K] {N e m : ℕ}
    (U : GradedSubspace K N e) {W : QuotGradedSubspace U} (b : BasisLift W m)
    (α : Fin m → K) {F : U.quotRing} (hF : F ∈ W.ideal) :
    gradedQuotVar U b α ∣ gradedQuotMap U b α F := by
  rw [QuotGradedSubspace.ideal] at hF
  refine Submodule.span_induction
    (p := fun z _ => gradedQuotVar U b α ∣ gradedQuotMap U b α z)
    ?_ (by rw [map_zero]; exact dvd_zero _)
    (fun a c _ _ ha hc => by rw [map_add]; exact dvd_add ha hc)
    (fun a c _ hc => by rw [smul_eq_mul, map_mul]; exact dvd_mul_of_dvd_right hc _) hF
  intro v hv
  rw [← b.span_eq] at hv
  refine Submodule.span_induction
    (p := fun z _ => gradedQuotVar U b α ∣ gradedQuotMap U b α z)
    ?_ (by rw [map_zero]; exact dvd_zero _)
    (fun a c _ _ ha hc => by rw [map_add]; exact dvd_add ha hc)
    (fun c a _ ha => by
      rw [map_smul]
      rcases ha with ⟨r, hr⟩
      exact ⟨c • r, by rw [hr, mul_smul_comm]⟩) hv
  rintro _ ⟨j, rfl⟩
  rw [gradedQuotMap_basis_eq]
  exact dvd_mul_of_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero _)) _

private lemma quotHomogComp_dvd_of_homog_pd {K : Type} [Field K] {N e dp : ℕ}
    (U : GradedSubspace K N e) {p x : U.quotRing} (hp : IsQuotForm U dp p)
    (hdvd : p ∣ x) (k : ℕ) : p ∣ quotHomogComp U k x := by
  rcases hp with ⟨P, hP, rfl⟩
  rcases hdvd with ⟨r, rfl⟩
  rcases Ideal.Quotient.mk_surjective r with ⟨R, rfl⟩
  change U.quotMap P ∣ quotHomogComp U k (U.quotMap (P * R))
  rw [quotHomogComp_quotMap]
  by_cases hk : dp ≤ k
  · have hcomp : MvPolynomial.homogeneousComponent k (P * R) =
        P * MvPolynomial.homogeneousComponent (k - dp) R := by
      have hR : R = ∑ j ∈ Finset.range (R.totalDegree + 1), MvPolynomial.homogeneousComponent j R :=
        (MvPolynomial.sum_homogeneousComponent R).symm
      conv_lhs => rw [hR, Finset.mul_sum, map_sum]
      have hterm : ∀ j, MvPolynomial.homogeneousComponent k (P * MvPolynomial.homogeneousComponent j R) =
          if k = dp + j then P * MvPolynomial.homogeneousComponent j R else 0 := fun j =>
        MvPolynomial.homogeneousComponent_of_mem (hP.mul (MvPolynomial.homogeneousComponent_isHomogeneous j R))
      simp_rw [hterm]
      by_cases hj : k - dp ∈ Finset.range (R.totalDegree + 1)
      · rw [Finset.sum_eq_single (k - dp)]
        · simp [Nat.add_sub_of_le hk]
        · intro j _ hne; simp [show k ≠ dp + j by omega]
        · intro h; exact absurd hj h
      · rw [Finset.mem_range, not_lt] at hj
        rw [MvPolynomial.homogeneousComponent_eq_zero (k - dp) R (by omega), mul_zero]
        refine Finset.sum_eq_zero fun j hjm => ?_
        rw [Finset.mem_range] at hjm
        simp [show k ≠ dp + j by omega]
    rw [hcomp, map_mul]
    exact dvd_mul_right _ _
  · have hcomp0 : MvPolynomial.homogeneousComponent k (P * R) = 0 := by
      have hR : R = ∑ j ∈ Finset.range (R.totalDegree + 1), MvPolynomial.homogeneousComponent j R :=
        (MvPolynomial.sum_homogeneousComponent R).symm
      rw [hR, Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [MvPolynomial.homogeneousComponent_of_mem (hP.mul (MvPolynomial.homogeneousComponent_isHomogeneous j R)),
        if_neg (by omega)]
    rw [hcomp0, map_zero]
    exact dvd_zero _

private lemma disjoint_toSubmodule_of_disjoint {K : Type} [Field K] {N e : ℕ}
    {U : GradedSubspace K N e} {V X : QuotGradedSubspace U}
    (hDisj : V.Disjoint X) : V.toSubmodule ⊓ X.toSubmodule = ⊥ := by
  rw [eq_bot_iff]
  intro x ⟨hxV, hxX⟩
  have hcomp_mem : ∀ (Y : QuotGradedSubspace U) (y : U.quotRing), y ∈ Y.toSubmodule →
      ∀ i : Fin e, quotHomogComp U (i.val + 1) y ∈ Y.piece i := by
    intro Y y hy
    rw [QuotGradedSubspace.toSubmodule] at hy
    refine Submodule.iSup_induction (motive := fun z => ∀ i : Fin e, quotHomogComp U (i.val + 1) z ∈ Y.piece i)
      (p := Y.piece) hy ?_ (fun i => by simp)
      (fun a c ha hc i => by rw [map_add]; exact (Y.piece i).add_mem (ha i) (hc i))
    intro j z hz i
    rcases Y.isQuotForm j z hz with ⟨P, hP, rfl⟩
    rw [quotHomogComp_quotMap, MvPolynomial.homogeneousComponent_of_mem hP]
    split_ifs with hij
    · have hj : j = i := Fin.ext (by omega)
      subst hj; exact hz
    · rw [map_zero]; exact (Y.piece i).zero_mem
  have hsum : ∀ (Y : QuotGradedSubspace U) (y : U.quotRing), y ∈ Y.toSubmodule →
      y = ∑ i : Fin e, quotHomogComp U (i.val + 1) y := by
    intro Y y hy
    rw [QuotGradedSubspace.toSubmodule] at hy
    refine Submodule.iSup_induction (motive := fun z => z = ∑ i : Fin e, quotHomogComp U (i.val + 1) z)
      (p := Y.piece) hy ?_ (by simp)
      (fun a c ha hc => by simp_rw [map_add, Finset.sum_add_distrib, ← ha, ← hc])
    intro j z hz
    rw [Finset.sum_eq_single j]
    · exact ((isQuotForm_iff_quotHomogComp U (j.val + 1) z).mp (Y.isQuotForm j z hz)).symm
    · intro i _ hij
      rcases Y.isQuotForm j z hz with ⟨P, hP, rfl⟩
      rw [quotHomogComp_quotMap, MvPolynomial.homogeneousComponent_of_mem hP,
        if_neg (fun h => hij (Fin.ext (by omega)).symm), map_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [Submodule.mem_bot, hsum V x hxV]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hmem : quotHomogComp U (i.val + 1) x ∈ V.piece i ⊓ X.piece i :=
    ⟨hcomp_mem V x hxV i, hcomp_mem X x hxX i⟩
  rw [hDisj i, Submodule.mem_bot] at hmem
  exact hmem

/-- **Coprimality Away From `y` (`(I4)`)**: For non-associate irreducibles `F₁, F₂` of degrees `≤ d`
over a sufficiently strong `W`, their images under `gradedQuotMap U b α` have no common irreducible
factor other than associates of `y = gradedQuotVar U b α` for Zariski-general `α`. -/
private lemma forGeneral_coprime_away_from_y {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e d m : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d) (hde : d ≤ e)
    (hOS24 : OS24Theorem)
    {B : StrengthFn e} (hB : IsAHSufficient e B)
    {U : GradedSubspace K N e} {W : QuotGradedSubspace U} (b : BasisLift W m)
    (hW : W.IsLiftedStrong (regH (strengthTrans B (degBasisVec e 1)) (vecLeDeg e d 2)))
    {F₁ F₂ : U.quotRing} {d₁ d₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₁d : d₁ ≤ d) (hF₁_hom : IsQuotForm U d₁ F₁)
    (hd₂ : 1 ≤ d₂) (hd₂d : d₂ ≤ d) (hF₂_hom : IsQuotForm U d₂ F₂)
    (hF₁_irr : Irreducible F₁) (hF₂_irr : Irreducible F₂)
    (hna : ¬ Associated F₁ F₂) :
    ForGeneral K m fun α =>
      ∀ q, Irreducible q →
        q ∣ gradedQuotMap U b α F₁ → q ∣ gradedQuotMap U b α F₂ →
        Associated q (gradedQuotVar U b α) := by
  classical
  have he : 1 ≤ e := le_trans hd hde
  let B₁ : StrengthFn e := strengthTrans B (degBasisVec e 1)
  have hB₁_asc : IsAscending B₁ := isAscending_strengthTrans hB.1 (degBasisVec e 1)
  have hBB₁ : strengthLe B B₁ := fun δ i => hB.1 δ (vecAdd δ (degBasisVec e 1)) (vecLe_add_left _ _) i
  have hReg := regPair_spec hB₁_asc (vecLeDeg e d 2)
  have hW_B₁ : W.IsLiftedStrong B₁ := quotGradedSubspace_isLiftedStrong_mono hReg.2.2.2.1 hW
  have hW_B : W.IsLiftedStrong B := quotGradedSubspace_isLiftedStrong_mono hBB₁ hW_B₁
  have hU_strong : U.IsStrong B := isStrong_of_isLiftedStrong_pd hB.1 hW_B
  have : IsDomain U.quotRing := (hB.2 K N hN U hU_strong).2.1
  have : UniqueFactorizationMonoid U.quotRing := (hB.2 K N hN U hU_strong).2.2.1
  rcases hOS24.2 with ⟨_, _, _, _, _, hOS3a, _, _⟩
  have hα_props : ∀ α : Fin m → K,
      (gradedQuotSpace U b α).IsStrong B ∧ Prime (gradedQuotVar U b α) := fun α =>
    let h := hOS3a K N e m hN he B hB U W b hW_B α
    ⟨h.1, h.2.2.1⟩
  -- Case 1: `F₁ ∈ W.subalgebra` or `F₂ ∈ W.subalgebra`.
  by_cases h1W : F₁ ∈ W.subalgebra
  · rcases forGeneral_gradedQuotMap_ne_zero_pd hN he hB b hW_B hF₁_irr.ne_zero with ⟨g, hg, hα⟩
    refine ⟨g, hg, fun α hαg q hq_irr hq1 _ => ?_⟩
    have : IsDomain (gradedQuotSpace U b α).quotRing := (hB.2 K (N + 1) (by omega) _ (hα_props α).1).2.1
    have : UniqueFactorizationMonoid (gradedQuotSpace U b α).quotRing :=
      (hB.2 K (N + 1) (by omega) _ (hα_props α).1).2.2.1
    rcases gradedQuotMap_mem_subalgebra_eq_pow U b α h1W hF₁_hom with ⟨c, hc⟩
    have hc_ne : c ≠ 0 := by
      intro hc0; subst hc0; simp only [map_zero, zero_mul] at hc; exact hα α hαg hc
    rw [hc] at hq1
    exact associated_gradedQuotVar_of_dvd_pow U b α (hα_props α).2 hc_ne hq_irr hq1
  by_cases h2W : F₂ ∈ W.subalgebra
  · rcases forGeneral_gradedQuotMap_ne_zero_pd hN he hB b hW_B hF₂_irr.ne_zero with ⟨g, hg, hα⟩
    refine ⟨g, hg, fun α hαg q hq_irr _ hq2 => ?_⟩
    have : IsDomain (gradedQuotSpace U b α).quotRing := (hB.2 K (N + 1) (by omega) _ (hα_props α).1).2.1
    have : UniqueFactorizationMonoid (gradedQuotSpace U b α).quotRing :=
      (hB.2 K (N + 1) (by omega) _ (hα_props α).1).2.2.1
    rcases gradedQuotMap_mem_subalgebra_eq_pow U b α h2W hF₂_hom with ⟨c, hc⟩
    have hc_ne : c ≠ 0 := by
      intro hc0; subst hc0; simp only [map_zero, zero_mul] at hc; exact hα α hαg hc
    rw [hc] at hq2
    exact associated_gradedQuotVar_of_dvd_pow U b α (hα_props α).2 hc_ne hq_irr hq2
  -- Case 2: Build a `B₁`-hull `V' = W ⊔ X'` containing `F₁, F₂`.
  let X : QuotGradedSubspace U :=
    { piece := fun i =>
        (if i.val + 1 = d₁ then Submodule.span K ({F₁} : Set U.quotRing) else ⊥) ⊔
        (if i.val + 1 = d₂ then Submodule.span K ({F₂} : Set U.quotRing) else ⊥)
      isQuotForm := fun i r hr => by
        rw [Submodule.mem_sup] at hr
        rcases hr with ⟨r₁, hr₁, r₂, hr₂, rfl⟩
        have h1 : IsQuotForm U (i.val + 1) r₁ := by
          split_ifs at hr₁ with hi
          · rw [hi]; rw [Submodule.mem_span_singleton] at hr₁
            rcases hr₁ with ⟨c, rfl⟩; exact isQuotForm_smul c hF₁_hom
          · rw [Submodule.mem_bot] at hr₁; subst hr₁; exact isQuotForm_zero U _
        have h2 : IsQuotForm U (i.val + 1) r₂ := by
          split_ifs at hr₂ with hi
          · rw [hi]; rw [Submodule.mem_span_singleton] at hr₂
            rcases hr₂ with ⟨c, rfl⟩; exact isQuotForm_smul c hF₂_hom
          · rw [Submodule.mem_bot] at hr₂; subst hr₂; exact isQuotForm_zero U _
        exact isQuotForm_add h1 h2 }
  have hX_dim : vecLe X.dimSeq (vecLeDeg e d 2) := by
    intro i
    change Module.finrank K (X.piece i) ≤ if i.val + 1 ≤ d then 2 else 0
    split_ifs with hid
    · have hle_span : X.piece i ≤ Submodule.span K ({F₁, F₂} : Set U.quotRing) := by
        refine sup_le ?_ ?_
        · split_ifs
          · exact Submodule.span_mono (by simp)
          · exact bot_le
        · split_ifs
          · exact Submodule.span_mono (by simp)
          · exact bot_le
      have : FiniteDimensional K (Submodule.span K ({F₁, F₂} : Set U.quotRing)) :=
        FiniteDimensional.span_of_finite K (Set.toFinite _)
      exact le_trans (Submodule.finrank_mono hle_span)
        (le_trans (finrank_span_le_card ({F₁, F₂} : Set U.quotRing))
          (by simpa using Finset.card_insert_le F₁ {F₂}))
    · have hbot : X.piece i = ⊥ := by
        dsimp [X]
        have h1 : i.val + 1 ≠ d₁ := by omega
        have h2 : i.val + 1 ≠ d₂ := by omega
        simp [h1, h2]
      rw [hbot, finrank_bot]
  rcases hReg.2.2.2.2 K N hN U W X hW hX_dim with ⟨X', hDisj, hV'_strong, hSub_alg, _, _, _⟩
  let V' : QuotGradedSubspace U := W.sup X'
  have hW_le_V' : W.Le V' := fun i => le_sup_left
  have hF₁_V' : F₁ ∈ V'.subalgebra := by
    refine hSub_alg (Algebra.subset_adjoin (Submodule.mem_iSup_of_mem ⟨d₁ - 1, by omega⟩ ?_))
    exact Submodule.mem_sup_right (Submodule.mem_sup_left (by
      have h1 : (⟨d₁ - 1, by omega⟩ : Fin e).val + 1 = d₁ := by dsimp; omega
      simp [h1, Submodule.mem_span_singleton_self]))
  have hF₂_V' : F₂ ∈ V'.subalgebra := by
    refine hSub_alg (Algebra.subset_adjoin (Submodule.mem_iSup_of_mem ⟨d₂ - 1, by omega⟩ ?_))
    exact Submodule.mem_sup_right (Submodule.mem_sup_right (by
      have h2 : (⟨d₂ - 1, by omega⟩ : Fin e).val + 1 = d₂ := by dsimp; omega
      simp [h2, Submodule.mem_span_singleton_self]))
  rcases exists_basisLift U X' with ⟨r, bX, _⟩
  let v : Fin r → U.quotRing := fun j => U.quotMap (bX.poly j)
  let degv : Fin r → Fin e := bX.deg
  have hv_mem : ∀ j, v j ∈ V'.piece (degv j) := fun j => Submodule.mem_sup_right (bX.mem_piece j)
  have hv_li : LinearIndependent K (Sum.elim (fun i => U.quotMap (b.poly i)) v) := by
    have hdisj_sub : Submodule.span K (Set.range (fun i => U.quotMap (b.poly i))) ⊓
        Submodule.span K (Set.range v) = ⊥ := by
      rw [b.span_eq, bX.span_eq]
      exact disjoint_toSubmodule_of_disjoint hDisj
    exact LinearIndependent.sum_type b.linIndep bX.linIndep (disjoint_iff.mpr hdisj_sub)
  have hv_span : Submodule.span K (Set.range (Sum.elim (fun i => U.quotMap (b.poly i)) v)) = V'.toSubmodule := by
    rw [Set.Sum.elim_range, Submodule.span_union, b.span_eq, bX.span_eq]
    simp only [V', QuotGradedSubspace.toSubmodule, QuotGradedSubspace.sup, iSup_sup_eq]
  -- Build a `BasisLift V' (m + r)` to invoke `prime_extension_and_factorial_closure`.
  let eqvMR : Fin m ⊕ Fin r ≃ Fin (m + r) := finSumFinEquiv
  let bV' : BasisLift V' (m + r) :=
    { poly := Sum.elim b.poly bX.poly ∘ eqvMR.symm
      deg := Sum.elim b.deg bX.deg ∘ eqvMR.symm
      isHomogeneous := fun t => by
        cases h : eqvMR.symm t with
        | inl i => simpa [h] using b.isHomogeneous i
        | inr j => simpa [h] using bX.isHomogeneous j
      mem_piece := fun t => by
        cases h : eqvMR.symm t with
        | inl i => simpa [h] using hW_le_V' (b.deg i) (b.mem_piece i)
        | inr j => simpa [h] using hv_mem j
      linIndep := by
        have hfun : (fun t => U.quotMap ((Sum.elim b.poly bX.poly ∘ eqvMR.symm) t)) =
            Sum.elim (fun i => U.quotMap (b.poly i)) v ∘ eqvMR.symm := by
          ext t; cases h : eqvMR.symm t <;> simp [h, v]
        rw [hfun]
        exact hv_li.comp _ eqvMR.symm.injective
      span_eq := by
        have hfun : (fun t => U.quotMap ((Sum.elim b.poly bX.poly ∘ eqvMR.symm) t)) =
            Sum.elim (fun i => U.quotMap (b.poly i)) v ∘ eqvMR.symm := by
          ext t; cases h : eqvMR.symm t <;> simp [h, v]
        rw [hfun, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
        exact hv_span }
  have hV'_B : V'.IsLiftedStrong B := quotGradedSubspace_isLiftedStrong_mono hBB₁ hV'_strong
  have hAlgInd_V' : AlgebraicIndependent K (Sum.elim (fun i => U.quotMap (b.poly i)) v) := by
    have h1 := (prime_extension_and_factorial_closure hN he hB bV' hV'_B).1
    have hfun : Sum.elim (fun i => U.quotMap (b.poly i)) v =
        (fun t => U.quotMap (bV'.poly t)) ∘ eqvMR := by
      ext s; cases s <;> simp [bV', v]
    rw [hfun]
    exact h1.comp eqvMR eqvMR.injective
  have haeval_inj : Function.Injective
      (MvPolynomial.aeval (R := K) (Sum.elim (fun i => U.quotMap (b.poly i)) v)) :=
    algebraicIndependent_iff_injective_aeval.mp hAlgInd_V'
  have hV'_range : V'.subalgebra =
      (MvPolynomial.aeval (R := K) (Sum.elim (fun i => U.quotMap (b.poly i)) v)).range := by
    rw [QuotGradedSubspace.subalgebra, ← hv_span, Algebra.adjoin_span, MvPolynomial.aeval_range]
  let evV' := MvPolynomial.aeval (R := K) (Sum.elim (fun i => U.quotMap (b.poly i)) v)
  rcases hV'_range ▸ hF₁_V' with ⟨P₁, hP₁_raw⟩
  rcases hV'_range ▸ hF₂_V' with ⟨P₂, hP₂_raw⟩
  have hP₁ : evV' P₁ = F₁ := hP₁_raw
  have hP₂ : evV' P₂ = F₂ := hP₂_raw
  have hP₁_ne : P₁ ≠ 0 := fun h0 => hF₁_irr.ne_zero (by rw [← hP₁, h0, map_zero])
  have hP₂_ne : P₂ ≠ 0 := fun h0 => hF₂_irr.ne_zero (by rw [← hP₂, h0, map_zero])
  have hP_cop : ∀ g : MvPolynomial (Fin m ⊕ Fin r) K, g ∣ P₁ → g ∣ P₂ → IsUnit g := by
    intro g hg1 hg2
    have h1 : evV' g ∣ F₁ := by rcases hg1 with ⟨q, rfl⟩; exact ⟨evV' q, by rw [← hP₁, map_mul]⟩
    have h2 : evV' g ∣ F₂ := by rcases hg2 with ⟨q, rfl⟩; exact ⟨evV' q, by rw [← hP₂, map_mul]⟩
    have hu : IsUnit (evV' g) := by
      rcases hF₁_irr.dvd_iff.mp h1 with hu | hass1
      · exact hu
      · rcases hF₂_irr.dvd_iff.mp h2 with hu | hass2
        · exact hu
        · exact absurd (hass1.trans hass2.symm) hna
    rcases (isUnit_quotRing_iff U (evV' g)).mp hu with ⟨c, hc0, hc⟩
    have hg_eq : g = MvPolynomial.C c := haeval_inj (by simpa [evV'] using hc.symm)
    rw [hg_eq]
    exact (IsUnit.mk0 c hc0).map MvPolynomial.C
  -- For each `j : Fin r`, get Bézout identity `A_j P₁ + B_j P₂ = D_j` eliminating `Sum.inr j`.
  have hBez : ∀ j : Fin r, ∃ (A_j B_j D_j : MvPolynomial (Fin m ⊕ Fin r) K),
      D_j ≠ 0 ∧ D_j.degreeOf (Sum.inr j) = 0 ∧ A_j * P₁ + B_j * P₂ = D_j :=
    fun j => exists_bezout_elim_var_pair P₁ P₂ hP₁_ne hP₂_ne hP_cop (Sum.inr j)
  choose Aj Bj Dj hDj_ne hDj_deg hDj_eq using hBez
  have hgen_F₁ : ForGeneral K m fun α => gradedQuotMap U b α F₁ ≠ 0 :=
    forGeneral_gradedQuotMap_ne_zero_pd hN he hB b hW_B hF₁_irr.ne_zero
  have hgen_Dj : ForGeneral K m fun α => ∀ j : Fin r, gradedQuotMap U b α (evV' (Dj j)) ≠ 0 := by
    have h1 := forGeneral_finset_all (Finset.univ : Finset (Fin r))
      (fun j α => gradedQuotMap U b α (evV' (Dj j)) ≠ 0) (fun j _ => by
        apply forGeneral_gradedQuotMap_ne_zero_pd hN he hB b hW_B
        intro h0
        exact hDj_ne j (haeval_inj (by simpa [evV'] using h0)))
    rcases h1 with ⟨g, hg, hα⟩
    exact ⟨g, hg, fun α hαg j => hα α hαg j (Finset.mem_univ j)⟩
  rcases forGeneral_and hgen_F₁ hgen_Dj with ⟨g, hg, hα⟩
  refine ⟨g, hg, fun α hαg q hq_irr hq1 hq2 => ?_⟩
  rcases hα α hαg with ⟨hφF₁_ne, hφDj_ne⟩
  have : IsDomain (gradedQuotSpace U b α).quotRing := (hB.2 K (N + 1) (by omega) _ (hα_props α).1).2.1
  have : UniqueFactorizationMonoid (gradedQuotSpace U b α).quotRing :=
    (hB.2 K (N + 1) (by omega) _ (hα_props α).1).2.2.1
  let φ := gradedQuotMap U b α
  let y := gradedQuotVar U b α
  let gens : Option (Fin r) → (gradedQuotSpace U b α).quotRing :=
    Option.elim' y (fun j => φ (v j))
  have hFC := factorial_closure_gradedQuot hN he hB b hW_le_V' v degv hv_mem hv_li hv_span hV'_strong α
  have hgens_ind : AlgebraicIndependent K gens := hFC.1
  have hgens_fc := hFC.2
  let ψ := MvPolynomial.aeval (R := K) gens
  have hψ_inj : Function.Injective ψ := algebraicIndependent_iff_injective_aeval.mp hgens_ind
  -- Substitution `subα : K[Fin m ⊕ Fin r] →ₐ[K] K[Option (Fin r)]` satisfying `ψ (subα P) = φ (evV' P)`.
  let subα : MvPolynomial (Fin m ⊕ Fin r) K →ₐ[K] MvPolynomial (Option (Fin r)) K :=
    MvPolynomial.aeval (Sum.elim
      (fun i => MvPolynomial.C (α i) * (MvPolynomial.X none) ^ ((b.deg i).val + 1))
      (fun j => MvPolynomial.X (some j)))
  have hψ_subα : ∀ P : MvPolynomial (Fin m ⊕ Fin r) K, ψ (subα P) = φ (evV' P) := by
    intro P
    have hcomp : ψ.comp subα = φ.comp evV' := by
      apply MvPolynomial.algHom_ext
      intro s
      cases s with
      | inl i =>
        simp only [AlgHom.comp_apply, subα, evV', ψ, MvPolynomial.aeval_X, Sum.elim_inl,
          map_mul, map_pow, MvPolynomial.aeval_C]
        exact (gradedQuotMap_basis_eq U b α i).symm
      | inr j =>
        simp [subα, evV', ψ, gens]
    exact AlgHom.congr_fun hcomp P
  -- `q` is homogeneous and lies in `Algebra.adjoin K (Set.range gens)`.
  rcases isQuotForm_of_dvd (gradedQuotSpace U b α) (gradedQuotMap_isQuotForm b α hF₁_hom)
      hφF₁_ne hq1 with ⟨dq, _, hq_hom⟩
  have hφF₁_mem : φ F₁ ∈ Algebra.adjoin K (Set.range gens) := by
    rw [← hP₁, ← hψ_subα P₁, ← MvPolynomial.aeval_range]
    exact ⟨subα P₁, rfl⟩
  have hq_mem : q ∈ Algebra.adjoin K (Set.range gens) := by
    rcases hq1 with ⟨cof, hcof⟩
    exact (hgens_fc (φ F₁) q cof hφF₁_mem hφF₁_ne hcof ⟨d₁, gradedQuotMap_isQuotForm b α hF₁_hom⟩).1
  rw [← MvPolynomial.aeval_range] at hq_mem
  rcases hq_mem with ⟨Q_poly, hQ_poly_raw⟩
  have hQ_poly : ψ Q_poly = q := hQ_poly_raw
  -- Weighted degree on `Option (Fin r)` matching `gens`.
  let w : Option (Fin r) → ℕ := Option.elim' 1 (fun j => (degv j).val + 1)
  have hψ_mon_hom : ∀ (e_vec : Option (Fin r) →₀ ℕ) (c : K),
      IsQuotForm (gradedQuotSpace U b α) (Finsupp.weight (R := ℕ) w e_vec)
        (ψ (MvPolynomial.monomial e_vec c)) := by
    intro e_vec c
    rw [MvPolynomial.aeval_monomial]
    have hprod : ∀ S : Finset (Option (Fin r)),
        IsQuotForm (gradedQuotSpace U b α) (∑ s ∈ S, e_vec s * w s)
          (∏ s ∈ S, gens s ^ e_vec s) := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact ⟨1, MvPolynomial.isHomogeneous_one _ _, map_one _⟩
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha]
        have ha_hom : IsQuotForm (gradedQuotSpace U b α) (w a) (gens a) := by
          cases a with
          | none => exact gradedQuotVar_isQuotForm U b α
          | some j => exact gradedQuotMap_isQuotForm b α (V'.isQuotForm (degv j) (v j) (hv_mem j))
        have hpow : ∀ n : ℕ, IsQuotForm (gradedQuotSpace U b α) (n * w a) (gens a ^ n) := by
          intro n
          induction n with
          | zero => exact ⟨1, by simpa using MvPolynomial.isHomogeneous_one (Fin (N + 1)) K, by simp⟩
          | succ n ihn =>
            rw [pow_succ, Nat.succ_mul]
            exact isQuotForm_mul ihn ha_hom
        exact isQuotForm_mul (hpow (e_vec a)) ih
    have hwt : Finsupp.weight (R := ℕ) w e_vec = ∑ s ∈ e_vec.support, e_vec s * w s := by
      simp [Finsupp.weight_apply, Finsupp.sum, mul_comm]
    rw [hwt]
    have hC : IsQuotForm (gradedQuotSpace U b α) 0 (algebraMap K _ c) :=
      ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c, by simp [GradedSubspace.quotMap]⟩
    simpa [Finsupp.prod] using isQuotForm_mul hC (hprod e_vec.support)
  -- For each `j : Fin r`, show `Q_poly.degreeOf (some j) = 0`.
  have hQ_deg0 : ∀ j : Fin r, Q_poly.degreeOf (some j) = 0 := by
    intro j
    have hq_dvd_Dj : q ∣ φ (evV' (Dj j)) := by
      have hlin : φ (evV' (Aj j)) * φ F₁ + φ (evV' (Bj j)) * φ F₂ = φ (evV' (Dj j)) := by
        rw [← hP₁, ← hP₂, ← map_mul φ, ← map_mul φ, ← map_add φ,
          ← map_mul evV', ← map_mul evV', ← map_add evV', hDj_eq j]
      rw [← hlin]
      exact dvd_add (dvd_mul_of_dvd_right hq1 _) (dvd_mul_of_dvd_right hq2 _)
    -- `subα (Dj j)` has `degreeOf (some j) = 0`.
    have hsub_deg0 : (subα (Dj j)).degreeOf (some j) = 0 := by
      have hDj_ren : ∃ D0 : MvPolynomial {s : Fin m ⊕ Fin r // s ≠ Sum.inr j} K,
          MvPolynomial.rename Subtype.val D0 = Dj j := by
        refine ⟨∑ s ∈ (Dj j).support, MvPolynomial.monomial
          (s.comapDomain Subtype.val Subtype.val_injective.injOn) ((Dj j).coeff s), ?_⟩
        simp only [map_sum, MvPolynomial.rename_monomial]
        conv_rhs => rw [(Dj j).as_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        congr 2
        ext t
        by_cases ht : t = Sum.inr j
        · subst ht
          have h0 : s (Sum.inr j) = 0 := by
            have := MvPolynomial.monomial_le_degreeOf (Sum.inr j) hs
            have := hDj_deg j
            omega
          rw [h0]
          apply Finsupp.mapDomain_of_notMem_range
          rintro ⟨⟨u, hu⟩, h⟩; exact hu h
        · have h1 := Finsupp.mapDomain_apply' Set.univ
            (s.comapDomain Subtype.val Subtype.val_injective.injOn)
            (Set.subset_univ _) Subtype.val_injective.injOn
            (Set.mem_univ (⟨t, ht⟩ : {u // u ≠ Sum.inr j}))
          simpa [Finsupp.comapDomain_apply] using h1
      rcases hDj_ren with ⟨D0, hD0⟩
      rw [← hD0]
      let f0 : {s : Fin m ⊕ Fin r // s ≠ Sum.inr j} →
          MvPolynomial {o : Option (Fin r) // o ≠ some j} K := fun ⟨s, hs⟩ =>
        match s with
        | Sum.inl i => MvPolynomial.C (α i) * (MvPolynomial.X ⟨none, by simp⟩) ^ ((b.deg i).val + 1)
        | Sum.inr l => MvPolynomial.X ⟨some l, fun h => hs (congrArg Sum.inr (Option.some.inj h))⟩
      have hfact : subα (MvPolynomial.rename Subtype.val D0) =
          MvPolynomial.rename Subtype.val (MvPolynomial.aeval f0 D0) := by
        have hcomp : subα.comp (MvPolynomial.rename Subtype.val) =
            (MvPolynomial.rename Subtype.val).comp (MvPolynomial.aeval f0) := by
          apply MvPolynomial.algHom_ext
          intro s
          rcases s with ⟨s, hs⟩
          cases s with
          | inl i => simp [subα, f0]
          | inr l => simp [subα, f0]
        exact AlgHom.congr_fun hcomp D0
      rw [hfact, MvPolynomial.degreeOf_eq_sup]
      apply Nat.eq_zero_of_le_zero
      refine Finset.sup_le fun e_vec he => ?_
      rw [MvPolynomial.mem_support_iff] at he
      by_contra hne
      have hcoeff0 : (MvPolynomial.rename Subtype.val (MvPolynomial.aeval f0 D0)).coeff e_vec = 0 := by
        rw [MvPolynomial.coeff_rename_eq_zero]
        intro d hd
        have h1 := congrArg (fun f : Option (Fin r) →₀ ℕ => f (some j)) hd
        have hnot : some j ∉ Set.range (Subtype.val : {o : Option (Fin r) // o ≠ some j} → Option (Fin r)) := by
          rintro ⟨⟨o, ho⟩, h⟩; exact ho h
        exact absurd (h1.symm.trans (Finsupp.mapDomain_of_notMem_range d (some j) hnot)) (by omega)
      exact he hcoeff0
    -- Pick a nonzero homogeneous component `k` of `φ (evV' (Dj j)) = ψ (subα (Dj j))`.
    let D' := subα (Dj j)
    have hψD'_ne : ψ D' ≠ 0 := by rw [hψ_subα]; exact hφDj_ne j
    have hex_k : ∃ k : ℕ, quotHomogComp (gradedQuotSpace U b α) k (ψ D') ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hψD'_ne
      rcases Ideal.Quotient.mk_surjective (ψ D') with ⟨F0, hF0⟩
      rw [← hF0]
      change (gradedQuotSpace U b α).quotMap F0 = 0
      rw [← MvPolynomial.sum_homogeneousComponent F0, map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      have := hall k
      rw [← hF0] at this
      exact this
    rcases hex_k with ⟨k, hk_ne⟩
    -- Define the weight-`k` component `Dk` of `D'`.
    let Dk : MvPolynomial (Option (Fin r)) K :=
      ∑ e_vec ∈ D'.support.filter (fun e_vec => Finsupp.weight (R := ℕ) w e_vec = k),
        MvPolynomial.monomial e_vec (D'.coeff e_vec)
    have hψDk : ψ Dk = quotHomogComp (gradedQuotSpace U b α) k (ψ D') := by
      conv_rhs => rw [D'.as_sum, map_sum, map_sum]
      have hterm : ∀ e_vec ∈ D'.support,
          quotHomogComp (gradedQuotSpace U b α) k (ψ (MvPolynomial.monomial e_vec (D'.coeff e_vec))) =
          if Finsupp.weight (R := ℕ) w e_vec = k then ψ (MvPolynomial.monomial e_vec (D'.coeff e_vec)) else 0 := by
        intro e_vec _
        have hhom := hψ_mon_hom e_vec (D'.coeff e_vec)
        split_ifs with hwk
        · rw [hwk] at hhom
          exact (isQuotForm_iff_quotHomogComp _ k _).mp hhom
        · rcases hhom with ⟨P, hP, hPeq⟩
          rw [← hPeq, quotHomogComp_quotMap, MvPolynomial.homogeneousComponent_of_mem hP]
          simp [Ne.symm hwk]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, map_sum]
    have hDk_hom : IsQuotForm (gradedQuotSpace U b α) k (ψ Dk) := by
      rw [hψDk]
      rcases Ideal.Quotient.mk_surjective (ψ D') with ⟨F0, hF0⟩
      rw [← hF0]
      change IsQuotForm (gradedQuotSpace U b α) k
        (quotHomogComp (gradedQuotSpace U b α) k ((gradedQuotSpace U b α).quotMap F0))
      rw [quotHomogComp_quotMap]
      exact ⟨MvPolynomial.homogeneousComponent k F0,
        MvPolynomial.homogeneousComponent_isHomogeneous k F0, rfl⟩
    have hDk_ne : Dk ≠ 0 := fun h0 => hk_ne (by rw [← hψDk, h0, map_zero])
    have hq_dvd_Dk : q ∣ ψ Dk := by
      rw [hψDk, hψ_subα]
      exact quotHomogComp_dvd_of_homog_pd (gradedQuotSpace U b α) hq_hom hq_dvd_Dj k
    rcases hq_dvd_Dk with ⟨cof, hcof⟩
    have hDk_mem : ψ Dk ∈ Algebra.adjoin K (Set.range gens) := by
      rw [← MvPolynomial.aeval_range]; exact ⟨Dk, rfl⟩
    have hcof_mem : cof ∈ Algebra.adjoin K (Set.range gens) :=
      (hgens_fc (ψ Dk) q cof hDk_mem (by rwa [hψDk]) hcof ⟨k, hDk_hom⟩).2
    rw [← MvPolynomial.aeval_range] at hcof_mem
    rcases hcof_mem with ⟨R_poly, hR_poly_raw⟩
    have hR_poly : ψ R_poly = cof := hR_poly_raw
    have hQ_dvd_Dk : Q_poly ∣ Dk := by
      refine ⟨R_poly, hψ_inj ?_⟩
      rw [map_mul, hQ_poly, hR_poly, hcof]
    have hDk_deg0 : Dk.degreeOf (some j) = 0 := by
      rw [MvPolynomial.degreeOf_eq_sup]
      apply Nat.eq_zero_of_le_zero
      refine Finset.sup_le fun e_vec he => ?_
      have he_sub : e_vec ∈ D'.support := by
        have hsupp : Dk.support ⊆ D'.support.filter (fun s => Finsupp.weight (R := ℕ) w s = k) := by
          intro s hs
          rw [MvPolynomial.mem_support_iff] at hs
          by_contra hns
          apply hs
          simp only [Dk, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
          refine Finset.sum_eq_zero fun t ht => ?_
          have hne : t ≠ s := fun h => hns (h ▸ ht)
          simp [hne]
        exact (Finset.mem_filter.mp (hsupp he)).1
      have h1 := MvPolynomial.monomial_le_degreeOf (some j) he_sub
      have h2 : D'.degreeOf (some j) = 0 := hsub_deg0
      omega
    exact degreeOf_eq_zero_of_dvd_pd hQ_dvd_Dk hDk_ne (some j) hDk_deg0
  -- Since `Q_poly.degreeOf (some j) = 0` for all `j`, `q = ψ Q_poly ∈ Algebra.adjoin K {y}`.
  have hq_in_y : q ∈ Algebra.adjoin K ({y} : Set _) := by
    rw [← hQ_poly, Q_poly.as_sum, map_sum]
    refine Subalgebra.sum_mem _ fun e_vec he => ?_
    rw [MvPolynomial.aeval_monomial]
    refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
    rw [Finsupp.prod]
    refine Subalgebra.prod_mem _ fun s hs => ?_
    cases s with
    | none => exact Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) _
    | some j =>
      have h0 : e_vec (some j) = 0 := by
        have := MvPolynomial.monomial_le_degreeOf (some j) he
        have := hQ_deg0 j
        omega
      rw [h0, pow_zero]
      exact Subalgebra.one_mem _
  rcases mem_adjoin_y_eq_pow U b α hq_hom hq_in_y with ⟨c, hc⟩
  have hc_ne : c ≠ 0 := by
    intro hc0; subst hc0; simp only [map_zero, zero_mul] at hc; exact hq_irr.ne_zero hc
  exact associated_gradedQuotVar_of_dvd_pow U b α (hα_props α).2 hc_ne hq_irr (by rw [← hc])

private lemma isQuotForm_of_mul_homog {K : Type} [Field K] {N e d₁ d₂ : ℕ}
    (U : GradedSubspace K N e) [IsDomain U.quotRing]
    {a b : U.quotRing} (ha : IsQuotForm U d₁ a) (hab_ne : a * b ≠ 0)
    (hab : IsQuotForm U (d₁ + d₂) (a * b)) : IsQuotForm U d₂ b := by
  rcases isQuotForm_of_dvd U hab hab_ne (dvd_mul_left b a) with ⟨db, _, hdb⟩
  have h1 : IsQuotForm U (d₁ + db) (a * b) := isQuotForm_mul ha hdb
  have heq : d₁ + db = d₁ + d₂ := by
    by_contra hne
    exact hab_ne (isQuotForm_eq_zero_of_ne U hne h1 hab)
  have hdb_eq : db = d₂ := by omega
  rwa [← hdb_eq]

private lemma isQuotForm_ne_zero_of_not_isUnit {K : Type} [Field K] {N e d : ℕ}
    (U : GradedSubspace K N e) [IsDomain U.quotRing]
    {x : U.quotRing} (hx_hom : IsQuotForm U d x) (hx_ne : x ≠ 0) (hx_nu : ¬ IsUnit x) :
    1 ≤ d := by
  by_contra h0
  have hd0 : d = 0 := by omega
  subst hd0
  rcases (isQuotForm_zero_iff U x).mp hx_hom with ⟨c, rfl⟩
  have hc0 : c ≠ 0 := fun h => hx_ne (by rw [h, map_zero])
  exact hx_nu ((isUnit_quotRing_iff U _).mpr ⟨c, hc0, rfl⟩)

private lemma quotCircuit_irred_homog {K : Type} [Field K] {N e k d : ℕ}
    {U : GradedSubspace K N e} [IsDomain U.quotRing] [UniqueFactorizationMonoid U.quotRing]
    (C : QuotCircuit U k d) {F : U.quotRing} (hF : F ∈ C.irredSet) :
    ∃ dF, 1 ≤ dF ∧ dF ≤ d ∧ IsQuotForm U dF F := by
  rcases hF with ⟨hF_irr, i, hF_dvd⟩
  have hF_prime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF_irr
  have hlist : ∀ L : List U.quotRing, F ∣ L.prod → ∃ p ∈ L, F ∣ p := by
    intro L
    induction L with
    | nil => intro h; exact (hF_irr.not_isUnit (isUnit_of_dvd_one h)).elim
    | cons a t ih =>
      intro h
      rw [List.prod_cons] at h
      rcases hF_prime.dvd_or_dvd h with ha | ht
      · exact ⟨a, List.mem_cons_self, ha⟩
      · rcases ih ht with ⟨p, hp, hFp⟩
        exact ⟨p, List.mem_cons_of_mem a hp, hFp⟩
  rcases hlist (C.factors i) hF_dvd with ⟨p, hp_mem, hFp⟩
  rcases C.factor_homog i p hp_mem with ⟨dp, hdp, hp_hom⟩
  have hp_ne : p ≠ 0 := C.factor_ne_zero i p hp_mem
  rcases isQuotForm_of_dvd U hp_hom hp_ne hFp with ⟨dF, hdFp, hF_hom⟩
  exact ⟨dF, isQuotForm_ne_zero_of_not_isUnit U hF_hom hF_irr.ne_zero hF_irr.not_isUnit,
    le_trans hdFp hdp, hF_hom⟩

private lemma quotCircuit_term_homog {K : Type} [Field K] {N e k d : ℕ}
    {U : GradedSubspace K N e} (C : QuotCircuit U k d) (i : Fin k) :
    ∃ D, IsQuotForm U D (C.term i) := by
  have hlist : ∀ L : List U.quotRing, (∀ p ∈ L, ∃ dp, IsQuotForm U dp p) →
      ∃ D, IsQuotForm U D L.prod := by
    intro L
    induction L with
    | nil => intro _; exact ⟨0, 1, MvPolynomial.isHomogeneous_one _ _, map_one _⟩
    | cons a t ih =>
      intro hL
      rcases hL a List.mem_cons_self with ⟨da, hda⟩
      rcases ih (fun p hp => hL p (List.mem_cons_of_mem a hp)) with ⟨dt, hdt⟩
      exact ⟨da + dt, by rw [List.prod_cons]; exact isQuotForm_mul hda hdt⟩
  exact hlist (C.factors i) fun p hp =>
    let ⟨dp, _, hdp⟩ := C.factor_homog i p hp; ⟨dp, hdp⟩

private lemma quotCircuit_same_degree {K : Type} [Field K] {N e k d : ℕ}
    {U : GradedSubspace K N e} [IsDomain U.quotRing]
    (hk : 2 ≤ k) (C : QuotCircuit U k d) (hMin : C.IsMinimal) (hEval : C.eval = 0) :
    ∃ D : ℕ, ∀ i : Fin k, IsQuotForm U D (C.term i) := by
  classical
  choose D_i hD_i using fun i => quotCircuit_term_homog C i
  let i0 : Fin k := ⟨0, by omega⟩
  let D := D_i i0
  let S : Finset (Fin k) := Finset.univ.filter fun l => D_i l = D
  have hS_ne : S.Nonempty := ⟨i0, by simp [S, D]⟩
  have hS_sum : ∑ l ∈ S, C.term l = 0 := by
    have h0 : quotHomogComp U D C.eval = 0 := by rw [hEval, map_zero]
    rw [QuotCircuit.eval, map_sum] at h0
    have hterm : ∀ l : Fin k, quotHomogComp U D (C.term l) = if D_i l = D then C.term l else 0 := by
      intro l
      split_ifs with hdl
      · have h := hD_i l
        rw [hdl] at h
        exact (isQuotForm_iff_quotHomogComp U D (C.term l)).mp h
      · rcases hD_i l with ⟨P, hP, hPeq⟩
        rw [← hPeq, quotHomogComp_quotMap, MvPolynomial.homogeneousComponent_of_mem hP]
        simp [Ne.symm hdl]
    simp_rw [hterm] at h0
    rwa [← Finset.sum_filter] at h0
  have hS_univ : S = Finset.univ := by
    by_contra hne
    exact hMin S hS_ne hne hS_sum
  refine ⟨D, fun l => ?_⟩
  have hl : l ∈ S := hS_univ ▸ Finset.mem_univ l
  have hdl : D_i l = D := (Finset.mem_filter.mp hl).2
  have h := hD_i l
  rwa [hdl] at h

private lemma card_factors_le_deg {K : Type} [Field K] {N e r : ℕ}
    (U : GradedSubspace K N e) [IsDomain U.quotRing] [UniqueFactorizationMonoid U.quotRing]
    {x : U.quotRing} (hx_ne : x ≠ 0) (hx_hom : IsQuotForm U r x) :
    (UniqueFactorizationMonoid.factors x).card ≤ r := by
  have hprod : ∀ M : Multiset U.quotRing,
      (∀ q ∈ M, ∃ dq, 1 ≤ dq ∧ IsQuotForm U dq q) →
      ∃ D, M.card ≤ D ∧ IsQuotForm U D M.prod := by
    intro M
    induction M using Multiset.induction_on with
    | empty => intro _; exact ⟨0, le_rfl, 1, MvPolynomial.isHomogeneous_one _ _, map_one _⟩
    | @cons a s ih =>
      intro hM
      rcases hM a (Multiset.mem_cons_self a s) with ⟨da, hda1, hda⟩
      rcases ih (fun q hq => hM q (Multiset.mem_cons_of_mem hq)) with ⟨ds, hds, hds_hom⟩
      refine ⟨da + ds, ?_, ?_⟩
      · simp only [Multiset.card_cons]; omega
      · rw [Multiset.prod_cons]; exact isQuotForm_mul hda hds_hom
  have hM_hom : ∀ q ∈ UniqueFactorizationMonoid.factors x, ∃ dq, 1 ≤ dq ∧ IsQuotForm U dq q := by
    intro q hq
    have hq_irr : Irreducible q := UniqueFactorizationMonoid.irreducible_of_factor q hq
    have hq_dvd : q ∣ x :=
      dvd_trans (Multiset.dvd_prod hq) (UniqueFactorizationMonoid.factors_prod hx_ne).dvd
    rcases isQuotForm_of_dvd U hx_hom hx_ne hq_dvd with ⟨dq, _, hq_hom⟩
    exact ⟨dq, isQuotForm_ne_zero_of_not_isUnit U hq_hom hq_irr.ne_zero hq_irr.not_isUnit, hq_hom⟩
  rcases hprod (UniqueFactorizationMonoid.factors x) hM_hom with ⟨D, hcard, hD_hom⟩
  rcases UniqueFactorizationMonoid.factors_prod hx_ne with ⟨u, hu⟩
  rcases (isUnit_quotRing_iff U u.val).mp u.isUnit with ⟨c, _, hc⟩
  have hD_x : IsQuotForm U D x := by
    rw [← hu, ← hc, mul_comm, ← Algebra.smul_def]
    exact isQuotForm_smul c hD_hom
  have hDr : D = r := by
    by_contra hne
    exact hx_ne (isQuotForm_eq_zero_of_ne U hne hD_x hx_hom)
  omega

private lemma factor_list_of_quotForm {K : Type} [Field K] {N e r : ℕ}
    (U : GradedSubspace K N e) [IsDomain U.quotRing] [UniqueFactorizationMonoid U.quotRing]
    (V : Submodule K U.quotRing) {x : U.quotRing}
    (hx_ne : x ≠ 0) (hr : 1 ≤ r) (hx_hom : IsQuotForm U r x)
    (hV : ∀ q, Irreducible q → q ∣ x → q ∈ V) :
    ∃ L : List U.quotRing, L.length ≤ r ∧ (∀ p ∈ L, p ∈ V) ∧ L.prod = x := by
  let M := UniqueFactorizationMonoid.factors x
  have hcard : M.card ≤ r := card_factors_le_deg U hx_ne hx_hom
  rcases UniqueFactorizationMonoid.factors_prod hx_ne with ⟨u, hu⟩
  rcases (isUnit_quotRing_iff U u.val).mp u.isUnit with ⟨c, _, hc⟩
  have hM_ne : M ≠ 0 := by
    intro h0
    have hx_unit : IsUnit x := by
      rw [← hu]
      change IsUnit (M.prod * ↑u)
      rw [h0, Multiset.prod_zero, one_mul]
      exact u.isUnit
    have hx_deg0 : IsQuotForm U 0 x := by
      rcases (isUnit_quotRing_iff U x).mp hx_unit with ⟨c', _, hc'⟩
      exact (isQuotForm_zero_iff U x).mpr ⟨c', hc'⟩
    exact hx_ne (isQuotForm_eq_zero_of_ne U (by omega) hx_hom hx_deg0)
  let L0 := M.toList
  have hL0_len : L0.length ≤ r := by simpa [L0] using hcard
  have hL0_prod : L0.prod = M.prod := Multiset.prod_toList M
  have hL0_ne : L0 ≠ [] := fun h => hM_ne (by
    have hlen : M.card = 0 := by
      rw [← Multiset.length_toList M]; change L0.length = 0; rw [h]; rfl
    exact Multiset.card_eq_zero.mp hlen)
  cases hL0 : L0 with
  | nil => exact absurd hL0 hL0_ne
  | cons a t =>
    refine ⟨(c • a) :: t, ?_, ?_, ?_⟩
    · rw [hL0] at hL0_len; simpa using hL0_len
    · intro p hp
      have hmem_M : ∀ q ∈ L0, q ∈ V := fun q hq => by
        have hqM : q ∈ M := Multiset.mem_toList.mp hq
        exact hV q (UniqueFactorizationMonoid.irreducible_of_factor q hqM)
          (dvd_trans (Multiset.dvd_prod hqM) (UniqueFactorizationMonoid.factors_prod hx_ne).dvd)
      rcases List.mem_cons.mp hp with rfl | hpt
      · exact V.smul_mem c (hmem_M a (hL0 ▸ List.mem_cons_self))
      · exact hmem_M p (hL0 ▸ List.mem_cons_of_mem a hpt)
    · rw [List.prod_cons, smul_mul_assoc, ← List.prod_cons, ← hL0, hL0_prod,
        Algebra.smul_def c M.prod, mul_comm, hc, hu]

private lemma mem_ideal_of_mem_subalgebra_pos_deg {K : Type} [Field K] {N e r : ℕ}
    {U : GradedSubspace K N e} {W : QuotGradedSubspace U} {F : U.quotRing}
    (hr : 1 ≤ r) (hF_hom : IsQuotForm U r F) (hF_sub : F ∈ W.subalgebra) :
    F ∈ W.ideal := by
  have hdecomp : ∀ x ∈ W.subalgebra, ∃ c : K, x - algebraMap K U.quotRing c ∈ W.ideal := by
    intro x hx
    refine Algebra.adjoin_induction
      (p := fun z _ => ∃ c : K, z - algebraMap K U.quotRing c ∈ W.ideal)
      (fun v hv => ⟨0, by
        rw [map_zero, sub_zero]
        exact Ideal.subset_span hv⟩)
      (fun c => ⟨c, by simp⟩)
      (fun a b _ _ ⟨ca, ha⟩ ⟨cb, hb⟩ => ⟨ca + cb, by
        have : a + b - algebraMap K U.quotRing (ca + cb) =
            (a - algebraMap K U.quotRing ca) + (b - algebraMap K U.quotRing cb) := by
          rw [map_add]; ring
        rw [this]; exact W.ideal.add_mem ha hb⟩)
      (fun a b _ _ ⟨ca, ha⟩ ⟨cb, hb⟩ => ⟨ca * cb, by
        have : a * b - algebraMap K U.quotRing (ca * cb) =
            (a - algebraMap K U.quotRing ca) * b +
              algebraMap K U.quotRing ca * (b - algebraMap K U.quotRing cb) := by
          rw [map_mul]; ring
        rw [this]
        exact W.ideal.add_mem (W.ideal.mul_mem_right b ha) (W.ideal.mul_mem_left _ hb)⟩) hx
  rcases hdecomp F hF_sub with ⟨c, hc⟩
  have hcomp0 : ∀ z ∈ W.ideal, quotHomogComp U 0 z = 0 := by
    intro z hz
    rw [QuotGradedSubspace.ideal] at hz
    refine Submodule.span_induction (p := fun y _ => quotHomogComp U 0 y = 0)
      ?_ (map_zero _)
      (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun a b _ hb => ?_) hz
    · intro v hv
      rw [QuotGradedSubspace.toSubmodule] at hv
      refine Submodule.iSup_induction (motive := fun y => quotHomogComp U 0 y = 0)
        (p := W.piece) hv ?_ (map_zero _)
        (fun a b ha hb => by rw [map_add, ha, hb, add_zero])
      intro i y hy
      rcases W.isQuotForm i y hy with ⟨P, hP, rfl⟩
      rw [quotHomogComp_quotMap, MvPolynomial.homogeneousComponent_of_mem hP]
      simp
    · rcases Ideal.Quotient.mk_surjective a with ⟨A, rfl⟩
      rcases Ideal.Quotient.mk_surjective b with ⟨B, rfl⟩
      change quotHomogComp U 0 (U.quotMap (A * B)) = 0
      have hmul0 : (A * B).coeff 0 = A.coeff 0 * B.coeff 0 := by
        simp [MvPolynomial.coeff_mul]
      rw [quotHomogComp_quotMap, MvPolynomial.homogeneousComponent_zero, hmul0, map_mul, map_mul]
      have hb0 : U.quotMap (MvPolynomial.C (B.coeff 0)) = 0 := by
        have h1 : quotHomogComp U 0 (U.quotMap B) = 0 := hb
        rwa [quotHomogComp_quotMap, MvPolynomial.homogeneousComponent_zero] at h1
      rw [hb0, mul_zero]
  have hF0 : quotHomogComp U 0 F = 0 := by
    rcases hF_hom with ⟨P, hP, rfl⟩
    rw [quotHomogComp_quotMap, MvPolynomial.homogeneousComponent_of_mem hP]
    simp [show 0 ≠ r by omega]
  have hc0_eq : quotHomogComp U 0 (F - algebraMap K U.quotRing c) = 0 := hcomp0 _ hc
  rw [map_sub, hF0, zero_sub, neg_eq_zero] at hc0_eq
  have hC0 : quotHomogComp U 0 (algebraMap K U.quotRing c) = algebraMap K U.quotRing c :=
    (isQuotForm_iff_quotHomogComp U 0 _).mp ((isQuotForm_zero_iff U _).mpr ⟨c, rfl⟩)
  rw [hC0] at hc0_eq
  simpa [hc0_eq] using hc

/-- Shared `ForGeneral` good locus for a simple minimal `QuotCircuit`: all proper nonempty subsums
stay nonzero, all `F ∈ ℱ` stay nonzero, and distinct `F₁, F₂ ∈ ℱ` stay coprime away from `y`. -/
private lemma forGeneral_circuit_good {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e k d m : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d) (hde : d ≤ e)
    (hOS24 : OS24Theorem) {B : StrengthFn e} (hB : IsAHSufficient e B)
    {U : GradedSubspace K N e} {W : QuotGradedSubspace U} (b : BasisLift W m)
    (hW : W.IsLiftedStrong (regH (strengthTrans B (degBasisVec e 1)) (vecLeDeg e d 2)))
    (C : QuotCircuit U k d) (hMin : C.IsMinimal)
    (ℱ : Finset U.quotRing)
    (hℱ_sub : ∀ F ∈ ℱ, F ∈ C.irredSet)
    (hℱ_na : ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ → ¬ Associated F₁ F₂) :
    ForGeneral K m fun α =>
      (∀ S : Finset (Fin k), S.Nonempty → S ≠ Finset.univ → ∑ l ∈ S, gradedQuotMap U b α (C.term l) ≠ 0) ∧
      (∀ F ∈ ℱ, gradedQuotMap U b α F ≠ 0) ∧
      (∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ →
        ∀ q, Irreducible q →
          q ∣ gradedQuotMap U b α F₁ → q ∣ gradedQuotMap U b α F₂ →
          Associated q (gradedQuotVar U b α)) := by
  classical
  have he : 1 ≤ e := le_trans hd hde
  let B₁ : StrengthFn e := strengthTrans B (degBasisVec e 1)
  have hB₁_asc : IsAscending B₁ := isAscending_strengthTrans hB.1 (degBasisVec e 1)
  have hBB₁ : strengthLe B B₁ := fun δ i => hB.1 δ (vecAdd δ (degBasisVec e 1)) (vecLe_add_left _ _) i
  have hReg := regPair_spec hB₁_asc (vecLeDeg e d 2)
  have hW_B : W.IsLiftedStrong B :=
    quotGradedSubspace_isLiftedStrong_mono hBB₁ (quotGradedSubspace_isLiftedStrong_mono hReg.2.2.2.1 hW)
  have hU_strong : U.IsStrong B := isStrong_of_isLiftedStrong_pd hB.1 hW_B
  have : IsDomain U.quotRing := (hB.2 K N hN U hU_strong).2.1
  have : UniqueFactorizationMonoid U.quotRing := (hB.2 K N hN U hU_strong).2.2.1
  -- (1) Proper nonempty subsums stay nonzero.
  let propSubsets : Finset (Finset (Fin k)) :=
    Finset.univ.filter fun S : Finset (Fin k) => S.Nonempty ∧ S ≠ Finset.univ
  have h1 : ForGeneral K m fun α =>
      ∀ S : Finset (Fin k), S.Nonempty → S ≠ Finset.univ → ∑ l ∈ S, gradedQuotMap U b α (C.term l) ≠ 0 := by
    have hall := forGeneral_finset_all propSubsets
      (fun S α => gradedQuotMap U b α (∑ l ∈ S, C.term l) ≠ 0)
      (fun S hS => by
        rcases (Finset.mem_filter.mp hS).2 with ⟨hSne, hSnu⟩
        exact forGeneral_gradedQuotMap_ne_zero_pd hN he hB b hW_B (hMin S hSne hSnu))
    rcases hall with ⟨g, hg, hα⟩
    refine ⟨g, hg, fun α hαg S hSne hSnu => ?_⟩
    have h := hα α hαg S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hSne, hSnu⟩)
    rwa [map_sum] at h
  -- (2) Every `F ∈ ℱ` stays nonzero.
  have h2 : ForGeneral K m fun α => ∀ F ∈ ℱ, gradedQuotMap U b α F ≠ 0 :=
    forGeneral_finset_all ℱ (fun F α => gradedQuotMap U b α F ≠ 0)
      (fun F hF => forGeneral_gradedQuotMap_ne_zero_pd hN he hB b hW_B (hℱ_sub F hF).1.ne_zero)
  -- (3) Distinct pairs `F₁ ≠ F₂` in `ℱ` stay coprime away from `y`.
  let pairs : Finset (U.quotRing × U.quotRing) :=
    (ℱ ×ˢ ℱ).filter fun p => p.1 ≠ p.2
  have h3 : ForGeneral K m fun α =>
      ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ →
        ∀ q, Irreducible q →
          q ∣ gradedQuotMap U b α F₁ → q ∣ gradedQuotMap U b α F₂ →
          Associated q (gradedQuotVar U b α) := by
    have hall := forGeneral_finset_all pairs
      (fun p α => ∀ q, Irreducible q →
        q ∣ gradedQuotMap U b α p.1 → q ∣ gradedQuotMap U b α p.2 →
        Associated q (gradedQuotVar U b α))
      (fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hmem, hne⟩
        rcases Finset.mem_product.mp hmem with ⟨h1F, h2F⟩
        rcases quotCircuit_irred_homog C (hℱ_sub p.1 h1F) with ⟨d1, hd1, hd1d, h1hom⟩
        rcases quotCircuit_irred_homog C (hℱ_sub p.2 h2F) with ⟨d2, hd2, hd2d, h2hom⟩
        exact forGeneral_coprime_away_from_y hN hd hde hOS24 hB b hW
          hd1 hd1d h1hom hd2 hd2d h2hom (hℱ_sub p.1 h1F).1 (hℱ_sub p.2 h2F).1
          (hℱ_na p.1 h1F p.2 h2F hne))
    rcases hall with ⟨g, hg, hα⟩
    refine ⟨g, hg, fun α hαg F₁ h1F F₂ h2F hne => ?_⟩
    exact hα α hαg (F₁, F₂) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1F, h2F⟩, hne⟩)
  rcases forGeneral_and h1 (forGeneral_and h2 h3) with ⟨g, hg, hα⟩
  exact ⟨g, hg, fun α hαg => ⟨(hα α hαg).1, (hα α hαg).2.1, (hα α hαg).2.2⟩⟩

/-- Shared **Lemma 3.5(iii)** span-lifting step: if for Zariski-general `α`, every irreducible
factor of every `φ α F` (`F ∈ ℱ`) is either associated to `y α` or lies in a `≤ D'`-dimensional
subspace `M`, then `finrank K (span K C.irredSet)` satisfies the OS24 lifting bound. -/
private lemma general_quotient_span_lift {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e k d m D' : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d) (hde : d ≤ e)
    (hOS24 : OS24Theorem) {B : StrengthFn e} (hB : IsAHSufficient e B)
    {U : GradedSubspace K N e} {W : QuotGradedSubspace U} (b : BasisLift W m)
    (hW_B : W.IsLiftedStrong B)
    (C : QuotCircuit U k d)
    (ℱ : Finset U.quotRing)
    (hℱ_sub : ∀ F ∈ ℱ, F ∈ C.irredSet)
    (hℱ_span : Submodule.span K (ℱ : Set U.quotRing) = Submodule.span K C.irredSet)
    (hGen : ForGeneral K m fun α =>
      (∀ F ∈ ℱ, gradedQuotMap U b α F ≠ 0) ∧
      ∃ (M : Submodule K (gradedQuotSpace U b α).quotRing),
        FiniteDimensional K M ∧ Module.finrank K M ≤ D' ∧
        ∀ F ∈ ℱ, ∀ q, Irreducible q → q ∣ gradedQuotMap U b α F →
          Associated q (gradedQuotVar U b α) ∨ q ∈ M) :
    FiniteDimensional K (Submodule.span K C.irredSet) ∧
    Module.finrank K (Submodule.span K C.irredSet) ≤
      d ^ 2 * (1 + d) ^ (2 * m + 2) * ((D' + d + 1).choose d) *
        (∏ l : Fin e, (l.val + 1) ^ (U.dimSeq l)) *
        (∏ l : Fin m, ((b.deg l).val + 1)) := by
  classical
  have he : 1 ≤ e := le_trans hd hde
  have hU_strong : U.IsStrong B := isStrong_of_isLiftedStrong_pd hB.1 hW_B
  have : IsDomain U.quotRing := (hB.2 K N hN U hU_strong).2.1
  have : UniqueFactorizationMonoid U.quotRing := (hB.2 K N hN U hU_strong).2.2.1
  rcases hOS24.2 with ⟨_, _, _, _, _, hOS3a, _, _⟩
  let 𝒮 : Set (Fin m → K) := { α |
    (∀ F ∈ ℱ, gradedQuotMap U b α F ≠ 0) ∧
    ∃ (M : Submodule K (gradedQuotSpace U b α).quotRing),
      FiniteDimensional K M ∧ Module.finrank K M ≤ D' ∧
      ∀ F ∈ ℱ, ∀ q, Irreducible q → q ∣ gradedQuotMap U b α F →
        Associated q (gradedQuotVar U b α) ∨ q ∈ M }
  have hDense : IsZariskiDense K m 𝒮 := forGeneral_isZariskiDense hGen
  have hℱ_hom : ∀ F ∈ ℱ, ∃ dF, dF ≤ d ∧ IsQuotForm U dF F := fun F hF =>
    let ⟨dF, _, hdFd, hhom⟩ := quotCircuit_irred_homog C (hℱ_sub F hF); ⟨dF, hdFd, hhom⟩
  have hBound : ∀ α ∈ 𝒮,
      Module.finrank K (Submodule.span K ((gradedQuotMap U b α) '' (ℱ : Set U.quotRing))) ≤
        (D' + d + 1).choose d := by
    intro α ⟨hφ_ne, M, hM_fd, hM_dim, hM_cov⟩
    have hα_strong : (gradedQuotSpace U b α).IsStrong B :=
      (hOS3a K N e m hN he B hB U W b hW_B α).1
    have : IsDomain (gradedQuotSpace U b α).quotRing :=
      (hB.2 K (N + 1) (by omega) _ hα_strong).2.1
    have : UniqueFactorizationMonoid (gradedQuotSpace U b α).quotRing :=
      (hB.2 K (N + 1) (by omega) _ hα_strong).2.2.1
    let Vα : Submodule K (gradedQuotSpace U b α).quotRing :=
      M ⊔ Submodule.span K ({gradedQuotVar U b α} : Set _)
    have : FiniteDimensional K (Submodule.span K ({gradedQuotVar U b α} : Set _)) :=
      FiniteDimensional.span_of_finite K (Set.finite_singleton _)
    have : FiniteDimensional K Vα := inferInstance
    have hVα_dim : Module.finrank K Vα ≤ D' + 1 := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq M (Submodule.span K ({gradedQuotVar U b α} : Set _))
      have h2 : Module.finrank K (Submodule.span K ({gradedQuotVar U b α} : Set _)) ≤ 1 :=
        le_trans (finrank_span_le_card _) (by simp)
      change Module.finrank K ↥(M ⊔ Submodule.span K ({gradedQuotVar U b α} : Set _)) ≤ D' + 1
      omega
    have hprod : ∀ x ∈ (gradedQuotMap U b α) '' (ℱ : Set U.quotRing),
        ∃ L : List (gradedQuotSpace U b α).quotRing,
          L.length ≤ d ∧ (∀ p ∈ L, p ∈ Vα) ∧ L.prod = x := by
      rintro _ ⟨F, hF, rfl⟩
      have hF' : F ∈ ℱ := Finset.mem_coe.mp hF
      rcases quotCircuit_irred_homog C (hℱ_sub F hF') with ⟨dF, hdF1, hdFd, hF_hom⟩
      rcases factor_list_of_quotForm (gradedQuotSpace U b α) Vα (hφ_ne F hF') hdF1
          (gradedQuotMap_isQuotForm b α hF_hom) (fun q hq_irr hq_dvd => by
            rcases hM_cov F hF' q hq_irr hq_dvd with hass | hqM
            · rcases hass.symm with ⟨u, hu⟩
              rcases (isUnit_quotRing_iff (gradedQuotSpace U b α) u.val).mp u.isUnit with ⟨c, _, hc⟩
              have hq_eq : q = c • gradedQuotVar U b α := by
                rw [Algebra.smul_def c (gradedQuotVar U b α), mul_comm, hc, hu]
              rw [hq_eq]
              exact Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.subset_span rfl))
            · exact Submodule.mem_sup_left hqM) with ⟨L, hLlen, hLV, hLprod⟩
      exact ⟨L, le_trans hLlen hdFd, hLV, hLprod⟩
    have hfin := (finrank_span_products_le_pd Vα hVα_dim ((gradedQuotMap U b α) '' (ℱ : Set U.quotRing)) hprod).2
    have heq : D' + 1 + d = D' + d + 1 := by omega
    rwa [heq] at hfin
  have hlift := eval_lifting_general hN hd hde hOS24 hB b hW_B ℱ 𝒮 hℱ_hom hDense hBound
  refine ⟨quotCircuit_irredSet_finiteDimensional C, ?_⟩
  rwa [← hℱ_span]

/-- Helper: if `C` is simple, `F ∈ ℱ ⊆ C.irredSet`, and `q` is irreducible with `q ∣ φ α F` and
`¬ Associated q (y α)`, then under pairwise coprimality away from `y`, `q` cannot divide
`φ α (C.term l)` for every `l : Fin k`. -/
private lemma exists_not_dvd_image_term {K : Type} [Field K] {N e k d m : ℕ}
    {U : GradedSubspace K N e} {W : QuotGradedSubspace U} (b : BasisLift W m) (α : Fin m → K)
    [IsDomain U.quotRing] [UniqueFactorizationMonoid U.quotRing]
    [IsDomain (gradedQuotSpace U b α).quotRing]
    [UniqueFactorizationMonoid (gradedQuotSpace U b α).quotRing]
    (C : QuotCircuit U k d) (hSimple : C.IsSimple)
    (ℱ : Finset U.quotRing)
    (hℱ_cov : ∀ q ∈ C.irredSet, ∃ q' ∈ ℱ, Associated q q')
    (hCop : ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ →
      ∀ q, Irreducible q → q ∣ gradedQuotMap U b α F₁ → q ∣ gradedQuotMap U b α F₂ →
        Associated q (gradedQuotVar U b α))
    {F : U.quotRing} (hF_mem : F ∈ ℱ) (hF_irr : Irreducible F)
    {q : (gradedQuotSpace U b α).quotRing} (hq_irr : Irreducible q)
    (hqF : q ∣ gradedQuotMap U b α F) (hq_ny : ¬ Associated q (gradedQuotVar U b α)) :
    ∃ l : Fin k, ¬ (q ∣ gradedQuotMap U b α (C.term l)) := by
  have hex_l : ∃ l : Fin k, ¬ (F ∣ C.term l) := by
    by_contra hall
    push Not at hall
    exact hF_irr.not_isUnit (hSimple F hall)
  rcases hex_l with ⟨l, hl⟩
  refine ⟨l, fun hql => ?_⟩
  have htl_ne : C.term l ≠ 0 := quotCircuit_term_ne_zero C l
  rcases UniqueFactorizationMonoid.factors_prod htl_ne with ⟨u, hu⟩
  have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  have hφ_prod : gradedQuotMap U b α (C.term l) =
      ((UniqueFactorizationMonoid.factors (C.term l)).map (gradedQuotMap U b α)).prod *
        gradedQuotMap U b α u.val := by
    conv_lhs => rw [← hu]
    rw [map_mul, map_multiset_prod]
  rw [hφ_prod] at hql
  have hq_dvd_prod : q ∣ ((UniqueFactorizationMonoid.factors (C.term l)).map (gradedQuotMap U b α)).prod := by
    have hu_unit : IsUnit (gradedQuotMap U b α u.val) := u.isUnit.map (gradedQuotMap U b α)
    rcases hu_unit with ⟨u', hu'⟩
    rw [← hu'] at hql
    exact Units.dvd_mul_right.mp hql
  rcases hq_prime.exists_mem_multiset_dvd hq_dvd_prod with ⟨p', hp'_mem, hqp'⟩
  rcases Multiset.mem_map.mp hp'_mem with ⟨p, hp_fac, rfl⟩
  have hp_irr : Irreducible p := UniqueFactorizationMonoid.irreducible_of_factor p hp_fac
  have hp_dvd : p ∣ C.term l :=
    dvd_trans (Multiset.dvd_prod hp_fac) (UniqueFactorizationMonoid.factors_prod htl_ne).dvd
  rcases hℱ_cov p ⟨hp_irr, l, hp_dvd⟩ with ⟨F', hF'_mem, hpF'⟩
  have hqF' : q ∣ gradedQuotMap U b α F' :=
    dvd_trans hqp' (hpF'.map (gradedQuotMap U b α)).dvd
  have hne : F ≠ F' := by
    rintro rfl
    exact hl (hpF'.symm.dvd.trans hp_dvd)
  exact hq_ny (hCop F hF_mem F' hF'_mem hne q hq_irr hqF hqF')

/-- **Lemma 3.5(i) + (iii) (Gate Merging via General Quotient)**: If `k ≥ 3` and
`symmDiffSet (C.term i) (C.term j) ⊆ W.subalgebra` for `i ≠ j` and a `G`-lifted-strong `W`,
then a `𝒯(k - 1, d)` bound `D'` over `G`-strong quotients lifts to a bound on `C.irredSet`. -/
theorem general_quotient_merge {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e k d m D' : ℕ} (hN : 1 ≤ N) (hk : 3 ≤ k) (hd : 1 ≤ d) (hde : d ≤ e)
    (hOS24 : OS24Theorem) (hGOS : GOSTheorem)
    {B G : StrengthFn e} (hB : IsAHSufficient e B) (hG : IsAscending G) (hBG : strengthLe B G)
    {U : GradedSubspace K N e} {W : QuotGradedSubspace U} (b : BasisLift W m)
    (hW : W.IsLiftedStrong (strengthMax G (regH (strengthTrans B (degBasisVec e 1)) (vecLeDeg e d 2))))
    (C : QuotCircuit U k d) (hSimple : C.IsSimple) (hMin : C.IsMinimal) (hEval : C.eval = 0)
    {i j : Fin k} (hij : i ≠ j)
    (hDiff : symmDiffSet (C.term i) (C.term j) ⊆ (W.subalgebra : Set U.quotRing))
    (hInd : ∀ (α : Fin m → K) (C' : QuotCircuit (gradedQuotSpace U b α) (k - 1) d),
      C'.IsSimple → C'.IsMinimal → C'.eval = 0 →
      FiniteDimensional K (Submodule.span K C'.irredSet) ∧
      Module.finrank K (Submodule.span K C'.irredSet) ≤ D') :
    FiniteDimensional K (Submodule.span K C.irredSet) ∧
    Module.finrank K (Submodule.span K C.irredSet) ≤
      d ^ 2 * (1 + d) ^ (2 * m + 2) * ((D' + d + 1).choose d) *
        (∏ l : Fin e, (l.val + 1) ^ (U.dimSeq l)) *
        (∏ l : Fin m, ((b.deg l).val + 1)) := by
  classical
  have he : 1 ≤ e := le_trans hd hde
  let B₁ : StrengthFn e := strengthTrans B (degBasisVec e 1)
  have hB₁_asc : IsAscending B₁ := isAscending_strengthTrans hB.1 (degBasisVec e 1)
  have hBB₁ : strengthLe B B₁ := fun δ l => hB.1 δ (vecAdd δ (degBasisVec e 1)) (vecLe_add_left _ _) l
  have hReg := regPair_spec hB₁_asc (vecLeDeg e d 2)
  have hW_reg : W.IsLiftedStrong (regH B₁ (vecLeDeg e d 2)) :=
    quotGradedSubspace_isLiftedStrong_mono (fun _ _ => le_max_right _ _) hW
  have hW_B : W.IsLiftedStrong B :=
    quotGradedSubspace_isLiftedStrong_mono hBB₁ (quotGradedSubspace_isLiftedStrong_mono hReg.2.2.2.1 hW_reg)
  have hU_strong : U.IsStrong B := isStrong_of_isLiftedStrong_pd hB.1 hW_B
  have : IsDomain U.quotRing := (hB.2 K N hN U hU_strong).2.1
  have : UniqueFactorizationMonoid U.quotRing := (hB.2 K N hN U hU_strong).2.2.1
  rcases exists_irred_finset_reps_pd C with ⟨ℱ, hℱ_sub, hℱ_na, hℱ_cov, hℱ_span⟩
  rcases hOS24.2 with ⟨_, _, _, _, _, hOS3a, _, _⟩
  -- Common degree `D_all` of all gates `C.term l`.
  rcases quotCircuit_same_degree (by omega : 2 ≤ k) C hMin hEval with ⟨D_all, hD_all⟩
  -- Extract common GCD `G_ij` of `C.term i` and `C.term j` so `C.term i = G_ij * A_i`, `C.term j = G_ij * A_j`
  -- with `A_i, A_j ∈ W.subalgebra` of the same degree `dA`.
  let ei : U.quotRing → ℕ := fun p => (emultiplicity p (C.term i)).toNat
  let ej : U.quotRing → ℕ := fun p => (emultiplicity p (C.term j)).toNat
  let mij : U.quotRing → ℕ := fun p => min (ei p) (ej p)
  let G_ij : U.quotRing := ∏ p ∈ ℱ, p ^ (mij p)
  have hG_dvd_of_le : ∀ (l : Fin k) (e_fn : U.quotRing → ℕ),
      (∀ p ∈ ℱ, (e_fn p : ENat) ≤ emultiplicity p (C.term l)) →
      (∏ p ∈ ℱ, p ^ e_fn p) ∣ C.term l := by
    intro l e_fn hle
    have hcop_pair : ∀ p₁ ∈ ℱ, ∀ p₂ ∈ ℱ, p₁ ≠ p₂ →
        ∀ g : U.quotRing, g ∣ p₁ ^ e_fn p₁ → g ∣ p₂ ^ e_fn p₂ → IsUnit g := by
      intro p₁ hp₁ p₂ hp₂ hne g hg1 hg2
      by_contra hnu
      rcases WfDvdMonoid.exists_irreducible_factor hnu (fun h0 => by
        rw [h0, zero_dvd_iff] at hg1
        exact pow_ne_zero _ (hℱ_sub p₁ hp₁).1.ne_zero hg1) with ⟨q, hq_irr, hqg⟩
      have hq_p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
      have hq1 : q ∣ p₁ := hq_p.dvd_of_dvd_pow (dvd_trans hqg hg1)
      have hq2 : q ∣ p₂ := hq_p.dvd_of_dvd_pow (dvd_trans hqg hg2)
      have ha1 := ((hℱ_sub p₁ hp₁).1.dvd_iff.mp hq1).resolve_left hq_irr.not_isUnit
      have ha2 := ((hℱ_sub p₂ hp₂).1.dvd_iff.mp hq2).resolve_left hq_irr.not_isUnit
      exact hℱ_na p₁ hp₁ p₂ hp₂ hne (ha1.trans ha2.symm)
    have hmul_dvd : ∀ S : Finset U.quotRing, S ⊆ ℱ →
        (∏ p ∈ S, p ^ e_fn p) ∣ C.term l := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert a t ha ih =>
        intro hsub
        rw [Finset.prod_insert ha]
        have haF : a ∈ ℱ := hsub (Finset.mem_insert_self a t)
        have htF : t ⊆ ℱ := Finset.Subset.trans (Finset.subset_insert a t) hsub
        have hd1 : a ^ e_fn a ∣ C.term l := pow_dvd_iff_le_emultiplicity.mpr (hle a haF)
        have hd2 : (∏ p ∈ t, p ^ e_fn p) ∣ C.term l := ih htF
        -- `a ^ e_fn a` and `∏ p ∈ t, p ^ e_fn p` are coprime, so their product divides `C.term l`.
        have hstep : ∀ (x y z : U.quotRing), z ≠ 0 → x ∣ z → y ∣ z →
            (∀ q, Prime q → q ∣ x → ¬ (q ∣ y)) → x * y ∣ z := by
          intro x y z hz hxz hyz hdisj
          rcases hxz with ⟨z1, rfl⟩
          have hyz1 : y ∣ z1 := by
            have hy0 : y ≠ 0 := fun h0 => by
              rw [h0, zero_dvd_iff] at hyz
              exact hz hyz
            have hfac_dvd : ∀ (M : Multiset U.quotRing) (w : U.quotRing),
                (∀ q ∈ M, Prime q ∧ ¬ (q ∣ x)) → M.prod ∣ x * w → M.prod ∣ w := by
              intro M
              induction M using Multiset.induction_on with
              | empty => intro w _ _; exact one_dvd w
              | @cons q s ihs =>
                intro w hM hprod
                rw [Multiset.prod_cons] at hprod ⊢
                rcases hM q (Multiset.mem_cons_self q s) with ⟨hq_p, hq_nx⟩
                have hq_w : q ∣ w :=
                  (hq_p.dvd_or_dvd (dvd_trans (dvd_mul_right q s.prod) hprod)).resolve_left hq_nx
                rcases hq_w with ⟨w2, rfl⟩
                have hs_dvd : s.prod ∣ x * w2 := by
                  rcases hprod with ⟨r, hr⟩
                  refine ⟨r, mul_left_cancel₀ hq_p.ne_zero ?_⟩
                  calc q * (x * w2) = x * (q * w2) := by ring
                    _ = q * s.prod * r := hr
                    _ = q * (s.prod * r) := by ring
                exact mul_dvd_mul_left q (ihs w2 (fun p hp => hM p (Multiset.mem_cons_of_mem hp)) hs_dvd)
            rcases UniqueFactorizationMonoid.factors_prod hy0 with ⟨u, hu⟩
            have hM_dvd : (UniqueFactorizationMonoid.factors y).prod ∣ z1 :=
              hfac_dvd _ z1 (fun q hq =>
                let hq_irr := UniqueFactorizationMonoid.irreducible_of_factor q hq
                let hq_p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
                ⟨hq_p, fun hqx => hdisj q hq_p hqx (dvd_trans (Multiset.dvd_prod hq)
                  (UniqueFactorizationMonoid.factors_prod hy0).dvd)⟩)
                (dvd_trans (UniqueFactorizationMonoid.factors_prod hy0).dvd hyz)
            rw [← hu]
            exact Units.mul_right_dvd.mpr hM_dvd
          exact mul_dvd_mul_left x hyz1
        refine hstep (a ^ e_fn a) (∏ p ∈ t, p ^ e_fn p) (C.term l) (quotCircuit_term_ne_zero C l)
            hd1 hd2 fun q hq_p hqa hqt => ?_
        have hq_a : q ∣ a := hq_p.dvd_of_dvd_pow hqa
        rcases hq_p.exists_mem_finset_dvd hqt with ⟨p, hpt, hqp⟩
        have hq_p2 : q ∣ p := hq_p.dvd_of_dvd_pow hqp
        have hne : a ≠ p := fun h => ha (h ▸ hpt)
        have hunit := hcop_pair a haF p (htF hpt) hne q hqa hqp
        exact hq_p.not_isUnit hunit
    exact hmul_dvd ℱ (Finset.Subset.refl _)
  have hG_dvd_i : G_ij ∣ C.term i := hG_dvd_of_le i mij fun p hp => by
    have hfin : emultiplicity p (C.term i) ≠ ⊤ := by
      rw [(FiniteMultiplicity.of_not_isUnit (hℱ_sub p hp).1.not_isUnit (quotCircuit_term_ne_zero C i)).emultiplicity_eq_multiplicity]
      exact ENat.natCast_ne_top _
    have h1 : mij p ≤ ei p := min_le_left _ _
    calc (mij p : ENat) ≤ (ei p : ENat) := Nat.cast_le.mpr h1
      _ = emultiplicity p (C.term i) := ENat.natCast_toNat hfin
  have hG_dvd_j : G_ij ∣ C.term j := hG_dvd_of_le j mij fun p hp => by
    have hfin : emultiplicity p (C.term j) ≠ ⊤ := by
      rw [(FiniteMultiplicity.of_not_isUnit (hℱ_sub p hp).1.not_isUnit (quotCircuit_term_ne_zero C j)).emultiplicity_eq_multiplicity]
      exact ENat.natCast_ne_top _
    have h1 : mij p ≤ ej p := min_le_right _ _
    calc (mij p : ENat) ≤ (ej p : ENat) := Nat.cast_le.mpr h1
      _ = emultiplicity p (C.term j) := ENat.natCast_toNat hfin
  rcases hG_dvd_i with ⟨Ai, hAi_eq⟩
  rcases hG_dvd_j with ⟨Aj, hAj_eq⟩
  have hG_ne : G_ij ≠ 0 := fun h0 => quotCircuit_term_ne_zero C i (by rw [hAi_eq, h0, zero_mul])
  have hAi_ne : Ai ≠ 0 := fun h0 => quotCircuit_term_ne_zero C i (by rw [hAi_eq, h0, mul_zero])
  have hAj_ne : Aj ≠ 0 := fun h0 => quotCircuit_term_ne_zero C j (by rw [hAj_eq, h0, mul_zero])
  -- Both `Ai` and `Aj` lie in `W.subalgebra` (all their irreducible factors lie in `symmDiffSet ⊆ W.subalgebra`).
  have hA_in_W : ∀ (A : U.quotRing) (l : Fin k), l = i ∨ l = j → C.term l = G_ij * A → A ≠ 0 →
      A ∈ W.subalgebra := by
    intro A l hl hEq hAne
    rcases UniqueFactorizationMonoid.factors_prod hAne with ⟨u, hu⟩
    rw [← hu]
    rcases (isUnit_quotRing_iff U u.val).mp u.isUnit with ⟨c, _, hc⟩
    rw [← hc]
    refine W.subalgebra.mul_mem ?_ (W.subalgebra.algebraMap_mem c)
    refine Subalgebra.multiset_prod_mem W.subalgebra fun q hq => ?_
    have hq_irr : Irreducible q := UniqueFactorizationMonoid.irreducible_of_factor q hq
    have hq_A : q ∣ A := dvd_trans (Multiset.dvd_prod hq) (UniqueFactorizationMonoid.factors_prod hAne).dvd
    have hq_tl : q ∣ C.term l := dvd_trans hq_A (hEq ▸ dvd_mul_left A G_ij)
    rcases hℱ_cov q ⟨hq_irr, l, hq_tl⟩ with ⟨p, hpF, hqp⟩
    have hp_A : p ∣ A := hqp.symm.dvd.trans hq_A
    -- `emultiplicity p (C.term l) ≥ mij p + 1`, so `ei p ≠ ej p`, hence `p ∈ symmDiffSet (C.term i) (C.term j)`.
    have hp_G : p ^ mij p ∣ G_ij := Finset.dvd_prod_of_mem (fun r => r ^ mij r) hpF
    have hp_pow : p ^ (mij p + 1) ∣ C.term l := by
      rw [hEq, pow_succ]
      exact mul_dvd_mul hp_G hp_A
    have hp_em : ((mij p + 1 : ℕ) : ENat) ≤ emultiplicity p (C.term l) :=
      pow_dvd_iff_le_emultiplicity.mp hp_pow
    have hfin_i : emultiplicity p (C.term i) ≠ ⊤ := by
      rw [(FiniteMultiplicity.of_not_isUnit (hℱ_sub p hpF).1.not_isUnit (quotCircuit_term_ne_zero C i)).emultiplicity_eq_multiplicity]
      exact ENat.natCast_ne_top _
    have hfin_j : emultiplicity p (C.term j) ≠ ⊤ := by
      rw [(FiniteMultiplicity.of_not_isUnit (hℱ_sub p hpF).1.not_isUnit (quotCircuit_term_ne_zero C j)).emultiplicity_eq_multiplicity]
      exact ENat.natCast_ne_top _
    have hne_em : emultiplicity p (C.term i) ≠ emultiplicity p (C.term j) := by
      intro heq_em
      have h1 : ei p = ej p := congrArg ENat.toNat heq_em
      have hm_eq : mij p = ei p := by simp [mij, h1]
      rcases hl with rfl | rfl
      · rw [← ENat.natCast_toNat hfin_i] at hp_em
        have : mij p + 1 ≤ ei p := Nat.cast_le.mp hp_em
        omega
      · rw [← ENat.natCast_toNat hfin_j] at hp_em
        have : mij p + 1 ≤ ej p := Nat.cast_le.mp hp_em
        omega
    have hp_sd : p ∈ symmDiffSet (C.term i) (C.term j) := by
      refine ⟨(hℱ_sub p hpF).1, mij p + 1, ?_⟩
      rcases hl with rfl | rfl
      · intro hiff
        have h2 : p ^ (mij p + 1) ∣ C.term j := hiff.mp hp_pow
        have h2e : ((mij p + 1 : ℕ) : ENat) ≤ emultiplicity p (C.term j) :=
          pow_dvd_iff_le_emultiplicity.mp h2
        rw [← ENat.natCast_toNat hfin_i] at hp_em
        rw [← ENat.natCast_toNat hfin_j] at h2e
        have h1' : mij p + 1 ≤ ei p := Nat.cast_le.mp hp_em
        have h2' : mij p + 1 ≤ ej p := Nat.cast_le.mp h2e
        have : mij p = min (ei p) (ej p) := rfl
        omega
      · intro hiff
        have h1 : p ^ (mij p + 1) ∣ C.term i := hiff.mpr hp_pow
        have h1e : ((mij p + 1 : ℕ) : ENat) ≤ emultiplicity p (C.term i) :=
          pow_dvd_iff_le_emultiplicity.mp h1
        rw [← ENat.natCast_toNat hfin_i] at h1e
        rw [← ENat.natCast_toNat hfin_j] at hp_em
        have h1' : mij p + 1 ≤ ei p := Nat.cast_le.mp h1e
        have h2' : mij p + 1 ≤ ej p := Nat.cast_le.mp hp_em
        have : mij p = min (ei p) (ej p) := rfl
        omega
    have hpW : p ∈ W.subalgebra := hDiff hp_sd
    rcases hqp.symm with ⟨uq, huq⟩
    rcases (isUnit_quotRing_iff U uq.val).mp uq.isUnit with ⟨cq, _, hcq⟩
    rw [← huq, ← hcq]
    exact W.subalgebra.mul_mem hpW (W.subalgebra.algebraMap_mem cq)
  have hAi_W : Ai ∈ W.subalgebra := hA_in_W Ai i (Or.inl rfl) hAi_eq hAi_ne
  have hAj_W : Aj ∈ W.subalgebra := hA_in_W Aj j (Or.inr rfl) hAj_eq hAj_ne
  -- Common degree `dG` of `G_ij` and `dA = D_all - dG` of `Ai` and `Aj`.
  rcases isQuotForm_of_dvd U (hD_all i) (quotCircuit_term_ne_zero C i)
      (hAi_eq ▸ dvd_mul_right G_ij Ai) with ⟨dG, hdG_le, hG_hom⟩
  have hAi_hom : IsQuotForm U (D_all - dG) Ai :=
    isQuotForm_of_mul_homog U hG_hom (hAi_eq ▸ quotCircuit_term_ne_zero C i)
      (by rw [Nat.add_sub_of_le hdG_le, ← hAi_eq]; exact hD_all i)
  have hAj_hom : IsQuotForm U (D_all - dG) Aj :=
    isQuotForm_of_mul_homog U hG_hom (hAj_eq ▸ quotCircuit_term_ne_zero C j)
      (by rw [Nat.add_sub_of_le hdG_le, ← hAj_eq]; exact hD_all j)
  -- List of degree-`≤ d` factors whose product is `G_ij`.
  let G_list : List U.quotRing := ℱ.toList.flatMap fun p => List.replicate (mij p) p
  have hG_list_prod : G_list.prod = G_ij := by
    have h1 : ∀ S : List U.quotRing, (S.flatMap fun p => List.replicate (mij p) p).prod =
        (S.map fun p => p ^ mij p).prod := by
      intro S
      induction S with
      | nil => simp
      | cons a t ih => simp [List.flatMap_cons, List.prod_append, List.prod_replicate, ih]
    rw [h1]
    dsimp only [G_ij]
    rw [Finset.prod_eq_multiset_prod, ← Finset.coe_toList ℱ, Multiset.map_coe, Multiset.prod_coe]
  have hG_list_hom : ∀ p ∈ G_list, ∃ dp, dp ≤ d ∧ IsQuotForm U dp p := by
    intro p hp
    rcases List.mem_flatMap.mp hp with ⟨r, hr, hpr⟩
    rw [List.mem_replicate.mp hpr |>.2]
    rcases quotCircuit_irred_homog C (hℱ_sub r (Finset.mem_toList.mp hr)) with ⟨dr, _, hdrd, hrhom⟩
    exact ⟨dr, hdrd, hrhom⟩
  -- Build the good `ForGeneral` locus and apply `general_quotient_span_lift`.
  have hGood := forGeneral_circuit_good hN hd hde hOS24 hB b hW_reg C hMin ℱ hℱ_sub hℱ_na
  refine general_quotient_span_lift hN hd hde hOS24 hB b hW_B C ℱ hℱ_sub hℱ_span ?_
  rcases hGood with ⟨g, hg, hα⟩
  refine ⟨g, hg, fun α hαg => ?_⟩
  rcases hα α hαg with ⟨hSub_ne, hℱ_ne, hCop⟩
  refine ⟨hℱ_ne, ?_⟩
  have hα_props := hOS3a K N e m hN he B hB U W b hW_B α
  have : IsDomain (gradedQuotSpace U b α).quotRing := (hB.2 K (N + 1) (by omega) _ hα_props.1).2.1
  have : UniqueFactorizationMonoid (gradedQuotSpace U b α).quotRing :=
    (hB.2 K (N + 1) (by omega) _ hα_props.1).2.2.1
  let φ := gradedQuotMap U b α
  let y := gradedQuotVar U b α
  rcases gradedQuotMap_mem_subalgebra_eq_pow U b α hAi_W hAi_hom with ⟨ci, hci⟩
  rcases gradedQuotMap_mem_subalgebra_eq_pow U b α hAj_W hAj_hom with ⟨cj, hcj⟩
  have hmerged_eq : φ (C.term i) + φ (C.term j) =
      algebraMap K _ (ci + cj) * y ^ (D_all - dG) * φ G_ij := by
    rw [hAi_eq, hAj_eq, map_mul, map_mul, hci, hcj, map_add]; ring
  have hmerged_ne : φ (C.term i) + φ (C.term j) ≠ 0 := by
    have hS : ({i, j} : Finset (Fin k)).Nonempty := ⟨i, by simp⟩
    have hSu : ({i, j} : Finset (Fin k)) ≠ Finset.univ := by
      intro heq
      have hcard := congrArg Finset.card heq
      rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    simpa [Finset.sum_pair hij] using hSub_ne {i, j} hS hSu
  have hcij_ne : ci + cj ≠ 0 := by
    intro h0; rw [h0, map_zero, zero_mul, zero_mul] at hmerged_eq; exact hmerged_ne hmerged_eq
  have hy_ne : y ≠ 0 := hα_props.2.2.1.ne_zero
  -- Index equivalence between `Fin (k - 1)` and `{0} ∪ (Fin k \ {i, j})`.
  let rest : Finset (Fin k) := (Finset.univ.erase i).erase j
  have hrest_card : rest.card = k - 2 := by
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega
  let eRest : Fin (k - 2) ≃ rest := (Fintype.equivFinOfCardEq (by simp [hrest_card])).symm
  let mergedFactors : List (gradedQuotSpace U b α).quotRing :=
    algebraMap K _ (ci + cj) :: (List.replicate (D_all - dG) y ++ G_list.map φ)
  have hmerged_prod : mergedFactors.prod = φ (C.term i) + φ (C.term j) := by
    simp only [mergedFactors, List.prod_cons, List.prod_append, List.prod_replicate,
      ← map_list_prod, hG_list_prod, hmerged_eq, mul_assoc]
  let C₀ : QuotCircuit (gradedQuotSpace U b α) (k - 1) d :=
    { factors := fun t =>
        if ht : t.val = 0 then mergedFactors
        else (C.factors (eRest ⟨t.val - 1, by omega⟩).val).map φ
      factor_ne_zero := fun t p hp => by
        split_ifs at hp with ht
        · rcases List.mem_cons.mp hp with rfl | hp'
          · intro h0
            exact hcij_ne (algebraMap_quotRing_injective _ (h0.trans (map_zero _).symm))
          · rcases List.mem_append.mp hp' with hpy | hpg
            · rw [(List.mem_replicate.mp hpy).2]; exact hy_ne
            · rcases List.mem_map.mp hpg with ⟨r, hr, rfl⟩
              rcases List.mem_flatMap.mp hr with ⟨q, hq, hqr⟩
              rw [(List.mem_replicate.mp hqr).2]
              exact hℱ_ne q (Finset.mem_toList.mp hq)
        · rcases List.mem_map.mp hp with ⟨r, hr, rfl⟩
          intro h0
          have hterm0 : φ (C.term (eRest ⟨t.val - 1, by omega⟩).val) = 0 := by
            rw [QuotCircuit.term, map_list_prod]
            exact List.prod_eq_zero (List.mem_map.mpr ⟨r, hr, h0⟩)
          have h1 := hSub_ne {(eRest ⟨t.val - 1, by omega⟩).val} (Finset.singleton_nonempty _)
            (fun heq => by
              have hc := congrArg Finset.card heq
              simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hc; omega)
          simp only [Finset.sum_singleton] at h1
          exact h1 hterm0
      factor_homog := fun t p hp => by
        split_ifs at hp with ht
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨0, Nat.zero_le d, (isQuotForm_zero_iff _ _).mpr ⟨ci + cj, rfl⟩⟩
          · rcases List.mem_append.mp hp' with hpy | hpg
            · rw [(List.mem_replicate.mp hpy).2]; exact ⟨1, hd, gradedQuotVar_isQuotForm U b α⟩
            · rcases List.mem_map.mp hpg with ⟨r, hr, rfl⟩
              rcases hG_list_hom r hr with ⟨dr, hdr, hrhom⟩
              exact ⟨dr, hdr, gradedQuotMap_isQuotForm b α hrhom⟩
        · rcases List.mem_map.mp hp with ⟨r, hr, rfl⟩
          rcases C.factor_homog _ r hr with ⟨dr, hdr, hrhom⟩
          exact ⟨dr, hdr, gradedQuotMap_isQuotForm b α hrhom⟩ }
  have hC₀_term0 : C₀.term ⟨0, by omega⟩ = φ (C.term i) + φ (C.term j) := by
    simp [C₀, QuotCircuit.term, hmerged_prod]
  have hC₀_term_pos : ∀ (t : Fin (k - 1)) (ht : t.val ≠ 0),
      C₀.term t = φ (C.term (eRest ⟨t.val - 1, by omega⟩).val) := fun t ht => by
    simp [C₀, QuotCircuit.term, ht, map_list_prod]
  -- Map any `T : Finset (Fin (k - 1))` to `liftS T : Finset (Fin k)` preserving sum.
  let liftS (T : Finset (Fin (k - 1))) : Finset (Fin k) :=
    (if (⟨0, by omega⟩ : Fin (k - 1)) ∈ T then ({i, j} : Finset (Fin k)) else ∅) ∪
    (T.filter fun t => t.val ≠ 0).attach.image (fun ⟨t, ht⟩ =>
      (eRest ⟨t.val - 1, by have := (Finset.mem_filter.mp ht).2; omega⟩).val)
  have hliftS_sum : ∀ T : Finset (Fin (k - 1)),
      ∑ l ∈ liftS T, φ (C.term l) = ∑ t ∈ T, C₀.term t := by
    intro T
    let A := if (⟨0, by omega⟩ : Fin (k - 1)) ∈ T then ({i, j} : Finset (Fin k)) else ∅
    let B_set := (T.filter fun t => t.val ≠ 0).attach.image (fun ⟨t, ht⟩ =>
      (eRest ⟨t.val - 1, by have := (Finset.mem_filter.mp ht).2; omega⟩).val)
    have hdisj : Disjoint A B_set := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      rcases Finset.mem_image.mp hxB with ⟨⟨t, ht⟩, _, rfl⟩
      have hmem := (eRest ⟨t.val - 1, by have := (Finset.mem_filter.mp ht).2; omega⟩).property
      have hnj : _ ≠ j := (Finset.mem_erase.mp hmem).1
      have hni : _ ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1
      dsimp [A] at hxA
      split_ifs at hxA
      · rcases Finset.mem_insert.mp hxA with hxi | hxj
        · exact hni hxi
        · exact hnj (Finset.mem_singleton.mp hxj)
      · exact Finset.notMem_empty _ hxA
    change ∑ l ∈ A ∪ B_set, φ (C.term l) = ∑ t ∈ T, C₀.term t
    rw [Finset.sum_union hdisj]
    have hB_sum : ∑ l ∈ B_set, φ (C.term l) = ∑ t ∈ T.filter (fun t => t.val ≠ 0), C₀.term t := by
      dsimp only [B_set]
      rw [Finset.sum_image]
      · rw [← Finset.sum_attach (T.filter fun t => t.val ≠ 0)]
        refine Finset.sum_congr rfl fun ⟨t, ht⟩ _ => ?_
        exact (hC₀_term_pos t (Finset.mem_filter.mp ht).2).symm
      · intro x₁ _ x₂ _ heq
        rcases x₁ with ⟨t₁, ht₁⟩
        rcases x₂ with ⟨t₂, ht₂⟩
        have h1 : (⟨t₁.val - 1, by have := (Finset.mem_filter.mp ht₁).2; omega⟩ : Fin (k - 2)) =
            ⟨t₂.val - 1, by have := (Finset.mem_filter.mp ht₂).2; omega⟩ :=
          eRest.injective (Subtype.ext heq)
        have h2 : t₁.val - 1 = t₂.val - 1 := congrArg Fin.val h1
        have hne1 : t₁.val ≠ 0 := (Finset.mem_filter.mp ht₁).2
        have hne2 : t₂.val ≠ 0 := (Finset.mem_filter.mp ht₂).2
        exact Subtype.ext (Fin.ext (by dsimp only; omega))
    rw [hB_sum]
    by_cases h0T : (⟨0, by omega⟩ : Fin (k - 1)) ∈ T
    · have hA_eq : ∑ l ∈ A, φ (C.term l) = C₀.term ⟨0, by omega⟩ := by
        simp [A, h0T, Finset.sum_pair hij, hC₀_term0]
      have hfilt : T.filter (fun t => t.val ≠ 0) = T.erase ⟨0, by omega⟩ := by
        ext t; simp [Fin.ext_iff, and_comm]
      rw [hA_eq, hfilt, Finset.add_sum_erase _ _ h0T]
    · have hA_eq : ∑ l ∈ A, φ (C.term l) = 0 := by simp [A, h0T]
      have hfilt : T.filter (fun t => t.val ≠ 0) = T := by
        refine Finset.filter_true_of_mem fun t ht h0 => h0T ?_
        have : t = ⟨0, by omega⟩ := Fin.ext h0
        rwa [← this]
      rw [hA_eq, zero_add, hfilt]
  have hC₀_eval : C₀.eval = 0 := by
    rw [QuotCircuit.eval, ← hliftS_sum Finset.univ]
    have huniv : liftS Finset.univ = Finset.univ := by
      ext l
      simp only [Finset.mem_univ, iff_true, liftS, Finset.mem_union, Finset.mem_image,
        Finset.mem_attach, true_and, ↓reduceIte]
      by_cases hli : l = i
      · exact Or.inl (by simp [hli])
      · by_cases hlj : l = j
        · exact Or.inl (by simp [hlj])
        · right
          have hl_rest : l ∈ rest :=
            Finset.mem_erase.mpr ⟨hlj, Finset.mem_erase.mpr ⟨hli, Finset.mem_univ l⟩⟩
          let idx := eRest.symm ⟨l, hl_rest⟩
          refine ⟨⟨⟨idx.val + 1, by omega⟩, by simp⟩, ?_⟩
          have : (⟨idx.val + 1 - 1, by omega⟩ : Fin (k - 2)) = idx := Fin.ext (by simp)
          rw [this]
          exact congrArg Subtype.val (eRest.apply_symm_apply ⟨l, hl_rest⟩)
    rw [huniv, ← map_sum, ← QuotCircuit.eval, hEval, map_zero]
  have hC₀_min : C₀.IsMinimal := by
    intro T hT_ne hT_nu hT_sum
    rw [← hliftS_sum T] at hT_sum
    have hL_ne : (liftS T).Nonempty := by
      rcases hT_ne with ⟨t, ht⟩
      by_cases h0 : t.val = 0
      · have h0' : (⟨0, by omega⟩ : Fin (k - 1)) ∈ T := by rwa [show (⟨0, by omega⟩ : Fin (k - 1)) = t from Fin.ext h0.symm]
        exact ⟨i, Finset.mem_union_left _ (by simp [h0'])⟩
      · exact ⟨_, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨t, Finset.mem_filter.mpr ⟨ht, h0⟩⟩,
          Finset.mem_attach _ _, rfl⟩)⟩
    have hL_nu : liftS T ≠ Finset.univ := by
      intro heq
      apply hT_nu
      ext t
      simp only [Finset.mem_univ, iff_true]
      by_cases h0 : t.val = 0
      · have hi : i ∈ liftS T := heq ▸ Finset.mem_univ i
        rcases Finset.mem_union.mp hi with hiA | hiB
        · by_contra hnt
          have hnt0 : (⟨0, by omega⟩ : Fin (k - 1)) ∉ T := by
            rwa [show (⟨0, by omega⟩ : Fin (k - 1)) = t from Fin.ext h0.symm]
          simp [hnt0] at hiA
        · rcases Finset.mem_image.mp hiB with ⟨⟨t', ht'⟩, _, hti⟩
          have hmem := (eRest ⟨t'.val - 1, by have := (Finset.mem_filter.mp ht').2; omega⟩).property
          exact ((Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1 hti).elim
      · let l := (eRest ⟨t.val - 1, by omega⟩).val
        have hl : l ∈ liftS T := heq ▸ Finset.mem_univ l
        rcases Finset.mem_union.mp hl with hlA | hlB
        · have hmem := (eRest ⟨t.val - 1, by omega⟩).property
          have hnj := (Finset.mem_erase.mp hmem).1
          have hni := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1
          split_ifs at hlA
          · rcases Finset.mem_insert.mp hlA with hli | hlj
            · exact (hni hli).elim
            · exact (hnj (Finset.mem_singleton.mp hlj)).elim
          · exact (Finset.notMem_empty _ hlA).elim
        · rcases Finset.mem_image.mp hlB with ⟨⟨t', ht'⟩, _, hteq⟩
          have h1 := eRest.injective (Subtype.ext hteq)
          have h2 : t'.val - 1 = t.val - 1 := congrArg Fin.val h1
          have hne' := (Finset.mem_filter.mp ht').2
          have ht_eq : t' = t := Fin.ext (by omega)
          exact ht_eq ▸ (Finset.mem_filter.mp ht').1
    exact hSub_ne (liftS T) hL_ne hL_nu hT_sum
  rcases gcd_simplify_circuit (by omega : 2 ≤ k - 1) C₀ hC₀_min hC₀_eval with
    ⟨C', G_gcd, _, hC'_simp, hC'_min, hC'_eval, hC'_mul, _, _⟩
  rcases hInd α C' hC'_simp hC'_min hC'_eval with ⟨hC'_fd, hC'_dim⟩
  refine ⟨Submodule.span K C'.irredSet, hC'_fd, hC'_dim, fun F hF q hq_irr hqF => ?_⟩
  by_cases hqy : Associated q y
  · exact Or.inl hqy
  · right
    refine Submodule.subset_span ⟨hq_irr, ?_⟩
    have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    -- First show `¬ (q ∣ G_gcd)`.
    have hq_ngcd : ¬ (q ∣ G_gcd) := by
      intro hqg
      rcases exists_not_dvd_image_term b α C hSimple ℱ hℱ_cov hCop hF (hℱ_sub F hF).1
          hq_irr hqF hqy with ⟨l, hnl⟩
      apply hnl
      by_cases hli : l = i
      · subst hli
        have hq0 : q ∣ C₀.term ⟨0, by omega⟩ := dvd_trans hqg (hC'_mul ⟨0, by omega⟩ ▸ dvd_mul_right _ _)
        rw [hC₀_term0, hmerged_eq] at hq0
        have hu : IsUnit (algebraMap K (gradedQuotSpace U b α).quotRing (ci + cj)) :=
          (isUnit_quotRing_iff _ _).mpr ⟨ci + cj, hcij_ne, rfl⟩
        have hqG : q ∣ φ G_ij := by
          rcases hq_prime.dvd_or_dvd hq0 with hq1 | hq2
          · rcases hq_prime.dvd_or_dvd hq1 with hqu | hqy_pow
            · exact (hq_irr.not_isUnit (isUnit_of_dvd_unit hqu hu)).elim
            · have hq_y := hq_prime.dvd_of_dvd_pow hqy_pow
              exact (hqy (((hα_props.2.2.1.irreducible.dvd_iff.mp hq_y).resolve_left hq_irr.not_isUnit).symm)).elim
          · exact hq2
        exact dvd_trans hqG (by rw [hAi_eq, map_mul]; exact dvd_mul_right _ _)
      · by_cases hlj : l = j
        · subst hlj
          have hq0 : q ∣ C₀.term ⟨0, by omega⟩ := dvd_trans hqg (hC'_mul ⟨0, by omega⟩ ▸ dvd_mul_right _ _)
          rw [hC₀_term0, hmerged_eq] at hq0
          have hu : IsUnit (algebraMap K (gradedQuotSpace U b α).quotRing (ci + cj)) :=
            (isUnit_quotRing_iff _ _).mpr ⟨ci + cj, hcij_ne, rfl⟩
          have hqG : q ∣ φ G_ij := by
            rcases hq_prime.dvd_or_dvd hq0 with hq1 | hq2
            · rcases hq_prime.dvd_or_dvd hq1 with hqu | hqy_pow
              · exact (hq_irr.not_isUnit (isUnit_of_dvd_unit hqu hu)).elim
              · have hq_y := hq_prime.dvd_of_dvd_pow hqy_pow
                exact (hqy (((hα_props.2.2.1.irreducible.dvd_iff.mp hq_y).resolve_left hq_irr.not_isUnit).symm)).elim
            · exact hq2
          exact dvd_trans hqG (by rw [hAj_eq, map_mul]; exact dvd_mul_right _ _)
        · have hl_rest : l ∈ rest :=
            Finset.mem_erase.mpr ⟨hlj, Finset.mem_erase.mpr ⟨hli, Finset.mem_univ l⟩⟩
          let idx := eRest.symm ⟨l, hl_rest⟩
          let t : Fin (k - 1) := ⟨idx.val + 1, by omega⟩
          have hqt : q ∣ C₀.term t := dvd_trans hqg (hC'_mul t ▸ dvd_mul_right _ _)
          rw [hC₀_term_pos t (by simp [t])] at hqt
          have heq : (eRest ⟨t.val - 1, by omega⟩).val = l := by
            have : (⟨t.val - 1, by omega⟩ : Fin (k - 2)) = idx := Fin.ext (by simp [t])
            rw [this]
            exact congrArg Subtype.val (eRest.apply_symm_apply ⟨l, hl_rest⟩)
          rwa [heq] at hqt
    -- Now find a gate `t` of `C'` such that `q ∣ C'.term t`.
    rcases (hℱ_sub F hF).2 with ⟨l₁, hFl₁⟩
    by_cases hl1i : l₁ = i ∨ l₁ = j
    · -- Either `F ∈ symmDiffSet (C.term i) (C.term j)` (impossible since `¬ Associated q y`) or `F ∣ G_ij`.
      by_cases hFsd : F ∈ symmDiffSet (C.term i) (C.term j)
      · rcases quotCircuit_irred_homog C (hℱ_sub F hF) with ⟨dF, _, _, hF_hom⟩
        rcases gradedQuotMap_mem_subalgebra_eq_pow U b α (hDiff hFsd) hF_hom with ⟨cF, hcF⟩
        have hcF_ne : cF ≠ 0 := fun h0 => hℱ_ne F hF (by rw [hcF, h0, map_zero, zero_mul])
        exact (hqy (associated_gradedQuotVar_of_dvd_pow U b α hα_props.2.2.1 hcF_ne hq_irr (hcF ▸ hqF))).elim
      · have hFG : F ∣ G_ij := by
          have hm_pos : 1 ≤ mij F := by
            have h1_em : (1 : ENat) ≤ emultiplicity F (C.term l₁) := by
              simpa using pow_dvd_iff_le_emultiplicity.mp (by simpa using hFl₁ : F ^ 1 ∣ C.term l₁)
            have hfin_i : emultiplicity F (C.term i) ≠ ⊤ := by
              rw [(FiniteMultiplicity.of_not_isUnit (hℱ_sub F hF).1.not_isUnit (quotCircuit_term_ne_zero C i)).emultiplicity_eq_multiplicity]
              exact ENat.natCast_ne_top _
            have hfin_j : emultiplicity F (C.term j) ≠ ⊤ := by
              rw [(FiniteMultiplicity.of_not_isUnit (hℱ_sub F hF).1.not_isUnit (quotCircuit_term_ne_zero C j)).emultiplicity_eq_multiplicity]
              exact ENat.natCast_ne_top _
            have heq_ij : emultiplicity F (C.term i) = emultiplicity F (C.term j) := by
              by_contra hne
              apply hFsd
              refine ⟨(hℱ_sub F hF).1, ?_⟩
              by_cases hlt : ei F < ej F
              · refine ⟨ej F, fun hiff => ?_⟩
                have h2 : F ^ ej F ∣ C.term j := pow_dvd_iff_le_emultiplicity.mpr (by rw [ENat.natCast_toNat hfin_j])
                have h1 := pow_dvd_iff_le_emultiplicity.mp (hiff.mpr h2)
                rw [← ENat.natCast_toNat hfin_i] at h1
                have : ej F ≤ ei F := Nat.cast_le.mp h1
                omega
              · have hgt : ej F < ei F := by
                  have hne_nat : ei F ≠ ej F := fun h => hne (by
                    rw [← ENat.natCast_toNat hfin_i, ← ENat.natCast_toNat hfin_j]
                    exact congrArg Nat.cast h)
                  omega
                refine ⟨ei F, fun hiff => ?_⟩
                have h1 : F ^ ei F ∣ C.term i := pow_dvd_iff_le_emultiplicity.mpr (by rw [ENat.natCast_toNat hfin_i])
                have h2 := pow_dvd_iff_le_emultiplicity.mp (hiff.mp h1)
                rw [← ENat.natCast_toNat hfin_j] at h2
                have : ei F ≤ ej F := Nat.cast_le.mp h2
                omega
            have h1_i : 1 ≤ ei F := by
              rcases hl1i with rfl | rfl
              · rw [← ENat.natCast_toNat hfin_i] at h1_em; exact Nat.cast_le.mp h1_em
              · rw [← heq_ij, ← ENat.natCast_toNat hfin_i] at h1_em; exact Nat.cast_le.mp h1_em
            have h1_j : 1 ≤ ej F := by
              have : ei F = ej F := congrArg ENat.toNat heq_ij
              omega
            exact le_min h1_i h1_j
          exact dvd_trans (dvd_pow_self F (by omega)) (Finset.dvd_prod_of_mem (fun r => r ^ mij r) hF)
        have hq0 : q ∣ C₀.term ⟨0, by omega⟩ := by
          rw [hC₀_term0, hmerged_eq]
          exact dvd_mul_of_dvd_right (dvd_trans hqF (map_dvd φ hFG)) _
        rw [← hC'_mul ⟨0, by omega⟩] at hq0
        exact ⟨⟨0, by omega⟩, (hq_prime.dvd_or_dvd hq0).resolve_left hq_ngcd⟩
    · push Not at hl1i
      have hl_rest : l₁ ∈ rest :=
        Finset.mem_erase.mpr ⟨hl1i.2, Finset.mem_erase.mpr ⟨hl1i.1, Finset.mem_univ l₁⟩⟩
      let idx := eRest.symm ⟨l₁, hl_rest⟩
      let t : Fin (k - 1) := ⟨idx.val + 1, by omega⟩
      have hqt : q ∣ C₀.term t := by
        rw [hC₀_term_pos t (by simp [t])]
        have heq : (eRest ⟨t.val - 1, by omega⟩).val = l₁ := by
          have : (⟨t.val - 1, by omega⟩ : Fin (k - 2)) = idx := Fin.ext (by simp [t])
          rw [this]
          exact congrArg Subtype.val (eRest.apply_symm_apply ⟨l₁, hl_rest⟩)
        rw [heq]
        exact dvd_trans hqF (map_dvd φ hFl₁)
      rw [← hC'_mul t] at hqt
      exact ⟨t, (hq_prime.dvd_or_dvd hqt).resolve_left hq_ngcd⟩

/-- **Lemma 3.5(ii-a) + (iii) (Degree Drop via General Quotient)**: If `d ≥ 2` and `badSet W C = ∅`
for a `G`-lifted-strong `W`, then a `𝒯(k, d - 1)` bound `D'` lifts to a bound on `C.irredSet`. -/
theorem general_quotient_degree_drop {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e k d m D' : ℕ} (hN : 1 ≤ N) (hk : 2 ≤ k) (hd : 2 ≤ d) (hde : d ≤ e)
    (hOS24 : OS24Theorem) (hGOS : GOSTheorem)
    {B G : StrengthFn e} (hB : IsAHSufficient e B) (hG : IsAscending G) (hBG : strengthLe B G)
    {U : GradedSubspace K N e} {W : QuotGradedSubspace U} (b : BasisLift W m)
    (hW : W.IsLiftedStrong (strengthMax G (regH (strengthTrans B (degBasisVec e 1)) (vecLeDeg e d 2))))
    (C : QuotCircuit U k d) (hSimple : C.IsSimple) (hMin : C.IsMinimal) (hEval : C.eval = 0)
    (hBadEmpty : badSet W C = ∅)
    (hInd : ∀ (α : Fin m → K) (C' : QuotCircuit (gradedQuotSpace U b α) k (d - 1)),
      C'.IsSimple → C'.IsMinimal → C'.eval = 0 →
      FiniteDimensional K (Submodule.span K C'.irredSet) ∧
      Module.finrank K (Submodule.span K C'.irredSet) ≤ D') :
    FiniteDimensional K (Submodule.span K C.irredSet) ∧
    Module.finrank K (Submodule.span K C.irredSet) ≤
      d ^ 2 * (1 + d) ^ (2 * m + 2) * ((D' + d + 1).choose d) *
        (∏ l : Fin e, (l.val + 1) ^ (U.dimSeq l)) *
        (∏ l : Fin m, ((b.deg l).val + 1)) := by
  classical
  have hd1 : 1 ≤ d := by omega
  have he : 1 ≤ e := le_trans hd1 hde
  let B₁ : StrengthFn e := strengthTrans B (degBasisVec e 1)
  have hB₁_asc : IsAscending B₁ := isAscending_strengthTrans hB.1 (degBasisVec e 1)
  have hBB₁ : strengthLe B B₁ := fun δ l => hB.1 δ (vecAdd δ (degBasisVec e 1)) (vecLe_add_left _ _) l
  have hReg := regPair_spec hB₁_asc (vecLeDeg e d 2)
  have hW_reg : W.IsLiftedStrong (regH B₁ (vecLeDeg e d 2)) :=
    quotGradedSubspace_isLiftedStrong_mono (fun _ _ => le_max_right _ _) hW
  have hW_B : W.IsLiftedStrong B :=
    quotGradedSubspace_isLiftedStrong_mono hBB₁ (quotGradedSubspace_isLiftedStrong_mono hReg.2.2.2.1 hW_reg)
  have hU_strong : U.IsStrong B := isStrong_of_isLiftedStrong_pd hB.1 hW_B
  have : IsDomain U.quotRing := (hB.2 K N hN U hU_strong).2.1
  have : UniqueFactorizationMonoid U.quotRing := (hB.2 K N hN U hU_strong).2.2.1
  rcases exists_irred_finset_reps_pd C with ⟨ℱ, hℱ_sub, hℱ_na, hℱ_cov, hℱ_span⟩
  rcases hOS24.2 with ⟨_, _, _, _, _, hOS3a, _, _⟩
  -- For every `F ∈ ℱ`, for Zariski-general `α`, every irreducible divisor of `φ α F` has degree `≤ d - 1`.
  have hDrop_each : ∀ F ∈ ℱ, ForGeneral K m fun α =>
      ∀ q, Irreducible q → q ∣ gradedQuotMap U b α F →
        ∃ dq, dq ≤ d - 1 ∧ IsQuotForm (gradedQuotSpace U b α) dq q := by
    intro F hF
    rcases quotCircuit_irred_homog C (hℱ_sub F hF) with ⟨dF, hdF1, hdFd, hF_hom⟩
    by_cases hlt : dF ≤ d - 1
    · rcases forGeneral_gradedQuotMap_ne_zero_pd hN he hB b hW_B (hℱ_sub F hF).1.ne_zero with ⟨g, hg, hα⟩
      refine ⟨g, hg, fun α hαg q _ hqF => ?_⟩
      have hα_s := (hOS3a K N e m hN he B hB U W b hW_B α).1
      have : IsDomain (gradedQuotSpace U b α).quotRing := (hB.2 K (N + 1) (by omega) _ hα_s).2.1
      rcases isQuotForm_of_dvd (gradedQuotSpace U b α) (gradedQuotMap_isQuotForm b α hF_hom)
          (hα α hαg) hqF with ⟨dq, hdq, hq_hom⟩
      exact ⟨dq, le_trans hdq hlt, hq_hom⟩
    · have hdF_eq : dF = d := by omega
      subst dF
      by_cases hFid : F ∈ W.ideal
      · rcases forGeneral_gradedQuotMap_ne_zero_pd hN he hB b hW_B (hℱ_sub F hF).1.ne_zero with ⟨g, hg, hα⟩
        refine ⟨g, hg, fun α hαg q hq_irr hqF => ?_⟩
        have hα_s := (hOS3a K N e m hN he B hB U W b hW_B α).1
        have : IsDomain (gradedQuotSpace U b α).quotRing := (hB.2 K (N + 1) (by omega) _ hα_s).2.1
        have : UniqueFactorizationMonoid (gradedQuotSpace U b α).quotRing :=
          (hB.2 K (N + 1) (by omega) _ hα_s).2.2.1
        rcases gradedQuotVar_dvd_of_mem_ideal U b α hFid with ⟨R, hR⟩
        have hR_hom : IsQuotForm (gradedQuotSpace U b α) (d - 1) R :=
          isQuotForm_of_mul_homog (gradedQuotSpace U b α) (gradedQuotVar_isQuotForm U b α)
            (hR ▸ hα α hαg) (by rw [Nat.add_sub_of_le (by omega : 1 ≤ d), ← hR]; exact gradedQuotMap_isQuotForm b α hF_hom)
        have hR_ne : R ≠ 0 := fun h0 => hα α hαg (by rw [hR, h0, mul_zero])
        have hq_p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
        rw [hR] at hqF
        rcases hq_p.dvd_or_dvd hqF with hqy | hqR
        · have hy_ne : gradedQuotVar U b α ≠ 0 := (hOS3a K N e m hN he B hB U W b hW_B α).2.2.1.ne_zero
          rcases isQuotForm_of_dvd (gradedQuotSpace U b α) (gradedQuotVar_isQuotForm U b α) hy_ne hqy with ⟨dq, hdq, hq_hom⟩
          exact ⟨dq, by omega, hq_hom⟩
        · exact isQuotForm_of_dvd (gradedQuotSpace U b α) hR_hom hR_ne hqR
      · -- `F ∉ W.ideal`, `badSet W C = ∅` ⇒ `¬ IsAbsIrredOver W F` ⇒ `ForGeneral` reducible by `GOSTheorem (3)`.
        have hnotAbs : ¬ IsAbsIrredOver W F := fun hAbs => by
          have : F ∈ badSet W C := ⟨hℱ_sub F hF, hF_hom, hAbs⟩
          rw [hBadEmpty] at this; exact this
        have hnotSub : F ∉ W.subalgebra := fun hsub =>
          hFid (mem_ideal_of_mem_subalgebra_pos_deg hd1 hF_hom hsub)
        -- Build a `B`-hull `V' = W ⊔ X'` containing `F`.
        let X : QuotGradedSubspace U :=
          { piece := fun i => if i.val + 1 = d then Submodule.span K ({F} : Set U.quotRing) else ⊥
            isQuotForm := fun i r hr => by
              split_ifs at hr with hi
              · rw [hi]; rw [Submodule.mem_span_singleton] at hr
                rcases hr with ⟨c, rfl⟩; exact isQuotForm_smul c hF_hom
              · rw [Submodule.mem_bot] at hr; subst hr; exact isQuotForm_zero U _ }
        have hX_dim : vecLe X.dimSeq (vecLeDeg e d 2) := by
          intro i
          change Module.finrank K (X.piece i) ≤ if i.val + 1 ≤ d then 2 else 0
          split_ifs with hid
          · have hle : X.piece i ≤ Submodule.span K ({F} : Set U.quotRing) := by
              dsimp [X]; split_ifs
              · exact le_rfl
              · exact bot_le
            have : FiniteDimensional K (Submodule.span K ({F} : Set U.quotRing)) :=
              FiniteDimensional.span_of_finite K (Set.finite_singleton F)
            exact le_trans (Submodule.finrank_mono hle)
              (le_trans (finrank_span_le_card ({F} : Set U.quotRing)) (by simp))
          · have hbot : X.piece i = ⊥ := by
              dsimp [X]
              have h1 : i.val + 1 ≠ d := by omega
              simp [h1]
            rw [hbot, finrank_bot]
        rcases hReg.2.2.2.2 K N hN U W X hW_reg hX_dim with ⟨X', hDisj, hV'_strong, hSub_alg, _, _, _⟩
        let V' : QuotGradedSubspace U := W.sup X'
        have hW_le_V' : W.Le V' := fun i => le_sup_left
        have hV'_B : V'.IsLiftedStrong B := quotGradedSubspace_isLiftedStrong_mono hBB₁ hV'_strong
        have hF_V' : F ∈ V'.subalgebra := by
          refine hSub_alg (Algebra.subset_adjoin (Submodule.mem_iSup_of_mem ⟨d - 1, by omega⟩ ?_))
          exact Submodule.mem_sup_right (by
            have h1 : (⟨d - 1, by omega⟩ : Fin e).val + 1 = d := by dsimp; omega
            simp [X, h1, Submodule.mem_span_singleton_self])
        rcases exists_basisLift U X' with ⟨r, bX, _⟩
        let v : Fin r → U.quotRing := fun j => U.quotMap (bX.poly j)
        have hv_mem : ∀ j, v j ∈ V'.piece (bX.deg j) := fun j => Submodule.mem_sup_right (bX.mem_piece j)
        have hv_li : LinearIndependent K (Sum.elim (fun i => U.quotMap (b.poly i)) v) := by
          have hdisj_sub : Submodule.span K (Set.range (fun i => U.quotMap (b.poly i))) ⊓
              Submodule.span K (Set.range v) = ⊥ := by
            rw [b.span_eq, bX.span_eq]; exact disjoint_toSubmodule_of_disjoint hDisj
          exact LinearIndependent.sum_type b.linIndep bX.linIndep (disjoint_iff.mpr hdisj_sub)
        have hv_span : Submodule.span K (Set.range (Sum.elim (fun i => U.quotMap (b.poly i)) v)) = V'.toSubmodule := by
          rw [Set.Sum.elim_range, Submodule.span_union, b.span_eq, bX.span_eq]
          simp only [V', QuotGradedSubspace.toSubmodule, QuotGradedSubspace.sup, iSup_sup_eq]
        have hV'_range : V'.subalgebra =
            (MvPolynomial.aeval (R := K) (Sum.elim (fun i => U.quotMap (b.poly i)) v)).range := by
          rw [QuotGradedSubspace.subalgebra, ← hv_span, Algebra.adjoin_span, MvPolynomial.aeval_range]
        rcases hV'_range ▸ hF_V' with ⟨P_rep, hP_rep_raw⟩
        have hP_rep : MvPolynomial.aeval (Sum.elim (fun i => U.quotMap (b.poly i)) v) P_rep = F := hP_rep_raw
        have hnotAbsFrac : ¬ IsAbsIrredOverFrac P_rep := fun hAbsF =>
          hnotAbs ((isAbsIrredOver_iff_hull hN hd1 hde hGOS hB b hW_le_V' hV'_B v bX.deg
            hv_mem hv_li hv_span hF_hom hFid P_rep hP_rep).mpr hAbsF)
        have hRed : ForGeneral K m fun α => ¬ Irreducible (gradedQuotMap U b α F) :=
          ((hGOS.2.2.1 K N e m d hN he hd1 hde B hB U W b hW_B F hF_hom).2.2.2
            V' r v bX.deg P_rep hW_le_V' hV'_B hv_mem hv_li hv_span hP_rep).1 hnotSub hnotAbsFrac
        have hNe : ForGeneral K m fun α => gradedQuotMap U b α F ≠ 0 :=
          forGeneral_gradedQuotMap_ne_zero_pd hN he hB b hW_B (hℱ_sub F hF).1.ne_zero
        rcases forGeneral_and hNe hRed with ⟨g, hg, hα⟩
        refine ⟨g, hg, fun α hαg q hq_irr hqF => ?_⟩
        rcases hα α hαg with ⟨hφ_ne, hφ_red⟩
        have hα_s := (hOS3a K N e m hN he B hB U W b hW_B α).1
        have : IsDomain (gradedQuotSpace U b α).quotRing := (hB.2 K (N + 1) (by omega) _ hα_s).2.1
        have : UniqueFactorizationMonoid (gradedQuotSpace U b α).quotRing :=
          (hB.2 K (N + 1) (by omega) _ hα_s).2.2.1
        have hφ_hom := gradedQuotMap_isQuotForm b α hF_hom
        have hφ_nu : ¬ IsUnit (gradedQuotMap U b α F) := fun hu => by
          rcases (isUnit_quotRing_iff _ _).mp hu with ⟨c, _, hc⟩
          have h0 : IsQuotForm (gradedQuotSpace U b α) 0 (gradedQuotMap U b α F) :=
            (isQuotForm_zero_iff _ _).mpr ⟨c, hc⟩
          exact hφ_ne (isQuotForm_eq_zero_of_ne _ (by omega) hφ_hom h0)
        have hfact : ∃ A B_f, gradedQuotMap U b α F = A * B_f ∧ ¬ IsUnit A ∧ ¬ IsUnit B_f := by
          by_contra hall
          push Not at hall
          exact hφ_red ⟨hφ_nu, fun A B_f hEq => by
            by_cases hA : IsUnit A
            · exact Or.inl hA
            · exact Or.inr (hall A B_f hEq hA)⟩
        rcases hfact with ⟨A, B_f, hAB, hAnu, hBnu⟩
        have hA_ne : A ≠ 0 := fun h0 => hφ_ne (by rw [hAB, h0, zero_mul])
        have hB_ne : B_f ≠ 0 := fun h0 => hφ_ne (by rw [hAB, h0, mul_zero])
        rcases isQuotForm_of_dvd (gradedQuotSpace U b α) hφ_hom hφ_ne (hAB ▸ dvd_mul_right A B_f) with ⟨dA, hdAd, hA_hom⟩
        have hdA1 : 1 ≤ dA := isQuotForm_ne_zero_of_not_isUnit _ hA_hom hA_ne hAnu
        have hB_hom : IsQuotForm (gradedQuotSpace U b α) (d - dA) B_f :=
          isQuotForm_of_mul_homog _ hA_hom (hAB ▸ hφ_ne) (by rwa [Nat.add_sub_of_le hdAd, ← hAB])
        have hdB1 : 1 ≤ d - dA := isQuotForm_ne_zero_of_not_isUnit _ hB_hom hB_ne hBnu
        have hq_p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
        rw [hAB] at hqF
        rcases hq_p.dvd_or_dvd hqF with hqA | hqB
        · rcases isQuotForm_of_dvd _ hA_hom hA_ne hqA with ⟨dq, hdq, hq_hom⟩
          exact ⟨dq, by omega, hq_hom⟩
        · rcases isQuotForm_of_dvd _ hB_hom hB_ne hqB with ⟨dq, hdq, hq_hom⟩
          exact ⟨dq, by omega, hq_hom⟩
  have hDrop_all : ForGeneral K m fun α =>
      ∀ F ∈ ℱ, ∀ q, Irreducible q → q ∣ gradedQuotMap U b α F →
        ∃ dq, dq ≤ d - 1 ∧ IsQuotForm (gradedQuotSpace U b α) dq q :=
    forGeneral_finset_all ℱ _ hDrop_each
  have hGood := forGeneral_circuit_good hN hd1 hde hOS24 hB b hW_reg C hMin ℱ hℱ_sub hℱ_na
  refine general_quotient_span_lift hN hd1 hde hOS24 hB b hW_B C ℱ hℱ_sub hℱ_span ?_
  rcases forGeneral_and hGood hDrop_all with ⟨g, hg, hα⟩
  refine ⟨g, hg, fun α hαg => ?_⟩
  rcases hα α hαg with ⟨⟨hSub_ne, hℱ_ne, hCop⟩, hDrop⟩
  refine ⟨hℱ_ne, ?_⟩
  have hα_props := hOS3a K N e m hN he B hB U W b hW_B α
  have : IsDomain (gradedQuotSpace U b α).quotRing := (hB.2 K (N + 1) (by omega) _ hα_props.1).2.1
  have : UniqueFactorizationMonoid (gradedQuotSpace U b α).quotRing :=
    (hB.2 K (N + 1) (by omega) _ hα_props.1).2.2.1
  let φ := gradedQuotMap U b α
  let y := gradedQuotVar U b α
  -- Factor each `φ (C.term l)` into irreducibles, each of degree `≤ d - 1`.
  have hterm_ne_α : ∀ l : Fin k, φ (C.term l) ≠ 0 := fun l => by
    have h1 := hSub_ne {l} (Finset.singleton_nonempty l) (fun heq => by
      have hc := congrArg Finset.card heq
      simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hc; omega)
    simpa using h1
  have hfactor_l : ∀ l : Fin k, ∃ L : List (gradedQuotSpace U b α).quotRing,
      L.prod = φ (C.term l) ∧ (∀ p ∈ L, p ≠ 0) ∧
      (∀ p ∈ L, ∃ dp, dp ≤ d - 1 ∧ IsQuotForm (gradedQuotSpace U b α) dp p) := by
    intro l
    let M := UniqueFactorizationMonoid.factors (φ (C.term l))
    rcases UniqueFactorizationMonoid.factors_prod (hterm_ne_α l) with ⟨u, hu⟩
    rcases (isUnit_quotRing_iff (gradedQuotSpace U b α) u.val).mp u.isUnit with ⟨c, hc0, hc⟩
    have hM_deg : ∀ q ∈ M, ∃ dq, dq ≤ d - 1 ∧ IsQuotForm (gradedQuotSpace U b α) dq q := by
      intro q hq
      have hq_irr := UniqueFactorizationMonoid.irreducible_of_factor q hq
      have hq_p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
      have hq_tl : q ∣ φ (C.term l) :=
        dvd_trans (Multiset.dvd_prod hq) (UniqueFactorizationMonoid.factors_prod (hterm_ne_α l)).dvd
      have htl_ne : C.term l ≠ 0 := quotCircuit_term_ne_zero C l
      rcases UniqueFactorizationMonoid.factors_prod htl_ne with ⟨u0, hu0⟩
      have hφ_prod : φ (C.term l) =
          ((UniqueFactorizationMonoid.factors (C.term l)).map φ).prod * φ u0.val := by
        conv_lhs => rw [← hu0]
        rw [map_mul, map_multiset_prod]
      rw [hφ_prod] at hq_tl
      have hq_prod : q ∣ ((UniqueFactorizationMonoid.factors (C.term l)).map φ).prod := by
        rcases u0.isUnit.map φ with ⟨u0', hu0'⟩
        rw [← hu0'] at hq_tl
        exact Units.dvd_mul_right.mp hq_tl
      rcases hq_p.exists_mem_multiset_dvd hq_prod with ⟨p', hp', hqp'⟩
      rcases Multiset.mem_map.mp hp' with ⟨p, hp_fac, rfl⟩
      have hp_irr := UniqueFactorizationMonoid.irreducible_of_factor p hp_fac
      have hp_dvd : p ∣ C.term l :=
        dvd_trans (Multiset.dvd_prod hp_fac) (UniqueFactorizationMonoid.factors_prod htl_ne).dvd
      rcases hℱ_cov p ⟨hp_irr, l, hp_dvd⟩ with ⟨F', hF'_mem, hpF'⟩
      exact hDrop F' hF'_mem q hq_irr (dvd_trans hqp' (hpF'.map φ).dvd)
    refine ⟨algebraMap K _ c :: M.toList, ?_, ?_, ?_⟩
    · rw [List.prod_cons, Multiset.prod_toList, mul_comm, hc, hu]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hpm
      · intro h0; exact hc0 (algebraMap_quotRing_injective _ (h0.trans (map_zero _).symm))
      · exact (UniqueFactorizationMonoid.irreducible_of_factor p (Multiset.mem_toList.mp hpm)).ne_zero
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hpm
      · exact ⟨0, Nat.zero_le _, (isQuotForm_zero_iff _ _).mpr ⟨c, rfl⟩⟩
      · exact hM_deg p (Multiset.mem_toList.mp hpm)
  choose L_fac hL_prod hL_ne hL_hom using hfactor_l
  let C₀ : QuotCircuit (gradedQuotSpace U b α) k (d - 1) :=
    { factors := L_fac
      factor_ne_zero := hL_ne
      factor_homog := hL_hom }
  have hC₀_term : ∀ l : Fin k, C₀.term l = φ (C.term l) := hL_prod
  have hC₀_eval : C₀.eval = 0 := by
    rw [QuotCircuit.eval]
    simp_rw [hC₀_term]
    rw [← map_sum, ← QuotCircuit.eval, hEval, map_zero]
  have hC₀_min : C₀.IsMinimal := fun S hSne hSnu => by
    simp_rw [hC₀_term]
    exact hSub_ne S hSne hSnu
  rcases gcd_simplify_circuit hk C₀ hC₀_min hC₀_eval with
    ⟨C', G_gcd, _, hC'_simp, hC'_min, hC'_eval, hC'_mul, _, _⟩
  rcases hInd α C' hC'_simp hC'_min hC'_eval with ⟨hC'_fd, hC'_dim⟩
  refine ⟨Submodule.span K C'.irredSet, hC'_fd, hC'_dim, fun F hF q hq_irr hqF => ?_⟩
  by_cases hqy : Associated q y
  · exact Or.inl hqy
  · right
    refine Submodule.subset_span ⟨hq_irr, ?_⟩
    have hq_p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    have hq_ngcd : ¬ (q ∣ G_gcd) := fun hqg => by
      rcases exists_not_dvd_image_term b α C hSimple ℱ hℱ_cov hCop hF (hℱ_sub F hF).1
          hq_irr hqF hqy with ⟨l, hnl⟩
      exact hnl (dvd_trans hqg (by rw [← hC₀_term l, ← hC'_mul l]; exact dvd_mul_right _ _))
    rcases (hℱ_sub F hF).2 with ⟨l₁, hFl₁⟩
    have hql₁ : q ∣ G_gcd * C'.term l₁ := by
      rw [hC'_mul l₁, hC₀_term l₁]
      exact dvd_trans hqF (map_dvd φ hFl₁)
    exact ⟨l₁, (hq_p.dvd_or_dvd hql₁).resolve_left hq_ngcd⟩

/-- **Lemma 3.5(ii-b) + (iii) (Strength Drop via General Quotient)**: If `d ≥ 2` and
`PsDistLt d s0 F W` holds for all `F ∈ C.irredSet` of degree `d`, then a bounded-strength bound `D'`
at collapse threshold `s0` lifts to a bound on `C.irredSet`. -/
theorem general_quotient_strength_drop {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {N e k d m s0 D' : ℕ} (hN : 1 ≤ N) (hk : 2 ≤ k) (hd : 2 ≤ d) (hde : d ≤ e) (hs0 : 1 ≤ s0)
    (hOS24 : OS24Theorem) (hGOS : GOSTheorem)
    {B G : StrengthFn e} (hB : IsAHSufficient e B) (hG : IsAscending G) (hBG : strengthLe B G)
    {U : GradedSubspace K N e} {W : QuotGradedSubspace U} (b : BasisLift W m)
    (hW : W.IsLiftedStrong (strengthMax G (regH (strengthTrans B (degBasisVec e 1)) (vecLeDeg e d 2))))
    (C : QuotCircuit U k d) (hSimple : C.IsSimple) (hMin : C.IsMinimal) (hEval : C.eval = 0)
    (hPs : ∀ F ∈ C.irredSet, IsQuotForm U d F → PsDistLt d s0 F W)
    (hInd : ∀ (α : Fin m → K) (C' : QuotCircuit (gradedQuotSpace U b α) k d),
      C'.IsSimple → C'.IsMinimal → C'.eval = 0 →
      (∀ F ∈ C'.irredSet, IsQuotForm (gradedQuotSpace U b α) d F →
        HasQuotCollapse (gradedQuotSpace U b α) d s0 F) →
      FiniteDimensional K (Submodule.span K C'.irredSet) ∧
      Module.finrank K (Submodule.span K C'.irredSet) ≤ D') :
    FiniteDimensional K (Submodule.span K C.irredSet) ∧
    Module.finrank K (Submodule.span K C.irredSet) ≤
      d ^ 2 * (1 + d) ^ (2 * m + 2) * ((D' + d + 1).choose d) *
        (∏ l : Fin e, (l.val + 1) ^ (U.dimSeq l)) *
        (∏ l : Fin m, ((b.deg l).val + 1)) := by
  classical
  have hd1 : 1 ≤ d := by omega
  have he : 1 ≤ e := le_trans hd1 hde
  let B₁ : StrengthFn e := strengthTrans B (degBasisVec e 1)
  have hB₁_asc : IsAscending B₁ := isAscending_strengthTrans hB.1 (degBasisVec e 1)
  have hBB₁ : strengthLe B B₁ := fun δ l => hB.1 δ (vecAdd δ (degBasisVec e 1)) (vecLe_add_left _ _) l
  have hReg := regPair_spec hB₁_asc (vecLeDeg e d 2)
  have hW_reg : W.IsLiftedStrong (regH B₁ (vecLeDeg e d 2)) :=
    quotGradedSubspace_isLiftedStrong_mono (fun _ _ => le_max_right _ _) hW
  have hW_B : W.IsLiftedStrong B :=
    quotGradedSubspace_isLiftedStrong_mono hBB₁ (quotGradedSubspace_isLiftedStrong_mono hReg.2.2.2.1 hW_reg)
  have hU_strong : U.IsStrong B := isStrong_of_isLiftedStrong_pd hB.1 hW_B
  have : IsDomain U.quotRing := (hB.2 K N hN U hU_strong).2.1
  have : UniqueFactorizationMonoid U.quotRing := (hB.2 K N hN U hU_strong).2.2.1
  rcases exists_irred_finset_reps_pd C with ⟨ℱ, hℱ_sub, hℱ_na, hℱ_cov, hℱ_span⟩
  rcases hOS24.2 with ⟨_, _, _, _, _, hOS3a, _, _⟩
  have hGood := forGeneral_circuit_good hN hd1 hde hOS24 hB b hW_reg C hMin ℱ hℱ_sub hℱ_na
  refine general_quotient_span_lift hN hd1 hde hOS24 hB b hW_B C ℱ hℱ_sub hℱ_span ?_
  rcases hGood with ⟨g, hg, hα⟩
  refine ⟨g, hg, fun α hαg => ?_⟩
  rcases hα α hαg with ⟨hSub_ne, hℱ_ne, hCop⟩
  refine ⟨hℱ_ne, ?_⟩
  have hα_props := hOS3a K N e m hN he B hB U W b hW_B α
  have : IsDomain (gradedQuotSpace U b α).quotRing := (hB.2 K (N + 1) (by omega) _ hα_props.1).2.1
  have : UniqueFactorizationMonoid (gradedQuotSpace U b α).quotRing :=
    (hB.2 K (N + 1) (by omega) _ hα_props.1).2.2.1
  let φ := gradedQuotMap U b α
  let y := gradedQuotVar U b α
  have hterm_ne_α : ∀ l : Fin k, φ (C.term l) ≠ 0 := fun l => by
    have h1 := hSub_ne {l} (Finset.singleton_nonempty l) (fun heq => by
      have hc := congrArg Finset.card heq
      simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hc; omega)
    simpa using h1
  let C₀ : QuotCircuit (gradedQuotSpace U b α) k d :=
    { factors := fun l => (C.factors l).map φ
      factor_ne_zero := fun l p hp h0 => by
        rcases List.mem_map.mp hp with ⟨r, hr, rfl⟩
        exact hterm_ne_α l (by rw [QuotCircuit.term, map_list_prod]; exact List.prod_eq_zero (List.mem_map.mpr ⟨r, hr, h0⟩))
      factor_homog := fun l p hp => by
        rcases List.mem_map.mp hp with ⟨r, hr, rfl⟩
        rcases C.factor_homog l r hr with ⟨dr, hdr, hrhom⟩
        exact ⟨dr, hdr, gradedQuotMap_isQuotForm b α hrhom⟩ }
  have hC₀_term : ∀ l : Fin k, C₀.term l = φ (C.term l) := fun l => by
    simp [C₀, QuotCircuit.term, map_list_prod]
  have hC₀_eval : C₀.eval = 0 := by
    rw [QuotCircuit.eval]
    simp_rw [hC₀_term]
    rw [← map_sum, ← QuotCircuit.eval, hEval, map_zero]
  have hC₀_min : C₀.IsMinimal := fun S hSne hSnu => by
    simp_rw [hC₀_term]
    exact hSub_ne S hSne hSnu
  rcases gcd_simplify_circuit hk C₀ hC₀_min hC₀_eval with
    ⟨C', G_gcd, _, hC'_simp, hC'_min, hC'_eval, hC'_mul, _, _⟩
  -- Every degree-`d` irreducible `q ∈ C'.irredSet` has an `s0`-collapse in `R'_α`.
  have hCol_C' : ∀ q ∈ C'.irredSet, IsQuotForm (gradedQuotSpace U b α) d q →
      HasQuotCollapse (gradedQuotSpace U b α) d s0 q := by
    intro q ⟨hq_irr, l, hql⟩ hq_hom
    have hq_p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    have hq_tl : q ∣ φ (C.term l) := by
      rw [← hC₀_term l, ← hC'_mul l]; exact dvd_mul_of_dvd_right hql G_gcd
    have htl_ne : C.term l ≠ 0 := quotCircuit_term_ne_zero C l
    rcases UniqueFactorizationMonoid.factors_prod htl_ne with ⟨u0, hu0⟩
    have hφ_prod : φ (C.term l) =
        ((UniqueFactorizationMonoid.factors (C.term l)).map φ).prod * φ u0.val := by
      conv_lhs => rw [← hu0]
      rw [map_mul, map_multiset_prod]
    rw [hφ_prod] at hq_tl
    have hq_prod : q ∣ ((UniqueFactorizationMonoid.factors (C.term l)).map φ).prod := by
      rcases u0.isUnit.map φ with ⟨u0', hu0'⟩
      rw [← hu0'] at hq_tl
      exact Units.dvd_mul_right.mp hq_tl
    rcases hq_p.exists_mem_multiset_dvd hq_prod with ⟨p', hp', hqp'⟩
    rcases Multiset.mem_map.mp hp' with ⟨p, hp_fac, rfl⟩
    have hp_irr := UniqueFactorizationMonoid.irreducible_of_factor p hp_fac
    have hp_dvd : p ∣ C.term l :=
      dvd_trans (Multiset.dvd_prod hp_fac) (UniqueFactorizationMonoid.factors_prod htl_ne).dvd
    rcases hℱ_cov p ⟨hp_irr, l, hp_dvd⟩ with ⟨F, hF_mem, hpF⟩
    have hqF : q ∣ φ F := dvd_trans hqp' (hpF.map φ).dvd
    rcases quotCircuit_irred_homog C (hℱ_sub F hF_mem) with ⟨dF, _, hdFd, hF_hom⟩
    -- Since `q ∣ φ F`, `q` has degree `d`, and `φ F` has degree `dF ≤ d`, we get `dF = d` and `q = c • φ F`.
    rcases hqF with ⟨cof, hcof⟩
    rcases isQuotForm_of_dvd (gradedQuotSpace U b α) (gradedQuotMap_isQuotForm b α hF_hom)
        (hℱ_ne F hF_mem) (hcof ▸ dvd_mul_left cof q) with ⟨dcof, _, hcof_hom⟩
    have hdeg_eq : d + dcof = dF := by
      by_contra hne
      exact hℱ_ne F hF_mem (isQuotForm_eq_zero_of_ne _ hne (hcof ▸ isQuotForm_mul hq_hom hcof_hom)
        (gradedQuotMap_isQuotForm b α hF_hom))
    have hdF_eq : dF = d := by omega
    have hdcof0 : dcof = 0 := by omega
    subst dF; subst dcof
    rcases (isQuotForm_zero_iff _ cof).mp hcof_hom with ⟨c, hc⟩
    have hc_ne : c ≠ 0 := fun h0 => hℱ_ne F hF_mem (by rw [hcof, ← hc, h0, map_zero, mul_zero])
    have hq_eq : q = c⁻¹ • φ F := by
      rw [hcof, ← hc, Algebra.smul_def c⁻¹ (q * algebraMap K _ c), mul_left_comm, ← map_mul,
        inv_mul_cancel₀ hc_ne, map_one, mul_one]
    rw [hq_eq]
    refine hasQuotCollapse_smul c⁻¹ ?_
    rcases hPs F (hℱ_sub F hF_mem) hF_hom with ⟨_, Q, hQ_W, hQ_hom, hQ_col⟩
    rcases gradedQuotMap_mem_subalgebra_eq_pow U b α hQ_W hQ_hom with ⟨cQ, hcQ⟩
    have hφQ_in_y : φ Q ∈ Ideal.span ({y} : Set _) := by
      rw [hcQ]
      have hy_pow : y ^ d = y ^ (d - 1) * y := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
      rw [hy_pow, ← mul_assoc]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    rcases hQ_col with rfl | hcol
    · have h1col : HasQuotCollapse (gradedQuotSpace U b α) d 1 (φ F) := by
        refine ⟨fun _ => y, fun _ => 1, fun _ => ⟨le_rfl, hd, gradedQuotVar_isQuotForm U b α⟩, ?_⟩
        simpa [Set.range_const] using hφQ_in_y
      exact hasQuotCollapse_mono_pos le_rfl hs0 h1col
    · rcases hcol with ⟨G_c, degG, hdegG, hmemG⟩
      let eqvS : Fin s0 ≃ Option (Fin (s0 - 1)) :=
        { toFun := fun t => if ht : t.val = 0 then none else some ⟨t.val - 1, by omega⟩
          invFun := Option.elim' ⟨0, by omega⟩ (fun j => ⟨j.val + 1, by omega⟩)
          left_inv := fun t => by
            by_cases ht : t.val = 0
            · simp [ht, Fin.ext_iff]
            · simp [ht, Fin.ext_iff]; omega
          right_inv := fun o => by
            cases o with
            | none => simp
            | some j => simp }
      refine ⟨fun t => Option.elim' y (fun j => φ (G_c j)) (eqvS t),
              fun t => Option.elim' 1 degG (eqvS t), ?_, ?_⟩
      · intro t
        cases h : eqvS t with
        | none =>
          simp only [h, Option.elim'_none]
          exact ⟨le_rfl, by omega, gradedQuotVar_isQuotForm U b α⟩
        | some j =>
          simp only [h, Option.elim'_some]
          rcases hdegG j with ⟨h1, h2, h3⟩
          exact ⟨h1, h2, gradedQuotMap_isQuotForm b α h3⟩
      · have hsplit : φ F = φ (F - Q) + φ Q := by rw [map_sub, sub_add_cancel]
        rw [hsplit]
        refine Ideal.add_mem _ ?_ ?_
        · have hmem_map : φ (F - Q) ∈ Ideal.span (Set.range fun j => φ (G_c j)) := by
            have h1 : φ (F - Q) ∈ (Ideal.span (Set.range G_c)).map φ.toRingHom :=
              Ideal.mem_map_of_mem φ.toRingHom hmemG
            rwa [Ideal.map_span, ← Set.range_comp] at h1
          refine Ideal.span_mono ?_ hmem_map
          rintro _ ⟨j, rfl⟩
          exact ⟨eqvS.symm (some j), by simp⟩
        · refine Ideal.span_mono ?_ hφQ_in_y
          rintro _ rfl
          exact ⟨eqvS.symm none, by simp⟩
  rcases hInd α C' hC'_simp hC'_min hC'_eval hCol_C' with ⟨hC'_fd, hC'_dim⟩
  refine ⟨Submodule.span K C'.irredSet, hC'_fd, hC'_dim, fun F hF q hq_irr hqF => ?_⟩
  by_cases hqy : Associated q y
  · exact Or.inl hqy
  · right
    refine Submodule.subset_span ⟨hq_irr, ?_⟩
    have hq_p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    have hq_ngcd : ¬ (q ∣ G_gcd) := fun hqg => by
      rcases exists_not_dvd_image_term b α C hSimple ℱ hℱ_cov hCop hF (hℱ_sub F hF).1
          hq_irr hqF hqy with ⟨l, hnl⟩
      exact hnl (dvd_trans hqg (by rw [← hC₀_term l, ← hC'_mul l]; exact dvd_mul_right _ _))
    rcases (hℱ_sub F hF).2 with ⟨l₁, hFl₁⟩
    have hql₁ : q ∣ G_gcd * C'.term l₁ := by
      rw [hC'_mul l₁, hC₀_term l₁]
      exact dvd_trans hqF (map_dvd φ hFl₁)
    exact ⟨l₁, (hq_p.dvd_or_dvd hql₁).resolve_left hq_ngcd⟩

/-- **Lemma 3.6 (Surviving Minimal Sub-Circuit)**: If a graded homomorphism `Φ : R → R̄` into a
positively graded UFD kills at least one gate, keeps at least one gate nonzero, and keeps
`finrank K (span K (symmDiffSet (Φ (C.term i)) (Φ (C.term j)))) > D` for every surviving pair
`i ≠ j`, then `k ≥ 4` and there is a simple minimal `QuotCircuit U' r d` with `3 ≤ r ≤ k - 1`
whose irreducible factor span has dimension `> D`. -/
theorem surviving_minimal_subcircuit {K : Type} [Field K] {N N' e e' k d D : ℕ}
    {U : GradedSubspace K N e} {U' : GradedSubspace K N' e'}
    [IsDomain U'.quotRing] [UniqueFactorizationMonoid U'.quotRing]
    (Φ : U.quotRing →ₐ[K] U'.quotRing)
    (hΦ_hom : ∀ (m : ℕ) (r : U.quotRing), IsQuotForm U m r → IsQuotForm U' m (Φ r))
    (C : QuotCircuit U k d) (hEval : C.eval = 0)
    (hKill : ∃ l : Fin k, Φ (C.term l) = 0)
    (hSurv : ∃ l : Fin k, Φ (C.term l) ≠ 0)
    (hPair : ∀ i j : Fin k, i ≠ j → Φ (C.term i) ≠ 0 → Φ (C.term j) ≠ 0 →
      D < Module.finrank K (Submodule.span K (symmDiffSet (Φ (C.term i)) (Φ (C.term j))))) :
    ∃ (r : ℕ) (C' : QuotCircuit U' r d),
      3 ≤ r ∧ r < k ∧ C'.IsSimple ∧ C'.IsMinimal ∧ C'.eval = 0 ∧
      D < Module.finrank K (Submodule.span K C'.irredSet) := by
  classical
  let S_surv : Finset (Fin k) := Finset.univ.filter fun l => Φ (C.term l) ≠ 0
  have hS_ne : S_surv.Nonempty := by
    rcases hSurv with ⟨l, hl⟩
    exact ⟨l, by simp [S_surv, hl]⟩
  have hS_sum : ∑ l ∈ S_surv, Φ (C.term l) = 0 := by
    have h1 : ∑ l ∈ S_surv, Φ (C.term l) = ∑ l : Fin k, Φ (C.term l) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_
      simp only [S_surv, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hl
      exact hl
    rw [h1, ← map_sum, ← QuotCircuit.eval, hEval, map_zero]
  let 𝒞 : Finset (Finset (Fin k)) :=
    S_surv.powerset.filter fun J => J.Nonempty ∧ ∑ l ∈ J, Φ (C.term l) = 0
  have h𝒞_ne : 𝒞.Nonempty :=
    ⟨S_surv, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hS_ne, hS_sum⟩⟩
  rcases Finset.exists_min_image 𝒞 Finset.card h𝒞_ne with ⟨J, hJ_mem, hJ_min⟩
  rcases Finset.mem_filter.mp hJ_mem with ⟨hJ_pow, hJ_ne, hJ_sum⟩
  have hJ_sub : J ⊆ S_surv := Finset.mem_powerset.mp hJ_pow
  have hJ_nz : ∀ l ∈ J, Φ (C.term l) ≠ 0 := fun l hl =>
    (Finset.mem_filter.mp (hJ_sub hl)).2
  have hJ_lt_k : J.card < k := by
    rcases hKill with ⟨l₀, hl₀⟩
    have hl₀_not : l₀ ∉ J := fun h => hJ_nz l₀ h hl₀
    have hss : J ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq => hl₀_not (heq ▸ Finset.mem_univ l₀)⟩
    simpa using Finset.card_lt_card hss
  have hJ_ne_one : J.card ≠ 1 := by
    intro h1
    rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩
    simp only [Finset.sum_singleton] at hJ_sum
    exact hJ_nz a (Finset.mem_singleton_self a) hJ_sum
  have hJ_ne_two : J.card ≠ 2 := by
    intro h2
    rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, rfl⟩
    rw [Finset.sum_pair hab] at hJ_sum
    have hb : Φ (C.term b) = -Φ (C.term a) := eq_neg_of_add_eq_zero_right hJ_sum
    have hempty : symmDiffSet (Φ (C.term a)) (Φ (C.term b)) = ∅ := by
      ext q
      simp only [symmDiffSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
        not_exists, not_not]
      intro _ n
      rw [hb]
      exact (dvd_neg (a := q ^ n) (b := Φ (C.term a))).symm
    have hpair := hPair a b hab (hJ_nz a (by simp)) (hJ_nz b (by simp))
    rw [hempty, Submodule.span_empty, finrank_bot] at hpair
    exact Nat.not_lt_zero D hpair
  have hJ_ge_3 : 3 ≤ J.card := by
    have hpos : 0 < J.card := Finset.card_pos.mpr hJ_ne
    omega
  let r := J.card
  let eJ : Fin r ≃ J := (Fintype.equivFinOfCardEq (by simp [r])).symm
  let C₀ : QuotCircuit U' r d :=
    { factors := fun i => (C.factors (eJ i).val).map Φ
      factor_ne_zero := fun i p hp => by
        rw [List.mem_map] at hp
        rcases hp with ⟨q, hq, rfl⟩
        intro h0
        have hterm0 : Φ (C.term (eJ i).val) = 0 := by
          rw [QuotCircuit.term, map_list_prod]
          exact List.prod_eq_zero (List.mem_map.mpr ⟨q, hq, h0⟩)
        exact hJ_nz (eJ i).val (eJ i).property hterm0
      factor_homog := fun i p hp => by
        rw [List.mem_map] at hp
        rcases hp with ⟨q, hq, rfl⟩
        rcases C.factor_homog (eJ i).val q hq with ⟨dq, hdq, hqhom⟩
        exact ⟨dq, hdq, hΦ_hom dq q hqhom⟩ }
  have hC₀_term : ∀ i : Fin r, C₀.term i = Φ (C.term (eJ i).val) := fun i => by
    simp [C₀, QuotCircuit.term, map_list_prod]
  have hC₀_eval : C₀.eval = 0 := by
    rw [QuotCircuit.eval]
    simp_rw [hC₀_term]
    rw [Equiv.sum_comp eJ (fun x : J => Φ (C.term x.val)), Finset.univ_eq_attach,
      Finset.sum_attach J (fun l => Φ (C.term l))]
    exact hJ_sum
  have hC₀_min : C₀.IsMinimal := by
    intro T hT_ne hT_ne_univ hT_sum
    let J' : Finset (Fin k) := T.map ⟨fun i => (eJ i).val, fun i j hij =>
      eJ.injective (Subtype.ext hij)⟩
    have hJ'_sub_J : J' ⊆ J := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
      exact (eJ i).property
    have hJ'_ne : J'.Nonempty := hT_ne.map
    have hJ'_sum : ∑ l ∈ J', Φ (C.term l) = 0 := by
      rw [Finset.sum_map]
      have heq : ∑ x ∈ T, Φ (C.term ((⟨fun i => (eJ i).val, fun i j hij =>
          eJ.injective (Subtype.ext hij)⟩ : Fin r ↪ Fin k) x)) = ∑ x ∈ T, C₀.term x :=
        Finset.sum_congr rfl fun x _ => (hC₀_term x).symm
      rw [heq]
      exact hT_sum
    have hJ'_mem : J' ∈ 𝒞 :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hJ'_sub_J.trans hJ_sub), hJ'_ne, hJ'_sum⟩
    have hle := hJ_min J' hJ'_mem
    have hcard : J'.card = T.card := Finset.card_map _
    have hT_lt : T.card < r := by
      have hss : T ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hT_ne_univ⟩
      simpa using Finset.card_lt_card hss
    omega
  rcases gcd_simplify_circuit (by omega : 2 ≤ r) C₀ hC₀_min hC₀_eval with
    ⟨C', G, _, hC'_simp, hC'_min, hC'_eval, _, hC'_sd, _⟩
  refine ⟨r, C', hJ_ge_3, hJ_lt_k, hC'_simp, hC'_min, hC'_eval, ?_⟩
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  have he01 : (eJ i₀).val ≠ (eJ i₁).val := fun h => hi01 (eJ.injective (Subtype.ext h))
  have hpair := hPair (eJ i₀).val (eJ i₁).val he01
    (hJ_nz _ (eJ i₀).property) (hJ_nz _ (eJ i₁).property)
  rw [← hC₀_term i₀, ← hC₀_term i₁, ← hC'_sd i₀ i₁] at hpair
  have hsub_irred : symmDiffSet (C'.term i₀) (C'.term i₁) ⊆ C'.irredSet := by
    rintro q ⟨hq_irr, n, hn⟩
    refine ⟨hq_irr, ?_⟩
    have hn0 : n ≠ 0 := by
      intro h0
      subst h0
      exact hn (by simp)
    have hqn : q ∣ q ^ n := dvd_pow_self q hn0
    by_cases h1 : q ^ n ∣ C'.term i₀
    · exact ⟨i₀, hqn.trans h1⟩
    · have h2 : q ^ n ∣ C'.term i₁ := by tauto
      exact ⟨i₁, hqn.trans h2⟩
  have : FiniteDimensional K (Submodule.span K C'.irredSet) :=
    quotCircuit_irredSet_finiteDimensional C'
  exact lt_of_lt_of_le hpair (Submodule.finrank_mono (Submodule.span_mono hsub_irred))

end Depth4RankBound
