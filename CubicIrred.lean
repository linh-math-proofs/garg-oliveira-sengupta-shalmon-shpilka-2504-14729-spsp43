module

public import Defs
public import Common
public import CubicBertini
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# CubicIrred: Elementary Absolute Irreducibility Specialization Bounds for Degrees 2 and 3

Replaces the `[BCN11]` Noether-form citation in Theorem 6.6 (Step 4) for `m₀ ∈ {2, 3}` with
100% elementary polynomial and matrix algebra, completely independent of the number of fiber
variables `n'`:
- `quad_specialization_bound` (`m₀ = 2`): an absolutely irreducible quadratic polynomial over `K(u)`
  has a symmetric matrix of rank `≥ 3`, hence a nonzero `3 × 3` minor of `u`-degree `≤ 3 d`;
  any disjoint-block irreducible `h_s` of degree `≥ 2` causing reducibility divides that minor
  (or the leading coefficient), giving `≤ 2 * d` bad blocks.
- `cubic_hyperplane_bertini` (`m₀ = 3`, `n' ≥ 3`): elementary 15-line derivation proof showing that
  restricting an irreducible homogeneous cubic in `n' + 1 ≥ 4` variables to a generic hyperplane
  preserves irreducibility.
- `ternary_cubic_ruppert_rank18` (`m₀ = 3`, `n' = 2`): `GL₃` normal form reduction to either
  `y² z - (x³ + a x² z + b x z² + c z³)` (universal `18 × 18` Ruppert minor `det = 36 ≠ 0`) or
  `x y z + x³ + z³` (`18 × 18` Ruppert minor `det = 3 ≠ 0`), proving that the `52 × 18` Ruppert
  closed-1-form matrix has full column rank `18` iff a ternary cubic is irreducible.
- `cubic_specialization_bound` (`m₀ = 3`): combines `cubic_hyperplane_bertini` and
  `ternary_cubic_ruppert_rank18` to produce a single nonzero `18 × 18` minor of `u`-degree `≤ 18 d`,
  bounding the number of bad disjoint blocks by `≤ 10 * d`.
-/

@[expose] public section

namespace Depth4RankBound

/-! ## 1. Shared Polynomial, Homogenization, and Divisor-Counting Helpers -/

section SharedHelpers

/-- If `P ∈ K[u]` is nonzero and `H` is a finite set of pairwise non-associate irreducible
polynomials of total degree `≥ 2` dividing `P`, then `2 * H.card ≤ P.totalDegree`. -/
lemma card_le_totalDegree_of_dvd {K : Type} [Field K] {n : ℕ}
    {P : MvPolynomial (Fin n) K} (hP : P ≠ 0)
    (H : Finset (MvPolynomial (Fin n) K))
    (hH_irred : ∀ h ∈ H, Irreducible h ∧ 2 ≤ h.totalDegree)
    (hH_nonassoc : ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ ≠ h₂ → ¬ Associated h₁ h₂)
    (hH_dvd : ∀ h ∈ H, h ∣ P) :
    2 * H.card ≤ P.totalDegree := by
  classical
  have hprod_dvd : (∏ h ∈ H, h) ∣ P := by
    induction H using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.prod_insert has]
      have hs_dvd : (∏ h ∈ s, h) ∣ P :=
        ih (fun h hh => hH_irred h (Finset.mem_insert_of_mem hh))
           (fun h₁ hh₁ h₂ hh₂ hne => hH_nonassoc h₁ (Finset.mem_insert_of_mem hh₁) h₂
             (Finset.mem_insert_of_mem hh₂) hne)
           (fun h hh => hH_dvd h (Finset.mem_insert_of_mem hh))
      rcases hs_dvd with ⟨Q, hQ⟩
      have ha_prime : Prime a := (hH_irred a (Finset.mem_insert_self a s)).1.prime
      have ha_dvd_P : a ∣ (∏ h ∈ s, h) * Q := hQ ▸ hH_dvd a (Finset.mem_insert_self a s)
      rcases ha_prime.dvd_or_dvd ha_dvd_P with hprod | hQ_dvd
      · exfalso
        have hex : ∃ b ∈ s, a ∣ b := by
          clear hQ ha_dvd_P has hH_irred hH_nonassoc hH_dvd ih
          induction s using Finset.induction_on with
          | empty =>
            rw [Finset.prod_empty] at hprod
            exact absurd (isUnit_of_dvd_one hprod) ha_prime.not_isUnit
          | @insert b t hbt iht =>
            rw [Finset.prod_insert hbt] at hprod
            rcases ha_prime.dvd_or_dvd hprod with hab | hat
            · exact ⟨b, Finset.mem_insert_self b t, hab⟩
            · rcases iht hat with ⟨c, hct, hac⟩
              exact ⟨c, Finset.mem_insert_of_mem hct, hac⟩
        rcases hex with ⟨b, hbs, hab⟩
        have hb_irred : Irreducible b := (hH_irred b (Finset.mem_insert_of_mem hbs)).1
        have hassoc : Associated a b := by
          rcases hab with ⟨u, rfl⟩
          rcases hb_irred.isUnit_or_isUnit rfl with hu | hu
          · exact absurd hu ha_prime.not_isUnit
          · exact ⟨hu.unit, by simp⟩
        exact hH_nonassoc a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hbs)
          (fun heq => has (heq ▸ hbs)) hassoc
      · rcases hQ_dvd with ⟨R, rfl⟩
        exact ⟨R, by rw [hQ]; ring⟩
  have hprod_ne : (∏ h ∈ H, h) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun h hh => (hH_irred h hh).1.ne_zero
  have hprod_deg : (∏ h ∈ H, h).totalDegree = ∑ h ∈ H, h.totalDegree := by
    clear hprod_dvd hH_nonassoc hH_dvd hprod_ne
    induction H using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.prod_insert has, Finset.sum_insert has]
      have ha0 : a ≠ 0 := (hH_irred a (Finset.mem_insert_self a s)).1.ne_zero
      have hs0 : (∏ h ∈ s, h) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun h hh => (hH_irred h (Finset.mem_insert_of_mem hh)).1.ne_zero
      rw [MvPolynomial.totalDegree_mul_of_isDomain ha0 hs0,
        ih (fun h hh => hH_irred h (Finset.mem_insert_of_mem hh))]
  rcases hprod_dvd with ⟨Q, hQ⟩
  have hQ0 : Q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hQ; exact hP hQ
  have hP_deg : P.totalDegree = (∏ h ∈ H, h).totalDegree + Q.totalDegree := by
    rw [hQ, MvPolynomial.totalDegree_mul_of_isDomain hprod_ne hQ0]
  have hsum : 2 * H.card ≤ ∑ h ∈ H, h.totalDegree := by
    calc 2 * H.card = ∑ _h ∈ H, 2 := by simp [mul_comm]
      _ ≤ ∑ h ∈ H, h.totalDegree := Finset.sum_le_sum fun h hh => (hH_irred h hh).2
  omega

/-- View `F ∈ K[u_1, ..., u_n, v_1, ..., v_{n'}]` as a polynomial in `v` with coefficients in `K[u]`. -/
private noncomputable def toPolyPoly {K : Type} [Field K] {n n' : ℕ} :
    MvPolynomial (Fin n ⊕ Fin n') K →+* MvPolynomial (Fin n') (MvPolynomial (Fin n) K) :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.C.comp MvPolynomial.C)
    (fun s => match s with
      | Sum.inl i => MvPolynomial.C (MvPolynomial.X i)
      | Sum.inr j => MvPolynomial.X j)

private lemma toFieldPoly_eq_map_toPolyPoly {K E : Type} [Field K] [Field E] {n n' : ℕ}
    (f : MvPolynomial (Fin n) K →+* E) (F : MvPolynomial (Fin n ⊕ Fin n') K) :
    toFieldPoly f F = MvPolynomial.map f (toPolyPoly F) := by
  have h : toFieldPoly (m := n') f =
      (MvPolynomial.map f).comp (toPolyPoly (K := K) (n := n) (n' := n')) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [toFieldPoly, toPolyPoly]
    · intro s; cases s <;> simp [toFieldPoly, toPolyPoly]
  exact RingHom.congr_fun h F

private lemma totalDegree_coeff_toPolyPoly_le {K : Type} [Field K] {n n' : ℕ}
    (F : MvPolynomial (Fin n ⊕ Fin n') K) (α : Fin n' →₀ ℕ) :
    ((toPolyPoly F).coeff α).totalDegree + α.sum (fun _ k => k) ≤ F.totalDegree ∨
      (toPolyPoly F).coeff α = 0 := by
  by_cases hc : (toPolyPoly F).coeff α = 0
  · exact Or.inr hc
  · left
    have hcoeff : ∀ (p : MvPolynomial (Fin n ⊕ Fin n') K) (β : Fin n →₀ ℕ),
        ((toPolyPoly p).coeff α).coeff β =
          p.coeff (β.mapDomain Sum.inl + α.mapDomain Sum.inr) := by
      intro p β
      induction p using MvPolynomial.induction_on' with
      | monomial d c =>
        have htp : toPolyPoly (MvPolynomial.monomial d c) =
            MvPolynomial.monomial (d.comapDomain Sum.inr Sum.inr_injective.injOn)
              (MvPolynomial.monomial (d.comapDomain Sum.inl Sum.inl_injective.injOn) c) := by
          rw [MvPolynomial.monomial_eq, map_mul, toPolyPoly, MvPolynomial.eval₂Hom_C,
            RingHom.comp_apply, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
            map_prod, Fintype.prod_sum_type]
          simp only [map_pow, MvPolynomial.eval₂Hom_X', MvPolynomial.monomial_eq,
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.comapDomain_apply,
            map_mul, map_prod]
          ring
        rw [htp, MvPolynomial.coeff_monomial]
        have hinl : ∀ (γ : Fin n →₀ ℕ) (i : Fin n),
            (γ.mapDomain Sum.inl : Fin n ⊕ Fin n' →₀ ℕ) (Sum.inl i) = γ i := by
          intro γ i
          rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
          rw [Finset.sum_eq_single i]
          · simp
          · intro b _ hbi; simp [Finsupp.single_apply, hbi]
          · intro h; exact absurd (Finset.mem_univ i) h
        have hinr : ∀ (γ : Fin n' →₀ ℕ) (j : Fin n'),
            (γ.mapDomain Sum.inr : Fin n ⊕ Fin n' →₀ ℕ) (Sum.inr j) = γ j := by
          intro γ j
          rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
          rw [Finset.sum_eq_single j]
          · simp
          · intro b _ hbj; simp [Finsupp.single_apply, hbj]
          · intro h; exact absurd (Finset.mem_univ j) h
        have hinl_nr : ∀ (γ : Fin n →₀ ℕ) (j : Fin n'),
            (γ.mapDomain Sum.inl : Fin n ⊕ Fin n' →₀ ℕ) (Sum.inr j) = 0 := by
          intro γ j
          rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
          simp [Finsupp.single_apply]
        have hinr_nl : ∀ (γ : Fin n' →₀ ℕ) (i : Fin n),
            (γ.mapDomain Sum.inr : Fin n ⊕ Fin n' →₀ ℕ) (Sum.inl i) = 0 := by
          intro γ i
          rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
          simp [Finsupp.single_apply]
        split_ifs with h1
        · rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
          have heq : (d.comapDomain Sum.inl Sum.inl_injective.injOn = β) ↔
              (d = β.mapDomain Sum.inl + α.mapDomain Sum.inr) := by
            constructor
            · intro h2; ext s; cases s with
              | inl i =>
                have := congrArg (fun f => f i) h2
                simpa [hinl, hinr_nl] using this
              | inr j =>
                have := congrArg (fun f => f j) h1
                simpa [hinr, hinl_nr] using this
            · intro h2; ext i
              have := congrArg (fun f => f (Sum.inl i)) h2
              simpa [hinl, hinr_nl] using this
          by_cases h2 : d.comapDomain Sum.inl Sum.inl_injective.injOn = β
          · rw [if_pos h2, if_pos (heq.mp h2)]
          · rw [if_neg h2, if_neg (mt heq.mpr h2)]
        · have hneq : d ≠ β.mapDomain Sum.inl + α.mapDomain Sum.inr := by
            intro h2
            apply h1; ext j
            have := congrArg (fun f => f (Sum.inr j)) h2
            simpa [hinr, hinl_nr] using this
          rw [MvPolynomial.coeff_monomial, if_neg hneq]
          simp
      | add p q hp hq =>
        rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq]
    rw [MvPolynomial.totalDegree, Finset.sup_add]
    · refine Finset.sup_le fun β hβ => ?_
      have hβ_ne : ((toPolyPoly F).coeff α).coeff β ≠ 0 :=
        MvPolynomial.mem_support_iff.mp hβ
      rw [hcoeff] at hβ_ne
      have hmem : β.mapDomain Sum.inl + α.mapDomain Sum.inr ∈ F.support :=
        MvPolynomial.mem_support_iff.mpr hβ_ne
      have hdeg_sum : (β.mapDomain Sum.inl + α.mapDomain Sum.inr).sum (fun _ k => k) =
          β.sum (fun _ k => k) + α.sum (fun _ k => k) := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
      rw [← hdeg_sum]
      exact Finset.le_sup (f := fun s => s.sum fun _ k => k) hmem
    · exact MvPolynomial.support_nonempty.mpr hc

private lemma totalDegree_coeff_toPolyPoly_le' {K : Type} [Field K] {n n' : ℕ}
    (F : MvPolynomial (Fin n ⊕ Fin n') K) (α : Fin n' →₀ ℕ) :
    ((toPolyPoly F).coeff α).totalDegree ≤ F.totalDegree := by
  rcases totalDegree_coeff_toPolyPoly_le F α with h | h
  · omega
  · simp [h]

private lemma coeff_toPolyPoly_eq_zero_of_vdeg_lt {K : Type} [Field K] {n n' m₀ : ℕ}
    (F : MvPolynomial (Fin n ⊕ Fin n') K)
    (hF_vdeg : (toFieldPoly (F := FractionRing (MvPolynomial (Fin n) K))
      (algebraMap (MvPolynomial (Fin n) K) _) F).totalDegree = m₀)
    {α : Fin n' →₀ ℕ} (hα : m₀ < α.sum (fun _ k => k)) :
    (toPolyPoly F).coeff α = 0 := by
  have hinj : Function.Injective
      (algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))) :=
    IsFractionRing.injective _ _
  apply hinj
  rw [map_zero, ← MvPolynomial.coeff_map, ← toFieldPoly_eq_map_toPolyPoly]
  by_contra hne
  have hmem : α ∈ (toFieldPoly (F := FractionRing (MvPolynomial (Fin n) K))
      (algebraMap (MvPolynomial (Fin n) K) _) F).support :=
    MvPolynomial.mem_support_iff.mpr hne
  have hle : α.sum (fun _ k => k) ≤ (toFieldPoly (F := FractionRing (MvPolynomial (Fin n) K))
      (algebraMap (MvPolynomial (Fin n) K) _) F).totalDegree :=
    Finset.le_sup (f := fun s => s.sum fun _ k => k) hmem
  omega

private lemma exists_top_vcoeff {K : Type} [Field K] {n n' m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (F : MvPolynomial (Fin n ⊕ Fin n') K)
    (hF_vdeg : (toFieldPoly (F := FractionRing (MvPolynomial (Fin n) K))
      (algebraMap (MvPolynomial (Fin n) K) _) F).totalDegree = m₀) :
    ∃ α : Fin n' →₀ ℕ, α.sum (fun _ k => k) = m₀ ∧ (toPolyPoly F).coeff α ≠ 0 := by
  set P := toFieldPoly (F := FractionRing (MvPolynomial (Fin n) K))
    (algebraMap (MvPolynomial (Fin n) K) _) F
  have hne : P.support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : P.totalDegree = 0 := by simp [MvPolynomial.totalDegree, hemp]
    omega
  obtain ⟨α, hα_mem, hα_max⟩ := Finset.exists_mem_eq_sup P.support hne (fun s => s.sum fun _ k => k)
  refine ⟨α, ?_, ?_⟩
  · have : P.totalDegree = α.sum (fun _ k => k) := hα_max
    omega
  · intro hc
    have h0 : P.coeff α = 0 := by
      change (toFieldPoly (algebraMap (MvPolynomial (Fin n) K) _) F).coeff α = 0
      rw [toFieldPoly_eq_map_toPolyPoly, MvPolynomial.coeff_map, hc, map_zero]
    exact MvPolynomial.mem_support_iff.mp hα_mem h0

/-- Homogenizing monomial map `α ↦ (m₀ - |α|, α)` in `Fin (n' + 1) →₀ ℕ`. -/
noncomputable def homogMonom {n' : ℕ} (m₀ : ℕ) (α : Fin n' →₀ ℕ) : Fin (n' + 1) →₀ ℕ :=
  Finsupp.single 0 (m₀ - α.sum (fun _ k => k)) + α.mapDomain Fin.succ

private lemma homogMonom_apply_zero {n' : ℕ} (m₀ : ℕ) (α : Fin n' →₀ ℕ) :
    homogMonom m₀ α 0 = m₀ - α.sum (fun _ k => k) := by
  have h0 : (α.mapDomain Fin.succ) 0 = 0 := by
    rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp [Finsupp.single_apply, Fin.succ_ne_zero]
  simp [homogMonom, h0]

private lemma homogMonom_apply_succ {n' : ℕ} (m₀ : ℕ) (α : Fin n' →₀ ℕ) (j : Fin n') :
    homogMonom m₀ α j.succ = α j := by
  have hs : (α.mapDomain Fin.succ) j.succ = α j := by
    rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [Finsupp.single_apply, hbj]
    · intro h; exact absurd (Finset.mem_univ j) h
  simp [homogMonom, hs]

private lemma homogMonom_sum {n' : ℕ} {m₀ : ℕ} {α : Fin n' →₀ ℕ}
    (hα : α.sum (fun _ k => k) ≤ m₀) :
    (homogMonom m₀ α).sum (fun _ k => k) = m₀ := by
  rw [homogMonom, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl,
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
  omega

/-- Homogenize `P ∈ R[v_1, ..., v_{n'}]` to degree `m₀` in `R[v_0, v_1, ..., v_{n'}]`. -/
noncomputable def homogPoly {R : Type*} [CommRing R] {n' : ℕ} (m₀ : ℕ)
    (P : MvPolynomial (Fin n') R) : MvPolynomial (Fin (n' + 1)) R :=
  ∑ α ∈ P.support, MvPolynomial.monomial (homogMonom m₀ α) (P.coeff α)

private lemma weight_one_eq_sum {σ : Type*} (d : σ →₀ ℕ) :
    Finsupp.weight 1 d = d.sum (fun _ k => k) := by
  simp [Finsupp.weight_apply]

private lemma totalDegree_map_of_inj {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (hf : Function.Injective f) (P : MvPolynomial σ R) :
    (MvPolynomial.map f P).totalDegree = P.totalDegree := by
  have hsupp : (MvPolynomial.map f P).support = P.support := by
    ext α
    simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map, ne_eq,
      map_eq_zero_iff f hf]
  simp [MvPolynomial.totalDegree, hsupp]

private lemma totalDegree_finset_sum_le {R σ ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup (fun i => (f i).totalDegree) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sup_insert]
    exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le_max le_rfl ih)

private lemma totalDegree_finset_prod_le {R σ ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)

/-- Total degree of the determinant of an `m × m` matrix of polynomials of degree `≤ d` is `≤ m * d`. -/
lemma totalDegree_det_le {K σ : Type*} [Field K] {m d : ℕ}
    (M : Matrix (Fin m) (Fin m) (MvPolynomial σ K))
    (hM : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ m * d := by
  rw [Matrix.det_apply]
  refine le_trans (totalDegree_finset_sum_le _ _) (Finset.sup_le fun σ _ => ?_)
  have hsmul : (Equiv.Perm.sign σ • ∏ i : Fin m, M (σ i) i).totalDegree ≤
      (∏ i : Fin m, M (σ i) i).totalDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
    · simp
    · simp [MvPolynomial.totalDegree_neg]
  refine le_trans hsmul (le_trans (totalDegree_finset_prod_le _ _) ?_)
  calc ∑ i : Fin m, (M (σ i) i).totalDegree
      ≤ ∑ _i : Fin m, d := Finset.sum_le_sum fun i _ => hM (σ i) i
    _ = m * d := by simp

lemma homogPoly_isHomogeneous {R : Type*} [CommRing R] {n' : ℕ} {m₀ : ℕ}
    {P : MvPolynomial (Fin n') R} (hP : P.totalDegree ≤ m₀) :
    (homogPoly m₀ P).IsHomogeneous m₀ := by
  rw [homogPoly]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α hα => ?_
  have hle : α.sum (fun _ k => k) ≤ m₀ :=
    le_trans (Finset.le_sup (f := fun s => s.sum fun _ k => k) hα) hP
  intro d hd
  rw [MvPolynomial.coeff_monomial] at hd
  split_ifs at hd with h
  · subst h; rw [weight_one_eq_sum]; exact homogMonom_sum hle
  · exact absurd rfl hd

lemma map_homogPoly {R S : Type*} [CommRing R] [CommRing S] {n' : ℕ} {m₀ : ℕ}
    (f : R →+* S) (P : MvPolynomial (Fin n') R) :
    MvPolynomial.map f (homogPoly m₀ P) = homogPoly m₀ (MvPolynomial.map f P) := by
  classical
  rw [homogPoly, homogPoly, map_sum]
  have hsub : (MvPolynomial.map f P).support ⊆ P.support := by
    intro α hα
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hα
    rw [MvPolynomial.mem_support_iff]
    intro h0; rw [h0, map_zero] at hα; exact hα rfl
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun α _ => ?_
    rw [MvPolynomial.map_monomial, MvPolynomial.coeff_map]
  · intro α _ hα
    rw [MvPolynomial.map_monomial]
    have h0 : f (P.coeff α) = 0 := by
      rw [← MvPolynomial.coeff_map]; exact Finsupp.notMem_support_iff.mp hα
    simp [h0]

/-- Dehomogenization `v_0 ↦ 1, v_{j+1} ↦ v_j`. -/
private noncomputable def dehomog {R : Type*} [CommRing R] {n' : ℕ} :
    MvPolynomial (Fin (n' + 1)) R →ₐ[R] MvPolynomial (Fin n') R :=
  MvPolynomial.aeval (Fin.cases (1 : MvPolynomial (Fin n') R) MvPolynomial.X)

private lemma dehomog_homogPoly {R : Type*} [CommRing R] {n' : ℕ} {m₀ : ℕ}
    (P : MvPolynomial (Fin n') R) :
    dehomog (homogPoly m₀ P) = P := by
  rw [homogPoly, map_sum]
  conv_rhs => rw [P.as_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [dehomog, MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, MvPolynomial.algebraMap_eq]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ]
  simp [homogMonom_apply_succ]

lemma coeff_homogPoly_eq {R : Type*} [CommRing R] {n' : ℕ} {m₀ : ℕ}
    (P : MvPolynomial (Fin n') R) (β : Fin (n' + 1) →₀ ℕ) :
    (homogPoly m₀ P).coeff β =
      if ∃ α ∈ P.support, homogMonom m₀ α = β then
        P.coeff (β.comapDomain Fin.succ (Fin.succ_injective n').injOn)
      else 0 := by
  classical
  rw [homogPoly, MvPolynomial.coeff_sum]
  split_ifs with hex
  · rcases hex with ⟨α₀, hα₀, hβ⟩
    have hα₀_eq : β.comapDomain Fin.succ (Fin.succ_injective n').injOn = α₀ := by
      ext j; rw [← hβ]; simp [homogMonom_apply_succ]
    rw [hα₀_eq, Finset.sum_eq_single α₀]
    · rw [MvPolynomial.coeff_monomial, if_pos hβ]
    · intro α hα hne
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro heq
      apply hne
      ext j
      have h1 := congrArg (fun f => f j.succ) (heq.trans hβ.symm)
      simpa [homogMonom_apply_succ] using h1
    · intro h; exact absurd hα₀ h
  · refine Finset.sum_eq_zero fun α hα => ?_
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro heq
    exact hex ⟨α, hα, heq⟩

/-- Any factorization of a nonzero homogeneous polynomial over a domain consists of homogeneous
factors whose degrees sum to the original degree. -/
lemma isHomogeneous_factors_of_mul {E : Type*} [Field E] {N m : ℕ}
    {A B : MvPolynomial (Fin N) E} (hAB : (A * B).IsHomogeneous m) (hA0 : A ≠ 0) (hB0 : B ≠ 0) :
    A.IsHomogeneous A.totalDegree ∧ B.IsHomogeneous B.totalDegree ∧
      A.totalDegree + B.totalDegree = m := by
  classical
  have hAB0 : A * B ≠ 0 := mul_ne_zero hA0 hB0
  have hdeg_eq : A.totalDegree + B.totalDegree = m := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain hA0 hB0, hAB.totalDegree hAB0]
  have hex_min : ∀ P : MvPolynomial (Fin N) E, P ≠ 0 →
      ∃ d : ℕ, MvPolynomial.homogeneousComponent d P ≠ 0 ∧
        ∀ k < d, MvPolynomial.homogeneousComponent k P = 0 := by
    intro P hP
    have hex : ∃ d, MvPolynomial.homogeneousComponent d P ≠ 0 := by
      by_contra hall; push Not at hall
      have hsum := MvPolynomial.sum_homogeneousComponent P
      rw [Finset.sum_eq_zero (fun k _ => hall k)] at hsum
      exact hP hsum.symm
    exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk => of_not_not (Nat.find_min hex hk)⟩
  obtain ⟨dA, hdA_ne, hdA_min⟩ := hex_min A hA0
  obtain ⟨dB, hdB_ne, hdB_min⟩ := hex_min B hB0
  have hcomp_mul : MvPolynomial.homogeneousComponent (dA + dB) (A * B) =
      MvPolynomial.homogeneousComponent dA A * MvPolynomial.homogeneousComponent dB B := by
    have hA_sum := (MvPolynomial.sum_homogeneousComponent A).symm
    have hB_sum := (MvPolynomial.sum_homogeneousComponent B).symm
    have heq : MvPolynomial.homogeneousComponent (dA + dB) (A * B) =
        ∑ i ∈ Finset.range (A.totalDegree + 1), ∑ j ∈ Finset.range (B.totalDegree + 1),
          MvPolynomial.homogeneousComponent (dA + dB)
            (MvPolynomial.homogeneousComponent i A * MvPolynomial.homogeneousComponent j B) := by
      conv_lhs => rw [hA_sum, hB_sum]
      simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
    rw [heq]
    have hdA_le : dA ∈ Finset.range (A.totalDegree + 1) := by
      rw [Finset.mem_range]; by_contra h; push Not at h
      exact hdA_ne (MvPolynomial.homogeneousComponent_eq_zero _ _ (by omega))
    have hdB_le : dB ∈ Finset.range (B.totalDegree + 1) := by
      rw [Finset.mem_range]; by_contra h; push Not at h
      exact hdB_ne (MvPolynomial.homogeneousComponent_eq_zero _ _ (by omega))
    rw [Finset.sum_eq_single dA]
    · rw [Finset.sum_eq_single dB]
      · rw [MvPolynomial.homogeneousComponent_of_mem
          ((MvPolynomial.homogeneousComponent_isHomogeneous dA A).mul
           (MvPolynomial.homogeneousComponent_isHomogeneous dB B)), if_pos rfl]
      · intro j _ hne
        rw [MvPolynomial.homogeneousComponent_of_mem
          ((MvPolynomial.homogeneousComponent_isHomogeneous dA A).mul
           (MvPolynomial.homogeneousComponent_isHomogeneous j B)), if_neg (by omega)]
      · intro h; exact absurd hdB_le h
    · intro i _ hne
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [MvPolynomial.homogeneousComponent_of_mem
        ((MvPolynomial.homogeneousComponent_isHomogeneous i A).mul
         (MvPolynomial.homogeneousComponent_isHomogeneous j B))]
      split_ifs with hij
      · by_cases hi : i < dA
        · rw [hdA_min i hi, zero_mul]
        · have hj : j < dB := by omega
          rw [hdB_min j hj, mul_zero]
      · rfl
    · intro h; exact absurd hdA_le h
  have hmin_eq : dA + dB = m := by
    by_contra hne
    have h0 : MvPolynomial.homogeneousComponent (dA + dB) (A * B) = 0 := by
      rw [MvPolynomial.homogeneousComponent_of_mem hAB, if_neg hne]
    rw [hcomp_mul] at h0
    exact mul_ne_zero hdA_ne hdB_ne h0
  have hdA_le : dA ≤ A.totalDegree := by
    by_contra h; push Not at h
    exact hdA_ne (MvPolynomial.homogeneousComponent_eq_zero _ _ (by omega))
  have hdB_le : dB ≤ B.totalDegree := by
    by_contra h; push Not at h
    exact hdB_ne (MvPolynomial.homogeneousComponent_eq_zero _ _ (by omega))
  have hdA_eq : dA = A.totalDegree := by omega
  have hdB_eq : dB = B.totalDegree := by omega
  have hhom_of : ∀ (P : MvPolynomial (Fin N) E),
      (∀ k < P.totalDegree, MvPolynomial.homogeneousComponent k P = 0) →
      P.IsHomogeneous P.totalDegree := by
    intro P hmin
    have hsum : P = MvPolynomial.homogeneousComponent P.totalDegree P := by
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P]
      rw [Finset.sum_eq_single P.totalDegree]
      · intro k hk hne
        exact hmin k (by rw [Finset.mem_range] at hk; omega)
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
    conv_lhs => rw [hsum]
    exact MvPolynomial.homogeneousComponent_isHomogeneous P.totalDegree P
  have hA_hom := hhom_of A (hdA_eq ▸ hdA_min)
  have hB_hom := hhom_of B (hdB_eq ▸ hdB_min)
  exact ⟨hA_hom, hB_hom, hdeg_eq⟩

lemma isUnit_iff_totalDegree_zero {E : Type*} [Field E] {N : ℕ}
    {P : MvPolynomial (Fin N) E} (hP : P ≠ 0) :
    IsUnit P ↔ P.totalDegree = 0 := by
  constructor
  · intro hu
    rcases hu.exists_right_inv with ⟨Q, hQ⟩
    have hQ0 : Q ≠ 0 := by intro h0; rw [h0, mul_zero] at hQ; exact zero_ne_one hQ
    have hdeg := MvPolynomial.totalDegree_mul_of_isDomain hP hQ0
    rw [hQ, MvPolynomial.totalDegree_one] at hdeg
    omega
  · intro hdeg
    have hC : P = MvPolynomial.C (MvPolynomial.constantCoeff P) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
    rw [hC]
    have hc : MvPolynomial.constantCoeff P ≠ 0 := by
      intro h0; rw [h0, map_zero] at hC; exact hP hC
    exact (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C

/-- For a polynomial `P ∈ E[v_1, ..., v_{n'}]` of total degree `m₀ ≥ 1`, `P` is irreducible iff
its degree-`m₀` homogenization `homogPoly m₀ P` is irreducible. -/
lemma irreducible_iff_homogPoly {E : Type*} [Field E] {n' m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    {P : MvPolynomial (Fin n') E} (hP_deg : P.totalDegree = m₀) :
    Irreducible P ↔ Irreducible (homogPoly m₀ P) := by
  have hP0 : P ≠ 0 := by intro h0; simp [h0] at hP_deg; omega
  have hH_hom : (homogPoly m₀ P).IsHomogeneous m₀ := homogPoly_isHomogeneous (le_of_eq hP_deg)
  have hH0 : homogPoly m₀ P ≠ 0 := by
    intro h0; have := congrArg dehomog h0; rw [dehomog_homogPoly, map_zero] at this; exact hP0 this
  have hH_deg : (homogPoly m₀ P).totalDegree = m₀ := hH_hom.totalDegree hH0
  have hH_notUnit : ¬ IsUnit (homogPoly m₀ P) := by
    rw [isUnit_iff_totalDegree_zero hH0, hH_deg]; omega
  have hP_notUnit : ¬ IsUnit P := by
    rw [isUnit_iff_totalDegree_zero hP0, hP_deg]; omega
  -- Helper: for any homogeneous `Q` of degree `dQ`, `dehomog Q` determines `Q` on `β 0 = 0`, and
  -- if `dehomog Q` is a unit with `dQ > 0`, then `X 0 ∣ Q`.
  have hX0_dvd_of_dehomog_unit : ∀ (Q : MvPolynomial (Fin (n' + 1)) E) (dQ : ℕ),
      Q.IsHomogeneous dQ → 0 < dQ → IsUnit (dehomog Q) → MvPolynomial.X 0 ∣ Q := by
    intro Q dQ hQ_hom hdQ huQ
    have hdeQ0 : dehomog Q ≠ 0 := huQ.ne_zero
    have hdeQ_deg : (dehomog Q).totalDegree = 0 := (isUnit_iff_totalDegree_zero hdeQ0).mp huQ
    have hQ_X0 : ∀ β ∈ Q.support, β 0 ≠ 0 := by
      intro β hβ hβ0
      have hβ_sum : β.sum (fun _ k => k) = dQ := by
        rw [← weight_one_eq_sum]; exact hQ_hom (MvPolynomial.mem_support_iff.mp hβ)
      have hprod_eval : ∀ γ : Fin (n' + 1) →₀ ℕ,
          (γ.prod fun i k => (Fin.cases (1 : MvPolynomial (Fin n') E) MvPolynomial.X i) ^ k) =
          MvPolynomial.monomial (γ.comapDomain Fin.succ (Fin.succ_injective n').injOn) 1 := by
        intro γ
        rw [MvPolynomial.monomial_eq, map_one, one_mul,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ]
        simp
      have hcoeff_de : (dehomog Q).coeff (β.comapDomain Fin.succ (Fin.succ_injective n').injOn) =
          Q.coeff β := by
        conv_lhs => rw [Q.as_sum, map_sum, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single β]
        · rw [dehomog, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul,
            hprod_eval β, MvPolynomial.coeff_monomial, if_pos rfl, mul_one]
        · intro γ hγ hne
          rw [dehomog, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul,
            hprod_eval γ, MvPolynomial.coeff_monomial, if_neg, mul_zero]
          intro heq; apply hne
          have hγ_sum : γ.sum (fun _ k => k) = dQ := by
            rw [← weight_one_eq_sum]; exact hQ_hom (MvPolynomial.mem_support_iff.mp hγ)
          ext i; refine Fin.cases ?_ ?_ i
          · have hsγ : γ 0 + (γ.comapDomain Fin.succ (Fin.succ_injective n').injOn).sum (fun _ k => k) = dQ := by
              rw [← hγ_sum, Finsupp.sum_fintype _ _ (fun _ => rfl),
                Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ]; rfl
            have hsβ : β 0 + (β.comapDomain Fin.succ (Fin.succ_injective n').injOn).sum (fun _ k => k) = dQ := by
              rw [← hβ_sum, Finsupp.sum_fintype _ _ (fun _ => rfl),
                Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ]; rfl
            rw [heq] at hsγ; omega
          · intro j; simpa using congrArg (fun f => f j) heq
        · intro h; exact absurd hβ h
      have hmem_de : β.comapDomain Fin.succ (Fin.succ_injective n').injOn ∈ (dehomog Q).support := by
        rw [MvPolynomial.mem_support_iff, hcoeff_de]
        exact MvPolynomial.mem_support_iff.mp hβ
      have hdeg_le : (β.comapDomain Fin.succ (Fin.succ_injective n').injOn).sum (fun _ k => k) ≤
          (dehomog Q).totalDegree :=
        Finset.le_sup (f := fun s => s.sum fun _ k => k) hmem_de
      have hsum_succ : (β.comapDomain Fin.succ (Fin.succ_injective n').injOn).sum (fun _ k => k) = dQ := by
        rw [← hβ_sum, Finsupp.sum_fintype _ _ (fun _ => rfl),
          Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ, hβ0, zero_add]; rfl
      omega
    refine ⟨∑ β ∈ Q.support, MvPolynomial.monomial (β - Finsupp.single 0 1) (Q.coeff β), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [Q.as_sum]
    refine Finset.sum_congr rfl fun β hβ => ?_
    have hmul_mon : MvPolynomial.X (0 : Fin (n' + 1)) *
        MvPolynomial.monomial (β - Finsupp.single 0 1) (Q.coeff β) =
        MvPolynomial.monomial (Finsupp.single 0 1 + (β - Finsupp.single 0 1)) (Q.coeff β) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    rw [hmul_mon]
    refine congrArg (fun d => MvPolynomial.monomial d (Q.coeff β)) ?_
    ext i; refine Fin.cases ?_ ?_ i
    · have h0 := hQ_X0 β hβ
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    · intro j
      simp [Finsupp.single_apply, Fin.succ_ne_zero]
  have hX0_ndvd : ¬ (MvPolynomial.X 0 ∣ homogPoly m₀ P) := by
    intro ⟨Q, hQ⟩
    have hne : P.support.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact hP0 (MvPolynomial.support_eq_empty.mp hemp)
    obtain ⟨α, hα_mem, hα_max⟩ := Finset.exists_mem_eq_sup P.support hne
      (fun s => s.sum fun _ k => k)
    have hα_deg : α.sum (fun _ k => k) = m₀ := by
      have : P.totalDegree = α.sum (fun _ k => k) := hα_max; omega
    have hc_ne : (homogPoly m₀ P).coeff (homogMonom m₀ α) ≠ 0 := by
      rw [coeff_homogPoly_eq, if_pos ⟨α, hα_mem, rfl⟩]
      have hco : (homogMonom m₀ α).comapDomain Fin.succ (Fin.succ_injective n').injOn = α := by
        ext j; simp [homogMonom_apply_succ]
      rw [hco]
      exact MvPolynomial.mem_support_iff.mp hα_mem
    rw [hQ, MvPolynomial.coeff_X_mul'] at hc_ne
    have h0 : homogMonom m₀ α 0 = 0 := by rw [homogMonom_apply_zero, hα_deg, Nat.sub_self]
    simp [h0] at hc_ne
  constructor
  · intro hPirr
    refine ⟨hH_notUnit, fun A B hAB => ?_⟩
    have hA0 : A ≠ 0 := fun h0 => hH0 (by rw [hAB, h0, zero_mul])
    have hB0 : B ≠ 0 := fun h0 => hH0 (by rw [hAB, h0, mul_zero])
    obtain ⟨hA_hom, hB_hom, _⟩ := isHomogeneous_factors_of_mul (hAB ▸ hH_hom) hA0 hB0
    have hde : P = dehomog A * dehomog B := by
      have := congrArg dehomog hAB
      rwa [dehomog_homogPoly, map_mul] at this
    rcases hPirr.isUnit_or_isUnit hde with huA | huB
    · left
      by_cases hdA : A.totalDegree = 0
      · exact (isUnit_iff_totalDegree_zero hA0).mpr hdA
      · exact absurd (dvd_trans (hX0_dvd_of_dehomog_unit A A.totalDegree hA_hom (Nat.pos_of_ne_zero hdA) huA)
          ⟨B, hAB⟩) hX0_ndvd
    · right
      by_cases hdB : B.totalDegree = 0
      · exact (isUnit_iff_totalDegree_zero hB0).mpr hdB
      · exact absurd (dvd_trans (hX0_dvd_of_dehomog_unit B B.totalDegree hB_hom (Nat.pos_of_ne_zero hdB) huB)
          ⟨A, by rw [hAB, mul_comm]⟩) hX0_ndvd
  · intro hHirr
    refine ⟨hP_notUnit, fun A B hAB => ?_⟩
    have hA0 : A ≠ 0 := fun h0 => hP0 (by rw [hAB, h0, zero_mul])
    have hB0 : B ≠ 0 := fun h0 => hP0 (by rw [hAB, h0, mul_zero])
    have hdeg_sum : A.totalDegree + B.totalDegree = m₀ := by
      rw [← MvPolynomial.totalDegree_mul_of_isDomain hA0 hB0, ← hAB, hP_deg]
    have hmul : homogPoly m₀ P = homogPoly A.totalDegree A * homogPoly B.totalDegree B := by
      have h1 : (homogPoly A.totalDegree A * homogPoly B.totalDegree B).IsHomogeneous m₀ := by
        rw [← hdeg_sum]
        exact (homogPoly_isHomogeneous le_rfl).mul (homogPoly_isHomogeneous le_rfl)
      have hde_eq : dehomog (homogPoly m₀ P) =
          dehomog (homogPoly A.totalDegree A * homogPoly B.totalDegree B) := by
        rw [map_mul, dehomog_homogPoly, dehomog_homogPoly, dehomog_homogPoly, hAB]
      ext β
      by_cases hβ : β.sum (fun _ k => k) = m₀
      · have hsame : ∀ Q : MvPolynomial (Fin (n' + 1)) E, Q.IsHomogeneous m₀ →
            Q.coeff β =
              (dehomog Q).coeff (β.comapDomain Fin.succ (Fin.succ_injective n').injOn) := by
          · intro Q hQ
            conv_rhs => rw [Q.as_sum, map_sum, MvPolynomial.coeff_sum]
            have hprod_eval : ∀ γ : Fin (n' + 1) →₀ ℕ,
                (γ.prod fun i k => (Fin.cases (1 : MvPolynomial (Fin n') E) MvPolynomial.X i) ^ k) =
                MvPolynomial.monomial (γ.comapDomain Fin.succ (Fin.succ_injective n').injOn) 1 := by
              intro γ
              rw [MvPolynomial.monomial_eq, map_one, one_mul,
                Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
                Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ]
              simp
            by_cases hβQ : β ∈ Q.support
            · rw [Finset.sum_eq_single β]
              · rw [dehomog, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul,
                  hprod_eval β, MvPolynomial.coeff_monomial, if_pos rfl, mul_one]
              · intro γ hγ hne
                rw [dehomog, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul,
                  hprod_eval γ, MvPolynomial.coeff_monomial, if_neg, mul_zero]
                intro heq; apply hne
                have hγ_sum : γ.sum (fun _ k => k) = m₀ := by
                  rw [← weight_one_eq_sum]; exact hQ (MvPolynomial.mem_support_iff.mp hγ)
                ext i; refine Fin.cases ?_ ?_ i
                · have hsγ : γ 0 + (γ.comapDomain Fin.succ (Fin.succ_injective n').injOn).sum (fun _ k => k) = m₀ := by
                    rw [← hγ_sum, Finsupp.sum_fintype _ _ (fun _ => rfl),
                      Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ]; rfl
                  have hsβ : β 0 + (β.comapDomain Fin.succ (Fin.succ_injective n').injOn).sum (fun _ k => k) = m₀ := by
                    rw [← hβ, Finsupp.sum_fintype _ _ (fun _ => rfl),
                      Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ]; rfl
                  rw [heq] at hsγ; omega
                · intro j; simpa using congrArg (fun f => f j) heq
              · intro h; exact absurd hβQ h
            · rw [Finsupp.notMem_support_iff.mp hβQ, Finset.sum_eq_zero]
              intro γ hγ
              rw [dehomog, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul,
                hprod_eval γ, MvPolynomial.coeff_monomial, if_neg, mul_zero]
              intro heq
              have hγ_sum : γ.sum (fun _ k => k) = m₀ := by
                rw [← weight_one_eq_sum]; exact hQ (MvPolynomial.mem_support_iff.mp hγ)
              have hγeq : γ = β := by
                ext i; refine Fin.cases ?_ ?_ i
                · have hsγ : γ 0 + (γ.comapDomain Fin.succ (Fin.succ_injective n').injOn).sum (fun _ k => k) = m₀ := by
                    rw [← hγ_sum, Finsupp.sum_fintype _ _ (fun _ => rfl),
                      Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ]; rfl
                  have hsβ : β 0 + (β.comapDomain Fin.succ (Fin.succ_injective n').injOn).sum (fun _ k => k) = m₀ := by
                    rw [← hβ, Finsupp.sum_fintype _ _ (fun _ => rfl),
                      Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ]; rfl
                  rw [heq] at hsγ; omega
                · intro j; simpa using congrArg (fun f => f j) heq
              exact hβQ (hγeq ▸ hγ)
        rw [hsame _ hH_hom, hsame _ h1, hde_eq]
      · have hβ' : Finsupp.degree β ≠ m₀ := hβ
        rw [hH_hom.coeff_eq_zero hβ', h1.coeff_eq_zero hβ']
    rcases hHirr.isUnit_or_isUnit hmul with huA | huB
    · left
      have hHA0 : homogPoly A.totalDegree A ≠ 0 := huA.ne_zero
      have hdeg0 : (homogPoly A.totalDegree A).totalDegree = 0 :=
        (isUnit_iff_totalDegree_zero hHA0).mp huA
      rw [(homogPoly_isHomogeneous le_rfl).totalDegree hHA0] at hdeg0
      exact (isUnit_iff_totalDegree_zero hA0).mpr hdeg0
    · right
      have hHB0 : homogPoly B.totalDegree B ≠ 0 := huB.ne_zero
      have hdeg0 : (homogPoly B.totalDegree B).totalDegree = 0 :=
        (isUnit_iff_totalDegree_zero hHB0).mp huB
      rw [(homogPoly_isHomogeneous le_rfl).totalDegree hHB0] at hdeg0
      exact (isUnit_iff_totalDegree_zero hB0).mpr hdeg0

end SharedHelpers

/-! ## 2. Quadratic Form Symmetric Matrix and `quad_specialization_bound` -/

section QuadBound

/-- The Hessian (symmetric) matrix `M_{i,j} = ∂_i ∂_j Q (0)` of a homogeneous quadratic `Q`. -/
private noncomputable def quadMatrix {R : Type*} [CommRing R] {N : ℕ}
    (Q : MvPolynomial (Fin N) R) : Matrix (Fin N) (Fin N) R :=
  fun i j => MvPolynomial.constantCoeff (MvPolynomial.pderiv i (MvPolynomial.pderiv j Q))

private lemma quadMatrix_symm {R : Type*} [CommRing R] {N : ℕ}
    (Q : MvPolynomial (Fin N) R) (i j : Fin N) :
    quadMatrix Q i j = quadMatrix Q j i := by
  simp only [quadMatrix, MvPolynomial.pderiv_comm]

private lemma quadMatrix_map {R S : Type*} [CommRing R] [CommRing S] {N : ℕ}
    (f : R →+* S) (Q : MvPolynomial (Fin N) R) :
    quadMatrix (MvPolynomial.map f Q) = (quadMatrix Q).map f := by
  ext i j
  simp only [quadMatrix, Matrix.map_apply, MvPolynomial.pderiv_map,
    MvPolynomial.constantCoeff_map]

/-- For a homogeneous quadratic `Q`, `2 * Q = ∑ i, ∑ j, C (M i j) * X i * X j`. -/
private lemma two_mul_eq_quadMatrix_sum {R : Type*} [CommRing R] {N : ℕ}
    {Q : MvPolynomial (Fin N) R} (hQ : Q.IsHomogeneous 2) :
    (2 : MvPolynomial (Fin N) R) * Q =
      ∑ i : Fin N, ∑ j : Fin N,
        MvPolynomial.C (quadMatrix Q i j) * MvPolynomial.X i * MvPolynomial.X j := by
  have hQ_sum : Q = ∑ d ∈ Q.support, MvPolynomial.monomial d (Q.coeff d) := Q.as_sum
  have hmon : ∀ d : Fin N →₀ ℕ, d.sum (fun _ k => k) = 2 → ∀ c : R,
      (2 : MvPolynomial (Fin N) R) * MvPolynomial.monomial d c =
        ∑ i : Fin N, ∑ j : Fin N,
          MvPolynomial.C (quadMatrix (MvPolynomial.monomial d c) i j) *
            MvPolynomial.X i * MvPolynomial.X j := by
    intro d hd c
    -- A degree-2 monomial is `single a 1 + single b 1` for some `a, b : Fin N`.
    have hex : ∃ a b : Fin N, d = Finsupp.single a 1 + Finsupp.single b 1 := by
      have hne : d.support.Nonempty := by
        by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
        have : d.sum (fun _ k => k) = 0 := by simp [Finsupp.sum, h]
        omega
      obtain ⟨a, ha⟩ := hne
      have hda : 1 ≤ d a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)
      let d' := d - Finsupp.single a 1
      have hd'_sum : d'.sum (fun _ k => k) = 1 := by
        have hadd : d = d' + Finsupp.single a 1 := by
          ext x; by_cases hx : x = a
          · subst hx; simp [d']; omega
          · simp [d', hx]
        have hs := congrArg (fun f : Fin N →₀ ℕ => f.sum (fun _ k => k)) hadd
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl] at hs
        omega
      have hne' : d'.support.Nonempty := by
        by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
        have : d'.sum (fun _ k => k) = 0 := by simp [Finsupp.sum, h]
        omega
      obtain ⟨b, hb⟩ := hne'
      have hdb : 1 ≤ d' b := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hb)
      have hd'_eq : d' = Finsupp.single b 1 := by
        ext x
        have hle : d' b ≤ d'.sum (fun _ k => k) :=
          Finset.single_le_sum (f := fun y => d' y) (fun _ _ => Nat.zero_le _) hb
        by_cases hx : x = b
        · subst hx; simp; omega
        · simp [hx]
          by_contra hne0
          have hmemx : x ∈ d'.support := Finsupp.mem_support_iff.mpr hne0
          have h2 : d' x + d' b ≤ d'.sum (fun _ k => k) := by
            have := Finset.add_le_sum (f := fun y => d' y) (fun _ _ => Nat.zero_le _) hmemx hb hx
            exact this
          omega
      refine ⟨a, b, ?_⟩
      ext x; by_cases hx : x = a
      · have h1 : d' x = (Finsupp.single b 1) x := congrArg (fun f => f x) hd'_eq
        simp only [d', hx, Finsupp.tsub_apply, Finsupp.single_eq_same] at h1
        simp only [hx, Finsupp.add_apply, Finsupp.single_eq_same]
        omega
      · have h1 : d' x = (Finsupp.single b 1) x := congrArg (fun f => f x) hd'_eq
        simp only [d', Finsupp.tsub_apply, Finsupp.single_apply, if_neg (Ne.symm hx), Nat.sub_zero] at h1
        simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hx), zero_add]
        exact h1
    rcases hex with ⟨a, b, rfl⟩
    have hmon_eq : MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1) c =
        MvPolynomial.C c * MvPolynomial.X a * MvPolynomial.X b := by
      rw [MvPolynomial.C_apply, MvPolynomial.X, MvPolynomial.X,
        MvPolynomial.monomial_mul, MvPolynomial.monomial_mul]
      simp
    rw [hmon_eq]
    have hpd : ∀ i j : Fin N,
        quadMatrix (MvPolynomial.C c * MvPolynomial.X a * MvPolynomial.X b) i j =
          (if i = a ∧ j = b then c else 0) + (if i = b ∧ j = a then c else 0) := by
      intro i j
      simp only [quadMatrix, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X,
        zero_mul, zero_add, mul_zero, add_zero, map_add, map_mul, Pi.single_apply,
        MvPolynomial.constantCoeff_C, MvPolynomial.constantCoeff_X]
      by_cases hia : i = a <;> by_cases hjb : j = b <;>
        by_cases hib : i = b <;> by_cases hja : j = a <;>
        grind
    simp_rw [hpd, map_add, add_mul, Finset.sum_add_distrib]
    have hs1 : (∑ i : Fin N, ∑ j : Fin N,
        MvPolynomial.C (if i = a ∧ j = b then c else 0) * MvPolynomial.X i * MvPolynomial.X j) =
        MvPolynomial.C c * MvPolynomial.X a * MvPolynomial.X b := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro j _ hjb; simp [hjb]
        · intro h; exact absurd (Finset.mem_univ b) h
      · intro i _ hia; refine Finset.sum_eq_zero fun j _ => ?_; simp [hia]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hs2 : (∑ i : Fin N, ∑ j : Fin N,
        MvPolynomial.C (if i = b ∧ j = a then c else 0) * MvPolynomial.X i * MvPolynomial.X j) =
        MvPolynomial.C c * MvPolynomial.X b * MvPolynomial.X a := by
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro j _ hja; simp [hja]
        · intro h; exact absurd (Finset.mem_univ a) h
      · intro i _ hib; refine Finset.sum_eq_zero fun j _ => ?_; simp [hib]
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [hs1, hs2]; ring
  conv_lhs => rw [hQ_sum, Finset.mul_sum]
  have hquad_sum : ∀ i j : Fin N,
      quadMatrix Q i j = ∑ d ∈ Q.support, quadMatrix (MvPolynomial.monomial d (Q.coeff d)) i j := by
    intro i j
    conv_lhs => rw [hQ_sum]
    simp only [quadMatrix, map_sum]
  simp_rw [hquad_sum, map_sum, Finset.sum_mul]
  trans ∑ d ∈ Q.support, ∑ i : Fin N, ∑ j : Fin N,
      MvPolynomial.C (quadMatrix (MvPolynomial.monomial d (Q.coeff d)) i j) *
        MvPolynomial.X i * MvPolynomial.X j
  · refine Finset.sum_congr rfl fun d hd =>
      hmon d (by rw [← weight_one_eq_sum]; exact hQ (MvPolynomial.mem_support_iff.mp hd)) _
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]

/-- A nonzero homogeneous quadratic form over an algebraically closed char-0 field is irreducible
iff its symmetric matrix has a nonzero `3 × 3` minor. -/
private lemma quad_irred_iff_minor {E : Type} [Field E] [CharZero E] [IsAlgClosed E] {N : ℕ}
    {Q : MvPolynomial (Fin N) E} (hQ_hom : Q.IsHomogeneous 2) (hQ0 : Q ≠ 0) :
    Irreducible Q ↔ ∃ r c : Fin 3 → Fin N, ((quadMatrix Q).submatrix r c).det ≠ 0 := by
  have h2ne : (2 : E) ≠ 0 := two_ne_zero
  set M := quadMatrix Q
  have hMsym : ∀ i j, M i j = M j i := quadMatrix_symm Q
  have h2Q : (2 : MvPolynomial (Fin N) E) * Q =
      ∑ i : Fin N, ∑ j : Fin N, MvPolynomial.C (M i j) * MvPolynomial.X i * MvPolynomial.X j :=
    two_mul_eq_quadMatrix_sum hQ_hom
  constructor
  · intro hQirr
    by_contra hall
    push Not at hall
    have hM_ne : ∃ i j, M i j ≠ 0 := by
      by_contra h0; push Not at h0
      have h2Q0 : (2 : MvPolynomial (Fin N) E) * Q = 0 := by
        rw [h2Q]
        exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
          rw [h0 i j, map_zero, zero_mul, zero_mul]
      have h2C : (2 : MvPolynomial (Fin N) E) = MvPolynomial.C (2 : E) := by rw [map_ofNat]
      rw [h2C] at h2Q0
      rcases mul_eq_zero.mp h2Q0 with hC0 | hQ0'
      · exact h2ne (MvPolynomial.C_eq_zero.mp hC0)
      · exact hQ0 hQ0'
    -- Helper: a factorization `C c * Q = L₁ * L₂` with `c ≠ 0` and `L₁, L₂` homogeneous of degree 1
    -- contradicts `Irreducible Q`.
    have hcontra_of_lin : ∀ (c : E) (L₁ L₂ : MvPolynomial (Fin N) E), c ≠ 0 →
        L₁.IsHomogeneous 1 → L₂.IsHomogeneous 1 → MvPolynomial.C c * Q = L₁ * L₂ → False := by
      intro c L₁ L₂ hc hL₁ hL₂ heq
      have hQ_eq : Q = (MvPolynomial.C c⁻¹ * L₁) * L₂ := by
        have := congrArg (MvPolynomial.C c⁻¹ * ·) heq
        simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at this
        exact this
      have hL₁0 : MvPolynomial.C c⁻¹ * L₁ ≠ 0 := fun h0 => hQ0 (by rw [hQ_eq, h0, zero_mul])
      have hL₂0 : L₂ ≠ 0 := fun h0 => hQ0 (by rw [hQ_eq, h0, mul_zero])
      have hL₁_hom : (MvPolynomial.C c⁻¹ * L₁).IsHomogeneous 1 := by
        simpa using (MvPolynomial.isHomogeneous_C (Fin N) c⁻¹).mul hL₁
      rcases hQirr.isUnit_or_isUnit hQ_eq with hu1 | hu2
      · have := (isUnit_iff_totalDegree_zero hL₁0).mp hu1
        rw [hL₁_hom.totalDegree hL₁0] at this; omega
      · have := (isUnit_iff_totalDegree_zero hL₂0).mp hu2
        rw [hL₂.totalDegree hL₂0] at this; omega
    by_cases hdiag : ∃ i : Fin N, M i i ≠ 0
    · rcases hdiag with ⟨i, hii⟩
      let L : MvPolynomial (Fin N) E := ∑ k : Fin N, MvPolynomial.C (M i k) * MvPolynomial.X k
      have hL_hom : L.IsHomogeneous 1 := MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => by
        simpa using (MvPolynomial.isHomogeneous_C (Fin N) (M i k)).mul (MvPolynomial.isHomogeneous_X E k)
      let M' : Fin N → Fin N → E := fun k l => M i i * M k l - M i k * M i l
      have hM'_sym : ∀ k l, M' k l = M' l k := fun k l => by simp only [M', hMsym k l]; ring
      have hM'_minor : ∀ k₁ k₂ l₁ l₂, M' k₁ l₁ * M' k₂ l₂ - M' k₁ l₂ * M' k₂ l₁ = 0 := by
        intro k₁ k₂ l₁ l₂
        have hdet := hall ![i, k₁, k₂] ![i, l₁, l₂]
        rw [Matrix.det_fin_three] at hdet
        simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at hdet
        have hsym1 : M k₁ i = M i k₁ := hMsym k₁ i
        have hsym2 : M k₂ i = M i k₂ := hMsym k₂ i
        have hident : M' k₁ l₁ * M' k₂ l₂ - M' k₁ l₂ * M' k₂ l₁ =
            M i i * (M i i * M k₁ l₁ * M k₂ l₂ - M i i * M k₁ l₂ * M k₂ l₁ -
              M i l₁ * M k₁ i * M k₂ l₂ + M i l₁ * M k₁ l₂ * M k₂ i +
              M i l₂ * M k₁ i * M k₂ l₁ - M i l₂ * M k₁ l₁ * M k₂ i) := by
          simp only [M', hsym1, hsym2]; ring
        rw [hident]
        have hdet' : M i i * M k₁ l₁ * M k₂ l₂ - M i i * M k₁ l₂ * M k₂ l₁ -
            M i l₁ * M k₁ i * M k₂ l₂ + M i l₁ * M k₁ l₂ * M k₂ i +
            M i l₂ * M k₁ i * M k₂ l₁ - M i l₂ * M k₁ l₁ * M k₂ i = 0 := by
          linear_combination hdet
        rw [hdet', mul_zero]
      have hQ_sub : MvPolynomial.C (2 * M i i) * Q - L * L =
          ∑ k : Fin N, ∑ l : Fin N, MvPolynomial.C (M' k l) * MvPolynomial.X k * MvPolynomial.X l := by
        have h1 : MvPolynomial.C (2 * M i i) * Q = MvPolynomial.C (M i i) * ((2 : MvPolynomial (Fin N) E) * Q) := by
          rw [map_mul, map_ofNat]; ring
        rw [h1, h2Q, Finset.mul_sum]
        have hLL : L * L = ∑ k : Fin N, ∑ l : Fin N,
            MvPolynomial.C (M i k * M i l) * MvPolynomial.X k * MvPolynomial.X l := by
          simp only [L, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          rw [map_mul]; ring
        rw [hLL, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [M', map_sub, map_mul]; ring
      by_cases hM'0 : ∀ k l, M' k l = 0
      · have heq : MvPolynomial.C (2 * M i i) * Q = L * L := by
          have : MvPolynomial.C (2 * M i i) * Q - L * L = 0 := by rw [hQ_sub]; simp [hM'0]
          exact sub_eq_zero.mp this
        exact hcontra_of_lin (2 * M i i) L L (mul_ne_zero h2ne hii) hL_hom hL_hom heq
      · push Not at hM'0
        rcases hM'0 with ⟨a, b, hab⟩
        have haa : M' a a ≠ 0 := by
          intro h0
          have hm := hM'_minor a b a b
          rw [h0, zero_mul, zero_sub, hM'_sym b a, neg_eq_zero] at hm
          exact hab (mul_self_eq_zero.mp hm)
        let L' : MvPolynomial (Fin N) E := ∑ k : Fin N, MvPolynomial.C (M' a k) * MvPolynomial.X k
        have hL'_hom : L'.IsHomogeneous 1 := MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => by
          simpa using (MvPolynomial.isHomogeneous_C (Fin N) (M' a k)).mul (MvPolynomial.isHomogeneous_X E k)
        have hM'_rank1 : ∀ k l, M' a a * M' k l = M' a k * M' a l := by
          intro k l
          have hm := hM'_minor a k a l
          rw [hM'_sym k a] at hm
          linear_combination hm
        have hQ_sum2 : MvPolynomial.C (2 * M i i * M' a a) * Q =
            MvPolynomial.C (M' a a) * (L * L) + L' * L' := by
          have h1 : MvPolynomial.C (M' a a) * (MvPolynomial.C (2 * M i i) * Q - L * L) = L' * L' := by
            rw [hQ_sub, Finset.mul_sum]
            have hL'L' : L' * L' = ∑ k : Fin N, ∑ l : Fin N,
                MvPolynomial.C (M' a k * M' a l) * MvPolynomial.X k * MvPolynomial.X l := by
              simp only [L', Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
              rw [map_mul]; ring
            rw [hL'L']
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [← mul_assoc, ← mul_assoc, ← map_mul, hM'_rank1 k l]
          have h2 : MvPolynomial.C (2 * M i i * M' a a) * Q =
              MvPolynomial.C (M' a a) * (MvPolynomial.C (2 * M i i) * Q) := by
            rw [map_mul]; ring
          rw [h2]; linear_combination h1
        obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (M' a a) (by omega : 0 < 2)
        obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : E) (by omega : 0 < 2)
        have hfact : MvPolynomial.C (2 * M i i * M' a a) * Q =
            (MvPolynomial.C α * L + MvPolynomial.C β * L') *
            (MvPolynomial.C α * L - MvPolynomial.C β * L') := by
          rw [hQ_sum2]
          have hα2 : (MvPolynomial.C α : MvPolynomial (Fin N) E) * MvPolynomial.C α =
              MvPolynomial.C (M' a a) := by
            rw [← map_mul, ← sq, hα]
          have hβ2 : (MvPolynomial.C β : MvPolynomial (Fin N) E) * MvPolynomial.C β = -1 := by
            rw [← map_mul, ← sq, hβ, map_neg, map_one]
          linear_combination -L * L * hα2 + L' * L' * hβ2
        have hαL : (MvPolynomial.C α * L).IsHomogeneous 1 := by
          simpa using (MvPolynomial.isHomogeneous_C (Fin N) α).mul hL_hom
        have hβL' : (MvPolynomial.C β * L').IsHomogeneous 1 := by
          simpa using (MvPolynomial.isHomogeneous_C (Fin N) β).mul hL'_hom
        have hF1 : (MvPolynomial.C α * L + MvPolynomial.C β * L').IsHomogeneous 1 := hαL.add hβL'
        have hF2 : (MvPolynomial.C α * L - MvPolynomial.C β * L').IsHomogeneous 1 := hαL.sub hβL'
        exact hcontra_of_lin (2 * M i i * M' a a) _ _
          (mul_ne_zero (mul_ne_zero h2ne hii) haa) hF1 hF2 hfact
    · push Not at hdiag
      rcases hM_ne with ⟨i, j, hij⟩
      let L₁ : MvPolynomial (Fin N) E := ∑ k : Fin N, MvPolynomial.C (M i k) * MvPolynomial.X k
      let L₂ : MvPolynomial (Fin N) E := ∑ k : Fin N, MvPolynomial.C (M j k) * MvPolynomial.X k
      have hL₁_hom : L₁.IsHomogeneous 1 := MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => by
        simpa using (MvPolynomial.isHomogeneous_C (Fin N) (M i k)).mul (MvPolynomial.isHomogeneous_X E k)
      have hL₂_hom : L₂.IsHomogeneous 1 := MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => by
        simpa using (MvPolynomial.isHomogeneous_C (Fin N) (M j k)).mul (MvPolynomial.isHomogeneous_X E k)
      have hrel : ∀ k l, M i j * M k l = M i k * M j l + M j k * M i l := by
        intro k l
        have hdet := hall ![i, j, k] ![i, j, l]
        rw [Matrix.det_fin_three] at hdet
        simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at hdet
        rw [hdiag i, hdiag j, hMsym j i, hMsym k i, hMsym k j] at hdet
        have h0 : M i j * (M i j * M k l - M i k * M j l - M j k * M i l) = 0 := by
          linear_combination -hdet
        rcases mul_eq_zero.mp h0 with h | h
        · exact absurd h hij
        · linear_combination h
      have heq : MvPolynomial.C (M i j) * Q = L₁ * L₂ := by
        have h2 : MvPolynomial.C (2 * M i j) * Q = (2 : MvPolynomial (Fin N) E) * (L₁ * L₂) := by
          have h1 : MvPolynomial.C (2 * M i j) * Q =
              MvPolynomial.C (M i j) * ((2 : MvPolynomial (Fin N) E) * Q) := by
            rw [map_mul, map_ofNat]; ring
          rw [h1, h2Q, Finset.mul_sum]
          have hL12 : L₁ * L₂ = ∑ k : Fin N, ∑ l : Fin N,
              MvPolynomial.C (M i k * M j l) * MvPolynomial.X k * MvPolynomial.X l := by
            simp only [L₁, L₂, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [map_mul]; ring
          have hL21 : L₁ * L₂ = ∑ k : Fin N, ∑ l : Fin N,
              MvPolynomial.C (M j k * M i l) * MvPolynomial.X k * MvPolynomial.X l := by
            rw [mul_comm]
            simp only [L₁, L₂, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [map_mul]; ring
          calc ∑ k : Fin N, MvPolynomial.C (M i j) *
                ∑ l : Fin N, MvPolynomial.C (M k l) * MvPolynomial.X k * MvPolynomial.X l
              = ∑ k : Fin N, ∑ l : Fin N,
                  (MvPolynomial.C (M i k * M j l) * MvPolynomial.X k * MvPolynomial.X l +
                   MvPolynomial.C (M j k * M i l) * MvPolynomial.X k * MvPolynomial.X l) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun l _ => ?_
                rw [← mul_assoc, ← mul_assoc, ← map_mul, hrel k l, map_add]; ring
            _ = (∑ k : Fin N, ∑ l : Fin N,
                  MvPolynomial.C (M i k * M j l) * MvPolynomial.X k * MvPolynomial.X l) +
                (∑ k : Fin N, ∑ l : Fin N,
                  MvPolynomial.C (M j k * M i l) * MvPolynomial.X k * MvPolynomial.X l) := by
                simp_rw [Finset.sum_add_distrib]
            _ = (2 : MvPolynomial (Fin N) E) * (L₁ * L₂) := by
                rw [← hL12, ← hL21]; ring
        have h2C : MvPolynomial.C (2 : E) * (MvPolynomial.C (M i j) * Q - L₁ * L₂) = 0 := by
          have ha : MvPolynomial.C (2 * M i j) * Q = MvPolynomial.C (2 : E) * (MvPolynomial.C (M i j) * Q) := by
            rw [map_mul]; ring
          have hb : (2 : MvPolynomial (Fin N) E) * (L₁ * L₂) = MvPolynomial.C (2 : E) * (L₁ * L₂) := by
            rw [map_ofNat]
          rw [ha, hb] at h2
          linear_combination h2
        rcases mul_eq_zero.mp h2C with hC0 | hsub
        · exact absurd (MvPolynomial.C_eq_zero.mp hC0) h2ne
        · exact sub_eq_zero.mp hsub
      exact hcontra_of_lin (M i j) L₁ L₂ hij hL₁_hom hL₂_hom heq
  · rintro ⟨r, c, hdet⟩
    have hQ_notUnit : ¬ IsUnit Q := by
      rw [isUnit_iff_totalDegree_zero hQ0, hQ_hom.totalDegree hQ0]; omega
    refine ⟨hQ_notUnit, fun A B hAB => ?_⟩
    have hA0 : A ≠ 0 := fun h0 => hQ0 (by rw [hAB, h0, zero_mul])
    have hB0 : B ≠ 0 := fun h0 => hQ0 (by rw [hAB, h0, mul_zero])
    obtain ⟨hA_hom, hB_hom, hdeg_sum⟩ := isHomogeneous_factors_of_mul (hAB ▸ hQ_hom) hA0 hB0
    by_cases hdA : A.totalDegree = 0
    · exact Or.inl ((isUnit_iff_totalDegree_zero hA0).mpr hdA)
    · by_cases hdB : B.totalDegree = 0
      · exact Or.inr ((isUnit_iff_totalDegree_zero hB0).mpr hdB)
      · exfalso
        have hdA1 : A.totalDegree = 1 := by omega
        have hdB1 : B.totalDegree = 1 := by omega
        -- `M_{i,j} = a_i b_j + b_i a_j`, so every `3 × 3` minor is `0`!
        let a : Fin N → E := fun i => MvPolynomial.constantCoeff (MvPolynomial.pderiv i A)
        let b : Fin N → E := fun i => MvPolynomial.constantCoeff (MvPolynomial.pderiv i B)
        have hM_eq : ∀ i j, M i j = a i * b j + b i * a j := by
          intro i j
          have hA_pd : ∀ k, MvPolynomial.pderiv k A = MvPolynomial.C (a k) := by
            intro k
            have hhom := MvPolynomial.IsHomogeneous.pderiv (i := k) (hdA1 ▸ hA_hom)
            have h0 : (MvPolynomial.pderiv k A).totalDegree = 0 := by
              by_cases h : MvPolynomial.pderiv k A = 0
              · simp [h]
              · exact hhom.totalDegree h
            exact MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
          have hB_pd : ∀ k, MvPolynomial.pderiv k B = MvPolynomial.C (b k) := by
            intro k
            have hhom := MvPolynomial.IsHomogeneous.pderiv (i := k) (hdB1 ▸ hB_hom)
            have h0 : (MvPolynomial.pderiv k B).totalDegree = 0 := by
              by_cases h : MvPolynomial.pderiv k B = 0
              · simp [h]
              · exact hhom.totalDegree h
            exact MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
          change MvPolynomial.constantCoeff (MvPolynomial.pderiv i (MvPolynomial.pderiv j Q)) = _
          rw [hAB, MvPolynomial.pderiv_mul, map_add, MvPolynomial.pderiv_mul,
            MvPolynomial.pderiv_mul, hA_pd, hA_pd, hB_pd, hB_pd,
            MvPolynomial.pderiv_C, MvPolynomial.pderiv_C]
          simp [a, b]; ring
        apply hdet
        rw [Matrix.det_fin_three]
        simp only [Matrix.submatrix_apply, hM_eq]
        ring

end QuadBound

/-- **Degree `m₀ = 2` Specialization Bound**: Let `F ∈ K[u_1, ..., u_n, v_1, ..., v_{n'}]` have
total degree `≤ d`, degree `2` in `v`, and be absolutely irreducible over `K(u)` (`IsAbsIrredOverFrac F`).
Let `H` be a finite set of pairwise non-associate irreducible polynomials in `K[u]` of total degree
`≥ 2` such that for each `h ∈ H`, the reduction of `F` modulo `h` either drops `v`-degree below `2`
or becomes reducible in `AlgebraicClosure (Frac(K[u]/(h)))[v]`. Then `H.card ≤ 2 * d`. -/
theorem quad_specialization_bound {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {n n' d : ℕ} (hd : 2 ≤ d)
    (F : MvPolynomial (Fin n ⊕ Fin n') K)
    (hF_deg : F.totalDegree ≤ d)
    (hF_vdeg : (toFieldPoly (F := FractionRing (MvPolynomial (Fin n) K))
      (algebraMap (MvPolynomial (Fin n) K) _) F).totalDegree = 2)
    (hF_abs : IsAbsIrredOverFrac F)
    (H : Finset (MvPolynomial (Fin n) K))
    (hH_irred : ∀ h ∈ H, Irreducible h ∧ 2 ≤ h.totalDegree)
    (hH_nonassoc : ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ ≠ h₂ → ¬ Associated h₁ h₂)
    (hH_bad : ∀ h (hh : h ∈ H),
      let R_h := MvPolynomial (Fin n) K ⧸ Ideal.span ({h} : Set _)
      letI : IsDomain R_h := by
        have hP : (Ideal.span ({h} : Set _)).IsPrime :=
          (Ideal.span_singleton_prime (hH_irred h hh).1.ne_zero).mpr (hH_irred h hh).1.prime
        exact Ideal.Quotient.isDomain _
      let π_h : MvPolynomial (Fin n) K →+* FractionRing R_h :=
        (algebraMap R_h (FractionRing R_h)).comp (Ideal.Quotient.mk _)
      (toFieldPoly π_h F).totalDegree < 2 ∨ ¬ IsAbsIrreducible (toFieldPoly π_h F)) :
    H.card ≤ 2 * d := by
  set F_u := toPolyPoly F
  obtain ⟨α_top, hα_deg, hc_top_ne⟩ := exists_top_vcoeff (by omega : 1 ≤ 2) F hF_vdeg
  set c_top : MvPolynomial (Fin n) K := F_u.coeff α_top
  have hc_top_deg : c_top.totalDegree ≤ d :=
    le_trans (totalDegree_coeff_toPolyPoly_le' F α_top) hF_deg
  -- Homogenize `F_u` to degree 2 over `K[u]`.
  set Q_u : MvPolynomial (Fin (n' + 1)) (MvPolynomial (Fin n) K) := homogPoly 2 F_u
  set M_u : Matrix (Fin (n' + 1)) (Fin (n' + 1)) (MvPolynomial (Fin n) K) := quadMatrix Q_u
  -- Over `E = AlgebraicClosure (Frac(K[u]))`, `Q_E` is an irreducible homogeneous quadratic.
  let F_frac := FractionRing (MvPolynomial (Fin n) K)
  let E := AlgebraicClosure F_frac
  let ι : MvPolynomial (Fin n) K →+* E :=
    (algebraMap F_frac E).comp (algebraMap (MvPolynomial (Fin n) K) F_frac)
  have hFE_deg : (MvPolynomial.map ι F_u).totalDegree = 2 := by
    have hmap : MvPolynomial.map ι F_u =
        MvPolynomial.map (algebraMap F_frac E) (toFieldPoly (algebraMap (MvPolynomial (Fin n) K) F_frac) F) := by
      rw [toFieldPoly_eq_map_toPolyPoly, MvPolynomial.map_map]
    rw [hmap, totalDegree_map_of_inj _ (RingHom.injective _)]
    exact hF_vdeg
  have hFE_irred : Irreducible (MvPolynomial.map ι F_u) := by
    have hmap : MvPolynomial.map ι F_u =
        MvPolynomial.map (algebraMap F_frac E) (toFieldPoly (algebraMap (MvPolynomial (Fin n) K) F_frac) F) := by
      rw [toFieldPoly_eq_map_toPolyPoly, MvPolynomial.map_map]
    rw [hmap]; exact hF_abs
  have hQE_irred : Irreducible (MvPolynomial.map ι Q_u) := by
    rw [map_homogPoly]
    exact (irreducible_iff_homogPoly (by omega : 1 ≤ 2) hFE_deg).mp hFE_irred
  have hQE_hom : (MvPolynomial.map ι Q_u).IsHomogeneous 2 := by
    rw [map_homogPoly]
    exact homogPoly_isHomogeneous (le_of_eq hFE_deg)
  obtain ⟨r, c, hdet_E⟩ := (quad_irred_iff_minor hQE_hom hQE_irred.ne_zero).mp hQE_irred
  set Δ : MvPolynomial (Fin n) K := (M_u.submatrix r c).det
  have hΔ_ne : Δ ≠ 0 := by
    intro h0
    apply hdet_E
    have heq : ((quadMatrix (MvPolynomial.map ι Q_u)).submatrix r c).det = ι Δ := by
      rw [quadMatrix_map]
      change ((M_u.submatrix r c).map ι).det = ι (M_u.submatrix r c).det
      exact (RingHom.map_det ι (M_u.submatrix r c)).symm
    rw [heq, h0, map_zero]
  -- Bound `M_u i j` totalDegree ≤ d, hence `Δ.totalDegree ≤ 3 * d`.
  have hMu_deg : ∀ i j, (M_u i j).totalDegree ≤ d := by
    intro i j
    have hcoeff_le : ∀ β : Fin (n' + 1) →₀ ℕ, (Q_u.coeff β).totalDegree ≤ d := by
      intro β
      rw [coeff_homogPoly_eq]
      split_ifs
      · exact le_trans (totalDegree_coeff_toPolyPoly_le' F _) hF_deg
      · simp
    -- `M_u i j = constantCoeff (pderiv i (pderiv j Q_u)) = coeff (single i 1 + single j 1) Q_u * (1 or 2)`
    have hM_eq : M_u i j =
        (if i = j then 2 else 1) * Q_u.coeff (Finsupp.single i 1 + Finsupp.single j 1) := by
      simp only [M_u, quadMatrix]
      rw [MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
      by_cases hij : i = j
      · subst hij; simp [add_comm, mul_comm]; left; norm_num
      · simp [hij, Finsupp.single_eq_of_ne (Ne.symm hij), add_comm]
    rw [hM_eq]
    by_cases hij : i = j
    · simp only [if_pos hij]
      have h2 : (2 : MvPolynomial (Fin n) K) = MvPolynomial.C (2 : K) := by rw [map_ofNat]
      rw [h2]
      exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [hcoeff_le])
    · simp only [if_neg hij, one_mul]; exact hcoeff_le _
  have hΔ_deg : Δ.totalDegree ≤ 3 * d :=
    totalDegree_det_le (M_u.submatrix r c) (fun i j => hMu_deg (r i) (c j))
  -- Every `h ∈ H` divides `c_top * Δ`.
  have hH_dvd : ∀ h ∈ H, h ∣ c_top * Δ := by
    intro h hh
    by_contra hndvd
    have hP : (Ideal.span ({h} : Set _)).IsPrime :=
      (Ideal.span_singleton_prime (hH_irred h hh).1.ne_zero).mpr (hH_irred h hh).1.prime
    let R_h := MvPolynomial (Fin n) K ⧸ Ideal.span ({h} : Set _)
    letI : IsDomain R_h := Ideal.Quotient.isDomain _
    let π_h : MvPolynomial (Fin n) K →+* FractionRing R_h :=
      (algebraMap R_h (FractionRing R_h)).comp (Ideal.Quotient.mk _)
    have hker : ∀ p : MvPolynomial (Fin n) K, π_h p = 0 ↔ h ∣ p := by
      intro p
      simp only [π_h, RingHom.comp_apply]
      rw [map_eq_zero_iff _ (IsFractionRing.injective R_h (FractionRing R_h)),
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hπ_top : π_h c_top ≠ 0 := fun h0 => hndvd (dvd_mul_of_dvd_left ((hker c_top).mp h0) Δ)
    have hπ_Δ : π_h Δ ≠ 0 := fun h0 => hndvd (dvd_mul_of_dvd_right ((hker Δ).mp h0) c_top)
    -- `toFieldPoly π_h F` has totalDegree = 2.
    have hvdeg_h : (toFieldPoly π_h F).totalDegree = 2 := by
      apply le_antisymm
      · rw [MvPolynomial.totalDegree]
        refine Finset.sup_le fun α hα => ?_
        by_contra hgt; push Not at hgt
        have h0 := coeff_toPolyPoly_eq_zero_of_vdeg_lt F hF_vdeg hgt
        have hne := MvPolynomial.mem_support_iff.mp hα
        rw [toFieldPoly_eq_map_toPolyPoly, MvPolynomial.coeff_map, h0, map_zero] at hne
        exact hne rfl
      · have hmem : α_top ∈ (toFieldPoly π_h F).support := by
          rw [MvPolynomial.mem_support_iff, toFieldPoly_eq_map_toPolyPoly, MvPolynomial.coeff_map]
          exact hπ_top
        rw [← hα_deg]
        exact Finset.le_sup (f := fun s => s.sum fun _ k => k) hmem
    -- Over `E_h := AlgebraicClosure (FractionRing R_h)`, `toFieldPoly π_h F` is irreducible.
    have habs_h : IsAbsIrreducible (toFieldPoly π_h F) := by
      let E_h := AlgebraicClosure (FractionRing R_h)
      let ι_h : MvPolynomial (Fin n) K →+* E_h := (algebraMap (FractionRing R_h) E_h).comp π_h
      have hchar0_R : CharZero R_h := by
        -- `K` embeds into `R_h` since `h` has degree ≥ 2 so `C c ∉ (h)` for `c ≠ 0`.
        have hinj : Function.Injective ((Ideal.Quotient.mk (Ideal.span ({h} : Set _))).comp MvPolynomial.C) := by
          rw [injective_iff_map_eq_zero]
          intro c hc
          simp only [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hc
          by_contra hc0
          have hu : IsUnit (MvPolynomial.C c : MvPolynomial (Fin n) K) :=
            (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C
          exact (hH_irred h hh).1.not_isUnit (isUnit_of_dvd_unit hc hu)
        exact charZero_of_injective_ringHom hinj
      have hchar0_frac : CharZero (FractionRing R_h) :=
        charZero_of_injective_algebraMap (IsFractionRing.injective R_h (FractionRing R_h))
      have hchar0_Eh : CharZero E_h :=
        charZero_of_injective_algebraMap (RingHom.injective (algebraMap (FractionRing R_h) E_h))
      have hdeg_Eh : (MvPolynomial.map ι_h F_u).totalDegree = 2 := by
        have hmap : MvPolynomial.map ι_h F_u =
            MvPolynomial.map (algebraMap (FractionRing R_h) E_h) (toFieldPoly π_h F) := by
          rw [toFieldPoly_eq_map_toPolyPoly, MvPolynomial.map_map]
        rw [hmap, totalDegree_map_of_inj _ (RingHom.injective _), hvdeg_h]
      have hQE_hom_h : (MvPolynomial.map ι_h Q_u).IsHomogeneous 2 := by
        rw [map_homogPoly]; exact homogPoly_isHomogeneous (le_of_eq hdeg_Eh)
      have hdet_Eh : ((quadMatrix (MvPolynomial.map ι_h Q_u)).submatrix r c).det ≠ 0 := by
        have heq : ((quadMatrix (MvPolynomial.map ι_h Q_u)).submatrix r c).det = ι_h Δ := by
          rw [quadMatrix_map]
          change ((M_u.submatrix r c).map ι_h).det = ι_h (M_u.submatrix r c).det
          exact (RingHom.map_det ι_h (M_u.submatrix r c)).symm
        rw [heq]
        change (algebraMap (FractionRing R_h) E_h) (π_h Δ) ≠ 0
        exact (map_ne_zero_iff _ (RingHom.injective _)).mpr hπ_Δ
      have hQE_ne_h : MvPolynomial.map ι_h Q_u ≠ 0 := by
        intro h0
        apply hdet_Eh
        rw [h0]
        have hqm0 : quadMatrix (0 : MvPolynomial (Fin (n' + 1)) E_h) = 0 := by
          ext i j; simp [quadMatrix]
        rw [hqm0]
        simp
      have hQE_irred_h : Irreducible (MvPolynomial.map ι_h Q_u) :=
        (quad_irred_iff_minor hQE_hom_h hQE_ne_h).mpr ⟨r, c, hdet_Eh⟩
      rw [map_homogPoly] at hQE_irred_h
      have hFE_irred_h := (irreducible_iff_homogPoly (by omega : 1 ≤ 2) hdeg_Eh).mpr hQE_irred_h
      have hmap : MvPolynomial.map ι_h F_u =
          MvPolynomial.map (algebraMap (FractionRing R_h) E_h) (toFieldPoly π_h F) := by
        rw [toFieldPoly_eq_map_toPolyPoly, MvPolynomial.map_map]
      change Irreducible (MvPolynomial.map (algebraMap (FractionRing R_h) E_h) (toFieldPoly π_h F))
      rwa [← hmap]
    rcases hH_bad h hh with hlt | hred
    · exact absurd hlt (by change ¬ (toFieldPoly π_h F).totalDegree < 2; omega)
    · exact hred habs_h
  have hcard := card_le_totalDegree_of_dvd (mul_ne_zero hc_top_ne hΔ_ne) H hH_irred hH_nonassoc hH_dvd
  have hprod_deg : (c_top * Δ).totalDegree ≤ 4 * d := by
    have := MvPolynomial.totalDegree_mul c_top Δ; omega
  omega

/-- **Elementary Hyperplane Bertini for Cubics (`m₀ = 3`, `n' ≥ 3`)**: Over an algebraically closed
characteristic-zero field `E`, if `F ∈ E[v_0, ..., v_{n'}]` (`n' ≥ 3`) is an irreducible
homogeneous cubic, then its restriction to a generic hyperplane `v_{n'} = ∑_{i < n'} t_i v_i`
remains irreducible over `AlgebraicClosure (Frac(E[t_0, ..., t_{n'-1}]))`. -/
theorem cubic_hyperplane_bertini {E : Type} [Field E] [CharZero E] [IsAlgClosed E]
    {n' : ℕ} (hn' : 3 ≤ n')
    (F : MvPolynomial (Fin (n' + 1)) E)
    (hF_hom : F.IsHomogeneous 3) (hF_irred : Irreducible F) :
    let F_t : MvPolynomial (Fin n' ⊕ Fin n') E :=
      MvPolynomial.aeval (fun i : Fin (n' + 1) =>
        if hi : i.val < n' then MvPolynomial.X (Sum.inr ⟨i.val, hi⟩)
        else ∑ j : Fin n', MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr j)) F
    IsAbsIrredOverFrac F_t :=
  cubic_hyperplane_bertini_impl hn' F hF_hom hF_irred

/-! ## 3. Ternary Cubic Ruppert Criterion (8-Parameter Euler Basis & GL₃ Normal Forms) -/

section TernaryRuppert

/-- Exponent tuple `(a, b, c)` in `Fin 3 →₀ ℕ`. -/
noncomputable def mon3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

lemma mon3_apply_0 (a b c : ℕ) : mon3 a b c 0 = a := by
  simp [mon3, Finsupp.single_apply]

lemma mon3_apply_1 (a b c : ℕ) : mon3 a b c 1 = b := by
  simp [mon3, Finsupp.single_apply]

lemma mon3_apply_2 (a b c : ℕ) : mon3 a b c 2 = c := by
  simp [mon3, Finsupp.single_apply]

lemma mon3_eq_iff (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) :
    mon3 a₁ b₁ c₁ = mon3 a₂ b₂ c₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have := congrArg (fun f => f 0) h; simpa [mon3_apply_0] using this
    · have := congrArg (fun f => f 1) h; simpa [mon3_apply_1] using this
    · have := congrArg (fun f => f 2) h; simpa [mon3_apply_2] using this
  · rintro ⟨rfl, rfl, rfl⟩; rfl

private lemma finsupp_fin3_eq_mon3 (d : Fin 3 →₀ ℕ) : d = mon3 (d 0) (d 1) (d 2) := by
  ext i
  fin_cases i
  · exact (mon3_apply_0 _ _ _).symm
  · exact (mon3_apply_1 _ _ _).symm
  · exact (mon3_apply_2 _ _ _).symm

lemma mon3_sum (a b c : ℕ) : (mon3 a b c).sum (fun _ k => k) = a + b + c := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]
  simp [mon3_apply_0, mon3_apply_1, mon3_apply_2]

private lemma monomial_mon3_eq {R : Type*} [CommRing R] (r : R) (a b c : ℕ) :
    MvPolynomial.monomial (mon3 a b c) r =
      MvPolynomial.C r * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_three, mon3_apply_0, mon3_apply_1, mon3_apply_2]
  ring

private lemma coeff_mon3_C_mul_pow {R : Type*} [CommRing R] (r : R) (a b c p q s : ℕ) :
    (MvPolynomial.C r * (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) R) ^ a *
      MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c).coeff
      (mon3 p q s) = if a = p ∧ b = q ∧ c = s then r else 0 := by
  simp only [← monomial_mon3_eq, MvPolynomial.coeff_monomial, mon3_eq_iff]

/-- The 8-element integer-coefficient Euler syzygy basis of homogeneous degree-2 triples
`(G₀, G₁, G₂)` satisfying `x G₀ + y G₁ + z G₂ = 0`. -/
noncomputable def eulerBasis {R : Type*} [CommRing R] :
    Fin 8 → Fin 3 → MvPolynomial (Fin 3) R :=
  let x : MvPolynomial (Fin 3) R := MvPolynomial.X 0
  let y : MvPolynomial (Fin 3) R := MvPolynomial.X 1
  let z : MvPolynomial (Fin 3) R := MvPolynomial.X 2
  ![![-(x * y), x ^ 2, 0],
    ![-(y ^ 2), x * y, 0],
    ![-(y * z), x * z, 0],
    ![-(x * z), 0, x ^ 2],
    ![-(y * z), 0, x * y],
    ![-(z ^ 2), 0, x * z],
    ![0, -(y * z), y ^ 2],
    ![0, -(z ^ 2), y * z]]

lemma map_eulerBasis {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (k : Fin 8) (i : Fin 3) :
    MvPolynomial.map f (eulerBasis k i) = eulerBasis k i := by
  fin_cases k <;> fin_cases i <;> simp [eulerBasis]

lemma eulerBasis_isHomogeneous {R : Type*} [CommRing R] (k : Fin 8) (i : Fin 3) :
    (eulerBasis (R := R) k i).IsHomogeneous 2 := by
  have hx : (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) R).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X R 0
  have hy : (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) R).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X R 1
  have hz : (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) R).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X R 2
  fin_cases k <;> fin_cases i <;>
    simp only [eulerBasis, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.mk_one, Fin.reduceFinMk]
  all_goals
    first
    | exact MvPolynomial.isHomogeneous_zero _ _ 2
    | exact (hx.mul hy).neg
    | exact (hy.pow 2).neg
    | exact (hy.mul hz).neg
    | exact (hx.mul hz).neg
    | exact (hz.pow 2).neg
    | exact hx.pow 2
    | exact hx.mul hy
    | exact hx.mul hz
    | exact hy.pow 2
    | exact hy.mul hz

lemma eulerBasis_sum_eq_zero {R : Type*} [CommRing R] (k : Fin 8) :
    ∑ i : Fin 3, MvPolynomial.X i * eulerBasis (R := R) k i = 0 := by
  rw [Fin.sum_univ_three]
  fin_cases k <;> simp [eulerBasis] <;> ring

/-- Linear combination of the 8 Euler syzygy basis triples. -/
noncomputable def eulerTriple {R : Type*} [CommRing R] (v : Fin 8 → R) :
    Fin 3 → MvPolynomial (Fin 3) R :=
  fun i => ∑ k : Fin 8, MvPolynomial.C (v k) * eulerBasis k i

lemma eulerTriple_isHomogeneous {R : Type*} [CommRing R] (v : Fin 8 → R) (i : Fin 3) :
    (eulerTriple v i).IsHomogeneous 2 := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => ?_
  simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (v k)).mul (eulerBasis_isHomogeneous k i)

lemma eulerTriple_sum_eq_zero {R : Type*} [CommRing R] (v : Fin 8 → R) :
    ∑ i : Fin 3, MvPolynomial.X i * eulerTriple v i = 0 := by
  simp only [eulerTriple, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h1 : (∑ i : Fin 3, MvPolynomial.X i * (MvPolynomial.C (v k) * eulerBasis k i)) =
      MvPolynomial.C (v k) * ∑ i : Fin 3, MvPolynomial.X i * eulerBasis k i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1, eulerBasis_sum_eq_zero, mul_zero]

private lemma eulerTriple_explicit {R : Type*} [CommRing R] (v : Fin 8 → R) :
    let x : MvPolynomial (Fin 3) R := MvPolynomial.X 0
    let y : MvPolynomial (Fin 3) R := MvPolynomial.X 1
    let z : MvPolynomial (Fin 3) R := MvPolynomial.X 2
    eulerTriple v 0 = -(MvPolynomial.C (v 0) * x * y + MvPolynomial.C (v 1) * y ^ 2 +
        MvPolynomial.C (v 2 + v 4) * y * z + MvPolynomial.C (v 3) * x * z +
        MvPolynomial.C (v 5) * z ^ 2) ∧
    eulerTriple v 1 = MvPolynomial.C (v 0) * x ^ 2 + MvPolynomial.C (v 1) * x * y +
        MvPolynomial.C (v 2) * x * z - MvPolynomial.C (v 6) * y * z -
        MvPolynomial.C (v 7) * z ^ 2 ∧
    eulerTriple v 2 = MvPolynomial.C (v 3) * x ^ 2 + MvPolynomial.C (v 4) * x * y +
        MvPolynomial.C (v 5) * x * z + MvPolynomial.C (v 6) * y ^ 2 +
        MvPolynomial.C (v 7) * y * z := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [eulerTriple, Fin.sum_univ_eight, eulerBasis, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_add]
    ring
  · simp only [eulerTriple, Fin.sum_univ_eight, eulerBasis, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  · simp only [eulerTriple, Fin.sum_univ_eight, eulerBasis, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring

/-- Every homogeneous degree-2 polynomial in 3 variables is the sum of its 6 monomials. -/
private lemma homog2_ternary_expand {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin 3) R} (hP : P.IsHomogeneous 2) :
    P = MvPolynomial.C (P.coeff (mon3 2 0 0)) * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C (P.coeff (mon3 1 1 0)) * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C (P.coeff (mon3 1 0 1)) * MvPolynomial.X 0 * MvPolynomial.X 2 +
        MvPolynomial.C (P.coeff (mon3 0 2 0)) * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C (P.coeff (mon3 0 1 1)) * MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.C (P.coeff (mon3 0 0 2)) * MvPolynomial.X 2 ^ 2 := by
  ext d
  rw [finsupp_fin3_eq_mon3 d]
  have hsum : (mon3 (d 0) (d 1) (d 2)).sum (fun _ k => k) = d 0 + d 1 + d 2 := mon3_sum _ _ _
  have hmon : ∀ a b c : ℕ, (MvPolynomial.C (P.coeff (mon3 a b c)) *
      (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) R) ^ a *
      MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c).coeff
      (mon3 (d 0) (d 1) (d 2)) =
      if a = d 0 ∧ b = d 1 ∧ c = d 2 then P.coeff (mon3 a b c) else 0 :=
    fun a b c => coeff_mon3_C_mul_pow _ a b c _ _ _
  have h200 := hmon 2 0 0; have h110 := hmon 1 1 0; have h101 := hmon 1 0 1
  have h020 := hmon 0 2 0; have h011 := hmon 0 1 1; have h002 := hmon 0 0 2
  simp only [pow_zero, pow_one, mul_one] at h200 h110 h101 h020 h011 h002
  simp only [MvPolynomial.coeff_add]
  rw [h200, h110, h101, h020, h011, h002]
  by_cases hdeg : d 0 + d 1 + d 2 = 2
  · have hcases : (d 0 = 2 ∧ d 1 = 0 ∧ d 2 = 0) ∨ (d 0 = 1 ∧ d 1 = 1 ∧ d 2 = 0) ∨
        (d 0 = 1 ∧ d 1 = 0 ∧ d 2 = 1) ∨ (d 0 = 0 ∧ d 1 = 2 ∧ d 2 = 0) ∨
        (d 0 = 0 ∧ d 1 = 1 ∧ d 2 = 1) ∨ (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 2) := by omega
    rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;>
      simp [h0, h1, h2]
  · have hP0 : P.coeff (mon3 (d 0) (d 1) (d 2)) = 0 := by
      apply hP.coeff_eq_zero
      change (mon3 (d 0) (d 1) (d 2)).sum (fun _ k => k) ≠ 2
      rw [hsum]; exact hdeg
    rw [hP0]
    split_ifs <;> try omega
    simp

/-- Every homogeneous degree-2 Euler syzygy triple is of the form `eulerTriple v` for a unique `v`. -/
lemma exists_eulerTriple_of_syzygy {R : Type*} [CommRing R]
    (G : Fin 3 → MvPolynomial (Fin 3) R)
    (hG_hom : ∀ i, (G i).IsHomogeneous 2)
    (hG_euler : ∑ i : Fin 3, MvPolynomial.X i * G i = 0) :
    ∃ v : Fin 8 → R, ∀ i, G i = eulerTriple v i := by
  let v : Fin 8 → R := ![
    (G 1).coeff (mon3 2 0 0),
    (G 1).coeff (mon3 1 1 0),
    (G 1).coeff (mon3 1 0 1),
    (G 2).coeff (mon3 2 0 0),
    (G 2).coeff (mon3 1 1 0),
    (G 2).coeff (mon3 1 0 1),
    (G 2).coeff (mon3 0 2 0),
    (G 2).coeff (mon3 0 1 1)]
  refine ⟨v, ?_⟩
  -- Extract the 10 degree-3 monomial equations from `x G₀ + y G₁ + z G₂ = 0`.
  have hsum : MvPolynomial.X 0 * G 0 + MvPolynomial.X 1 * G 1 + MvPolynomial.X 2 * G 2 = 0 := by
    rw [Fin.sum_univ_three] at hG_euler; exact hG_euler
  have hcoeff : ∀ a b c : ℕ,
      (if a = 0 then 0 else (G 0).coeff (mon3 (a - 1) b c)) +
      (if b = 0 then 0 else (G 1).coeff (mon3 a (b - 1) c)) +
      (if c = 0 then 0 else (G 2).coeff (mon3 a b (c - 1))) = 0 := by
    intro a b c
    have h0 := congrArg (fun P : MvPolynomial (Fin 3) R => P.coeff (mon3 a b c)) hsum
    simp only [MvPolynomial.coeff_add, AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_X_mul'] at h0
    have h0' : (if (mon3 a b c) 0 = 0 then 0 else (G 0).coeff (mon3 a b c - Finsupp.single 0 1)) =
        if a = 0 then 0 else (G 0).coeff (mon3 (a - 1) b c) := by
      rw [mon3_apply_0]; split_ifs with ha
      · rfl
      · congr 1; ext i; fin_cases i <;> simp [mon3]
    have h1' : (if (mon3 a b c) 1 = 0 then 0 else (G 1).coeff (mon3 a b c - Finsupp.single 1 1)) =
        if b = 0 then 0 else (G 1).coeff (mon3 a (b - 1) c) := by
      rw [mon3_apply_1]; split_ifs with hb
      · rfl
      · congr 1; ext i; fin_cases i <;> simp [mon3]
    have h2' : (if (mon3 a b c) 2 = 0 then 0 else (G 2).coeff (mon3 a b c - Finsupp.single 2 1)) =
        if c = 0 then 0 else (G 2).coeff (mon3 a b (c - 1)) := by
      rw [mon3_apply_2]; split_ifs with hc
      · rfl
      · congr 1; ext i; fin_cases i <;> simp [mon3]
    rw [← h0', ← h1', ← h2']
    simpa [Finsupp.single_le_iff] using h0
  have e300 := hcoeff 3 0 0; simp at e300
  have e030 := hcoeff 0 3 0; simp at e030
  have e003 := hcoeff 0 0 3; simp at e003
  have e021 := hcoeff 0 2 1; simp at e021
  have e012 := hcoeff 0 1 2; simp at e012
  have e210 := hcoeff 2 1 0; simp at e210
  have e120 := hcoeff 1 2 0; simp at e120
  have e111 := hcoeff 1 1 1; simp at e111
  have e201 := hcoeff 2 0 1; simp at e201
  have e102 := hcoeff 1 0 2; simp at e102
  have hexp := eulerTriple_explicit v
  intro i
  fin_cases i <;> dsimp
  · rw [homog2_ternary_expand (hG_hom 0), hexp.1]
    have hg0_200 : (G 0).coeff (mon3 2 0 0) = 0 := e300
    have hg0_110 : (G 0).coeff (mon3 1 1 0) = -v 0 := by
      change (G 0).coeff (mon3 1 1 0) = -(G 1).coeff (mon3 2 0 0); linear_combination e210
    have hg0_101 : (G 0).coeff (mon3 1 0 1) = -v 3 := by
      change (G 0).coeff (mon3 1 0 1) = -(G 2).coeff (mon3 2 0 0); linear_combination e201
    have hg0_020 : (G 0).coeff (mon3 0 2 0) = -v 1 := by
      change (G 0).coeff (mon3 0 2 0) = -(G 1).coeff (mon3 1 1 0); linear_combination e120
    have hg0_011 : (G 0).coeff (mon3 0 1 1) = -(v 2 + v 4) := by
      change (G 0).coeff (mon3 0 1 1) = -((G 1).coeff (mon3 1 0 1) + (G 2).coeff (mon3 1 1 0))
      linear_combination e111
    have hg0_002 : (G 0).coeff (mon3 0 0 2) = -v 5 := by
      change (G 0).coeff (mon3 0 0 2) = -(G 2).coeff (mon3 1 0 1); linear_combination e102
    rw [hg0_200, hg0_110, hg0_101, hg0_020, hg0_011, hg0_002]
    simp only [map_zero, map_neg, map_add]; ring
  · rw [homog2_ternary_expand (hG_hom 1), hexp.2.1]
    have hg1_020 : (G 1).coeff (mon3 0 2 0) = 0 := e030
    have hg1_011 : (G 1).coeff (mon3 0 1 1) = -v 6 := by
      change (G 1).coeff (mon3 0 1 1) = -(G 2).coeff (mon3 0 2 0); linear_combination e021
    have hg1_002 : (G 1).coeff (mon3 0 0 2) = -v 7 := by
      change (G 1).coeff (mon3 0 0 2) = -(G 2).coeff (mon3 0 1 1); linear_combination e012
    rw [hg1_020, hg1_011, hg1_002]
    change MvPolynomial.C (v 0) * MvPolynomial.X 0 ^ 2 + MvPolynomial.C (v 1) * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C (v 2) * MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.C 0 * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C (-v 6) * MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.C (-v 7) * MvPolynomial.X 2 ^ 2 = _
    simp only [map_zero, map_neg]; ring
  · rw [homog2_ternary_expand (hG_hom 2), hexp.2.2]
    rw [e003]
    change MvPolynomial.C (v 3) * MvPolynomial.X 0 ^ 2 + MvPolynomial.C (v 4) * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C (v 5) * MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.C (v 6) * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C (v 7) * MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.C 0 * MvPolynomial.X 2 ^ 2 = _
    simp only [map_zero]; ring

lemma eulerTriple_eq_zero_iff {R : Type*} [CommRing R] (v : Fin 8 → R) :
    (∀ i, eulerTriple v i = 0) ↔ v = 0 := by
  constructor
  · intro h
    have hexp := eulerTriple_explicit v
    have h1 := h 1; rw [hexp.2.1] at h1
    have h2 := h 2; rw [hexp.2.2] at h2
    have c1 : ∀ a b c : ℕ,
        (MvPolynomial.C (v 0) * (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) R) ^ 2 +
         MvPolynomial.C (v 1) * MvPolynomial.X 0 * MvPolynomial.X 1 +
         MvPolynomial.C (v 2) * MvPolynomial.X 0 * MvPolynomial.X 2 -
         MvPolynomial.C (v 6) * MvPolynomial.X 1 * MvPolynomial.X 2 -
         MvPolynomial.C (v 7) * MvPolynomial.X 2 ^ 2).coeff (mon3 a b c) = 0 := by
      intro a b c; rw [← hexp.2.1, h 1]; rfl
    have c2 : ∀ a b c : ℕ,
        (MvPolynomial.C (v 3) * (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) R) ^ 2 +
         MvPolynomial.C (v 4) * MvPolynomial.X 0 * MvPolynomial.X 1 +
         MvPolynomial.C (v 5) * MvPolynomial.X 0 * MvPolynomial.X 2 +
         MvPolynomial.C (v 6) * MvPolynomial.X 1 ^ 2 +
         MvPolynomial.C (v 7) * MvPolynomial.X 1 * MvPolynomial.X 2).coeff (mon3 a b c) = 0 := by
      intro a b c; rw [← hexp.2.2, h 2]; rfl
    have hmon : ∀ (r : R) (a b c p q s : ℕ),
        (MvPolynomial.C r * (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) R) ^ a *
          MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c).coeff
          (mon3 p q s) = if a = p ∧ b = q ∧ c = s then r else 0 := coeff_mon3_C_mul_pow
    have ext_c1 : ∀ p q s, (if 2 = p ∧ 0 = q ∧ 0 = s then v 0 else 0) +
        (if 1 = p ∧ 1 = q ∧ 0 = s then v 1 else 0) +
        (if 1 = p ∧ 0 = q ∧ 1 = s then v 2 else 0) -
        (if 0 = p ∧ 1 = q ∧ 1 = s then v 6 else 0) -
        (if 0 = p ∧ 0 = q ∧ 2 = s then v 7 else 0) = 0 := by
      intro p q s
      have hc := c1 p q s
      simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_sub] at hc
      have e0 := hmon (v 0) 2 0 0 p q s; have e1 := hmon (v 1) 1 1 0 p q s
      have e2 := hmon (v 2) 1 0 1 p q s; have e6 := hmon (v 6) 0 1 1 p q s
      have e7 := hmon (v 7) 0 0 2 p q s
      simp only [pow_zero, pow_one, mul_one] at e0 e1 e2 e6 e7
      rw [e0, e1, e2, e6, e7] at hc; exact hc
    have ext_c2 : ∀ p q s, (if 2 = p ∧ 0 = q ∧ 0 = s then v 3 else 0) +
        (if 1 = p ∧ 1 = q ∧ 0 = s then v 4 else 0) +
        (if 1 = p ∧ 0 = q ∧ 1 = s then v 5 else 0) +
        (if 0 = p ∧ 2 = q ∧ 0 = s then v 6 else 0) +
        (if 0 = p ∧ 1 = q ∧ 1 = s then v 7 else 0) = 0 := by
      intro p q s
      have hc := c2 p q s
      simp only [MvPolynomial.coeff_add] at hc
      have e3 := hmon (v 3) 2 0 0 p q s; have e4 := hmon (v 4) 1 1 0 p q s
      have e5 := hmon (v 5) 1 0 1 p q s; have e6 := hmon (v 6) 0 2 0 p q s
      have e7 := hmon (v 7) 0 1 1 p q s
      simp only [pow_zero, pow_one, mul_one] at e3 e4 e5 e6 e7
      rw [e3, e4, e5, e6, e7] at hc; exact hc
    refine funext fun k => ?_
    fin_cases k
    · simpa using ext_c1 2 0 0
    · simpa using ext_c1 1 1 0
    · simpa using ext_c1 1 0 1
    · simpa using ext_c2 2 0 0
    · simpa using ext_c2 1 1 0
    · simpa using ext_c2 1 0 1
    · simpa using ext_c2 0 2 0
    · simpa using ext_c2 0 1 1
  · rintro rfl i; simp [eulerTriple]

/-- Predicate that a ternary cubic `F` has only the trivial degree-2 Ruppert closed 1-form. -/
private def HasOnlyTrivialRuppert {E : Type*} [Field E] (F : MvPolynomial (Fin 3) E) : Prop :=
  ∀ G : Fin 3 → MvPolynomial (Fin 3) E,
    (∀ i, (G i).IsHomogeneous 2) →
    (∑ i : Fin 3, MvPolynomial.X i * G i = 0) →
    (∀ i j : Fin 3,
      F * (MvPolynomial.pderiv j (G i) - MvPolynomial.pderiv i (G j)) =
      G i * MvPolynomial.pderiv j F - G j * MvPolynomial.pderiv i F) →
    ∀ i, G i = 0

/-- Linear change of variables `X i ↦ ∑ j, T i j * X j` on `E[x, y, z]`. -/
private noncomputable def linSubst {E : Type*} [CommRing E] (T : Matrix (Fin 3) (Fin 3) E) :
    MvPolynomial (Fin 3) E →ₐ[E] MvPolynomial (Fin 3) E :=
  MvPolynomial.aeval (fun i => ∑ j : Fin 3, MvPolynomial.C (T i j) * MvPolynomial.X j)

private lemma linSubst_comp {E : Type*} [CommRing E] (T₁ T₂ : Matrix (Fin 3) (Fin 3) E)
    (P : MvPolynomial (Fin 3) E) :
    linSubst T₂ (linSubst T₁ P) = linSubst (T₁ * T₂) P := by
  have h : (linSubst T₂).comp (linSubst T₁) = linSubst (T₁ * T₂) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, linSubst, MvPolynomial.aeval_X, map_sum, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Matrix.mul_apply]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  exact AlgHom.congr_fun h P

private lemma linSubst_one {E : Type*} [CommRing E] (P : MvPolynomial (Fin 3) E) :
    linSubst (1 : Matrix (Fin 3) (Fin 3) E) P = P := by
  have h : linSubst (1 : Matrix (Fin 3) (Fin 3) E) = AlgHom.id E (MvPolynomial (Fin 3) E) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [linSubst, Matrix.one_apply]
  exact AlgHom.congr_fun h P

private lemma linSubst_isHomogeneous {E : Type*} [CommRing E] (T : Matrix (Fin 3) (Fin 3) E)
    {P : MvPolynomial (Fin 3) E} {d : ℕ} (hP : P.IsHomogeneous d) :
    (linSubst T P).IsHomogeneous d := by
  rw [P.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α hα => ?_
  have hα_deg : α.sum (fun _ k => k) = d := by
    rw [← weight_one_eq_sum]; exact hP (MvPolynomial.mem_support_iff.mp hα)
  rw [linSubst, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  have hlin : ∀ i : Fin 3, (∑ j : Fin 3, MvPolynomial.C (T i j) * MvPolynomial.X j).IsHomogeneous 1 :=
    fun i => MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
      simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (T i j)).mul (MvPolynomial.isHomogeneous_X E j)
  have hprod : (α.prod fun i k => (∑ j : Fin 3, MvPolynomial.C (T i j) * MvPolynomial.X j) ^ k).IsHomogeneous d := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
    have h0 := (hlin 0).pow (α 0)
    have h1 := (hlin 1).pow (α 1)
    have h2 := (hlin 2).pow (α 2)
    have hsum : α 0 + α 1 + α 2 = d := by
      rw [← hα_deg, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]
    rw [← hsum]
    simpa [mul_assoc, add_assoc] using (h0.mul h1).mul h2
  simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (P.coeff α)).mul hprod

private lemma pderiv_linSubst {E : Type*} [CommRing E] (T : Matrix (Fin 3) (Fin 3) E)
    (k : Fin 3) (P : MvPolynomial (Fin 3) E) :
    MvPolynomial.pderiv k (linSubst T P) =
      ∑ i : Fin 3, MvPolynomial.C (T i k) * linSubst T (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp [linSubst]
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, MvPolynomial.pderiv_mul, hp]
    have hlinX : linSubst T (MvPolynomial.X j) = ∑ l : Fin 3, MvPolynomial.C (T j l) * MvPolynomial.X l := by
      simp [linSubst]
    have hpd_lin : MvPolynomial.pderiv k (linSubst T (MvPolynomial.X j)) = MvPolynomial.C (T j k) := by
      rw [hlinX, map_sum, Finset.sum_eq_single k]
      · simp
      · intro l _ hlk; simp [MvPolynomial.pderiv_X, hlk]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hpd_lin]
    have hrhs : ∀ i : Fin 3, MvPolynomial.pderiv i (p * MvPolynomial.X j) =
        MvPolynomial.pderiv i p * MvPolynomial.X j + p * (if i = j then 1 else 0) := by
      intro i; rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]; simp [Pi.single_apply, eq_comm]
    simp_rw [hrhs, map_add, map_mul, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro i _ hij; simp [hij]
      · intro h; exact absurd (Finset.mem_univ j) h

private lemma eval_linSubst {E : Type*} [CommRing E] (T : Matrix (Fin 3) (Fin 3) E)
    (q : Fin 3 → E) (P : MvPolynomial (Fin 3) E) :
    MvPolynomial.eval q (linSubst T P) = MvPolynomial.eval (T.mulVec q) P := by
  have h : (MvPolynomial.eval q).comp (linSubst T).toRingHom = MvPolynomial.eval (T.mulVec q) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [linSubst]
    · intro i; simp [linSubst, Matrix.mulVec, dotProduct]
  exact RingHom.congr_fun h P

/-- `GL₃(E)` invariance of `HasOnlyTrivialRuppert`. -/
private lemma hasOnlyTrivialRuppert_of_linSubst {E : Type*} [Field E]
    (T Tinv : Matrix (Fin 3) (Fin 3) E) (hTT : T * Tinv = 1) (hTT' : Tinv * T = 1)
    {F : MvPolynomial (Fin 3) E}
    (h : HasOnlyTrivialRuppert (linSubst T F)) :
    HasOnlyTrivialRuppert F := by
  intro G hG_hom hG_euler hG_closed
  let G' : Fin 3 → MvPolynomial (Fin 3) E :=
    fun k => ∑ i : Fin 3, MvPolynomial.C (T i k) * linSubst T (G i)
  have hG'_hom : ∀ k, (G' k).IsHomogeneous 2 := fun k =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by
      simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (T i k)).mul (linSubst_isHomogeneous T (hG_hom i))
  have hG'_euler : ∑ k : Fin 3, MvPolynomial.X k * G' k = 0 := by
    simp only [G', Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : (∑ i : Fin 3, ∑ k : Fin 3, MvPolynomial.X k * (MvPolynomial.C (T i k) * linSubst T (G i))) =
        linSubst T (∑ i : Fin 3, MvPolynomial.X i * G i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, linSubst, MvPolynomial.aeval_X, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1, hG_euler, map_zero]
  have hG'_closed : ∀ k l : Fin 3,
      linSubst T F * (MvPolynomial.pderiv l (G' k) - MvPolynomial.pderiv k (G' l)) =
      G' k * MvPolynomial.pderiv l (linSubst T F) - G' l * MvPolynomial.pderiv k (linSubst T F) := by
    intro k l
    have hpd : ∀ a b : Fin 3, MvPolynomial.pderiv b (G' a) =
        ∑ i : Fin 3, ∑ j : Fin 3, MvPolynomial.C (T i a * T j b) *
          linSubst T (MvPolynomial.pderiv j (G i)) := by
      intro a b
      simp only [G', map_sum, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
        pderiv_linSubst, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]; ring
    rw [hpd k l, hpd l k, ← Finset.sum_sub_distrib, Finset.mul_sum]
    have hswap : (∑ i : Fin 3, ∑ j : Fin 3, MvPolynomial.C (T i l * T j k) *
        linSubst T (MvPolynomial.pderiv j (G i))) =
        ∑ i : Fin 3, ∑ j : Fin 3, MvPolynomial.C (T i k * T j l) *
          linSubst T (MvPolynomial.pderiv i (G j)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring_nf
    calc ∑ i : Fin 3, linSubst T F *
          ((∑ j : Fin 3, MvPolynomial.C (T i k * T j l) * linSubst T (MvPolynomial.pderiv j (G i))) -
           (∑ j : Fin 3, MvPolynomial.C (T i l * T j k) * linSubst T (MvPolynomial.pderiv j (G i))))
        = (∑ i : Fin 3, ∑ j : Fin 3, linSubst T F *
            (MvPolynomial.C (T i k * T j l) * linSubst T (MvPolynomial.pderiv j (G i)))) -
          (∑ i : Fin 3, ∑ j : Fin 3, linSubst T F *
            (MvPolynomial.C (T i l * T j k) * linSubst T (MvPolynomial.pderiv j (G i)))) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      _ = (∑ i : Fin 3, ∑ j : Fin 3, MvPolynomial.C (T i k * T j l) *
            linSubst T (F * (MvPolynomial.pderiv j (G i) - MvPolynomial.pderiv i (G j)))) := by
          have hsub : (∑ i : Fin 3, ∑ j : Fin 3, linSubst T F *
              (MvPolynomial.C (T i l * T j k) * linSubst T (MvPolynomial.pderiv j (G i)))) =
              ∑ i : Fin 3, ∑ j : Fin 3, linSubst T F *
                (MvPolynomial.C (T i k * T j l) * linSubst T (MvPolynomial.pderiv i (G j))) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring_nf
          rw [hsub, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [map_mul, map_sub]; ring
      _ = (∑ i : Fin 3, ∑ j : Fin 3, MvPolynomial.C (T i k * T j l) *
            linSubst T (G i * MvPolynomial.pderiv j F - G j * MvPolynomial.pderiv i F)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hG_closed i j]
      _ = G' k * MvPolynomial.pderiv l (linSubst T F) - G' l * MvPolynomial.pderiv k (linSubst T F) := by
          simp only [G', pderiv_linSubst, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun x i => MvPolynomial.C (T i k) * linSubst T (G i) * (MvPolynomial.C (T x l) * linSubst T (MvPolynomial.pderiv x F)))]
          have hsub2 : (∑ x : Fin 3, ∑ i : Fin 3,
              MvPolynomial.C (T i l) * linSubst T (G i) * (MvPolynomial.C (T x k) * linSubst T (MvPolynomial.pderiv x F))) =
              ∑ i : Fin 3, ∑ j : Fin 3,
              MvPolynomial.C (T i k * T j l) * (linSubst T (G j) * linSubst T (MvPolynomial.pderiv i F)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [map_mul]; ring
          rw [hsub2, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [map_sub, map_mul]; ring
  have hG'0 : ∀ k, G' k = 0 := h G' hG'_hom hG'_euler hG'_closed
  intro m
  have hlin0 : linSubst T (G m) = 0 := by
    have hsum0 : ∑ k : Fin 3, MvPolynomial.C (Tinv k m) * G' k = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hG'0 k, mul_zero]
    have hsum1 : ∑ k : Fin 3, MvPolynomial.C (Tinv k m) * G' k = linSubst T (G m) := by
      simp only [G', Finset.mul_sum]
      rw [Finset.sum_comm]
      have hTTm : ∀ i : Fin 3, ∑ k : Fin 3, T i k * Tinv k m = if i = m then 1 else 0 := by
        intro i
        have := congrArg (fun M : Matrix (Fin 3) (Fin 3) E => M i m) hTT
        simpa [Matrix.mul_apply, Matrix.one_apply] using this
      calc ∑ i : Fin 3, ∑ k : Fin 3, MvPolynomial.C (Tinv k m) * (MvPolynomial.C (T i k) * linSubst T (G i))
          = ∑ i : Fin 3, MvPolynomial.C (∑ k : Fin 3, T i k * Tinv k m) * linSubst T (G i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by rw [map_mul]; ring
        _ = linSubst T (G m) := by
            simp_rw [hTTm]
            rw [Finset.sum_eq_single m]
            · simp
            · intro i _ him; simp [him]
            · intro h; exact absurd (Finset.mem_univ m) h
    rw [← hsum1, hsum0]
  have := congrArg (linSubst Tinv) hlin0
  rwa [linSubst_comp, hTT, linSubst_one, map_zero] at this

private lemma hasOnlyTrivialRuppert_of_C_mul {E : Type*} [Field E] {c : E} (hc : c ≠ 0)
    {F : MvPolynomial (Fin 3) E} (h : HasOnlyTrivialRuppert (MvPolynomial.C c * F)) :
    HasOnlyTrivialRuppert F := by
  intro G hG_hom hG_euler hG_closed
  refine h G hG_hom hG_euler fun i j => ?_
  simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add]
  have hij := hG_closed i j
  linear_combination MvPolynomial.C c * hij

/-- Triangular elimination for Weierstrass normal form `y² z - (x³ + a x² z + b x z² + c z³)`. -/
private lemma hasOnlyTrivialRuppert_weierstrass {E : Type*} [Field E] [CharZero E]
    (a b c : E) :
    let x : MvPolynomial (Fin 3) E := MvPolynomial.X 0
    let y : MvPolynomial (Fin 3) E := MvPolynomial.X 1
    let z : MvPolynomial (Fin 3) E := MvPolynomial.X 2
    HasOnlyTrivialRuppert (y ^ 2 * z - (x ^ 3 + MvPolynomial.C a * x ^ 2 * z +
      MvPolynomial.C b * x * z ^ 2 + MvPolynomial.C c * z ^ 3)) := by
  intro x y z G hG_hom hG_euler hG_closed
  obtain ⟨v, hv⟩ := exists_eulerTriple_of_syzygy G hG_hom hG_euler
  set F := y ^ 2 * z - (x ^ 3 + MvPolynomial.C a * x ^ 2 * z +
    MvPolynomial.C b * x * z ^ 2 + MvPolynomial.C c * z ^ 3)
  have hR01 : F * (MvPolynomial.pderiv 1 (G 0) - MvPolynomial.pderiv 0 (G 1)) -
      (G 0 * MvPolynomial.pderiv 1 F - G 1 * MvPolynomial.pderiv 0 F) = 0 :=
    sub_eq_zero.mpr (hG_closed 0 1)
  have hexp := eulerTriple_explicit v
  have hG0 : G 0 = -(MvPolynomial.C (v 0) * x * y + MvPolynomial.C (v 1) * y ^ 2 +
      MvPolynomial.C (v 2 + v 4) * y * z + MvPolynomial.C (v 3) * x * z +
      MvPolynomial.C (v 5) * z ^ 2) := by rw [hv 0]; exact hexp.1
  have hG1 : G 1 = MvPolynomial.C (v 0) * x ^ 2 + MvPolynomial.C (v 1) * x * y +
      MvPolynomial.C (v 2) * x * z - MvPolynomial.C (v 6) * y * z -
      MvPolynomial.C (v 7) * z ^ 2 := by rw [hv 1]; exact hexp.2.1
  have hpd0F : MvPolynomial.pderiv 0 F =
      -(3 * x ^ 2 + 2 * MvPolynomial.C a * x * z + MvPolynomial.C b * z ^ 2) := by
    simp only [F, x, y, z, map_sub, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, Pi.single_apply]
    norm_num; ring
  have hpd1F : MvPolynomial.pderiv 1 F = 2 * y * z := by
    simp only [F, x, y, z, map_sub, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, Pi.single_apply]
    norm_num
  have hpd1G0 : MvPolynomial.pderiv 1 (G 0) =
      -(MvPolynomial.C (v 0) * x + 2 * MvPolynomial.C (v 1) * y +
        MvPolynomial.C (v 2 + v 4) * z) := by
    rw [hG0]
    simp only [x, y, z, map_neg, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, Pi.single_apply]
    norm_num; ring
  have hpd0G1 : MvPolynomial.pderiv 0 (G 1) =
      2 * MvPolynomial.C (v 0) * x + MvPolynomial.C (v 1) * y + MvPolynomial.C (v 2) * z := by
    rw [hG1]
    simp only [x, y, z, map_sub, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, Pi.single_apply]
    norm_num; ring
  rw [hpd1G0, hpd0G1, hpd0F, hpd1F, hG0, hG1] at hR01
  have hR_poly : F * (-(MvPolynomial.C (v 0) * x + 2 * MvPolynomial.C (v 1) * y +
        MvPolynomial.C (v 2 + v 4) * z) -
        (2 * MvPolynomial.C (v 0) * x + MvPolynomial.C (v 1) * y + MvPolynomial.C (v 2) * z)) -
      (-(MvPolynomial.C (v 0) * x * y + MvPolynomial.C (v 1) * y ^ 2 +
        MvPolynomial.C (v 2 + v 4) * y * z + MvPolynomial.C (v 3) * x * z +
        MvPolynomial.C (v 5) * z ^ 2) * (2 * y * z) -
       (MvPolynomial.C (v 0) * x ^ 2 + MvPolynomial.C (v 1) * x * y +
        MvPolynomial.C (v 2) * x * z - MvPolynomial.C (v 6) * y * z -
        MvPolynomial.C (v 7) * z ^ 2) *
        -(3 * x ^ 2 + 2 * MvPolynomial.C a * x * z + MvPolynomial.C b * z ^ 2)) =
      MvPolynomial.monomial (mon3 0 0 4) (b * v 7 + 2 * c * v 2 + c * v 4) +
      MvPolynomial.monomial (mon3 0 1 3) (b * v 6 + 3 * c * v 1 + 2 * v 5) +
      MvPolynomial.monomial (mon3 0 2 2) (v 4) +
      MvPolynomial.monomial (mon3 0 3 1) (-v 1) +
      MvPolynomial.monomial (mon3 1 0 3) (2 * a * v 7 + b * v 2 + b * v 4 + 3 * c * v 0) +
      MvPolynomial.monomial (mon3 1 1 2) (2 * (a * v 6 + b * v 1 + v 3)) +
      MvPolynomial.monomial (mon3 1 2 1) (-v 0) +
      MvPolynomial.monomial (mon3 2 0 2) (a * v 4 + 2 * b * v 0 + 3 * v 7) +
      MvPolynomial.monomial (mon3 2 1 1) (a * v 1 + 3 * v 6) +
      MvPolynomial.monomial (mon3 3 0 1) (a * v 0 - v 2 + v 4) := by
    simp only [monomial_mon3_eq, F, x, y, z, map_add, map_sub, map_mul, map_neg, map_ofNat]
    ring
  rw [hR_poly] at hR01
  have hcoeff : ∀ p q s,
      (if 0 = p ∧ 0 = q ∧ 4 = s then b * v 7 + 2 * c * v 2 + c * v 4 else 0) +
      (if 0 = p ∧ 1 = q ∧ 3 = s then b * v 6 + 3 * c * v 1 + 2 * v 5 else 0) +
      (if 0 = p ∧ 2 = q ∧ 2 = s then v 4 else 0) +
      (if 0 = p ∧ 3 = q ∧ 1 = s then -v 1 else 0) +
      (if 1 = p ∧ 0 = q ∧ 3 = s then 2 * a * v 7 + b * v 2 + b * v 4 + 3 * c * v 0 else 0) +
      (if 1 = p ∧ 1 = q ∧ 2 = s then 2 * (a * v 6 + b * v 1 + v 3) else 0) +
      (if 1 = p ∧ 2 = q ∧ 1 = s then -v 0 else 0) +
      (if 2 = p ∧ 0 = q ∧ 2 = s then a * v 4 + 2 * b * v 0 + 3 * v 7 else 0) +
      (if 2 = p ∧ 1 = q ∧ 1 = s then a * v 1 + 3 * v 6 else 0) +
      (if 3 = p ∧ 0 = q ∧ 1 = s then a * v 0 - v 2 + v 4 else 0) = 0 := by
    intro p q s
    have h0 := congrArg (fun P : MvPolynomial (Fin 3) E => P.coeff (mon3 p q s)) hR01
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, mon3_eq_iff,
      AddMonoidAlgebra.coeff_zero] at h0
    exact h0
  have hv0 : v 0 = 0 := by have := hcoeff 1 2 1; simp at this; exact this
  have hv1 : v 1 = 0 := by have := hcoeff 0 3 1; simp at this; exact this
  have hv4 : v 4 = 0 := by have := hcoeff 0 2 2; simp at this; exact this
  have hv2 : v 2 = 0 := by have := hcoeff 3 0 1; simp [hv0, hv4] at this; exact this
  have hv6 : v 6 = 0 := by have := hcoeff 2 1 1; simp [hv1] at this; exact this
  have hv7 : v 7 = 0 := by have := hcoeff 2 0 2; simp [hv0, hv4] at this; exact this
  have hv3 : v 3 = 0 := by have := hcoeff 1 1 2; simp [hv1, hv6] at this; exact this
  have hv5 : v 5 = 0 := by have := hcoeff 0 1 3; simp [hv1, hv6] at this; exact this
  have hv_all : v = 0 := by
    funext k; fin_cases k <;> assumption
  intro i; rw [hv i, hv_all]; simp [eulerTriple]

/-- Triangular elimination for nodal normal form `x y z + x³ + z³`. -/
private lemma hasOnlyTrivialRuppert_nodal {E : Type*} [Field E] [CharZero E] :
    let x : MvPolynomial (Fin 3) E := MvPolynomial.X 0
    let y : MvPolynomial (Fin 3) E := MvPolynomial.X 1
    let z : MvPolynomial (Fin 3) E := MvPolynomial.X 2
    HasOnlyTrivialRuppert (x * y * z + x ^ 3 + z ^ 3) := by
  intro x y z G hG_hom hG_euler hG_closed
  obtain ⟨v, hv⟩ := exists_eulerTriple_of_syzygy G hG_hom hG_euler
  set F := x * y * z + x ^ 3 + z ^ 3
  have hR01 : F * (MvPolynomial.pderiv 1 (G 0) - MvPolynomial.pderiv 0 (G 1)) -
      (G 0 * MvPolynomial.pderiv 1 F - G 1 * MvPolynomial.pderiv 0 F) = 0 :=
    sub_eq_zero.mpr (hG_closed 0 1)
  have hexp := eulerTriple_explicit v
  have hG0 : G 0 = -(MvPolynomial.C (v 0) * x * y + MvPolynomial.C (v 1) * y ^ 2 +
      MvPolynomial.C (v 2 + v 4) * y * z + MvPolynomial.C (v 3) * x * z +
      MvPolynomial.C (v 5) * z ^ 2) := by rw [hv 0]; exact hexp.1
  have hG1 : G 1 = MvPolynomial.C (v 0) * x ^ 2 + MvPolynomial.C (v 1) * x * y +
      MvPolynomial.C (v 2) * x * z - MvPolynomial.C (v 6) * y * z -
      MvPolynomial.C (v 7) * z ^ 2 := by rw [hv 1]; exact hexp.2.1
  have hpd0F : MvPolynomial.pderiv 0 F = y * z + 3 * x ^ 2 := by
    simp only [F, x, y, z, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X, Pi.single_apply]
    norm_num
  have hpd1F : MvPolynomial.pderiv 1 F = x * z := by
    simp only [F, x, y, z, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X, Pi.single_apply]
    norm_num
  have hpd1G0 : MvPolynomial.pderiv 1 (G 0) =
      -(MvPolynomial.C (v 0) * x + 2 * MvPolynomial.C (v 1) * y +
        MvPolynomial.C (v 2 + v 4) * z) := by
    rw [hG0]
    simp only [x, y, z, map_neg, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, Pi.single_apply]
    norm_num; ring
  have hpd0G1 : MvPolynomial.pderiv 0 (G 1) =
      2 * MvPolynomial.C (v 0) * x + MvPolynomial.C (v 1) * y + MvPolynomial.C (v 2) * z := by
    rw [hG1]
    simp only [x, y, z, map_sub, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, Pi.single_apply]
    norm_num; ring
  rw [hpd1G0, hpd0G1, hpd0F, hpd1F, hG0, hG1] at hR01
  have hR_poly : F * (-(MvPolynomial.C (v 0) * x + 2 * MvPolynomial.C (v 1) * y +
        MvPolynomial.C (v 2 + v 4) * z) -
        (2 * MvPolynomial.C (v 0) * x + MvPolynomial.C (v 1) * y + MvPolynomial.C (v 2) * z)) -
      (-(MvPolynomial.C (v 0) * x * y + MvPolynomial.C (v 1) * y ^ 2 +
        MvPolynomial.C (v 2 + v 4) * y * z + MvPolynomial.C (v 3) * x * z +
        MvPolynomial.C (v 5) * z ^ 2) * (x * z) -
       (MvPolynomial.C (v 0) * x ^ 2 + MvPolynomial.C (v 1) * x * y +
        MvPolynomial.C (v 2) * x * z - MvPolynomial.C (v 6) * y * z -
        MvPolynomial.C (v 7) * z ^ 2) * (y * z + 3 * x ^ 2)) =
      MvPolynomial.monomial (mon3 0 0 4) (-2 * v 2 - v 4) +
      MvPolynomial.monomial (mon3 0 1 3) (-3 * v 1 - v 7) +
      MvPolynomial.monomial (mon3 0 2 2) (-v 6) +
      MvPolynomial.monomial (mon3 1 0 3) (-3 * v 0 + v 5) +
      MvPolynomial.monomial (mon3 1 2 1) (-v 1) +
      MvPolynomial.monomial (mon3 2 0 2) (v 3 - 3 * v 7) +
      MvPolynomial.monomial (mon3 2 1 1) (-v 0 - 3 * v 6) +
      MvPolynomial.monomial (mon3 3 0 1) (v 2 - v 4) := by
    simp only [monomial_mon3_eq, F, x, y, z, map_add, map_sub, map_mul, map_neg, map_ofNat]
    ring
  rw [hR_poly] at hR01
  have hcoeff : ∀ p q s,
      (if 0 = p ∧ 0 = q ∧ 4 = s then -2 * v 2 - v 4 else 0) +
      (if 0 = p ∧ 1 = q ∧ 3 = s then -3 * v 1 - v 7 else 0) +
      (if 0 = p ∧ 2 = q ∧ 2 = s then -v 6 else 0) +
      (if 1 = p ∧ 0 = q ∧ 3 = s then -3 * v 0 + v 5 else 0) +
      (if 1 = p ∧ 2 = q ∧ 1 = s then -v 1 else 0) +
      (if 2 = p ∧ 0 = q ∧ 2 = s then v 3 - 3 * v 7 else 0) +
      (if 2 = p ∧ 1 = q ∧ 1 = s then -v 0 - 3 * v 6 else 0) +
      (if 3 = p ∧ 0 = q ∧ 1 = s then v 2 - v 4 else 0) = 0 := by
    intro p q s
    have h0 := congrArg (fun P : MvPolynomial (Fin 3) E => P.coeff (mon3 p q s)) hR01
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, mon3_eq_iff,
      AddMonoidAlgebra.coeff_zero] at h0
    exact h0
  have hv1 : v 1 = 0 := by have := hcoeff 1 2 1; simp at this; exact this
  have hv6 : v 6 = 0 := by have := hcoeff 0 2 2; simp at this; exact this
  have hv0 : v 0 = 0 := by have := hcoeff 2 1 1; simp [hv6] at this; exact this
  have hv5 : v 5 = 0 := by have := hcoeff 1 0 3; simp [hv0] at this; exact this
  have hv7 : v 7 = 0 := by have := hcoeff 0 1 3; simp [hv1] at this; exact this
  have hv3 : v 3 = 0 := by have := hcoeff 2 0 2; simp [hv7] at this; exact this
  have h24 : v 2 - v 4 = 0 := by have := hcoeff 3 0 1; simp at this; exact this
  have h24' : -(2 * v 2) - v 4 = 0 := by have := hcoeff 0 0 4; simp at this; exact this
  have hv2 : v 2 = 0 := by
    have h3 : (3 : E) * v 2 = 0 := by linear_combination h24 - h24'
    exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
  have hv4 : v 4 = 0 := by linear_combination -h24 + hv2
  have hv_all : v = 0 := by
    funext k; fin_cases k <;> assumption
  intro i; rw [hv i, hv_all]; simp [eulerTriple]

/-- The Hessian polynomial `det (∂_i ∂_j F)` of a ternary polynomial `F`. -/
private noncomputable def hessian3 {E : Type*} [CommRing E] (F : MvPolynomial (Fin 3) E) :
    MvPolynomial (Fin 3) E :=
  (Matrix.of fun i j : Fin 3 => MvPolynomial.pderiv i (MvPolynomial.pderiv j F)).det

private lemma hessian3_isHomogeneous {E : Type*} [CommRing E]
    {F : MvPolynomial (Fin 3) E} (hF : F.IsHomogeneous 3) :
    (hessian3 F).IsHomogeneous 3 := by
  rw [hessian3, Matrix.det_fin_three]
  have h1 : ∀ i j : Fin 3, (MvPolynomial.pderiv i (MvPolynomial.pderiv j F)).IsHomogeneous 1 := by
    intro i j
    have h2 : (MvPolynomial.pderiv j F).IsHomogeneous 2 := MvPolynomial.IsHomogeneous.pderiv hF
    exact MvPolynomial.IsHomogeneous.pderiv h2
  have h3 : ∀ a b c d e f : Fin 3,
      (MvPolynomial.pderiv a (MvPolynomial.pderiv b F) *
       MvPolynomial.pderiv c (MvPolynomial.pderiv d F) *
       MvPolynomial.pderiv e (MvPolynomial.pderiv f F)).IsHomogeneous 3 :=
    fun a b c d e f => ((h1 a b).mul (h1 c d)).mul (h1 e f)
  simp only [Matrix.of_apply]
  exact (((((h3 0 0 1 1 2 2).sub (h3 0 0 1 2 2 1)).sub (h3 0 1 1 0 2 2)).add
    (h3 0 1 1 2 2 0)).add (h3 0 2 1 0 2 1)).sub (h3 0 2 1 1 2 0)

private lemma eval_hessian3_linSubst {E : Type*} [CommRing E]
    (T : Matrix (Fin 3) (Fin 3) E) (q : Fin 3 → E) (F : MvPolynomial (Fin 3) E) :
    MvPolynomial.eval q (hessian3 (linSubst T F)) =
      T.det * T.det * MvPolynomial.eval (T.mulVec q) (hessian3 F) := by
  let H1 : Matrix (Fin 3) (Fin 3) E :=
    Matrix.of fun k l => MvPolynomial.eval q (MvPolynomial.pderiv k (MvPolynomial.pderiv l (linSubst T F)))
  let H0 : Matrix (Fin 3) (Fin 3) E :=
    Matrix.of fun i j => MvPolynomial.eval (T.mulVec q) (MvPolynomial.pderiv i (MvPolynomial.pderiv j F))
  have hH1 : H1 = T.transpose * H0 * T := by
    ext k l
    simp only [H1, H0, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [pderiv_linSubst, map_sum]
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add, pderiv_linSubst,
      Finset.mul_sum, map_sum, map_mul, MvPolynomial.eval_C, eval_linSubst]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by
      rw [MvPolynomial.pderiv_comm i j F]; ring
  have hdet1 : MvPolynomial.eval q (hessian3 (linSubst T F)) = H1.det := by
    rw [hessian3]
    exact (RingHom.map_det (MvPolynomial.eval q) _).trans (by rfl)
  have hdet0 : MvPolynomial.eval (T.mulVec q) (hessian3 F) = H0.det := by
    rw [hessian3]
    exact (RingHom.map_det (MvPolynomial.eval (T.mulVec q)) _).trans (by rfl)
  rw [hdet1, hdet0, hH1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

/-- Every homogeneous ternary cubic `F` over an algebraically closed field shares a nonzero zero
with its Hessian `hessian3 F`. -/
private lemma exists_common_zero_hessian {E : Type} [Field E] [IsAlgClosed E]
    (F : MvPolynomial (Fin 3) E) (hF_hom : F.IsHomogeneous 3) :
    ∃ p : Fin 3 → E, p ≠ 0 ∧ MvPolynomial.eval p F = 0 ∧
      MvPolynomial.eval p (hessian3 F) = 0 := by
  classical
  by_contra hnone
  push Not at hnone
  let I : Ideal (MvPolynomial (Fin 3) E) := Ideal.span ({F, hessian3 F} : Set _)
  let m : Ideal (MvPolynomial (Fin 3) E) := RingHom.ker MvPolynomial.constantCoeff
  have hm_prime : m.IsPrime := RingHom.ker_isPrime MvPolynomial.constantCoeff
  have hI_le_m : I ≤ m := by
    rw [Ideal.span_le]
    intro g hg
    rcases hg with hg | hg
    · rw [hg]
      change MvPolynomial.constantCoeff F = 0
      rw [MvPolynomial.constantCoeff_eq]
      exact hF_hom.coeff_eq_zero (by simp)
    · rw [hg]
      change MvPolynomial.constantCoeff (hessian3 F) = 0
      rw [MvPolynomial.constantCoeff_eq]
      exact (hessian3_isHomogeneous hF_hom).coeff_eq_zero (by simp)
  have hm_le_rad : m ≤ I.radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := E) I]
    intro f hf
    change ∀ p ∈ MvPolynomial.zeroLocus E I, MvPolynomial.aeval p f = 0
    have haeval : ∀ (q : Fin 3 → E) (P : MvPolynomial (Fin 3) E),
        MvPolynomial.aeval q P = MvPolynomial.eval q P := fun _ _ => rfl
    intro p hp
    have hp0 : p = 0 := by
      by_contra hne
      have hFp : MvPolynomial.eval p F = 0 := by
        have := hp F (Ideal.subset_span (Set.mem_insert F _))
        rwa [haeval] at this
      have hHp : MvPolynomial.eval p (hessian3 F) = 0 := by
        have := hp (hessian3 F) (Ideal.subset_span (Set.mem_insert_of_mem F rfl))
        rwa [haeval] at this
      exact hnone p hne hFp hHp
    subst hp0
    have hconst : MvPolynomial.constantCoeff f = 0 := hf
    rw [haeval, MvPolynomial.eval_zero, hconst]
  have hm_min : m ∈ I.minimalPrimes := by
    refine ⟨⟨hm_prime, hI_le_m⟩, fun q ⟨hq_prime, hIq⟩ hqm => ?_⟩
    exact le_trans hm_le_rad (hq_prime.radical_le_iff.mpr hIq)
  have hht_le : m.height ≤ 2 := by
    have hI_eq : I = Ideal.span (({F, hessian3 F} : Finset (MvPolynomial (Fin 3) E)) : Set _) := by
      simp [I]
    rw [hI_eq] at hm_min
    have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hm_min
    have hcard : ({F, hessian3 F} : Finset (MvPolynomial (Fin 3) E)).card ≤ 2 :=
      Finset.card_le_two
    exact le_trans h1 (by exact_mod_cast hcard)
  -- Construct a strict chain of 4 prime ideals `p₀ < p₁ < p₂ < p₃ = m`, giving `3 ≤ m.height`.
  let kill : ℕ → MvPolynomial (Fin 3) E →+* MvPolynomial (Fin 3) E :=
    fun k => MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : Fin 3 => if i.val < k then 0 else MvPolynomial.X i)
  let pk : ℕ → PrimeSpectrum (MvPolynomial (Fin 3) E) :=
    fun k => ⟨RingHom.ker (kill k), RingHom.ker_isPrime (kill k)⟩
  have hkill_X : ∀ (k : ℕ) (i : Fin 3), kill k (MvPolynomial.X i) = if i.val < k then 0 else MvPolynomial.X i := by
    intro k i; simp [kill]
  have hle : ∀ k : ℕ, pk k ≤ pk (k + 1) := by
    intro k f hf
    change kill (k + 1) f = 0
    have hcomp : kill (k + 1) = (kill (k + 1)).comp (kill k) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [kill]
      · intro i
        simp only [RingHom.comp_apply, hkill_X]
        by_cases h1 : i.val < k
        · rw [if_pos (by omega), if_pos h1, map_zero]
        · rw [if_neg h1, hkill_X]
    rw [hcomp, RingHom.comp_apply, hf, map_zero]
  have hlt01 : pk 0 < pk 1 := lt_of_le_of_ne (hle 0) fun heq => by
    have hmem : MvPolynomial.X (0 : Fin 3) ∈ (pk 1).asIdeal := by simp [pk, hkill_X]
    rw [← heq] at hmem
    have h0 : (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) E) = 0 := by
      simpa [pk, hkill_X] using hmem
    exact MvPolynomial.X_ne_zero (0 : Fin 3) h0
  have hlt12 : pk 1 < pk 2 := lt_of_le_of_ne (hle 1) fun heq => by
    have hmem : MvPolynomial.X (1 : Fin 3) ∈ (pk 2).asIdeal := by simp [pk, hkill_X]
    rw [← heq] at hmem
    have h0 : (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) E) = 0 := by
      simpa [pk, hkill_X] using hmem
    exact MvPolynomial.X_ne_zero (1 : Fin 3) h0
  have hlt23 : pk 2 < pk 3 := lt_of_le_of_ne (hle 2) fun heq => by
    have hmem : MvPolynomial.X (2 : Fin 3) ∈ (pk 3).asIdeal := by simp [pk, hkill_X]
    rw [← heq] at hmem
    have h0 : (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) E) = 0 := by
      simpa [pk, hkill_X] using hmem
    exact MvPolynomial.X_ne_zero (2 : Fin 3) h0
  have hpk3_eq : (pk 3).asIdeal = m := by
    ext f
    have hkill3 : kill 3 = MvPolynomial.C.comp MvPolynomial.constantCoeff := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [kill]
      · intro i; simp [kill, i.isLt]
    change kill 3 f = 0 ↔ MvPolynomial.constantCoeff f = 0
    rw [hkill3, RingHom.comp_apply, MvPolynomial.C_eq_zero]
  let chain : LTSeries (PrimeSpectrum (MvPolynomial (Fin 3) E)) :=
    { length := 3
      toFun := fun i => pk i.val
      step := fun i => by
        fin_cases i
        · exact hlt01
        · exact hlt12
        · exact hlt23 }
  have hlast : chain.last ≤ ⟨m, hm_prime⟩ := by
    change (pk 3).asIdeal ≤ m
    rw [hpk3_eq]
  have hht_ge : (3 : ℕ∞) ≤ m.height := by
    have := Order.length_le_height hlast
    rw [← PrimeSpectrum.height_eq_orderHeight ⟨m, hm_prime⟩] at this
    exact this
  exact absurd (le_trans hht_ge hht_le) (by decide)

private lemma mat3_mul_eq_one {E : Type*} [CommRing E] (A B : Matrix (Fin 3) (Fin 3) E)
    (h : ∀ i j : Fin 3, ∑ k : Fin 3, A i k * B k j = if i = j then 1 else 0) :
    A * B = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]; exact h i j

private lemma irreducible_linSubst {E : Type*} [Field E]
    (T Tinv : Matrix (Fin 3) (Fin 3) E) (hTT : T * Tinv = 1) (hTT' : Tinv * T = 1)
    {F : MvPolynomial (Fin 3) E} (hF : Irreducible F) :
    Irreducible (linSubst T F) := by
  let e : MvPolynomial (Fin 3) E ≃ₐ[E] MvPolynomial (Fin 3) E :=
    AlgEquiv.ofAlgHom (linSubst T) (linSubst Tinv)
      (MvPolynomial.algHom_ext fun i => (linSubst_comp Tinv T _).trans (by rw [hTT', linSubst_one]; rfl))
      (MvPolynomial.algHom_ext fun i => (linSubst_comp T Tinv _).trans (by rw [hTT, linSubst_one]; rfl))
  exact (MulEquiv.irreducible_iff e.toRingEquiv.toMulEquiv).mpr hF

private lemma irreducible_C_mul {E : Type*} [Field E] {c : E} (hc : c ≠ 0)
    {F : MvPolynomial (Fin 3) E} (hF : Irreducible F) :
    Irreducible (MvPolynomial.C c * F) := by
  have hu : IsUnit (MvPolynomial.C c : MvPolynomial (Fin 3) E) :=
    (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C
  exact (Associated.irreducible_iff ⟨hu.unit, by simp [mul_comm]⟩).mp hF

/-- The 10 degree-3 monomials in 3 variables. -/
private noncomputable def deg3Monoms : Fin 10 → (Fin 3 →₀ ℕ) :=
  ![mon3 0 3 0, mon3 1 2 0, mon3 0 2 1, mon3 2 1 0, mon3 1 1 1,
    mon3 0 1 2, mon3 3 0 0, mon3 2 0 1, mon3 1 0 2, mon3 0 0 3]

private lemma deg3Monoms_injective : Function.Injective deg3Monoms := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp only [deg3Monoms, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mon3_eq_iff, Fin.mk_one, Fin.reduceFinMk] at hij
  all_goals
    first | rfl | omega

private lemma deg3Monoms_sum (k : Fin 10) : (deg3Monoms k).sum (fun _ m => m) = 3 := by
  fin_cases k <;> simp [deg3Monoms, mon3_sum]

private lemma sum_fin_ten {A : Type*} [AddCommMonoid A] (f : Fin 10 → A) :
    ∑ k : Fin 10, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp [Fin.sum_univ_succ]; abel

private lemma exists_deg3Monoms (d : Fin 3 →₀ ℕ) (hd : d.sum (fun _ m => m) = 3) :
    ∃ k : Fin 10, deg3Monoms k = d := by
  have hd_eq : d = mon3 (d 0) (d 1) (d 2) := finsupp_fin3_eq_mon3 d
  have hsum : d 0 + d 1 + d 2 = 3 := by
    rw [← mon3_sum (d 0) (d 1) (d 2), ← hd_eq]; exact hd
  have ha : d 0 ≤ 3 := by omega
  have hb : d 1 ≤ 3 := by omega
  interval_cases h0 : d 0 <;> interval_cases h1 : d 1
  · exact ⟨9, by rw [hd_eq, show d 2 = 3 by omega]; rfl⟩
  · exact ⟨5, by rw [hd_eq, show d 2 = 2 by omega]; rfl⟩
  · exact ⟨2, by rw [hd_eq, show d 2 = 1 by omega]; rfl⟩
  · exact ⟨0, by rw [hd_eq, show d 2 = 0 by omega]; rfl⟩
  · exact ⟨8, by rw [hd_eq, show d 2 = 2 by omega]; rfl⟩
  · exact ⟨4, by rw [hd_eq, show d 2 = 1 by omega]; rfl⟩
  · exact ⟨1, by rw [hd_eq, show d 2 = 0 by omega]; rfl⟩
  · omega
  · exact ⟨7, by rw [hd_eq, show d 2 = 1 by omega]; rfl⟩
  · exact ⟨3, by rw [hd_eq, show d 2 = 0 by omega]; rfl⟩
  · omega
  · omega
  · exact ⟨6, by rw [hd_eq, show d 2 = 0 by omega]; rfl⟩
  · omega
  · omega
  · omega

/-- Every homogeneous degree-3 polynomial in 3 variables is the sum of its 10 monomials. -/
private lemma homog3_ternary_expand {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin 3) R} (hP : P.IsHomogeneous 3) :
    let x : MvPolynomial (Fin 3) R := MvPolynomial.X 0
    let y : MvPolynomial (Fin 3) R := MvPolynomial.X 1
    let z : MvPolynomial (Fin 3) R := MvPolynomial.X 2
    P = MvPolynomial.C (P.coeff (mon3 0 3 0)) * y ^ 3 +
        MvPolynomial.C (P.coeff (mon3 1 2 0)) * x * y ^ 2 +
        MvPolynomial.C (P.coeff (mon3 0 2 1)) * y ^ 2 * z +
        MvPolynomial.C (P.coeff (mon3 2 1 0)) * x ^ 2 * y +
        MvPolynomial.C (P.coeff (mon3 1 1 1)) * x * y * z +
        MvPolynomial.C (P.coeff (mon3 0 1 2)) * y * z ^ 2 +
        MvPolynomial.C (P.coeff (mon3 3 0 0)) * x ^ 3 +
        MvPolynomial.C (P.coeff (mon3 2 0 1)) * x ^ 2 * z +
        MvPolynomial.C (P.coeff (mon3 1 0 2)) * x * z ^ 2 +
        MvPolynomial.C (P.coeff (mon3 0 0 3)) * z ^ 3 := by
  intro x y z
  have hsum : P = ∑ k : Fin 10, MvPolynomial.monomial (deg3Monoms k) (P.coeff (deg3Monoms k)) := by
    conv_lhs => rw [P.as_sum]
    have hsub : P.support ⊆ Finset.univ.image deg3Monoms := by
      intro d hd
      have hdeg : d.sum (fun _ m => m) = 3 := by
        simpa [Finsupp.weight_apply] using hP (MvPolynomial.mem_support_iff.mp hd)
      obtain ⟨k, rfl⟩ := exists_deg3Monoms d hdeg
      exact Finset.mem_image_of_mem deg3Monoms (Finset.mem_univ k)
    rw [Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun i _ j _ hij => deg3Monoms_injective hij)]
    · intro d _ hd
      have hcoeff : P.coeff d = 0 :=
        Classical.byContradiction (fun h => hd (MvPolynomial.mem_support_iff.mpr h))
      rw [hcoeff, map_zero]
  conv_lhs => rw [hsum, sum_fin_ten]
  dsimp only [deg3Monoms, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk]
  simp only [monomial_mon3_eq, x, y, z]
  ring

/-- A homogeneous cubic in two variables `x, z` over an algebraically closed field is reducible. -/
lemma not_irreducible_binary_cubic {E : Type} [Field E] [IsAlgClosed E]
    (c₃ c₂ c₁ c₀ : E) :
    let x : MvPolynomial (Fin 3) E := MvPolynomial.X 0
    let z : MvPolynomial (Fin 3) E := MvPolynomial.X 2
    ¬ Irreducible (MvPolynomial.C c₃ * x ^ 3 + MvPolynomial.C c₂ * x ^ 2 * z +
      MvPolynomial.C c₁ * x * z ^ 2 + MvPolynomial.C c₀ * z ^ 3) := by
  intro x z hirr
  set P := MvPolynomial.C c₃ * x ^ 3 + MvPolynomial.C c₂ * x ^ 2 * z +
    MvPolynomial.C c₁ * x * z ^ 2 + MvPolynomial.C c₀ * z ^ 3
  have hP0 : P ≠ 0 := hirr.ne_zero
  have hcontra : ∀ (L Q : MvPolynomial (Fin 3) E),
      L.IsHomogeneous 1 → Q.IsHomogeneous 2 → P = L * Q → False := by
    intro L Q hL hQ hPQ
    have hL0 : L ≠ 0 := fun h0 => hP0 (by rw [hPQ, h0, zero_mul])
    have hQ0 : Q ≠ 0 := fun h0 => hP0 (by rw [hPQ, h0, mul_zero])
    rcases hirr.isUnit_or_isUnit hPQ with huL | huQ
    · have := (isUnit_iff_totalDegree_zero hL0).mp huL
      rw [hL.totalDegree hL0] at this; omega
    · have := (isUnit_iff_totalDegree_zero hQ0).mp huQ
      rw [hQ.totalDegree hQ0] at this; omega
  have hx : x.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X E 0
  have hz : z.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X E 2
  by_cases hc₃ : c₃ = 0
  · refine hcontra z (MvPolynomial.C c₂ * x ^ 2 + MvPolynomial.C c₁ * x * z + MvPolynomial.C c₀ * z ^ 2) hz ?_ ?_
    · have h1 : (MvPolynomial.C c₂ * x ^ 2).IsHomogeneous 2 := by
        simpa using (MvPolynomial.isHomogeneous_C (Fin 3) c₂).mul (hx.pow 2)
      have h2 : (MvPolynomial.C c₁ * x * z).IsHomogeneous 2 := by
        simpa [mul_assoc] using (MvPolynomial.isHomogeneous_C (Fin 3) c₁).mul (hx.mul hz)
      have h3 : (MvPolynomial.C c₀ * z ^ 2).IsHomogeneous 2 := by
        simpa using (MvPolynomial.isHomogeneous_C (Fin 3) c₀).mul (hz.pow 2)
      exact (h1.add h2).add h3
    · simp only [P, hc₃, map_zero, zero_mul, zero_add]; ring
  · let q : Polynomial E := Polynomial.C c₃ * Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2 +
      Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀
    have hdeg_q : q.degree ≠ 0 := by
      have h3 : (Polynomial.C c₃ * Polynomial.X ^ 3 : Polynomial E).natDegree = 3 := by
        rw [Polynomial.natDegree_C_mul_X_pow 3 c₃ hc₃]
      have hlt : (Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X +
          Polynomial.C c₀ : Polynomial E).natDegree < (Polynomial.C c₃ * Polynomial.X ^ 3 : Polynomial E).natDegree := by
        have h2 : (Polynomial.C c₂ * Polynomial.X ^ 2 : Polynomial E).natDegree ≤ 2 :=
          le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
        have h1 : (Polynomial.C c₁ * Polynomial.X : Polynomial E).natDegree ≤ 1 :=
          le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
        have h0 : (Polynomial.C c₀ : Polynomial E).natDegree ≤ 0 := by simp
        have h12 := Polynomial.natDegree_add_le (Polynomial.C c₂ * Polynomial.X ^ 2) (Polynomial.C c₁ * Polynomial.X)
        have h120 := Polynomial.natDegree_add_le (Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X) (Polynomial.C c₀)
        omega
      have hq_eq : q = Polynomial.C c₃ * Polynomial.X ^ 3 +
          (Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀) := by ring
      have hq_nat : q.natDegree = 3 := by
        rw [hq_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, h3]
      intro h0
      have h0' : q.degree = ((0 : ℕ) : WithBot ℕ) := h0
      have := Polynomial.natDegree_eq_of_degree_eq_some h0'
      omega
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q hdeg_q
    have hroot : c₃ * r ^ 3 + c₂ * r ^ 2 + c₁ * r + c₀ = 0 := by
      simpa [q, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X] using hr
    refine hcontra (x - MvPolynomial.C r * z)
      (MvPolynomial.C c₃ * x ^ 2 + MvPolynomial.C (c₃ * r + c₂) * x * z +
        MvPolynomial.C (c₃ * r ^ 2 + c₂ * r + c₁) * z ^ 2) ?_ ?_ ?_
    · exact hx.sub (by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) r).mul hz)
    · have h1 : (MvPolynomial.C c₃ * x ^ 2).IsHomogeneous 2 := by
        simpa using (MvPolynomial.isHomogeneous_C (Fin 3) c₃).mul (hx.pow 2)
      have h2 : (MvPolynomial.C (c₃ * r + c₂) * x * z).IsHomogeneous 2 := by
        rw [mul_assoc]; exact (MvPolynomial.isHomogeneous_C (Fin 3) (c₃ * r + c₂)).mul (hx.mul hz)
      have h3 : (MvPolynomial.C (c₃ * r ^ 2 + c₂ * r + c₁) * z ^ 2).IsHomogeneous 2 :=
        (MvPolynomial.isHomogeneous_C (Fin 3) (c₃ * r ^ 2 + c₂ * r + c₁)).mul (hz.pow 2)
      exact (h1.add h2).add h3
    · have hC0 : MvPolynomial.C (c₃ * r ^ 3 + c₂ * r ^ 2 + c₁ * r + c₀) = (0 : MvPolynomial (Fin 3) E) := by
        rw [hroot, map_zero]
      simp only [P, map_add, map_mul, map_pow] at hC0 ⊢
      linear_combination hC0 * z ^ 3

/-- A variable `X i` cannot divide an irreducible homogeneous cubic. -/
private lemma not_dvd_X_of_homog3_irred {E : Type} [Field E]
    (Q : MvPolynomial (Fin 3) E) (i : Fin 3)
    (hQ_hom : Q.IsHomogeneous 3) (hQ_irred : Irreducible Q) :
    ¬ (MvPolynomial.X i ∣ Q) := by
  rintro ⟨R, hR⟩
  have hR0 : R ≠ 0 := fun h0 => hQ_irred.ne_zero (by rw [hR, h0, mul_zero])
  have hX0 : (MvPolynomial.X i : MvPolynomial (Fin 3) E) ≠ 0 := MvPolynomial.X_ne_zero i
  obtain ⟨_, _, hdeg⟩ := isHomogeneous_factors_of_mul (hR ▸ hQ_hom) hX0 hR0
  have hXdeg : (MvPolynomial.X i : MvPolynomial (Fin 3) E).totalDegree = 1 :=
    (MvPolynomial.isHomogeneous_X E i).totalDegree hX0
  rcases hQ_irred.isUnit_or_isUnit hR with huX | huR
  · have := (isUnit_iff_totalDegree_zero hX0).mp huX; omega
  · have := (isUnit_iff_totalDegree_zero hR0).mp huR; omega

/-- Unscaled Weierstrass normal form `y² z + c₃ x³ + c₂ x² z + c₁ x z² + c₀ z³`. -/
private lemma hasOnlyTrivialRuppert_weierstrass_unscaled {E : Type} [Field E] [CharZero E]
    (c₃ c₂ c₁ c₀ : E) :
    let x : MvPolynomial (Fin 3) E := MvPolynomial.X 0
    let y : MvPolynomial (Fin 3) E := MvPolynomial.X 1
    let z : MvPolynomial (Fin 3) E := MvPolynomial.X 2
    let Q := y ^ 2 * z + MvPolynomial.C c₃ * x ^ 3 + MvPolynomial.C c₂ * x ^ 2 * z +
      MvPolynomial.C c₁ * x * z ^ 2 + MvPolynomial.C c₀ * z ^ 3
    Irreducible Q → HasOnlyTrivialRuppert Q := by
  intro x y z Q hQ_irred
  have hc₃ : c₃ ≠ 0 := by
    intro h0
    have hQ_hom : Q.IsHomogeneous 3 := by
      have hx : x.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X E 0
      have hy : y.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X E 1
      have hz : z.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X E 2
      have t0 : (y ^ 2 * z).IsHomogeneous 3 := (hy.pow 2).mul hz
      have t3 : (MvPolynomial.C c₃ * x ^ 3).IsHomogeneous 3 := by
        simpa using (MvPolynomial.isHomogeneous_C (Fin 3) c₃).mul (hx.pow 3)
      have t2 : (MvPolynomial.C c₂ * x ^ 2 * z).IsHomogeneous 3 := by
        simpa [mul_assoc] using (MvPolynomial.isHomogeneous_C (Fin 3) c₂).mul ((hx.pow 2).mul hz)
      have t1 : (MvPolynomial.C c₁ * x * z ^ 2).IsHomogeneous 3 := by
        simpa [mul_assoc] using (MvPolynomial.isHomogeneous_C (Fin 3) c₁).mul (hx.mul (hz.pow 2))
      have t0' : (MvPolynomial.C c₀ * z ^ 3).IsHomogeneous 3 := by
        simpa using (MvPolynomial.isHomogeneous_C (Fin 3) c₀).mul (hz.pow 3)
      exact (((t0.add t3).add t2).add t1).add t0'
    apply not_dvd_X_of_homog3_irred Q 2 hQ_hom hQ_irred
    refine ⟨y ^ 2 + MvPolynomial.C c₂ * x ^ 2 + MvPolynomial.C c₁ * x * z + MvPolynomial.C c₀ * z ^ 2, ?_⟩
    simp only [Q, h0, map_zero, zero_mul, add_zero, z]; ring
  set α : E := -c₃
  have hα : α ≠ 0 := neg_ne_zero.mpr hc₃
  let Ts : Matrix (Fin 3) (Fin 3) E := ![![1, 0, 0], ![0, 1, 0], ![0, 0, α]]
  let Tsinv : Matrix (Fin 3) (Fin 3) E := ![![1, 0, 0], ![0, 1, 0], ![0, 0, α⁻¹]]
  have hTs : Ts * Tsinv = 1 := by
    apply mat3_mul_eq_one; intro i j; fin_cases i <;> fin_cases j <;>
      simp [Ts, Tsinv, Fin.sum_univ_three, hα]
  have hTs' : Tsinv * Ts = 1 := by
    apply mat3_mul_eq_one; intro i j; fin_cases i <;> fin_cases j <;>
      simp [Ts, Tsinv, Fin.sum_univ_three, hα]
  refine hasOnlyTrivialRuppert_of_linSubst Ts Tsinv hTs hTs' ?_
  refine hasOnlyTrivialRuppert_of_C_mul (inv_ne_zero hα) ?_
  have heq : MvPolynomial.C α⁻¹ * linSubst Ts Q =
      y ^ 2 * z - (x ^ 3 + MvPolynomial.C (-c₂) * x ^ 2 * z +
        MvPolynomial.C (-c₁ * α) * x * z ^ 2 + MvPolynomial.C (-c₀ * α ^ 2) * z ^ 3) := by
    simp only [Q, x, y, z, linSubst, map_add, map_mul, map_pow, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq, Fin.sum_univ_three, Ts,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_neg, map_zero, map_one]
    have hαinv : MvPolynomial.C α⁻¹ * MvPolynomial.C α = (1 : MvPolynomial (Fin 3) E) := by
      rw [← map_mul, inv_mul_cancel₀ hα, map_one]
    have hc3eq : MvPolynomial.C c₃ = -(MvPolynomial.C α : MvPolynomial (Fin 3) E) := by
      simp [α]
    rw [hc3eq]
    linear_combination (MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 - MvPolynomial.X 0 ^ 3 +
      MvPolynomial.C c₂ * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 +
      MvPolynomial.C c₁ * MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 +
      MvPolynomial.C c₀ * MvPolynomial.C α ^ 2 * MvPolynomial.X 2 ^ 3) * hαinv
  rw [heq]
  exact hasOnlyTrivialRuppert_weierstrass (-c₂) (-c₁ * α) (-c₀ * α ^ 2)

/-- Smooth inflection-point case: `F1` vanishes with its Hessian at `(0, 1, 0)` and has nonzero
`y²`-linear tangent `ax * x + az * z`. -/
private lemma hasOnlyTrivialRuppert_smooth {E : Type} [Field E] [CharZero E]
    (F1 : MvPolynomial (Fin 3) E) (hF1_hom : F1.IsHomogeneous 3) (hF1_irred : Irreducible F1)
    (hF1_p : MvPolynomial.eval ![0, 1, 0] F1 = 0)
    (hH1_p : MvPolynomial.eval ![0, 1, 0] (hessian3 F1) = 0)
    (h030 : F1.coeff (mon3 0 3 0) = 0)
    (hsmooth : F1.coeff (mon3 1 2 0) ≠ 0 ∨ F1.coeff (mon3 0 2 1) ≠ 0) :
    HasOnlyTrivialRuppert F1 := by
  let x : MvPolynomial (Fin 3) E := MvPolynomial.X 0
  let y : MvPolynomial (Fin 3) E := MvPolynomial.X 1
  let z : MvPolynomial (Fin 3) E := MvPolynomial.X 2
  set ax := F1.coeff (mon3 1 2 0)
  set az := F1.coeff (mon3 0 2 1)
  have hF1_exp := homog3_ternary_expand hF1_hom
  have hex_T2 : ∃ T Tinv : Matrix (Fin 3) (Fin 3) E,
      T * Tinv = 1 ∧ Tinv * T = 1 ∧ T.mulVec ![0, 1, 0] = ![0, 1, 0] ∧
      linSubst T y = y ∧
      linSubst T (MvPolynomial.C ax * x + MvPolynomial.C az * z) = z ∧
      T 0 1 = 0 ∧ T 2 1 = 0 := by
    by_cases haz : az ≠ 0
    · let T : Matrix (Fin 3) (Fin 3) E :=
        ![![1, 0, 0], ![0, 1, 0], ![-ax * az⁻¹, 0, az⁻¹]]
      let Tinv : Matrix (Fin 3) (Fin 3) E :=
        ![![1, 0, 0], ![0, 1, 0], ![ax, 0, az]]
      refine ⟨T, Tinv, ?_, ?_, ?_, ?_, ?_, by simp [T], by simp [T]⟩
      · apply mat3_mul_eq_one; intro i j; fin_cases i <;> fin_cases j <;>
          simp [T, Tinv, Fin.sum_univ_three, haz] <;> field_simp <;> ring
      · apply mat3_mul_eq_one; intro i j; fin_cases i <;> fin_cases j <;>
          simp [T, Tinv, Fin.sum_univ_three, haz] <;> field_simp <;> ring
      · ext i; fin_cases i <;> simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · simp [y, linSubst, Fin.sum_univ_three, T]
      · simp only [x, z, linSubst, map_add, map_mul, map_neg, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Fin.sum_univ_three, T, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, map_zero, map_one, zero_mul, add_zero, zero_add, one_mul]
        have h2 : MvPolynomial.C az * MvPolynomial.C az⁻¹ = (1 : MvPolynomial (Fin 3) E) := by
          rw [← map_mul, mul_inv_cancel₀ haz, map_one]
        linear_combination (MvPolynomial.X 2 - MvPolynomial.C ax * MvPolynomial.X 0) * h2
    · push Not at haz
      have hax : ax ≠ 0 := hsmooth.resolve_right (not_not.mpr haz)
      let T : Matrix (Fin 3) (Fin 3) E := ![![0, 0, ax⁻¹], ![0, 1, 0], ![1, 0, 0]]
      let Tinv : Matrix (Fin 3) (Fin 3) E := ![![0, 0, 1], ![0, 1, 0], ![ax, 0, 0]]
      refine ⟨T, Tinv, ?_, ?_, ?_, ?_, ?_, by simp [T], by simp [T]⟩
      · apply mat3_mul_eq_one; intro i j; fin_cases i <;> fin_cases j <;>
          simp [T, Tinv, Fin.sum_univ_three, hax]
      · apply mat3_mul_eq_one; intro i j; fin_cases i <;> fin_cases j <;>
          simp [T, Tinv, Fin.sum_univ_three, hax]
      · ext i; fin_cases i <;> simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · simp [y, linSubst, Fin.sum_univ_three, T]
      · simp only [x, z, haz, linSubst, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Fin.sum_univ_three, T, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, map_zero, zero_mul, add_zero, zero_add]
        have h1 : MvPolynomial.C ax * MvPolynomial.C ax⁻¹ = (1 : MvPolynomial (Fin 3) E) := by
          rw [← map_mul, mul_inv_cancel₀ hax, map_one]
        linear_combination MvPolynomial.X 2 * h1
  rcases hex_T2 with ⟨T2, T2inv, hT2, hT2', hT2p, hT2y, hT2tan, hT2_01, hT2_21⟩
  refine hasOnlyTrivialRuppert_of_linSubst T2 T2inv hT2 hT2' ?_
  set F2 := linSubst T2 F1
  have hF2_hom : F2.IsHomogeneous 3 := linSubst_isHomogeneous T2 hF1_hom
  have hF2_irred : Irreducible F2 := irreducible_linSubst T2 T2inv hT2 hT2' hF1_irred
  have hH2_p : MvPolynomial.eval ![0, 1, 0] (hessian3 F2) = 0 := by
    rw [eval_hessian3_linSubst, hT2p, hH1_p, mul_zero]
  have hF2_exp := homog3_ternary_expand hF2_hom
  have hF2_030 : F2.coeff (mon3 0 3 0) = 0 := by
    have h0 : MvPolynomial.eval ![0, 1, 0] F2 = 0 := by rw [eval_linSubst, hT2p, hF1_p]
    rw [hF2_exp] at h0
    simpa [MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_pow,
      MvPolynomial.eval_C, MvPolynomial.eval_X] using h0
  have hF2_y2 : F2.coeff (mon3 1 2 0) = 0 ∧ F2.coeff (mon3 0 2 1) = 1 := by
    let Q1 : MvPolynomial (Fin 3) E :=
      MvPolynomial.C (F1.coeff (mon3 2 1 0)) * x ^ 2 +
      MvPolynomial.C (F1.coeff (mon3 1 1 1)) * x * z +
      MvPolynomial.C (F1.coeff (mon3 0 1 2)) * z ^ 2
    let R1 : MvPolynomial (Fin 3) E :=
      MvPolynomial.C (F1.coeff (mon3 3 0 0)) * x ^ 3 +
      MvPolynomial.C (F1.coeff (mon3 2 0 1)) * x ^ 2 * z +
      MvPolynomial.C (F1.coeff (mon3 1 0 2)) * x * z ^ 2 +
      MvPolynomial.C (F1.coeff (mon3 0 0 3)) * z ^ 3
    have hF1_split : F1 = y ^ 2 * (MvPolynomial.C ax * x + MvPolynomial.C az * z) + y * Q1 + R1 := by
      rw [hF1_exp, h030]
      simp only [Q1, R1, ax, az, map_zero, zero_mul, zero_add]
      ring
    have hF2_split : F2 = y ^ 2 * z + y * linSubst T2 Q1 + linSubst T2 R1 := by
      change linSubst T2 F1 = _
      rw [hF1_split, map_add, map_add, map_mul, map_pow, map_mul, hT2y, hT2tan]
    have hpd_lin_zero : ∀ P : MvPolynomial (Fin 3) E,
        MvPolynomial.pderiv 1 P = 0 → MvPolynomial.pderiv 1 (linSubst T2 P) = 0 := by
      intro P hP
      rw [pderiv_linSubst, Fin.sum_univ_three, hT2_01, hT2_21, hP]
      simp
    have hQ1_pd : MvPolynomial.pderiv 1 (linSubst T2 Q1) = 0 := hpd_lin_zero Q1 (by
      simp [Q1, x, z, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X])
    have hR1_pd : MvPolynomial.pderiv 1 (linSubst T2 R1) = 0 := hpd_lin_zero R1 (by
      simp [R1, x, z, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X])
    have hpd2_lhs : MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 F2) = 2 * z := by
      rw [hF2_split]
      have h1 : MvPolynomial.pderiv 1 (y ^ 2 * z + y * linSubst T2 Q1 + linSubst T2 R1) =
          2 * y * z + linSubst T2 Q1 := by
        simp only [map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, hQ1_pd, hR1_pd]
        have hy : MvPolynomial.pderiv 1 y = 1 := by simp [y, MvPolynomial.pderiv_X]
        have hz : MvPolynomial.pderiv 1 z = 0 := by simp [z, MvPolynomial.pderiv_X]
        rw [hy, hz]; norm_num
      rw [h1]
      simp only [map_add, MvPolynomial.pderiv_mul, hQ1_pd]
      have hy : MvPolynomial.pderiv 1 y = 1 := by simp [y, MvPolynomial.pderiv_X]
      have hz : MvPolynomial.pderiv 1 z = 0 := by simp [z, MvPolynomial.pderiv_X]
      have h2 : MvPolynomial.pderiv 1 (2 : MvPolynomial (Fin 3) E) = 0 := by
        rw [← map_ofNat MvPolynomial.C 2, MvPolynomial.pderiv_C]
      rw [hy, hz, h2]; ring
    have hpd2_rhs : MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 F2) =
        2 * MvPolynomial.C (F2.coeff (mon3 1 2 0)) * x +
        2 * MvPolynomial.C (F2.coeff (mon3 0 2 1)) * z := by
      have h2 : MvPolynomial.pderiv 1 (2 : MvPolynomial (Fin 3) E) = 0 := by
        rw [← map_ofNat MvPolynomial.C 2, MvPolynomial.pderiv_C]
      conv_lhs => rw [hF2_exp, hF2_030]
      simp [x, y, z, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, h2]
      ring
    have heq : 2 * MvPolynomial.C (F2.coeff (mon3 1 2 0)) * x +
        2 * MvPolynomial.C (F2.coeff (mon3 0 2 1)) * z = 2 * z :=
      hpd2_rhs.symm.trans hpd2_lhs
    constructor
    · have h0 := congrArg (MvPolynomial.eval ![1, 0, 0]) heq
      simp only [x, z, map_add, map_mul, map_ofNat, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, mul_one, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left two_ne_zero
    · have h0 := congrArg (MvPolynomial.eval ![0, 0, 1]) heq
      simp only [x, z, map_add, map_mul, map_ofNat, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, mul_one, zero_add] at h0
      exact mul_left_cancel₀ two_ne_zero (h0.trans (mul_one 2).symm)
  set b_xx := F2.coeff (mon3 2 1 0)
  set b_xz := F2.coeff (mon3 1 1 1)
  set b_zz := F2.coeff (mon3 0 1 2)
  set c₃ := F2.coeff (mon3 3 0 0)
  set c₂ := F2.coeff (mon3 2 0 1)
  set c₁ := F2.coeff (mon3 1 0 2)
  set c₀ := F2.coeff (mon3 0 0 3)
  have hF2_form : F2 = y ^ 2 * z + MvPolynomial.C b_xx * x ^ 2 * y +
      MvPolynomial.C b_xz * x * y * z + MvPolynomial.C b_zz * y * z ^ 2 +
      MvPolynomial.C c₃ * x ^ 3 + MvPolynomial.C c₂ * x ^ 2 * z +
      MvPolynomial.C c₁ * x * z ^ 2 + MvPolynomial.C c₀ * z ^ 3 := by
    rw [hF2_exp, hF2_030, hF2_y2.1, hF2_y2.2]
    simp only [map_zero, map_one, zero_mul, zero_add, one_mul]; ring
  have hb_xx : b_xx = 0 := by
    have hH_val : MvPolynomial.eval ![0, 1, 0] (hessian3 F2) = -8 * b_xx := by
      rw [hessian3, Matrix.det_fin_three]
      simp only [Matrix.of_apply, map_sub, map_add, map_mul]
      have h00 : MvPolynomial.eval ![0, 1, 0] (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 F2)) = 2 * b_xx := by
        rw [hF2_form]; simp [x, y, z, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]; ring
      have h01 : MvPolynomial.eval ![0, 1, 0] (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 F2)) = 0 := by
        rw [hF2_form]; simp [x, y, z, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]
      have h10 : MvPolynomial.eval ![0, 1, 0] (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 F2)) = 0 := by
        rw [MvPolynomial.pderiv_comm]; exact h01
      have h02 : MvPolynomial.eval ![0, 1, 0] (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 2 F2)) = b_xz := by
        rw [hF2_form]; simp [x, y, z, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]
      have h20 : MvPolynomial.eval ![0, 1, 0] (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 0 F2)) = b_xz := by
        rw [MvPolynomial.pderiv_comm]; exact h02
      have h11 : MvPolynomial.eval ![0, 1, 0] (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 F2)) = 0 := by
        rw [hF2_form]; simp [x, y, z, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]
      have h12 : MvPolynomial.eval ![0, 1, 0] (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 2 F2)) = 2 := by
        rw [hF2_form]; simp [x, y, z, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]
      have h21 : MvPolynomial.eval ![0, 1, 0] (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 1 F2)) = 2 := by
        rw [MvPolynomial.pderiv_comm]; exact h12
      have h22 : MvPolynomial.eval ![0, 1, 0] (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 F2)) = 2 * b_zz := by
        rw [hF2_form]; simp [x, y, z, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]; ring
      rw [h00, h11, h22, h12, h21, h01, h10, h20, h02]; ring
    rw [hH_val] at hH2_p
    exact (mul_eq_zero.mp hH2_p).resolve_left (by norm_num)
  let T3 : Matrix (Fin 3) (Fin 3) E :=
    ![![1, 0, 0], ![-b_xz / 2, 1, -b_zz / 2], ![0, 0, 1]]
  let T3inv : Matrix (Fin 3) (Fin 3) E :=
    ![![1, 0, 0], ![b_xz / 2, 1, b_zz / 2], ![0, 0, 1]]
  have hT3 : T3 * T3inv = 1 := by
    apply mat3_mul_eq_one; intro i j; fin_cases i <;> fin_cases j <;>
      simp [T3, T3inv, Fin.sum_univ_three] <;> ring
  have hT3' : T3inv * T3 = 1 := by
    apply mat3_mul_eq_one; intro i j; fin_cases i <;> fin_cases j <;>
      simp [T3, T3inv, Fin.sum_univ_three] <;> ring
  refine hasOnlyTrivialRuppert_of_linSubst T3 T3inv hT3 hT3' ?_
  have hF3_irred : Irreducible (linSubst T3 F2) := irreducible_linSubst T3 T3inv hT3 hT3' hF2_irred
  have hF3_eq : linSubst T3 F2 = y ^ 2 * z + MvPolynomial.C c₃ * x ^ 3 +
      MvPolynomial.C (c₂ - b_xz ^ 2 / 4) * x ^ 2 * z +
      MvPolynomial.C (c₁ - b_xz * b_zz / 2) * x * z ^ 2 +
      MvPolynomial.C (c₀ - b_zz ^ 2 / 4) * z ^ 3 := by
    rw [hF2_form, hb_xx]
    simp only [x, y, z, linSubst, map_add, map_sub, map_mul, map_pow, map_zero, map_one,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq,
      Fin.sum_univ_three, T3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, add_zero, zero_add, one_mul]
    have hdiv2 : ∀ r : E, (MvPolynomial.C (r / 2) : MvPolynomial (Fin 3) E) =
        MvPolynomial.C r * MvPolynomial.C (2⁻¹ : E) := by
      intro r; rw [← map_mul, div_eq_mul_inv]
    have hdiv4 : ∀ r : E, (MvPolynomial.C (r / 4) : MvPolynomial (Fin 3) E) =
        MvPolynomial.C r * MvPolynomial.C (2⁻¹ : E) ^ 2 := by
      intro r; rw [← map_pow, ← map_mul, div_eq_mul_inv]; congr 1; norm_num
    have h2inv : (2 : MvPolynomial (Fin 3) E) * MvPolynomial.C (2⁻¹ : E) = 1 := by
      rw [← map_ofNat MvPolynomial.C 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
    rw [hdiv2 (-b_xz), hdiv2 (-b_zz), hdiv4 (b_xz ^ 2), hdiv2 (b_xz * b_zz), hdiv4 (b_zz ^ 2)]
    simp only [map_neg, map_pow, map_mul]
    linear_combination
      (-MvPolynomial.C b_xz * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 -
       MvPolynomial.C b_zz * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 +
       MvPolynomial.C b_xz ^ 2 * MvPolynomial.C (2⁻¹ : E) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 +
       MvPolynomial.C b_xz * MvPolynomial.C b_zz * MvPolynomial.C (2⁻¹ : E) * MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 +
       MvPolynomial.C b_zz ^ 2 * MvPolynomial.C (2⁻¹ : E) * MvPolynomial.X 2 ^ 3) * h2inv
  rw [hF3_eq] at hF3_irred ⊢
  exact hasOnlyTrivialRuppert_weierstrass_unscaled _ _ _ _ hF3_irred

/-- Helper: a homogeneous degree-3 polynomial with `pderiv 1 = 0` is a binary cubic in `x, z`. -/
private lemma homog3_no_y_eq {E : Type} [Field E] [CharZero E]
    (C_xz : MvPolynomial (Fin 3) E) (hC_hom : C_xz.IsHomogeneous 3)
    (hC_pdy : MvPolynomial.pderiv 1 C_xz = 0) :
    let x : MvPolynomial (Fin 3) E := MvPolynomial.X 0
    let z : MvPolynomial (Fin 3) E := MvPolynomial.X 2
    C_xz = MvPolynomial.C (C_xz.coeff (mon3 3 0 0)) * x ^ 3 +
      MvPolynomial.C (C_xz.coeff (mon3 2 0 1)) * x ^ 2 * z +
      MvPolynomial.C (C_xz.coeff (mon3 1 0 2)) * x * z ^ 2 +
      MvPolynomial.C (C_xz.coeff (mon3 0 0 3)) * z ^ 3 := by
  intro x z
  have hC_noy : ∀ a b c : ℕ, 1 ≤ b → C_xz.coeff (mon3 a b c) = 0 := by
    intro a b c hb
    have h0 := congrArg (fun P => P.coeff (mon3 a (b - 1) c)) hC_pdy
    rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_pderiv] at h0
    have hmon_eq : mon3 a (b - 1) c + Finsupp.single 1 1 = mon3 a b c := by
      ext i; fin_cases i <;> simp [mon3]; omega
    rw [hmon_eq, mon3_apply_1] at h0
    have hb_ne : ((b - 1 : ℕ) : E) + 1 ≠ 0 := by
      have : ((b - 1 : ℕ) : E) + 1 = (b : E) := by exact_mod_cast (show b - 1 + 1 = b by omega)
      rw [this]; exact Nat.cast_ne_zero.mpr (by omega)
    exact (mul_eq_zero.mp h0).resolve_right hb_ne
  conv_lhs => rw [homog3_ternary_expand hC_hom]
  rw [hC_noy 0 3 0 (by omega), hC_noy 1 2 0 (by omega),
    hC_noy 0 2 1 (by omega), hC_noy 2 1 0 (by omega), hC_noy 1 1 1 (by omega),
    hC_noy 0 1 2 (by omega)]
  simp only [map_zero, zero_mul, zero_add]; ring

/-- Singular cusp case: `F2 = y * z² + d₃ x³ + d₂ x² z + d₁ x z² + d₀ z³` reduces to Weierstrass. -/
private lemma hasOnlyTrivialRuppert_cusp {E : Type} [Field E] [CharZero E]
    (d₃ d₂ d₁ d₀ : E) :
    let x : MvPolynomial (Fin 3) E := MvPolynomial.X 0
    let y : MvPolynomial (Fin 3) E := MvPolynomial.X 1
    let z : MvPolynomial (Fin 3) E := MvPolynomial.X 2
    let F2 := y * z ^ 2 + MvPolynomial.C d₃ * x ^ 3 + MvPolynomial.C d₂ * x ^ 2 * z +
      MvPolynomial.C d₁ * x * z ^ 2 + MvPolynomial.C d₀ * z ^ 3
    F2.IsHomogeneous 3 → Irreducible F2 → HasOnlyTrivialRuppert F2 := by
  intro x y z F2 hF2_hom hF2_irred
  have hd₃ : d₃ ≠ 0 := by
    intro h0
    apply not_dvd_X_of_homog3_irred F2 2 hF2_hom hF2_irred
    refine ⟨y * z + MvPolynomial.C d₂ * x ^ 2 + MvPolynomial.C d₁ * x * z + MvPolynomial.C d₀ * z ^ 2, ?_⟩
    simp only [F2, h0, map_zero, zero_mul, add_zero, z]; ring
  set t : E := -d₂ / (3 * d₃)
  have h3d3 : (3 * d₃ : E) ≠ 0 := mul_ne_zero (by norm_num) hd₃
  let Tshift : Matrix (Fin 3) (Fin 3) E := ![![1, 0, t], ![0, 1, 0], ![0, 0, 1]]
  let Tshift_inv : Matrix (Fin 3) (Fin 3) E := ![![1, 0, -t], ![0, 1, 0], ![0, 0, 1]]
  have hTsh : Tshift * Tshift_inv = 1 := by
    apply mat3_mul_eq_one; intro i j; fin_cases i <;> fin_cases j <;>
      simp [Tshift, Tshift_inv, Fin.sum_univ_three]
  have hTsh' : Tshift_inv * Tshift = 1 := by
    apply mat3_mul_eq_one; intro i j; fin_cases i <;> fin_cases j <;>
      simp [Tshift, Tshift_inv, Fin.sum_univ_three]
  refine hasOnlyTrivialRuppert_of_linSubst Tshift Tshift_inv hTsh hTsh' ?_
  set e₁ : E := 3 * d₃ * t ^ 2 + 2 * d₂ * t + d₁
  set e₀ : E := d₃ * t ^ 3 + d₂ * t ^ 2 + d₁ * t + d₀
  have hF3_eq : linSubst Tshift F2 = y * z ^ 2 + MvPolynomial.C d₃ * x ^ 3 +
      MvPolynomial.C e₁ * x * z ^ 2 + MvPolynomial.C e₀ * z ^ 3 := by
    simp only [F2, x, y, z, linSubst, map_add, map_mul, map_pow, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq, Fin.sum_univ_three, Tshift,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_zero, map_one,
      zero_mul, add_zero, zero_add, one_mul]
    have hcoeff2 : 3 * d₃ * t + d₂ = 0 := by simp only [t]; field_simp [h3d3]; ring
    have hC2 : (3 : MvPolynomial (Fin 3) E) * MvPolynomial.C d₃ * MvPolynomial.C t + MvPolynomial.C d₂ = 0 := by
      rw [← map_ofNat MvPolynomial.C 3, ← map_mul, ← map_mul, ← map_add, hcoeff2, map_zero]
    have hCe1 : (MvPolynomial.C e₁ : MvPolynomial (Fin 3) E) = 3 * MvPolynomial.C d₃ * MvPolynomial.C t ^ 2 +
        2 * MvPolynomial.C d₂ * MvPolynomial.C t + MvPolynomial.C d₁ := by
      simp only [e₁, map_add, map_mul, map_pow, map_ofNat]
    have hCe0 : (MvPolynomial.C e₀ : MvPolynomial (Fin 3) E) = MvPolynomial.C d₃ * MvPolynomial.C t ^ 3 +
        MvPolynomial.C d₂ * MvPolynomial.C t ^ 2 + MvPolynomial.C d₁ * MvPolynomial.C t + MvPolynomial.C d₀ := by
      simp only [e₀, map_add, map_mul, map_pow]
    rw [hCe1, hCe0]
    linear_combination MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 * hC2
  have hF3_irred : Irreducible (linSubst Tshift F2) :=
    irreducible_linSubst Tshift Tshift_inv hTsh hTsh' hF2_irred
  let Tkill : Matrix (Fin 3) (Fin 3) E := ![![1, 0, 0], ![-e₁, 1, -e₀], ![0, 0, 1]]
  let Tkill_inv : Matrix (Fin 3) (Fin 3) E := ![![1, 0, 0], ![e₁, 1, e₀], ![0, 0, 1]]
  have hTk : Tkill * Tkill_inv = 1 := by
    apply mat3_mul_eq_one; intro i j; fin_cases i <;> fin_cases j <;>
      simp [Tkill, Tkill_inv, Fin.sum_univ_three]
  have hTk' : Tkill_inv * Tkill = 1 := by
    apply mat3_mul_eq_one; intro i j; fin_cases i <;> fin_cases j <;>
      simp [Tkill, Tkill_inv, Fin.sum_univ_three]
  refine hasOnlyTrivialRuppert_of_linSubst Tkill Tkill_inv hTk hTk' ?_
  have hF4_irred : Irreducible (linSubst Tkill (linSubst Tshift F2)) :=
    irreducible_linSubst Tkill Tkill_inv hTk hTk' hF3_irred
  have hF4_eq : linSubst Tkill (linSubst Tshift F2) = y * z ^ 2 + MvPolynomial.C d₃ * x ^ 3 := by
    rw [hF3_eq]
    simp only [x, y, z, linSubst, map_add, map_mul, map_pow, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq, Fin.sum_univ_three, Tkill,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_zero, map_one, map_neg,
      zero_mul, add_zero, zero_add, one_mul]
    ring
  let Tswap : Matrix (Fin 3) (Fin 3) E := ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
  have hTsw : Tswap * Tswap = 1 := by
    apply mat3_mul_eq_one; intro i j; fin_cases i <;> fin_cases j <;>
      simp [Tswap, Fin.sum_univ_three]
  refine hasOnlyTrivialRuppert_of_linSubst Tswap Tswap hTsw hTsw ?_
  have hF5_irred : Irreducible (linSubst Tswap (linSubst Tkill (linSubst Tshift F2))) :=
    irreducible_linSubst Tswap Tswap hTsw hTsw hF4_irred
  have hF5_eq : linSubst Tswap (linSubst Tkill (linSubst Tshift F2)) =
      y ^ 2 * z + MvPolynomial.C d₃ * x ^ 3 + MvPolynomial.C 0 * x ^ 2 * z +
        MvPolynomial.C 0 * x * z ^ 2 + MvPolynomial.C 0 * z ^ 3 := by
    rw [hF4_eq]
    simp only [x, y, z, linSubst, map_add, map_mul, map_pow, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq, Fin.sum_univ_three, Tswap,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_zero, map_one,
      zero_mul, add_zero, zero_add, one_mul]
    ring
  rw [hF5_eq] at hF5_irred ⊢
  exact hasOnlyTrivialRuppert_weierstrass_unscaled d₃ 0 0 0 hF5_irred

/-- Singular nodal case: `F2 = x y z + e₃ x³ + e₂ x² z + e₁ x z² + e₀ z³` reduces to `x y z + x³ + z³`. -/
private lemma hasOnlyTrivialRuppert_nodal_unscaled {E : Type} [Field E] [CharZero E] [IsAlgClosed E]
    (e₃ e₂ e₁ e₀ : E) :
    let x : MvPolynomial (Fin 3) E := MvPolynomial.X 0
    let y : MvPolynomial (Fin 3) E := MvPolynomial.X 1
    let z : MvPolynomial (Fin 3) E := MvPolynomial.X 2
    let F2 := x * y * z + MvPolynomial.C e₃ * x ^ 3 + MvPolynomial.C e₂ * x ^ 2 * z +
      MvPolynomial.C e₁ * x * z ^ 2 + MvPolynomial.C e₀ * z ^ 3
    F2.IsHomogeneous 3 → Irreducible F2 → HasOnlyTrivialRuppert F2 := by
  intro x y z F2 hF2_hom hF2_irred
  let Tk : Matrix (Fin 3) (Fin 3) E := ![![1, 0, 0], ![-e₂, 1, -e₁], ![0, 0, 1]]
  let Tkinv : Matrix (Fin 3) (Fin 3) E := ![![1, 0, 0], ![e₂, 1, e₁], ![0, 0, 1]]
  have hTk : Tk * Tkinv = 1 := by
    apply mat3_mul_eq_one; intro i j; fin_cases i <;> fin_cases j <;>
      simp [Tk, Tkinv, Fin.sum_univ_three]
  have hTk' : Tkinv * Tk = 1 := by
    apply mat3_mul_eq_one; intro i j; fin_cases i <;> fin_cases j <;>
      simp [Tk, Tkinv, Fin.sum_univ_three]
  refine hasOnlyTrivialRuppert_of_linSubst Tk Tkinv hTk hTk' ?_
  set F3 := linSubst Tk F2
  have hF3_hom : F3.IsHomogeneous 3 := linSubst_isHomogeneous Tk hF2_hom
  have hF3_irred : Irreducible F3 := irreducible_linSubst Tk Tkinv hTk hTk' hF2_irred
  have hF3_eq : F3 = x * y * z + MvPolynomial.C e₃ * x ^ 3 + MvPolynomial.C e₀ * z ^ 3 := by
    change linSubst Tk F2 = _
    simp only [F2, x, y, z, linSubst, map_add, map_mul, map_pow, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq, Fin.sum_univ_three, Tk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_zero, map_one, map_neg,
      zero_mul, add_zero, zero_add, one_mul]
    ring
  have he₃ : e₃ ≠ 0 := by
    intro h0
    apply not_dvd_X_of_homog3_irred F3 2 hF3_hom hF3_irred
    refine ⟨x * y + MvPolynomial.C e₀ * z ^ 2, ?_⟩
    rw [hF3_eq, h0]; simp only [map_zero, zero_mul, add_zero, z]; ring
  have he₀ : e₀ ≠ 0 := by
    intro h0
    apply not_dvd_X_of_homog3_irred F3 0 hF3_hom hF3_irred
    refine ⟨y * z + MvPolynomial.C e₃ * x ^ 2, ?_⟩
    rw [hF3_eq, h0]; simp only [map_zero, zero_mul, add_zero, x]; ring
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq e₃⁻¹ (by omega : 0 < 3)
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq e₀⁻¹ (by omega : 0 < 3)
  have hα0 : α ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hα; exact inv_ne_zero he₃ hα.symm
  have hβ0 : β ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hβ; exact inv_ne_zero he₀ hβ.symm
  let Tsc : Matrix (Fin 3) (Fin 3) E := ![![α, 0, 0], ![0, (α * β)⁻¹, 0], ![0, 0, β]]
  let Tscinv : Matrix (Fin 3) (Fin 3) E := ![![α⁻¹, 0, 0], ![0, α * β, 0], ![0, 0, β⁻¹]]
  have hTsc : Tsc * Tscinv = 1 := by
    apply mat3_mul_eq_one; intro i j; fin_cases i <;> fin_cases j <;>
      simp [Tsc, Tscinv, Fin.sum_univ_three, hα0, hβ0] <;> field_simp
  have hTsc' : Tscinv * Tsc = 1 := by
    apply mat3_mul_eq_one; intro i j; fin_cases i <;> fin_cases j <;>
      simp [Tsc, Tscinv, Fin.sum_univ_three, hα0, hβ0] <;> field_simp
  refine hasOnlyTrivialRuppert_of_linSubst Tsc Tscinv hTsc hTsc' ?_
  have hF4_eq : linSubst Tsc F3 = x * y * z + x ^ 3 + z ^ 3 := by
    rw [hF3_eq]
    simp only [x, y, z, linSubst, map_add, map_mul, map_pow, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq, Fin.sum_univ_three, Tsc,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_zero, zero_mul, add_zero, zero_add]
    have h1 : MvPolynomial.C α * MvPolynomial.C (α * β)⁻¹ * MvPolynomial.C β = (1 : MvPolynomial (Fin 3) E) := by
      rw [← map_mul, ← map_mul]
      have : α * (α * β)⁻¹ * β = 1 := by field_simp [hα0, hβ0]
      rw [this, map_one]
    have h2 : MvPolynomial.C e₃ * MvPolynomial.C α ^ 3 = (1 : MvPolynomial (Fin 3) E) := by
      rw [← map_pow, ← map_mul, hα, mul_inv_cancel₀ he₃, map_one]
    have h3 : MvPolynomial.C e₀ * MvPolynomial.C β ^ 3 = (1 : MvPolynomial (Fin 3) E) := by
      rw [← map_pow, ← map_mul, hβ, mul_inv_cancel₀ he₀, map_one]
    linear_combination MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * h1 +
      MvPolynomial.X 0 ^ 3 * h2 + MvPolynomial.X 2 ^ 3 * h3
  rw [hF4_eq]
  exact hasOnlyTrivialRuppert_nodal

/-- Singular case at `(0, 1, 0)`: `F1 = y * Q₂(x, z) + C₃(x, z)` reduces to cusp or nodal normal form. -/
private lemma hasOnlyTrivialRuppert_singular {E : Type} [Field E] [CharZero E] [IsAlgClosed E]
    (F1 : MvPolynomial (Fin 3) E) (hF1_hom : F1.IsHomogeneous 3) (hF1_irred : Irreducible F1)
    (h030 : F1.coeff (mon3 0 3 0) = 0)
    (h120 : F1.coeff (mon3 1 2 0) = 0)
    (h021 : F1.coeff (mon3 0 2 1) = 0) :
    HasOnlyTrivialRuppert F1 := by
  let x : MvPolynomial (Fin 3) E := MvPolynomial.X 0
  let y : MvPolynomial (Fin 3) E := MvPolynomial.X 1
  let z : MvPolynomial (Fin 3) E := MvPolynomial.X 2
  set b₀ := F1.coeff (mon3 2 1 0)
  set b₁ := F1.coeff (mon3 1 1 1)
  set b₂ := F1.coeff (mon3 0 1 2)
  set c₃ := F1.coeff (mon3 3 0 0)
  set c₂ := F1.coeff (mon3 2 0 1)
  set c₁ := F1.coeff (mon3 1 0 2)
  set c₀ := F1.coeff (mon3 0 0 3)
  have hF1_sing : F1 = y * (MvPolynomial.C b₀ * x ^ 2 + MvPolynomial.C b₁ * x * z + MvPolynomial.C b₂ * z ^ 2) +
      (MvPolynomial.C c₃ * x ^ 3 + MvPolynomial.C c₂ * x ^ 2 * z +
       MvPolynomial.C c₁ * x * z ^ 2 + MvPolynomial.C c₀ * z ^ 3) := by
    rw [homog3_ternary_expand hF1_hom, h030, h120, h021]
    simp only [map_zero, zero_mul, zero_add]; ring
  have hQ2_ne : ¬ (b₀ = 0 ∧ b₁ = 0 ∧ b₂ = 0) := by
    rintro ⟨hb0, hb1, hb2⟩
    rw [hF1_sing, hb0, hb1, hb2] at hF1_irred
    simp only [map_zero, zero_mul, add_zero, mul_zero, zero_add] at hF1_irred
    exact not_irreducible_binary_cubic c₃ c₂ c₁ c₀ hF1_irred
  have hQ2_fact :
      (∃ (sc a₀ a₁ : E), sc ≠ 0 ∧ (a₀ ≠ 0 ∨ a₁ ≠ 0) ∧
        MvPolynomial.C b₀ * x ^ 2 + MvPolynomial.C b₁ * x * z + MvPolynomial.C b₂ * z ^ 2 =
        MvPolynomial.C sc * (MvPolynomial.C a₀ * x + MvPolynomial.C a₁ * z) ^ 2) ∨
      (∃ (a₀ a₁ d₀ d₁ : E), a₀ * d₁ - a₁ * d₀ ≠ 0 ∧
        MvPolynomial.C b₀ * x ^ 2 + MvPolynomial.C b₁ * x * z + MvPolynomial.C b₂ * z ^ 2 =
        (MvPolynomial.C a₀ * x + MvPolynomial.C a₁ * z) *
        (MvPolynomial.C d₀ * x + MvPolynomial.C d₁ * z)) := by
    by_cases hb0 : b₀ = 0
    · by_cases hb1 : b₁ = 0
      · have hb2 : b₂ ≠ 0 := fun h => hQ2_ne ⟨hb0, hb1, h⟩
        left; refine ⟨b₂, 0, 1, hb2, Or.inr one_ne_zero, ?_⟩
        simp [hb0, hb1]
      · right; refine ⟨0, 1, b₁, b₂, by simp [hb1], ?_⟩
        simp only [hb0, map_zero, map_one, zero_mul, zero_add, one_mul]; ring
    · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (b₁ ^ 2 - 4 * b₀ * b₂) (by omega : 0 < 2)
      by_cases hs0 : s = 0
      · left
        refine ⟨b₀, 1, b₁ / (2 * b₀), hb0, Or.inl one_ne_zero, ?_⟩
        rw [hs0, zero_pow (by omega)] at hs
        have h2b0 : (2 * b₀ : E) ≠ 0 := mul_ne_zero two_ne_zero hb0
        have heq1 : b₀ * (b₁ / (2 * b₀)) ^ 2 = b₂ := by
          field_simp [h2b0]; linear_combination -hs
        have heq2 : 2 * b₀ * (b₁ / (2 * b₀)) = b₁ := by field_simp [h2b0]
        have hC1 : (MvPolynomial.C b₀ : MvPolynomial (Fin 3) E) * MvPolynomial.C (b₁ / (2 * b₀)) ^ 2 = MvPolynomial.C b₂ := by
          rw [← map_pow, ← map_mul, heq1]
        have hC2 : (2 : MvPolynomial (Fin 3) E) * MvPolynomial.C b₀ * MvPolynomial.C (b₁ / (2 * b₀)) = MvPolynomial.C b₁ := by
          rw [← map_ofNat MvPolynomial.C 2, ← map_mul, ← map_mul, heq2]
        simp only [map_one, one_mul]
        linear_combination -z ^ 2 * hC1 - x * z * hC2
      · right
        refine ⟨b₀, (b₁ + s) / 2, 1, (b₁ - s) / (2 * b₀), ?_, ?_⟩
        · have h2b0 : (2 * b₀ : E) ≠ 0 := mul_ne_zero two_ne_zero hb0
          have hdet : b₀ * ((b₁ - s) / (2 * b₀)) - (b₁ + s) / 2 * 1 = -s := by
            field_simp [h2b0]; ring
          rw [hdet]; exact neg_ne_zero.mpr hs0
        · have h2b0 : (2 * b₀ : E) ≠ 0 := mul_ne_zero two_ne_zero hb0
          have heq1 : b₀ * ((b₁ - s) / (2 * b₀)) + (b₁ + s) / 2 = b₁ := by
            field_simp [h2b0]; ring
          have heq2 : ((b₁ + s) / 2) * ((b₁ - s) / (2 * b₀)) = b₂ := by
            field_simp [h2b0]; linear_combination -hs
          have hC1 : (MvPolynomial.C b₀ : MvPolynomial (Fin 3) E) * MvPolynomial.C ((b₁ - s) / (2 * b₀)) +
              MvPolynomial.C ((b₁ + s) / 2) = MvPolynomial.C b₁ := by
            rw [← map_mul, ← map_add, heq1]
          have hC2 : (MvPolynomial.C ((b₁ + s) / 2) : MvPolynomial (Fin 3) E) * MvPolynomial.C ((b₁ - s) / (2 * b₀)) =
              MvPolynomial.C b₂ := by
            rw [← map_mul, heq2]
          simp only [map_one, one_mul]
          linear_combination -x * z * hC1 - z ^ 2 * hC2
  have hC3_hom : (MvPolynomial.C c₃ * x ^ 3 + MvPolynomial.C c₂ * x ^ 2 * z +
      MvPolynomial.C c₁ * x * z ^ 2 + MvPolynomial.C c₀ * z ^ 3).IsHomogeneous 3 := by
    have hx : x.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X E 0
    have hz : z.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X E 2
    have t3 : (MvPolynomial.C c₃ * x ^ 3).IsHomogeneous 3 := by
      simpa using (MvPolynomial.isHomogeneous_C (Fin 3) c₃).mul (hx.pow 3)
    have t2 : (MvPolynomial.C c₂ * x ^ 2 * z).IsHomogeneous 3 := by
      simpa [mul_assoc] using (MvPolynomial.isHomogeneous_C (Fin 3) c₂).mul ((hx.pow 2).mul hz)
    have t1 : (MvPolynomial.C c₁ * x * z ^ 2).IsHomogeneous 3 := by
      simpa [mul_assoc] using (MvPolynomial.isHomogeneous_C (Fin 3) c₁).mul (hx.mul (hz.pow 2))
    have t0 : (MvPolynomial.C c₀ * z ^ 3).IsHomogeneous 3 := by
      simpa using (MvPolynomial.isHomogeneous_C (Fin 3) c₀).mul (hz.pow 3)
    exact ((t3.add t2).add t1).add t0
  rcases hQ2_fact with ⟨sc, a₀, a₁, hsc, ha_ne, hQ2_eq⟩ | ⟨a₀, a₁, d₀, d₁, hdet, hQ2_eq⟩
  · have hex_Tb : ∃ T Tinv : Matrix (Fin 3) (Fin 3) E,
        T * Tinv = 1 ∧ Tinv * T = 1 ∧
        linSubst T y = MvPolynomial.C sc⁻¹ * y ∧
        linSubst T (MvPolynomial.C a₀ * x + MvPolynomial.C a₁ * z) = z ∧
        T 0 1 = 0 ∧ T 2 1 = 0 := by
      by_cases ha1 : a₁ ≠ 0
      · let T : Matrix (Fin 3) (Fin 3) E :=
          ![![1, 0, 0], ![0, sc⁻¹, 0], ![-a₀ * a₁⁻¹, 0, a₁⁻¹]]
        let Tinv : Matrix (Fin 3) (Fin 3) E :=
          ![![1, 0, 0], ![0, sc, 0], ![a₀, 0, a₁]]
        refine ⟨T, Tinv, ?_, ?_, ?_, ?_, by simp [T], by simp [T]⟩
        · apply mat3_mul_eq_one; intro i j; fin_cases i <;> fin_cases j <;>
            simp [T, Tinv, Fin.sum_univ_three, ha1, hsc] <;> (try field_simp) <;> ring
        · apply mat3_mul_eq_one; intro i j; fin_cases i <;> fin_cases j <;>
            simp [T, Tinv, Fin.sum_univ_three, ha1, hsc] <;> (try field_simp) <;> ring
        · simp [y, linSubst, Fin.sum_univ_three, T]
        · simp only [x, z, linSubst, map_add, map_mul, map_neg, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
            MvPolynomial.algebraMap_eq, Fin.sum_univ_three, T, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, map_zero, map_one, zero_mul, add_zero, zero_add, one_mul]
          have h2 : MvPolynomial.C a₁ * MvPolynomial.C a₁⁻¹ = (1 : MvPolynomial (Fin 3) E) := by
            rw [← map_mul, mul_inv_cancel₀ ha1, map_one]
          linear_combination (MvPolynomial.X 2 - MvPolynomial.C a₀ * MvPolynomial.X 0) * h2
      · push Not at ha1
        have ha0 : a₀ ≠ 0 := ha_ne.resolve_right (not_not.mpr ha1)
        let T : Matrix (Fin 3) (Fin 3) E := ![![0, 0, a₀⁻¹], ![0, sc⁻¹, 0], ![1, 0, 0]]
        let Tinv : Matrix (Fin 3) (Fin 3) E := ![![0, 0, 1], ![0, sc, 0], ![a₀, 0, 0]]
        refine ⟨T, Tinv, ?_, ?_, ?_, ?_, by simp [T], by simp [T]⟩
        · apply mat3_mul_eq_one; intro i j; fin_cases i <;> fin_cases j <;>
            simp [T, Tinv, Fin.sum_univ_three, ha0, hsc]
        · apply mat3_mul_eq_one; intro i j; fin_cases i <;> fin_cases j <;>
            simp [T, Tinv, Fin.sum_univ_three, ha0, hsc]
        · simp [y, linSubst, Fin.sum_univ_three, T]
        · simp only [x, z, ha1, linSubst, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
            MvPolynomial.algebraMap_eq, Fin.sum_univ_three, T, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, map_zero, zero_mul, add_zero, zero_add]
          have h1 : MvPolynomial.C a₀ * MvPolynomial.C a₀⁻¹ = (1 : MvPolynomial (Fin 3) E) := by
            rw [← map_mul, mul_inv_cancel₀ ha0, map_one]
          linear_combination MvPolynomial.X 2 * h1
    rcases hex_Tb with ⟨Tb, Tbinv, hTb, hTb', hTby, hTblin, hTb01, hTb21⟩
    refine hasOnlyTrivialRuppert_of_linSubst Tb Tbinv hTb hTb' ?_
    set F2 := linSubst Tb F1
    have hF2_hom : F2.IsHomogeneous 3 := linSubst_isHomogeneous Tb hF1_hom
    have hF2_irred : Irreducible F2 := irreducible_linSubst Tb Tbinv hTb hTb' hF1_irred
    have h1 : linSubst Tb (y * (MvPolynomial.C b₀ * x ^ 2 + MvPolynomial.C b₁ * x * z + MvPolynomial.C b₂ * z ^ 2)) =
        y * z ^ 2 := by
      rw [hQ2_eq, map_mul, map_mul, map_pow, hTby, hTblin, linSubst, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq]
      have hscinv : MvPolynomial.C sc⁻¹ * MvPolynomial.C sc = (1 : MvPolynomial (Fin 3) E) := by
        rw [← map_mul, inv_mul_cancel₀ hsc, map_one]
      linear_combination y * z ^ 2 * hscinv
    set C_xz := linSubst Tb (MvPolynomial.C c₃ * x ^ 3 + MvPolynomial.C c₂ * x ^ 2 * z +
      MvPolynomial.C c₁ * x * z ^ 2 + MvPolynomial.C c₀ * z ^ 3)
    have hC_pdy : MvPolynomial.pderiv 1 C_xz = 0 := by
      rw [pderiv_linSubst, Fin.sum_univ_three, hTb01, hTb21]
      have h0 : MvPolynomial.pderiv 1 (MvPolynomial.C c₃ * x ^ 3 + MvPolynomial.C c₂ * x ^ 2 * z +
          MvPolynomial.C c₁ * x * z ^ 2 + MvPolynomial.C c₀ * z ^ 3) = 0 := by
        simp [x, z, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]
      rw [h0]; simp
    have hF2_eq : F2 = y * z ^ 2 +
        MvPolynomial.C (C_xz.coeff (mon3 3 0 0)) * x ^ 3 +
        MvPolynomial.C (C_xz.coeff (mon3 2 0 1)) * x ^ 2 * z +
        MvPolynomial.C (C_xz.coeff (mon3 1 0 2)) * x * z ^ 2 +
        MvPolynomial.C (C_xz.coeff (mon3 0 0 3)) * z ^ 3 := by
      change linSubst Tb F1 = _
      rw [hF1_sing, map_add, h1]
      have hC := homog3_no_y_eq C_xz (linSubst_isHomogeneous Tb hC3_hom) hC_pdy
      change y * z ^ 2 + C_xz = _
      conv_lhs => rw [hC]
      simp only [x, y, z]; ring
    rw [hF2_eq] at hF2_hom hF2_irred ⊢
    exact hasOnlyTrivialRuppert_cusp _ _ _ _ hF2_hom hF2_irred
  · set Δ : E := a₀ * d₁ - a₁ * d₀
    let Td : Matrix (Fin 3) (Fin 3) E :=
      ![![d₁ * Δ⁻¹, 0, -a₁ * Δ⁻¹], ![0, 1, 0], ![-d₀ * Δ⁻¹, 0, a₀ * Δ⁻¹]]
    let Tdinv : Matrix (Fin 3) (Fin 3) E :=
      ![![a₀, 0, a₁], ![0, 1, 0], ![d₀, 0, d₁]]
    have hTd : Td * Tdinv = 1 := by
      apply mat3_mul_eq_one; intro i j; fin_cases i <;> fin_cases j <;>
        simp only [Td, Tdinv, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Fin.mk_one, Fin.reduceFinMk, zero_mul, mul_zero, add_zero, zero_add,
          one_mul, mul_one, ↓reduceIte, Fin.reduceEq]
      all_goals
        first
        | rfl
        | ring1
        | exact Eq.trans (by simp only [Δ]; ring) (mul_inv_cancel₀ hdet)
    have hTd' : Tdinv * Td = 1 := by
      apply mat3_mul_eq_one; intro i j; fin_cases i <;> fin_cases j <;>
        simp only [Td, Tdinv, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Fin.mk_one, Fin.reduceFinMk, zero_mul, mul_zero, add_zero, zero_add,
          one_mul, mul_one, ↓reduceIte, Fin.reduceEq]
      all_goals
        first
        | rfl
        | ring1
        | exact Eq.trans (by simp only [Δ]; ring) (mul_inv_cancel₀ hdet)
    refine hasOnlyTrivialRuppert_of_linSubst Td Tdinv hTd hTd' ?_
    set F2 := linSubst Td F1
    have hF2_hom : F2.IsHomogeneous 3 := linSubst_isHomogeneous Td hF1_hom
    have hF2_irred : Irreducible F2 := irreducible_linSubst Td Tdinv hTd hTd' hF1_irred
    have hTd_lin1 : linSubst Td (MvPolynomial.C a₀ * x + MvPolynomial.C a₁ * z) = x := by
      simp only [x, z, linSubst, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        MvPolynomial.algebraMap_eq, Fin.sum_univ_three, Td, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, map_zero, zero_mul, add_zero]
      have h1 : (MvPolynomial.C a₀ : MvPolynomial (Fin 3) E) * (MvPolynomial.C d₁ * MvPolynomial.C Δ⁻¹) +
          MvPolynomial.C a₁ * (MvPolynomial.C (-d₀) * MvPolynomial.C Δ⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add]
        have hΔ : Δ ≠ 0 := hdet
        have : a₀ * (d₁ * Δ⁻¹) + a₁ * (-d₀ * Δ⁻¹) = 1 := by
          calc a₀ * (d₁ * Δ⁻¹) + a₁ * (-d₀ * Δ⁻¹) = (a₀ * d₁ - a₁ * d₀) * Δ⁻¹ := by ring
            _ = Δ * Δ⁻¹ := rfl
            _ = 1 := mul_inv_cancel₀ hΔ
        rw [this, map_one]
      have h2 : (MvPolynomial.C a₀ : MvPolynomial (Fin 3) E) * (MvPolynomial.C (-a₁) * MvPolynomial.C Δ⁻¹) +
          MvPolynomial.C a₁ * (MvPolynomial.C a₀ * MvPolynomial.C Δ⁻¹) = 0 := by
        rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add]
        have : a₀ * (-a₁ * Δ⁻¹) + a₁ * (a₀ * Δ⁻¹) = 0 := by ring
        rw [this, map_zero]
      linear_combination (MvPolynomial.X 0 : MvPolynomial (Fin 3) E) * h1 +
        (MvPolynomial.X 2 : MvPolynomial (Fin 3) E) * h2
    have hTd_lin2 : linSubst Td (MvPolynomial.C d₀ * x + MvPolynomial.C d₁ * z) = z := by
      simp only [x, z, linSubst, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        MvPolynomial.algebraMap_eq, Fin.sum_univ_three, Td, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, map_zero, zero_mul, add_zero]
      have h1 : (MvPolynomial.C d₀ : MvPolynomial (Fin 3) E) * (MvPolynomial.C d₁ * MvPolynomial.C Δ⁻¹) +
          MvPolynomial.C d₁ * (MvPolynomial.C (-d₀) * MvPolynomial.C Δ⁻¹) = 0 := by
        rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add]
        have : d₀ * (d₁ * Δ⁻¹) + d₁ * (-d₀ * Δ⁻¹) = 0 := by ring
        rw [this, map_zero]
      have h2 : (MvPolynomial.C d₀ : MvPolynomial (Fin 3) E) * (MvPolynomial.C (-a₁) * MvPolynomial.C Δ⁻¹) +
          MvPolynomial.C d₁ * (MvPolynomial.C a₀ * MvPolynomial.C Δ⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add]
        have hΔ : Δ ≠ 0 := hdet
        have : d₀ * (-a₁ * Δ⁻¹) + d₁ * (a₀ * Δ⁻¹) = 1 := by
          calc d₀ * (-a₁ * Δ⁻¹) + d₁ * (a₀ * Δ⁻¹) = (a₀ * d₁ - a₁ * d₀) * Δ⁻¹ := by ring
            _ = Δ * Δ⁻¹ := rfl
            _ = 1 := mul_inv_cancel₀ hΔ
        rw [this, map_one]
      linear_combination (MvPolynomial.X 0 : MvPolynomial (Fin 3) E) * h1 +
        (MvPolynomial.X 2 : MvPolynomial (Fin 3) E) * h2
    have hTdy : linSubst Td y = y := by simp [y, linSubst, Fin.sum_univ_three, Td]
    have h1 : linSubst Td (y * (MvPolynomial.C b₀ * x ^ 2 + MvPolynomial.C b₁ * x * z + MvPolynomial.C b₂ * z ^ 2)) =
        x * y * z := by
      rw [hQ2_eq, map_mul, map_mul, hTdy, hTd_lin1, hTd_lin2]; ring
    set C_xz := linSubst Td (MvPolynomial.C c₃ * x ^ 3 + MvPolynomial.C c₂ * x ^ 2 * z +
      MvPolynomial.C c₁ * x * z ^ 2 + MvPolynomial.C c₀ * z ^ 3)
    have hC_pdy : MvPolynomial.pderiv 1 C_xz = 0 := by
      rw [pderiv_linSubst, Fin.sum_univ_three]
      have h01 : Td 0 1 = 0 := by simp [Td]
      have h21 : Td 2 1 = 0 := by simp [Td]
      have h0 : MvPolynomial.pderiv 1 (MvPolynomial.C c₃ * x ^ 3 + MvPolynomial.C c₂ * x ^ 2 * z +
          MvPolynomial.C c₁ * x * z ^ 2 + MvPolynomial.C c₀ * z ^ 3) = 0 := by
        simp [x, z, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]
      rw [h01, h21, h0]; simp
    have hF2_eq : F2 = x * y * z +
        MvPolynomial.C (C_xz.coeff (mon3 3 0 0)) * x ^ 3 +
        MvPolynomial.C (C_xz.coeff (mon3 2 0 1)) * x ^ 2 * z +
        MvPolynomial.C (C_xz.coeff (mon3 1 0 2)) * x * z ^ 2 +
        MvPolynomial.C (C_xz.coeff (mon3 0 0 3)) * z ^ 3 := by
      change linSubst Td F1 = _
      rw [hF1_sing, map_add, h1]
      have hC := homog3_no_y_eq C_xz (linSubst_isHomogeneous Td hC3_hom) hC_pdy
      change x * y * z + C_xz = _
      conv_lhs => rw [hC]
      simp only [x, y, z]; ring
    rw [hF2_eq] at hF2_hom hF2_irred ⊢
    exact hasOnlyTrivialRuppert_nodal_unscaled _ _ _ _ hF2_hom hF2_irred

/-- Forward direction of `ternary_cubic_ruppert_iff`: every irreducible homogeneous ternary cubic
over an algebraically closed char-0 field has only the trivial degree-2 Ruppert solution. -/
private lemma hasOnlyTrivialRuppert_of_irreducible {E : Type} [Field E] [CharZero E] [IsAlgClosed E]
    (F : MvPolynomial (Fin 3) E) (hF_hom : F.IsHomogeneous 3) (hF_irred : Irreducible F) :
    HasOnlyTrivialRuppert F := by
  obtain ⟨p, hp_ne, hpF, hpH⟩ := exists_common_zero_hessian F hF_hom
  have hex_T1 : ∃ T Tinv : Matrix (Fin 3) (Fin 3) E,
      T * Tinv = 1 ∧ Tinv * T = 1 ∧ T.mulVec ![0, 1, 0] = p := by
    by_cases hp1 : p 1 ≠ 0
    · let T : Matrix (Fin 3) (Fin 3) E := ![![1, p 0, 0], ![0, p 1, 0], ![0, p 2, 1]]
      let Tinv : Matrix (Fin 3) (Fin 3) E :=
        ![![1, -p 0 * (p 1)⁻¹, 0], ![0, (p 1)⁻¹, 0], ![0, -p 2 * (p 1)⁻¹, 1]]
      refine ⟨T, Tinv, ?_, ?_, ?_⟩
      · apply mat3_mul_eq_one; intro i j; fin_cases i <;> fin_cases j <;>
          simp [T, Tinv, Fin.sum_univ_three, hp1] <;> field_simp <;> ring
      · apply mat3_mul_eq_one; intro i j; fin_cases i <;> fin_cases j <;>
          simp [T, Tinv, Fin.sum_univ_three, hp1] <;> field_simp <;> ring
      · ext i; fin_cases i <;> simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · push Not at hp1
      by_cases hp0 : p 0 ≠ 0
      · let T : Matrix (Fin 3) (Fin 3) E := ![![0, p 0, 0], ![1, 0, 0], ![0, p 2, 1]]
        let Tinv : Matrix (Fin 3) (Fin 3) E :=
          ![![0, 1, 0], ![(p 0)⁻¹, 0, 0], ![-p 2 * (p 0)⁻¹, 0, 1]]
        refine ⟨T, Tinv, ?_, ?_, ?_⟩
        · apply mat3_mul_eq_one; intro i j; fin_cases i <;> fin_cases j <;>
            simp [T, Tinv, Fin.sum_univ_three, hp0] <;> field_simp <;> ring
        · apply mat3_mul_eq_one; intro i j; fin_cases i <;> fin_cases j <;>
            simp [T, Tinv, Fin.sum_univ_three, hp0] <;> field_simp <;> ring
        · ext i; fin_cases i <;> simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hp1]
      · push Not at hp0
        have hp2 : p 2 ≠ 0 := by
          intro h2; apply hp_ne; ext i; fin_cases i <;> assumption
        let T : Matrix (Fin 3) (Fin 3) E := ![![1, 0, 0], ![0, 0, 1], ![0, p 2, 0]]
        let Tinv : Matrix (Fin 3) (Fin 3) E := ![![1, 0, 0], ![0, 0, (p 2)⁻¹], ![0, 1, 0]]
        refine ⟨T, Tinv, ?_, ?_, ?_⟩
        · apply mat3_mul_eq_one; intro i j; fin_cases i <;> fin_cases j <;>
            simp [T, Tinv, Fin.sum_univ_three, hp2]
        · apply mat3_mul_eq_one; intro i j; fin_cases i <;> fin_cases j <;>
            simp [T, Tinv, Fin.sum_univ_three, hp2]
        · ext i; fin_cases i <;> simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hp0, hp1]
  rcases hex_T1 with ⟨T1, T1inv, hT1, hT1', hT1p⟩
  refine hasOnlyTrivialRuppert_of_linSubst T1 T1inv hT1 hT1' ?_
  set F1 := linSubst T1 F
  have hF1_hom : F1.IsHomogeneous 3 := linSubst_isHomogeneous T1 hF_hom
  have hF1_irred : Irreducible F1 := irreducible_linSubst T1 T1inv hT1 hT1' hF_irred
  have hF1_p : MvPolynomial.eval ![0, 1, 0] F1 = 0 := by rw [eval_linSubst, hT1p, hpF]
  have hH1_p : MvPolynomial.eval ![0, 1, 0] (hessian3 F1) = 0 := by
    rw [eval_hessian3_linSubst, hT1p, hpH, mul_zero]
  have h030 : F1.coeff (mon3 0 3 0) = 0 := by
    have := hF1_p; rw [homog3_ternary_expand hF1_hom] at this
    simpa [MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_pow,
      MvPolynomial.eval_C, MvPolynomial.eval_X] using this
  by_cases hsmooth : F1.coeff (mon3 1 2 0) ≠ 0 ∨ F1.coeff (mon3 0 2 1) ≠ 0
  · exact hasOnlyTrivialRuppert_smooth F1 hF1_hom hF1_irred hF1_p hH1_p h030 hsmooth
  · push Not at hsmooth
    exact hasOnlyTrivialRuppert_singular F1 hF1_hom hF1_irred h030 hsmooth.1 hsmooth.2

/-- Backward direction of `ternary_cubic_ruppert_iff`: every reducible nonzero homogeneous ternary
cubic admits a nonzero degree-2 Ruppert closed 1-form. -/
private lemma not_hasOnlyTrivialRuppert_of_reducible {E : Type} [Field E] [CharZero E]
    (F : MvPolynomial (Fin 3) E) (hF_hom : F.IsHomogeneous 3) (hF0 : F ≠ 0)
    (hred : ¬ Irreducible F) :
    ¬ HasOnlyTrivialRuppert F := by
  have hF_notUnit : ¬ IsUnit F := by
    rw [isUnit_iff_totalDegree_zero hF0, hF_hom.totalDegree hF0]; omega
  -- Extract a factorization `F = A * B` with `A` deg 1, `B` deg 2.
  have hex_fact : ∃ A B : MvPolynomial (Fin 3) E,
      F = A * B ∧ A.IsHomogeneous 1 ∧ B.IsHomogeneous 2 ∧ A ≠ 0 ∧ B ≠ 0 := by
    by_contra hnone
    apply hred
    refine ⟨hF_notUnit, fun U V hUV => ?_⟩
    have hU0 : U ≠ 0 := fun h0 => hF0 (by rw [hUV, h0, zero_mul])
    have hV0 : V ≠ 0 := fun h0 => hF0 (by rw [hUV, h0, mul_zero])
    obtain ⟨hU_hom, hV_hom, hdeg⟩ := isHomogeneous_factors_of_mul (hUV ▸ hF_hom) hU0 hV0
    by_cases hdU : U.totalDegree = 0
    · exact Or.inl ((isUnit_iff_totalDegree_zero hU0).mpr hdU)
    · by_cases hdV : V.totalDegree = 0
      · exact Or.inr ((isUnit_iff_totalDegree_zero hV0).mpr hdV)
      · exfalso
        have hcases : (U.totalDegree = 1 ∧ V.totalDegree = 2) ∨ (U.totalDegree = 2 ∧ V.totalDegree = 1) := by omega
        rcases hcases with ⟨h1, h2⟩ | ⟨h2, h1⟩
        · exact hnone ⟨U, V, hUV, h1 ▸ hU_hom, h2 ▸ hV_hom, hU0, hV0⟩
        · exact hnone ⟨V, U, by rw [hUV, mul_comm], h1 ▸ hV_hom, h2 ▸ hU_hom, hV0, hU0⟩
  rcases hex_fact with ⟨A, B, hAB, hA_hom, hB_hom, hA0, hB0⟩
  -- Helper for coprime case `F = L * Q` with `L` deg 1, `Q` deg 2, `¬ (L ∣ Q)`.
  have hcoprime : ∀ (L Q : MvPolynomial (Fin 3) E),
      F = L * Q → L.IsHomogeneous 1 → Q.IsHomogeneous 2 → L ≠ 0 → Q ≠ 0 → ¬ (L ∣ Q) →
      ¬ HasOnlyTrivialRuppert F := by
    intro L Q hLQ hL_hom hQ_hom hL0 hQ0 hndvd htriv
    let G : Fin 3 → MvPolynomial (Fin 3) E :=
      fun i => 2 * Q * MvPolynomial.pderiv i L - L * MvPolynomial.pderiv i Q
    have hG_hom : ∀ i, (G i).IsHomogeneous 2 := by
      intro i
      have hpdL : (MvPolynomial.pderiv i L).IsHomogeneous 0 := MvPolynomial.IsHomogeneous.pderiv hL_hom
      have hpdQ : (MvPolynomial.pderiv i Q).IsHomogeneous 1 := MvPolynomial.IsHomogeneous.pderiv hQ_hom
      have h2Q : (2 * Q).IsHomogeneous 2 := by
        rw [← map_ofNat MvPolynomial.C 2]; simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (2 : E)).mul hQ_hom
      have ht1 : (2 * Q * MvPolynomial.pderiv i L).IsHomogeneous 2 := by simpa using h2Q.mul hpdL
      have ht2 : (L * MvPolynomial.pderiv i Q).IsHomogeneous 2 := by simpa using hL_hom.mul hpdQ
      exact ht1.sub ht2
    have hG_euler : ∑ i : Fin 3, MvPolynomial.X i * G i = 0 := by
      have h1 : (∑ i : Fin 3, MvPolynomial.X i * G i) =
          2 * Q * (∑ i : Fin 3, MvPolynomial.X i * MvPolynomial.pderiv i L) -
          L * (∑ i : Fin 3, MvPolynomial.X i * MvPolynomial.pderiv i Q) := by
        simp only [G, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, hL_hom.sum_X_mul_pderiv, hQ_hom.sum_X_mul_pderiv]
      simp; ring
    have hG_closed : ∀ i j : Fin 3,
        F * (MvPolynomial.pderiv j (G i) - MvPolynomial.pderiv i (G j)) =
        G i * MvPolynomial.pderiv j F - G j * MvPolynomial.pderiv i F := by
      intro i j
      have hpd2L : ∀ a b : Fin 3, MvPolynomial.pderiv a (MvPolynomial.pderiv b L) = 0 := by
        intro a b
        have h0 : (MvPolynomial.pderiv b L).IsHomogeneous 0 := MvPolynomial.IsHomogeneous.pderiv hL_hom
        have hC : MvPolynomial.pderiv b L = MvPolynomial.C (MvPolynomial.constantCoeff (MvPolynomial.pderiv b L)) := by
          apply MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
          by_cases hz : MvPolynomial.pderiv b L = 0
          · simp [hz]
          · exact h0.totalDegree hz
        rw [hC, MvPolynomial.pderiv_C]
      have hpd2 : ∀ a : Fin 3, MvPolynomial.pderiv a (2 : MvPolynomial (Fin 3) E) = 0 := by
        intro a; rw [← map_ofNat MvPolynomial.C 2, MvPolynomial.pderiv_C]
      have hpdG : ∀ a b : Fin 3, MvPolynomial.pderiv b (G a) =
          2 * MvPolynomial.pderiv b Q * MvPolynomial.pderiv a L -
          MvPolynomial.pderiv b L * MvPolynomial.pderiv a Q -
          L * MvPolynomial.pderiv b (MvPolynomial.pderiv a Q) := by
        intro a b
        simp only [G, map_sub, MvPolynomial.pderiv_mul, hpd2, hpd2L]
        ring
      rw [hpdG i j, hpdG j i, MvPolynomial.pderiv_comm j i Q, hLQ, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_mul]
      simp only [G]; ring
    have hG0 := htriv G hG_hom hG_euler hG_closed
    -- Some `pderiv k L` is a nonzero constant `C c`, so `G k = 0` gives `L ∣ Q`.
    have hex_k : ∃ k : Fin 3, MvPolynomial.pderiv k L ≠ 0 := by
      by_contra hall; push Not at hall
      have hsum := hL_hom.sum_X_mul_pderiv
      simp [hall] at hsum
      exact hL0 hsum.symm
    rcases hex_k with ⟨k, hk⟩
    have hpdL_hom : (MvPolynomial.pderiv k L).IsHomogeneous 0 := MvPolynomial.IsHomogeneous.pderiv hL_hom
    have hpdL_C : MvPolynomial.pderiv k L = MvPolynomial.C (MvPolynomial.constantCoeff (MvPolynomial.pderiv k L)) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (hpdL_hom.totalDegree hk)
    set c := MvPolynomial.constantCoeff (MvPolynomial.pderiv k L)
    have hc : c ≠ 0 := fun h0 => hk (by rw [hpdL_C, h0, map_zero])
    have hGk := hG0 k
    simp only [G, hpdL_C] at hGk
    have h2c : (2 * c : E) ≠ 0 := mul_ne_zero two_ne_zero hc
    apply hndvd
    refine ⟨MvPolynomial.C (2 * c)⁻¹ * MvPolynomial.pderiv k Q, ?_⟩
    have hmul : MvPolynomial.C (2 * c) * Q = L * MvPolynomial.pderiv k Q := by
      rw [map_mul, map_ofNat]
      linear_combination hGk
    have hQeq := congrArg (MvPolynomial.C (2 * c)⁻¹ * ·) hmul
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ h2c, map_one, one_mul] at hQeq
    conv_lhs => rw [hQeq]
    ring
  by_cases hAB_dvd : A ∣ B
  · rcases hAB_dvd with ⟨D, hD⟩
    have hD0 : D ≠ 0 := fun h0 => hB0 (by rw [hD, h0, mul_zero])
    obtain ⟨_, hD_hom, hD_deg⟩ := isHomogeneous_factors_of_mul (hD ▸ hB_hom) hA0 hD0
    have hD_deg1 : D.totalDegree = 1 := by
      have hA_deg1 : A.totalDegree = 1 := hA_hom.totalDegree hA0
      omega
    have hD_hom1 : D.IsHomogeneous 1 := hD_deg1 ▸ hD_hom
    by_cases hAD : A ∣ D
    · -- `F = C c * A ^ 3`: pick `M = X k₂` linearly independent of `A`, set `G_i = A * (A * ∂_i M - M * ∂_i A)`.
      rcases hAD with ⟨U, hU⟩
      have hU0 : U ≠ 0 := fun h0 => hD0 (by rw [hU, h0, mul_zero])
      obtain ⟨_, hU_hom, hU_deg⟩ := isHomogeneous_factors_of_mul (hU ▸ hD_hom1) hA0 hU0
      have hU_deg0 : U.totalDegree = 0 := by
        have hA_deg1 : A.totalDegree = 1 := hA_hom.totalDegree hA0
        omega
      set c := MvPolynomial.constantCoeff U
      have hU_C : U = MvPolynomial.C c := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hU_deg0
      have hF_cube : F = MvPolynomial.C c * A ^ 3 := by
        rw [hAB, hD, hU, hU_C]; ring
      -- Find `k₁` with `∂_{k₁} A ≠ 0`, and pick `k₂ ≠ k₁`.
      have hex_k1 : ∃ k₁ : Fin 3, MvPolynomial.pderiv k₁ A ≠ 0 := by
        by_contra hall; push Not at hall
        have hsum := hA_hom.sum_X_mul_pderiv
        simp [hall] at hsum
        exact hA0 hsum.symm
      rcases hex_k1 with ⟨k₁, hk₁⟩
      let k₂ : Fin 3 := if k₁ = 0 then 1 else 0
      have hk12 : k₁ ≠ k₂ := by fin_cases k₁ <;> decide
      let M : MvPolynomial (Fin 3) E := MvPolynomial.X k₂
      have hM_hom : M.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X E k₂
      let G : Fin 3 → MvPolynomial (Fin 3) E :=
        fun i => A * (A * MvPolynomial.pderiv i M - M * MvPolynomial.pderiv i A)
      intro htriv
      have hG_hom : ∀ i, (G i).IsHomogeneous 2 := by
        intro i
        have hpdA : (MvPolynomial.pderiv i A).IsHomogeneous 0 := MvPolynomial.IsHomogeneous.pderiv hA_hom
        have hpdM : (MvPolynomial.pderiv i M).IsHomogeneous 0 := MvPolynomial.IsHomogeneous.pderiv hM_hom
        have ht1 : (A * MvPolynomial.pderiv i M).IsHomogeneous 1 := by simpa using hA_hom.mul hpdM
        have ht2 : (M * MvPolynomial.pderiv i A).IsHomogeneous 1 := by simpa using hM_hom.mul hpdA
        exact hA_hom.mul (ht1.sub ht2)
      have hG_euler : ∑ i : Fin 3, MvPolynomial.X i * G i = 0 := by
        have h1 : (∑ i : Fin 3, MvPolynomial.X i * G i) =
            A * (A * (∑ i : Fin 3, MvPolynomial.X i * MvPolynomial.pderiv i M) -
                 M * (∑ i : Fin 3, MvPolynomial.X i * MvPolynomial.pderiv i A)) := by
          simp only [G, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
          congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
        rw [h1, hM_hom.sum_X_mul_pderiv, hA_hom.sum_X_mul_pderiv]
        ring
      have hG_closed : ∀ i j : Fin 3,
          F * (MvPolynomial.pderiv j (G i) - MvPolynomial.pderiv i (G j)) =
          G i * MvPolynomial.pderiv j F - G j * MvPolynomial.pderiv i F := by
        intro i j
        have hpd2 : ∀ (P : MvPolynomial (Fin 3) E), P.IsHomogeneous 1 →
            ∀ a b : Fin 3, MvPolynomial.pderiv a (MvPolynomial.pderiv b P) = 0 := by
          intro P hP a b
          have h0 : (MvPolynomial.pderiv b P).IsHomogeneous 0 := MvPolynomial.IsHomogeneous.pderiv hP
          have hC : MvPolynomial.pderiv b P = MvPolynomial.C (MvPolynomial.constantCoeff (MvPolynomial.pderiv b P)) := by
            apply MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
            by_cases hz : MvPolynomial.pderiv b P = 0
            · simp [hz]
            · exact h0.totalDegree hz
          rw [hC, MvPolynomial.pderiv_C]
        have hpdG : ∀ a b : Fin 3, MvPolynomial.pderiv b (G a) =
            2 * A * MvPolynomial.pderiv b A * MvPolynomial.pderiv a M -
            M * MvPolynomial.pderiv b A * MvPolynomial.pderiv a A -
            A * MvPolynomial.pderiv b M * MvPolynomial.pderiv a A := by
          intro a b
          simp only [G, map_sub, MvPolynomial.pderiv_mul, hpd2 A hA_hom, hpd2 M hM_hom]
          ring
        have hpdF : ∀ a : Fin 3, MvPolynomial.pderiv a F = 3 * MvPolynomial.C c * A ^ 2 * MvPolynomial.pderiv a A := by
          intro a
          rw [hF_cube, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
            MvPolynomial.pderiv_pow]
          norm_num; ring
        rw [hpdG i j, hpdG j i, hpdF i, hpdF j, hF_cube]
        simp only [G]; ring
      have hGk2 := htriv G hG_hom hG_euler hG_closed k₂
      have hfac0 : A * MvPolynomial.pderiv k₂ M - M * MvPolynomial.pderiv k₂ A = 0 :=
        (mul_eq_zero.mp hGk2).resolve_left hA0
      have hpd_fac := congrArg (MvPolynomial.pderiv k₁) hfac0
      rw [map_zero, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul] at hpd_fac
      have hpd2 : ∀ (P : MvPolynomial (Fin 3) E), P.IsHomogeneous 1 →
          ∀ a b : Fin 3, MvPolynomial.pderiv a (MvPolynomial.pderiv b P) = 0 := by
        intro P hP a b
        have h0 : (MvPolynomial.pderiv b P).IsHomogeneous 0 := MvPolynomial.IsHomogeneous.pderiv hP
        have hC : MvPolynomial.pderiv b P = MvPolynomial.C (MvPolynomial.constantCoeff (MvPolynomial.pderiv b P)) := by
          apply MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
          by_cases hz : MvPolynomial.pderiv b P = 0
          · simp [hz]
          · exact h0.totalDegree hz
        rw [hC, MvPolynomial.pderiv_C]
      rw [hpd2 M hM_hom k₁ k₂, hpd2 A hA_hom k₁ k₂, mul_zero, mul_zero, add_zero, add_zero] at hpd_fac
      have hM_k2 : MvPolynomial.pderiv k₂ M = 1 := by simp [M, MvPolynomial.pderiv_X]
      have hM_k1 : MvPolynomial.pderiv k₁ M = 0 := by simp [M, MvPolynomial.pderiv_X, hk12]
      rw [hM_k2, hM_k1, mul_one, zero_mul, sub_zero] at hpd_fac
      exact hk₁ hpd_fac
    · -- `¬ (A ∣ D)`, so `D ∤ A ^ 2` (since `D` is linear, hence prime). Apply `hcoprime` to `(D, A ^ 2)`.
      refine hcoprime D (A ^ 2) (by rw [hAB, hD]; ring) hD_hom1 (hA_hom.pow 2) hD0 (pow_ne_zero 2 hA0) ?_
      intro hDA2
      -- Since `D` is linear (degree 1), `D` is irreducible, hence prime.
      have hD_irred : Irreducible D := by
        refine ⟨by rw [isUnit_iff_totalDegree_zero hD0, hD_deg1]; omega, fun U V hUV => ?_⟩
        have hU0 : U ≠ 0 := fun h0 => hD0 (by rw [hUV, h0, zero_mul])
        have hV0 : V ≠ 0 := fun h0 => hD0 (by rw [hUV, h0, mul_zero])
        have hsum := MvPolynomial.totalDegree_mul_of_isDomain hU0 hV0
        rw [← hUV, hD_deg1] at hsum
        have : U.totalDegree = 0 ∨ V.totalDegree = 0 := by omega
        rcases this with h | h
        · exact Or.inl ((isUnit_iff_totalDegree_zero hU0).mpr h)
        · exact Or.inr ((isUnit_iff_totalDegree_zero hV0).mpr h)
      have hDA : D ∣ A := hD_irred.prime.dvd_of_dvd_pow hDA2
      rcases hDA with ⟨W, hW⟩
      have hW0 : W ≠ 0 := fun h0 => hA0 (by rw [hW, h0, mul_zero])
      have hWdeg : W.totalDegree = 0 := by
        have hsum := MvPolynomial.totalDegree_mul_of_isDomain hD0 hW0
        rw [← hW, hA_hom.totalDegree hA0, hD_deg1] at hsum; omega
      have hWu : IsUnit W := (isUnit_iff_totalDegree_zero hW0).mpr hWdeg
      rcases hWu.exists_right_inv with ⟨Winv, hWinv⟩
      exact hAD ⟨Winv, by rw [hW, mul_assoc, hWinv, mul_one]⟩
  · exact hcoprime A B hAB hA_hom hB_hom hA0 hB0 hAB_dvd

end TernaryRuppert

/-- **Ruppert Closed-1-Form Criterion for Ternary Cubics (`m₀ = 3`, `n' = 2`)**: Over an
algebraically closed characteristic-zero field `E`, a homogeneous ternary cubic `F ∈ E[x, y, z]`
is irreducible if and only if the only homogeneous degree-`2` solutions `(G₀, G₁, G₂)` to
`x G₀ + y G₁ + z G₂ = 0` and `F (∂_j G_i - ∂_i G_j) = G_i ∂_j F - G_j ∂_i F` (`i, j ∈ Fin 3`)
is `(0, 0, 0)`. -/
theorem ternary_cubic_ruppert_iff {E : Type} [Field E] [CharZero E] [IsAlgClosed E]
    (F : MvPolynomial (Fin 3) E) (hF_hom : F.IsHomogeneous 3) (hF0 : F ≠ 0) :
    Irreducible F ↔
      ∀ G : Fin 3 → MvPolynomial (Fin 3) E,
        (∀ i, (G i).IsHomogeneous 2) →
        (∑ i : Fin 3, MvPolynomial.X i * G i = 0) →
        (∀ i j : Fin 3,
          F * (MvPolynomial.pderiv j (G i) - MvPolynomial.pderiv i (G j)) =
          G i * MvPolynomial.pderiv j F - G j * MvPolynomial.pderiv i F) →
        ∀ i, G i = 0 := by
  constructor
  · exact hasOnlyTrivialRuppert_of_irreducible F hF_hom
  · intro htriv
    by_contra hred
    exact not_hasOnlyTrivialRuppert_of_reducible F hF_hom hF0 hred htriv

end Depth4RankBound
