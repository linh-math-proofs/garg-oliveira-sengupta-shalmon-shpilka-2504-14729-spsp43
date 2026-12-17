module

public import Defs
public import Common
public import CubicBertini
public import CubicIrred
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# CubicSpec: Elementary Degree-3 Absolute Irreducibility Specialization Bound

Formalizes `cubic_specialization_bound` (`m₀ = 3`) via:
1. The `45 × 8` Euler-reduced Ruppert matrix `ruppertMat8 F` (combining `CubicIrred.eulerBasis`
   with `CubicIrred.ternary_cubic_ruppert_iff`), giving an `8 × 8` minor of `u`-degree `≤ 8 * d`
   characterizing irreducibility of ternary cubics.
2. Inductive constant `K`-linear 2-plane restriction (`n' ≥ 2`) via
   `CubicIrred.cubic_hyperplane_bertini` and infinite-field specialization.
3. Specialization bound `H.card ≤ 10 * d` (completely independent of `n'`).
-/

@[expose] public section

namespace Depth4RankBound

/-! ## 1. Local Polynomial & Degree Helpers -/

section LocalHelpers

/-- View `F ∈ K[u_1, ..., u_n, v_1, ..., v_{n'}]` as a polynomial in `v` with coefficients in `K[u]`. -/
private noncomputable def toPolyPolySpec {K : Type} [Field K] {n n' : ℕ} :
    MvPolynomial (Fin n ⊕ Fin n') K →+* MvPolynomial (Fin n') (MvPolynomial (Fin n) K) :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.C.comp MvPolynomial.C)
    (fun s => match s with
      | Sum.inl i => MvPolynomial.C (MvPolynomial.X i)
      | Sum.inr j => MvPolynomial.X j)

private lemma toFieldPoly_eq_map_toPolyPolySpec {K E : Type} [Field K] [Field E] {n n' : ℕ}
    (f : MvPolynomial (Fin n) K →+* E) (F : MvPolynomial (Fin n ⊕ Fin n') K) :
    toFieldPoly f F = MvPolynomial.map f (toPolyPolySpec F) := by
  have h : toFieldPoly (m := n') f =
      (MvPolynomial.map f).comp (toPolyPolySpec (K := K) (n := n) (n' := n')) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [toFieldPoly, toPolyPolySpec]
    · intro s; cases s <;> simp [toFieldPoly, toPolyPolySpec]
  exact RingHom.congr_fun h F

private lemma totalDegree_map_of_inj_spec {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (hf : Function.Injective f) (P : MvPolynomial σ R) :
    (MvPolynomial.map f P).totalDegree = P.totalDegree := by
  have hsupp : (MvPolynomial.map f P).support = P.support := by
    ext α
    simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map, ne_eq,
      map_eq_zero_iff f hf]
  simp [MvPolynomial.totalDegree, hsupp]

private lemma totalDegree_finset_sum_le_spec {R σ ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup (fun i => (f i).totalDegree) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sup_insert]
    exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le_max le_rfl ih)

private lemma totalDegree_coeff_toPolyPolySpec_le {K : Type} [Field K] {n n' : ℕ}
    (F : MvPolynomial (Fin n ⊕ Fin n') K) (α : Fin n' →₀ ℕ) :
    ((toPolyPolySpec F).coeff α).totalDegree ≤ F.totalDegree := by
  by_cases hc : (toPolyPolySpec F).coeff α = 0
  · simp [hc]
  · have hcoeff : ∀ (p : MvPolynomial (Fin n ⊕ Fin n') K) (β : Fin n →₀ ℕ),
        ((toPolyPolySpec p).coeff α).coeff β =
          p.coeff (β.mapDomain Sum.inl + α.mapDomain Sum.inr) := by
      intro p β
      induction p using MvPolynomial.induction_on' with
      | monomial d c =>
        have htp : toPolyPolySpec (MvPolynomial.monomial d c) =
            MvPolynomial.monomial (d.comapDomain Sum.inr Sum.inr_injective.injOn)
              (MvPolynomial.monomial (d.comapDomain Sum.inl Sum.inl_injective.injOn) c) := by
          rw [MvPolynomial.monomial_eq, map_mul, toPolyPolySpec, MvPolynomial.eval₂Hom_C,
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
          · intro b _ hbi; simp [hbi]
          · intro h; exact absurd (Finset.mem_univ i) h
        have hinr : ∀ (γ : Fin n' →₀ ℕ) (j : Fin n'),
            (γ.mapDomain Sum.inr : Fin n ⊕ Fin n' →₀ ℕ) (Sum.inr j) = γ j := by
          intro γ j
          rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
          rw [Finset.sum_eq_single j]
          · simp
          · intro b _ hbj; simp [hbj]
          · intro h; exact absurd (Finset.mem_univ j) h
        have hinl_nr : ∀ (γ : Fin n →₀ ℕ) (j : Fin n'),
            (γ.mapDomain Sum.inl : Fin n ⊕ Fin n' →₀ ℕ) (Sum.inr j) = 0 := by
          intro γ j
          rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
          simp
        have hinr_nl : ∀ (γ : Fin n' →₀ ℕ) (i : Fin n),
            (γ.mapDomain Sum.inr : Fin n ⊕ Fin n' →₀ ℕ) (Sum.inl i) = 0 := by
          intro γ i
          rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
          simp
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
          by_cases ha : d.comapDomain Sum.inl Sum.inl_injective.injOn = β
          · rw [ite_eq_left_iff.mpr (fun h => absurd ha h),
              ite_eq_left_iff.mpr (fun h => absurd (heq.mp ha) h)]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h ha),
              ite_eq_right_iff.mpr (fun h => absurd (heq.mpr h) ha)]
        · have hneq : d ≠ β.mapDomain Sum.inl + α.mapDomain Sum.inr := by
            intro h2
            apply h1; ext j
            have := congrArg (fun f => f (Sum.inr j)) h2
            simpa [hinr, hinl_nr] using this
          simp [MvPolynomial.coeff_monomial, hneq]
      | add p q hp hq =>
        simp [map_add, hp, hq]
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun β hβ => ?_
    have hβ_ne : ((toPolyPolySpec F).coeff α).coeff β ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hβ
    rw [hcoeff] at hβ_ne
    have hmem : β.mapDomain Sum.inl + α.mapDomain Sum.inr ∈ F.support :=
      MvPolynomial.mem_support_iff.mpr hβ_ne
    have hdeg_sum : (β.mapDomain Sum.inl + α.mapDomain Sum.inr).sum (fun _ k => k) =
        β.sum (fun _ k => k) + α.sum (fun _ k => k) := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    have hle := Finset.le_sup (f := fun s => s.sum fun _ k => k) hmem
    rw [hdeg_sum] at hle
    exact le_trans (Nat.le_add_right _ _) hle

private lemma coeff_toPolyPolySpec_eq_zero_of_vdeg_lt {K : Type} [Field K] {n n' m₀ : ℕ}
    (F : MvPolynomial (Fin n ⊕ Fin n') K)
    (hF_vdeg : (toFieldPoly (F := FractionRing (MvPolynomial (Fin n) K))
      (algebraMap (MvPolynomial (Fin n) K) _) F).totalDegree = m₀)
    {α : Fin n' →₀ ℕ} (hα : m₀ < α.sum (fun _ k => k)) :
    (toPolyPolySpec F).coeff α = 0 := by
  have hinj : Function.Injective
      (algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))) :=
    IsFractionRing.injective _ _
  apply hinj
  rw [map_zero, ← MvPolynomial.coeff_map, ← toFieldPoly_eq_map_toPolyPolySpec]
  by_contra hne
  have hmem : α ∈ (toFieldPoly (F := FractionRing (MvPolynomial (Fin n) K))
      (algebraMap (MvPolynomial (Fin n) K) _) F).support :=
    MvPolynomial.mem_support_iff.mpr hne
  have hle : α.sum (fun _ k => k) ≤ (toFieldPoly (F := FractionRing (MvPolynomial (Fin n) K))
      (algebraMap (MvPolynomial (Fin n) K) _) F).totalDegree :=
    Finset.le_sup (f := fun s => s.sum fun _ k => k) hmem
  omega

private lemma exists_top_vcoeff_spec {K : Type} [Field K] {n n' m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (F : MvPolynomial (Fin n ⊕ Fin n') K)
    (hF_vdeg : (toFieldPoly (F := FractionRing (MvPolynomial (Fin n) K))
      (algebraMap (MvPolynomial (Fin n) K) _) F).totalDegree = m₀) :
    ∃ α : Fin n' →₀ ℕ, α.sum (fun _ k => k) = m₀ ∧ (toPolyPolySpec F).coeff α ≠ 0 := by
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
      rw [toFieldPoly_eq_map_toPolyPolySpec, MvPolynomial.coeff_map, hc, map_zero]
    exact MvPolynomial.mem_support_iff.mp hα_mem h0

private lemma finsupp_fin3_eq_mon3_spec (d : Fin 3 →₀ ℕ) : d = mon3 (d 0) (d 1) (d 2) := by
  ext i
  fin_cases i
  · simp [mon3_apply_0]
  · simp [mon3_apply_1]
  · simp [mon3_apply_2]

private lemma pderiv_map_spec {R S σ : Type*} [CommRing R] [CommRing S] [DecidableEq σ]
    (f : R →+* S) (i : σ) (P : MvPolynomial σ R) :
    MvPolynomial.pderiv i (MvPolynomial.map f P) = MvPolynomial.map f (MvPolynomial.pderiv i P) := by
  ext α
  simp [MvPolynomial.coeff_map, MvPolynomial.coeff_pderiv]

private lemma isHomogeneous_pderiv_spec {R σ : Type*} [CommRing R] [DecidableEq σ]
    {m : ℕ} {P : MvPolynomial σ R} (hP : P.IsHomogeneous (m + 1)) (i : σ) :
    (MvPolynomial.pderiv i P).IsHomogeneous m := by
  intro α hα
  rw [MvPolynomial.coeff_pderiv] at hα
  have hne : P.coeff (α + Finsupp.single i 1) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hα; exact hα rfl
  have hdeg := hP hne
  rw [Finsupp.weight_apply] at hdeg ⊢
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg ⊢
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at hdeg
  omega

end LocalHelpers

/-! ## 2. The `45 × 8` Euler-Reduced Ruppert Matrix and Minor Criterion -/

section RuppertMatrix

/-- The 15 degree-4 monomials in 3 variables. -/
private noncomputable def deg4Monoms : Fin 15 → (Fin 3 →₀ ℕ) :=
  ![mon3 4 0 0,
    mon3 3 1 0, mon3 3 0 1,
    mon3 2 2 0, mon3 2 1 1, mon3 2 0 2,
    mon3 1 3 0, mon3 1 2 1, mon3 1 1 2, mon3 1 0 3,
    mon3 0 4 0, mon3 0 3 1, mon3 0 2 2, mon3 0 1 3, mon3 0 0 4]

private lemma exists_deg4Monoms (e : Fin 3 →₀ ℕ) (he : e 0 + e 1 + e 2 = 4) :
    ∃ m : Fin 15, deg4Monoms m = e := by
  rw [finsupp_fin3_eq_mon3_spec e]
  have h0 : e 0 ≤ 4 := by omega
  have h1 : e 1 ≤ 4 := by omega
  interval_cases ha : e 0 <;> interval_cases hb : e 1
  all_goals try omega
  · exact ⟨14, by simp [deg4Monoms, show e 2 = 4 by omega]⟩
  · exact ⟨13, by simp [deg4Monoms, show e 2 = 3 by omega]⟩
  · exact ⟨12, by simp [deg4Monoms, show e 2 = 2 by omega]⟩
  · exact ⟨11, by simp [deg4Monoms, show e 2 = 1 by omega]⟩
  · exact ⟨10, by simp [deg4Monoms, show e 2 = 0 by omega]⟩
  · exact ⟨9, by simp [deg4Monoms, show e 2 = 3 by omega]⟩
  · exact ⟨8, by simp [deg4Monoms, show e 2 = 2 by omega]⟩
  · exact ⟨7, by simp [deg4Monoms, show e 2 = 1 by omega]⟩
  · exact ⟨6, by simp [deg4Monoms, show e 2 = 0 by omega]⟩
  · exact ⟨5, by simp [deg4Monoms, show e 2 = 2 by omega]⟩
  · exact ⟨4, by simp [deg4Monoms, show e 2 = 1 by omega]⟩
  · exact ⟨3, by simp [deg4Monoms, show e 2 = 0 by omega]⟩
  · exact ⟨2, by simp [deg4Monoms, show e 2 = 1 by omega]⟩
  · exact ⟨1, by simp [deg4Monoms, show e 2 = 0 by omega]⟩
  · exact ⟨0, by simp [deg4Monoms, show e 2 = 0 by omega]⟩

/-- First and second indices of the 3 unordered pairs `(0,1), (0,2), (1,2)` in `Fin 3`. -/
private def pairFst : Fin 3 → Fin 3 := ![0, 0, 1]
private def pairSnd : Fin 3 → Fin 3 := ![1, 2, 2]

/-- The degree-4 Ruppert differential polynomial for basis triple `eulerBasis k` and pair `p`. -/
private noncomputable def ruppertPoly {R : Type*} [CommRing R]
    (F : MvPolynomial (Fin 3) R) (p : Fin 3) (k : Fin 8) : MvPolynomial (Fin 3) R :=
  let i := pairFst p
  let j := pairSnd p
  F * (MvPolynomial.pderiv j (eulerBasis k i) - MvPolynomial.pderiv i (eulerBasis k j)) -
    (eulerBasis k i * MvPolynomial.pderiv j F - eulerBasis k j * MvPolynomial.pderiv i F)

/-- The `45 × 8` Euler-reduced Ruppert matrix `ruppertMat8 F` over `R`. -/
private noncomputable def ruppertMat8 {R : Type*} [CommRing R]
    (F : MvPolynomial (Fin 3) R) : Matrix (Fin 3 × Fin 15) (Fin 8) R :=
  fun (p, m) k => (ruppertPoly F p k).coeff (deg4Monoms m)

private lemma ruppertPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (F : MvPolynomial (Fin 3) R) (p : Fin 3) (k : Fin 8) :
    ruppertPoly (MvPolynomial.map f F) p k = MvPolynomial.map f (ruppertPoly F p k) := by
  simp only [ruppertPoly, map_sub, map_mul, ← pderiv_map_spec, map_eulerBasis]

private lemma ruppertMat8_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (F : MvPolynomial (Fin 3) R) :
    ruppertMat8 (MvPolynomial.map f F) = (ruppertMat8 F).map f := by
  ext ⟨p, m⟩ k
  simp only [ruppertMat8, Matrix.map_apply, ruppertPoly_map, MvPolynomial.coeff_map]

private lemma ruppertPoly_isHomogeneous {R : Type*} [CommRing R]
    {F : MvPolynomial (Fin 3) R} (hF : F.IsHomogeneous 3) (p : Fin 3) (k : Fin 8) :
    (ruppertPoly F p k).IsHomogeneous 4 := by
  unfold ruppertPoly
  have h1 : (MvPolynomial.pderiv (pairSnd p) (eulerBasis (R := R) k (pairFst p))).IsHomogeneous 1 :=
    isHomogeneous_pderiv_spec (eulerBasis_isHomogeneous k (pairFst p)) (pairSnd p)
  have h2 : (MvPolynomial.pderiv (pairFst p) (eulerBasis (R := R) k (pairSnd p))).IsHomogeneous 1 :=
    isHomogeneous_pderiv_spec (eulerBasis_isHomogeneous k (pairSnd p)) (pairFst p)
  have h3 : (MvPolynomial.pderiv (pairSnd p) F).IsHomogeneous 2 :=
    isHomogeneous_pderiv_spec hF (pairSnd p)
  have h4 : (MvPolynomial.pderiv (pairFst p) F).IsHomogeneous 2 :=
    isHomogeneous_pderiv_spec hF (pairFst p)
  exact (hF.mul (h1.sub h2)).sub
    (((eulerBasis_isHomogeneous k (pairFst p)).mul h3).sub
     ((eulerBasis_isHomogeneous k (pairSnd p)).mul h4))

private lemma ruppert_eulerTriple_eq_sum {R : Type*} [CommRing R]
    (F : MvPolynomial (Fin 3) R) (v : Fin 8 → R) (p : Fin 3) :
    F * (MvPolynomial.pderiv (pairSnd p) (eulerTriple v (pairFst p)) -
          MvPolynomial.pderiv (pairFst p) (eulerTriple v (pairSnd p))) -
      (eulerTriple v (pairFst p) * MvPolynomial.pderiv (pairSnd p) F -
        eulerTriple v (pairSnd p) * MvPolynomial.pderiv (pairFst p) F) =
    ∑ k : Fin 8, MvPolynomial.C (v k) * ruppertPoly F p k := by
  have hpderiv_triple : ∀ (a b : Fin 3),
      MvPolynomial.pderiv b (eulerTriple v a) =
        ∑ k : Fin 8, MvPolynomial.C (v k) * MvPolynomial.pderiv b (eulerBasis k a) := by
    intro a b
    simp only [eulerTriple, map_sum, Derivation.leibniz, MvPolynomial.pderiv_C, mul_zero,
      add_zero, smul_eq_mul]
  rw [hpderiv_triple, hpderiv_triple]
  simp only [eulerTriple, ruppertPoly, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma ruppertMat8_mulVec_eq_zero_iff {R : Type*} [CommRing R]
    {F : MvPolynomial (Fin 3) R} (hF : F.IsHomogeneous 3) (v : Fin 8 → R) :
    (ruppertMat8 F).mulVec v = 0 ↔
      ∀ i j : Fin 3,
        F * (MvPolynomial.pderiv j (eulerTriple v i) - MvPolynomial.pderiv i (eulerTriple v j)) =
          eulerTriple v i * MvPolynomial.pderiv j F - eulerTriple v j * MvPolynomial.pderiv i F := by
  have hmulVec_eq : ∀ p m,
      ((ruppertMat8 F).mulVec v) (p, m) =
        (∑ k : Fin 8, MvPolynomial.C (v k) * ruppertPoly F p k).coeff (deg4Monoms m) := by
    intro p m
    simp only [Matrix.mulVec, dotProduct, ruppertMat8, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_C_mul]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hhom_sum : ∀ p : Fin 3,
      (∑ k : Fin 8, MvPolynomial.C (v k) * ruppertPoly F p k).IsHomogeneous 4 := by
    intro p
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => ?_
    simpa only [zero_add] using
      (MvPolynomial.isHomogeneous_C (Fin 3) (v k)).mul (ruppertPoly_isHomogeneous hF p k)
  constructor
  · intro h0 i j
    have hpair : ∀ p : Fin 3,
        F * (MvPolynomial.pderiv (pairSnd p) (eulerTriple v (pairFst p)) -
              MvPolynomial.pderiv (pairFst p) (eulerTriple v (pairSnd p))) =
          eulerTriple v (pairFst p) * MvPolynomial.pderiv (pairSnd p) F -
            eulerTriple v (pairSnd p) * MvPolynomial.pderiv (pairFst p) F := by
      intro p
      rw [← sub_eq_zero, ruppert_eulerTriple_eq_sum]
      ext e
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      by_cases he : e 0 + e 1 + e 2 = 4
      · obtain ⟨m, hm⟩ := exists_deg4Monoms e he
        rw [← hm, ← hmulVec_eq p m, h0]
        rfl
      · by_contra hne
        have hdeg := hhom_sum p hne
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hdeg
        simp only [Pi.one_apply, smul_eq_mul, mul_one, Fin.sum_univ_three] at hdeg
        exact he hdeg
    fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · ring
    · exact hpair 0
    · exact hpair 1
    · have := hpair 0; simp [pairFst, pairSnd] at this; linear_combination -this
    · ring
    · exact hpair 2
    · have := hpair 1; simp [pairFst, pairSnd] at this; linear_combination -this
    · have := hpair 2; simp [pairFst, pairSnd] at this; linear_combination -this
    · ring
  · intro hall
    funext ⟨p, m⟩
    rw [hmulVec_eq, ← ruppert_eulerTriple_eq_sum, hall (pairFst p) (pairSnd p), sub_self]
    simp

private lemma totalDegree_coeff_mul_le {K : Type*} [Field K] {n N d₁ d₂ : ℕ}
    {P Q : MvPolynomial (Fin N) (MvPolynomial (Fin n) K)}
    (hP : ∀ α, (P.coeff α).totalDegree ≤ d₁)
    (hQ : ∀ α, (Q.coeff α).totalDegree ≤ d₂) (α : Fin N →₀ ℕ) :
    ((P * Q).coeff α).totalDegree ≤ d₁ + d₂ := by
  rw [MvPolynomial.coeff_mul]
  refine le_trans (totalDegree_finset_sum_le_spec _ _) (Finset.sup_le fun x _ => ?_)
  exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add (hP x.1) (hQ x.2))

private lemma totalDegree_coeff_sub_le {K : Type*} [Field K] {n N d : ℕ}
    {P Q : MvPolynomial (Fin N) (MvPolynomial (Fin n) K)}
    (hP : ∀ α, (P.coeff α).totalDegree ≤ d)
    (hQ : ∀ α, (Q.coeff α).totalDegree ≤ d) (α : Fin N →₀ ℕ) :
    ((P - Q).coeff α).totalDegree ≤ d := by
  rw [MvPolynomial.coeff_sub, sub_eq_add_neg]
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (hP α) ?_)
  rw [MvPolynomial.totalDegree_neg]
  exact hQ α

private lemma totalDegree_coeff_pderiv_le {K : Type*} [Field K] {n N d : ℕ}
    {P : MvPolynomial (Fin N) (MvPolynomial (Fin n) K)}
    (hP : ∀ α, (P.coeff α).totalDegree ≤ d) (i : Fin N) (α : Fin N →₀ ℕ) :
    ((MvPolynomial.pderiv i P).coeff α).totalDegree ≤ d := by
  rw [MvPolynomial.coeff_pderiv]
  have hC : ((α i : MvPolynomial (Fin n) K) + 1) = MvPolynomial.C ((α i : K) + 1) := by
    simp
  rw [mul_comm, hC]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact hP _

private lemma totalDegree_coeff_eulerBasis_eq_zero {K : Type*} [Field K] {n : ℕ}
    (k : Fin 8) (i : Fin 3) (α : Fin 3 →₀ ℕ) :
    ((eulerBasis (R := MvPolynomial (Fin n) K) k i).coeff α).totalDegree ≤ 0 := by
  have h : eulerBasis (R := MvPolynomial (Fin n) K) k i =
      MvPolynomial.map MvPolynomial.C (eulerBasis (R := K) k i) :=
    (map_eulerBasis MvPolynomial.C k i).symm
  rw [h, MvPolynomial.coeff_map, MvPolynomial.totalDegree_C]

private lemma totalDegree_ruppertMat8_le {K : Type*} [Field K] {n d : ℕ}
    (F : MvPolynomial (Fin 3) (MvPolynomial (Fin n) K))
    (hF : ∀ α, (F.coeff α).totalDegree ≤ d) (r : Fin 3 × Fin 15) (k : Fin 8) :
    (ruppertMat8 F r k).totalDegree ≤ d := by
  rcases r with ⟨p, m⟩
  simp only [ruppertMat8, ruppertPoly]
  have h1 : ∀ α, ((MvPolynomial.pderiv (pairSnd p)
      (eulerBasis (R := MvPolynomial (Fin n) K) k (pairFst p))).coeff α).totalDegree ≤ 0 :=
    totalDegree_coeff_pderiv_le (totalDegree_coeff_eulerBasis_eq_zero k (pairFst p)) (pairSnd p)
  have h2 : ∀ α, ((MvPolynomial.pderiv (pairFst p)
      (eulerBasis (R := MvPolynomial (Fin n) K) k (pairSnd p))).coeff α).totalDegree ≤ 0 :=
    totalDegree_coeff_pderiv_le (totalDegree_coeff_eulerBasis_eq_zero k (pairSnd p)) (pairFst p)
  have h3 : ∀ α, ((MvPolynomial.pderiv (pairSnd p) F).coeff α).totalDegree ≤ d :=
    totalDegree_coeff_pderiv_le hF (pairSnd p)
  have h4 : ∀ α, ((MvPolynomial.pderiv (pairFst p) F).coeff α).totalDegree ≤ d :=
    totalDegree_coeff_pderiv_le hF (pairFst p)
  refine totalDegree_coeff_sub_le ?_ ?_ (deg4Monoms m)
  · intro α
    simpa only [add_zero] using totalDegree_coeff_mul_le hF (totalDegree_coeff_sub_le h1 h2) α
  · intro α
    refine totalDegree_coeff_sub_le ?_ ?_ α
    · intro β; simpa only [zero_add] using
        totalDegree_coeff_mul_le (totalDegree_coeff_eulerBasis_eq_zero k (pairFst p)) h3 β
    · intro β; simpa only [zero_add] using
        totalDegree_coeff_mul_le (totalDegree_coeff_eulerBasis_eq_zero k (pairSnd p)) h4 β

/-- Over a field `E`, a matrix `M : Matrix ι (Fin 8) E` has trivial right kernel iff it has a
nonsingular `8 × 8` row submatrix. -/
private lemma exists_minor_ne_zero_iff_ker_eq_bot {E ι : Type*} [Field E] [Fintype ι]
    (M : Matrix ι (Fin 8) E) :
    (∃ rows : Fin 8 → ι, (M.submatrix rows id).det ≠ 0) ↔
      ∀ v : Fin 8 → E, M.mulVec v = 0 → v = 0 := by
  classical
  constructor
  · rintro ⟨rows, hdet⟩ v hv
    have hsub : (M.submatrix rows id).mulVec v = 0 := by
      funext a
      have ha := congrFun hv (rows a)
      simpa [Matrix.mulVec, dotProduct] using ha
    have hu : IsUnit (M.submatrix rows id) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    exact (Matrix.mulVec_injective_iff_isUnit.mpr hu) (by simpa using hsub)
  · intro hker
    -- First show the rows of `M` span `Fin 8 → E`.
    have hspan : Submodule.span E (Set.range M) = ⊤ := by
      by_contra hne
      have hlt : Submodule.span E (Set.range M) < ⊤ := lt_top_iff_ne_top.mpr hne
      obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
      let v : Fin 8 → E := fun k => φ (Pi.single k 1)
      have hv0 : M.mulVec v = 0 := by
        funext i
        have hMi : M i ∈ LinearMap.ker φ := hφ_ker (Submodule.subset_span ⟨i, rfl⟩)
        have hdecomp : M i = ∑ k : Fin 8, M i k • Pi.single k (1 : E) := by
          funext k
          simp [Pi.single_apply]
        have hval := LinearMap.mem_ker.mp hMi
        rw [hdecomp, map_sum] at hval
        simpa [Matrix.mulVec, dotProduct, v, smul_eq_mul] using hval
      have hv_eq := hker v hv0
      apply hφ_ne
      ext k
      exact congrFun hv_eq k
    -- Extract a basis of `Fin 8 → E` from the rows of `M`.
    obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent E (Set.range M)
    rw [hspan] at hs_span
    let b : Module.Basis s E (Fin 8 → E) :=
      Module.Basis.mk hs_li (by rw [Subtype.range_coe, hs_span])
    have hfin : Finite s := b.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 E (Fin 8 → E))
    let _ : Fintype s := Fintype.ofFinite s
    have hcard : Fintype.card s = 8 := by
      have h1 := Module.finrank_eq_card_basis b
      rw [Module.finrank_fin_fun] at h1
      exact h1.symm
    let e : Fin 8 ≃ s := (Fintype.equivFinOfCardEq hcard).symm
    let rows : Fin 8 → ι := fun a => Classical.choose (hs_sub (e a).2)
    have hrows : ∀ a : Fin 8, M (rows a) = (e a).1 := fun a => Classical.choose_spec (hs_sub (e a).2)
    refine ⟨rows, ?_⟩
    have hli_rows : LinearIndependent E (fun a : Fin 8 => M.submatrix rows id a) := by
      have heq : (fun a : Fin 8 => M.submatrix rows id a) = (fun a : Fin 8 => ((e a).1 : Fin 8 → E)) := by
        funext a k; exact congrFun (hrows a) k
      rw [heq]
      exact hs_li.comp e e.injective
    have hu : IsUnit (M.submatrix rows id) :=
      Matrix.linearIndependent_row_iff_isUnit.mp hli_rows
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

/-- Over an algebraically closed characteristic-zero field `E`, a nonzero homogeneous ternary cubic
`F` is irreducible iff its `45 × 8` Euler-reduced Ruppert matrix has a nonzero `8 × 8` minor. -/
private lemma ternary_cubic_irred_iff_minor {E : Type} [Field E] [CharZero E] [IsAlgClosed E]
    (F : MvPolynomial (Fin 3) E) (hF_hom : F.IsHomogeneous 3) (hF0 : F ≠ 0) :
    Irreducible F ↔
      ∃ rows : Fin 8 → Fin 3 × Fin 15, ((ruppertMat8 F).submatrix rows id).det ≠ 0 := by
  rw [ternary_cubic_ruppert_iff F hF_hom hF0, exists_minor_ne_zero_iff_ker_eq_bot]
  constructor
  · intro htriv v hv
    have hG := (ruppertMat8_mulVec_eq_zero_iff hF_hom v).mp hv
    have hzero := htriv (eulerTriple v) (eulerTriple_isHomogeneous v) (eulerTriple_sum_eq_zero v) hG
    exact (eulerTriple_eq_zero_iff v).mp hzero
  · intro hker G hG_hom hG_euler hG_rup
    obtain ⟨v, hv⟩ := exists_eulerTriple_of_syzygy G hG_hom hG_euler
    have hG_rup' : ∀ i j : Fin 3,
        F * (MvPolynomial.pderiv j (eulerTriple v i) - MvPolynomial.pderiv i (eulerTriple v j)) =
          eulerTriple v i * MvPolynomial.pderiv j F - eulerTriple v j * MvPolynomial.pderiv i F := by
      intro i j; simpa only [← hv] using hG_rup i j
    have hv0 : v = 0 := hker v ((ruppertMat8_mulVec_eq_zero_iff hF_hom v).mpr hG_rup')
    intro i
    rw [hv i, hv0]
    simp [eulerTriple]

end RuppertMatrix

/-! ## 3. Constant `K`-Linear 2-Plane Restriction via Hyperplane Bertini -/

section PlaneRestriction

/-- Over an infinite subfield `K ⊆ E`, every nonzero polynomial `P ∈ E[t_0, ..., t_{m-1}]` has a
non-vanishing evaluation at a point `c ∈ K^m`. -/
private lemma exists_eval_ne_zero_of_infinite {K E : Type*} [Field K] [Infinite K]
    [Field E] [Algebra K E] :
    ∀ {m : ℕ} (P : MvPolynomial (Fin m) E), P ≠ 0 →
      ∃ c : Fin m → K, MvPolynomial.eval (fun j => algebraMap K E (c j)) P ≠ 0
  | 0, P, hP => by
    have hdeg : P.totalDegree = 0 := by
      rw [MvPolynomial.totalDegree]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun α _ => ?_)
      have hα : α = 0 := by ext i; exact Fin.elim0 i
      simp [hα]
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
    refine ⟨Fin.elim0, ?_⟩
    rw [hC, MvPolynomial.eval_C]
    intro h0
    rw [h0, map_zero] at hC
    exact hP hC
  | m + 1, P, hP => by
    classical
    let Q : Polynomial (MvPolynomial (Fin m) E) := MvPolynomial.finSuccEquiv E m P
    have hQ0 : Q ≠ 0 := by
      intro h0
      exact hP ((MvPolynomial.finSuccEquiv E m).injective (by simpa [Q] using h0))
    have hlc0 : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
    obtain ⟨c', hc'⟩ := exists_eval_ne_zero_of_infinite (K := K) Q.leadingCoeff hlc0
    let ev' : MvPolynomial (Fin m) E →+* E := MvPolynomial.eval (fun j => algebraMap K E (c' j))
    let q : Polynomial E := Q.map ev'
    have hq0 : q ≠ 0 := by
      intro h0
      have := congrArg (fun p => p.coeff Q.natDegree) h0
      simp only [q, Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at this
      exact hc' this
    have hinf : Set.Infinite (Set.range (algebraMap K E)) :=
      Set.infinite_range_of_injective (RingHom.injective (algebraMap K E))
    obtain ⟨y, ⟨c0, rfl⟩, hy⟩ := hinf.exists_notMem_finset q.roots.toFinset
    have hq_ne : Polynomial.eval (algebraMap K E c0) q ≠ 0 := by
      intro h0
      apply hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hq0]
      exact h0
    refine ⟨Fin.cons c0 c', ?_⟩
    have heval_eq :
        MvPolynomial.eval (fun j => algebraMap K E ((Fin.cons c0 c' : Fin (m + 1) → K) j)) P =
          Polynomial.eval (algebraMap K E c0) q := by
      have hhom :
          MvPolynomial.eval (fun j => algebraMap K E ((Fin.cons c0 c' : Fin (m + 1) → K) j)) =
            (Polynomial.evalRingHom (algebraMap K E c0)).comp
              ((Polynomial.mapRingHom ev').comp (MvPolynomial.finSuccEquiv E m).toRingHom) := by
        apply MvPolynomial.ringHom_ext
        · intro a
          rw [MvPolynomial.eval_C, RingHom.comp_apply, RingHom.comp_apply]
          change a = Polynomial.eval (algebraMap K E c0)
            (Polynomial.map ev' (MvPolynomial.finSuccEquiv E m (algebraMap E _ a)))
          rw [AlgEquiv.commutes]
          simp [ev']
        · intro j
          refine Fin.cases ?_ (fun i => ?_) j
          · simp [ev', MvPolynomial.finSuccEquiv_X_zero]
          · simp [ev', MvPolynomial.finSuccEquiv_X_succ]
      exact RingHom.congr_fun hhom P
    rw [heval_eq]
    exact hq_ne

/-- Linear substitution `X i ↦ ∑ j : Fin 3, A i j * X j` restricting an `N`-variable polynomial to
a 2-plane in `R[w_0, w_1, w_2]`. -/
private noncomputable def planeSubst {R : Type*} [CommRing R] {N : ℕ}
    (A : Fin N → Fin 3 → R) : MvPolynomial (Fin N) R →ₐ[R] MvPolynomial (Fin 3) R :=
  MvPolynomial.aeval (fun i => ∑ j : Fin 3, MvPolynomial.C (A i j) * MvPolynomial.X j)

private lemma planeSubst_map {R S : Type*} [CommRing R] [CommRing S] {N : ℕ}
    (f : R →+* S) (A : Fin N → Fin 3 → R) (G : MvPolynomial (Fin N) R) :
    MvPolynomial.map f (planeSubst A G) =
      planeSubst (fun i j => f (A i j)) (MvPolynomial.map f G) := by
  have h : (MvPolynomial.map f).comp (planeSubst A).toRingHom =
      (planeSubst (fun i j => f (A i j))).toRingHom.comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [planeSubst]
    · intro i; simp [planeSubst, map_sum]
  exact RingHom.congr_fun h G

private lemma isHomogeneous_eval₂Hom_of_deg1 {R S : Type*} [CommRing R] [CommRing S] {N M m : ℕ}
    (f : R →+* S) (g : Fin N → MvPolynomial (Fin M) S)
    (hg : ∀ i, (g i).IsHomogeneous 1) {P : MvPolynomial (Fin N) R} (hP : P.IsHomogeneous m) :
    (MvPolynomial.eval₂Hom (MvPolynomial.C.comp f) g P).IsHomogeneous m := by
  rw [MvPolynomial.as_sum P, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α hα => ?_
  have hα_deg : α.sum (fun _ k => k) = m := by
    have := hP (MvPolynomial.mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply] using this
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
  simp only [map_pow, MvPolynomial.eval₂Hom_X']
  have hprod : (∏ i : Fin N, g i ^ α i).IsHomogeneous (∑ i : Fin N, α i) := by
    have h1 : ∀ i : Fin N, (g i ^ α i).IsHomogeneous (α i) := fun i => by
      simpa using (hg i).pow (α i)
    have := MvPolynomial.IsHomogeneous.prod Finset.univ (fun i => g i ^ α i) (fun i => α i)
      (fun i _ => h1 i)
    exact this
  have hsum_eq : ∑ i : Fin N, α i = m := by
    rw [← hα_deg, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rw [hsum_eq] at hprod
  simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin M) (f (P.coeff α))).mul hprod

private lemma planeSubst_isHomogeneous {R : Type*} [CommRing R] {N m : ℕ}
    (A : Fin N → Fin 3 → R) {G : MvPolynomial (Fin N) R} (hG : G.IsHomogeneous m) :
    (planeSubst A G).IsHomogeneous m := by
  change (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (RingHom.id R))
    (fun i => ∑ j : Fin 3, MvPolynomial.C (A i j) * MvPolynomial.X j) G).IsHomogeneous m
  refine isHomogeneous_eval₂Hom_of_deg1 (RingHom.id R) _ (fun i => ?_) hG
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
  simpa only [zero_add] using
    (MvPolynomial.isHomogeneous_C (Fin 3) (A i j)).mul (MvPolynomial.isHomogeneous_X R j)

private lemma totalDegree_coeff_planeSubst_C_le {K : Type*} [Field K] {n N d : ℕ}
    (A : Fin N → Fin 3 → K)
    {Q : MvPolynomial (Fin N) (MvPolynomial (Fin n) K)}
    (hQ : ∀ β, (Q.coeff β).totalDegree ≤ d) (α : Fin 3 →₀ ℕ) :
    ((planeSubst (fun i j => MvPolynomial.C (A i j)) Q).coeff α).totalDegree ≤ d := by
  rw [MvPolynomial.as_sum Q, map_sum, MvPolynomial.coeff_sum]
  refine le_trans (totalDegree_finset_sum_le_spec _ _) (Finset.sup_le fun β _ => ?_)
  have hmon :
      planeSubst (fun i j => MvPolynomial.C (A i j)) (MvPolynomial.monomial β (Q.coeff β)) =
        MvPolynomial.C (Q.coeff β) *
          MvPolynomial.map MvPolynomial.C (planeSubst A (MvPolynomial.monomial β (1 : K))) := by
    rw [planeSubst_map, MvPolynomial.map_monomial, map_one]
    rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_one, one_mul, map_mul]
    simp only [planeSubst, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  rw [hmon, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
  exact le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [hQ β])

/-- If the linear restriction `planeSubst A Q` of a homogeneous cubic `Q` is irreducible, then `Q`
itself is irreducible. -/
private lemma irreducible_of_planeSubst_irreducible {E : Type*} [Field E] {N : ℕ}
    (A : Fin N → Fin 3 → E) {Q : MvPolynomial (Fin N) E}
    (hQ_hom : Q.IsHomogeneous 3) (hirr : Irreducible (planeSubst A Q)) :
    Irreducible Q := by
  have hQ0 : Q ≠ 0 := by intro h0; rw [h0, map_zero] at hirr; exact hirr.ne_zero rfl
  have hQ_notUnit : ¬ IsUnit Q := by
    rw [isUnit_iff_totalDegree_zero hQ0, hQ_hom.totalDegree hQ0]
    omega
  refine ⟨hQ_notUnit, fun B C hBC => ?_⟩
  have hB0 : B ≠ 0 := fun h0 => hQ0 (by rw [hBC, h0, zero_mul])
  have hC0 : C ≠ 0 := fun h0 => hQ0 (by rw [hBC, h0, mul_zero])
  have hfac := isHomogeneous_factors_of_mul (hBC ▸ hQ_hom) hB0 hC0
  have hsub : planeSubst A Q = planeSubst A B * planeSubst A C := by
    rw [hBC, map_mul]
  rcases hirr.isUnit_or_isUnit hsub with huB | huC
  · left
    have hB_sub_ne : planeSubst A B ≠ 0 := huB.ne_zero
    have hB_sub_deg : (planeSubst A B).totalDegree = 0 :=
      (isUnit_iff_totalDegree_zero hB_sub_ne).mp huB
    have hB_sub_hom : (planeSubst A B).IsHomogeneous B.totalDegree :=
      planeSubst_isHomogeneous A hfac.1
    have hB_deg : B.totalDegree = 0 := by
      rw [← hB_sub_hom.totalDegree hB_sub_ne, hB_sub_deg]
    exact (isUnit_iff_totalDegree_zero hB0).mpr hB_deg
  · right
    have hC_sub_ne : planeSubst A C ≠ 0 := huC.ne_zero
    have hC_sub_deg : (planeSubst A C).totalDegree = 0 :=
      (isUnit_iff_totalDegree_zero hC_sub_ne).mp huC
    have hC_sub_hom : (planeSubst A C).IsHomogeneous C.totalDegree :=
      planeSubst_isHomogeneous A hfac.2.1
    have hC_deg : C.totalDegree = 0 := by
      rw [← hC_sub_hom.totalDegree hC_sub_ne, hC_sub_deg]
    exact (isUnit_iff_totalDegree_zero hC0).mpr hC_deg

/-- **Inductive Constant `K`-Linear 2-Plane Restriction (`n' ≥ 2`)**: Over any algebraically closed
characteristic-zero extension `E` of `K`, every irreducible homogeneous cubic
`G ∈ E[v_0, ..., v_{n'}]` admits a constant `K`-linear 2-plane `A : Fin (n' + 1) → Fin 3 → K`
whose restriction `G(A w) ∈ E[w_0, w_1, w_2]` remains irreducible. -/
private lemma exists_const_plane_irred {K : Type} [Field K] [CharZero K] :
    ∀ {n' : ℕ} (_hn' : 2 ≤ n') {E : Type} [Field E] [CharZero E] [IsAlgClosed E] [Algebra K E]
      (G : MvPolynomial (Fin (n' + 1)) E),
      G.IsHomogeneous 3 → Irreducible G →
      ∃ A : Fin (n' + 1) → Fin 3 → K,
        Irreducible (planeSubst (fun i j => algebraMap K E (A i j)) G)
  | 0, hn', _, _, _, _, _, _, _, _ => by omega
  | 1, hn', _, _, _, _, _, _, _, _ => by omega
  | 2, _, E, _, _, _, _, G, _, hG_irred => by
    refine ⟨fun i j => if i = j then 1 else 0, ?_⟩
    have hid : planeSubst (fun i j : Fin 3 => algebraMap K E (if i = j then (1 : K) else 0)) G = G := by
      have h : planeSubst (fun i j : Fin 3 => algebraMap K E (if i = j then (1 : K) else 0)) =
          AlgHom.id E (MvPolynomial (Fin 3) E) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [planeSubst, MvPolynomial.aeval_X, AlgHom.coe_id, id_eq]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro h; exact absurd (Finset.mem_univ i) h
      exact AlgHom.congr_fun h G
    rw [hid]
    exact hG_irred
  | m + 3, _, E, _, _, _, _, G, hG_hom, hG_irred => by
    -- Apply hyperplane Bertini to reduce from `m + 4` to `m + 3` variables.
    have hbert := cubic_hyperplane_bertini (n' := m + 3) (by omega) G hG_hom hG_irred
    set G_t : MvPolynomial (Fin (m + 3) ⊕ Fin (m + 3)) E :=
      MvPolynomial.aeval (fun i : Fin (m + 4) =>
        if hi : i.val < m + 3 then MvPolynomial.X (Sum.inr ⟨i.val, hi⟩)
        else ∑ j : Fin (m + 3), MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr j)) G
    let Et := MvPolynomial (Fin (m + 3)) E
    let Ft := FractionRing Et
    let E' := AlgebraicClosure Ft
    let ι' : Et →+* E' := (algebraMap Ft E').comp (algebraMap Et Ft)
    let _ : CharZero Et := charZero_of_injective_ringHom (MvPolynomial.C_injective (Fin (m + 3)) E)
    let _ : CharZero Ft := charZero_of_injective_algebraMap (IsFractionRing.injective Et Ft)
    let _ : CharZero E' := charZero_of_injective_algebraMap (RingHom.injective (algebraMap Ft E'))
    let _ : Algebra K E' := RingHom.toAlgebra (ι'.comp (MvPolynomial.C.comp (algebraMap K E)))
    set G_tu : MvPolynomial (Fin (m + 3)) Et := toPolyPolySpec G_t
    set G_E' : MvPolynomial (Fin (m + 3)) E' := MvPolynomial.map ι' G_tu
    have hGtu_eq : G_tu =
        MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
          (fun i : Fin (m + 4) =>
            if hi : i.val < m + 3 then MvPolynomial.X ⟨i.val, hi⟩
            else ∑ j : Fin (m + 3), MvPolynomial.C (MvPolynomial.X j) * MvPolynomial.X j) G := by
      have hcomp : toPolyPolySpec.comp
          (MvPolynomial.aeval (R := E) (fun i : Fin (m + 4) =>
            if hi : i.val < m + 3 then MvPolynomial.X (Sum.inr ⟨i.val, hi⟩)
            else ∑ j : Fin (m + 3), MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr j))).toRingHom =
          MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
            (fun i : Fin (m + 4) =>
              if hi : i.val < m + 3 then MvPolynomial.X ⟨i.val, hi⟩
              else ∑ j : Fin (m + 3), MvPolynomial.C (MvPolynomial.X j) * MvPolynomial.X j) := by
        apply MvPolynomial.ringHom_ext
        · intro e; simp [toPolyPolySpec]
        · intro i
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.aeval_X, MvPolynomial.eval₂Hom_X']
          split_ifs
          · simp [toPolyPolySpec]
          · simp [toPolyPolySpec, map_sum]
      exact RingHom.congr_fun hcomp G
    have hGtu_hom : G_tu.IsHomogeneous 3 := by
      rw [hGtu_eq]
      refine isHomogeneous_eval₂Hom_of_deg1 MvPolynomial.C _ (fun i => ?_) hG_hom
      split_ifs
      · exact MvPolynomial.isHomogeneous_X Et _
      · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
        simpa only [zero_add] using
          (MvPolynomial.isHomogeneous_C (Fin (m + 3)) (MvPolynomial.X j)).mul
            (MvPolynomial.isHomogeneous_X Et j)
    have hGE'_hom : G_E'.IsHomogeneous 3 := hGtu_hom.map ι'
    have hGE'_irred : Irreducible G_E' := by
      have hmap : G_E' = MvPolynomial.map (algebraMap Ft E') (toFieldPoly (algebraMap Et Ft) G_t) := by
        simp only [G_E', G_tu, ι', toFieldPoly_eq_map_toPolyPolySpec, MvPolynomial.map_map]
      rw [hmap]
      exact hbert
    -- Apply IH to `G_E'` in `m + 3` variables over `E'`.
    obtain ⟨A', hA'_irred⟩ :=
      exists_const_plane_irred (K := K) (n' := m + 2) (by omega) G_E' hGE'_hom hGE'_irred
    set H_tu : MvPolynomial (Fin 3) Et :=
      planeSubst (fun i j => MvPolynomial.C (algebraMap K E (A' i j))) G_tu
    have hHE'_eq : MvPolynomial.map ι' H_tu =
        planeSubst (fun i j => algebraMap K E' (A' i j)) G_E' := by
      rw [planeSubst_map]
      rfl
    have hHE'_irred : Irreducible (MvPolynomial.map ι' H_tu) := hHE'_eq ▸ hA'_irred
    have hHE'_hom : (MvPolynomial.map ι' H_tu).IsHomogeneous 3 :=
      (planeSubst_isHomogeneous _ hGtu_hom).map ι'
    obtain ⟨rows, hdet_E'⟩ :=
      (ternary_cubic_irred_iff_minor _ hHE'_hom hHE'_irred.ne_zero).mp hHE'_irred
    set Δ : Et := ((ruppertMat8 H_tu).submatrix rows id).det
    have hΔ_ne : Δ ≠ 0 := by
      intro h0
      apply hdet_E'
      have heq : ((ruppertMat8 (MvPolynomial.map ι' H_tu)).submatrix rows id).det = ι' Δ := by
        rw [ruppertMat8_map]
        change (((ruppertMat8 H_tu).submatrix rows id).map ι').det =
          ι' ((ruppertMat8 H_tu).submatrix rows id).det
        exact (RingHom.map_det ι' _).symm
      rw [heq, h0, map_zero]
    -- Specialize `t` to `c : Fin (m + 3) → K` with `Δ(c) ≠ 0`.
    obtain ⟨c, hc⟩ := exists_eval_ne_zero_of_infinite (K := K) Δ hΔ_ne
    let eval_c : Et →+* E := MvPolynomial.eval (fun j => algebraMap K E (c j))
    let A : Fin (m + 4) → Fin 3 → K := fun i j =>
      if hi : i.val < m + 3 then A' ⟨i.val, hi⟩ j
      else ∑ r : Fin (m + 3), c r * A' r j
    refine ⟨A, ?_⟩
    have hspec_eq :
        planeSubst (fun i j => algebraMap K E (A i j)) G = MvPolynomial.map eval_c H_tu := by
      rw [show H_tu = planeSubst (fun i j => MvPolynomial.C (algebraMap K E (A' i j))) G_tu from rfl,
        hGtu_eq]
      have hcomp :
          (planeSubst (fun i j => algebraMap K E (A i j))).toRingHom =
            (MvPolynomial.map eval_c).comp
              ((planeSubst (fun i j => MvPolynomial.C (algebraMap K E (A' i j)))).toRingHom.comp
                (MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
                  (fun i : Fin (m + 4) =>
                    if hi : i.val < m + 3 then MvPolynomial.X ⟨i.val, hi⟩
                    else ∑ r : Fin (m + 3), MvPolynomial.C (MvPolynomial.X r) * MvPolynomial.X r))) := by
        apply MvPolynomial.ringHom_ext
        · intro e
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            planeSubst, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
            MvPolynomial.eval₂Hom_C, MvPolynomial.map_C]
          change MvPolynomial.C e = MvPolynomial.C (MvPolynomial.eval _ (MvPolynomial.C e))
          rw [MvPolynomial.eval_C]
        · intro i
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            planeSubst, MvPolynomial.aeval_X, MvPolynomial.eval₂Hom_X']
          split_ifs with hi
          · simp only [A, hi, dite_true, map_sum, map_mul, MvPolynomial.aeval_X,
              MvPolynomial.map_C, MvPolynomial.map_X]
            refine Finset.sum_congr rfl fun j _ => ?_
            change MvPolynomial.C (algebraMap K E (A' ⟨i.val, hi⟩ j)) * MvPolynomial.X j =
              MvPolynomial.C (MvPolynomial.eval _ (MvPolynomial.C (algebraMap K E (A' ⟨i.val, hi⟩ j)))) *
                MvPolynomial.X j
            rw [MvPolynomial.eval_C]
          · simp only [A, hi, dite_false, map_sum, map_mul, MvPolynomial.aeval_C,
              MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X,
              MvPolynomial.map_C, MvPolynomial.map_X, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            refine Finset.sum_congr rfl fun j _ => ?_
            have h1 : eval_c (MvPolynomial.X r) = algebraMap K E (c r) := MvPolynomial.eval_X r
            have h2 : eval_c (MvPolynomial.C (algebraMap K E (A' r j))) = algebraMap K E (A' r j) :=
              MvPolynomial.eval_C _
            rw [h1, h2]
            ring
      exact RingHom.congr_fun hcomp G
    rw [hspec_eq]
    have hspec_det : ((ruppertMat8 (MvPolynomial.map eval_c H_tu)).submatrix rows id).det ≠ 0 := by
      have heq : ((ruppertMat8 (MvPolynomial.map eval_c H_tu)).submatrix rows id).det = eval_c Δ := by
        rw [ruppertMat8_map]
        change (((ruppertMat8 H_tu).submatrix rows id).map eval_c).det =
          eval_c ((ruppertMat8 H_tu).submatrix rows id).det
        exact (RingHom.map_det eval_c _).symm
      rw [heq]
      exact hc
    have hspec_ne : MvPolynomial.map eval_c H_tu ≠ 0 := by
      intro h0
      apply hspec_det
      rw [h0]
      have hmat0 : ruppertMat8 (0 : MvPolynomial (Fin 3) E) = 0 := by
        ext ⟨p, q⟩ k; simp [ruppertMat8, ruppertPoly]
      rw [hmat0]
      simp
    have hspec_hom : (MvPolynomial.map eval_c H_tu).IsHomogeneous 3 :=
      (planeSubst_isHomogeneous _ hGtu_hom).map eval_c
    exact (ternary_cubic_irred_iff_minor _ hspec_hom hspec_ne).mpr ⟨rows, hspec_det⟩

end PlaneRestriction

/-! ## 4. Assembly of `cubic_specialization_bound` -/

/-- A univariate polynomial of degree `3` over an algebraically closed field is not irreducible. -/
private lemma not_irred_fin1_deg3 {E : Type} [Field E] [IsAlgClosed E]
    (P : MvPolynomial (Fin 1) E) (hdeg : P.totalDegree = 3) : ¬ Irreducible P := by
  intro hirr
  let e : MvPolynomial (Fin 1) E ≃ₐ[E] Polynomial E :=
    (MvPolynomial.finSuccEquiv E 0).trans
      (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv E (Fin 0)))
  have hirr_e : Irreducible (e P) :=
    (MulEquiv.irreducible_iff e.toRingEquiv.toMulEquiv).mpr hirr
  have hcoeff : ∀ (Q : MvPolynomial (Fin 1) E) (k : ℕ), (e Q).coeff k = Q.coeff (Finsupp.single 0 k) := by
    intro Q k
    induction Q using MvPolynomial.induction_on' with
    | monomial α c =>
      have hα : α = Finsupp.single 0 (α 0) :=
        Finsupp.ext fun i => by fin_cases i; simp
      rw [hα, MvPolynomial.coeff_monomial]
      conv_lhs =>
        rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_one]
      have heX : e (MvPolynomial.X 0) = Polynomial.X := by
        simp [e, MvPolynomial.finSuccEquiv_X_zero]
      rw [map_pow, heX, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
      simp only [Polynomial.algebraMap_eq, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hk : α 0 = k
      · subst hk; simp
      · have hne : Finsupp.single (0 : Fin 1) (α 0) ≠ Finsupp.single 0 k := by
          intro h; exact hk (by simpa using congrArg (fun f => f 0) h)
        simp [Ne.symm hk, hne]
    | add p q hp hq =>
      simp [map_add, hp, hq]
  have hP_ne : P ≠ 0 := hirr.ne_zero
  have hsupp_ne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP_ne
  obtain ⟨α, hα_mem, hα_max⟩ := Finset.exists_mem_eq_sup P.support hsupp_ne (fun s => s.sum fun _ k => k)
  have hα0 : α 0 = 3 := by
    have hsum : α.sum (fun _ k => k) = α 0 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_one]
    have : P.totalDegree = α.sum (fun _ k => k) := hα_max
    omega
  have hα_eq : α = Finsupp.single 0 3 :=
    Finsupp.ext fun i => by fin_cases i; simp [hα0]
  have hc3 : (e P).coeff 3 ≠ 0 := by
    rw [hcoeff P 3, ← hα_eq]
    exact MvPolynomial.mem_support_iff.mp hα_mem
  have hle3 : 3 ≤ (e P).natDegree := Polynomial.le_natDegree_of_ne_zero hc3
  have hdeg_ne : (e P).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hirr_e.ne_zero]
    intro h0
    have : (e P).natDegree = 0 := WithBot.coe_eq_coe.mp h0
    omega
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (e P) hdeg_ne
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  rcases hirr_e.isUnit_or_isUnit hq with hu1 | hu2
  · have hnd := Polynomial.natDegree_eq_zero_of_isUnit hu1
    rw [Polynomial.natDegree_X_sub_C] at hnd
    omega
  · have hnd := Polynomial.natDegree_eq_zero_of_isUnit hu2
    have hnd_eP : (e P).natDegree = 1 := by
      rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hu2.ne_zero,
        Polynomial.natDegree_X_sub_C, hnd]
    omega

/-- **Degree `m₀ = 3` Specialization Bound**: Same setup as `quad_specialization_bound`, now for
degree `3` in `v`: `H.card ≤ 10 * d` (completely independent of `n'`). -/
theorem cubic_specialization_bound {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {n n' d : ℕ} (hd : 3 ≤ d)
    (F : MvPolynomial (Fin n ⊕ Fin n') K)
    (hF_deg : F.totalDegree ≤ d)
    (hF_vdeg : (toFieldPoly (F := FractionRing (MvPolynomial (Fin n) K))
      (algebraMap (MvPolynomial (Fin n) K) _) F).totalDegree = 3)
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
      (toFieldPoly π_h F).totalDegree < 3 ∨ ¬ IsAbsIrreducible (toFieldPoly π_h F)) :
    H.card ≤ 10 * d := by
  -- Handle `n' = 0` and `n' = 1` (impossible for an absolutely irreducible degree-3 polynomial).
  have _ := hd
  match n' with
  | 0 =>
    exfalso
    have h0 : (toFieldPoly (F := FractionRing (MvPolynomial (Fin n) K))
        (algebraMap (MvPolynomial (Fin n) K) _) F).totalDegree = 0 := by
      rw [MvPolynomial.totalDegree]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun α _ => ?_)
      have hα : α = 0 := by ext i; exact Fin.elim0 i
      simp [hα]
    omega
  | 1 =>
    exfalso
    let F_frac := FractionRing (MvPolynomial (Fin n) K)
    let E := AlgebraicClosure F_frac
    set P_E := MvPolynomial.map (algebraMap F_frac E)
      (toFieldPoly (algebraMap (MvPolynomial (Fin n) K) F_frac) F)
    have hPE_deg : P_E.totalDegree = 3 := by
      rw [totalDegree_map_of_inj_spec _ (RingHom.injective _)]
      exact hF_vdeg
    exact not_irred_fin1_deg3 P_E hPE_deg hF_abs
  | n' + 2 =>
    set F_u := toPolyPolySpec F
    obtain ⟨α_top, hα_deg, hc_top_ne⟩ := exists_top_vcoeff_spec (by omega : 1 ≤ 3) F hF_vdeg
    set c_top : MvPolynomial (Fin n) K := F_u.coeff α_top
    have hc_top_deg : c_top.totalDegree ≤ d :=
      le_trans (totalDegree_coeff_toPolyPolySpec_le F α_top) hF_deg
    -- Homogenize `F_u` to degree 3 over `K[u]`.
    set Q_u : MvPolynomial (Fin (n' + 3)) (MvPolynomial (Fin n) K) := homogPoly 3 F_u
    have hQu_coeff_deg : ∀ β : Fin (n' + 3) →₀ ℕ, (Q_u.coeff β).totalDegree ≤ d := by
      intro β
      rw [coeff_homogPoly_eq]
      split_ifs
      · exact le_trans (totalDegree_coeff_toPolyPolySpec_le F _) hF_deg
      · simp
    -- Over `E = AlgebraicClosure (Frac(K[u]))`, `Q_E` is an irreducible homogeneous cubic.
    let F_frac := FractionRing (MvPolynomial (Fin n) K)
    let E := AlgebraicClosure F_frac
    let ι : MvPolynomial (Fin n) K →+* E :=
      (algebraMap F_frac E).comp (algebraMap (MvPolynomial (Fin n) K) F_frac)
    let _ : CharZero (MvPolynomial (Fin n) K) :=
      charZero_of_injective_ringHom (MvPolynomial.C_injective (Fin n) K)
    let _ : CharZero F_frac :=
      charZero_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial (Fin n) K) F_frac)
    let _ : CharZero E :=
      charZero_of_injective_algebraMap (RingHom.injective (algebraMap F_frac E))
    let _ : Algebra K E := RingHom.toAlgebra (ι.comp MvPolynomial.C)
    have hFE_deg : (MvPolynomial.map ι F_u).totalDegree = 3 := by
      have hmap : MvPolynomial.map ι F_u =
          MvPolynomial.map (algebraMap F_frac E)
            (toFieldPoly (algebraMap (MvPolynomial (Fin n) K) F_frac) F) := by
        rw [toFieldPoly_eq_map_toPolyPolySpec, MvPolynomial.map_map]
      rw [hmap, totalDegree_map_of_inj_spec _ (RingHom.injective _)]
      exact hF_vdeg
    have hFE_irred : Irreducible (MvPolynomial.map ι F_u) := by
      have hmap : MvPolynomial.map ι F_u =
          MvPolynomial.map (algebraMap F_frac E)
            (toFieldPoly (algebraMap (MvPolynomial (Fin n) K) F_frac) F) := by
        rw [toFieldPoly_eq_map_toPolyPolySpec, MvPolynomial.map_map]
      rw [hmap]; exact hF_abs
    have hQE_irred : Irreducible (MvPolynomial.map ι Q_u) := by
      rw [map_homogPoly]
      exact (irreducible_iff_homogPoly (by omega : 1 ≤ 3) hFE_deg).mp hFE_irred
    have hQE_hom : (MvPolynomial.map ι Q_u).IsHomogeneous 3 := by
      rw [map_homogPoly]
      exact homogPoly_isHomogeneous (le_of_eq hFE_deg)
    -- Find a constant `K`-linear 2-plane `A` keeping `Q_E` irreducible.
    obtain ⟨A, hPE_irred⟩ :=
      exists_const_plane_irred (K := K) (n' := n' + 2) (by omega)
        (MvPolynomial.map ι Q_u) hQE_hom hQE_irred
    set P_u : MvPolynomial (Fin 3) (MvPolynomial (Fin n) K) :=
      planeSubst (fun i j => MvPolynomial.C (A i j)) Q_u
    have hPE_eq : MvPolynomial.map ι P_u =
        planeSubst (fun i j => algebraMap K E (A i j)) (MvPolynomial.map ι Q_u) := by
      rw [planeSubst_map]
      rfl
    have hPE_irred' : Irreducible (MvPolynomial.map ι P_u) := hPE_eq ▸ hPE_irred
    have hPE_hom : (MvPolynomial.map ι P_u).IsHomogeneous 3 := by
      rw [hPE_eq]
      exact planeSubst_isHomogeneous _ hQE_hom
    obtain ⟨rows, hdet_E⟩ :=
      (ternary_cubic_irred_iff_minor _ hPE_hom hPE_irred'.ne_zero).mp hPE_irred'
    set Δ : MvPolynomial (Fin n) K := ((ruppertMat8 P_u).submatrix rows id).det
    have hΔ_ne : Δ ≠ 0 := by
      intro h0
      apply hdet_E
      have heq : ((ruppertMat8 (MvPolynomial.map ι P_u)).submatrix rows id).det = ι Δ := by
        rw [ruppertMat8_map]
        change (((ruppertMat8 P_u).submatrix rows id).map ι).det =
          ι ((ruppertMat8 P_u).submatrix rows id).det
        exact (RingHom.map_det ι _).symm
      rw [heq, h0, map_zero]
    have hPu_coeff_deg : ∀ α : Fin 3 →₀ ℕ, (P_u.coeff α).totalDegree ≤ d :=
      totalDegree_coeff_planeSubst_C_le A hQu_coeff_deg
    have hΔ_deg : Δ.totalDegree ≤ 8 * d :=
      totalDegree_det_le ((ruppertMat8 P_u).submatrix rows id)
        (fun i j => totalDegree_ruppertMat8_le P_u hPu_coeff_deg (rows i) j)
    -- Every `h ∈ H` divides `c_top * Δ`.
    have hH_dvd : ∀ h ∈ H, h ∣ c_top * Δ := by
      intro h hh
      by_contra hndvd
      have hP : (Ideal.span ({h} : Set _)).IsPrime :=
        (Ideal.span_singleton_prime (hH_irred h hh).1.ne_zero).mpr (hH_irred h hh).1.prime
      let R_h := MvPolynomial (Fin n) K ⧸ Ideal.span ({h} : Set _)
      let _ : IsDomain R_h := Ideal.Quotient.isDomain _
      let π_h : MvPolynomial (Fin n) K →+* FractionRing R_h :=
        (algebraMap R_h (FractionRing R_h)).comp (Ideal.Quotient.mk _)
      have hker : ∀ p : MvPolynomial (Fin n) K, π_h p = 0 ↔ h ∣ p := by
        intro p
        simp only [π_h, RingHom.comp_apply]
        rw [map_eq_zero_iff _ (IsFractionRing.injective R_h (FractionRing R_h)),
          Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      have hπ_top : π_h c_top ≠ 0 := fun h0 => hndvd (dvd_mul_of_dvd_left ((hker c_top).mp h0) Δ)
      have hπ_Δ : π_h Δ ≠ 0 := fun h0 => hndvd (dvd_mul_of_dvd_right ((hker Δ).mp h0) c_top)
      -- `toFieldPoly π_h F` has totalDegree = 3.
      have hvdeg_h : (toFieldPoly π_h F).totalDegree = 3 := by
        apply le_antisymm
        · rw [MvPolynomial.totalDegree]
          refine Finset.sup_le fun α hα => ?_
          by_contra hgt; push Not at hgt
          have h0 := coeff_toPolyPolySpec_eq_zero_of_vdeg_lt F hF_vdeg hgt
          have hne := MvPolynomial.mem_support_iff.mp hα
          rw [toFieldPoly_eq_map_toPolyPolySpec, MvPolynomial.coeff_map, h0, map_zero] at hne
          exact hne rfl
        · have hmem : α_top ∈ (toFieldPoly π_h F).support := by
            rw [MvPolynomial.mem_support_iff, toFieldPoly_eq_map_toPolyPolySpec,
              MvPolynomial.coeff_map]
            exact hπ_top
          rw [← hα_deg]
          exact Finset.le_sup (f := fun s => s.sum fun _ k => k) hmem
      -- Over `E_h := AlgebraicClosure (FractionRing R_h)`, `toFieldPoly π_h F` is irreducible.
      have habs_h : IsAbsIrreducible (toFieldPoly π_h F) := by
        let E_h := AlgebraicClosure (FractionRing R_h)
        let ι_h : MvPolynomial (Fin n) K →+* E_h := (algebraMap (FractionRing R_h) E_h).comp π_h
        have hchar0_R : CharZero R_h := by
          have hinj : Function.Injective
              ((Ideal.Quotient.mk (Ideal.span ({h} : Set _))).comp MvPolynomial.C) := by
            rw [injective_iff_map_eq_zero]
            intro c hc
            simp only [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
              Ideal.mem_span_singleton] at hc
            by_contra hc0
            have hu : IsUnit (MvPolynomial.C c : MvPolynomial (Fin n) K) :=
              (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C
            exact (hH_irred h hh).1.not_isUnit (isUnit_of_dvd_unit hc hu)
          exact charZero_of_injective_ringHom hinj
        have hchar0_frac : CharZero (FractionRing R_h) :=
          charZero_of_injective_algebraMap (IsFractionRing.injective R_h (FractionRing R_h))
        have hchar0_Eh : CharZero E_h :=
          charZero_of_injective_algebraMap (RingHom.injective (algebraMap (FractionRing R_h) E_h))
        have hdeg_Eh : (MvPolynomial.map ι_h F_u).totalDegree = 3 := by
          have hmap : MvPolynomial.map ι_h F_u =
              MvPolynomial.map (algebraMap (FractionRing R_h) E_h) (toFieldPoly π_h F) := by
            rw [toFieldPoly_eq_map_toPolyPolySpec, MvPolynomial.map_map]
          rw [hmap, totalDegree_map_of_inj_spec _ (RingHom.injective _), hvdeg_h]
        have hQE_hom_h : (MvPolynomial.map ι_h Q_u).IsHomogeneous 3 := by
          rw [map_homogPoly]; exact homogPoly_isHomogeneous (le_of_eq hdeg_Eh)
        have hPE_eq_h : MvPolynomial.map ι_h P_u =
            planeSubst (fun i j => ι_h (MvPolynomial.C (A i j))) (MvPolynomial.map ι_h Q_u) :=
          planeSubst_map ι_h _ Q_u
        have hPE_hom_h : (MvPolynomial.map ι_h P_u).IsHomogeneous 3 := by
          rw [hPE_eq_h]
          exact planeSubst_isHomogeneous _ hQE_hom_h
        have hdet_Eh : ((ruppertMat8 (MvPolynomial.map ι_h P_u)).submatrix rows id).det ≠ 0 := by
          have heq : ((ruppertMat8 (MvPolynomial.map ι_h P_u)).submatrix rows id).det = ι_h Δ := by
            rw [ruppertMat8_map]
            change (((ruppertMat8 P_u).submatrix rows id).map ι_h).det =
              ι_h ((ruppertMat8 P_u).submatrix rows id).det
            exact (RingHom.map_det ι_h _).symm
          rw [heq]
          change (algebraMap (FractionRing R_h) E_h) (π_h Δ) ≠ 0
          exact (map_ne_zero_iff _ (RingHom.injective _)).mpr hπ_Δ
        have hPE_ne_h : MvPolynomial.map ι_h P_u ≠ 0 := by
          intro h0
          apply hdet_Eh
          rw [h0]
          have hmat0 : ruppertMat8 (0 : MvPolynomial (Fin 3) E_h) = 0 := by
            ext ⟨p, q⟩ k; simp [ruppertMat8, ruppertPoly]
          rw [hmat0]
          simp
        have hPE_irred_h : Irreducible (MvPolynomial.map ι_h P_u) :=
          (ternary_cubic_irred_iff_minor _ hPE_hom_h hPE_ne_h).mpr ⟨rows, hdet_Eh⟩
        rw [hPE_eq_h] at hPE_irred_h
        have hQE_irred_h : Irreducible (MvPolynomial.map ι_h Q_u) :=
          irreducible_of_planeSubst_irreducible _ hQE_hom_h hPE_irred_h
        rw [map_homogPoly] at hQE_irred_h
        have hFE_irred_h := (irreducible_iff_homogPoly (by omega : 1 ≤ 3) hdeg_Eh).mpr hQE_irred_h
        have hmap : MvPolynomial.map ι_h F_u =
            MvPolynomial.map (algebraMap (FractionRing R_h) E_h) (toFieldPoly π_h F) := by
          rw [toFieldPoly_eq_map_toPolyPolySpec, MvPolynomial.map_map]
        change Irreducible
          (MvPolynomial.map (algebraMap (FractionRing R_h) E_h) (toFieldPoly π_h F))
        rwa [← hmap]
      rcases hH_bad h hh with hlt | hred
      · exact absurd hlt (by change ¬ (toFieldPoly π_h F).totalDegree < 3; omega)
      · exact hred habs_h
    have hcard :=
      card_le_totalDegree_of_dvd (mul_ne_zero hc_top_ne hΔ_ne) H hH_irred hH_nonassoc hH_dvd
    have hprod_deg : (c_top * Δ).totalDegree ≤ 9 * d := by
      have := MvPolynomial.totalDegree_mul c_top Δ
      omega
    omega

end Depth4RankBound
