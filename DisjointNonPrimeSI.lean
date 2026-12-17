module

public import Defs
public import Common
public import DisjointBlocks
public import CubicIrred
public import CubicSpec
public import NonPrimeBound
public import DisjointNonPrime
public import DisjointNonPrimeSII
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# DisjointNonPrimeSI: Theorem 6.6 `S_I` Bound & Assembly (`2 ≤ d ≤ 3`)

Formalizes the `S_I` half (`disjoint_block_nonprime_SI`: `S_I.card ≤ 2 + 10 * d`) via weighted
dehomogenization, `DisjointNonPrime.exists_absIrred_block_split`, and the degree `2`/`3`
specialization bounds (`CubicIrred.quad_specialization_bound`,
`CubicSpec.cubic_specialization_bound`), and combines with `DisjointNonPrimeSII` to prove
`disjoint_block_nonprime_bound` (`S_bad.card ≤ cIB d = 20 * d ^ 2`).
-/

@[expose] public section

namespace Depth4RankBound

/-! ## 1. `y`-Degree Helpers & Degree-1 Irreducibility -/

/-- Any polynomial of total degree `1` over a field is irreducible. -/
private lemma irreducible_of_totalDegree_eq_one {F : Type*} [Field F] {r : ℕ}
    {f : MvPolynomial (Fin r) F} (hf : f.totalDegree = 1) :
    Irreducible f := by
  have hf0 : f ≠ 0 := by
    intro h0; simp [h0] at hf
  have hnu : ¬ IsUnit f := by
    intro hu
    obtain ⟨c, _, rfl⟩ := mvPoly_isUnit_iff_eq_C.mp hu
    simp at hf
  refine ⟨hnu, fun a b hab => ?_⟩
  have ha0 : a ≠ 0 := by rintro rfl; simp at hab; exact hf0 hab
  have hb0 : b ≠ 0 := by rintro rfl; simp at hab; exact hf0 hab
  have hdeg : a.totalDegree + b.totalDegree = 1 := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0, ← hab, hf]
  have h0 : a.totalDegree = 0 ∨ b.totalDegree = 0 := by omega
  rcases h0 with ha | hb
  · left
    rw [mvPoly_isUnit_iff_eq_C]
    have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ha
    refine ⟨a.coeff 0, ?_, hc⟩
    intro hc0; rw [hc0, map_zero] at hc; exact ha0 hc
  · right
    rw [mvPoly_isUnit_iff_eq_C]
    have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hb
    refine ⟨b.coeff 0, ?_, hc⟩
    intro hc0; rw [hc0, map_zero] at hc; exact hb0 hc

/-- `sumAlgEquiv` after `rename sumComm` agrees with `eval₂Hom`. -/
private lemma sumAlgEquiv_comm_eq_eval₂Hom {K : Type} [Field K] {ιA : Type} {r : ℕ}
    (P : MvPolynomial (ιA ⊕ Fin r) K) :
    (MvPolynomial.sumAlgEquiv K (Fin r) ιA)
        (MvPolynomial.rename (Equiv.sumComm ιA (Fin r)) P) =
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
        (fun x : ιA ⊕ Fin r => match x with
          | Sum.inl v => MvPolynomial.C (MvPolynomial.X v)
          | Sum.inr j => MvPolynomial.X j) P := by
  have h : ((MvPolynomial.sumAlgEquiv K (Fin r) ιA).toRingHom.comp
        (MvPolynomial.rename (Equiv.sumComm ιA (Fin r))).toRingHom) =
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
        (fun x : ιA ⊕ Fin r => match x with
          | Sum.inl v => MvPolynomial.C (MvPolynomial.X v)
          | Sum.inr j => MvPolynomial.X j) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change (MvPolynomial.sumRingEquiv (R := K) (S₁ := Fin r) (S₂ := ιA))
        (MvPolynomial.rename (Equiv.sumComm ιA (Fin r)) (MvPolynomial.C c)) = _
      rw [MvPolynomial.rename_C, MvPolynomial.sumRingEquiv_C]
      simp
    · intro x
      change (MvPolynomial.sumRingEquiv (R := K) (S₁ := Fin r) (S₂ := ιA))
        (MvPolynomial.rename (Equiv.sumComm ιA (Fin r)) (MvPolynomial.X x)) = _
      rw [MvPolynomial.rename_X]
      cases x with
      | inl v =>
        simp [MvPolynomial.sumRingEquiv_X_inr]
      | inr j =>
        simp [MvPolynomial.sumRingEquiv_X_inl]
  exact RingHom.congr_fun h P

/-- Coefficient extraction for `(sumAlgEquiv K (Fin r) ιA) (rename (Equiv.sumComm _ _) P)`. -/
private lemma coeff_coeff_sumAlgEquiv_comm {K : Type} [Field K] {ιA : Type} {r : ℕ}
    (P : MvPolynomial (ιA ⊕ Fin r) K) (e : Fin r →₀ ℕ) (a : ιA →₀ ℕ) :
    (((MvPolynomial.sumAlgEquiv K (Fin r) ιA)
        (MvPolynomial.rename (Equiv.sumComm ιA (Fin r)) P)).coeff e).coeff a =
      P.coeff (a.mapDomain Sum.inl + e.mapDomain Sum.inr) := by
  classical
  rw [sumAlgEquiv_comm_eq_eval₂Hom]
  have hinl : ∀ (γ : ιA →₀ ℕ) (v : ιA),
      (γ.mapDomain Sum.inl : ιA ⊕ Fin r →₀ ℕ) (Sum.inl v) = γ v := by
    intro γ v
    induction γ using Finsupp.induction with
    | zero => simp
    | single_add w k γ' _ _ ih =>
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply, Finsupp.add_apply, ih]
      simp [Finsupp.single_apply]
  have hinr : ∀ (γ : Fin r →₀ ℕ) (j : Fin r),
      (γ.mapDomain Sum.inr : ιA ⊕ Fin r →₀ ℕ) (Sum.inr j) = γ j := by
    intro γ j
    induction γ using Finsupp.induction with
    | zero => simp
    | single_add i k γ' _ _ ih =>
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply, Finsupp.add_apply, ih]
      simp [Finsupp.single_apply]
  have hinl_nr : ∀ (γ : ιA →₀ ℕ) (j : Fin r),
      (γ.mapDomain Sum.inl : ιA ⊕ Fin r →₀ ℕ) (Sum.inr j) = 0 := by
    intro γ j
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨_, h⟩; exact Sum.inl_ne_inr h
  have hinr_nl : ∀ (γ : Fin r →₀ ℕ) (v : ιA),
      (γ.mapDomain Sum.inr : ιA ⊕ Fin r →₀ ℕ) (Sum.inl v) = 0 := by
    intro γ v
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨_, h⟩; exact Sum.inr_ne_inl h
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    have h1 : MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
        (fun x : ιA ⊕ Fin r => match x with
          | Sum.inl v => MvPolynomial.C (MvPolynomial.X v)
          | Sum.inr j => MvPolynomial.X j) (MvPolynomial.monomial d c) =
        MvPolynomial.monomial (d.comapDomain Sum.inr Sum.inr_injective.injOn)
          (MvPolynomial.monomial (d.comapDomain Sum.inl Sum.inl_injective.injOn) c) := by
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
      have hprod : MvPolynomial.eval₂Hom (MvPolynomial.C.comp (MvPolynomial.C : K →+* MvPolynomial ιA K))
          (fun x : ιA ⊕ Fin r => match x with
            | Sum.inl v => MvPolynomial.C (MvPolynomial.X v)
            | Sum.inr j => MvPolynomial.X j) (d.prod fun n k => MvPolynomial.X n ^ k) =
          MvPolynomial.C ((d.comapDomain Sum.inl Sum.inl_injective.injOn).prod fun n k => MvPolynomial.X n ^ k) *
            ((d.comapDomain Sum.inr Sum.inr_injective.injOn).prod fun n k => MvPolynomial.X n ^ k) := by
        induction d using Finsupp.induction with
        | zero => simp
        | single_add x k d' hx hk ih =>
          rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
            Finsupp.prod_single_index (pow_zero (MvPolynomial.X x)), map_mul, map_pow,
            MvPolynomial.eval₂Hom_X', ih]
          cases x with
          | inl v =>
            have hcl : (Finsupp.single (Sum.inl v : ιA ⊕ Fin r) k + d').comapDomain Sum.inl Sum.inl_injective.injOn =
                Finsupp.single v k + d'.comapDomain Sum.inl Sum.inl_injective.injOn := by
              ext w; simp [Finsupp.single_apply]
            have hcr : (Finsupp.single (Sum.inl v : ιA ⊕ Fin r) k + d').comapDomain Sum.inr Sum.inr_injective.injOn =
                d'.comapDomain Sum.inr Sum.inr_injective.injOn := by
              ext j; simp [Finsupp.single_apply]
            rw [hcl, hcr, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
              Finsupp.prod_single_index (pow_zero (MvPolynomial.X v)), map_mul, map_pow]
            ring
          | inr j =>
            have hcl : (Finsupp.single (Sum.inr j : ιA ⊕ Fin r) k + d').comapDomain Sum.inl Sum.inl_injective.injOn =
                d'.comapDomain Sum.inl Sum.inl_injective.injOn := by
              ext w; simp [Finsupp.single_apply]
            have hcr : (Finsupp.single (Sum.inr j : ιA ⊕ Fin r) k + d').comapDomain Sum.inr Sum.inr_injective.injOn =
                Finsupp.single j k + d'.comapDomain Sum.inr Sum.inr_injective.injOn := by
              ext i; simp [Finsupp.single_apply]
            rw [hcl, hcr, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
              Finsupp.prod_single_index (pow_zero (MvPolynomial.X j))]
            ring
      rw [hprod, MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul]
      ring
    rw [h1, MvPolynomial.coeff_monomial]
    have hiff : (d.comapDomain Sum.inr Sum.inr_injective.injOn = e ∧
        d.comapDomain Sum.inl Sum.inl_injective.injOn = a) ↔
        d = a.mapDomain Sum.inl + e.mapDomain Sum.inr := by
      constructor
      · rintro ⟨he, ha⟩
        ext x; cases x with
        | inl v =>
          have hv := congrArg (fun f => f v) ha
          simpa [hinl, hinr_nl] using hv
        | inr j =>
          have hj := congrArg (fun f => f j) he
          simpa [hinr, hinl_nr] using hj
      · rintro rfl
        constructor
        · ext j; simp [hinr, hinl_nr]
        · ext v; simp [hinl, hinr_nl]
    split_ifs with h1e
    · rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      split_ifs with h1a h2 h2
      · rfl
      · exact absurd (hiff.mp ⟨h1e, h1a⟩) h2
      · exact absurd (hiff.mpr h2).2 h1a
      · rfl
    · rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_monomial]
      split_ifs with h2
      · exact absurd (hiff.mpr h2).1 h1e
      · rfl
  | add p q hp hq =>
    rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
      MvPolynomial.coeff_add, hp, hq]

/-- Weight splitting on a sum domain `ιA ⊕ Fin r`. -/
private lemma weight_sum_split {ιA : Type} {r : ℕ} (wA : ιA → ℕ) (wy : Fin r → ℕ)
    (a : ιA →₀ ℕ) (e : Fin r →₀ ℕ) :
    Finsupp.weight (Sum.elim wA wy) (a.mapDomain Sum.inl + e.mapDomain Sum.inr) =
      Finsupp.weight wA a + Finsupp.weight wy e := by
  rw [map_add (Finsupp.weight (Sum.elim wA wy))]
  congr 1
  · induction a using Finsupp.induction with
    | zero => simp
    | single_add v k a' _ _ ih =>
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add, map_add, ih]
      congr 1
      simp [Finsupp.weight_apply, Finsupp.sum_single_index]
  · induction e using Finsupp.induction with
    | zero => simp
    | single_add j k e' _ _ ih =>
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add, map_add, ih]
      congr 1
      simp [Finsupp.weight_apply, Finsupp.sum_single_index]

/-- `y`-degree bounds and preservation in `K_s[y]` for `P`. -/
private lemma dnpPolyKs_totalDegree_eq {K : Type} [Field K]
    {β d m r : ℕ} (hmd : m ≤ d)
    (sz : Fin β → ℕ)
    (wA : Option (Σ s : Fin β, Fin (sz s)) → ℕ)
    (wy : Fin r → ℕ) (hwy_pos : ∀ j, 1 ≤ wy j ∧ wy j < d)
    (H : Fin β → MvPolynomial (Option (Σ s : Fin β, Fin (sz s))) K)
    (hH_hom : ∀ s, (H s).IsWeightedHomogeneous wA d)
    (hH_irred : ∀ s, Irreducible (H s))
    (P : MvPolynomial (Option (Σ s : Fin β, Fin (sz s)) ⊕ Fin r) K)
    (hP_hom : P.IsWeightedHomogeneous (Sum.elim wA wy) m)
    (hP_notA : ∃ j : Fin r, Sum.inr j ∈ P.vars) :
    let P_A := (MvPolynomial.sumAlgEquiv K (Fin r) (Option (Σ t : Fin β, Fin (sz t))))
      (MvPolynomial.rename (Equiv.sumComm _ _) P)
    1 ≤ P_A.totalDegree ∧ P_A.totalDegree ≤ m ∧
      ∀ s : Fin β, (dnpPolyKs sz H hH_irred P s).totalDegree = P_A.totalDegree := by
  classical
  set P_A := (MvPolynomial.sumAlgEquiv K (Fin r) (Option (Σ t : Fin β, Fin (sz t))))
    (MvPolynomial.rename (Equiv.sumComm _ _) P)
  have hsum_le_wt : ∀ e : Fin r →₀ ℕ, e.sum (fun _ k => k) ≤ Finsupp.weight wy e := by
    intro e
    rw [Finsupp.weight_apply]
    refine Finsupp.sum_le_sum fun j _ => ?_
    have hj := (hwy_pos j).1
    rw [smul_eq_mul]
    exact Nat.le_mul_of_pos_right (e j) (by omega)
  have hcoeff_hom : ∀ e ∈ P_A.support,
      Finsupp.weight wy e ≤ m ∧
      (P_A.coeff e).IsWeightedHomogeneous wA (m - Finsupp.weight wy e) := by
    intro e he
    have hce_ne : P_A.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    obtain ⟨a₀, ha₀⟩ := MvPolynomial.support_nonempty.mpr hce_ne
    have hP_ne : P.coeff (a₀.mapDomain Sum.inl + e.mapDomain Sum.inr) ≠ 0 := by
      rw [← coeff_coeff_sumAlgEquiv_comm]
      exact MvPolynomial.mem_support_iff.mp ha₀
    have hwt0 : Finsupp.weight (Sum.elim wA wy) (a₀.mapDomain Sum.inl + e.mapDomain Sum.inr) = m :=
      hP_hom hP_ne
    rw [weight_sum_split] at hwt0
    refine ⟨by omega, ?_⟩
    intro a ha
    have hP_a : P.coeff (a.mapDomain Sum.inl + e.mapDomain Sum.inr) ≠ 0 := by
      rw [← coeff_coeff_sumAlgEquiv_comm]; exact ha
    have hwta := hP_hom hP_a
    rw [weight_sum_split] at hwta
    omega
  have hdeg_le : P_A.totalDegree ≤ m := by
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun e he => ?_
    exact le_trans (hsum_le_wt e) (hcoeff_hom e he).1
  have hdeg_ge : 1 ≤ P_A.totalDegree := by
    rcases hP_notA with ⟨j, hj⟩
    rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.mem_degrees] at hj
    rcases hj with ⟨d₀, hd₀, hdj⟩
    set e₀ := d₀.comapDomain Sum.inr Sum.inr_injective.injOn
    set a₀ := d₀.comapDomain Sum.inl Sum.inl_injective.injOn
    have hd₀_eq : a₀.mapDomain Sum.inl + e₀.mapDomain Sum.inr = d₀ := by
      have hinl : ∀ (γ : Option (Σ t : Fin β, Fin (sz t)) →₀ ℕ) (v : Option (Σ t : Fin β, Fin (sz t))),
          (γ.mapDomain Sum.inl : Option (Σ t : Fin β, Fin (sz t)) ⊕ Fin r →₀ ℕ) (Sum.inl v) = γ v := by
        intro γ v
        induction γ using Finsupp.induction with
        | zero => simp
        | single_add w k γ' _ _ ih =>
          rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply, Finsupp.add_apply, ih]
          simp [Finsupp.single_apply]
      have hinr : ∀ (γ : Fin r →₀ ℕ) (i : Fin r),
          (γ.mapDomain Sum.inr : Option (Σ t : Fin β, Fin (sz t)) ⊕ Fin r →₀ ℕ) (Sum.inr i) = γ i := by
        intro γ i
        induction γ using Finsupp.induction with
        | zero => simp
        | single_add i' k γ' _ _ ih =>
          rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply, Finsupp.add_apply, ih]
          simp [Finsupp.single_apply]
      ext x; cases x with
      | inl v =>
        rw [Finsupp.add_apply, hinl]
        have h0 : (e₀.mapDomain Sum.inr : Option (Σ t : Fin β, Fin (sz t)) ⊕ Fin r →₀ ℕ) (Sum.inl v) = 0 := by
          rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨_, h⟩; exact Sum.inr_ne_inl h
        rw [h0, add_zero]; rfl
      | inr i =>
        rw [Finsupp.add_apply, hinr]
        have h0 : (a₀.mapDomain Sum.inl : Option (Σ t : Fin β, Fin (sz t)) ⊕ Fin r →₀ ℕ) (Sum.inr i) = 0 := by
          rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨_, h⟩; exact Sum.inl_ne_inr h
        rw [h0, zero_add]; rfl
    have hce0 : (P_A.coeff e₀).coeff a₀ ≠ 0 := by
      rw [coeff_coeff_sumAlgEquiv_comm, hd₀_eq]
      exact hd₀
    have he0_mem : e₀ ∈ P_A.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0; simp [h0] at hce0
    have hj_pos : 1 ≤ e₀ j := by
      have : e₀ j ≠ 0 := by
        simpa [e₀, Finsupp.mem_support_iff] using hdj
      omega
    have hsum_pos : 1 ≤ e₀.sum (fun _ k => k) := by
      calc 1 ≤ e₀ j := hj_pos
        _ ≤ e₀.sum (fun _ k => k) :=
          Finset.single_le_sum (f := fun i => e₀ i) (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr (by omega))
    exact le_trans hsum_pos (Finset.le_sup (f := fun e => e.sum fun _ k => k) he0_mem)
  refine ⟨hdeg_ge, hdeg_le, fun s => ?_⟩
  let R_s := MvPolynomial (Option (Σ t : Fin β, Fin (sz t))) K ⧸ Ideal.span ({H s} : Set _)
  haveI : (Ideal.span ({H s} : Set _)).IsPrime :=
    (Ideal.span_singleton_prime (hH_irred s).ne_zero).mpr (hH_irred s).prime
  haveI : IsDomain R_s := Ideal.Quotient.isDomain _
  set π_s : MvPolynomial (Option (Σ t : Fin β, Fin (sz t))) K →+* FractionRing R_s :=
    (algebraMap R_s (FractionRing R_s)).comp (Ideal.Quotient.mk _)
  have hKs_eq : dnpPolyKs sz H hH_irred P s = MvPolynomial.map π_s P_A := by
    simp only [dnpPolyKs, dnpPolyRs, P_A, π_s, MvPolynomial.map_map]
    rfl
  rw [hKs_eq]
  apply le_antisymm
  · rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun e he => ?_
    have he_mem : e ∈ P_A.support := by
      rw [MvPolynomial.mem_support_iff] at he ⊢
      rw [MvPolynomial.coeff_map] at he
      intro h0; rw [h0, map_zero] at he; exact he rfl
    exact Finset.le_sup (f := fun e => e.sum fun _ k => k) he_mem
  · -- Pick `e ∈ P_A.support` achieving `P_A.totalDegree ≥ 1`
    have hPA_ne : P_A ≠ 0 := by
      intro h0; simp [h0] at hdeg_ge
    obtain ⟨e, he, hde⟩ := Finset.exists_mem_eq_sup P_A.support
      (MvPolynomial.support_nonempty.mpr hPA_ne) (fun e => e.sum fun _ k => k)
    have hde_pos : 1 ≤ e.sum (fun _ k => k) := by
      rw [← hde]; exact hdeg_ge
    have hwt_pos : 1 ≤ Finsupp.weight wy e := le_trans hde_pos (hsum_le_wt e)
    have hce_hom := (hcoeff_hom e he).2
    have hce_ne : P_A.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    have hndvd : ¬ H s ∣ P_A.coeff e := by
      rintro ⟨Q, hQ⟩
      obtain ⟨a, ha⟩ := MvPolynomial.support_nonempty.mpr hce_ne
      have ha_wt : Finsupp.weight wA a = m - Finsupp.weight wy e :=
        hce_hom (MvPolynomial.mem_support_iff.mp ha)
      have ha_lt : Finsupp.weight wA a < d := by omega
      have hzero : (Q * H s).coeff a = 0 :=
        coeff_mul_eq_zero_of_isWeightedHomog (hH_hom s) ha_lt
      rw [mul_comm, ← hQ] at hzero
      exact MvPolynomial.mem_support_iff.mp ha hzero
    have hπ_ne : π_s (P_A.coeff e) ≠ 0 := by
      intro h0
      have hmk0 : Ideal.Quotient.mk (Ideal.span ({H s} : Set _)) (P_A.coeff e) = 0 :=
        IsFractionRing.injective R_s (FractionRing R_s) (by simpa [π_s] using h0)
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hmk0
      exact hndvd hmk0
    have he_mem : e ∈ (MvPolynomial.map π_s P_A).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
      exact hπ_ne
    rw [MvPolynomial.totalDegree, hde]
    exact Finset.le_sup (f := fun e => e.sum fun _ k => k) he_mem

/-! ## 2. Weighted Dehomogenization Isomorphism & Reducibility Transfer -/

/-- If `H` is irreducible, weighted-homogeneous of weight `d ≥ 2`, `w none = 1`, `¬ X none ∣ H`,
and `q` is weighted-homogeneous of weight `k` with `dehomog H ∣ dehomog q`, then `H ∣ q`. -/
private lemma dvd_of_dehomog_dvd_isWeightedHomog {K : Type} [Field K] {τ : Type}
    {w : Option τ → ℕ} (hw_z : w none = 1) {d k : ℕ} (hd : 2 ≤ d)
    {H q : MvPolynomial (Option τ) K}
    (hH_hom : H.IsWeightedHomogeneous w d) (hH_irred : Irreducible H)
    (hq_hom : q.IsWeightedHomogeneous w k)
    (hdvd : dehomog H ∣ dehomog q) :
    H ∣ q := by
  classical
  rcases hdvd with ⟨g, hg⟩
  let G := weightedHomog w g
  let dg := g.support.sup (fun e => Finsupp.weight (w ∘ some) e)
  have hG_hom : G.IsWeightedHomogeneous w dg := weightedHomog_isWeightedHomog hw_z g
  have hHG_hom : (H * G).IsWeightedHomogeneous w (d + dg) := hH_hom.mul hG_hom
  have hde_eq : dehomog (H * G) = dehomog q := by
    rw [map_mul, dehomog_weightedHomog, hg]
  have hX1 : dehomog (MvPolynomial.X none : MvPolynomial (Option τ) K) = 1 := by simp [dehomog]
  by_cases hle : k ≤ d + dg
  · have hX : ((MvPolynomial.X none : MvPolynomial (Option τ) K) ^ (d + dg - k)).IsWeightedHomogeneous w (d + dg - k) := by
      simpa [hw_z] using (MvPolynomial.isWeightedHomogeneous_X K w none).pow (d + dg - k)
    have h1 : (q * MvPolynomial.X none ^ (d + dg - k)).IsWeightedHomogeneous w (d + dg) := by
      have := hq_hom.mul hX
      rwa [Nat.add_sub_of_le hle] at this
    have hdiff := h1.sub hHG_hom
    have hde0 : dehomog (q * MvPolynomial.X none ^ (d + dg - k) - H * G) = 0 := by
      rw [map_sub, map_mul, map_pow, hX1, one_pow, mul_one, hde_eq, sub_self]
    have heq : q * MvPolynomial.X none ^ (d + dg - k) = H * G :=
      sub_eq_zero.mp ((dehomog_eq_zero_iff_of_isWeightedHomog hw_z hdiff).mp hde0)
    have hprime : Prime H := UniqueFactorizationMonoid.irreducible_iff_prime.mp hH_irred
    have hH_ndvd_X : ¬ H ∣ MvPolynomial.X none := by
      rintro ⟨Q, hQ⟩
      have h0 : (Q * H).coeff (Finsupp.single none 1) = 0 := by
        refine coeff_mul_eq_zero_of_isWeightedHomog hH_hom ?_
        rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), smul_eq_mul, hw_z, mul_one]
        omega
      rw [mul_comm, ← hQ, MvPolynomial.coeff_X] at h0
      simp at h0
    have hdvd_prod : H ∣ q * MvPolynomial.X none ^ (d + dg - k) := ⟨G, heq⟩
    rcases hprime.dvd_or_dvd hdvd_prod with hHq | hHXpow
    · exact hHq
    · exact absurd (hprime.dvd_of_dvd_pow hHXpow) hH_ndvd_X
  · have hX : ((MvPolynomial.X none : MvPolynomial (Option τ) K) ^ (k - (d + dg))).IsWeightedHomogeneous w (k - (d + dg)) := by
      simpa [hw_z] using (MvPolynomial.isWeightedHomogeneous_X K w none).pow (k - (d + dg))
    have h1 : (H * G * MvPolynomial.X none ^ (k - (d + dg))).IsWeightedHomogeneous w k := by
      have := hHG_hom.mul hX
      rwa [Nat.add_sub_of_le (by omega)] at this
    have hdiff := hq_hom.sub h1
    have hde0 : dehomog (q - H * G * MvPolynomial.X none ^ (k - (d + dg))) = 0 := by
      rw [map_sub, map_mul, map_pow, hX1, one_pow, mul_one, hde_eq, sub_self]
    have heq : q = H * G * MvPolynomial.X none ^ (k - (d + dg)) :=
      sub_eq_zero.mp ((dehomog_eq_zero_iff_of_isWeightedHomog hw_z hdiff).mp hde0)
    exact ⟨G * MvPolynomial.X none ^ (k - (d + dg)), by rw [heq, mul_assoc]⟩

/-- Equivalence `Option ((Σ t, Fin (sz t)) ⊕ Fin r) ≃ Option (Σ t, Fin (sz t)) ⊕ Fin r`
isolating `z₁ = Sum.inl none` as `none`. -/
private def dnpOptEquiv {β r : ℕ} (sz : Fin β → ℕ) :
    Option ((Σ t : Fin β, Fin (sz t)) ⊕ Fin r) ≃
      Option (Σ t : Fin β, Fin (sz t)) ⊕ Fin r where
  toFun
    | none => Sum.inl none
    | some (Sum.inl p) => Sum.inl (some p)
    | some (Sum.inr j) => Sum.inr j
  invFun
    | Sum.inl none => none
    | Sum.inl (some p) => some (Sum.inl p)
    | Sum.inr j => some (Sum.inr j)
  left_inv x := by rcases x with _ | (p | j) <;> rfl
  right_inv x := by rcases x with (_ | p) | j <;> rfl

/-- Forward map `K[Option σ] →+* Polynomial F` sending `none ↦ X` and
`some p ↦ C (π (X p)) * X ^ (w (some p))`. -/
private noncomputable def dehomogFwdPoly {K F : Type} [Field K] [Field F] {σ : Type}
    (w : Option σ → ℕ) (π : MvPolynomial σ K →+* F) :
    MvPolynomial (Option σ) K →+* Polynomial F :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (π.comp MvPolynomial.C))
    (fun v => match v with
      | none => Polynomial.X
      | some p => Polynomial.C (π (MvPolynomial.X p)) * Polynomial.X ^ (w (some p)))

private lemma dehomogFwdPoly_monomial {K F : Type} [Field K] [Field F] {σ : Type}
    {w : Option σ → ℕ} (hw_z : w none = 1) (π : MvPolynomial σ K →+* F)
    (e : Option σ →₀ ℕ) (c : K) :
    dehomogFwdPoly w π (MvPolynomial.monomial e c) =
      Polynomial.C (π (dehomog (MvPolynomial.monomial e c))) *
        Polynomial.X ^ (Finsupp.weight w e) := by
  classical
  rw [dehomog_monomial, MvPolynomial.monomial_eq, MvPolynomial.monomial_eq,
    map_mul, map_mul, map_mul, dehomogFwdPoly, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
    RingHom.comp_apply]
  have hprod : dehomogFwdPoly w π (e.prod fun n k => MvPolynomial.X n ^ k) =
      Polynomial.C (π ((e.comapDomain some (Option.some_injective σ).injOn).prod
        fun n k => MvPolynomial.X n ^ k)) * Polynomial.X ^ (Finsupp.weight w e) := by
    induction e using Finsupp.induction with
    | zero => simp
    | single_add v k e' _ _ ih =>
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        Finsupp.prod_single_index (pow_zero (MvPolynomial.X v)), map_mul, map_pow, ih,
        map_add (Finsupp.weight w), pow_add]
      have hwt_single : Finsupp.weight w (Finsupp.single v k) = k * w v := by
        rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), smul_eq_mul]
      rw [hwt_single]
      cases v with
      | none =>
        have hXv : dehomogFwdPoly w π (MvPolynomial.X none) = Polynomial.X := by
          simp [dehomogFwdPoly]
        have hc : (Finsupp.single (none : Option σ) k + e').comapDomain some
            (Option.some_injective σ).injOn =
            e'.comapDomain some (Option.some_injective σ).injOn := by
          ext p; simp [Finsupp.single_apply]
        rw [hXv, hc, hw_z, mul_one]; ring
      | some p =>
        have hXv : dehomogFwdPoly w π (MvPolynomial.X (some p)) =
            Polynomial.C (π (MvPolynomial.X p)) * Polynomial.X ^ (w (some p)) := by
          simp [dehomogFwdPoly]
        have hc : (Finsupp.single (some p : Option σ) k + e').comapDomain some
            (Option.some_injective σ).injOn =
            Finsupp.single p k + e'.comapDomain some (Option.some_injective σ).injOn := by
          ext q; simp [Finsupp.single_apply]
        rw [hXv, hc, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
          Finsupp.prod_single_index (pow_zero (MvPolynomial.X p)), map_mul, map_mul, map_pow,
          map_pow, mul_pow, ← pow_mul, mul_comm (w (some p)) k]
        ring
  change _ * dehomogFwdPoly w π (e.prod fun n k => MvPolynomial.X n ^ k) = _
  rw [hprod]; ring

private lemma dehomogFwdPoly_hom {K F : Type} [Field K] [Field F] {σ : Type}
    {w : Option σ → ℕ} (hw_z : w none = 1) (π : MvPolynomial σ K →+* F)
    {k : ℕ} {G : MvPolynomial (Option σ) K} (hG : G.IsWeightedHomogeneous w k) :
    dehomogFwdPoly w π G = Polynomial.C (π (dehomog G)) * Polynomial.X ^ k := by
  rw [G.as_sum, map_sum, map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [dehomogFwdPoly_monomial hw_z, hG (MvPolynomial.mem_support_iff.mp he)]

private lemma dehomogFwdPoly_coeff {K F : Type} [Field K] [Field F] {σ : Type}
    {w : Option σ → ℕ} (hw_z : w none = 1) (π : MvPolynomial σ K →+* F)
    (q : MvPolynomial (Option σ) K) (k : ℕ) :
    (dehomogFwdPoly w π q).coeff k =
      π (dehomog (MvPolynomial.weightedHomogeneousComponent w k q)) := by
  classical
  induction q using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [dehomogFwdPoly_monomial hw_z, Polynomial.coeff_C_mul_X_pow]
    by_cases hke : k = Finsupp.weight w e
    · subst hke
      rw [if_pos rfl]
      have hcomp : MvPolynomial.weightedHomogeneousComponent w (Finsupp.weight w e)
          (MvPolynomial.monomial e c) = MvPolynomial.monomial e c := by
        ext d
        rw [MvPolynomial.coeff_weightedHomogeneousComponent]
        by_cases hd : Finsupp.weight w d = Finsupp.weight w e
        · rw [if_pos hd]
        · rw [if_neg hd, MvPolynomial.coeff_monomial, if_neg (fun h => hd (by rw [h]))]
      rw [hcomp]
    · rw [if_neg hke]
      have hcomp : MvPolynomial.weightedHomogeneousComponent w k
          (MvPolynomial.monomial e c) = 0 := by
        ext d
        rw [MvPolynomial.coeff_weightedHomogeneousComponent]
        change (if Finsupp.weight w d = k then (MvPolynomial.monomial e c).coeff d else 0) = 0
        by_cases hd : Finsupp.weight w d = k
        · rw [if_pos hd, MvPolynomial.coeff_monomial, if_neg (fun h => hke (by rw [← hd, h]))]
        · rw [if_neg hd]
      rw [hcomp, map_zero, map_zero]
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, map_add, map_add, map_add, hp, hq]

/-- Backward map `K[σ] →+* E` sending `p ↦ π (X (some p)) * (π (X none))⁻¹ ^ (w (some p))`. -/
private noncomputable def dehomogBwd0 {K E : Type} [Field K] [Field E] {σ : Type}
    (w : Option σ → ℕ) (π : MvPolynomial (Option σ) K →+* E) :
    MvPolynomial σ K →+* E :=
  MvPolynomial.eval₂Hom (π.comp MvPolynomial.C)
    (fun p => π (MvPolynomial.X (some p)) * (π (MvPolynomial.X none))⁻¹ ^ (w (some p)))

private lemma dehomogBwd0_prod {K E : Type} [Field K] [Field E] {σ : Type}
    {w : Option σ → ℕ} (hw_z : w none = 1) (π : MvPolynomial (Option σ) K →+* E)
    (hz₁ : π (MvPolynomial.X none) ≠ 0) (e : Option σ →₀ ℕ) :
    dehomogBwd0 w π ((e.comapDomain some (Option.some_injective σ).injOn).prod
      fun n k => MvPolynomial.X n ^ k) * (π (MvPolynomial.X none)) ^ (Finsupp.weight w e) =
      π (e.prod fun n k => MvPolynomial.X n ^ k) := by
  classical
  induction e using Finsupp.induction with
  | zero => simp
  | single_add v j e' _ _ ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (pow_zero (MvPolynomial.X v)), map_mul, map_pow,
      map_add (Finsupp.weight w), pow_add]
    have hwt_single : Finsupp.weight w (Finsupp.single v j) = j * w v := by
      rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), smul_eq_mul]
    rw [hwt_single]
    cases v with
    | none =>
      have hc : (Finsupp.single (none : Option σ) j + e').comapDomain some
          (Option.some_injective σ).injOn =
          e'.comapDomain some (Option.some_injective σ).injOn := by
        ext p; simp
      rw [hc, hw_z, mul_one]
      calc _ = π (MvPolynomial.X none) ^ j * (dehomogBwd0 w π
            ((e'.comapDomain some (Option.some_injective σ).injOn).prod
              fun n k => MvPolynomial.X n ^ k) * π (MvPolynomial.X none) ^ (Finsupp.weight w e')) := by ring
        _ = π (MvPolynomial.X none) ^ j * π (e'.prod fun n k => MvPolynomial.X n ^ k) := by rw [ih]
    | some p =>
      have hc : (Finsupp.single (some p : Option σ) j + e').comapDomain some
          (Option.some_injective σ).injOn =
          Finsupp.single p j + e'.comapDomain some (Option.some_injective σ).injOn := by
        ext q; simp [Finsupp.single_apply]
      have hXp : dehomogBwd0 w π (MvPolynomial.X p) =
          π (MvPolynomial.X (some p)) * (π (MvPolynomial.X none))⁻¹ ^ (w (some p)) := by
        simp [dehomogBwd0]
      rw [hc, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        Finsupp.prod_single_index (pow_zero (MvPolynomial.X p)), map_mul, map_pow, hXp,
        mul_pow, ← pow_mul]
      have hcancel : ((π (MvPolynomial.X none))⁻¹ ^ (w (some p) * j)) *
          ((π (MvPolynomial.X none)) ^ (j * w (some p))) = 1 := by
        rw [mul_comm (w (some p)) j, ← mul_pow, inv_mul_cancel₀ hz₁, one_pow]
      calc _ = π (MvPolynomial.X (some p)) ^ j *
          (((π (MvPolynomial.X none))⁻¹ ^ (w (some p) * j)) *
            ((π (MvPolynomial.X none)) ^ (j * w (some p)))) *
          (dehomogBwd0 w π
            ((e'.comapDomain some (Option.some_injective σ).injOn).prod
              fun n k => MvPolynomial.X n ^ k) * (π (MvPolynomial.X none)) ^ (Finsupp.weight w e')) := by ring
        _ = π (MvPolynomial.X (some p)) ^ j * π (e'.prod fun n k => MvPolynomial.X n ^ k) := by
          rw [hcancel, mul_one, ih]

private lemma dehomogBwd0_hom {K E : Type} [Field K] [Field E] {σ : Type}
    {w : Option σ → ℕ} (hw_z : w none = 1) (π : MvPolynomial (Option σ) K →+* E)
    (hz₁ : π (MvPolynomial.X none) ≠ 0)
    {k : ℕ} {G : MvPolynomial (Option σ) K} (hG : G.IsWeightedHomogeneous w k) :
    dehomogBwd0 w π (dehomog G) * (π (MvPolynomial.X none)) ^ k = π G := by
  rw [G.as_sum, map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← hG (MvPolynomial.mem_support_iff.mp he), dehomog_monomial, MvPolynomial.monomial_eq,
    MvPolynomial.monomial_eq, map_mul, map_mul]
  have hC : dehomogBwd0 w π (MvPolynomial.C (G.coeff e)) = π (MvPolynomial.C (G.coeff e)) := by
    simp [dehomogBwd0]
  rw [hC, mul_assoc, dehomogBwd0_prod hw_z π hz₁ e]

/-- Build a `RingEquiv` from mutually inverse `RingHom`s. -/
private def ringEquivOfInv {A B : Type*} [Semiring A] [Semiring B]
    (f : A →+* B) (g : B →+* A)
    (hfg : g.comp f = RingHom.id A) (hgf : f.comp g = RingHom.id B) : A ≃+* B where
  toFun := f
  invFun := g
  left_inv a := RingHom.congr_fun hfg a
  right_inv b := RingHom.congr_fun hgf b
  map_mul' := f.map_mul
  map_add' := f.map_add

private lemma fractionRing_poly_injective (F : Type) [Field F] :
    Function.Injective (algebraMap (Polynomial F) (FractionRing (Polynomial F))) :=
  IsFractionRing.injective (Polynomial F) (FractionRing (Polynomial F))

/-- Field isomorphism `Frac(K[Option σ]/(H)) ≃+* Frac((Frac(K[σ]/(dehomog H)))[X])`
for a weighted-homogeneous irreducible `H` of weight `d ≥ 2` not divisible by `X none`. -/
private lemma exists_weighted_dehomog_iso {K : Type} [Field K] {σ : Type}
    {d : ℕ} (hd : 2 ≤ d)
    {w : Option σ → ℕ} (hw_z : w none = 1)
    (H : MvPolynomial (Option σ) K)
    (hH_hom : H.IsWeightedHomogeneous w d) (hH_irred : Irreducible H)
    [IsDomain (MvPolynomial (Option σ) K ⧸ Ideal.span ({H} : Set _))]
    [IsDomain (MvPolynomial σ K ⧸ Ideal.span ({dehomog H} : Set _))] :
    let R_s := MvPolynomial (Option σ) K ⧸ Ideal.span ({H} : Set _)
    let R'_s := MvPolynomial σ K ⧸ Ideal.span ({dehomog H} : Set _)
    let π_s : MvPolynomial (Option σ) K →+* FractionRing R_s :=
      (algebraMap R_s (FractionRing R_s)).comp (Ideal.Quotient.mk _)
    let π'_s : MvPolynomial σ K →+* FractionRing R'_s :=
      (algebraMap R'_s (FractionRing R'_s)).comp (Ideal.Quotient.mk _)
    let ι_Fs : FractionRing R'_s →+* FractionRing (Polynomial (FractionRing R'_s)) :=
      (algebraMap (Polynomial (FractionRing R'_s)) (FractionRing (Polynomial (FractionRing R'_s)))).comp
        Polynomial.C
    let z : FractionRing (Polynomial (FractionRing R'_s)) :=
      algebraMap (Polynomial (FractionRing R'_s)) (FractionRing (Polynomial (FractionRing R'_s)))
        Polynomial.X
    ∃ Φ : FractionRing R_s ≃+* FractionRing (Polynomial (FractionRing R'_s)),
      (∀ c : K, Φ (π_s (MvPolynomial.C c)) = ι_Fs (π'_s (MvPolynomial.C c))) ∧
      Φ (π_s (MvPolynomial.X none)) = z ∧
      (∀ p : σ, Φ (π_s (MvPolynomial.X (some p))) = ι_Fs (π'_s (MvPolynomial.X p)) * z ^ (w (some p))) := by
  classical
  let R_s := MvPolynomial (Option σ) K ⧸ Ideal.span ({H} : Set _)
  let R'_s := MvPolynomial σ K ⧸ Ideal.span ({dehomog H} : Set _)
  haveI : IsDomain R_s := ‹_›
  haveI : IsDomain R'_s := ‹_›
  let π_s : MvPolynomial (Option σ) K →+* FractionRing R_s :=
    (algebraMap R_s (FractionRing R_s)).comp (Ideal.Quotient.mk _)
  let π'_s : MvPolynomial σ K →+* FractionRing R'_s :=
    (algebraMap R'_s (FractionRing R'_s)).comp (Ideal.Quotient.mk _)
  let ι_Fs : FractionRing R'_s →+* FractionRing (Polynomial (FractionRing R'_s)) :=
    (algebraMap (Polynomial (FractionRing R'_s)) (FractionRing (Polynomial (FractionRing R'_s)))).comp
      Polynomial.C
  let z : FractionRing (Polynomial (FractionRing R'_s)) :=
    algebraMap (Polynomial (FractionRing R'_s)) (FractionRing (Polynomial (FractionRing R'_s)))
      Polynomial.X
  have hinj_poly : Function.Injective
      (algebraMap (Polynomial (FractionRing R'_s)) (FractionRing (Polynomial (FractionRing R'_s)))) :=
    fractionRing_poly_injective (FractionRing R'_s)
  have hz0 : z ≠ 0 := fun h0 => Polynomial.X_ne_zero (hinj_poly (h0.trans (map_zero _).symm))
  have hfwd_H : dehomogFwdPoly w π'_s H = 0 := by
    rw [dehomogFwdPoly_hom hw_z π'_s hH_hom]
    have h0 : π'_s (dehomog H) = 0 := by
      change (algebraMap R'_s (FractionRing R'_s))
        (Ideal.Quotient.mk (Ideal.span ({dehomog H} : Set _)) (dehomog H)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), map_zero]
    rw [h0, map_zero, zero_mul]
  let fwd : MvPolynomial (Option σ) K →+* FractionRing (Polynomial (FractionRing R'_s)) :=
    (algebraMap (Polynomial (FractionRing R'_s)) (FractionRing (Polynomial (FractionRing R'_s)))).comp
      (dehomogFwdPoly w π'_s)
  let fwd_R : R_s →+* FractionRing (Polynomial (FractionRing R'_s)) :=
    Ideal.Quotient.lift (Ideal.span ({H} : Set _)) fwd (by
      intro q hq; rw [Ideal.mem_span_singleton] at hq; rcases hq with ⟨a, rfl⟩
      simp [fwd, hfwd_H])
  have hfwd_R_inj : Function.Injective fwd_R := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hfp0 : dehomogFwdPoly w π'_s q = 0 := hinj_poly ((show algebraMap (Polynomial (FractionRing R'_s)) (FractionRing (Polynomial (FractionRing R'_s))) (dehomogFwdPoly w π'_s q) = 0 from hx).trans (map_zero _).symm)
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hcomp_dvd : ∀ k : ℕ, H ∣ MvPolynomial.weightedHomogeneousComponent w k q := by
      intro k
      have hk0 : π'_s (dehomog (MvPolynomial.weightedHomogeneousComponent w k q)) = 0 := by
        rw [← dehomogFwdPoly_coeff hw_z, hfp0, Polynomial.coeff_zero]
      have hmk0 : Ideal.Quotient.mk (Ideal.span ({dehomog H} : Set _))
          (dehomog (MvPolynomial.weightedHomogeneousComponent w k q)) = 0 :=
        IsFractionRing.injective R'_s (FractionRing R'_s) (by simpa [π'_s] using hk0)
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hmk0
      exact dvd_of_dehomog_dvd_isWeightedHomog hw_z hd hH_hom hH_irred
        (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous k q) hmk0
    rw [← MvPolynomial.sum_weightedHomogeneousComponent w q, finsum_def]
    split_ifs
    · exact Finset.dvd_sum fun k _ => hcomp_dvd k
    · exact dvd_zero _
  let fwd_K : FractionRing R_s →+* FractionRing (Polynomial (FractionRing R'_s)) :=
    IsFractionRing.lift hfwd_R_inj
  have hfwd_mk : ∀ q, fwd_K (π_s q) = fwd q := by
    intro q
    change IsFractionRing.lift hfwd_R_inj (algebraMap R_s (FractionRing R_s) (Ideal.Quotient.mk _ q)) = _
    rw [IsFractionRing.lift_algebraMap]
    exact Ideal.Quotient.lift_mk _ _ _
  have hfwd_C : ∀ c : K, fwd_K (π_s (MvPolynomial.C c)) = ι_Fs (π'_s (MvPolynomial.C c)) := by
    intro c; rw [hfwd_mk]; simp [fwd, dehomogFwdPoly, ι_Fs]
  have hfwd_none : fwd_K (π_s (MvPolynomial.X none)) = z := by
    rw [hfwd_mk]; simp [fwd, dehomogFwdPoly, z]
  have hfwd_some : ∀ p : σ, fwd_K (π_s (MvPolynomial.X (some p))) =
      ι_Fs (π'_s (MvPolynomial.X p)) * z ^ (w (some p)) := by
    intro p; rw [hfwd_mk]; simp [fwd, dehomogFwdPoly, ι_Fs, z]
  have hz₁0 : π_s (MvPolynomial.X none) ≠ 0 := by
    intro h0
    have hmk0 : Ideal.Quotient.mk (Ideal.span ({H} : Set _)) (MvPolynomial.X none) = 0 :=
      IsFractionRing.injective R_s (FractionRing R_s) (by simpa [π_s] using h0)
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hmk0
    rcases hmk0 with ⟨Q, hQ⟩
    have hc0 : (Q * H).coeff (Finsupp.single none 1) = 0 := by
      refine coeff_mul_eq_zero_of_isWeightedHomog hH_hom ?_
      rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), smul_eq_mul, hw_z, mul_one]
      omega
    rw [mul_comm, ← hQ, MvPolynomial.coeff_X] at hc0
    simp at hc0
  have hbwd0_h : dehomogBwd0 w π_s (dehomog H) = 0 := by
    have h1 := dehomogBwd0_hom hw_z π_s hz₁0 hH_hom
    have h2 : π_s H = 0 := by
      change (algebraMap R_s (FractionRing R_s))
        (Ideal.Quotient.mk (Ideal.span ({H} : Set _)) H) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton H)), map_zero]
    rw [h2] at h1
    exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero d hz₁0)
  let bwd_R' : R'_s →+* FractionRing R_s :=
    Ideal.Quotient.lift (Ideal.span ({dehomog H} : Set _)) (dehomogBwd0 w π_s) (by
      intro q hq; rw [Ideal.mem_span_singleton] at hq; rcases hq with ⟨a, rfl⟩
      simp [hbwd0_h])
  have hbwd_R'_inj : Function.Injective bwd_R' := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change dehomogBwd0 w π_s f = 0 at hx
    let F := weightedHomog w f
    have hF_hom := weightedHomog_isWeightedHomog hw_z f
    have hπF : π_s F = 0 := by
      rw [← dehomogBwd0_hom hw_z π_s hz₁0 hF_hom, dehomog_weightedHomog, hx, zero_mul]
    have hmk0 : Ideal.Quotient.mk (Ideal.span ({H} : Set _)) F = 0 :=
      IsFractionRing.injective R_s (FractionRing R_s) (by simpa [π_s] using hπF)
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hmk0 ⊢
    rcases hmk0 with ⟨Q, hQ⟩
    refine ⟨dehomog Q, ?_⟩
    have := congrArg dehomog hQ
    rw [dehomog_weightedHomog, map_mul] at this
    exact this
  let bwd_Fs : FractionRing R'_s →+* FractionRing R_s := IsFractionRing.lift hbwd_R'_inj
  have hbwd_Fs_mk : ∀ f, bwd_Fs (π'_s f) = dehomogBwd0 w π_s f := by
    intro f
    change IsFractionRing.lift hbwd_R'_inj (algebraMap R'_s (FractionRing R'_s) (Ideal.Quotient.mk _ f)) = _
    rw [IsFractionRing.lift_algebraMap]
    exact Ideal.Quotient.lift_mk _ _ _
  let bwd_poly : Polynomial (FractionRing R'_s) →+* FractionRing R_s :=
    Polynomial.eval₂RingHom bwd_Fs (π_s (MvPolynomial.X none))
  have hfwd_bwd_Fs : fwd_K.comp bwd_Fs = ι_Fs := by
    apply IsFractionRing.ringHom_ext (A := R'_s)
    intro x; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change fwd_K (bwd_Fs (π'_s f)) = ι_Fs (π'_s f)
    rw [hbwd_Fs_mk]
    have hcomp : fwd_K.comp (dehomogBwd0 w π_s) = ι_Fs.comp π'_s := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp only [RingHom.comp_apply, dehomogBwd0, MvPolynomial.eval₂Hom_C, hfwd_C]
      · intro p
        simp only [RingHom.comp_apply, dehomogBwd0, MvPolynomial.eval₂Hom_X', map_mul, map_pow,
          map_inv₀, hfwd_none, hfwd_some]
        rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hz0, one_pow, mul_one]
    exact RingHom.congr_fun hcomp f
  have hfwd_bwd_poly : fwd_K.comp bwd_poly =
      algebraMap (Polynomial (FractionRing R'_s)) (FractionRing (Polynomial (FractionRing R'_s))) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, bwd_poly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact RingHom.congr_fun hfwd_bwd_Fs a
    · simp only [RingHom.comp_apply, bwd_poly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        hfwd_none, z]
  have hbwd_poly_inj : Function.Injective bwd_poly :=
    Function.Injective.of_comp (f := fwd_K) (by
      rw [← RingHom.coe_comp, hfwd_bwd_poly]; exact hinj_poly)
  let bwd_K : FractionRing (Polynomial (FractionRing R'_s)) →+* FractionRing R_s :=
    IsFractionRing.lift hbwd_poly_inj
  have hfwd_bwd : fwd_K.comp bwd_K = RingHom.id _ := by
    apply IsFractionRing.ringHom_ext (A := Polynomial (FractionRing R'_s))
    intro p
    simp only [RingHom.comp_apply, RingHom.id_apply]
    change fwd_K (IsFractionRing.lift hbwd_poly_inj (algebraMap _ _ p)) = _
    rw [IsFractionRing.lift_algebraMap]
    exact RingHom.congr_fun hfwd_bwd_poly p
  have hbwd_fwd : bwd_K.comp fwd_K = RingHom.id _ := by
    apply IsFractionRing.ringHom_ext (A := R_s)
    intro x; obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [RingHom.comp_apply, RingHom.id_apply]
    change bwd_K (fwd_K (π_s q)) = π_s q
    rw [hfwd_mk]
    change IsFractionRing.lift hbwd_poly_inj (algebraMap _ _ (dehomogFwdPoly w π'_s q)) = π_s q
    rw [IsFractionRing.lift_algebraMap]
    have hcomp : bwd_poly.comp (dehomogFwdPoly w π'_s) = π_s := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, dehomogFwdPoly, MvPolynomial.eval₂Hom_C, bwd_poly,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, hbwd_Fs_mk, dehomogBwd0]
      · intro v; cases v with
        | none =>
          simp only [RingHom.comp_apply, dehomogFwdPoly, MvPolynomial.eval₂Hom_X', bwd_poly,
            Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        | some p =>
          simp only [RingHom.comp_apply, dehomogFwdPoly, MvPolynomial.eval₂Hom_X', map_mul,
            map_pow, bwd_poly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
            hbwd_Fs_mk, dehomogBwd0]
          rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hz₁0, one_pow, mul_one]
    exact RingHom.congr_fun hcomp q
  exact ⟨ringEquivOfInv fwd_K bwd_K hbwd_fwd hfwd_bwd, hfwd_C, hfwd_none, hfwd_some⟩

/-- Scaling automorphism `X j ↦ C (z ^ wy j) * X j` on `E[Fin r]` preserves `totalDegree`. -/
private lemma scaleFwd_totalDegree {E : Type} [Field E] {r : ℕ}
    (wy : Fin r → ℕ) {z : E} (hz0 : z ≠ 0) (g : MvPolynomial (Fin r) E) :
    (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun j => MvPolynomial.C (z ^ wy j) * MvPolynomial.X j) g).totalDegree = g.totalDegree := by
  classical
  let sc : MvPolynomial (Fin r) E →+* MvPolynomial (Fin r) E :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun j => MvPolynomial.C (z ^ wy j) * MvPolynomial.X j)
  have hcoeff : ∀ e : Fin r →₀ ℕ,
      (sc g).coeff e = (e.prod fun j k => (z ^ wy j) ^ k) * g.coeff e := by
    intro e
    induction g using MvPolynomial.induction_on' with
    | monomial d c =>
      have hmon : sc (MvPolynomial.monomial d c) =
          MvPolynomial.monomial d ((d.prod fun j k => (z ^ wy j) ^ k) * c) := by
        rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul, map_mul]
        have hC : sc (MvPolynomial.C c) = MvPolynomial.C c := by simp [sc]
        rw [hC]
        have hp : sc (d.prod fun j k => MvPolynomial.X j ^ k) =
            MvPolynomial.C (d.prod fun j k => (z ^ wy j) ^ k) *
              (d.prod fun j k => MvPolynomial.X j ^ k) := by
          induction d using Finsupp.induction with
          | zero => simp
          | single_add j k d' _ _ ih =>
            rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
              Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
              Finsupp.prod_single_index (pow_zero (MvPolynomial.X j)),
              Finsupp.prod_single_index (h := fun x n => (z ^ wy x) ^ n) (pow_zero _),
              map_mul, map_pow, ih]
            have hXj : sc (MvPolynomial.X j) =
                MvPolynomial.C (z ^ wy j) * MvPolynomial.X j := by simp [sc]
            rw [hXj, mul_pow, ← map_pow, map_mul]; ring
        rw [hp]; ring
      rw [hmon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      split_ifs with hde
      · subst hde; rfl
      · rw [mul_zero]
    | add p q hp hq =>
      rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq, mul_add]
  have hsupp : (sc g).support = g.support := by
    ext e
    rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, hcoeff]
    have hne : (e.prod fun j k => (z ^ wy j) ^ k) ≠ 0 := by
      rw [Finsupp.prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (pow_ne_zero _ hz0)
    exact mul_ne_zero_iff_left hne
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree, hsupp]

/-- Canonical evaluation of `P₁ ∈ K[σ ⊕ Fin r]` into `F[Fin r]` along `π : K[σ] →+* F`
(always using `[Field F]` to avoid `FractionRing` `CommSemiring` instance diamonds). -/
private noncomputable def evalDehomogFsHom {K F : Type} [Field K] [Field F] {σ : Type} {r : ℕ}
    (π : MvPolynomial σ K →+* F) :
    MvPolynomial (σ ⊕ Fin r) K →+* MvPolynomial (Fin r) F :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (π.comp MvPolynomial.C))
    (fun x => match x with
      | Sum.inl p => MvPolynomial.C (π (MvPolynomial.X p))
      | Sum.inr j => MvPolynomial.X j)

private noncomputable def evalDehomogFs {K F : Type} [Field K] [Field F] {σ : Type} {r : ℕ}
    (π : MvPolynomial σ K →+* F) (P₁ : MvPolynomial (σ ⊕ Fin r) K) : MvPolynomial (Fin r) F :=
  evalDehomogFsHom π P₁

/-- Generic polynomial transfer along a weighted dehomogenization field isomorphism
`Φ : K_s ≃+* FractionRing (Polynomial F_s)`. -/
private lemma dehomog_poly_transfer_aux {K K_s F_s : Type} [Field K] [Field K_s] [Field F_s]
    [Infinite F_s] {σ : Type} {m r : ℕ}
    (wA : Option σ → ℕ) (hwA_z : wA none = 1) (wy : Fin r → ℕ)
    (π_s : MvPolynomial (Option σ) K →+* K_s)
    (π'_s : MvPolynomial σ K →+* F_s)
    (Φ : K_s ≃+* FractionRing (Polynomial F_s))
    (hΦ_C : ∀ c : K, Φ (π_s (MvPolynomial.C c)) =
      (algebraMap (Polynomial F_s) (FractionRing (Polynomial F_s))) (Polynomial.C (π'_s (MvPolynomial.C c))))
    (hΦ_none : Φ (π_s (MvPolynomial.X none)) =
      algebraMap (Polynomial F_s) (FractionRing (Polynomial F_s)) Polynomial.X)
    (hΦ_some : ∀ p : σ, Φ (π_s (MvPolynomial.X (some p))) =
      (algebraMap (Polynomial F_s) (FractionRing (Polynomial F_s))) (Polynomial.C (π'_s (MvPolynomial.X p))) *
        (algebraMap (Polynomial F_s) (FractionRing (Polynomial F_s)) Polynomial.X) ^ (wA (some p)))
    (P : MvPolynomial (Option σ ⊕ Fin r) K)
    (hP_hom : P.IsWeightedHomogeneous (Sum.elim wA wy) m)
    (eOpt : Option (σ ⊕ Fin r) ≃ Option σ ⊕ Fin r)
    (he_none : eOpt.symm (Sum.inl none) = none)
    (he_some : ∀ p, eOpt.symm (Sum.inl (some p)) = some (Sum.inl p))
    (he_inr : ∀ j, eOpt.symm (Sum.inr j) = some (Sum.inr j))
    (P_Ks : MvPolynomial (Fin r) K_s)
    (hP_Ks : P_Ks = MvPolynomial.map π_s ((MvPolynomial.sumAlgEquiv K (Fin r) (Option σ))
      (MvPolynomial.rename (Equiv.sumComm _ _) P)))
    (hs_red : ¬ Irreducible P_Ks) :
    (evalDehomogFs π'_s (dehomog (MvPolynomial.rename eOpt.symm P))).totalDegree = P_Ks.totalDegree ∧
      ¬ Irreducible (evalDehomogFs π'_s (dehomog (MvPolynomial.rename eOpt.symm P))) := by
  classical
  let ι_Fs : F_s →+* FractionRing (Polynomial F_s) :=
    (algebraMap (Polynomial F_s) (FractionRing (Polynomial F_s))).comp Polynomial.C
  let z : FractionRing (Polynomial F_s) :=
    algebraMap (Polynomial F_s) (FractionRing (Polynomial F_s)) Polynomial.X
  have hinj_poly : Function.Injective
      (algebraMap (Polynomial F_s) (FractionRing (Polynomial F_s))) :=
    IsFractionRing.injective (Polynomial F_s) (FractionRing (Polynomial F_s))
  have hz0 : z ≠ 0 := fun h0 => Polynomial.X_ne_zero (hinj_poly (by simpa [z] using h0))
  let scaleFwd : MvPolynomial (Fin r) (FractionRing (Polynomial F_s)) →+*
      MvPolynomial (Fin r) (FractionRing (Polynomial F_s)) :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun j => MvPolynomial.C (z ^ wy j) * MvPolynomial.X j)
  let scaleBwd : MvPolynomial (Fin r) (FractionRing (Polynomial F_s)) →+*
      MvPolynomial (Fin r) (FractionRing (Polynomial F_s)) :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun j => MvPolynomial.C (z⁻¹ ^ wy j) * MvPolynomial.X j)
  let Ψ_fwd : MvPolynomial (Fin r) K_s →+* MvPolynomial (Fin r) (FractionRing (Polynomial F_s)) :=
    scaleFwd.comp (MvPolynomial.map Φ.toRingHom)
  let Ψ_bwd : MvPolynomial (Fin r) (FractionRing (Polynomial F_s)) →+* MvPolynomial (Fin r) K_s :=
    (MvPolynomial.map Φ.symm.toRingHom).comp scaleBwd
  have hΨ_lr : Ψ_bwd.comp Ψ_fwd = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, RingHom.id_apply, Ψ_fwd, Ψ_bwd, MvPolynomial.map_C,
        scaleFwd, scaleBwd, MvPolynomial.eval₂Hom_C, RingEquiv.toRingHom_eq_coe,
        RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
    · intro j
      simp only [RingHom.comp_apply, RingHom.id_apply, Ψ_fwd, Ψ_bwd, MvPolynomial.map_X,
        scaleFwd, scaleBwd, MvPolynomial.eval₂Hom_X', map_mul, MvPolynomial.eval₂Hom_C,
        MvPolynomial.map_C, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [← mul_assoc, ← map_mul, ← map_mul, ← mul_pow, mul_inv_cancel₀ hz0, one_pow, map_one,
        map_one, one_mul]
  have hΨ_rl : Ψ_fwd.comp Ψ_bwd = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, RingHom.id_apply, Ψ_fwd, Ψ_bwd, MvPolynomial.map_C,
        scaleFwd, scaleBwd, MvPolynomial.eval₂Hom_C, RingEquiv.toRingHom_eq_coe,
        RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
    · intro j
      simp only [RingHom.comp_apply, RingHom.id_apply, Ψ_fwd, Ψ_bwd, MvPolynomial.map_X,
        scaleFwd, scaleBwd, MvPolynomial.eval₂Hom_X', map_mul, MvPolynomial.eval₂Hom_C,
        MvPolynomial.map_C, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        RingEquiv.apply_symm_apply]
      rw [← mul_assoc, ← map_mul, ← mul_pow, inv_mul_cancel₀ hz0, one_pow, map_one, one_mul]
  let Ψ : MvPolynomial (Fin r) K_s ≃+* MvPolynomial (Fin r) (FractionRing (Polynomial F_s)) :=
    ringEquivOfInv Ψ_fwd Ψ_bwd hΨ_lr hΨ_rl
  let P₁ : MvPolynomial (σ ⊕ Fin r) K := dehomog (MvPolynomial.rename eOpt.symm P)
  let P₁_Fs : MvPolynomial (Fin r) F_s :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (π'_s.comp MvPolynomial.C))
      (fun x => match x with
        | Sum.inl p => MvPolynomial.C (π'_s (MvPolynomial.X p))
        | Sum.inr j => MvPolynomial.X j) P₁
  have hΨ_eq : Ψ P_Ks = MvPolynomial.C (z ^ m) * MvPolynomial.map ι_Fs P₁_Fs := by
    let LHS : MvPolynomial (Option σ ⊕ Fin r) K →+*
        MvPolynomial (Fin r) (FractionRing (Polynomial F_s)) :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (ι_Fs.comp (π'_s.comp MvPolynomial.C)))
        (fun x => match x with
          | Sum.inl none => MvPolynomial.C z
          | Sum.inl (some p) => MvPolynomial.C (ι_Fs (π'_s (MvPolynomial.X p)) * z ^ wA (some p))
          | Sum.inr j => MvPolynomial.C (z ^ wy j) * MvPolynomial.X j)
    let RHS0 : MvPolynomial (Option σ ⊕ Fin r) K →+*
        MvPolynomial (Fin r) (FractionRing (Polynomial F_s)) :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (ι_Fs.comp (π'_s.comp MvPolynomial.C)))
        (fun x => match x with
          | Sum.inl none => 1
          | Sum.inl (some p) => MvPolynomial.C (ι_Fs (π'_s (MvPolynomial.X p)))
          | Sum.inr j => MvPolynomial.X j)
    have hLHS_eq : Ψ P_Ks = LHS P := by
      rw [hP_Ks]
      have hhom : (Ψ.toRingHom.comp ((MvPolynomial.map π_s).comp
          ((MvPolynomial.sumAlgEquiv K (Fin r) (Option σ)).toRingEquiv.toRingHom.comp
            (MvPolynomial.rename (Equiv.sumComm (Option σ) (Fin r))).toRingHom))) = LHS := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
            MvPolynomial.rename_C, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
            AlgEquiv.coe_toRingEquiv]
          change scaleFwd (MvPolynomial.map Φ.toRingHom (MvPolynomial.map π_s
            ((MvPolynomial.sumRingEquiv (R := K) (S₁ := Fin r) (S₂ := Option σ)) (MvPolynomial.C c)))) = _
          rw [MvPolynomial.sumRingEquiv_C, MvPolynomial.map_C, MvPolynomial.map_C]
          simp only [scaleFwd, MvPolynomial.eval₂Hom_C, LHS, RingEquiv.toRingHom_eq_coe,
            RingEquiv.coe_toRingHom]
          exact congrArg MvPolynomial.C (hΦ_C c)
        · intro x; cases x with
          | inl v => cases v with
            | none =>
              simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
                MvPolynomial.rename_X, Equiv.sumComm_apply, Sum.swap_inl, RingEquiv.toRingHom_eq_coe,
                RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv]
              change scaleFwd (MvPolynomial.map Φ.toRingHom (MvPolynomial.map π_s
                ((MvPolynomial.sumRingEquiv (R := K) (S₁ := Fin r) (S₂ := Option σ))
                  (MvPolynomial.X (Sum.inr none))))) = _
              rw [MvPolynomial.sumRingEquiv_X_inr, MvPolynomial.map_C, MvPolynomial.map_C]
              simp only [scaleFwd, MvPolynomial.eval₂Hom_C, LHS, MvPolynomial.eval₂Hom_X',
                RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
              exact congrArg MvPolynomial.C hΦ_none
            | some p =>
              simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
                MvPolynomial.rename_X, Equiv.sumComm_apply, Sum.swap_inl, RingEquiv.toRingHom_eq_coe,
                RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv]
              change scaleFwd (MvPolynomial.map Φ.toRingHom (MvPolynomial.map π_s
                ((MvPolynomial.sumRingEquiv (R := K) (S₁ := Fin r) (S₂ := Option σ))
                  (MvPolynomial.X (Sum.inr (some p)))))) = _
              rw [MvPolynomial.sumRingEquiv_X_inr, MvPolynomial.map_C, MvPolynomial.map_C]
              simp only [scaleFwd, MvPolynomial.eval₂Hom_C, LHS, MvPolynomial.eval₂Hom_X',
                RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
              exact congrArg MvPolynomial.C (hΦ_some p)
          | inr j =>
            simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
              MvPolynomial.rename_X, Equiv.sumComm_apply, Sum.swap_inr, RingEquiv.toRingHom_eq_coe,
              RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv]
            change scaleFwd (MvPolynomial.map Φ.toRingHom (MvPolynomial.map π_s
              ((MvPolynomial.sumRingEquiv (R := K) (S₁ := Fin r) (S₂ := Option σ))
                (MvPolynomial.X (Sum.inl j))))) = _
            rw [MvPolynomial.sumRingEquiv_X_inl, MvPolynomial.map_X, MvPolynomial.map_X]
            simp only [scaleFwd, MvPolynomial.eval₂Hom_X', LHS]
      exact RingHom.congr_fun hhom P
    have hRHS_eq : MvPolynomial.map ι_Fs P₁_Fs = RHS0 P := by
      have hhom : ((MvPolynomial.map ι_Fs).comp
          ((MvPolynomial.eval₂Hom (MvPolynomial.C.comp (π'_s.comp MvPolynomial.C))
            (fun x : σ ⊕ Fin r => match x with
              | Sum.inl p => MvPolynomial.C (π'_s (MvPolynomial.X p))
              | Sum.inr j => MvPolynomial.X j)).comp
            (dehomog.toRingHom.comp (MvPolynomial.rename eOpt.symm).toRingHom))) = RHS0 := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
            MvPolynomial.rename_C, dehomog, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
            MvPolynomial.eval₂Hom_C, MvPolynomial.map_C, RHS0]
        · intro x; cases x with
          | inl v => cases v with
            | none =>
              simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
                MvPolynomial.rename_X, he_none, dehomog, MvPolynomial.aeval_X, map_one,
                RHS0, MvPolynomial.eval₂Hom_X']
            | some p =>
              simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
                MvPolynomial.rename_X, he_some, dehomog, MvPolynomial.aeval_X,
                MvPolynomial.eval₂Hom_X', MvPolynomial.map_C, RHS0]
          | inr j =>
            simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
              MvPolynomial.rename_X, he_inr, dehomog, MvPolynomial.aeval_X,
              MvPolynomial.eval₂Hom_X', MvPolynomial.map_X, RHS0]
      exact RingHom.congr_fun hhom P
    rw [hLHS_eq, hRHS_eq, P.as_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hwt : Finsupp.weight (Sum.elim wA wy) e = m := hP_hom (MvPolynomial.mem_support_iff.mp he)
    rw [← hwt, MvPolynomial.monomial_eq, map_mul, map_mul]
    have hCeq : LHS (MvPolynomial.C (P.coeff e)) = RHS0 (MvPolynomial.C (P.coeff e)) := by
      simp [LHS, RHS0]
    rw [hCeq]
    have hprod : LHS (e.prod fun n k => MvPolynomial.X n ^ k) =
        MvPolynomial.C (z ^ Finsupp.weight (Sum.elim wA wy) e) *
          RHS0 (e.prod fun n k => MvPolynomial.X n ^ k) := by
      clear he hwt hCeq
      induction e using Finsupp.induction with
      | zero => simp
      | single_add x k e' _ _ ih =>
        rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
          Finsupp.prod_single_index (pow_zero (MvPolynomial.X x)), map_mul, map_mul, map_pow,
          map_pow, ih, map_add (Finsupp.weight (Sum.elim wA wy)), pow_add]
        have hwt1 : Finsupp.weight (Sum.elim wA wy) (Finsupp.single x k) = k * Sum.elim wA wy x := by
          rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), smul_eq_mul]
        rw [hwt1]
        rw [map_pow RHS0, map_pow MvPolynomial.C]
        cases x with
        | inl v => cases v with
          | none =>
            have hL : LHS (MvPolynomial.X (Sum.inl none)) = MvPolynomial.C z := by simp [LHS]
            have hR : RHS0 (MvPolynomial.X (Sum.inl none)) = 1 := by simp [RHS0]
            rw [hL, hR, Sum.elim_inl, hwA_z, mul_one, one_pow, one_mul]; ring
          | some p =>
            have hL : LHS (MvPolynomial.X (Sum.inl (some p))) =
                MvPolynomial.C (ι_Fs (π'_s (MvPolynomial.X p))) * (MvPolynomial.C z) ^ wA (some p) := by
              simp [LHS, map_mul, map_pow]
            have hR : RHS0 (MvPolynomial.X (Sum.inl (some p))) =
                MvPolynomial.C (ι_Fs (π'_s (MvPolynomial.X p))) := by simp [RHS0]
            rw [hL, hR, Sum.elim_inl, mul_pow, ← pow_mul, mul_comm (wA (some p)) k]; ring
        | inr j =>
          have hL : LHS (MvPolynomial.X (Sum.inr j)) =
              (MvPolynomial.C z) ^ wy j * MvPolynomial.X j := by simp [LHS, map_pow]
          have hR : RHS0 (MvPolynomial.X (Sum.inr j)) = MvPolynomial.X j := by simp [RHS0]
          rw [hL, hR, Sum.elim_inr, mul_pow, ← pow_mul, mul_comm (wy j) k]; ring
    rw [hprod]; ring
  have hdeg_eq : P₁_Fs.totalDegree = P_Ks.totalDegree := by
    have h1 : (Ψ P_Ks).totalDegree = P_Ks.totalDegree := by
      change (scaleFwd (MvPolynomial.map Φ.toRingHom P_Ks)).totalDegree = _
      rw [scaleFwd_totalDegree wy hz0]
      have hsupp : (MvPolynomial.map Φ.toRingHom P_Ks).support = P_Ks.support := by
        ext e
        rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
        exact map_ne_zero_iff Φ.toRingHom Φ.injective
      rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree, hsupp]
    have h2 : (MvPolynomial.C (z ^ m) * MvPolynomial.map ι_Fs P₁_Fs).totalDegree =
        P₁_Fs.totalDegree := by
      have hsupp : (MvPolynomial.C (z ^ m) * MvPolynomial.map ι_Fs P₁_Fs).support = P₁_Fs.support := by
        ext e
        rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_map]
        have hι_inj : Function.Injective ι_Fs := hinj_poly.comp Polynomial.C_injective
        rw [mul_ne_zero_iff_left (pow_ne_zero m hz0)]
        exact map_ne_zero_iff ι_Fs hι_inj
      rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree, hsupp]
    rw [← h2, ← hΨ_eq, h1]
  have hmap_red : ¬ Irreducible (MvPolynomial.map ι_Fs P₁_Fs) := by
    intro hirr
    have hu : IsUnit (MvPolynomial.C (z ^ m) : MvPolynomial (Fin r) (FractionRing (Polynomial F_s))) :=
      (isUnit_iff_ne_zero.mpr (pow_ne_zero m hz0)).map MvPolynomial.C
    have hΨ_irr : Irreducible (Ψ P_Ks) := by
      rw [hΨ_eq]
      exact (associated_unit_mul_left (MvPolynomial.map ι_Fs P₁_Fs) (MvPolynomial.C (z ^ m)) hu).symm.irreducible hirr
    exact hs_red ((MulEquiv.irreducible_iff Ψ.toMulEquiv).mp hΨ_irr)
  exact ⟨hdeg_eq, not_irreducible_of_not_irreducible_ratFunc hmap_red⟩

/-- Weighted dehomogenization isomorphism `K_s ≃+* FractionRing (Polynomial F_s)` transferring
degree and reducibility of `dnpPolyKs sz H hH_irred P s` to `P₁ mod h_s` in `F_s[Fin r]`. -/
private lemma dehomog_reducibility_transfer {K : Type} [Field K] [CharZero K]
    {β d m r : ℕ} (hd : 2 ≤ d)
    (sz : Fin β → ℕ)
    (wA : Option (Σ t : Fin β, Fin (sz t)) → ℕ)
    (hwA_z : wA none = 1) (hwA_pos : ∀ v, 1 ≤ wA v ∧ wA v < d)
    (wy : Fin r → ℕ)
    (H : Fin β → MvPolynomial (Option (Σ t : Fin β, Fin (sz t))) K)
    (hH_hom : ∀ s, (H s).IsWeightedHomogeneous wA d)
    (hH_irred : ∀ s, Irreducible (H s))
    (hH_nz : ∀ s, ¬ MvPolynomial.X none ∣ H s)
    (P : MvPolynomial (Option (Σ t : Fin β, Fin (sz t)) ⊕ Fin r) K)
    (hP_hom : P.IsWeightedHomogeneous (Sum.elim wA wy) m)
    (s : Fin β)
    (hs_red : ¬ Irreducible (dnpPolyKs sz H hH_irred P s))
    [IsDomain (MvPolynomial (Σ t : Fin β, Fin (sz t)) K ⧸ Ideal.span ({dehomog (H s)} : Set _))] :
    (evalDehomogFs
      ((algebraMap (MvPolynomial (Σ t : Fin β, Fin (sz t)) K ⧸ Ideal.span ({dehomog (H s)} : Set _))
        (FractionRing (MvPolynomial (Σ t : Fin β, Fin (sz t)) K ⧸ Ideal.span ({dehomog (H s)} : Set _)))).comp
        (Ideal.Quotient.mk (Ideal.span ({dehomog (H s)} : Set _))))
      (dehomog (MvPolynomial.rename (dnpOptEquiv sz).symm P))).totalDegree =
      (dnpPolyKs sz H hH_irred P s).totalDegree ∧
    ¬ Irreducible (evalDehomogFs
      ((algebraMap (MvPolynomial (Σ t : Fin β, Fin (sz t)) K ⧸ Ideal.span ({dehomog (H s)} : Set _))
        (FractionRing (MvPolynomial (Σ t : Fin β, Fin (sz t)) K ⧸ Ideal.span ({dehomog (H s)} : Set _)))).comp
        (Ideal.Quotient.mk (Ideal.span ({dehomog (H s)} : Set _))))
      (dehomog (MvPolynomial.rename (dnpOptEquiv sz).symm P))) := by
  classical
  have : (Ideal.span ({H s} : Set _)).IsPrime :=
    (Ideal.span_singleton_prime (hH_irred s).ne_zero).mpr (hH_irred s).prime
  have : IsDomain (MvPolynomial (Option (Σ t : Fin β, Fin (sz t))) K ⧸ Ideal.span ({H s} : Set _)) :=
    Ideal.Quotient.isDomain _
  let π_s : MvPolynomial (Option (Σ t : Fin β, Fin (sz t))) K →+*
      FractionRing (MvPolynomial (Option (Σ t : Fin β, Fin (sz t))) K ⧸ Ideal.span ({H s} : Set _)) :=
    (algebraMap _ _).comp (Ideal.Quotient.mk (Ideal.span ({H s} : Set _)))
  let π'_s : MvPolynomial (Σ t : Fin β, Fin (sz t)) K →+*
      FractionRing (MvPolynomial (Σ t : Fin β, Fin (sz t)) K ⧸ Ideal.span ({dehomog (H s)} : Set _)) :=
    (algebraMap _ _).comp (Ideal.Quotient.mk (Ideal.span ({dehomog (H s)} : Set _)))
  have : CharZero (FractionRing (MvPolynomial (Σ t : Fin β, Fin (sz t)) K ⧸ Ideal.span ({dehomog (H s)} : Set _))) :=
    charZero_of_injective_ringHom (RingHom.injective (π'_s.comp (MvPolynomial.C : K →+* _)))
  obtain ⟨Φ, hΦ_C, hΦ_none, hΦ_some⟩ :=
    exists_weighted_dehomog_iso hd hwA_z (H s) (hH_hom s) (hH_irred s)
  have hres := dehomog_poly_transfer_aux wA hwA_z wy π_s π'_s Φ hΦ_C hΦ_none hΦ_some P hP_hom
    (dnpOptEquiv sz) rfl (fun _ => rfl) (fun _ => rfl) (dnpPolyKs sz H hH_irred P s)
    (by simp only [dnpPolyKs, dnpPolyRs, π_s, MvPolynomial.map_map]) hs_red
  dsimp only [π'_s] at hres
  exact hres

/-! ## 3. Block-Split Specialization Transfer -/

/-- Reducibility over `F` implies failure of absolute irreducibility over `AlgebraicClosure F`. -/
private lemma not_isAbsIrreducible_of_not_irreducible {F : Type} [Field F] {n : ℕ}
    {f : MvPolynomial (Fin n) F} (hf : ¬ Irreducible f) :
    ¬ IsAbsIrreducible f := by
  intro habs
  apply hf
  have hinj : Function.Injective (algebraMap F (AlgebraicClosure F)) :=
    RingHom.injective _
  have hunit_of_map : ∀ g : MvPolynomial (Fin n) F,
      IsUnit (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) g) → IsUnit g := by
    intro g hg
    obtain ⟨c, hc0, hceq⟩ := mvPoly_isUnit_iff_eq_C.mp hg
    have hdeg0 : g.totalDegree = 0 := by
      have hsupp : (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) g).support = g.support := by
        ext e
        rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
        exact map_ne_zero_iff _ hinj
      rw [MvPolynomial.totalDegree, ← hsupp, ← MvPolynomial.totalDegree, hceq]
      simp
    have hgc : g = MvPolynomial.C (g.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
    have hg0 : g.coeff 0 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hgc
      rw [hgc, map_zero] at hceq
      have : (MvPolynomial.C c : MvPolynomial (Fin n) (AlgebraicClosure F)).coeff 0 = 0 := by
        rw [← hceq]; simp
      simp at this
      exact hc0 this
    exact mvPoly_isUnit_iff_eq_C.mpr ⟨g.coeff 0, hg0, hgc⟩
  refine ⟨fun hu => habs.not_isUnit (hu.map (MvPolynomial.map _)), fun a b hab => ?_⟩
  have hmap : MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f =
      MvPolynomial.map (algebraMap F (AlgebraicClosure F)) a *
      MvPolynomial.map (algebraMap F (AlgebraicClosure F)) b := by
    rw [hab, map_mul]
  rcases habs.isUnit_or_isUnit hmap with ha | hb
  · exact Or.inl (hunit_of_map a ha)
  · exact Or.inr (hunit_of_map b hb)

/-- Fraction-ring isomorphism `Frac(K[σ]/(h)) ≃+* Frac((Frac(K[Fin n_out]/(h')))[τ_in])`
when `eSplit : σ ≃ Fin n_out ⊕ τ_in` transports `h` into `K[Fin n_out]` as `h'`. -/
private lemma blockSplit_frac_iso {K : Type} [Field K] {σ τ_in : Type} {n_out : ℕ}
    (eSplit : σ ≃ Fin n_out ⊕ τ_in)
    (h : MvPolynomial σ K) (h' : MvPolynomial (Fin n_out) K)
    (hh_eq : MvPolynomial.rename eSplit h = MvPolynomial.rename Sum.inl h')
    [IsDomain (MvPolynomial σ K ⧸ Ideal.span ({h} : Set _))]
    [IsDomain (MvPolynomial (Fin n_out) K ⧸ Ideal.span ({h'} : Set _))] :
    let R'_s := MvPolynomial σ K ⧸ Ideal.span ({h} : Set _)
    let R'_h := MvPolynomial (Fin n_out) K ⧸ Ideal.span ({h'} : Set _)
    let L := FractionRing R'_h
    let S_in := MvPolynomial τ_in L
    let π'_s : MvPolynomial σ K →+* FractionRing R'_s :=
      (algebraMap R'_s (FractionRing R'_s)).comp (Ideal.Quotient.mk _)
    let π_h : MvPolynomial (Fin n_out) K →+* L :=
      (algebraMap R'_h L).comp (Ideal.Quotient.mk _)
    ∃ Θ : FractionRing R'_s ≃+* FractionRing S_in,
      (∀ c : K, Θ (π'_s (MvPolynomial.C c)) =
        algebraMap S_in (FractionRing S_in) (MvPolynomial.C (π_h (MvPolynomial.C c)))) ∧
      (∀ p : σ, Θ (π'_s (MvPolynomial.X p)) =
        algebraMap S_in (FractionRing S_in) (match eSplit p with
          | Sum.inl i => MvPolynomial.C (π_h (MvPolynomial.X i))
          | Sum.inr q => MvPolynomial.X q)) := by
  classical
  let R'_s := MvPolynomial σ K ⧸ Ideal.span ({h} : Set _)
  let R'_h := MvPolynomial (Fin n_out) K ⧸ Ideal.span ({h'} : Set _)
  let L := FractionRing R'_h
  let S_in := MvPolynomial τ_in L
  let π'_s : MvPolynomial σ K →+* FractionRing R'_s :=
    (algebraMap R'_s (FractionRing R'_s)).comp (Ideal.Quotient.mk _)
  let π_h : MvPolynomial (Fin n_out) K →+* L :=
    (algebraMap R'_h L).comp (Ideal.Quotient.mk _)
  -- Forward map `f0 : K[σ] →+* S_in`
  let f0 : MvPolynomial σ K →+* S_in :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (π_h.comp MvPolynomial.C))
      (fun p => match eSplit p with
        | Sum.inl i => MvPolynomial.C (π_h (MvPolynomial.X i))
        | Sum.inr q => MvPolynomial.X q)
  -- Express `f0` via `sumAlgEquiv` after `rename eSplit`
  let toPolyIn : MvPolynomial σ K ≃ₐ[K] MvPolynomial τ_in (MvPolynomial (Fin n_out) K) :=
    ((MvPolynomial.renameEquiv K eSplit).trans (MvPolynomial.renameEquiv K (Equiv.sumComm _ _))).trans
      (MvPolynomial.sumAlgEquiv K τ_in (Fin n_out))
  have hf0_eq : ∀ q : MvPolynomial σ K, f0 q = MvPolynomial.map π_h (toPolyIn q) := by
    have hhom : f0 = (MvPolynomial.map π_h).comp toPolyIn.toRingEquiv.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, f0, MvPolynomial.eval₂Hom_C, RingEquiv.toRingHom_eq_coe,
          RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, toPolyIn, AlgEquiv.trans_apply,
          MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C]
        change MvPolynomial.C (π_h (MvPolynomial.C c)) =
          MvPolynomial.map π_h ((MvPolynomial.sumRingEquiv (R := K) (S₁ := τ_in) (S₂ := Fin n_out))
            (MvPolynomial.C c))
        rw [MvPolynomial.sumRingEquiv_C, MvPolynomial.map_C]
      · intro p
        simp only [RingHom.comp_apply, f0, MvPolynomial.eval₂Hom_X', RingEquiv.toRingHom_eq_coe,
          RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, toPolyIn, AlgEquiv.trans_apply,
          MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
        cases hp : eSplit p with
        | inl i =>
          change MvPolynomial.C (π_h (MvPolynomial.X i)) =
            MvPolynomial.map π_h ((MvPolynomial.sumRingEquiv (R := K) (S₁ := τ_in) (S₂ := Fin n_out))
              (MvPolynomial.X (Sum.inr i)))
          rw [MvPolynomial.sumRingEquiv_X_inr, MvPolynomial.map_C]
        | inr q =>
          change MvPolynomial.X q =
            MvPolynomial.map π_h ((MvPolynomial.sumRingEquiv (R := K) (S₁ := τ_in) (S₂ := Fin n_out))
              (MvPolynomial.X (Sum.inl q)))
          rw [MvPolynomial.sumRingEquiv_X_inl, MvPolynomial.map_X]
    exact fun q => RingHom.congr_fun hhom q
  have htoPolyIn_h : toPolyIn h = MvPolynomial.C h' := by
    have hhom : (MvPolynomial.sumAlgEquiv K τ_in (Fin n_out)).toRingHom.comp
        ((MvPolynomial.rename (Equiv.sumComm (Fin n_out) τ_in)).toRingHom.comp
          (MvPolynomial.rename (Sum.inl : Fin n_out → Fin n_out ⊕ τ_in)).toRingHom) =
        (MvPolynomial.C : MvPolynomial (Fin n_out) K →+* MvPolynomial τ_in (MvPolynomial (Fin n_out) K)) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change (MvPolynomial.sumRingEquiv (R := K) (S₁ := τ_in) (S₂ := Fin n_out))
          (MvPolynomial.rename (Equiv.sumComm _ _) (MvPolynomial.rename Sum.inl (MvPolynomial.C c))) = _
        rw [MvPolynomial.rename_C, MvPolynomial.rename_C, MvPolynomial.sumRingEquiv_C]
      · intro i
        change (MvPolynomial.sumRingEquiv (R := K) (S₁ := τ_in) (S₂ := Fin n_out))
          (MvPolynomial.rename (Equiv.sumComm _ _) (MvPolynomial.rename Sum.inl (MvPolynomial.X i))) = _
        rw [MvPolynomial.rename_X, MvPolynomial.rename_X, Equiv.sumComm_apply, Sum.swap_inl,
          MvPolynomial.sumRingEquiv_X_inr]
    change (MvPolynomial.sumAlgEquiv K τ_in (Fin n_out))
      (MvPolynomial.rename (Equiv.sumComm _ _) (MvPolynomial.rename eSplit h)) = MvPolynomial.C h'
    rw [hh_eq]
    exact RingHom.congr_fun hhom h'
  have hf0_h : f0 h = 0 := by
    rw [hf0_eq, htoPolyIn_h, MvPolynomial.map_C]
    have h0 : π_h h' = 0 := by
      change (algebraMap R'_h L) (Ideal.Quotient.mk (Ideal.span ({h'} : Set _)) h') = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton h')), map_zero]
    rw [h0, map_zero]
  let f_R : R'_s →+* S_in :=
    Ideal.Quotient.lift (Ideal.span ({h} : Set _)) f0 (by
      intro q hq; rw [Ideal.mem_span_singleton] at hq; rcases hq with ⟨a, rfl⟩
      simp [hf0_h])
  have hf_R_inj : Function.Injective f_R := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    change f0 q = 0 at hx
    rw [hf0_eq] at hx
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hdvd_C : MvPolynomial.C h' ∣ toPolyIn q := by
      rw [(toPolyIn q).as_sum]
      refine Finset.dvd_sum fun e _ => ?_
      have hc0 : π_h ((toPolyIn q).coeff e) = 0 := by
        have := congrArg (fun p => p.coeff e) hx
        simpa [MvPolynomial.coeff_map] using this
      have hmk0 : Ideal.Quotient.mk (Ideal.span ({h'} : Set _)) ((toPolyIn q).coeff e) = 0 :=
        IsFractionRing.injective R'_h L (by simpa [π_h] using hc0)
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hmk0
      rcases hmk0 with ⟨a, ha⟩
      refine ⟨MvPolynomial.monomial e a, ?_⟩
      rw [MvPolynomial.C_mul_monomial, ha]
    rcases hdvd_C with ⟨Q, hQ⟩
    refine ⟨toPolyIn.symm Q, ?_⟩
    have := congrArg toPolyIn.symm hQ
    rw [AlgEquiv.symm_apply_apply, map_mul, ← htoPolyIn_h, AlgEquiv.symm_apply_apply] at this
    exact this
  let f_R' : R'_s →+* FractionRing S_in :=
    (algebraMap S_in (FractionRing S_in)).comp f_R
  have hf_R'_inj : Function.Injective f_R' :=
    (IsFractionRing.injective S_in (FractionRing S_in)).comp hf_R_inj
  let f_K : FractionRing R'_s →+* FractionRing S_in := IsFractionRing.lift hf_R'_inj
  have hf_mk : ∀ q, f_K (π'_s q) = algebraMap S_in (FractionRing S_in) (f0 q) := by
    intro q
    change IsFractionRing.lift hf_R'_inj
      (algebraMap R'_s (FractionRing R'_s) (Ideal.Quotient.mk _ q)) = _
    rw [IsFractionRing.lift_algebraMap]
    change algebraMap S_in (FractionRing S_in) (f_R (Ideal.Quotient.mk _ q)) = _
    rw [Ideal.Quotient.lift_mk]
  have hf_C : ∀ c : K, f_K (π'_s (MvPolynomial.C c)) =
      algebraMap S_in (FractionRing S_in) (MvPolynomial.C (π_h (MvPolynomial.C c))) := by
    intro c; rw [hf_mk]; simp [f0]
  have hf_X : ∀ p : σ, f_K (π'_s (MvPolynomial.X p)) =
      algebraMap S_in (FractionRing S_in) (match eSplit p with
        | Sum.inl i => MvPolynomial.C (π_h (MvPolynomial.X i))
        | Sum.inr q => MvPolynomial.X q) := by
    intro p; rw [hf_mk]; simp [f0]
  -- Backward map `g0 : K[Fin n_out] →+* FractionRing R'_s`
  let g0 : MvPolynomial (Fin n_out) K →+* FractionRing R'_s :=
    π'_s.comp (MvPolynomial.rename (fun i => eSplit.symm (Sum.inl i))).toRingHom
  have hg0_h' : g0 h' = 0 := by
    have hren : MvPolynomial.rename (fun i => eSplit.symm (Sum.inl i)) h' = h := by
      have h1 : MvPolynomial.rename eSplit.symm (MvPolynomial.rename eSplit h) = h := by
        rw [MvPolynomial.rename_rename]; simp
      rw [← h1, hh_eq, MvPolynomial.rename_rename]
      rfl
    change π'_s (MvPolynomial.rename (fun i => eSplit.symm (Sum.inl i)) h') = 0
    rw [hren]
    change (algebraMap R'_s (FractionRing R'_s)) (Ideal.Quotient.mk (Ideal.span ({h} : Set _)) h) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton h)), map_zero]
  let g_R' : R'_h →+* FractionRing R'_s :=
    Ideal.Quotient.lift (Ideal.span ({h'} : Set _)) g0 (by
      intro q hq; rw [Ideal.mem_span_singleton] at hq; rcases hq with ⟨a, rfl⟩
      simp [hg0_h'])
  have hf_g0 : f_K.comp g0 = ((algebraMap S_in (FractionRing S_in)).comp MvPolynomial.C).comp π_h := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, g0, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.rename_C, hf_C]
    · intro i
      simp only [RingHom.comp_apply, g0, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.rename_X, hf_X, Equiv.apply_symm_apply]
  have hf_gR' : f_K.comp g_R' =
      ((algebraMap S_in (FractionRing S_in)).comp MvPolynomial.C).comp (algebraMap R'_h L) := by
    apply RingHom.ext; intro x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change f_K (g_R' (Ideal.Quotient.mk _ a)) = _
    rw [Ideal.Quotient.lift_mk]
    exact RingHom.congr_fun hf_g0 a
  have hg_R'_inj : Function.Injective g_R' :=
    Function.Injective.of_comp (f := f_K) (by
      rw [← RingHom.coe_comp, hf_gR']
      exact ((IsFractionRing.injective S_in (FractionRing S_in)).comp (MvPolynomial.C_injective τ_in L)).comp
        (IsFractionRing.injective R'_h L))
  let g_L : L →+* FractionRing R'_s := IsFractionRing.lift hg_R'_inj
  have hf_gL : f_K.comp g_L = (algebraMap S_in (FractionRing S_in)).comp MvPolynomial.C := by
    apply IsFractionRing.ringHom_ext (A := R'_h)
    intro x
    simp only [RingHom.comp_apply]
    change f_K (IsFractionRing.lift hg_R'_inj (algebraMap R'_h L x)) = _
    rw [IsFractionRing.lift_algebraMap]
    exact RingHom.congr_fun hf_gR' x
  let g_S : S_in →+* FractionRing R'_s :=
    MvPolynomial.eval₂Hom g_L (fun q => π'_s (MvPolynomial.X (eSplit.symm (Sum.inr q))))
  have hf_gS : f_K.comp g_S = algebraMap S_in (FractionRing S_in) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, g_S, MvPolynomial.eval₂Hom_C]
      exact RingHom.congr_fun hf_gL a
    · intro q
      simp only [RingHom.comp_apply, g_S, MvPolynomial.eval₂Hom_X', hf_X, Equiv.apply_symm_apply]
  have hg_S_inj : Function.Injective g_S :=
    Function.Injective.of_comp (f := f_K) (by
      rw [← RingHom.coe_comp, hf_gS]
      exact IsFractionRing.injective S_in (FractionRing S_in))
  let g_K : FractionRing S_in →+* FractionRing R'_s := IsFractionRing.lift hg_S_inj
  have hf_gK : f_K.comp g_K = RingHom.id _ := by
    apply IsFractionRing.ringHom_ext (A := S_in)
    intro p
    simp only [RingHom.comp_apply, RingHom.id_apply]
    change f_K (IsFractionRing.lift hg_S_inj (algebraMap S_in (FractionRing S_in) p)) = _
    rw [IsFractionRing.lift_algebraMap]
    exact RingHom.congr_fun hf_gS p
  have hg_fK : g_K.comp f_K = RingHom.id _ := by
    apply IsFractionRing.ringHom_ext (A := R'_s)
    intro x; obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [RingHom.comp_apply, RingHom.id_apply]
    change g_K (f_K (π'_s q)) = π'_s q
    rw [hf_mk]
    change IsFractionRing.lift hg_S_inj (algebraMap S_in (FractionRing S_in) (f0 q)) = π'_s q
    rw [IsFractionRing.lift_algebraMap]
    have hcomp : g_S.comp f0 = π'_s := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, f0, MvPolynomial.eval₂Hom_C, g_S]
        rw [MvPolynomial.eval₂Hom_C]
        change g_L (algebraMap R'_h L (Ideal.Quotient.mk _ (MvPolynomial.C c))) = _
        rw [IsFractionRing.lift_algebraMap, Ideal.Quotient.lift_mk]
        simp [g0]
      · intro p
        simp only [RingHom.comp_apply, f0, MvPolynomial.eval₂Hom_X']
        cases hp : eSplit p with
        | inl i =>
          dsimp only [g_S]; rw [MvPolynomial.eval₂Hom_C]
          change g_L (algebraMap R'_h L (Ideal.Quotient.mk _ (MvPolynomial.X i))) = _
          rw [IsFractionRing.lift_algebraMap, Ideal.Quotient.lift_mk]
          simp only [g0, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
            MvPolynomial.rename_X]
          have hp' : eSplit.symm (Sum.inl i) = p := by rw [← hp, Equiv.symm_apply_apply]
          rw [hp']
        | inr q' =>
          dsimp only [g_S]; rw [MvPolynomial.eval₂Hom_X']
          have hp' : eSplit.symm (Sum.inr q') = p := by rw [← hp, Equiv.symm_apply_apply]
          rw [hp']
    exact RingHom.congr_fun hcomp q
  exact ⟨ringEquivOfInv f_K g_K hg_fK hf_gK, hf_C, hf_X⟩

/-- Specialization bridge for `s ∉ T₀`: if `P₁ mod h_s` is reducible of degree `≥ 2` in `F_s[Fin r]`,
then `toFieldPoly π_h (blockSplitPoly sz T₀ P₁)` is not absolutely irreducible over `L_s`. -/
private lemma blockSplit_specialization_reducible {K : Type} [Field K]
    {β r : ℕ} (sz : Fin β → ℕ) (T₀ : Finset (Fin β))
    (P₁ : MvPolynomial ((Σ t : Fin β, Fin (sz t)) ⊕ Fin r) K)
    (h_s : MvPolynomial (Σ t : Fin β, Fin (sz t)) K)
    (h'_s : MvPolynomial (Fin (Fintype.card {p : Σ t : Fin β, Fin (sz t) // p.1 ∉ T₀})) K)
    (hh_vars : ∀ p ∈ h_s.vars, p.1 ∉ T₀)
    (hh_eq : MvPolynomial.rename (fun i => ((blockOutEquiv sz T₀).symm i).1) h'_s = h_s)
    [IsDomain (MvPolynomial (Σ t : Fin β, Fin (sz t)) K ⧸ Ideal.span ({h_s} : Set _))]
    [IsDomain (MvPolynomial (Fin (Fintype.card {p : Σ t : Fin β, Fin (sz t) // p.1 ∉ T₀})) K ⧸
      Ideal.span ({h'_s} : Set _))]
    (hP₁_deg2 : 2 ≤ (evalDehomogFs
      ((algebraMap (MvPolynomial (Σ t : Fin β, Fin (sz t)) K ⧸ Ideal.span ({h_s} : Set _))
        (FractionRing (MvPolynomial (Σ t : Fin β, Fin (sz t)) K ⧸ Ideal.span ({h_s} : Set _)))).comp
        (Ideal.Quotient.mk (Ideal.span ({h_s} : Set _)))) P₁).totalDegree)
    (hP₁_red : ¬ Irreducible (evalDehomogFs
      ((algebraMap (MvPolynomial (Σ t : Fin β, Fin (sz t)) K ⧸ Ideal.span ({h_s} : Set _))
        (FractionRing (MvPolynomial (Σ t : Fin β, Fin (sz t)) K ⧸ Ideal.span ({h_s} : Set _)))).comp
        (Ideal.Quotient.mk (Ideal.span ({h_s} : Set _)))) P₁)) :
    let R'_h := MvPolynomial (Fin (Fintype.card {p : Σ t : Fin β, Fin (sz t) // p.1 ∉ T₀})) K ⧸
      Ideal.span ({h'_s} : Set _)
    let π_h : MvPolynomial (Fin (Fintype.card {p : Σ t : Fin β, Fin (sz t) // p.1 ∉ T₀})) K →+*
        FractionRing R'_h :=
      (algebraMap R'_h (FractionRing R'_h)).comp (Ideal.Quotient.mk _)
    ¬ IsAbsIrreducible (toFieldPoly π_h (blockSplitPoly sz T₀ P₁)) := by
  classical
  let σ := (Σ t : Fin β, Fin (sz t))
  let n_out := Fintype.card {p : σ // p.1 ∉ T₀}
  let τ_in := {p : σ // p.1 ∈ T₀}
  let eSplit : σ ≃ Fin n_out ⊕ τ_in :=
    { toFun := fun p => if hp : p.1 ∈ T₀ then Sum.inr ⟨p, hp⟩
        else Sum.inl (blockOutEquiv sz T₀ ⟨p, hp⟩)
      invFun := fun x => match x with
        | Sum.inl i => ((blockOutEquiv sz T₀).symm i).1
        | Sum.inr q => q.1
      left_inv := fun p => by by_cases hp : p.1 ∈ T₀ <;> simp [hp]
      right_inv := fun x => by
        cases x with
        | inl i =>
          have hi : ((blockOutEquiv sz T₀).symm i).1.1 ∉ T₀ := ((blockOutEquiv sz T₀).symm i).2
          simp [hi]
        | inr q => simp [q.2] }
  have heSplit_h : MvPolynomial.rename eSplit h_s = MvPolynomial.rename Sum.inl h'_s := by
    rw [← hh_eq, MvPolynomial.rename_rename]
    have hfun : (⇑eSplit ∘ fun i => ((blockOutEquiv sz T₀).symm i).1) = Sum.inl := by
      funext i
      have hi : ((blockOutEquiv sz T₀).symm i).1.1 ∉ T₀ := ((blockOutEquiv sz T₀).symm i).2
      simp [eSplit, hi]
    rw [hfun]
  let R'_s := MvPolynomial σ K ⧸ Ideal.span ({h_s} : Set _)
  let R'_h := MvPolynomial (Fin n_out) K ⧸ Ideal.span ({h'_s} : Set _)
  let L := FractionRing R'_h
  let S_in := MvPolynomial τ_in L
  let π'_s : MvPolynomial σ K →+* FractionRing R'_s :=
    (algebraMap R'_s (FractionRing R'_s)).comp (Ideal.Quotient.mk _)
  let π_h : MvPolynomial (Fin n_out) K →+* L :=
    (algebraMap R'_h L).comp (Ideal.Quotient.mk _)
  obtain ⟨Θ, hΘ_C, hΘ_X⟩ := blockSplit_frac_iso eSplit h_s h'_s heSplit_h
  -- View `toFieldPoly π_h (blockSplitPoly sz T₀ P₁) ∈ L[Fin n_in]` as `G_in ∈ S_in[Fin r]`
  let toSinY : MvPolynomial (Fin (Fintype.card (τ_in ⊕ Fin r))) L ≃ₐ[L] MvPolynomial (Fin r) S_in :=
    ((MvPolynomial.renameEquiv L (blockInEquiv sz T₀).symm).trans
      (MvPolynomial.renameEquiv L (Equiv.sumComm τ_in (Fin r)))).trans
      (MvPolynomial.sumAlgEquiv L (Fin r) τ_in)
  let F_Ls : MvPolynomial (Fin (Fintype.card (τ_in ⊕ Fin r))) L :=
    toFieldPoly π_h (blockSplitPoly sz T₀ P₁)
  let G_in : MvPolynomial (Fin r) S_in := toSinY F_Ls
  let P₁_Fs : MvPolynomial (Fin r) (FractionRing R'_s) := evalDehomogFs π'_s P₁
  have hGin_eq : MvPolynomial.map (algebraMap S_in (FractionRing S_in)) G_in =
      MvPolynomial.map Θ.toRingHom P₁_Fs := by
    have hhom : ((MvPolynomial.map (algebraMap S_in (FractionRing S_in))).comp
        (toSinY.toRingEquiv.toRingHom.comp ((toFieldPoly π_h).comp
          (MvPolynomial.rename (blockSplitEquiv sz T₀)).toRingHom))) =
        (MvPolynomial.map Θ.toRingHom).comp (evalDehomogFsHom π'_s) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          MvPolynomial.rename_C, toFieldPoly, evalDehomogFsHom, MvPolynomial.eval₂Hom_C, MvPolynomial.map_C,
          RingEquiv.coe_toRingHom, AlgEquiv.coe_ringEquiv, toSinY, AlgEquiv.trans_apply,
          MvPolynomial.renameEquiv_apply, RingEquiv.toRingHom_eq_coe]
        change MvPolynomial.map (algebraMap S_in (FractionRing S_in))
          ((MvPolynomial.sumRingEquiv (R := L) (S₁ := Fin r) (S₂ := τ_in))
            (MvPolynomial.C (π_h (MvPolynomial.C c)))) = MvPolynomial.C (Θ (π'_s (MvPolynomial.C c)))
        rw [MvPolynomial.sumRingEquiv_C, MvPolynomial.map_C, hΘ_C]
      · intro x; cases x with
        | inl p =>
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
            MvPolynomial.rename_X, evalDehomogFsHom, MvPolynomial.eval₂Hom_X', MvPolynomial.map_C,
            RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
          rw [hΘ_X]
          by_cases hp : p.1 ∈ T₀
          · simp only [eSplit, blockSplitEquiv, Equiv.coe_fn_mk, hp, ↓reduceDIte, toFieldPoly,
              MvPolynomial.eval₂Hom_X', RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
              AlgEquiv.coe_toRingEquiv, toSinY, AlgEquiv.trans_apply,
              MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, Equiv.symm_apply_apply]
            change MvPolynomial.map (algebraMap S_in (FractionRing S_in))
              ((MvPolynomial.sumRingEquiv (R := L) (S₁ := Fin r) (S₂ := τ_in))
                (MvPolynomial.X (Sum.inr ⟨p, hp⟩))) = _
            rw [MvPolynomial.sumRingEquiv_X_inr, MvPolynomial.map_C]
          · simp only [eSplit, blockSplitEquiv, Equiv.coe_fn_mk, hp, ↓reduceDIte, toFieldPoly,
              MvPolynomial.eval₂Hom_X', RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
              AlgEquiv.coe_toRingEquiv, toSinY, AlgEquiv.trans_apply,
              MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C]
            change MvPolynomial.map (algebraMap S_in (FractionRing S_in))
              ((MvPolynomial.sumRingEquiv (R := L) (S₁ := Fin r) (S₂ := τ_in))
                (MvPolynomial.C (π_h (MvPolynomial.X (blockOutEquiv sz T₀ ⟨p, hp⟩))))) = _
            rw [MvPolynomial.sumRingEquiv_C, MvPolynomial.map_C]
        | inr j =>
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
            MvPolynomial.rename_X, evalDehomogFsHom, MvPolynomial.eval₂Hom_X', MvPolynomial.map_X]
          have hb : blockSplitEquiv sz T₀ (Sum.inr j) =
              Sum.inr (blockInEquiv sz T₀ (Sum.inr j)) := rfl
          rw [hb]
          simp only [toFieldPoly, MvPolynomial.eval₂Hom_X', RingEquiv.toRingHom_eq_coe,
            RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, toSinY, AlgEquiv.trans_apply,
            MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, Equiv.symm_apply_apply]
          change MvPolynomial.map (algebraMap S_in (FractionRing S_in))
            ((MvPolynomial.sumRingEquiv (R := L) (S₁ := Fin r) (S₂ := τ_in))
              (MvPolynomial.X (Sum.inl j))) = _
          rw [MvPolynomial.sumRingEquiv_X_inl, MvPolynomial.map_X]
    have h := RingHom.congr_fun hhom P₁
    simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv,
      G_in, F_Ls, P₁_Fs, evalDehomogFs, blockSplitPoly] using h
  -- Since `2 ≤ P₁_Fs.totalDegree` and `¬ Irreducible P₁_Fs`, `P₁_Fs = U * V` with positive degrees
  have hP₁_deg2' : 2 ≤ P₁_Fs.totalDegree := hP₁_deg2
  have hP₁_ne0 : P₁_Fs ≠ 0 := by intro h0; simp [h0] at hP₁_deg2'
  have hP₁_nu : ¬ IsUnit P₁_Fs := by
    intro hu; obtain ⟨c, _, hc⟩ := mvPoly_isUnit_iff_eq_C.mp hu
    rw [hc] at hP₁_deg2'; simp at hP₁_deg2'
  have hex_fac : ∃ U V : MvPolynomial (Fin r) (FractionRing R'_s),
      P₁_Fs = U * V ∧ 0 < U.totalDegree ∧ 0 < V.totalDegree := by
    by_contra hno
    push_neg at hno
    apply hP₁_red
    refine ⟨hP₁_nu, fun a b hab => ?_⟩
    have ha0 : a ≠ 0 := by rintro rfl; simp at hab; exact hP₁_ne0 hab
    have hb0 : b ≠ 0 := by rintro rfl; simp at hab; exact hP₁_ne0 hab
    by_cases ha_pos : 0 < a.totalDegree
    · have hb0_deg : b.totalDegree = 0 := Nat.eq_zero_of_le_zero (hno a b hab ha_pos)
      right
      have hbc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hb0_deg
      exact mvPoly_isUnit_iff_eq_C.mpr ⟨b.coeff 0, fun h0 => hb0 (by rw [hbc, h0, map_zero]), hbc⟩
    · have ha0_deg : a.totalDegree = 0 := by omega
      left
      have hac := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ha0_deg
      exact mvPoly_isUnit_iff_eq_C.mpr ⟨a.coeff 0, fun h0 => ha0 (by rw [hac, h0, map_zero]), hac⟩
  rcases hex_fac with ⟨U, V, hUV, hU_pos, hV_pos⟩
  have hmap_deg : ∀ g : MvPolynomial (Fin r) (FractionRing R'_s),
      (MvPolynomial.map Θ.toRingHom g).totalDegree = g.totalDegree := by
    intro g
    have hsupp : (MvPolynomial.map Θ.toRingHom g).support = g.support := by
      ext e
      rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
      exact map_ne_zero_iff Θ.toRingHom Θ.injective
    rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree, hsupp]
  have hGin_red : ∃ U₀ V₀ : MvPolynomial (Fin r) S_in,
      G_in = U₀ * V₀ ∧ 0 < U₀.totalDegree ∧ 0 < V₀.totalDegree := by
    refine reducible_of_reducible_fractionRing ⟨MvPolynomial.map Θ.toRingHom U,
      MvPolynomial.map Θ.toRingHom V, ?_, ?_, ?_⟩
    · rw [hGin_eq, hUV, map_mul]
    · rw [hmap_deg]; exact hU_pos
    · rw [hmap_deg]; exact hV_pos
  rcases hGin_red with ⟨U₀, V₀, hG_UV, hU₀_pos, hV₀_pos⟩
  have hnot_unit : ∀ W : MvPolynomial (Fin r) S_in, 0 < W.totalDegree → ¬ IsUnit W := by
    intro W hW_pos hu
    rcases hu.exists_right_inv with ⟨W', hWW'⟩
    have hW0 : W ≠ 0 := by intro h0; simp [h0] at hW_pos
    have hW'0 : W' ≠ 0 := by intro h0; rw [h0, mul_zero] at hWW'; exact one_ne_zero hWW'.symm
    have hdeg := MvPolynomial.totalDegree_mul_of_isDomain hW0 hW'0
    rw [hWW'] at hdeg
    simp at hdeg
    omega
  have hF_not_irred : ¬ Irreducible F_Ls := by
    intro hirr
    have hG_irr : Irreducible G_in :=
      (MulEquiv.irreducible_iff toSinY.toMulEquiv).mpr hirr
    rcases hG_irr.isUnit_or_isUnit hG_UV with hU0u | hV0u
    · exact hnot_unit U₀ hU₀_pos hU0u
    · exact hnot_unit V₀ hV₀_pos hV0u
  exact not_isAbsIrreducible_of_not_irreducible hF_not_irred

/-! ## 4. Assembly of `disjoint_block_nonprime_SI` -/

/-- The `Fin n'`-degree of `toFieldPoly (algebraMap K[Fin n] Frac(K[Fin n])) F` is at most
`F.totalDegree`, and at least the `Sum.inr`-degree of any monomial in `F.support`. -/
private lemma toFieldPoly_frac_totalDegree_bounds {K : Type} [Field K] {n n' : ℕ}
    (F : MvPolynomial (Fin n ⊕ Fin n') K) :
    let F_frac := toFieldPoly (F := FractionRing (MvPolynomial (Fin n) K))
      (algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))) F
    F_frac.totalDegree ≤ F.totalDegree ∧
      ∀ e ∈ F.support, (e.comapDomain Sum.inr Sum.inr_injective.injOn).sum (fun _ k => k) ≤
        F_frac.totalDegree := by
  classical
  let P_u : MvPolynomial (Fin n') (MvPolynomial (Fin n) K) :=
    (MvPolynomial.sumAlgEquiv K (Fin n') (Fin n)) (MvPolynomial.rename (Equiv.sumComm _ _) F)
  have htf : toFieldPoly (F := FractionRing (MvPolynomial (Fin n) K))
      (algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))) F =
      MvPolynomial.map (algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))) P_u := by
    have hhom : toFieldPoly (F := FractionRing (MvPolynomial (Fin n) K))
        (algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))) =
        (MvPolynomial.map (algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)))).comp
          ((MvPolynomial.sumAlgEquiv K (Fin n') (Fin n)).toRingEquiv.toRingHom.comp
            (MvPolynomial.rename (Equiv.sumComm (Fin n) (Fin n'))).toRingHom) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          MvPolynomial.rename_C, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
          AlgEquiv.coe_toRingEquiv, toFieldPoly, MvPolynomial.eval₂Hom_C]
        change _ = MvPolynomial.map _ ((MvPolynomial.sumRingEquiv (R := K) (S₁ := Fin n') (S₂ := Fin n))
          (MvPolynomial.C c))
        rw [MvPolynomial.sumRingEquiv_C, MvPolynomial.map_C]
      · intro x; cases x with
        | inl i =>
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
            MvPolynomial.rename_X, Equiv.sumComm_apply, Sum.swap_inl, RingEquiv.toRingHom_eq_coe,
            RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, toFieldPoly, MvPolynomial.eval₂Hom_X']
          change _ = MvPolynomial.map _ ((MvPolynomial.sumRingEquiv (R := K) (S₁ := Fin n') (S₂ := Fin n))
            (MvPolynomial.X (Sum.inr i)))
          rw [MvPolynomial.sumRingEquiv_X_inr, MvPolynomial.map_C]
        | inr j =>
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
            MvPolynomial.rename_X, Equiv.sumComm_apply, Sum.swap_inr, RingEquiv.toRingHom_eq_coe,
            RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, toFieldPoly, MvPolynomial.eval₂Hom_X']
          change _ = MvPolynomial.map _ ((MvPolynomial.sumRingEquiv (R := K) (S₁ := Fin n') (S₂ := Fin n))
            (MvPolynomial.X (Sum.inl j)))
          rw [MvPolynomial.sumRingEquiv_X_inl, MvPolynomial.map_X]
    exact RingHom.congr_fun hhom F
  have hsupp : (MvPolynomial.map (algebraMap (MvPolynomial (Fin n) K)
      (FractionRing (MvPolynomial (Fin n) K))) P_u).support = P_u.support := by
    ext α
    rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    exact map_ne_zero_iff _ (IsFractionRing.injective _ _)
  dsimp only
  rw [htf, MvPolynomial.totalDegree, hsupp]
  constructor
  · refine Finset.sup_le fun α hα => ?_
    obtain ⟨β, hβ⟩ := MvPolynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp hα)
    have hF_ne : F.coeff (β.mapDomain Sum.inl + α.mapDomain Sum.inr) ≠ 0 := by
      rw [← coeff_coeff_sumAlgEquiv_comm]
      exact MvPolynomial.mem_support_iff.mp hβ
    have hmem : β.mapDomain Sum.inl + α.mapDomain Sum.inr ∈ F.support :=
      MvPolynomial.mem_support_iff.mpr hF_ne
    have hsum : (β.mapDomain Sum.inl + α.mapDomain Sum.inr).sum (fun _ k => k) =
        β.sum (fun _ k => k) + α.sum (fun _ k => k) := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    have hle := Finset.le_sup (f := fun s => s.sum fun _ k => k) hmem
    rw [hsum] at hle
    exact le_trans (Nat.le_add_left _ _) hle
  · intro e he
    set α := e.comapDomain Sum.inr Sum.inr_injective.injOn
    set β := e.comapDomain Sum.inl Sum.inl_injective.injOn
    have heq : β.mapDomain Sum.inl + α.mapDomain Sum.inr = e := by
      have hinl : ∀ (γ : Fin n →₀ ℕ) (i : Fin n),
          (γ.mapDomain Sum.inl : Fin n ⊕ Fin n' →₀ ℕ) (Sum.inl i) = γ i := by
        intro γ i
        induction γ using Finsupp.induction with
        | zero => simp
        | single_add w k γ' _ _ ih =>
          rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply, Finsupp.add_apply, ih]
          simp [Finsupp.single_apply]
      have hinr : ∀ (γ : Fin n' →₀ ℕ) (j : Fin n'),
          (γ.mapDomain Sum.inr : Fin n ⊕ Fin n' →₀ ℕ) (Sum.inr j) = γ j := by
        intro γ j
        induction γ using Finsupp.induction with
        | zero => simp
        | single_add w k γ' _ _ ih =>
          rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply, Finsupp.add_apply, ih]
          simp [Finsupp.single_apply]
      ext x; cases x with
      | inl i =>
        rw [Finsupp.add_apply, hinl]
        have h0 : (α.mapDomain Sum.inr : Fin n ⊕ Fin n' →₀ ℕ) (Sum.inl i) = 0 := by
          rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨_, h⟩; exact Sum.inr_ne_inl h
        rw [h0, add_zero]; rfl
      | inr j =>
        rw [Finsupp.add_apply, hinr]
        have h0 : (β.mapDomain Sum.inl : Fin n ⊕ Fin n' →₀ ℕ) (Sum.inr j) = 0 := by
          rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨_, h⟩; exact Sum.inl_ne_inr h
        rw [h0, zero_add]; rfl
    have hα_mem : α ∈ P_u.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0
      have : (P_u.coeff α).coeff β = 0 := by rw [h0]; rfl
      rw [coeff_coeff_sumAlgEquiv_comm, heq] at this
      exact MvPolynomial.mem_support_iff.mp he this
    exact Finset.le_sup (f := fun s => s.sum fun _ k => k) hα_mem

/-- Step 4b of `disjoint_block_nonprime_SI`: given a block split `T₀` with
`IsAbsIrredOverFrac (blockSplitPoly sz T₀ P₁)` and `2 ≤ m₁ ≤ d ≤ 3`, bound `(S_I \ T₀).card ≤ 10 * d`
via `quad_specialization_bound` (`m₁ = 2`) or `cubic_specialization_bound` (`m₁ = 3`). -/
private lemma disjoint_block_nonprime_SI_step4b {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {β d m r : ℕ} (hd : 2 ≤ d) (hd3 : d ≤ 3)
    (sz : Fin β → ℕ)
    (wA : Option (Σ s : Fin β, Fin (sz s)) → ℕ)
    (hwA_z : wA none = 1) (hwA_pos : ∀ v, 1 ≤ wA v ∧ wA v < d)
    (wy : Fin r → ℕ)
    (H : Fin β → MvPolynomial (Option (Σ s : Fin β, Fin (sz s))) K)
    (hH_hom : ∀ s, (H s).IsWeightedHomogeneous wA d)
    (hH_irred : ∀ s, Irreducible (H s))
    (hH_nz : ∀ s, ¬ MvPolynomial.X none ∣ H s)
    (hH_vars : ∀ s v, v ∈ (H s).vars → v = none ∨ ∃ j, v = some ⟨s, j⟩)
    (P : MvPolynomial (Option (Σ s : Fin β, Fin (sz s)) ⊕ Fin r) K)
    (hP_hom : P.IsWeightedHomogeneous (Sum.elim wA wy) m)
    (S_I : Finset (Fin β))
    (hS_I : ∀ s ∈ S_I, ¬ Irreducible (dnpPolyKs sz H hH_irred P s))
    (T₀ : Finset (Fin β))
    (hT₀_card : T₀.card ≤ m - 1) (hmd : m ≤ d)
    (hdeg2 : ∀ s : Fin β, 2 ≤ (dnpPolyKs sz H hH_irred P s).totalDegree)
    (hF_abs : IsAbsIrredOverFrac (blockSplitPoly sz T₀ (dehomog (MvPolynomial.rename (dnpOptEquiv sz).symm P))))
    (hF_deg : (blockSplitPoly sz T₀ (dehomog (MvPolynomial.rename (dnpOptEquiv sz).symm P))).totalDegree ≤ d)
    (hm₁_bounds :
      2 ≤ (toFieldPoly (F := FractionRing (MvPolynomial (Fin (Fintype.card {p : Σ s : Fin β, Fin (sz s) // p.1 ∉ T₀})) K))
        (algebraMap (MvPolynomial (Fin (Fintype.card {p : Σ s : Fin β, Fin (sz s) // p.1 ∉ T₀})) K) _)
        (blockSplitPoly sz T₀ (dehomog (MvPolynomial.rename (dnpOptEquiv sz).symm P)))).totalDegree ∧
      (toFieldPoly (F := FractionRing (MvPolynomial (Fin (Fintype.card {p : Σ s : Fin β, Fin (sz s) // p.1 ∉ T₀})) K))
        (algebraMap (MvPolynomial (Fin (Fintype.card {p : Σ s : Fin β, Fin (sz s) // p.1 ∉ T₀})) K) _)
        (blockSplitPoly sz T₀ (dehomog (MvPolynomial.rename (dnpOptEquiv sz).symm P)))).totalDegree ≤ d) :
    S_I.card ≤ 2 + 10 * d := by
  classical
  let σ := (Σ s : Fin β, Fin (sz s))
  let P₁ : MvPolynomial (σ ⊕ Fin r) K := dehomog (MvPolynomial.rename (dnpOptEquiv sz).symm P)
  let n_out := Fintype.card {p : σ // p.1 ∉ T₀}
  let n_in := Fintype.card ({p : σ // p.1 ∈ T₀} ⊕ Fin r)
  let F_split : MvPolynomial (Fin n_out ⊕ Fin n_in) K := blockSplitPoly sz T₀ P₁
  let m₁ := (toFieldPoly (F := FractionRing (MvPolynomial (Fin n_out) K))
    (algebraMap (MvPolynomial (Fin n_out) K) _) F_split).totalDegree
  -- Project `h_s = dehomog (H s)` into `K[Fin n_out]` for `s ∈ S_I \ T₀`
  let evalOut : MvPolynomial σ K →ₐ[K] MvPolynomial (Fin n_out) K :=
    MvPolynomial.aeval (fun p : σ =>
      if hp : p.1 ∉ T₀ then MvPolynomial.X (blockOutEquiv sz T₀ ⟨p, hp⟩) else 0)
  let embedOut : Fin n_out → σ := fun i => ((blockOutEquiv sz T₀).symm i).1
  have heval_embed : ∀ g : MvPolynomial (Fin n_out) K,
      evalOut (MvPolynomial.rename embedOut g) = g := by
    have hhom : evalOut.toRingHom.comp (MvPolynomial.rename embedOut).toRingHom = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [evalOut]
      · intro i
        simp only [RingHom.comp_apply, RingHom.id_apply, AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom, MvPolynomial.rename_X, evalOut, MvPolynomial.aeval_X, embedOut]
        have hi : ((blockOutEquiv sz T₀).symm i).1.1 ∉ T₀ := ((blockOutEquiv sz T₀).symm i).2
        simp [hi]
    exact fun g => RingHom.congr_fun hhom g
  have hhs_vars : ∀ s : Fin β, ∀ p ∈ (dehomog (H s)).vars, p.1 = s := by
    intro s p hp
    rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.mem_degrees] at hp
    rcases hp with ⟨e', he', hep⟩
    have hsum_eq : dehomog (H s) = ∑ e ∈ (H s).support,
        MvPolynomial.monomial (e.comapDomain some (Option.some_injective _).injOn) ((H s).coeff e) := by
      conv_lhs => rw [(H s).as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ => dehomog_monomial e ((H s).coeff e)
    have hex : ∃ e ∈ (H s).support, e.comapDomain some (Option.some_injective _).injOn = e' := by
      by_contra hno; push_neg at hno
      have h0 : (dehomog (H s)).coeff e' = 0 := by
        rw [hsum_eq, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun e he => ?_
        rw [MvPolynomial.coeff_monomial, if_neg (hno e he)]
      exact he' h0
    rcases hex with ⟨e, he, rfl⟩
    have hsome_mem : some p ∈ (H s).vars :=
      mem_vars_of_mem_support he (by simpa [Finsupp.mem_support_iff] using hep)
    rcases hH_vars s (some p) hsome_mem with hnone | ⟨j, hEq⟩
    · exact absurd hnone (Option.some_ne_none p)
    · have hp_eq : p = ⟨s, j⟩ := Option.some.inj hEq
      rw [hp_eq]
  let mkH' : Fin β → MvPolynomial (Fin n_out) K := fun s => evalOut (dehomog (H s))
  have hembed_mkH' : ∀ s : Fin β, s ∉ T₀ →
      MvPolynomial.rename embedOut (mkH' s) = dehomog (H s) := by
    intro s hsT
    have hvars : ∀ p ∈ (dehomog (H s)).vars, p.1 ∉ T₀ := fun p hp => by
      rw [hhs_vars s p hp]; exact hsT
    have hfg : ∀ p ∈ (dehomog (H s)).vars,
        (MvPolynomial.rename embedOut (evalOut (MvPolynomial.X p))) = MvPolynomial.X p := by
      intro p hp
      have hp' := hvars p hp
      simp [evalOut, hp', embedOut]
    have h1 : MvPolynomial.rename embedOut (evalOut (dehomog (H s))) =
        MvPolynomial.aeval (fun p => MvPolynomial.rename embedOut (evalOut (MvPolynomial.X p)))
          (dehomog (H s)) := by
      have hhom : (MvPolynomial.rename embedOut).comp evalOut =
          MvPolynomial.aeval (fun p => MvPolynomial.rename embedOut (evalOut (MvPolynomial.X p))) := by
        apply MvPolynomial.algHom_ext
        intro p; simp
      exact AlgHom.congr_fun hhom (dehomog (H s))
    dsimp only [mkH']; rw [h1]
    conv_lhs => rw [(dehomog (H s)).as_sum]
    conv_rhs => rw [(dehomog (H s)).as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    congr 1
    rw [Finsupp.prod, map_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [map_pow, MvPolynomial.aeval_X]
    rw [hfg p (mem_vars_of_mem_support he (Finsupp.mem_support_iff.mp hp))]
  have hmkH'_irred : ∀ s : Fin β, s ∉ T₀ → Irreducible (mkH' s) ∧ 2 ≤ (mkH' s).totalDegree := by
    intro s hsT
    have hh_irred : Irreducible (dehomog (H s)) :=
      irreducible_dehomog hwA_z (fun v => (hwA_pos v).1) (hH_hom s) (hH_irred s) (hH_nz s)
    have hh_deg : 2 ≤ (dehomog (H s)).totalDegree :=
      two_le_totalDegree_dehomog hwA_z hwA_pos hd (hH_hom s) (hH_irred s).ne_zero (hH_nz s)
    have hdeg_ge : 2 ≤ (mkH' s).totalDegree := by
      have hle : (MvPolynomial.rename embedOut (mkH' s)).totalDegree ≤ (mkH' s).totalDegree :=
        MvPolynomial.totalDegree_rename_le _ _
      rw [hembed_mkH' s hsT] at hle
      omega
    refine ⟨?_, hdeg_ge⟩
    refine ⟨fun hu => ?_, fun a b hab => ?_⟩
    · obtain ⟨c, _, hc⟩ := mvPoly_isUnit_iff_eq_C.mp hu
      rw [hc] at hdeg_ge; simp at hdeg_ge
    · have hmul : dehomog (H s) = MvPolynomial.rename embedOut a * MvPolynomial.rename embedOut b := by
        rw [← hembed_mkH' s hsT, hab, map_mul]
      rcases hh_irred.isUnit_or_isUnit hmul with ha | hb
      · left; simpa [heval_embed] using ha.map evalOut
      · right; simpa [heval_embed] using hb.map evalOut
  have hmkH'_nonassoc : ∀ s₁ s₂ : Fin β, s₁ ∉ T₀ → s₂ ∉ T₀ → s₁ ≠ s₂ →
      ¬ Associated (mkH' s₁) (mkH' s₂) := by
    intro s₁ s₂ hs₁ hs₂ hne hassoc
    rcases hassoc with ⟨u, hu⟩
    obtain ⟨c, hc0, hcu⟩ := mvPoly_isUnit_iff_eq_C.mp u.isUnit
    have hmul : mkH' s₁ * MvPolynomial.C c = mkH' s₂ := by rw [← hcu]; exact hu
    have hmul' : dehomog (H s₁) * MvPolynomial.C c = dehomog (H s₂) := by
      have := congrArg (MvPolynomial.rename embedOut) hmul
      rw [map_mul, MvPolynomial.rename_C, hembed_mkH' s₁ hs₁, hembed_mkH' s₂ hs₂] at this
      exact this
    have hh₁_deg : 2 ≤ (dehomog (H s₁)).totalDegree :=
      two_le_totalDegree_dehomog hwA_z hwA_pos hd (hH_hom s₁) (hH_irred s₁).ne_zero (hH_nz s₁)
    have hvars_ne : (dehomog (H s₁)).vars.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hdeg0 : (dehomog (H s₁)).totalDegree = 0 := by
        rw [MvPolynomial.totalDegree]
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun e he => ?_)
        have h0 : e.sum (fun _ k => k) = 0 := by
          rw [Finsupp.sum]
          refine Finset.sum_eq_zero fun p hp => ?_
          have : p ∈ (dehomog (H s₁)).vars :=
            mem_vars_of_mem_support he (Finsupp.mem_support_iff.mp hp)
          rw [hempty] at this; exact absurd this (Finset.notMem_empty _)
        exact h0.le
      omega
    obtain ⟨p, hp⟩ := hvars_ne
    have hp2 : p ∈ (dehomog (H s₂)).vars := by
      rw [← hmul']
      rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.mem_degrees] at hp ⊢
      rcases hp with ⟨e, he, hep⟩
      refine ⟨e, ?_, hep⟩
      rw [mul_comm, MvPolynomial.coeff_C_mul]
      exact mul_ne_zero hc0 he
    have h1 := hhs_vars s₁ p hp
    have h2 := hhs_vars s₂ p hp2
    exact hne (h1.symm.trans h2)
  let S_rem : Finset (Fin β) := S_I \ T₀
  let H_set : Finset (MvPolynomial (Fin n_out) K) := S_rem.image mkH'
  have hH_card : H_set.card = S_rem.card := by
    refine Finset.card_image_of_injOn fun s₁ hs₁ s₂ hs₂ heq => ?_
    by_contra hne
    exact hmkH'_nonassoc s₁ s₂ (Finset.mem_sdiff.mp hs₁).2 (Finset.mem_sdiff.mp hs₂).2 hne
      (heq ▸ Associated.refl _)
  have hH_irred' : ∀ h ∈ H_set, Irreducible h ∧ 2 ≤ h.totalDegree := by
    intro h hh
    rcases Finset.mem_image.mp hh with ⟨s, hs, rfl⟩
    exact hmkH'_irred s (Finset.mem_sdiff.mp hs).2
  have hH_nonassoc' : ∀ h₁ ∈ H_set, ∀ h₂ ∈ H_set, h₁ ≠ h₂ → ¬ Associated h₁ h₂ := by
    intro h₁ hh₁ h₂ hh₂ hne
    rcases Finset.mem_image.mp hh₁ with ⟨s₁, hs₁, rfl⟩
    rcases Finset.mem_image.mp hh₂ with ⟨s₂, hs₂, rfl⟩
    exact hmkH'_nonassoc s₁ s₂ (Finset.mem_sdiff.mp hs₁).2 (Finset.mem_sdiff.mp hs₂).2
      (fun heq => hne (heq ▸ rfl))
  have hH_bad : ∀ h (hh : h ∈ H_set),
      let R_h := MvPolynomial (Fin n_out) K ⧸ Ideal.span ({h} : Set _)
      letI : IsDomain R_h := by
        have hP : (Ideal.span ({h} : Set _)).IsPrime :=
          (Ideal.span_singleton_prime (hH_irred' h hh).1.ne_zero).mpr (hH_irred' h hh).1.prime
        exact Ideal.Quotient.isDomain _
      let π_h : MvPolynomial (Fin n_out) K →+* FractionRing R_h :=
        (algebraMap R_h (FractionRing R_h)).comp (Ideal.Quotient.mk _)
      ¬ IsAbsIrreducible (toFieldPoly π_h F_split) := by
    intro h hh
    rcases Finset.mem_image.mp hh with ⟨s, hs, rfl⟩
    have hsSI : s ∈ S_I := (Finset.mem_sdiff.mp hs).1
    have hsT : s ∉ T₀ := (Finset.mem_sdiff.mp hs).2
    have hh_irred : Irreducible (dehomog (H s)) :=
      irreducible_dehomog hwA_z (fun v => (hwA_pos v).1) (hH_hom s) (hH_irred s) (hH_nz s)
    have : (Ideal.span ({dehomog (H s)} : Set _)).IsPrime :=
      (Ideal.span_singleton_prime hh_irred.ne_zero).mpr hh_irred.prime
    have : IsDomain (MvPolynomial (Σ t : Fin β, Fin (sz t)) K ⧸ Ideal.span ({dehomog (H s)} : Set _)) :=
      Ideal.Quotient.isDomain _
    have hP'_irred : Irreducible (mkH' s) := (hmkH'_irred s hsT).1
    have : (Ideal.span ({mkH' s} : Set _)).IsPrime :=
      (Ideal.span_singleton_prime hP'_irred.ne_zero).mpr hP'_irred.prime
    have : IsDomain (MvPolynomial (Fin n_out) K ⧸ Ideal.span ({mkH' s} : Set _)) :=
      Ideal.Quotient.isDomain _
    obtain ⟨hP₁_deg_eq, hP₁_red⟩ :=
      dehomog_reducibility_transfer hd sz wA hwA_z hwA_pos wy H hH_hom hH_irred hH_nz P hP_hom s
        (hS_I s hsSI)
    have hP₁_deg2 := hP₁_deg_eq.symm ▸ hdeg2 s
    exact blockSplit_specialization_reducible sz T₀ P₁ (dehomog (H s)) (mkH' s)
      (fun p hp => by rw [hhs_vars s p hp]; exact hsT) (hembed_mkH' s hsT) hP₁_deg2 hP₁_red
  have hm₁_bounds' : 2 ≤ m₁ ∧ m₁ ≤ d := hm₁_bounds
  have hH_le : H_set.card ≤ 10 * d := by
    have hm₁_cases : m₁ = 2 ∨ m₁ = 3 := by omega
    rcases hm₁_cases with hm₁_2 | hm₁_3
    · have hq := quad_specialization_bound hd F_split hF_deg hm₁_2 hF_abs H_set
        hH_irred' hH_nonassoc' (fun h hh => Or.inr (hH_bad h hh))
      omega
    · have hd_ge3 : 3 ≤ d := by omega
      exact cubic_specialization_bound hd_ge3 F_split hF_deg hm₁_3 hF_abs H_set
        hH_irred' hH_nonassoc' (fun h hh => Or.inr (hH_bad h hh))
  have hSI_split : S_I.card ≤ T₀.card + S_rem.card := by
    have hsub : S_I ⊆ T₀ ∪ S_rem := by
      intro s hs
      by_cases hT : s ∈ T₀
      · exact Finset.mem_union_left _ hT
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hs, hT⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le T₀ S_rem)
  omega


/-- **Theorem 6.6, Part 2 (`S_I` Bound for `2 ≤ d ≤ 3`)**: At most `2 + 10 * d` indices `s ∈ S_I`
have `P` reducible in `K_s[y]`. -/
theorem disjoint_block_nonprime_SI {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {β d m r : ℕ} (hd : 2 ≤ d) (hd3 : d ≤ 3) (hm1 : 1 ≤ m) (hmd : m ≤ d)
    (sz : Fin β → ℕ)
    (wA : Option (Σ s : Fin β, Fin (sz s)) → ℕ)
    (hwA_z : wA none = 1) (hwA_pos : ∀ v, 1 ≤ wA v ∧ wA v < d)
    (wy : Fin r → ℕ) (hwy_pos : ∀ j, 1 ≤ wy j ∧ wy j < d)
    (H : Fin β → MvPolynomial (Option (Σ s : Fin β, Fin (sz s))) K)
    (hH_hom : ∀ s, (H s).IsWeightedHomogeneous wA d)
    (hH_irred : ∀ s, Irreducible (H s))
    (hH_nz : ∀ s, ¬ MvPolynomial.X none ∣ H s)
    (hH_vars : ∀ s v, v ∈ (H s).vars → v = none ∨ ∃ j, v = some ⟨s, j⟩)
    (P : MvPolynomial (Option (Σ s : Fin β, Fin (sz s)) ⊕ Fin r) K)
    (hP_hom : P.IsWeightedHomogeneous (Sum.elim wA wy) m)
    (hP_irred : Irreducible P)
    (hP_notA : ∃ j : Fin r, Sum.inr j ∈ P.vars)
    (S_I : Finset (Fin β))
    (hS_I : ∀ s ∈ S_I, ¬ Irreducible (dnpPolyKs sz H hH_irred P s)) :
    S_I.card ≤ 2 + 10 * d := by
  classical
  let σ := (Σ s : Fin β, Fin (sz s))
  -- Step 1: `y`-degree bounds and Case `deg_y = 1`
  set P_A := (MvPolynomial.sumAlgEquiv K (Fin r) (Option (Σ s : Fin β, Fin (sz s))))
    (MvPolynomial.rename (Equiv.sumComm _ _) P)
  obtain ⟨hdeg_ge, hdeg_le, hKs_deg⟩ :=
    dnpPolyKs_totalDegree_eq hmd sz wA wy hwy_pos H hH_hom hH_irred P hP_hom hP_notA
  change 1 ≤ P_A.totalDegree at hdeg_ge
  change P_A.totalDegree ≤ m at hdeg_le
  by_cases hdeg1 : P_A.totalDegree = 1
  · have hSI_empty : S_I = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro s hs
      have h1 : (dnpPolyKs sz H hH_irred P s).totalDegree = 1 := by
        rw [hKs_deg s, hdeg1]
      let R_s := MvPolynomial (Option (Σ t : Fin β, Fin (sz t))) K ⧸ Ideal.span ({H s} : Set _)
      have : (Ideal.span ({H s} : Set _)).IsPrime :=
        (Ideal.span_singleton_prime (hH_irred s).ne_zero).mpr (hH_irred s).prime
      have : IsDomain R_s := Ideal.Quotient.isDomain _
      exact hS_I s hs (irreducible_of_totalDegree_eq_one (F := FractionRing R_s) h1)
    rw [hSI_empty, Finset.card_empty]
    omega
  -- Step 2: Case `2 ≤ deg_y ≤ m ≤ d ≤ 3`; dehomogenize `P` to `P₁`
  have hdeg2 : 2 ≤ P_A.totalDegree := by omega
  let P_opt : MvPolynomial (Option (σ ⊕ Fin r)) K :=
    MvPolynomial.rename (dnpOptEquiv sz).symm P
  let wOpt : Option (σ ⊕ Fin r) → ℕ := Sum.elim wA wy ∘ dnpOptEquiv sz
  have hwOpt_z : wOpt none = 1 := by simp [wOpt, dnpOptEquiv, hwA_z]
  have hwOpt_pos : ∀ v, 1 ≤ wOpt v := by
    intro v
    rcases v with _ | (p | j)
    · simp [wOpt, dnpOptEquiv, hwA_z]
    · exact (hwA_pos (some p)).1
    · exact (hwy_pos j).1
  have hP_opt_hom : P_opt.IsWeightedHomogeneous wOpt m := by
    intro e he
    have hren_coeff : P_opt.coeff e = P.coeff (e.mapDomain (dnpOptEquiv sz)) := by
      have h1 : P = MvPolynomial.rename (dnpOptEquiv sz) P_opt := by
        simp [P_opt, MvPolynomial.rename_rename]
      rw [h1, MvPolynomial.coeff_rename_mapDomain _ (dnpOptEquiv sz).injective]
    rw [hren_coeff] at he
    have hwt := hP_hom he
    have hwt_eq : Finsupp.weight (Sum.elim wA wy) (e.mapDomain (dnpOptEquiv sz)) = Finsupp.weight wOpt e := by
      clear he hren_coeff hwt
      induction e using Finsupp.induction with
      | zero => simp
      | single_add x k e' _ _ ih =>
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add, map_add, ih]
        congr 1
        simp [Finsupp.weight_apply, Finsupp.sum_single_index, wOpt]
    rw [← hwt_eq, hwt]
  have hP_opt_irred : Irreducible P_opt :=
    (MulEquiv.irreducible_iff (MvPolynomial.renameEquiv K (dnpOptEquiv sz).symm).toMulEquiv).mpr hP_irred
  have hP_opt_nz : ¬ MvPolynomial.X none ∣ P_opt := by
    rintro ⟨Q, hQ⟩
    have hX_nu : ¬ IsUnit (MvPolynomial.X none : MvPolynomial (Option (σ ⊕ Fin r)) K) := by
      intro hu
      obtain ⟨c, _, hc⟩ := mvPoly_isUnit_iff_eq_C.mp hu
      have hdeg := congrArg MvPolynomial.totalDegree hc
      simp at hdeg
    rcases hP_opt_irred.isUnit_or_isUnit hQ with hXu | hQu
    · exact hX_nu hXu
    · obtain ⟨c, hc0, rfl⟩ := mvPoly_isUnit_iff_eq_C.mp hQu
      have hP_eq : P = MvPolynomial.X (Sum.inl none) * MvPolynomial.C c := by
        have h1 : P = MvPolynomial.rename (dnpOptEquiv sz) P_opt := by
          simp [P_opt, MvPolynomial.rename_rename]
        rw [h1, hQ, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_C]
        rfl
      rcases hP_notA with ⟨j, hj⟩
      rw [hP_eq] at hj
      have hsub : (MvPolynomial.X (Sum.inl none) * MvPolynomial.C c :
          MvPolynomial (Option σ ⊕ Fin r) K).vars ⊆
          (MvPolynomial.X (Sum.inl none) : MvPolynomial (Option σ ⊕ Fin r) K).vars ∪
          (MvPolynomial.C c : MvPolynomial (Option σ ⊕ Fin r) K).vars :=
        MvPolynomial.vars_mul _ _
      have hj' := hsub hj
      simp [MvPolynomial.vars_X, MvPolynomial.vars_C] at hj'
  let P₁ : MvPolynomial (σ ⊕ Fin r) K := dehomog P_opt
  have hP₁_irred : Irreducible P₁ :=
    irreducible_dehomog hwOpt_z hwOpt_pos hP_opt_hom hP_opt_irred hP_opt_nz
  have hP₁_deg : P₁.totalDegree ≤ m := by
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun e' he' => ?_
    have hsum_eq : P₁ = ∑ e ∈ P_opt.support,
        MvPolynomial.monomial (e.comapDomain some (Option.some_injective _).injOn) (P_opt.coeff e) := by
      change dehomog P_opt = _
      conv_lhs => rw [P_opt.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ => dehomog_monomial e (P_opt.coeff e)
    have hex : ∃ e ∈ P_opt.support, e.comapDomain some (Option.some_injective _).injOn = e' := by
      by_contra hno; push_neg at hno
      have h0 : P₁.coeff e' = 0 := by
        rw [hsum_eq, MvPolynomial.coeff_sum]
        refine Finset.sum_eq_zero fun e he => ?_
        rw [MvPolynomial.coeff_monomial, if_neg (hno e he)]
      exact MvPolynomial.mem_support_iff.mp he' h0
    rcases hex with ⟨e, he, rfl⟩
    have hwt : Finsupp.weight wOpt e = m := hP_opt_hom (MvPolynomial.mem_support_iff.mp he)
    have h1 : (e.comapDomain some (Option.some_injective _).injOn).sum (fun _ k => k) ≤
        Finsupp.weight (wOpt ∘ some) (e.comapDomain some (Option.some_injective _).injOn) := by
      rw [Finsupp.weight_apply]
      refine Finsupp.sum_le_sum fun x _ => ?_
      have hx : 1 ≤ (wOpt ∘ some) x := hwOpt_pos (some x)
      rw [smul_eq_mul]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have h2 := weight_option_split hwOpt_z e
    omega
  -- Witness `d₁ ∈ P₁.support` with `y`-degree `deg_y ≥ 2`
  have hPA_ne0 : P_A ≠ 0 := by intro h0; simp [h0] at hdeg2
  obtain ⟨e_top, he_top, hde_top⟩ := Finset.exists_mem_eq_sup P_A.support
    (MvPolynomial.support_nonempty.mpr hPA_ne0) (fun e => e.sum fun _ k => k)
  obtain ⟨a_top, ha_top⟩ := MvPolynomial.support_nonempty.mpr (MvPolynomial.mem_support_iff.mp he_top)
  let d₀ : Option σ ⊕ Fin r →₀ ℕ := a_top.mapDomain Sum.inl + e_top.mapDomain Sum.inr
  have hd₀_mem : d₀ ∈ P.support := by
    rw [MvPolynomial.mem_support_iff, ← coeff_coeff_sumAlgEquiv_comm]
    exact MvPolynomial.mem_support_iff.mp ha_top
  let d_opt : Option (σ ⊕ Fin r) →₀ ℕ := d₀.mapDomain (dnpOptEquiv sz).symm
  have hd_opt_mem : d_opt ∈ P_opt.support := by
    rw [MvPolynomial.mem_support_iff]
    change (MvPolynomial.rename (dnpOptEquiv sz).symm P).coeff (d₀.mapDomain (dnpOptEquiv sz).symm) ≠ 0
    rw [MvPolynomial.coeff_rename_mapDomain _ (dnpOptEquiv sz).symm.injective]
    exact MvPolynomial.mem_support_iff.mp hd₀_mem
  let d₁ : σ ⊕ Fin r →₀ ℕ := d_opt.comapDomain some (Option.some_injective _).injOn
  have hd₁_mem : d₁ ∈ P₁.support := by
    rw [MvPolynomial.mem_support_iff]
    change (dehomog P_opt).coeff (d_opt.comapDomain some (Option.some_injective _).injOn) ≠ 0
    rw [coeff_dehomog_of_isWeightedHomog hwOpt_z hP_opt_hom hd_opt_mem]
    exact MvPolynomial.mem_support_iff.mp hd_opt_mem
  have hd₁_inr : ∀ j : Fin r, d₁ (Sum.inr j) = e_top j := by
    intro j
    change d_opt (some (Sum.inr j)) = e_top j
    have h1 : d_opt ((dnpOptEquiv sz).symm (Sum.inr j)) = d₀ (Sum.inr j) := by
      change (d₀.mapDomain (dnpOptEquiv sz).symm) ((dnpOptEquiv sz).symm (Sum.inr j)) = d₀ (Sum.inr j)
      rw [Finsupp.mapDomain_equiv_apply]
      simp
    have h2 : d₀ (Sum.inr j) = e_top j := by
      have hinr : ∀ (γ : Fin r →₀ ℕ) (i : Fin r),
          (γ.mapDomain Sum.inr : Option σ ⊕ Fin r →₀ ℕ) (Sum.inr i) = γ i := by
        intro γ i
        induction γ using Finsupp.induction with
        | zero => simp
        | single_add w k γ' _ _ ih =>
          rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply, Finsupp.add_apply, ih]
          simp [Finsupp.single_apply]
      rw [Finsupp.add_apply, hinr]
      have h0 : (a_top.mapDomain Sum.inl : Option σ ⊕ Fin r →₀ ℕ) (Sum.inr j) = 0 := by
        rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨_, h⟩; exact Sum.inl_ne_inr h
      rw [h0, zero_add]
    exact h1.trans h2
  have hP₁_in : ∃ x ∈ P₁.vars, (blockSplitEquiv sz ∅ x).isRight := by
    have he_ne0 : e_top ≠ 0 := by
      intro h0
      have h0' : P_A.totalDegree = 0 := by
        rw [MvPolynomial.totalDegree, hde_top, h0]; simp
      omega
    obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr he_ne0
    refine ⟨Sum.inr j, ?_, by simp [blockSplitEquiv]⟩
    exact mem_vars_of_mem_support hd₁_mem (by rw [hd₁_inr j]; exact Finsupp.mem_support_iff.mp hj)
  -- Step 4a: Apply `exists_absIrred_block_split`
  obtain ⟨T₀, _, hT₀_card, hT₀_cases⟩ :=
    exists_absIrred_block_split hm1 sz P₁ hP₁_irred hP₁_deg ∅ hP₁_in
  simp only [Finset.card_empty, zero_add] at hT₀_card
  rcases hT₀_cases with rfl | hF_abs
  · have hsub : S_I ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.card_le_card hsub
    omega
  -- Step 4b: Specialization bound on `F_split := blockSplitPoly sz T₀ P₁`
  let n_out := Fintype.card {p : σ // p.1 ∉ T₀}
  let n_in := Fintype.card ({p : σ // p.1 ∈ T₀} ⊕ Fin r)
  let F_split : MvPolynomial (Fin n_out ⊕ Fin n_in) K := blockSplitPoly sz T₀ P₁
  have hF_deg : F_split.totalDegree ≤ d := by
    have hren : F_split.totalDegree ≤ P₁.totalDegree := by
      change (MvPolynomial.rename (blockSplitEquiv sz T₀) P₁).totalDegree ≤ P₁.totalDegree
      exact MvPolynomial.totalDegree_rename_le _ _
    omega
  let m₁ := (toFieldPoly (F := FractionRing (MvPolynomial (Fin n_out) K))
    (algebraMap (MvPolynomial (Fin n_out) K) _) F_split).totalDegree
  have hm₁_bounds : 2 ≤ m₁ ∧ m₁ ≤ d := by
    obtain ⟨hle_F, hge_supp⟩ := toFieldPoly_frac_totalDegree_bounds F_split
    refine ⟨?_, le_trans hle_F hF_deg⟩
    let d_split : Fin n_out ⊕ Fin n_in →₀ ℕ := d₁.mapDomain (blockSplitEquiv sz T₀)
    have hd_split_mem : d_split ∈ F_split.support := by
      rw [MvPolynomial.mem_support_iff]
      change (MvPolynomial.rename (blockSplitEquiv sz T₀) P₁).coeff
        (d₁.mapDomain (blockSplitEquiv sz T₀)) ≠ 0
      rw [MvPolynomial.coeff_rename_mapDomain _ (blockSplitEquiv sz T₀).injective]
      exact MvPolynomial.mem_support_iff.mp hd₁_mem
    have hle_m₁ := hge_supp d_split hd_split_mem
    -- Bound `(d_split.comapDomain Sum.inr _).sum` from below by `e_top.sum = P_A.totalDegree ≥ 2`
    let injR : Fin r → Fin n_in := fun j => blockInEquiv sz T₀ (Sum.inr j)
    have hinjR : Function.Injective injR := (blockInEquiv sz T₀).injective.comp Sum.inr_injective
    have hval : ∀ j : Fin r,
        (d_split.comapDomain Sum.inr Sum.inr_injective.injOn) (injR j) = e_top j := by
      intro j
      change d_split (Sum.inr (blockInEquiv sz T₀ (Sum.inr j))) = e_top j
      have h1 : (Sum.inr (blockInEquiv sz T₀ (Sum.inr j)) : Fin n_out ⊕ Fin n_in) =
          blockSplitEquiv sz T₀ (Sum.inr j) := rfl
      rw [h1]
      change (d₁.mapDomain (blockSplitEquiv sz T₀)) (blockSplitEquiv sz T₀ (Sum.inr j)) = e_top j
      rw [Finsupp.mapDomain_equiv_apply]
      simp [hd₁_inr j]
    have hsum_ge : e_top.sum (fun _ k => k) ≤
        (d_split.comapDomain Sum.inr Sum.inr_injective.injOn).sum (fun _ k => k) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
      calc ∑ j : Fin r, e_top j
          = ∑ j : Fin r, (d_split.comapDomain Sum.inr Sum.inr_injective.injOn) (injR j) := by
            refine Finset.sum_congr rfl fun j _ => (hval j).symm
        _ = ∑ i ∈ Finset.univ.image injR,
            (d_split.comapDomain Sum.inr Sum.inr_injective.injOn) i := by
            rw [Finset.sum_image (fun a _ b _ h => hinjR h)]
        _ ≤ ∑ i : Fin n_in, (d_split.comapDomain Sum.inr Sum.inr_injective.injOn) i :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hde_top_ge : 2 ≤ e_top.sum (fun _ k => k) := by rw [← hde_top]; exact hdeg2
    exact le_trans hde_top_ge (le_trans hsum_ge hle_m₁)
  exact disjoint_block_nonprime_SI_step4b hd hd3 sz wA hwA_z hwA_pos wy H hH_hom hH_irred
    hH_nz hH_vars P hP_hom S_I hS_I T₀ hT₀_card hmd
    (fun s => by rw [hKs_deg s]; exact hdeg2) hF_abs hF_deg hm₁_bounds
/-- **Theorem 6.6 (Disjoint-Block Non-Prime Bound for `2 ≤ d ≤ 3`)**: For disjoint-block anchors
`H̃_s ∈ K[z₁, X̃_s]_d \ (z₁)` and any weighted-homogeneous irreducible `P ∈ A[y]_m \ A_m`
(`1 ≤ m ≤ d`, `2 ≤ d ≤ 3`), at most `cIB d = 20 * d ^ 2` indices `s : Fin β` fail to make
`(H̃_s, P)A[y]` prime. -/
theorem disjoint_block_nonprime_bound {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {β d m r : ℕ} (hd : 2 ≤ d) (hd3 : d ≤ 3) (hm1 : 1 ≤ m) (hmd : m ≤ d)
    (sz : Fin β → ℕ)
    (wA : Option (Σ s : Fin β, Fin (sz s)) → ℕ)
    (hwA_z : wA none = 1) (hwA_pos : ∀ v, 1 ≤ wA v ∧ wA v < d)
    (wy : Fin r → ℕ) (hwy_pos : ∀ j, 1 ≤ wy j ∧ wy j < d)
    (H : Fin β → MvPolynomial (Option (Σ s : Fin β, Fin (sz s))) K)
    (hH_hom : ∀ s, (H s).IsWeightedHomogeneous wA d)
    (hH_irred : ∀ s, Irreducible (H s))
    (hH_nz : ∀ s, ¬ MvPolynomial.X none ∣ H s)
    (hH_vars : ∀ s v, v ∈ (H s).vars → v = none ∨ ∃ j, v = some ⟨s, j⟩)
    (P : MvPolynomial (Option (Σ s : Fin β, Fin (sz s)) ⊕ Fin r) K)
    (hP_hom : P.IsWeightedHomogeneous (Sum.elim wA wy) m)
    (hP_irred : Irreducible P)
    (hP_notA : ∃ j : Fin r, Sum.inr j ∈ P.vars)
    (S_bad : Finset (Fin β))
    (hS_bad : ∀ s ∈ S_bad,
      ¬ (Ideal.span ({MvPolynomial.rename Sum.inl (H s), P} : Set _)).IsPrime) :
    S_bad.card ≤ cIB d := by
  classical
  let S_I : Finset (Fin β) := S_bad.filter (fun s => ¬ Irreducible (dnpPolyKs sz H hH_irred P s))
  let S_II : Finset (Fin β) := S_bad.filter (fun s => Irreducible (dnpPolyKs sz H hH_irred P s))
  have hsub : S_bad ⊆ S_I ∪ S_II := by
    intro s hs
    by_cases hirr : Irreducible (dnpPolyKs sz H hH_irred P s)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, hirr⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, hirr⟩)
  have hSI : S_I.card ≤ 2 + 10 * d :=
    disjoint_block_nonprime_SI hd hd3 hm1 hmd sz wA hwA_z hwA_pos wy hwy_pos H
      hH_hom hH_irred hH_nz hH_vars P hP_hom hP_irred hP_notA S_I
      (fun s hs => (Finset.mem_filter.mp hs).2)
  have hSII : S_II.card ≤ 22 :=
    disjoint_block_nonprime_SII hd hd3 hm1 hmd sz wA hwA_z hwA_pos wy hwy_pos H
      hH_hom hH_irred hH_nz hH_vars P hP_hom hP_irred hP_notA S_II
      (fun s hs => hS_bad s (Finset.mem_filter.mp hs).1)
      (fun s hs => (Finset.mem_filter.mp hs).2)
  have hle : S_bad.card ≤ S_I.card + S_II.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le S_I S_II)
  have hnum : (2 + 10 * d) + 22 ≤ cIB d := by
    dsimp only [cIB]
    have : d = 2 ∨ d = 3 := by omega
    rcases this with rfl | rfl <;> norm_num
  omega

end Depth4RankBound
