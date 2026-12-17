module

public import Defs
public import Common
public import DisjointBlocks
public import CubicIrred
public import DisjointNonPrime
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex

/-!
# DisjointNonPrimeSII: Theorem 6.6 `S_II` Bound (Leading-Coefficient Zerodivisors, `2 ≤ d ≤ 3`)

Formalizes the `S_II` half of Theorem 6.6 (`disjoint_block_nonprime_SII`): for disjoint-block
anchors `H_s ∈ K[z₁, X_s]_d \ (z₁)` and weighted-homogeneous irreducible `P ∈ A[y]_m \ A_m`
(`1 ≤ m ≤ d`, `2 ≤ d ≤ 3`), at most `22` indices `s : Fin β` have `P_Ks` irreducible over
`FractionRing (A / (H_s))` while `(H_s, P)A[y]` is not prime.
-/

@[expose] public section

namespace Depth4RankBound

/-! ## 1. General Polynomial, Weighted-Homogeneity & Quotient Helpers -/

section Helpers

/-- Pullback of primality along a surjective ring hom with principal kernel `(h)`. -/
private lemma isPrime_span_pair_of_surj {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (hφ : Function.Surjective φ) {h p : A}
    (hker : RingHom.ker φ = Ideal.span ({h} : Set A)) :
    (Ideal.span ({h, p} : Set A)).IsPrime ↔ (Ideal.span ({φ p} : Set B)).IsPrime := by
  have hcomap : Ideal.comap φ (Ideal.span ({φ p} : Set B)) = Ideal.span ({h, p} : Set A) := by
    ext x
    simp only [Ideal.mem_comap, Ideal.mem_span_singleton, Ideal.mem_span_pair]
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨a, rfl⟩ := hφ b
      have hx : x - p * a ∈ RingHom.ker φ := by
        rw [RingHom.mem_ker, map_sub, map_mul, hb, sub_self]
      rw [hker, Ideal.mem_span_singleton] at hx
      rcases hx with ⟨c, hc⟩
      refine ⟨c, a, ?_⟩
      calc c * h + a * p = h * c + p * a := by ring
        _ = (x - p * a) + p * a := by rw [hc]
        _ = x := by ring
    · rintro ⟨c, a, rfl⟩
      have hh : φ h = 0 := by
        have : h ∈ RingHom.ker φ := hker ▸ Ideal.subset_span (Set.mem_singleton h)
        exact RingHom.mem_ker.mp this
      refine ⟨φ a, ?_⟩
      rw [map_add, map_mul, map_mul, hh, mul_zero, zero_add, mul_comm]
  constructor
  · intro hprime
    rw [← hcomap] at hprime
    refine ⟨?_, ?_⟩
    · intro htop
      apply hprime.ne_top
      rw [Ideal.eq_top_iff_one, Ideal.mem_comap, map_one, htop]
      trivial
    · intro x y hxy
      obtain ⟨a, rfl⟩ := hφ x
      obtain ⟨b, rfl⟩ := hφ y
      rw [← map_mul] at hxy
      exact hprime.mem_or_mem hxy
  · intro hprime
    rw [← hcomap]
    exact Ideal.comap_isPrime φ _

/-- Canonical surjective map `K[σ ⊕ Fin r] →+* (K[σ]/(h))[Fin r]` whose kernel is `(rename Sum.inl h)`. -/
private noncomputable def splitQuotMap {K : Type} [Field K] {σ : Type*} {r : ℕ}
    (h : MvPolynomial σ K) :
    MvPolynomial (σ ⊕ Fin r) K →+*
      MvPolynomial (Fin r) (MvPolynomial σ K ⧸ Ideal.span ({h} : Set _)) :=
  (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span ({h} : Set _)))).comp
    ((MvPolynomial.sumAlgEquiv K (Fin r) σ).toRingHom.comp
      (MvPolynomial.rename (Equiv.sumComm σ (Fin r))).toRingHom)

private lemma splitQuotMap_surjective {K : Type} [Field K] {σ : Type*} {r : ℕ}
    (h : MvPolynomial σ K) : Function.Surjective (splitQuotMap (r := r) h) := by
  have h1 : Function.Surjective (MvPolynomial.rename (R := K) (Equiv.sumComm σ (Fin r))).toRingHom :=
    (MvPolynomial.renameEquiv K (Equiv.sumComm σ (Fin r))).surjective
  have h2 : Function.Surjective (MvPolynomial.sumAlgEquiv K (Fin r) σ).toRingHom :=
    (MvPolynomial.sumAlgEquiv K (Fin r) σ).surjective
  have h3 : Function.Surjective (MvPolynomial.map (σ := Fin r)
      (Ideal.Quotient.mk (Ideal.span ({h} : Set _)))) :=
    MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
  exact h3.comp (h2.comp h1)

private lemma sumAlgEquiv_rename_sumComm_inl {K : Type} [Field K] {σ : Type*} {r : ℕ}
    (f : MvPolynomial σ K) :
    (MvPolynomial.sumAlgEquiv K (Fin r) σ)
      (MvPolynomial.rename (Equiv.sumComm σ (Fin r)) (MvPolynomial.rename Sum.inl f)) =
      MvPolynomial.C f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.rename_C, MvPolynomial.rename_C]
    exact MvPolynomial.sumRingEquiv_C K (Fin r) σ c
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq, map_add]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp, MvPolynomial.rename_X, MvPolynomial.rename_X]
    have hX : (MvPolynomial.sumAlgEquiv K (Fin r) σ)
        (MvPolynomial.X ((Equiv.sumComm σ (Fin r)) (Sum.inl v))) =
        MvPolynomial.C (MvPolynomial.X v) :=
      MvPolynomial.sumRingEquiv_X_inr K (Fin r) σ v
    rw [hX, map_mul]

private lemma ker_splitQuotMap {K : Type} [Field K] {σ : Type*} {r : ℕ}
    (h : MvPolynomial σ K) :
    RingHom.ker (splitQuotMap (r := r) h) =
      Ideal.span ({MvPolynomial.rename Sum.inl h} : Set _) := by
  let e : MvPolynomial (σ ⊕ Fin r) K ≃+* MvPolynomial (Fin r) (MvPolynomial σ K) :=
    (MvPolynomial.renameEquiv K (Equiv.sumComm σ (Fin r))).toRingEquiv.trans
      (MvPolynomial.sumAlgEquiv K (Fin r) σ).toRingEquiv
  ext P
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  change MvPolynomial.map (Ideal.Quotient.mk (Ideal.span ({h} : Set _))) (e P) = 0 ↔
    MvPolynomial.rename Sum.inl h ∣ P
  have he_inl : e (MvPolynomial.rename Sum.inl h) = MvPolynomial.C h :=
    sumAlgEquiv_rename_sumComm_inl h
  constructor
  · intro hmap
    have hcoeff : ∀ α : Fin r →₀ ℕ, h ∣ (e P).coeff α := by
      intro α
      have h0 : (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span ({h} : Set _))) (e P)).coeff α = 0 := by
        rw [hmap]; simp
      rw [MvPolynomial.coeff_map] at h0
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    choose q hq using hcoeff
    let Q : MvPolynomial (Fin r) (MvPolynomial σ K) :=
      ∑ α ∈ (e P).support, MvPolynomial.monomial α (q α)
    have heP : e P = MvPolynomial.C h * Q := by
      apply MvPolynomial.ext
      intro α
      rw [MvPolynomial.coeff_C_mul]
      simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
        MvPolynomial.mem_support_iff]
      split_ifs with hne
      · exact hq α
      · rw [MvPolynomial.notMem_support_iff.mp hne, mul_zero]
    refine ⟨e.symm Q, ?_⟩
    apply e.injective
    rw [map_mul, he_inl, e.apply_symm_apply, heP]
  · rintro ⟨Q, rfl⟩
    rw [map_mul, he_inl, map_mul, MvPolynomial.map_C]
    have hh : Ideal.Quotient.mk (Ideal.span ({h} : Set _)) h = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton h))
    rw [hh, map_zero, zero_mul]

/-- Primality equivalence for `splitQuotMap`: `(rename Sum.inl h, P)` is prime iff
`(map (mk h) (sumAlgEquiv (rename sumComm P)))` is prime. -/
private lemma isPrime_span_pair_splitQuotMap {K : Type} [Field K] {σ : Type*} {r : ℕ}
    (h : MvPolynomial σ K) (P : MvPolynomial (σ ⊕ Fin r) K) :
    (Ideal.span ({MvPolynomial.rename Sum.inl h, P} : Set _)).IsPrime ↔
      (Ideal.span ({splitQuotMap (r := r) h P} : Set _)).IsPrime := by
  let φ := splitQuotMap (r := r) h
  have hφ : Function.Surjective φ := splitQuotMap_surjective h
  have hker : RingHom.ker φ = Ideal.span ({MvPolynomial.rename Sum.inl h} : Set _) :=
    ker_splitQuotMap h
  have hcomap : Ideal.comap φ (Ideal.span ({φ P} : Set _)) =
      Ideal.span ({MvPolynomial.rename Sum.inl h, P} : Set _) := by
    ext x
    simp only [Ideal.mem_comap, Ideal.mem_span_singleton, Ideal.mem_span_pair]
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨a, rfl⟩ := hφ b
      have hx : x - P * a ∈ RingHom.ker φ := by
        rw [RingHom.mem_ker, map_sub, map_mul, hb, sub_self]
      rw [hker, Ideal.mem_span_singleton] at hx
      rcases hx with ⟨c, hc⟩
      refine ⟨c, a, ?_⟩
      calc c * MvPolynomial.rename Sum.inl h + a * P
          = MvPolynomial.rename Sum.inl h * c + P * a := by ring
        _ = (x - P * a) + P * a := by rw [hc]
        _ = x := by ring
    · rintro ⟨c, a, rfl⟩
      have hh : φ (MvPolynomial.rename Sum.inl h) = 0 := by
        have : MvPolynomial.rename Sum.inl h ∈ RingHom.ker φ :=
          hker ▸ Ideal.subset_span (Set.mem_singleton _)
        exact RingHom.mem_ker.mp this
      refine ⟨φ a, ?_⟩
      rw [map_add, map_mul, map_mul, hh, mul_zero, zero_add, mul_comm]
  constructor
  · intro hprime
    rw [← hcomap] at hprime
    refine ⟨?_, ?_⟩
    · intro htop
      apply hprime.ne_top
      rw [Ideal.eq_top_iff_one, Ideal.mem_comap, map_one, htop]
      trivial
    · intro x y hxy
      obtain ⟨a, rfl⟩ := hφ x
      obtain ⟨b, rfl⟩ := hφ y
      rw [← map_mul] at hxy
      exact hprime.mem_or_mem hxy
  · intro hprime
    rw [← hcomap]
    exact Ideal.comap_isPrime φ _

/-- If `π (lc(f)) ≠ 0`, then `degLex.degree (map π f) = degLex.degree f` and
`degLex.leadingCoeff (map π f) = π (degLex.leadingCoeff f)`. -/
private lemma degLex_map_eq {A B : Type*} [CommRing A] [CommRing B] {r : ℕ}
    (π : A →+* B) (f : MvPolynomial (Fin r) A)
    (hlc : π (MonomialOrder.degLex.leadingCoeff f) ≠ 0) :
    MonomialOrder.degLex.degree (MvPolynomial.map π f) = MonomialOrder.degLex.degree f ∧
    MonomialOrder.degLex.leadingCoeff (MvPolynomial.map π f) =
      π (MonomialOrder.degLex.leadingCoeff f) := by
  let m : MonomialOrder (Fin r) := MonomialOrder.degLex
  have hdeg : m.degree (MvPolynomial.map π f) = m.degree f := by
    apply m.toSyn.injective
    apply le_antisymm
    · rw [m.degree_le_iff]
      intro b hb
      by_contra hne
      have hf0 : f.coeff b = 0 := m.coeff_eq_zero_of_lt (lt_of_not_ge hne)
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map, hf0, map_zero] at hb
      exact hb rfl
    · apply m.le_degree
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
      exact hlc
  refine ⟨hdeg, ?_⟩
  rw [MonomialOrder.leadingCoeff, hdeg, MvPolynomial.coeff_map, MonomialOrder.leadingCoeff]

/-- In `R[Fin r]` over an integral domain `R`, if `p ≠ 0` does not generate a prime ideal yet
becomes irreducible in `(FractionRing R)[Fin r]`, then `p ∣ C (lc(p)^k) * g` for some `g` with
`¬ p ∣ g`. -/
private lemma exists_dvd_C_leadingCoeff_pow_not_dvd {R : Type*} [CommRing R] [IsDomain R] {r : ℕ}
    {p : MvPolynomial (Fin r) R} (hp0 : p ≠ 0)
    (hnp : ¬ (Ideal.span ({p} : Set _)).IsPrime)
    (hirr : Irreducible (MvPolynomial.map (algebraMap R (FractionRing R)) p)) :
    ∃ (k : ℕ) (g : MvPolynomial (Fin r) R),
      p ∣ MvPolynomial.C ((MonomialOrder.degLex.leadingCoeff p) ^ k) * g ∧ ¬ p ∣ g := by
  classical
  have hne_top : Ideal.span ({p} : Set _) ≠ ⊤ := by
    intro htop
    have hunit : IsUnit p := by
      have h1 : (1 : MvPolynomial (Fin r) R) ∈ Ideal.span ({p} : Set _) := by
        rw [htop]; trivial
      exact isUnit_of_dvd_one (Ideal.mem_span_singleton.mp h1)
    exact hirr.not_isUnit (hunit.map (MvPolynomial.map (algebraMap R (FractionRing R))))
  have hex : ∃ g₁ g₂ : MvPolynomial (Fin r) R, p ∣ g₁ * g₂ ∧ ¬ p ∣ g₁ ∧ ¬ p ∣ g₂ := by
    by_contra hno
    push_neg at hno
    apply hnp
    refine ⟨hne_top, ?_⟩
    intro x y hxy
    simp only [Ideal.mem_span_singleton] at hxy ⊢
    by_contra hboth
    push_neg at hboth
    exact hboth.2 (hno x y hxy hboth.1)
  obtain ⟨g₁, g₂, hdvd12, hnd1, hnd2⟩ := hex
  let ι : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hdvdK : MvPolynomial.map ι p ∣ MvPolynomial.map ι g₁ * MvPolynomial.map ι g₂ := by
    rw [← map_mul]
    exact map_dvd (MvPolynomial.map ι) hdvd12
  have hg_dvd : ∃ g : MvPolynomial (Fin r) R, ¬ p ∣ g ∧ MvPolynomial.map ι p ∣ MvPolynomial.map ι g := by
    rcases hirr.prime.dvd_or_dvd hdvdK with h1 | h2
    · exact ⟨g₁, hnd1, h1⟩
    · exact ⟨g₂, hnd2, h2⟩
  obtain ⟨g, hndg, ⟨QK, hQK⟩⟩ := hg_dvd
  -- Clear denominators of `QK` in `FractionRing R`.
  have hden : ∀ α : Fin r →₀ ℕ, ∃ (t : R) (a : R), t ≠ 0 ∧ ι t * QK.coeff α = ι a := by
    intro α
    obtain ⟨⟨a, t⟩, ht⟩ := IsLocalization.surj (nonZeroDivisors R) (QK.coeff α)
    refine ⟨t.1, a, mem_nonZeroDivisors_iff_ne_zero.mp t.2, ?_⟩
    rw [mul_comm]; exact ht
  choose tF aF htF haF using hden
  let t : R := ∏ α ∈ QK.support, tF α
  have ht0 : t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun α _ => htF α
  let Q : MvPolynomial (Fin r) R :=
    ∑ α ∈ QK.support, MvPolynomial.monomial α
      ((∏ β ∈ QK.support.erase α, tF β) * aF α)
  have hCQK : MvPolynomial.C (ι t) * QK = MvPolynomial.map ι Q := by
    apply MvPolynomial.ext
    intro α
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
      MvPolynomial.mem_support_iff]
    split_ifs with hne
    · have hmul : t = (∏ β ∈ QK.support.erase α, tF β) * tF α := by
        rw [mul_comm, Finset.mul_prod_erase _ _ (MvPolynomial.mem_support_iff.mpr hne)]
      rw [hmul, map_mul, map_mul, mul_assoc, haF α]
    · push_neg at hne; simp [hne]
  have heq_map : MvPolynomial.map ι (MvPolynomial.C t * g) = MvPolynomial.map ι (p * Q) := by
    rw [map_mul, map_mul, MvPolynomial.map_C, hQK, ← hCQK]
    ring
  have heq : MvPolynomial.C t * g = p * Q :=
    MvPolynomial.map_injective ι (IsFractionRing.injective R (FractionRing R)) heq_map
  obtain ⟨k, hk⟩ := dvd_C_leadingCoeff_pow_mul ht0 hp0 heq
  exact ⟨k, g, hk, hndg⟩

/-- Induction on a multiset of factors: if `p ∣ C (π L.prod) * g` and `¬ p ∣ g`, some element of `L`
is a zerodivisor modulo `p`. -/
private lemma exists_mem_bad_of_dvd_prod {A R : Type*} [CommRing A] [CommRing R] {r : ℕ}
    (π : A →+* R) {p : MvPolynomial (Fin r) R} {L : Multiset A} {g : MvPolynomial (Fin r) R}
    (hdvd : p ∣ MvPolynomial.C (π L.prod) * g) (hnd : ¬ p ∣ g) :
    ∃ q ∈ L, ∃ g' : MvPolynomial (Fin r) R, p ∣ MvPolynomial.C (π q) * g' ∧ ¬ p ∣ g' := by
  induction L using Multiset.induction_on generalizing g with
  | empty =>
    simp only [Multiset.prod_zero, map_one, one_mul] at hdvd
    exact absurd hdvd hnd
  | @cons q L' ih =>
    rw [Multiset.prod_cons, map_mul, map_mul, mul_assoc] at hdvd
    by_cases h' : p ∣ MvPolynomial.C (π L'.prod) * g
    · obtain ⟨q', hq', g', h1, h2⟩ := ih h' hnd
      exact ⟨q', Multiset.mem_cons_of_mem hq', g', h1, h2⟩
    · exact ⟨q, Multiset.mem_cons_self q L', MvPolynomial.C (π L'.prod) * g, hdvd, h'⟩

private lemma mapDomain_apply_inj {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (e : α →₀ ℕ) (a : α) : (e.mapDomain f) (f a) = e a := by
  classical
  rw [Finsupp.mapDomain_apply, Finsupp.sum]
  by_cases ha : a ∈ e.support
  · rw [Finset.sum_eq_single a
      (fun b _ hba => Finsupp.single_eq_of_ne (fun h => hba (hf h.symm)))
      (fun h => absurd ha h), Finsupp.single_eq_same]
  · rw [Finsupp.notMem_support_iff.mp ha]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hba : b ≠ a := fun h => ha (h ▸ hb)
    exact Finsupp.single_eq_of_ne (fun h => hba (hf h.symm))

/-- Coefficient formula for `sumAlgEquiv K (Fin r) σ (rename (Equiv.sumComm σ (Fin r)) P)`. -/
private lemma coeff_sumAlgEquiv_rename_sumComm {K : Type} [Field K] {σ : Type*} {r : ℕ}
    (P : MvPolynomial (σ ⊕ Fin r) K) (α : Fin r →₀ ℕ) (e : σ →₀ ℕ) :
    (((MvPolynomial.sumAlgEquiv K (Fin r) σ)
      (MvPolynomial.rename (Equiv.sumComm σ (Fin r)) P)).coeff α).coeff e =
      P.coeff (e.mapDomain Sum.inl + α.mapDomain Sum.inr) := by
  classical
  let Φ : MvPolynomial (σ ⊕ Fin r) K →+* MvPolynomial (Fin r) (MvPolynomial σ K) :=
    (MvPolynomial.sumAlgEquiv K (Fin r) σ).toRingHom.comp
      (MvPolynomial.rename (Equiv.sumComm σ (Fin r))).toRingHom
  change ((Φ P).coeff α).coeff e = P.coeff (e.mapDomain Sum.inl + α.mapDomain Sum.inr)
  have hΦ_mon : ∀ (d : σ ⊕ Fin r →₀ ℕ) (c : K),
      Φ (MvPolynomial.monomial d c) =
        MvPolynomial.monomial (d.comapDomain Sum.inr Sum.inr_injective.injOn)
          (MvPolynomial.monomial (d.comapDomain Sum.inl Sum.inl_injective.injOn) c) := by
    intro d c
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
    have hC : Φ (MvPolynomial.C c) = MvPolynomial.C (MvPolynomial.C c) := by
      change (MvPolynomial.sumAlgEquiv K (Fin r) σ)
        (MvPolynomial.rename (Equiv.sumComm σ (Fin r)) (MvPolynomial.C c)) = _
      rw [MvPolynomial.rename_C]
      exact MvPolynomial.sumRingEquiv_C K (Fin r) σ c
    rw [hC]
    have hX_inl : ∀ v : σ, Φ (MvPolynomial.X (Sum.inl v)) = MvPolynomial.C (MvPolynomial.X v) := by
      intro v
      change (MvPolynomial.sumAlgEquiv K (Fin r) σ)
        (MvPolynomial.rename (Equiv.sumComm σ (Fin r)) (MvPolynomial.X (Sum.inl v))) = _
      rw [MvPolynomial.rename_X]
      exact MvPolynomial.sumRingEquiv_X_inr K (Fin r) σ v
    have hX_inr : ∀ j : Fin r, Φ (MvPolynomial.X (Sum.inr j)) = MvPolynomial.X j := by
      intro j
      change (MvPolynomial.sumAlgEquiv K (Fin r) σ)
        (MvPolynomial.rename (Equiv.sumComm σ (Fin r)) (MvPolynomial.X (Sum.inr j))) = _
      rw [MvPolynomial.rename_X]
      exact MvPolynomial.sumRingEquiv_X_inl K (Fin r) σ j
    rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq]
    rw [map_mul, Finsupp.prod, Finsupp.prod, map_prod]
    simp only [map_pow]
    -- Split `d.support` into `Sum.inl` and `Sum.inr` parts.
    let sL := d.support.filter (fun x => x.isLeft)
    let sR := d.support.filter (fun x => !x.isLeft)
    have hdisj : Disjoint sL sR := Finset.disjoint_filter.mpr (by intro x _ h1 h2; simp [h1] at h2)
    have hunion : sL ∪ sR = d.support := by
      ext x; cases x <;> simp [sL, sR]
    have hprod_split : ∏ x ∈ d.support, Φ (MvPolynomial.X x) ^ d x =
        (∏ x ∈ sL, Φ (MvPolynomial.X x) ^ d x) * (∏ x ∈ sR, Φ (MvPolynomial.X x) ^ d x) := by
      rw [← hunion, Finset.prod_union hdisj]
    rw [hprod_split]
    have hprodL : ∏ x ∈ sL, Φ (MvPolynomial.X x) ^ d x =
        MvPolynomial.C (∏ a ∈ (d.comapDomain Sum.inl Sum.inl_injective.injOn).support,
          MvPolynomial.X a ^ d (Sum.inl a)) := by
      rw [map_prod]
      refine Finset.prod_bij (fun x hx => match x with
          | Sum.inl a => a
          | Sum.inr _ => False.elim (by simp [sL] at hx))
        (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ h => ?_) (fun a ha => ?_) (fun x hx => ?_)
      · cases x with
        | inl a =>
          simp only [sL, Finset.mem_filter, Finsupp.mem_support_iff, Sum.isLeft_inl, and_true] at hx
          simp [Finsupp.mem_support_iff, hx]
        | inr b => simp [sL] at hx
      · cases x₁ <;> cases x₂ <;> simp [sL] at hx₁ hx₂ h ⊢
        exact h
      · simp only [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at ha
        exact ⟨Sum.inl a, by simp [sL, Finsupp.mem_support_iff, ha], rfl⟩
      · cases x with
        | inl a => rw [hX_inl, map_pow]
        | inr b => simp [sL] at hx
    have hprodR : ∏ x ∈ sR, Φ (MvPolynomial.X x) ^ d x =
        ∏ b ∈ (d.comapDomain Sum.inr Sum.inr_injective.injOn).support,
          MvPolynomial.X b ^ d (Sum.inr b) := by
      refine Finset.prod_bij (fun x hx => match x with
          | Sum.inr b => b
          | Sum.inl _ => False.elim (by simp [sR] at hx))
        (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ h => ?_) (fun b hb => ?_) (fun x hx => ?_)
      · cases x with
        | inr b =>
          simp only [sR, Finset.mem_filter, Finsupp.mem_support_iff, Sum.isLeft_inr,
            Bool.not_false, and_true] at hx
          simp [Finsupp.mem_support_iff, hx]
        | inl a => simp [sR] at hx
      · cases x₁ <;> cases x₂ <;> simp [sR] at hx₁ hx₂ h ⊢
        exact h
      · simp only [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at hb
        exact ⟨Sum.inr b, by simp [sR, Finsupp.mem_support_iff, hb], rfl⟩
      · cases x with
        | inr b => rw [hX_inr]
        | inl a => simp [sR] at hx
    rw [hprodL, hprodR]
    simp only [map_prod, map_pow, Finsupp.comapDomain_apply]
    ring
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [hΦ_mon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    have hmapL : ∀ (e : σ →₀ ℕ) (a : σ), (e.mapDomain (Sum.inl : σ → σ ⊕ Fin r)) (Sum.inl a) = e a :=
      fun e a => mapDomain_apply_inj Sum.inl_injective e a
    have hmapR : ∀ (α : Fin r →₀ ℕ) (b : Fin r), (α.mapDomain (Sum.inr : Fin r → σ ⊕ Fin r)) (Sum.inr b) = α b :=
      fun α b => mapDomain_apply_inj Sum.inr_injective α b
    have hmapLR : ∀ (e : σ →₀ ℕ) (b : Fin r), (e.mapDomain (Sum.inl : σ → σ ⊕ Fin r)) (Sum.inr b) = 0 := fun e b =>
      Finsupp.mapDomain_of_notMem_range e (Sum.inr b) (by simp)
    have hmapRL : ∀ (α : Fin r →₀ ℕ) (a : σ), (α.mapDomain (Sum.inr : Fin r → σ ⊕ Fin r)) (Sum.inl a) = 0 := fun α a =>
      Finsupp.mapDomain_of_notMem_range α (Sum.inl a) (by simp)
    split_ifs with h1 h2 h3
    · subst h1
      rw [MvPolynomial.coeff_monomial]
      split_ifs with h4
      · rfl
      · exfalso; apply h4
        ext a
        have := congr_arg (fun f : σ ⊕ Fin r →₀ ℕ => f (Sum.inl a)) h2
        simpa [Finsupp.add_apply, hmapL, hmapRL] using this
    · rw [MvPolynomial.coeff_monomial]
      split_ifs with h4
      · exfalso; apply h2
        ext x
        cases x with
        | inl a =>
          have := congr_arg (fun f : σ →₀ ℕ => f a) h4
          simpa [Finsupp.add_apply, hmapL, hmapRL] using this
        | inr b =>
          have := congr_arg (fun f : Fin r →₀ ℕ => f b) h1
          simpa [Finsupp.add_apply, hmapR, hmapLR] using this
      · rfl
    · exfalso; apply h1
      ext b
      have := congr_arg (fun f : σ ⊕ Fin r →₀ ℕ => f (Sum.inr b)) h3
      simpa [Finsupp.add_apply, hmapR, hmapLR] using this
    · simp
  | add p q hp hq =>
    simp only [map_add, MvPolynomial.coeff_add, hp, hq]

/-- Every `y`-coefficient of a weighted-homogeneous polynomial `P ∈ K[σ ⊕ Fin r]_m` is
`wA`-weighted-homogeneous of weight `m - weight wy α`. -/
private lemma isWeightedHomog_coeff_sumAlgEquiv {K : Type} [Field K] {σ : Type*} {r m : ℕ}
    {wA : σ → ℕ} {wy : Fin r → ℕ}
    {P : MvPolynomial (σ ⊕ Fin r) K}
    (hP : P.IsWeightedHomogeneous (Sum.elim wA wy) m) (α : Fin r →₀ ℕ) :
    let P_A := (MvPolynomial.sumAlgEquiv K (Fin r) σ)
      (MvPolynomial.rename (Equiv.sumComm σ (Fin r)) P)
    (P_A.coeff α).IsWeightedHomogeneous wA (m - Finsupp.weight wy α) ∧
    ((P_A.coeff α) ≠ 0 → Finsupp.weight wy α ≤ m) := by
  dsimp only
  set P_A := (MvPolynomial.sumAlgEquiv K (Fin r) σ)
    (MvPolynomial.rename (Equiv.sumComm σ (Fin r)) P)
  have hwt : ∀ e : σ →₀ ℕ,
      Finsupp.weight (Sum.elim wA wy) (e.mapDomain Sum.inl + α.mapDomain Sum.inr) =
        Finsupp.weight wA e + Finsupp.weight wy α := by
    intro e
    rw [map_add]
    congr 1
    · simp only [Finsupp.weight_apply]
      rw [Finsupp.sum_mapDomain_index (by simp) (by intros; ring)]
      rfl
    · simp only [Finsupp.weight_apply]
      rw [Finsupp.sum_mapDomain_index (by simp) (by intros; ring)]
      rfl
  constructor
  · intro e he
    rw [coeff_sumAlgEquiv_rename_sumComm] at he
    have hm := hP he
    rw [hwt] at hm
    omega
  · intro hne
    obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hne
    rw [MvPolynomial.mem_support_iff, coeff_sumAlgEquiv_rename_sumComm] at he
    have hm := hP he
    rw [hwt] at hm
    omega

/-- A weighted-homogeneous polynomial of weight `d` cannot divide a nonzero weighted-homogeneous
polynomial of weight `< d`. -/
private lemma not_dvd_of_lt_weight {σ K : Type*} [CommRing K] [IsDomain K]
    {w : σ → ℕ} {d w₁ : ℕ} {H f : MvPolynomial σ K}
    (hH : H.IsWeightedHomogeneous w d) (hf : f.IsWeightedHomogeneous w w₁)
    (hf0 : f ≠ 0) (hlt : w₁ < d) : ¬ H ∣ f := by
  rintro ⟨Q, hQ⟩
  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hf0
  have hwe : Finsupp.weight w e = w₁ := hf (MvPolynomial.mem_support_iff.mp he)
  have h0 : f.coeff e = 0 := by
    rw [hQ, mul_comm]
    exact coeff_mul_eq_zero_of_isWeightedHomog hH (by omega)
  exact MvPolynomial.mem_support_iff.mp he h0

/-- If `P ∈ K[τ]` is nonzero and `H` is a finite set of pairwise non-associate irreducible
polynomials dividing `P`, then `H.card ≤ P.totalDegree`. -/
private lemma card_le_totalDegree_of_dvd_deg1 {K : Type} [Field K] {τ : Type*}
    {P : MvPolynomial τ K} (hP : P ≠ 0)
    (H : Finset (MvPolynomial τ K))
    (hH_irred : ∀ h ∈ H, Irreducible h)
    (hH_nonassoc : ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ ≠ h₂ → ¬ Associated h₁ h₂)
    (hH_dvd : ∀ h ∈ H, h ∣ P) :
    H.card ≤ P.totalDegree := by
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
      have ha_prime : Prime a := (hH_irred a (Finset.mem_insert_self a s)).prime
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
        have hb_irred : Irreducible b := hH_irred b (Finset.mem_insert_of_mem hbs)
        have hassoc : Associated a b := by
          rcases hab with ⟨u, rfl⟩
          rcases hb_irred.isUnit_or_isUnit rfl with hu | hu
          · exact absurd hu ha_prime.not_isUnit
          · exact ⟨hu.unit, by simp⟩
        exact hH_nonassoc a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hbs)
          (fun heq => has (heq ▸ hbs)) hassoc
      · rcases hQ_dvd with ⟨R, rfl⟩
        exact ⟨R, by rw [hQ]; ring⟩
  have hprod_ne : (∏ h ∈ H, h) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun h hh => (hH_irred h hh).ne_zero
  have hprod_deg : (∏ h ∈ H, h).totalDegree = ∑ h ∈ H, h.totalDegree := by
    clear hprod_dvd hH_nonassoc hH_dvd hprod_ne
    induction H using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.prod_insert has, Finset.sum_insert has]
      have ha0 : a ≠ 0 := (hH_irred a (Finset.mem_insert_self a s)).ne_zero
      have hs0 : (∏ h ∈ s, h) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun h hh => (hH_irred h (Finset.mem_insert_of_mem hh)).ne_zero
      rw [MvPolynomial.totalDegree_mul_of_isDomain ha0 hs0,
        ih (fun h hh => hH_irred h (Finset.mem_insert_of_mem hh))]
  have hdeg_pos : ∀ h ∈ H, 1 ≤ h.totalDegree := by
    intro h hh
    by_contra hlt
    have h0 : h.totalDegree = 0 := by omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
    have hne : h.coeff 0 ≠ 0 := by
      intro hc; apply (hH_irred h hh).ne_zero; rw [h0, hc, map_zero]
    exact (hH_irred h hh).not_isUnit (mvPoly_isUnit_iff_eq_C.mpr ⟨h.coeff 0, hne, h0⟩)
  rcases hprod_dvd with ⟨Q, hQ⟩
  have hQ0 : Q ≠ 0 := by intro h0; rw [h0, mul_zero] at hQ; exact hP hQ
  have hP_deg : P.totalDegree = (∏ h ∈ H, h).totalDegree + Q.totalDegree := by
    rw [hQ, MvPolynomial.totalDegree_mul_of_isDomain hprod_ne hQ0]
  have hsum : H.card ≤ ∑ h ∈ H, h.totalDegree := by
    calc H.card = ∑ _h ∈ H, 1 := by simp
      _ ≤ ∑ h ∈ H, h.totalDegree := Finset.sum_le_sum hdeg_pos
  omega

/-- Over a UFD `S`, if `a ≠ 0` and no irreducible factor of `a` divides a specific coefficient
`P_A.coeff α` of `P_A ∈ S[Fin r]`, then `C a ∣ P_A * Q` implies `C a ∣ Q`. -/
private lemma ufd_coprime_C_dvd_mul {S : Type*} [CommRing S] [IsDomain S]
    [UniqueFactorizationMonoid S] {r : ℕ}
    {a : S} (ha0 : a ≠ 0) {P_A Q : MvPolynomial (Fin r) S} {α : Fin r →₀ ℕ}
    (hcop : ∀ p : S, Irreducible p → p ∣ a → ¬ p ∣ P_A.coeff α)
    (hdvd : MvPolynomial.C a ∣ P_A * Q) :
    MvPolynomial.C a ∣ Q := by
  classical
  letI : StrongNormalizationMonoid S := UniqueFactorizationMonoid.strongNormalizationMonoid
  letI : NormalizedGCDMonoid S := UniqueFactorizationMonoid.toNormalizedGCDMonoid S
  let F := UniqueFactorizationMonoid.normalizedFactors a
  have hF_assoc : Associated F.prod a := UniqueFactorizationMonoid.prod_normalizedFactors ha0
  have hF_irred : ∀ p ∈ F, Irreducible p := fun p hp =>
    UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp
  have hF_cop : ∀ p ∈ F, ¬ p ∣ P_A.coeff α := fun p hp =>
    hcop p (hF_irred p hp) (dvd_trans (Multiset.dvd_prod hp) hF_assoc.dvd)
  have hF_dvd : MvPolynomial.C F.prod ∣ P_A * Q :=
    dvd_trans (map_dvd MvPolynomial.C hF_assoc.dvd) hdvd
  suffices h : ∀ (M : Multiset S) (Y : MvPolynomial (Fin r) S),
      (∀ p ∈ M, Irreducible p) → (∀ p ∈ M, ¬ p ∣ P_A.coeff α) →
      MvPolynomial.C M.prod ∣ P_A * Y → MvPolynomial.C M.prod ∣ Y by
    exact dvd_trans (map_dvd MvPolynomial.C hF_assoc.symm.dvd) (h F Q hF_irred hF_cop hF_dvd)
  intro M
  induction M using Multiset.induction_on with
  | empty =>
    intro Y _ _ _
    simp
  | @cons p M' ih =>
    intro Y hMirr hMcop hMdvd
    have hp_irred : Irreducible p := hMirr p (Multiset.mem_cons_self p M')
    have hp_cop : ¬ p ∣ P_A.coeff α := hMcop p (Multiset.mem_cons_self p M')
    have hp_dvd : MvPolynomial.C p ∣ P_A * Y := by
      rw [Multiset.prod_cons, map_mul] at hMdvd
      exact dvd_trans (dvd_mul_right _ _) hMdvd
    haveI : (Ideal.span ({p} : Set S)).IsPrime :=
      (Ideal.span_singleton_prime hp_irred.ne_zero).mpr hp_irred.prime
    haveI : IsDomain (S ⧸ Ideal.span ({p} : Set S)) := Ideal.Quotient.isDomain _
    let mkp := Ideal.Quotient.mk (Ideal.span ({p} : Set S))
    have hmap0 : MvPolynomial.map mkp P_A * MvPolynomial.map mkp Y = 0 := by
      rw [← map_mul]
      rcases hp_dvd with ⟨W, hW⟩
      rw [hW, map_mul, MvPolynomial.map_C]
      have : mkp p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton p))
      rw [this, map_zero, zero_mul]
    have hPA_ne : MvPolynomial.map mkp P_A ≠ 0 := by
      intro h0
      have hc : (MvPolynomial.map mkp P_A).coeff α = 0 := by rw [h0]; simp
      rw [MvPolynomial.coeff_map] at hc
      exact hp_cop (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hc))
    have hY_map0 : MvPolynomial.map mkp Y = 0 :=
      (mul_eq_zero.mp hmap0).resolve_left hPA_ne
    have hY_coeff : ∀ β : Fin r →₀ ℕ, p ∣ Y.coeff β := by
      intro β
      have hc : (MvPolynomial.map mkp Y).coeff β = 0 := by rw [hY_map0]; simp
      rw [MvPolynomial.coeff_map] at hc
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hc)
    choose yq hyq using hY_coeff
    let Y' : MvPolynomial (Fin r) S := ∑ β ∈ Y.support, MvPolynomial.monomial β (yq β)
    have hY_eq : Y = MvPolynomial.C p * Y' := by
      apply MvPolynomial.ext
      intro β
      rw [MvPolynomial.coeff_C_mul]
      simp only [Y', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
        MvPolynomial.mem_support_iff]
      split_ifs with hne
      · exact hyq β
      · rw [not_not.mp hne, mul_zero]
    have hM'_dvd : MvPolynomial.C M'.prod ∣ P_A * Y' := by
      rw [Multiset.prod_cons, map_mul, hY_eq] at hMdvd
      rcases hMdvd with ⟨W, hW⟩
      refine ⟨W, ?_⟩
      have hCp0 : (MvPolynomial.C p : MvPolynomial (Fin r) S) ≠ 0 :=
        MvPolynomial.C_ne_zero.mpr hp_irred.ne_zero
      apply mul_left_cancel₀ hCp0
      calc MvPolynomial.C p * (P_A * Y') = P_A * (MvPolynomial.C p * Y') := by ring
        _ = MvPolynomial.C p * MvPolynomial.C M'.prod * W := hW
        _ = MvPolynomial.C p * (MvPolynomial.C M'.prod * W) := by ring
    obtain ⟨U, hU⟩ := ih Y' (fun q hq => hMirr q (Multiset.mem_cons_of_mem hq))
      (fun q hq => hMcop q (Multiset.mem_cons_of_mem hq)) hM'_dvd
    refine ⟨U, ?_⟩
    rw [Multiset.prod_cons, map_mul, hY_eq, hU]
    ring

/-- Scalar version of `ufd_coprime_C_dvd_mul`: in a UFD `S`, if `a ≠ 0` and no irreducible factor
of `a` divides `b`, then `a ∣ b * c` implies `a ∣ c`. -/
private lemma ufd_coprime_dvd_mul {S : Type*} [CommRing S] [IsDomain S]
    [UniqueFactorizationMonoid S] {a b c : S} (ha0 : a ≠ 0)
    (hcop : ∀ p : S, Irreducible p → p ∣ a → ¬ p ∣ b)
    (hdvd : a ∣ b * c) : a ∣ c := by
  have h1 : MvPolynomial.C (σ := Fin 0) a ∣ MvPolynomial.C b * MvPolynomial.C c := by
    rw [← map_mul]; exact map_dvd MvPolynomial.C hdvd
  have h2 := ufd_coprime_C_dvd_mul (r := 0) ha0 (α := 0)
    (by intro p hp hpa; simpa using hcop p hp hpa) h1
  rcases h2 with ⟨Q, hQ⟩
  refine ⟨Q.coeff 0, ?_⟩
  have := congr_arg (fun f : MvPolynomial (Fin 0) S => f.coeff 0) hQ
  simpa [MvPolynomial.coeff_C_mul] using this

/-- Linear variable elimination: if `q = C c₀ * X x₀ + q_rest` (`c₀ ≠ 0`, `x₀ ∉ q_rest.vars`) and
`h` is irreducible with `x₀ ∉ h.vars`, then `Ideal.span {h, q}` is prime. -/
private lemma linear_elim_isPrime {K : Type} [Field K] {σ : Type*} [DecidableEq σ]
    {h q q_rest : MvPolynomial σ K} {c₀ : K} {x₀ : σ}
    (hh_irred : Irreducible h) (hh_x₀ : x₀ ∉ h.vars)
    (hc₀ : c₀ ≠ 0) (hq_rest_x₀ : x₀ ∉ q_rest.vars)
    (hq_eq : q = MvPolynomial.C c₀ * MvPolynomial.X x₀ + q_rest) :
    (Ideal.span ({h, q} : Set _)).IsPrime := by
  let σ_map : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
    MvPolynomial.aeval (fun v => if v = x₀ then -MvPolynomial.C c₀⁻¹ * q_rest else MvPolynomial.X v)
  have hσ_fix : ∀ f : MvPolynomial σ K, x₀ ∉ f.vars → σ_map f = f := by
    intro f hf
    have h1 : σ_map f = MvPolynomial.aeval (MvPolynomial.X (R := K)) f := by
      rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq,
        MvPolynomial.eval₂_eq]
      refine Finset.sum_congr rfl fun e he => ?_
      congr 1
      refine Finset.prod_congr rfl fun v hv => ?_
      have hv_vars : v ∈ f.vars := mem_vars_of_mem_support he (Finsupp.mem_support_iff.mp hv)
      have hne : v ≠ x₀ := fun heq => hf (heq ▸ hv_vars)
      simp [hne]
    rw [h1, MvPolynomial.aeval_X_left_apply]
  have hσ_h : σ_map h = h := hσ_fix h hh_x₀
  have hσ_q : σ_map q = 0 := by
    rw [hq_eq, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, if_pos rfl,
      hσ_fix q_rest hq_rest_x₀]
    change MvPolynomial.C c₀ * (-MvPolynomial.C c₀⁻¹ * q_rest) + q_rest = 0
    have hmul : (MvPolynomial.C c₀ : MvPolynomial σ K) * -MvPolynomial.C c₀⁻¹ = -1 := by
      rw [mul_neg, ← map_mul, mul_inv_cancel₀ hc₀, map_one]
    rw [← mul_assoc, hmul, neg_one_mul, neg_add_cancel]
  have hsub_mem : ∀ f : MvPolynomial σ K, f - σ_map f ∈ Ideal.span ({q} : Set _) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C]
      change MvPolynomial.C c - MvPolynomial.C c ∈ _
      rw [sub_self]; exact Ideal.zero_mem _
    | add p₁ p₂ h₁ h₂ =>
      rw [map_add]
      have : p₁ + p₂ - (σ_map p₁ + σ_map p₂) = (p₁ - σ_map p₁) + (p₂ - σ_map p₂) := by ring
      rw [this]; exact Ideal.add_mem _ h₁ h₂
    | mul_X p v hp =>
      rw [map_mul]
      have hXv : MvPolynomial.X v - σ_map (MvPolynomial.X v) ∈ Ideal.span ({q} : Set _) := by
        rw [MvPolynomial.aeval_X]
        split_ifs with hv
        · subst hv
          rw [Ideal.mem_span_singleton]
          refine ⟨MvPolynomial.C c₀⁻¹, ?_⟩
          rw [hq_eq, add_mul]
          have h1 : MvPolynomial.C c₀ * MvPolynomial.X v * MvPolynomial.C c₀⁻¹ = MvPolynomial.X v := by
            rw [mul_right_comm, ← map_mul, mul_inv_cancel₀ hc₀, map_one, one_mul]
          rw [h1]
          ring
        · rw [sub_self]; exact Ideal.zero_mem _
      have : p * MvPolynomial.X v - σ_map p * σ_map (MvPolynomial.X v) =
          (p - σ_map p) * MvPolynomial.X v + σ_map p * (MvPolynomial.X v - σ_map (MvPolynomial.X v)) := by
        ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ hXv)
  haveI : (Ideal.span ({h} : Set _)).IsPrime :=
    (Ideal.span_singleton_prime hh_irred.ne_zero).mpr hh_irred.prime
  haveI : IsDomain (MvPolynomial σ K ⧸ Ideal.span ({h} : Set _)) := Ideal.Quotient.isDomain _
  let φ : MvPolynomial σ K →+* MvPolynomial σ K ⧸ Ideal.span ({h} : Set _) :=
    (Ideal.Quotient.mk (Ideal.span ({h} : Set _))).comp σ_map.toRingHom
  have hker : RingHom.ker φ = Ideal.span ({h, q} : Set _) := by
    ext f
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk (Ideal.span ({h} : Set _)) (σ_map f) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hmem
      have h1 : σ_map f ∈ Ideal.span ({h, q} : Set _) :=
        Ideal.span_mono (by intro x hx; simp at hx; simp [hx]) hmem
      have h2 : f - σ_map f ∈ Ideal.span ({h, q} : Set _) :=
        Ideal.span_mono (by intro x hx; simp at hx; simp [hx]) (hsub_mem f)
      have : f = (f - σ_map f) + σ_map f := by ring
      rw [this]; exact Ideal.add_mem _ h2 h1
    · intro hmem
      rw [Ideal.mem_span_pair] at hmem
      rcases hmem with ⟨a, b, rfl⟩
      rw [map_add, map_mul, map_mul, hσ_h, hσ_q, mul_zero, add_zero]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton h))
  rw [← hker]
  exact RingHom.ker_isPrime φ

/-- Setting `z₁ = X none ↦ 0` from `K[Option τ]` to `K[τ]`. -/
private noncomputable def evalZ0 {K : Type} [Field K] {τ : Type} :
    MvPolynomial (Option τ) K →ₐ[K] MvPolynomial τ K :=
  MvPolynomial.aeval (fun v => match v with | none => 0 | some t => MvPolynomial.X t)

private lemma evalZ0_monomial {K : Type} [Field K] {τ : Type}
    (e : Option τ →₀ ℕ) (c : K) :
    evalZ0 (MvPolynomial.monomial e c) =
      if e none = 0 then
        MvPolynomial.monomial (e.comapDomain some (Option.some_injective τ).injOn) c
      else 0 := by
  classical
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
  have hC : evalZ0 (K := K) (MvPolynomial.C c : MvPolynomial (Option τ) K) = MvPolynomial.C c := by
    simp [evalZ0]
  rw [hC]
  split_ifs with h0
  · rw [MvPolynomial.monomial_eq, Finsupp.prod]
    congr 1
    refine Finset.prod_bij (fun x hx => match x with
        | some t => t
        | none => False.elim (by simp [Finsupp.mem_support_iff, h0] at hx))
      (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ h => ?_) (fun t ht => ?_) (fun x hx => ?_)
    · cases x with
      | some t =>
        simp only [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at hx ⊢
        exact hx
      | none => simp [Finsupp.mem_support_iff, h0] at hx
    · cases x₁ <;> cases x₂ <;> simp [Finsupp.mem_support_iff, h0] at hx₁ hx₂ h ⊢
      exact h
    · simp only [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at ht
      exact ⟨some t, Finsupp.mem_support_iff.mpr ht, rfl⟩
    · cases x with
      | some t => simp [evalZ0, map_pow]
      | none => simp [Finsupp.mem_support_iff, h0] at hx
  · have hmem : none ∈ e.support := Finsupp.mem_support_iff.mpr h0
    have hprod0 : ∏ x ∈ e.support, evalZ0 (K := K) (MvPolynomial.X x ^ e x) = 0 := by
      refine Finset.prod_eq_zero hmem ?_
      rw [map_pow, evalZ0, MvPolynomial.aeval_X, zero_pow h0]
    rw [hprod0, mul_zero]

private lemma evalZ0_rename_some {K : Type} [Field K] {τ : Type} (f : MvPolynomial τ K) :
    evalZ0 (MvPolynomial.rename some f) = f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [evalZ0]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p t hp =>
    rw [map_mul, map_mul, hp, MvPolynomial.rename_X]
    simp [evalZ0]

private lemma evalZ0_eq_zero_iff_X_none_dvd {K : Type} [Field K] {τ : Type}
    (f : MvPolynomial (Option τ) K) :
    evalZ0 f = 0 ↔ MvPolynomial.X none ∣ f := by
  classical
  constructor
  · intro hf0
    have hcoeff : ∀ e ∈ f.support, e none ≠ 0 := by
      intro e he hnone
      have h1 : (evalZ0 f).coeff (e.comapDomain some (Option.some_injective τ).injOn) = f.coeff e := by
        conv_lhs => rw [f.as_sum, map_sum]
        rw [MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single e]
        · rw [evalZ0_monomial, if_pos hnone, MvPolynomial.coeff_monomial, if_pos rfl]
        · intro b hb hbe
          rw [evalZ0_monomial]
          split_ifs with hb0
          · rw [MvPolynomial.coeff_monomial]
            split_ifs with hcom
            · exfalso; apply hbe
              ext x
              cases x with
              | none => rw [hb0, hnone]
              | some t =>
                have := congr_arg (fun g : τ →₀ ℕ => g t) hcom
                simpa [Finsupp.comapDomain_apply] using this
            · rfl
          · simp
        · intro he_not; exact absurd he he_not
      rw [hf0] at h1
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
      exact MvPolynomial.mem_support_iff.mp he h1.symm
    let Q : MvPolynomial (Option τ) K :=
      ∑ e ∈ f.support, MvPolynomial.monomial (e - Finsupp.single none 1) (f.coeff e)
    refine ⟨Q, ?_⟩
    conv_lhs => rw [f.as_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    have he_eq : e = Finsupp.single none 1 + (e - Finsupp.single none 1) := by
      ext x
      cases x with
      | none =>
        have hpos : 1 ≤ e none := Nat.one_le_iff_ne_zero.mpr (hcoeff e he)
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      | some t =>
        simp [Finsupp.add_apply, Finsupp.tsub_apply]
    rw [← he_eq]
  · rintro ⟨Q, rfl⟩
    rw [map_mul]
    have : evalZ0 (K := K) (MvPolynomial.X none : MvPolynomial (Option τ) K) = 0 := by
      simp [evalZ0]
    rw [this, zero_mul]

private lemma evalZ0_vars_subset {K : Type} [Field K] {τ : Type} [DecidableEq τ]
    (f : MvPolynomial (Option τ) K) {t : τ} (ht : t ∈ (evalZ0 f).vars) :
    some t ∈ f.vars := by
  classical
  have hmem : ∃ d ∈ (evalZ0 f).support, d t ≠ 0 := by
    rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.degrees_def] at ht
    suffices ∀ (S : Finset (τ →₀ ℕ)), t ∈ S.sup Finsupp.toMultiset → ∃ d ∈ S, d t ≠ 0 from
      this _ ht
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sup_insert]
      intro hmem
      rcases Multiset.mem_union.mp hmem with ha | hs
      · exact ⟨a, Finset.mem_insert_self a s, by
          have := Multiset.count_pos.mpr ha
          rw [Finsupp.count_toMultiset] at this
          omega⟩
      · rcases ih hs with ⟨d, hd, hdt⟩
        exact ⟨d, Finset.mem_insert_of_mem hd, hdt⟩
  rcases hmem with ⟨d, hd_supp, hd_t⟩
  rw [MvPolynomial.mem_support_iff] at hd_supp
  conv_lhs at hd_supp => rw [f.as_sum, map_sum]
  rw [MvPolynomial.coeff_sum] at hd_supp
  obtain ⟨e, he_supp, he_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd_supp
  rw [evalZ0_monomial] at he_ne
  split_ifs at he_ne with h0
  · rw [MvPolynomial.coeff_monomial] at he_ne
    split_ifs at he_ne with hcom
    · subst hcom
      have het : e (some t) ≠ 0 := by simpa [Finsupp.comapDomain_apply] using hd_t
      exact mem_vars_of_mem_support he_supp het
    · exact absurd rfl he_ne
  · simp at he_ne

private lemma totalDegree_evalZ0_le {K : Type} [Field K] {τ : Type}
    (f : MvPolynomial (Option τ) K) :
    (evalZ0 f).totalDegree ≤ f.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro d hd
  rw [MvPolynomial.mem_support_iff] at hd
  conv_lhs at hd => rw [f.as_sum, map_sum]
  rw [MvPolynomial.coeff_sum] at hd
  obtain ⟨e, he_supp, he_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [evalZ0_monomial] at he_ne
  split_ifs at he_ne with h0
  · rw [MvPolynomial.coeff_monomial] at he_ne
    split_ifs at he_ne with hcom
    · subst hcom
      have hle : (e.comapDomain some (Option.some_injective τ).injOn).sum (fun _ k => k) ≤
          e.sum (fun _ k => k) := by
        have h1 := weight_option_split (w := fun _ => 1) rfl e
        simp only [Finsupp.weight_apply, smul_eq_mul, mul_one, Function.comp_apply] at h1
        omega
      exact le_trans hle (Finset.le_sup (f := fun s : Option τ →₀ ℕ => s.sum fun _ k => k) he_supp)
    · exact absurd rfl he_ne
  · simp at he_ne

/-- Weight-`k` component of a product with a weighted-homogeneous polynomial `P` of weight `d`:
`weightedHomogeneousComponent w k (A * P) = weightedHomogeneousComponent w (k - d) A * P`
when `d ≤ k`, and `0` when `k < d`. -/
private lemma weightedHomogComp_mul_right {σ K : Type*} [CommRing K]
    {w : σ → ℕ} {d k : ℕ} {A P : MvPolynomial σ K}
    (hP : P.IsWeightedHomogeneous w d) :
    MvPolynomial.weightedHomogeneousComponent w k (A * P) =
      if d ≤ k then MvPolynomial.weightedHomogeneousComponent w (k - d) A * P else 0 := by
  classical
  apply MvPolynomial.ext
  intro e
  rw [MvPolynomial.coeff_weightedHomogeneousComponent]
  split_ifs with hwk hdk
  · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    rw [MvPolynomial.coeff_weightedHomogeneousComponent]
    split_ifs with hwx
    · rfl
    · by_cases hPx : P.coeff x.2 = 0
      · simp [hPx]
      · exfalso; apply hwx
        have h2 : Finsupp.weight w x.2 = d := hP hPx
        have hadd : Finsupp.weight w x.1 + Finsupp.weight w x.2 = Finsupp.weight w e := by
          rw [← map_add, hx]
        omega
  · simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    exact coeff_mul_eq_zero_of_isWeightedHomog hP (by omega)
  · symm
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    rw [MvPolynomial.coeff_weightedHomogeneousComponent]
    split_ifs with hwx
    · by_cases hPx : P.coeff x.2 = 0
      · simp [hPx]
      · exfalso; apply hwk
        have h2 : Finsupp.weight w x.2 = d := hP hPx
        have hadd : Finsupp.weight w x.1 + Finsupp.weight w x.2 = Finsupp.weight w e := by
          rw [← map_add, hx]
        omega
    · simp
  · simp

/-- Homogenizing lift to a specified weight `N` (`w none = 1`). -/
private noncomputable def homogLift {K : Type} [Field K] {τ : Type}
    (w : Option τ → ℕ) (N : ℕ) (f : MvPolynomial τ K) : MvPolynomial (Option τ) K :=
  ∑ e ∈ f.support, MvPolynomial.monomial
    (e.mapDomain some + Finsupp.single none (N - Finsupp.weight (w ∘ some) e)) (f.coeff e)

private lemma homogLift_add {K : Type} [Field K] {τ : Type}
    (w : Option τ → ℕ) (N : ℕ) (f g : MvPolynomial τ K) :
    homogLift w N (f + g) = homogLift w N f + homogLift w N g := by
  classical
  have hsum : ∀ p : MvPolynomial τ K, ∀ S : Finset (τ →₀ ℕ), p.support ⊆ S →
      homogLift w N p = ∑ e ∈ S, MvPolynomial.monomial
        (e.mapDomain some + Finsupp.single none (N - Finsupp.weight (w ∘ some) e)) (p.coeff e) := by
    intro p S hS
    unfold homogLift
    refine Finset.sum_subset hS fun e _ he => ?_
    rw [MvPolynomial.notMem_support_iff.mp he, map_zero]
  let S := f.support ∪ g.support
  have hfg : (f + g).support ⊆ S := MvPolynomial.support_add
  rw [hsum (f + g) S hfg, hsum f S Finset.subset_union_left, hsum g S Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← map_add]; rfl

private lemma homogLift_mul {K : Type} [Field K] {τ : Type}
    (w : Option τ → ℕ) (N₁ N₂ : ℕ) (f g : MvPolynomial τ K)
    (hf : ∀ e ∈ f.support, Finsupp.weight (w ∘ some) e ≤ N₁)
    (hg : ∀ e ∈ g.support, Finsupp.weight (w ∘ some) e ≤ N₂) :
    homogLift w (N₁ + N₂) (f * g) = homogLift w N₁ f * homogLift w N₂ g := by
  classical
  have hmon : ∀ (e₁ e₂ : τ →₀ ℕ) (c₁ c₂ : K),
      Finsupp.weight (w ∘ some) e₁ ≤ N₁ → Finsupp.weight (w ∘ some) e₂ ≤ N₂ →
      homogLift w (N₁ + N₂) (MvPolynomial.monomial e₁ c₁ * MvPolynomial.monomial e₂ c₂) =
        MvPolynomial.monomial (e₁.mapDomain some + Finsupp.single none (N₁ - Finsupp.weight (w ∘ some) e₁)) c₁ *
        MvPolynomial.monomial (e₂.mapDomain some + Finsupp.single none (N₂ - Finsupp.weight (w ∘ some) e₂)) c₂ := by
    intro e₁ e₂ c₁ c₂ h1 h2
    rw [MvPolynomial.monomial_mul, MvPolynomial.monomial_mul]
    by_cases hc : c₁ * c₂ = 0
    · simp [hc, homogLift]
    · unfold homogLift
      rw [MvPolynomial.support_monomial, if_neg hc, Finset.sum_singleton,
        MvPolynomial.coeff_monomial, if_pos rfl]
      congr 1
      rw [map_add, Finsupp.mapDomain_add]
      have hsub : N₁ + N₂ - (Finsupp.weight (w ∘ some) e₁ + Finsupp.weight (w ∘ some) e₂) =
          (N₁ - Finsupp.weight (w ∘ some) e₁) + (N₂ - Finsupp.weight (w ∘ some) e₂) := by omega
      rw [hsub, Finsupp.single_add]
      abel
  have hlin : ∀ (S : Finset (τ →₀ ℕ)) (h : (τ →₀ ℕ) → MvPolynomial τ K),
      homogLift w (N₁ + N₂) (∑ e ∈ S, h e) = ∑ e ∈ S, homogLift w (N₁ + N₂) (h e) := by
    intro S h
    induction S using Finset.induction_on with
    | empty => simp [homogLift]
    | @insert a s has ih => rw [Finset.sum_insert has, homogLift_add, ih, Finset.sum_insert has]
  conv_lhs => rw [f.as_sum, g.as_sum, Finset.sum_mul]
  rw [hlin]
  have hrhs : homogLift w N₁ f * homogLift w N₂ g =
      ∑ e₁ ∈ f.support, ∑ e₂ ∈ g.support,
        MvPolynomial.monomial (e₁.mapDomain some + Finsupp.single none (N₁ - Finsupp.weight (w ∘ some) e₁)) (f.coeff e₁) *
        MvPolynomial.monomial (e₂.mapDomain some + Finsupp.single none (N₂ - Finsupp.weight (w ∘ some) e₂)) (g.coeff e₂) := by
    unfold homogLift
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e₁ _ => Finset.mul_sum _ _ _
  rw [hrhs]
  refine Finset.sum_congr rfl fun e₁ he₁ => ?_
  rw [Finset.mul_sum, hlin]
  refine Finset.sum_congr rfl fun e₂ he₂ => ?_
  exact hmon e₁ e₂ (f.coeff e₁) (g.coeff e₂) (hf e₁ he₁) (hg e₂ he₂)

private lemma homogLift_dehomog {K : Type} [Field K] {τ : Type}
    {w : Option τ → ℕ} (hw_z : w none = 1) {m N : ℕ} (hmN : m ≤ N)
    {F : MvPolynomial (Option τ) K} (hF : F.IsWeightedHomogeneous w m) :
    homogLift w N (dehomog F) = MvPolynomial.X none ^ (N - m) * F := by
  classical
  conv_rhs => rw [F.as_sum, Finset.mul_sum]
  have hbij : (dehomog F).support =
      F.support.image (fun e => e.comapDomain some (Option.some_injective τ).injOn) := by
    ext d
    simp only [Finset.mem_image, MvPolynomial.mem_support_iff]
    constructor
    · intro hd
      conv_lhs at hd => rw [F.as_sum, map_sum]
      rw [MvPolynomial.coeff_sum] at hd
      obtain ⟨e, he_supp, he_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
      rw [dehomog_monomial, MvPolynomial.coeff_monomial] at he_ne
      split_ifs at he_ne with hcom
      · exact ⟨e, MvPolynomial.mem_support_iff.mp he_supp, hcom⟩
      · exact absurd rfl he_ne
    · rintro ⟨e, he, rfl⟩
      rw [coeff_dehomog_of_isWeightedHomog hw_z hF (MvPolynomial.mem_support_iff.mpr he)]
      exact he
  unfold homogLift
  rw [hbij, Finset.sum_image]
  · refine Finset.sum_congr rfl fun e he => ?_
    rw [coeff_dehomog_of_isWeightedHomog hw_z hF he, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul]
    have hwe : Finsupp.weight w e = m := hF (MvPolynomial.mem_support_iff.mp he)
    have hsplit := weight_option_split hw_z e
    have hexp : (e.comapDomain some (Option.some_injective τ).injOn).mapDomain some +
        Finsupp.single none (N - Finsupp.weight (w ∘ some) (e.comapDomain some (Option.some_injective τ).injOn)) =
        Finsupp.single none (N - m) + e := by
      ext x
      cases x with
      | none =>
        have hnot : (Finsupp.mapDomain some (e.comapDomain some (Option.some_injective τ).injOn)) none = 0 :=
          Finsupp.mapDomain_of_notMem_range _ none (by simp)
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, hnot, zero_add]
        omega
      | some t =>
        have hmapS : (Finsupp.mapDomain some (e.comapDomain some (Option.some_injective τ).injOn)) (some t) =
            (e.comapDomain some (Option.some_injective τ).injOn) t :=
          mapDomain_apply_inj (Option.some_injective τ) _ t
        have hne_none : (Finsupp.single (none : Option τ) (N - Finsupp.weight (w ∘ some) (e.comapDomain some (Option.some_injective τ).injOn))) (some t) = 0 :=
          Finsupp.single_eq_of_ne (Option.some_ne_none t)
        have hne_none2 : (Finsupp.single (none : Option τ) (N - m)) (some t) = 0 :=
          Finsupp.single_eq_of_ne (Option.some_ne_none t)
        simp only [Finsupp.add_apply, hmapS, Finsupp.comapDomain_apply, hne_none, hne_none2,
          add_zero, zero_add]
    rw [hexp]
  · intro e₁ he₁ e₂ he₂ hcom
    dsimp only at hcom
    have h1 := weight_option_split hw_z e₁
    have h2 := weight_option_split hw_z e₂
    have hm1 : Finsupp.weight w e₁ = m := hF (MvPolynomial.mem_support_iff.mp he₁)
    have hm2 : Finsupp.weight w e₂ = m := hF (MvPolynomial.mem_support_iff.mp he₂)
    ext x
    cases x with
    | none => rw [hcom] at h1; omega
    | some t =>
      have := congr_arg (fun g : τ →₀ ℕ => g t) hcom
      simpa [Finsupp.comapDomain_apply] using this

/-- Weight-`k` component of a product equals the antidiagonal sum of component products. -/
private lemma weightedHomogComp_mul {σ K : Type*} [CommRing K] (w : σ → ℕ) (k : ℕ)
    (f g : MvPolynomial σ K) :
    MvPolynomial.weightedHomogeneousComponent w k (f * g) =
      ∑ p ∈ Finset.antidiagonal k,
        MvPolynomial.weightedHomogeneousComponent w p.1 f *
          MvPolynomial.weightedHomogeneousComponent w p.2 g := by
  classical
  apply MvPolynomial.ext
  intro e
  rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_sum]
  split_ifs with hwe
  · rw [MvPolynomial.coeff_mul]
    have hswap : ∑ p ∈ Finset.antidiagonal k,
        (MvPolynomial.weightedHomogeneousComponent w p.1 f *
          MvPolynomial.weightedHomogeneousComponent w p.2 g).coeff e =
        ∑ x ∈ Finset.antidiagonal e,
          ∑ p ∈ Finset.antidiagonal k,
            (MvPolynomial.weightedHomogeneousComponent w p.1 f).coeff x.1 *
              (MvPolynomial.weightedHomogeneousComponent w p.2 g).coeff x.2 := by
      simp_rw [MvPolynomial.coeff_mul]
      exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    have hsum_w : Finsupp.weight w x.1 + Finsupp.weight w x.2 = k := by
      rw [← map_add, hx, hwe]
    rw [Finset.sum_eq_single (Finsupp.weight w x.1, Finsupp.weight w x.2)]
    · simp [MvPolynomial.coeff_weightedHomogeneousComponent]
    · intro p _ hp
      simp only [MvPolynomial.coeff_weightedHomogeneousComponent]
      split_ifs with h1 h2
      · exfalso; exact hp (Prod.ext h1.symm h2.symm)
      · simp
      · simp
      · simp
    · intro hnot
      exfalso; exact hnot (Finset.mem_antidiagonal.mpr hsum_w)
  · symm
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    simp only [MvPolynomial.coeff_weightedHomogeneousComponent]
    split_ifs with h1 h2
    · exfalso; apply hwe
      rw [← hx, map_add, h1, h2, hp]
    · simp
    · simp
    · simp

/-- If `H, q` are `w`-weighted-homogeneous (`w none = 1`), `¬ X none ∣ H`, no irreducible factor of
`evalZ0 H` divides `evalZ0 q`, and `(dehomog H, dehomog q)` is prime in `K[τ]`, then `(H, q)` is
prime in `K[Option τ]`. -/
private lemma isPrime_span_pair_of_dehomog_isPrime {K : Type} [Field K] {τ : Type}
    {w : Option τ → ℕ} (hw_z : w none = 1) {d w_q : ℕ}
    {H q : MvPolynomial (Option τ) K}
    (hH_hom : H.IsWeightedHomogeneous w d) (hq_hom : q.IsWeightedHomogeneous w w_q)
    (hH_nz : ¬ MvPolynomial.X none ∣ H)
    (hcop : ∀ p : MvPolynomial τ K, Irreducible p → p ∣ evalZ0 H → ¬ p ∣ evalZ0 q)
    (hprime₁ : (Ideal.span ({dehomog H, dehomog q} : Set _)).IsPrime) :
    (Ideal.span ({H, q} : Set _)).IsPrime := by
  classical
  let I := Ideal.span ({H, q} : Set (MvPolynomial (Option τ) K))
  let I₁ := Ideal.span ({dehomog H, dehomog q} : Set (MvPolynomial τ K))
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial (Option τ) K) ∈ I := by rw [htop]; trivial
    rw [Ideal.mem_span_pair] at h1
    rcases h1 with ⟨A, B, hAB⟩
    have h1' : (1 : MvPolynomial τ K) ∈ I₁ := by
      rw [Ideal.mem_span_pair]
      refine ⟨dehomog A, dehomog B, ?_⟩
      rw [← map_mul, ← map_mul, ← map_add, hAB, map_one]
    exact hprime₁.ne_top ((Ideal.eq_top_iff_one I₁).mpr h1')
  -- Step 1: `X none` is a non-zerodivisor modulo `I`.
  have hX_nzd : ∀ u : MvPolynomial (Option τ) K, MvPolynomial.X none * u ∈ I → u ∈ I := by
    intro u hu
    rw [Ideal.mem_span_pair] at hu ⊢
    rcases hu with ⟨A, B, hAB⟩
    have hz0 : evalZ0 A * evalZ0 H + evalZ0 B * evalZ0 q = 0 := by
      rw [← map_mul, ← map_mul, ← map_add, hAB, map_mul]
      have : evalZ0 (K := K) (MvPolynomial.X none : MvPolynomial (Option τ) K) = 0 := by
        simp [evalZ0]
      rw [this, zero_mul]
    have hdvd_B : evalZ0 H ∣ evalZ0 q * evalZ0 B := by
      refine ⟨-evalZ0 A, ?_⟩
      calc evalZ0 q * evalZ0 B = evalZ0 B * evalZ0 q := mul_comm _ _
        _ = -(evalZ0 A * evalZ0 H) := eq_neg_of_add_eq_zero_right hz0
        _ = evalZ0 H * -evalZ0 A := by ring
    have hH0_ne : evalZ0 H ≠ 0 := mt (evalZ0_eq_zero_iff_X_none_dvd H).mp hH_nz
    obtain ⟨W, hW⟩ := ufd_coprime_dvd_mul hH0_ne hcop hdvd_B
    let W' := MvPolynomial.rename some W
    have hB_sub : evalZ0 (B - H * W') = 0 := by
      rw [map_sub, map_mul, evalZ0_rename_some, hW, sub_self]
    obtain ⟨B₁, hB₁⟩ := (evalZ0_eq_zero_iff_X_none_dvd _).mp hB_sub
    have hB_eq : B = H * W' + MvPolynomial.X none * B₁ := by
      calc B = (B - H * W') + H * W' := by ring
        _ = MvPolynomial.X none * B₁ + H * W' := by rw [hB₁]
        _ = H * W' + MvPolynomial.X none * B₁ := by ring
    have hX_eq : MvPolynomial.X none * (u - B₁ * q) = (A + W' * q) * H := by
      calc MvPolynomial.X none * (u - B₁ * q)
          = MvPolynomial.X none * u - MvPolynomial.X none * B₁ * q := by ring
        _ = A * H + B * q - MvPolynomial.X none * B₁ * q := by rw [← hAB]
        _ = (A + W' * q) * H := by rw [hB_eq]; ring
    have hX_prime : Prime (MvPolynomial.X none : MvPolynomial (Option τ) K) :=
      MvPolynomial.prime_X
    have hX_dvd_prod : MvPolynomial.X none ∣ (A + W' * q) * H := ⟨u - B₁ * q, hX_eq.symm⟩
    have hX_dvd_A : MvPolynomial.X none ∣ A + W' * q :=
      (hX_prime.dvd_or_dvd hX_dvd_prod).resolve_right hH_nz
    obtain ⟨A₁, hA₁⟩ := hX_dvd_A
    refine ⟨A₁, B₁, ?_⟩
    have hcancel : u - B₁ * q = A₁ * H := by
      apply mul_left_cancel₀ (MvPolynomial.X_ne_zero (R := K) none)
      rw [hX_eq, hA₁]; ring
    calc A₁ * H + B₁ * q = (u - B₁ * q) + B₁ * q := by rw [hcancel]
      _ = u := by ring
  have hX_pow_nzd : ∀ (N : ℕ) (u : MvPolynomial (Option τ) K),
      MvPolynomial.X none ^ N * u ∈ I → u ∈ I := by
    intro N
    induction N with
    | zero => intro u hu; simpa using hu
    | succ n ih =>
      intro u hu
      apply ih
      apply hX_nzd
      rw [pow_succ'] at hu
      rwa [← mul_assoc]
  -- Step 2: `I` is closed under taking weighted-homogeneous components.
  have hI_hom : ∀ (h : MvPolynomial (Option τ) K) (k : ℕ),
      h ∈ I → MvPolynomial.weightedHomogeneousComponent w k h ∈ I := by
    intro h k hh
    rw [Ideal.mem_span_pair] at hh
    rcases hh with ⟨A, B, rfl⟩
    rw [map_add, weightedHomogComp_mul_right hH_hom, weightedHomogComp_mul_right hq_hom]
    apply Ideal.add_mem
    · split_ifs
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      · exact Ideal.zero_mem _
    · split_ifs
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      · exact Ideal.zero_mem _
  -- Step 3: For weighted-homogeneous `f`, `dehomog f ∈ I₁ → f ∈ I`.
  have hdehom_to_I : ∀ (m_f : ℕ) (f : MvPolynomial (Option τ) K),
      f.IsWeightedHomogeneous w m_f → dehomog f ∈ I₁ → f ∈ I := by
    intro m_f f hf_hom hmem₁
    rw [Ideal.mem_span_pair] at hmem₁
    rcases hmem₁ with ⟨A₁, B₁, hAB₁⟩
    let wA₁ := A₁.support.sup (fun e => Finsupp.weight (w ∘ some) e)
    let wB₁ := B₁.support.sup (fun e => Finsupp.weight (w ∘ some) e)
    let N := max m_f (max (wA₁ + d) (wB₁ + w_q))
    have hA₁_le : ∀ e ∈ A₁.support, Finsupp.weight (w ∘ some) e ≤ N - d := fun e he => by
      have : Finsupp.weight (w ∘ some) e ≤ wA₁ := Finset.le_sup he
      omega
    have hB₁_le : ∀ e ∈ B₁.support, Finsupp.weight (w ∘ some) e ≤ N - w_q := fun e he => by
      have : Finsupp.weight (w ∘ some) e ≤ wB₁ := Finset.le_sup he
      omega
    have hH_le : ∀ e ∈ (dehomog H).support, Finsupp.weight (w ∘ some) e ≤ d := by
      intro e he
      rw [MvPolynomial.mem_support_iff] at he
      conv_lhs at he => rw [H.as_sum, map_sum]
      rw [MvPolynomial.coeff_sum] at he
      obtain ⟨e', he'_supp, he'_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
      rw [dehomog_monomial, MvPolynomial.coeff_monomial] at he'_ne
      split_ifs at he'_ne with hcom
      · subst hcom
        have h1 := weight_option_split hw_z e'
        have h2 : Finsupp.weight w e' = d := hH_hom (MvPolynomial.mem_support_iff.mp he'_supp)
        omega
      · exact absurd rfl he'_ne
    have hq_le : ∀ e ∈ (dehomog q).support, Finsupp.weight (w ∘ some) e ≤ w_q := by
      intro e he
      rw [MvPolynomial.mem_support_iff] at he
      conv_lhs at he => rw [q.as_sum, map_sum]
      rw [MvPolynomial.coeff_sum] at he
      obtain ⟨e', he'_supp, he'_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
      rw [dehomog_monomial, MvPolynomial.coeff_monomial] at he'_ne
      split_ifs at he'_ne with hcom
      · subst hcom
        have h1 := weight_option_split hw_z e'
        have h2 : Finsupp.weight w e' = w_q := hq_hom (MvPolynomial.mem_support_iff.mp he'_supp)
        omega
      · exact absurd rfl he'_ne
    have hpow_mem : MvPolynomial.X none ^ (N - m_f) * f ∈ I := by
      rw [← homogLift_dehomog hw_z (le_max_left _ _) hf_hom, ← hAB₁, homogLift_add]
      have hNd : N - d + d = N := by omega
      have hNq : N - w_q + w_q = N := by omega
      have h1 : homogLift w N (A₁ * dehomog H) = homogLift w (N - d) A₁ * H := by
        conv_lhs => rw [← hNd]
        rw [homogLift_mul w (N - d) d A₁ (dehomog H) hA₁_le hH_le,
          homogLift_dehomog hw_z le_rfl hH_hom, Nat.sub_self, pow_zero, one_mul]
      have h2 : homogLift w N (B₁ * dehomog q) = homogLift w (N - w_q) B₁ * q := by
        conv_lhs => rw [← hNq]
        rw [homogLift_mul w (N - w_q) w_q B₁ (dehomog q) hB₁_le hq_le,
          homogLift_dehomog hw_z le_rfl hq_hom, Nat.sub_self, pow_zero, one_mul]
      rw [h1, h2]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    exact hX_pow_nzd (N - m_f) f hpow_mem
  -- Step 4: Primality of `I` via minimal-weight homogeneous components not in `I`.
  refine ⟨hI_ne_top, ?_⟩
  intro f g hfg
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hf_not, hg_not⟩
  have hf_ex : ∃ i, MvPolynomial.weightedHomogeneousComponent w i f ∉ I := by
    by_contra hall
    push Not at hall
    apply hf_not
    rw [← MvPolynomial.sum_weightedHomogeneousComponent w f, finsum_def]
    split_ifs
    · exact Ideal.sum_mem _ fun i _ => hall i
    · exact Ideal.zero_mem _
  have hg_ex : ∃ j, MvPolynomial.weightedHomogeneousComponent w j g ∉ I := by
    by_contra hall
    push Not at hall
    apply hg_not
    rw [← MvPolynomial.sum_weightedHomogeneousComponent w g, finsum_def]
    split_ifs
    · exact Ideal.sum_mem _ fun j _ => hall j
    · exact Ideal.zero_mem _
  let i₀ := Nat.find hf_ex
  let j₀ := Nat.find hg_ex
  have hi₀ : MvPolynomial.weightedHomogeneousComponent w i₀ f ∉ I := Nat.find_spec hf_ex
  have hj₀ : MvPolynomial.weightedHomogeneousComponent w j₀ g ∉ I := Nat.find_spec hg_ex
  have hi_lt : ∀ i < i₀, MvPolynomial.weightedHomogeneousComponent w i f ∈ I := fun i hi =>
    by_contra (Nat.find_min hf_ex hi)
  have hj_lt : ∀ j < j₀, MvPolynomial.weightedHomogeneousComponent w j g ∈ I := fun j hj =>
    by_contra (Nat.find_min hg_ex hj)
  have hprod_mem : MvPolynomial.weightedHomogeneousComponent w i₀ f *
      MvPolynomial.weightedHomogeneousComponent w j₀ g ∈ I := by
    have htotal : MvPolynomial.weightedHomogeneousComponent w (i₀ + j₀) (f * g) ∈ I :=
      hI_hom (f * g) (i₀ + j₀) hfg
    rw [weightedHomogComp_mul w (i₀ + j₀) f g] at htotal
    let F_term : ℕ × ℕ → MvPolynomial (Option τ) K := fun p =>
      MvPolynomial.weightedHomogeneousComponent w p.1 f *
        MvPolynomial.weightedHomogeneousComponent w p.2 g
    have hrest : ∑ p ∈ (Finset.antidiagonal (i₀ + j₀)).erase (i₀, j₀), F_term p ∈ I := by
      refine Ideal.sum_mem _ fun p hp => ?_
      rw [Finset.mem_erase, Finset.mem_antidiagonal] at hp
      by_cases hlt1 : p.1 < i₀
      · exact Ideal.mul_mem_right _ _ (hi_lt p.1 hlt1)
      · have hlt2 : p.2 < j₀ := by
          by_contra hge2
          apply hp.1
          exact Prod.ext (by omega) (by omega)
        exact Ideal.mul_mem_left _ _ (hj_lt p.2 hlt2)
    have hsplit : ∑ p ∈ Finset.antidiagonal (i₀ + j₀), F_term p =
        F_term (i₀, j₀) + ∑ p ∈ (Finset.antidiagonal (i₀ + j₀)).erase (i₀, j₀), F_term p :=
      (Finset.add_sum_erase (Finset.antidiagonal (i₀ + j₀)) F_term
        (Finset.mem_antidiagonal.mpr rfl)).symm
    change ∑ p ∈ Finset.antidiagonal (i₀ + j₀), F_term p ∈ I at htotal
    rw [hsplit] at htotal
    have hsub := Ideal.sub_mem _ htotal hrest
    simpa only [add_sub_cancel_right] using hsub
  have hdehom_prod : dehomog (MvPolynomial.weightedHomogeneousComponent w i₀ f) *
      dehomog (MvPolynomial.weightedHomogeneousComponent w j₀ g) ∈ I₁ := by
    rw [← map_mul]
    rw [Ideal.mem_span_pair] at hprod_mem ⊢
    rcases hprod_mem with ⟨A, B, hAB⟩
    exact ⟨dehomog A, dehomog B, by rw [← map_mul, ← map_mul, ← map_add, hAB]⟩
  rcases hprime₁.mem_or_mem hdehom_prod with hf₁ | hg₁
  · exact hi₀ (hdehom_to_I i₀ _ (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous i₀ f) hf₁)
  · exact hj₀ (hdehom_to_I j₀ _ (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous j₀ g) hg₁)

end Helpers

/-! ## 2. Case 1 (`q ~ z₁`) and Case 2 (`q ≁ z₁`) Factor Bounds -/

section FactorBounds

/-- `q ∈ K[ιA]` is a zerodivisor modulo `dnpPolyRs sz H P s` in `R_s[Fin r]`. -/
private def BadFor {K : Type} [Field K] {β r : ℕ}
    (sz : Fin β → ℕ)
    (H : Fin β → MvPolynomial (Option (Σ s : Fin β, Fin (sz s))) K)
    (P : MvPolynomial (Option (Σ s : Fin β, Fin (sz s)) ⊕ Fin r) K)
    (q : MvPolynomial (Option (Σ s : Fin β, Fin (sz s))) K)
    (s : Fin β) : Prop :=
  ∃ g : MvPolynomial (Fin r)
      (MvPolynomial (Option (Σ t : Fin β, Fin (sz t))) K ⧸ Ideal.span ({H s} : Set _)),
    dnpPolyRs sz H P s ∣
      MvPolynomial.C (Ideal.Quotient.mk (Ideal.span ({H s} : Set _)) q) * g ∧
    ¬ dnpPolyRs sz H P s ∣ g

/-- Helper: `q ∈ K[ιA]` cannot divide every `y`-coefficient of an irreducible `P ∈ K[ιA ⊕ Fin r]`
that depends on at least one `y`-variable. -/
private lemma exists_coeff_not_dvd_of_irred {K : Type} [Field K] {σ : Type*} [DecidableEq σ] {r : ℕ}
    {P : MvPolynomial (σ ⊕ Fin r) K} (hP_irred : Irreducible P)
    (hP_notA : ∃ j : Fin r, Sum.inr j ∈ P.vars)
    {q : MvPolynomial σ K} (hq_irred : Irreducible q) :
    let P_A := (MvPolynomial.sumAlgEquiv K (Fin r) σ)
      (MvPolynomial.rename (Equiv.sumComm σ (Fin r)) P)
    ∃ α : Fin r →₀ ℕ, ¬ q ∣ P_A.coeff α := by
  classical
  dsimp only
  set P_A := (MvPolynomial.sumAlgEquiv K (Fin r) σ)
    (MvPolynomial.rename (Equiv.sumComm σ (Fin r)) P)
  by_contra hall
  push Not at hall
  choose f hf using hall
  let e : MvPolynomial (σ ⊕ Fin r) K ≃+* MvPolynomial (Fin r) (MvPolynomial σ K) :=
    (MvPolynomial.renameEquiv K (Equiv.sumComm σ (Fin r))).toRingEquiv.trans
      (MvPolynomial.sumAlgEquiv K (Fin r) σ).toRingEquiv
  let Q : MvPolynomial (Fin r) (MvPolynomial σ K) :=
    ∑ α ∈ P_A.support, MvPolynomial.monomial α (f α)
  have hPA_eq : P_A = MvPolynomial.C q * Q := by
    apply MvPolynomial.ext
    intro α
    rw [MvPolynomial.coeff_C_mul]
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
      MvPolynomial.mem_support_iff]
    split_ifs with hne
    · exact hf α
    · rw [not_not.mp hne, mul_zero]
  have hdvd : MvPolynomial.rename Sum.inl q ∣ P := by
    refine ⟨e.symm Q, ?_⟩
    apply e.injective
    have he_inl : e (MvPolynomial.rename Sum.inl q) = MvPolynomial.C q :=
      sumAlgEquiv_rename_sumComm_inl q
    rw [map_mul, he_inl, e.apply_symm_apply]
    exact hPA_eq
  have hq_nu : ¬ IsUnit (MvPolynomial.rename (R := K) (Sum.inl : σ → σ ⊕ Fin r) q) := by
    intro hu
    rcases mvPoly_isUnit_iff_eq_C.mp hu with ⟨c, hc0, hce⟩
    apply hq_irred.not_isUnit
    refine mvPoly_isUnit_iff_eq_C.mpr ⟨c, hc0, ?_⟩
    exact MvPolynomial.rename_injective Sum.inl Sum.inl_injective (by rw [hce, MvPolynomial.rename_C])
  rcases hdvd with ⟨R, hR⟩
  rcases hP_irred.isUnit_or_isUnit hR with hu | hRu
  · exact hq_nu hu
  · rcases mvPoly_isUnit_iff_eq_C.mp hRu with ⟨c, hc0, rfl⟩
    rcases hP_notA with ⟨j, hj⟩
    have hsub : P.vars ⊆ (MvPolynomial.rename (R := K) (Sum.inl : σ → σ ⊕ Fin r) q).vars := by
      rw [hR]
      exact vars_subset_of_dvd (by
        intro h0; exact hq_irred.ne_zero
          (MvPolynomial.rename_injective Sum.inl Sum.inl_injective (by rw [h0, map_zero])))
        ⟨MvPolynomial.C c⁻¹, by
          rw [mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, mul_one]⟩
    have hj' : Sum.inr j ∈ (MvPolynomial.rename (R := K) (Sum.inl : σ → σ ⊕ Fin r) q).vars := hsub hj
    have hvars := MvPolynomial.vars_rename (f := (Sum.inl : σ → σ ⊕ Fin r)) q hj'
    simp at hvars

/-- **Case 1 (`q ~ z₁`)**: If `Associated q (MvPolynomial.X none)`, at most `d ≤ 3` indices `s`
satisfy `BadFor sz H P q s`. -/
private lemma bound_S_q_case1 {K : Type} [Field K]
    {β d m r : ℕ} (hd : 2 ≤ d) (hd3 : d ≤ 3) (hmd : m ≤ d)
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
    (hP_irred : Irreducible P)
    (hP_notA : ∃ j : Fin r, Sum.inr j ∈ P.vars)
    (q : MvPolynomial (Option (Σ s : Fin β, Fin (sz s))) K)
    (hq_z : Associated q (MvPolynomial.X none))
    (S_q : Finset (Fin β))
    (hS_q : ∀ s ∈ S_q, BadFor sz H P q s) :
    S_q.card ≤ 11 := by
  classical
  let ιB := Σ s : Fin β, Fin (sz s)
  let ιA := Option ιB
  set P_A := (MvPolynomial.sumAlgEquiv K (Fin r) ιA)
    (MvPolynomial.rename (Equiv.sumComm ιA (Fin r)) P)
  have hX_irred : Irreducible (MvPolynomial.X none : MvPolynomial ιA K) :=
    MvPolynomial.prime_X.irreducible
  obtain ⟨α₂, hα₂⟩ := exists_coeff_not_dvd_of_irred hP_irred hP_notA hX_irred
  set f₂ : MvPolynomial ιA K := P_A.coeff α₂
  set f₂₀ : MvPolynomial ιB K := evalZ0 f₂
  have hf₂₀_ne : f₂₀ ≠ 0 := mt (evalZ0_eq_zero_iff_X_none_dvd f₂).mp hα₂
  have hf₂_hom : f₂.IsWeightedHomogeneous wA (m - Finsupp.weight wy α₂) :=
    (isWeightedHomog_coeff_sumAlgEquiv hP_hom α₂).1
  have hf₂_deg : f₂.totalDegree ≤ m := by
    rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro e he
    have hwe : Finsupp.weight wA e = m - Finsupp.weight wy α₂ :=
      hf₂_hom (MvPolynomial.mem_support_iff.mp he)
    have hle : e.sum (fun _ k => k) ≤ Finsupp.weight wA e := by
      rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum]
      refine Finset.sum_le_sum fun v _ => ?_
      have hv := (hwA_pos v).1
      simp only [smul_eq_mul]
      nlinarith
    omega
  have hf₂₀_deg : f₂₀.totalDegree ≤ d := le_trans (totalDegree_evalZ0_le f₂) (le_trans hf₂_deg hmd)
  -- For every `s ∈ S_q`, some irreducible factor of `evalZ0 (H s)` divides `f₂₀`.
  have hfactor : ∀ s ∈ S_q, ∃ p : MvPolynomial ιB K,
      Irreducible p ∧ p ∣ evalZ0 (H s) ∧ p ∣ f₂₀ := by
    intro s hs
    by_contra hno
    push Not at hno
    obtain ⟨g, hdvd, hndvd⟩ := hS_q s hs
    let R_s := MvPolynomial ιA K ⧸ Ideal.span ({H s} : Set _)
    have hHs_prime : (Ideal.span ({H s} : Set _)).IsPrime :=
      (Ideal.span_singleton_prime (hH_irred s).ne_zero).mpr (hH_irred s).prime
    have hRs_dom : IsDomain R_s := Ideal.Quotient.isDomain _
    let π_s := Ideal.Quotient.mk (Ideal.span ({H s} : Set _))
    -- Replace `q` by `X none` using `hq_z`.
    have hdvd_X : dnpPolyRs sz H P s ∣ MvPolynomial.C (π_s (MvPolynomial.X none)) * g := by
      rcases hq_z with ⟨u, hu⟩
      rcases hdvd with ⟨Q, hQ⟩
      refine ⟨MvPolynomial.C (π_s u.1) * Q, ?_⟩
      calc MvPolynomial.C (π_s (MvPolynomial.X none)) * g
          = MvPolynomial.C (π_s u.1) * (MvPolynomial.C (π_s q) * g) := by
            rw [← mul_assoc, ← map_mul, ← map_mul, mul_comm u.1 q, hu]
        _ = dnpPolyRs sz H P s * (MvPolynomial.C (π_s u.1) * Q) := by
            rw [hQ]; ring
    rcases hdvd_X with ⟨Q, hQ⟩
    obtain ⟨g', rfl⟩ := MvPolynomial.map_surjective π_s Ideal.Quotient.mk_surjective g
    obtain ⟨Q', rfl⟩ := MvPolynomial.map_surjective π_s Ideal.Quotient.mk_surjective Q
    have hdiff0 : MvPolynomial.map π_s (MvPolynomial.C (MvPolynomial.X none) * g' - P_A * Q') = 0 := by
      rw [map_sub, map_mul, map_mul, MvPolynomial.map_C]
      change MvPolynomial.C (π_s (MvPolynomial.X none)) * MvPolynomial.map π_s g' -
        dnpPolyRs sz H P s * MvPolynomial.map π_s Q' = 0
      rw [hQ, sub_self]
    have hdiff_coeff : ∀ α : Fin r →₀ ℕ,
        H s ∣ (MvPolynomial.C (MvPolynomial.X none) * g' - P_A * Q').coeff α := by
      intro α
      have h0 : (MvPolynomial.map π_s (MvPolynomial.C (MvPolynomial.X none) * g' - P_A * Q')).coeff α = 0 := by
        rw [hdiff0]; simp
      rw [MvPolynomial.coeff_map] at h0
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    choose rF hrF using hdiff_coeff
    let R' : MvPolynomial (Fin r) (MvPolynomial ιA K) :=
      ∑ α ∈ (MvPolynomial.C (MvPolynomial.X none) * g' - P_A * Q').support,
        MvPolynomial.monomial α (rF α)
    have hlift : MvPolynomial.C (MvPolynomial.X none) * g' - P_A * Q' = MvPolynomial.C (H s) * R' := by
      apply MvPolynomial.ext
      intro α
      rw [MvPolynomial.coeff_C_mul]
      simp only [R', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
        MvPolynomial.mem_support_iff]
      split_ifs with hne
      · exact hrF α
      · rw [not_not.mp hne, mul_zero]
    -- Apply `evalZ0` coefficientwise.
    have hdvd_z0 : MvPolynomial.C (evalZ0 (H s)) ∣
        MvPolynomial.map evalZ0.toRingHom P_A * MvPolynomial.map evalZ0.toRingHom Q' := by
      refine ⟨-MvPolynomial.map evalZ0.toRingHom R', ?_⟩
      have h1 := congr_arg (MvPolynomial.map evalZ0.toRingHom) hlift
      rw [map_sub, map_mul, map_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_C] at h1
      have hXz : evalZ0 (K := K) (MvPolynomial.X none : MvPolynomial ιA K) = 0 := by simp [evalZ0]
      change MvPolynomial.C (evalZ0 (MvPolynomial.X none)) * MvPolynomial.map evalZ0.toRingHom g' -
        MvPolynomial.map evalZ0.toRingHom P_A * MvPolynomial.map evalZ0.toRingHom Q' =
        MvPolynomial.C (evalZ0 (H s)) * MvPolynomial.map evalZ0.toRingHom R' at h1
      rw [hXz, map_zero, zero_mul, zero_sub] at h1
      linear_combination -h1
    have hH0_ne : evalZ0 (H s) ≠ 0 := mt (evalZ0_eq_zero_iff_X_none_dvd (H s)).mp (hH_nz s)
    have hcop : ∀ p : MvPolynomial ιB K, Irreducible p → p ∣ evalZ0 (H s) →
        ¬ p ∣ (MvPolynomial.map evalZ0.toRingHom P_A).coeff α₂ := by
      intro p hp hpdvd
      rw [MvPolynomial.coeff_map]
      exact hno p hp hpdvd
    obtain ⟨W, hW⟩ := ufd_coprime_C_dvd_mul hH0_ne hcop hdvd_z0
    let W' : MvPolynomial (Fin r) (MvPolynomial ιA K) :=
      MvPolynomial.map (MvPolynomial.rename some).toRingHom W
    have hQ'_sub : MvPolynomial.map evalZ0.toRingHom (Q' - MvPolynomial.C (H s) * W') = 0 := by
      rw [map_sub, map_mul, MvPolynomial.map_C, MvPolynomial.map_map]
      have hcomp : evalZ0.toRingHom.comp (MvPolynomial.rename (R := K) some).toRingHom =
          RingHom.id (MvPolynomial ιB K) :=
        MvPolynomial.ringHom_ext (fun c => by simp [evalZ0]) (fun x => by simp [evalZ0])
      rw [hcomp, MvPolynomial.map_id, hW]
      exact sub_self _
    have hQ'_dvd_X : ∀ α : Fin r →₀ ℕ,
        MvPolynomial.X none ∣ (Q' - MvPolynomial.C (H s) * W').coeff α := by
      intro α
      rw [← evalZ0_eq_zero_iff_X_none_dvd]
      have h0 : (MvPolynomial.map evalZ0.toRingHom (Q' - MvPolynomial.C (H s) * W')).coeff α = 0 := by
        rw [hQ'_sub]; simp
      rwa [MvPolynomial.coeff_map] at h0
    choose qF hqF using hQ'_dvd_X
    let Q₁ : MvPolynomial (Fin r) (MvPolynomial ιA K) :=
      ∑ α ∈ (Q' - MvPolynomial.C (H s) * W').support, MvPolynomial.monomial α (qF α)
    have hQ'_eq : Q' - MvPolynomial.C (H s) * W' = MvPolynomial.C (MvPolynomial.X none) * Q₁ := by
      apply MvPolynomial.ext
      intro α
      rw [MvPolynomial.coeff_C_mul]
      simp only [Q₁, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
        MvPolynomial.mem_support_iff]
      split_ifs with hne
      · exact hqF α
      · rw [not_not.mp hne, mul_zero]
    have hQ_map : MvPolynomial.map π_s Q' =
        MvPolynomial.C (π_s (MvPolynomial.X none)) * MvPolynomial.map π_s Q₁ := by
      have h1 := congr_arg (MvPolynomial.map π_s) hQ'_eq
      rw [map_sub, map_mul, map_mul, MvPolynomial.map_C, MvPolynomial.map_C] at h1
      have hHs0 : π_s (H s) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton (H s)))
      change MvPolynomial.map π_s Q' - MvPolynomial.C (π_s (H s)) * MvPolynomial.map π_s W' =
        MvPolynomial.C (π_s (MvPolynomial.X none)) * MvPolynomial.map π_s Q₁ at h1
      rw [hHs0, map_zero, zero_mul] at h1
      linear_combination h1
    rw [hQ_map] at hQ
    have hX_pi_ne : π_s (MvPolynomial.X none) ≠ 0 := by
      intro h0
      have hdvdH : H s ∣ MvPolynomial.X none :=
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
      have hX_hom : (MvPolynomial.X none : MvPolynomial ιA K).IsWeightedHomogeneous wA 1 := by
        rw [← hwA_z]; exact MvPolynomial.isWeightedHomogeneous_X K wA none
      exact not_dvd_of_lt_weight (hH_hom s) hX_hom (MvPolynomial.X_ne_zero none) (by omega) hdvdH
    have hg_eq : MvPolynomial.map π_s g' = dnpPolyRs sz H P s * MvPolynomial.map π_s Q₁ := by
      apply mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr hX_pi_ne)
      rw [hQ]; ring
    exact hndvd ⟨MvPolynomial.map π_s Q₁, hg_eq⟩
  -- Choose one irreducible factor `p s` per `s ∈ S_q`; disjoint block vars make them non-associate.
  choose p hp_irred hp_H hp_f using fun s (hs : s ∈ S_q) => hfactor s hs
  let H_set : Finset (MvPolynomial ιB K) := S_q.attach.image fun s => p s.1 s.2
  have hp_vars : ∀ s (hs : s ∈ S_q), ∀ v ∈ (p s hs).vars, v.1 = s := by
    intro s hs v hv
    have hH0_ne : evalZ0 (H s) ≠ 0 := mt (evalZ0_eq_zero_iff_X_none_dvd (H s)).mp (hH_nz s)
    have hv1 : v ∈ (evalZ0 (H s)).vars := vars_subset_of_dvd hH0_ne (hp_H s hs) hv
    have hv2 : some v ∈ (H s).vars := evalZ0_vars_subset (H s) hv1
    rcases hH_vars s (some v) hv2 with hnone | ⟨j, hj⟩
    · exact absurd hnone (Option.some_ne_none v)
    · have hveq : v = ⟨s, j⟩ := Option.some_injective _ hj
      rw [hveq]
  have hp_nonempty : ∀ s (hs : s ∈ S_q), (p s hs).vars.Nonempty := by
    intro s hs
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdeg0 : (p s hs).totalDegree = 0 := by
      rw [MvPolynomial.totalDegree]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun e he => ?_)
      rw [Finsupp.sum]
      refine Nat.le_of_eq (Finset.sum_eq_zero fun v hv => ?_)
      have hv_vars : v ∈ (p s hs).vars := mem_vars_of_mem_support he (Finsupp.mem_support_iff.mp hv)
      rw [hemp] at hv_vars; simp at hv_vars
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg0
    have hc0 : (p s hs).coeff 0 ≠ 0 := by
      intro h0; apply (hp_irred s hs).ne_zero; rw [hdeg0, h0, map_zero]
    exact (hp_irred s hs).not_isUnit (mvPoly_isUnit_iff_eq_C.mpr ⟨(p s hs).coeff 0, hc0, hdeg0⟩)
  have hp_nonassoc : ∀ s₁ (hs₁ : s₁ ∈ S_q) s₂ (hs₂ : s₂ ∈ S_q), s₁ ≠ s₂ →
      ¬ Associated (p s₁ hs₁) (p s₂ hs₂) := by
    intro s₁ hs₁ s₂ hs₂ hne hassoc
    obtain ⟨v, hv⟩ := hp_nonempty s₁ hs₁
    have hv2 : v ∈ (p s₂ hs₂).vars := vars_subset_of_dvd (hp_irred s₂ hs₂).ne_zero hassoc.dvd hv
    exact hne ((hp_vars s₁ hs₁ v hv).symm.trans (hp_vars s₂ hs₂ v hv2))
  have hinj : Function.Injective (fun s : {x // x ∈ S_q} => p s.1 s.2) := by
    intro a b hab
    by_contra hne
    have hne' : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
    dsimp only at hab
    exact hp_nonassoc a.1 a.2 b.1 b.2 hne' (by rw [hab])
  have hcard_eq : H_set.card = S_q.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  have hcard_le : H_set.card ≤ f₂₀.totalDegree := by
    refine card_le_totalDegree_of_dvd_deg1 hf₂₀_ne H_set ?_ ?_ ?_
    · intro h hh
      rcases Finset.mem_image.mp hh with ⟨s, _, rfl⟩
      exact hp_irred s.1 s.2
    · intro h₁ hh₁ h₂ hh₂ hne
      rcases Finset.mem_image.mp hh₁ with ⟨s₁, _, rfl⟩
      rcases Finset.mem_image.mp hh₂ with ⟨s₂, _, rfl⟩
      exact hp_nonassoc s₁.1 s₁.2 s₂.1 s₂.2 (fun h => hne (by congr 1))
    · intro h hh
      rcases Finset.mem_image.mp hh with ⟨s, _, rfl⟩
      exact hp_f s.1 s.2
  omega

/-- **Case 2, Part (b)**: At most `2` indices `s` satisfy `(H s, q)` prime and `f₂ ∈ (H s, q)`
when `q` is irreducible, `¬ Associated q (X none)`, and `¬ q ∣ f₂`. -/
private lemma bound_S_q_b {K : Type} [Field K]
    {β d w_q w₂ : ℕ} (hd : 2 ≤ d) (hw₂ : w₂ ≤ d)
    (sz : Fin β → ℕ)
    (wA : Option (Σ s : Fin β, Fin (sz s)) → ℕ)
    (hwA_pos : ∀ v, 1 ≤ wA v ∧ wA v < d)
    (H : Fin β → MvPolynomial (Option (Σ s : Fin β, Fin (sz s))) K)
    (hH_hom : ∀ s, (H s).IsWeightedHomogeneous wA d)
    (hH_nz : ∀ s, ¬ MvPolynomial.X none ∣ H s)
    (hH_vars : ∀ s v, v ∈ (H s).vars → v = none ∨ ∃ j, v = some ⟨s, j⟩)
    (q f₂ : MvPolynomial (Option (Σ s : Fin β, Fin (sz s))) K)
    (hq_hom : q.IsWeightedHomogeneous wA w_q)
    (hq_irred : Irreducible q)
    (hq_not_z : ¬ Associated q (MvPolynomial.X none))
    (hf₂_hom : f₂.IsWeightedHomogeneous wA w₂)
    (hf₂_ndvd : ¬ q ∣ f₂)
    (S_b : Finset (Fin β))
    (hS_b : ∀ s ∈ S_b, f₂ ∈ Ideal.span ({H s, q} : Set _)) :
    S_b.card ≤ 2 := by
  classical
  let ιB := Σ s : Fin β, Fin (sz s)
  let ιA := Option ιB
  -- Step 1: For each `s ∈ S_b`, extract `c_s ≠ 0` and `B_s` with `f₂ = C c_s * H s + B_s * q`.
  have hlin : ∀ s ∈ S_b, ∃ (c : K) (B : MvPolynomial ιA K),
      c ≠ 0 ∧ f₂ = MvPolynomial.C c * H s + B * q := by
    intro s hs
    have hmem := hS_b s hs
    rw [Ideal.mem_span_pair] at hmem
    rcases hmem with ⟨A, B, hAB⟩
    have hcomp := congr_arg (MvPolynomial.weightedHomogeneousComponent wA w₂) hAB
    rw [MvPolynomial.weightedHomogeneousComponent_eq_self hf₂_hom,
      map_add, weightedHomogComp_mul_right (hH_hom s), weightedHomogComp_mul_right hq_hom] at hcomp
    by_cases hlt : w₂ < d
    · exfalso
      rw [if_neg (by omega : ¬ d ≤ w₂), zero_add] at hcomp
      split_ifs at hcomp with hwq
      · exact hf₂_ndvd ⟨MvPolynomial.weightedHomogeneousComponent wA (w₂ - w_q) B, by
          rw [← hcomp, mul_comm]⟩
      · exact hf₂_ndvd ⟨0, by rw [← hcomp, mul_zero]⟩
    · have hw₂_eq : w₂ = d := by omega
      subst hw₂_eq
      rw [if_pos le_rfl, Nat.sub_self] at hcomp
      have hA0 : MvPolynomial.weightedHomogeneousComponent wA 0 A = MvPolynomial.C (A.coeff 0) := by
        apply MvPolynomial.ext
        intro e
        rw [MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_C]
        split_ifs with hwe he0 he0'
        · subst he0; rfl
        · exfalso
          obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr (Ne.symm he0)
          have hpos : 1 ≤ e v * wA v := Nat.mul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)) (hwA_pos v).1
          have hle : e v * wA v ≤ Finsupp.weight wA e := by
            rw [Finsupp.weight_apply, Finsupp.sum]
            exact Finset.single_le_sum (f := fun i => e i • wA i) (fun _ _ => Nat.zero_le _) hv
          omega
        · exfalso; apply hwe; rw [← he0', map_zero]
        · rfl
      rw [hA0] at hcomp
      let B' : MvPolynomial ιA K :=
        if w_q ≤ w₂ then MvPolynomial.weightedHomogeneousComponent wA (w₂ - w_q) B else 0
      have hf₂_eq : f₂ = MvPolynomial.C (A.coeff 0) * H s + B' * q := by
        rw [← hcomp]
        dsimp only [B']
        split_ifs <;> simp
      have hc0 : A.coeff 0 ≠ 0 := by
        intro h0
        rw [h0, map_zero, zero_mul, zero_add] at hf₂_eq
        exact hf₂_ndvd ⟨B', by rw [hf₂_eq, mul_comm]⟩
      exact ⟨A.coeff 0, B', hc0, hf₂_eq⟩
  -- Step 2: If `S_b.card ≥ 3`, pick 3 distinct elements and intersect variable supports.
  by_contra hgt
  have h3 : 3 ≤ S_b.card := by omega
  obtain ⟨s₁, hs₁, s₂, hs₂, s₃, hs₃, h12, h13, h23⟩ :
      ∃ s₁ ∈ S_b, ∃ s₂ ∈ S_b, ∃ s₃ ∈ S_b, s₁ ≠ s₂ ∧ s₁ ≠ s₃ ∧ s₂ ≠ s₃ := by
    obtain ⟨s₁, hs₁⟩ := Finset.card_pos.mp (by omega : 0 < S_b.card)
    have hcard1 : 2 ≤ (S_b.erase s₁).card := by rw [Finset.card_erase_of_mem hs₁]; omega
    obtain ⟨s₂, hs₂'⟩ := Finset.card_pos.mp (by omega : 0 < (S_b.erase s₁).card)
    have hcard2 : 1 ≤ ((S_b.erase s₁).erase s₂).card := by rw [Finset.card_erase_of_mem hs₂']; omega
    obtain ⟨s₃, hs₃'⟩ := Finset.card_pos.mp (by omega : 0 < ((S_b.erase s₁).erase s₂).card)
    rw [Finset.mem_erase] at hs₂' hs₃'
    rw [Finset.mem_erase] at hs₃'
    exact ⟨s₁, hs₁, s₂, hs₂'.2, s₃, hs₃'.2.2, hs₂'.1.symm, hs₃'.2.1.symm, hs₃'.1.symm⟩
  obtain ⟨c₁, B₁, hc₁, hEq₁⟩ := hlin s₁ hs₁
  obtain ⟨c₂, B₂, hc₂, hEq₂⟩ := hlin s₂ hs₂
  obtain ⟨c₃, B₃, hc₃, hEq₃⟩ := hlin s₃ hs₃
  have hpair : ∀ {a b : Fin β} {ca cb : K} {Ba Bb : MvPolynomial ιA K},
      a ≠ b → ca ≠ 0 → cb ≠ 0 →
      f₂ = MvPolynomial.C ca * H a + Ba * q → f₂ = MvPolynomial.C cb * H b + Bb * q →
      ∀ v ∈ q.vars, v = none ∨ (∃ j, v = some ⟨a, j⟩) ∨ (∃ j, v = some ⟨b, j⟩) := by
    intro a b ca cb Ba Bb hab hca hcb hEa hEb v hv
    have hdvd_diff : q ∣ MvPolynomial.C ca * H a - MvPolynomial.C cb * H b := by
      refine ⟨Bb - Ba, ?_⟩
      have hsub : (MvPolynomial.C ca * H a + Ba * q) - (MvPolynomial.C cb * H b + Bb * q) = 0 := by
        rw [← hEa, ← hEb, sub_self]
      linear_combination hsub
    have hdiff_ne : MvPolynomial.C ca * H a - MvPolynomial.C cb * H b ≠ 0 := by
      intro h0
      have heq : MvPolynomial.C ca * H a = MvPolynomial.C cb * H b := sub_eq_zero.mp h0
      have hHa_dvd_Hb : H a ∣ H b := ⟨MvPolynomial.C (cb⁻¹ * ca), by
        have h1 : MvPolynomial.C cb⁻¹ * (MvPolynomial.C ca * H a) = H b := by
          rw [heq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hcb, map_one, one_mul]
        rw [← h1, map_mul]; ring⟩
      have hHb_ne : H b ≠ 0 := by
        intro hb0; apply hH_nz b; rw [hb0]; exact dvd_zero _
      have hHa_sub : (H a).vars ⊆ (H b).vars := vars_subset_of_dvd hHb_ne hHa_dvd_Hb
      have hHa_none : ∀ u ∈ (H a).vars, u = none := by
        intro u hu
        rcases hH_vars a u hu with rfl | ⟨j, rfl⟩
        · rfl
        · rcases hH_vars b (some ⟨a, j⟩) (hHa_sub hu) with hno | ⟨j', hj'⟩
          · exact absurd hno (Option.some_ne_none _)
          · exfalso
            have := Option.some_injective _ hj'
            exact hab (congr_arg Sigma.fst this)
      apply hH_nz a
      rw [← evalZ0_eq_zero_iff_X_none_dvd]
      apply MvPolynomial.ext
      intro e
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      conv_lhs => rw [(H a).as_sum, map_sum]
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun e' he' => ?_
      rw [evalZ0_monomial]
      split_ifs with he'0
      · exfalso
        have hwe' : Finsupp.weight wA e' = d := hH_hom a (MvPolynomial.mem_support_iff.mp he')
        have hzero : Finsupp.weight wA e' = 0 := by
          rw [Finsupp.weight_apply, Finsupp.sum]
          refine Finset.sum_eq_zero fun u hu => ?_
          have hu_vars : u ∈ (H a).vars := mem_vars_of_mem_support he' (Finsupp.mem_support_iff.mp hu)
          rw [hHa_none u hu_vars, he'0, zero_smul]
        omega
      · simp
    have hv_diff : v ∈ (MvPolynomial.C ca * H a - MvPolynomial.C cb * H b).vars :=
      vars_subset_of_dvd hdiff_ne hdvd_diff hv
    have hv_union : v ∈ (MvPolynomial.C ca * H a).vars ∪ (MvPolynomial.C cb * H b).vars := by
      rw [sub_eq_add_neg] at hv_diff
      have h1 := MvPolynomial.vars_add_subset (MvPolynomial.C ca * H a) (-(MvPolynomial.C cb * H b)) hv_diff
      rwa [MvPolynomial.vars_neg] at h1
    rcases Finset.mem_union.mp hv_union with hva | hvb
    · have hv_a : v ∈ (H a).vars := by
        have h1 := MvPolynomial.vars_mul (MvPolynomial.C ca) (H a) hva
        rcases Finset.mem_union.mp h1 with hc | hh
        · simp [MvPolynomial.vars_C] at hc
        · exact hh
      rcases hH_vars a v hv_a with rfl | ⟨j, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨j, rfl⟩)
    · have hv_b : v ∈ (H b).vars := by
        have h1 := MvPolynomial.vars_mul (MvPolynomial.C cb) (H b) hvb
        rcases Finset.mem_union.mp h1 with hc | hh
        · simp [MvPolynomial.vars_C] at hc
        · exact hh
      rcases hH_vars b v hv_b with rfl | ⟨j, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨j, rfl⟩)
  have hq_none : ∀ v ∈ q.vars, v = none := by
    intro v hv
    rcases hpair h12 hc₁ hc₂ hEq₁ hEq₂ v hv with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rfl
    · rcases hpair h23 hc₂ hc₃ hEq₂ hEq₃ (some ⟨s₁, j⟩) hv with hno | ⟨j', hj'⟩ | ⟨j', hj'⟩
      · exact absurd hno (Option.some_ne_none _)
      · exact absurd (congr_arg Sigma.fst (Option.some_injective _ hj')) h12
      · exact absurd (congr_arg Sigma.fst (Option.some_injective _ hj')) h13
    · rcases hpair h13 hc₁ hc₃ hEq₁ hEq₃ (some ⟨s₂, j⟩) hv with hno | ⟨j', hj'⟩ | ⟨j', hj'⟩
      · exact absurd hno (Option.some_ne_none _)
      · exact absurd (congr_arg Sigma.fst (Option.some_injective _ hj')) h12.symm
      · exact absurd (congr_arg Sigma.fst (Option.some_injective _ hj')) h23
  -- Since `q.vars ⊆ {none}` and `q` is irreducible of positive weight, `X none ∣ q`, so `Associated q (X none)`.
  have hwq_pos : 1 ≤ w_q :=
    weight_pos_of_not_isUnit (fun v => (hwA_pos v).1) hq_hom hq_irred.ne_zero hq_irred.not_isUnit
  have hX_dvd_q : MvPolynomial.X none ∣ q := by
    rw [← evalZ0_eq_zero_iff_X_none_dvd]
    apply MvPolynomial.ext
    intro e
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    conv_lhs => rw [q.as_sum, map_sum]
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun e' he' => ?_
    rw [evalZ0_monomial]
    split_ifs with he'0
    · exfalso
      have hwe' : Finsupp.weight wA e' = w_q := hq_hom (MvPolynomial.mem_support_iff.mp he')
      have hzero : Finsupp.weight wA e' = 0 := by
        rw [Finsupp.weight_apply, Finsupp.sum]
        refine Finset.sum_eq_zero fun u hu => ?_
        have hu_vars : u ∈ q.vars := mem_vars_of_mem_support he' (Finsupp.mem_support_iff.mp hu)
        rw [hq_none u hu_vars, he'0, zero_smul]
      omega
    · simp
  rcases hX_dvd_q with ⟨u, hu⟩
  rcases hq_irred.isUnit_or_isUnit hu with hXu | huu
  · exact MvPolynomial.prime_X.not_isUnit hXu
  · exact hq_not_z ⟨huu.unit⁻¹, by rw [hu, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩

/-- **Case 2, Part (a), Subcase A**: If `∃ v₀ ∈ q.vars, wA v₀ = w_q`, then at most `1` index `s`
has `(H s, q)` non-prime. -/
private lemma bound_S_q_a_subA {K : Type} [Field K]
    {β d w_q : ℕ}
    (sz : Fin β → ℕ)
    (wA : Option (Σ s : Fin β, Fin (sz s)) → ℕ)
    (hwA_z : wA none = 1) (hwA_pos : ∀ v, 1 ≤ wA v ∧ wA v < d)
    (H : Fin β → MvPolynomial (Option (Σ s : Fin β, Fin (sz s))) K)
    (hH_irred : ∀ s, Irreducible (H s))
    (hH_vars : ∀ s v, v ∈ (H s).vars → v = none ∨ ∃ j, v = some ⟨s, j⟩)
    (q : MvPolynomial (Option (Σ s : Fin β, Fin (sz s))) K)
    (hq_hom : q.IsWeightedHomogeneous wA w_q)
    (hq_irred : Irreducible q)
    (hq_not_z : ¬ Associated q (MvPolynomial.X none))
    (hv₀ : ∃ v₀ ∈ q.vars, wA v₀ = w_q)
    (S_a : Finset (Fin β))
    (hS_a : ∀ s ∈ S_a, ¬ (Ideal.span ({H s, q} : Set _)).IsPrime) :
    S_a.card ≤ 9 := by
  classical
  let ιB := Σ s : Fin β, Fin (sz s)
  let ιA := Option ιB
  -- Find a block variable `some ⟨s₀, j₀⟩ ∈ q.vars` with `wA (some ⟨s₀, j₀⟩) = w_q`.
  have hex_block : ∃ (s₀ : Fin β) (j₀ : Fin (sz s₀)),
      some ⟨s₀, j₀⟩ ∈ q.vars ∧ wA (some ⟨s₀, j₀⟩) = w_q := by
    rcases hv₀ with ⟨v₀, hv₀_mem, hv₀_w⟩
    cases v₀ with
    | some p => exact ⟨p.1, p.2, hv₀_mem, hv₀_w⟩
    | none =>
      have hwq1 : w_q = 1 := by omega
      have hnot_sub : ¬ ∀ v ∈ q.vars, v = none := by
        intro hall
        have hX_dvd_q : MvPolynomial.X none ∣ q := by
          rw [← evalZ0_eq_zero_iff_X_none_dvd]
          apply MvPolynomial.ext
          intro e
          simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
          conv_lhs => rw [q.as_sum, map_sum]
          rw [MvPolynomial.coeff_sum]
          refine Finset.sum_eq_zero fun e' he' => ?_
          rw [evalZ0_monomial]
          split_ifs with he'0
          · exfalso
            have hwe' : Finsupp.weight wA e' = 1 := hwq1 ▸ hq_hom (MvPolynomial.mem_support_iff.mp he')
            have hzero : Finsupp.weight wA e' = 0 := by
              rw [Finsupp.weight_apply, Finsupp.sum]
              refine Finset.sum_eq_zero fun u hu => ?_
              rw [hall u (mem_vars_of_mem_support he' (Finsupp.mem_support_iff.mp hu)), he'0, zero_smul]
            omega
          · simp
        rcases hX_dvd_q with ⟨u, hu⟩
        rcases hq_irred.isUnit_or_isUnit hu with hXu | huu
        · exact MvPolynomial.prime_X.not_isUnit hXu
        · exact hq_not_z ⟨huu.unit⁻¹, by rw [hu, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
      push Not at hnot_sub
      rcases hnot_sub with ⟨v, hv_mem, hv_ne⟩
      cases v with
      | none => exact absurd rfl hv_ne
      | some p =>
        refine ⟨p.1, p.2, hv_mem, ?_⟩
        -- Since `some p ∈ q.vars` and `q` has weight `1`, `wA (some p) = 1`.
        have hmem_supp : ∃ e ∈ q.support, e (some p) ≠ 0 := by
          rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.degrees_def] at hv_mem
          suffices ∀ (S : Finset (ιA →₀ ℕ)), some p ∈ S.sup Finsupp.toMultiset →
              ∃ e ∈ S, e (some p) ≠ 0 from this _ hv_mem
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | @insert a s has ih =>
            rw [Finset.sup_insert]
            intro hm
            rcases Multiset.mem_union.mp hm with ha | hs
            · exact ⟨a, Finset.mem_insert_self a s, by
                have := Multiset.count_pos.mpr ha
                rw [Finsupp.count_toMultiset] at this; omega⟩
            · rcases ih hs with ⟨e, he, hep⟩
              exact ⟨e, Finset.mem_insert_of_mem he, hep⟩
        rcases hmem_supp with ⟨e, he, hep⟩
        have hwe : Finsupp.weight wA e = 1 := hwq1 ▸ hq_hom (MvPolynomial.mem_support_iff.mp he)
        have hle : e (some p) * wA (some p) ≤ Finsupp.weight wA e := by
          rw [Finsupp.weight_apply, Finsupp.sum]
          exact Finset.single_le_sum (f := fun i => e i • wA i) (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr hep)
        have hpos1 : 1 ≤ e (some p) := Nat.one_le_iff_ne_zero.mpr hep
        have hpos2 : 1 ≤ wA (some p) := (hwA_pos (some p)).1
        nlinarith
  obtain ⟨s₀, j₀, hx₀_mem, hx₀_w⟩ := hex_block
  let x₀ : ιA := some ⟨s₀, j₀⟩
  let c₀ : K := q.coeff (Finsupp.single x₀ 1)
  let q_rest : MvPolynomial ιA K := q - MvPolynomial.C c₀ * MvPolynomial.X x₀
  have hsingle_only : ∀ e ∈ q.support, e x₀ ≠ 0 → e = Finsupp.single x₀ 1 := by
    intro e he hex
    have hwe : Finsupp.weight wA e = w_q := hq_hom (MvPolynomial.mem_support_iff.mp he)
    have hpos_wq : 1 ≤ w_q := by rw [← hx₀_w]; exact (hwA_pos x₀).1
    have hle : e x₀ * wA x₀ ≤ Finsupp.weight wA e := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      exact Finset.single_le_sum (f := fun i => e i • wA i) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hex)
    have hex_pos : 1 ≤ e x₀ := Nat.one_le_iff_ne_zero.mpr hex
    have hex1 : e x₀ = 1 := by nlinarith
    ext v
    by_cases hv : v = x₀
    · rw [hv, hex1, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne hv]
      by_contra hv0
      have hpair_le : e x₀ * wA x₀ + e v * wA v ≤ Finsupp.weight wA e := by
        rw [Finsupp.weight_apply, Finsupp.sum]
        have hsub : ({x₀, v} : Finset ιA) ⊆ e.support := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact Finsupp.mem_support_iff.mpr hex
          · exact Finsupp.mem_support_iff.mpr hv0
        have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => e i * wA i) hsub
          (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair (Ne.symm hv)] at hsum_le
        simpa [smul_eq_mul] using hsum_le
      have hv_pos : 1 ≤ e v * wA v := Nat.mul_pos (Nat.pos_of_ne_zero hv0) (hwA_pos v).1
      rw [hex1, one_mul, hx₀_w] at hpair_le
      omega
  have hc₀_ne : c₀ ≠ 0 := by
    have hmem_supp : ∃ e ∈ q.support, e x₀ ≠ 0 := by
      rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.degrees_def] at hx₀_mem
      suffices ∀ (S : Finset (ιA →₀ ℕ)), x₀ ∈ S.sup Finsupp.toMultiset →
          ∃ e ∈ S, e x₀ ≠ 0 from this _ hx₀_mem
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.sup_insert]
        intro hm
        rcases Multiset.mem_union.mp hm with ha | hs
        · exact ⟨a, Finset.mem_insert_self a s, by
            have := Multiset.count_pos.mpr ha
            rw [Finsupp.count_toMultiset] at this; omega⟩
        · rcases ih hs with ⟨e, he, hex⟩
          exact ⟨e, Finset.mem_insert_of_mem he, hex⟩
    rcases hmem_supp with ⟨e, he, hex⟩
    rw [hsingle_only e he hex] at he
    exact MvPolynomial.mem_support_iff.mp he
  have hq_rest_x₀ : x₀ ∉ q_rest.vars := by
    intro hmem
    have hmem_supp : ∃ e ∈ q_rest.support, e x₀ ≠ 0 := by
      rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.degrees_def] at hmem
      suffices ∀ (S : Finset (ιA →₀ ℕ)), x₀ ∈ S.sup Finsupp.toMultiset →
          ∃ e ∈ S, e x₀ ≠ 0 from this _ hmem
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.sup_insert]
        intro hm
        rcases Multiset.mem_union.mp hm with ha | hs
        · exact ⟨a, Finset.mem_insert_self a s, by
            have := Multiset.count_pos.mpr ha
            rw [Finsupp.count_toMultiset] at this; omega⟩
        · rcases ih hs with ⟨e, he, hex⟩
          exact ⟨e, Finset.mem_insert_of_mem he, hex⟩
    rcases hmem_supp with ⟨e, he, hex⟩
    rw [MvPolynomial.mem_support_iff] at he
    apply he
    by_cases heq : e = Finsupp.single x₀ 1
    · subst heq
      simp [q_rest, c₀, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X']
    · have hqe0 : q.coeff e = 0 := by
        by_contra hne
        exact heq (hsingle_only e (MvPolynomial.mem_support_iff.mpr hne) hex)
      simp [q_rest, hqe0, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X', Ne.symm heq]
  have hS_a_sub : S_a ⊆ {s₀} := by
    intro s hs
    rw [Finset.mem_singleton]
    by_contra hne
    have hh_x₀ : x₀ ∉ (H s).vars := by
      intro hm
      rcases hH_vars s x₀ hm with hno | ⟨j, hj⟩
      · exact absurd hno (Option.some_ne_none _)
      · exact hne (congr_arg Sigma.fst (Option.some_injective _ hj)).symm
    exact hS_a s hs (linear_elim_isPrime (hH_irred s) hh_x₀ hc₀_ne hq_rest_x₀ (by simp [q_rest]))
  have hle : S_a.card ≤ ({s₀} : Finset (Fin β)).card := Finset.card_le_card hS_a_sub
  simp at hle
  omega

/-- `degLex` comparison respects total degree of exponent vectors. -/
private lemma degLex_sum_le_of_le {r : ℕ} {α β : Fin r →₀ ℕ}
    (h : MonomialOrder.degLex.toSyn α ≤ MonomialOrder.degLex.toSyn β) :
    α.sum (fun _ k => k) ≤ β.sum (fun _ k => k) := by
  rcases h.lt_or_eq with hlt | heq
  · rw [MonomialOrder.degLex_lt_iff] at hlt
    change Prod.Lex (· < ·) (· < ·)
      (α.sum (fun _ k => k), toLex α) (β.sum (fun _ k => k), toLex β) at hlt
    rw [Prod.lex_iff] at hlt
    rcases hlt with h1 | ⟨h1, _⟩
    · exact le_of_lt h1
    · exact le_of_eq h1
  · rw [MonomialOrder.degLex.toSyn.injective heq]

/-- `MvPolynomial.map` along an injective ring hom preserves `totalDegree`. -/
private lemma totalDegree_map_eq_of_inj {A B : Type*} [CommSemiring A] [CommSemiring B] {σ : Type*}
    {f : A →+* B} (hf : Function.Injective f) (p : MvPolynomial σ A) :
    (MvPolynomial.map f p).totalDegree = p.totalDegree := by
  classical
  have hsupp : (MvPolynomial.map f p).support = p.support := by
    ext e
    simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    exact ⟨fun h h0 => h (by rw [h0, map_zero]), fun h h0 => h (hf (by rw [h0, map_zero]))⟩
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree, hsupp]

/-- `MvPolynomial.rename` along an injective map preserves `totalDegree`. -/
private lemma totalDegree_rename_eq_of_inj {R : Type*} [CommSemiring R] {σ τ : Type*}
    {f : σ → τ} (hf : Function.Injective f) (p : MvPolynomial σ R) :
    (MvPolynomial.rename f p).totalDegree = p.totalDegree := by
  classical
  apply le_antisymm (MvPolynomial.totalDegree_rename_le f p)
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro e he
  have hmem : e.mapDomain f ∈ (MvPolynomial.rename f p).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_rename_mapDomain f hf]
    exact MvPolynomial.mem_support_iff.mp he
  have hsum : (e.mapDomain f).sum (fun _ k => k) = e.sum (fun _ k => k) :=
    Finsupp.sum_mapDomain_index (by simp) (by intros; ring)
  rw [← hsum]
  exact Finset.le_sup (f := fun s : τ →₀ ℕ => s.sum fun _ k => k) hmem

/-- `MvPolynomial.rename` along an injective map commutes with `vars`. -/
private lemma vars_rename_eq_of_inj {R : Type*} [CommSemiring R] {σ τ : Type*}
    [DecidableEq σ] [DecidableEq τ] {f : σ → τ} (hf : Function.Injective f)
    (p : MvPolynomial σ R) :
    (MvPolynomial.rename f p).vars = p.vars.image f := by
  classical
  apply Finset.Subset.antisymm (MvPolynomial.vars_rename f p)
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
  have hmem_supp : ∃ e ∈ p.support, e x ≠ 0 := by
    rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.degrees_def] at hx
    suffices ∀ (S : Finset (σ →₀ ℕ)), x ∈ S.sup Finsupp.toMultiset → ∃ e ∈ S, e x ≠ 0 from this _ hx
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.sup_insert]
      intro hm
      rcases Multiset.mem_union.mp hm with ha | ht
      · exact ⟨a, Finset.mem_insert_self a t, by
          have := Multiset.count_pos.mpr ha; rw [Finsupp.count_toMultiset] at this; omega⟩
      · rcases ih ht with ⟨e, he, hex⟩; exact ⟨e, Finset.mem_insert_of_mem he, hex⟩
  rcases hmem_supp with ⟨e, he, hex⟩
  have he_ren : e.mapDomain f ∈ (MvPolynomial.rename f p).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_rename_mapDomain f hf]
    exact MvPolynomial.mem_support_iff.mp he
  exact mem_vars_of_mem_support he_ren (by rw [mapDomain_apply_inj hf]; exact hex)

/-- `toFieldPoly f P` factors through `sumAlgEquiv` and `MvPolynomial.map f`. -/
private lemma toFieldPoly_eq_map_sumEquiv {K F : Type} [Field K] [Field F] {n m : ℕ}
    (f : MvPolynomial (Fin n) K →+* F) (P : MvPolynomial (Fin n ⊕ Fin m) K) :
    toFieldPoly f P =
      MvPolynomial.map f
        ((MvPolynomial.sumAlgEquiv K (Fin m) (Fin n)) (MvPolynomial.rename (Equiv.sumComm _ _) P)) := by
  have h : toFieldPoly f =
      (MvPolynomial.map f).comp
        (((MvPolynomial.sumAlgEquiv K (Fin m) (Fin n)).toRingHom).comp
          (MvPolynomial.rename (Equiv.sumComm (Fin n) (Fin m))).toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [toFieldPoly]
    · intro x; rcases x with i | j <;> simp [toFieldPoly]
  exact RingHom.congr_fun h P

/-- Non-irreducibility over `L` implies non-absolute-irreducibility over `L`. -/
private lemma not_isAbsIrreducible_of_not_irreducible {L : Type} [Field L] {m : ℕ}
    {P : MvPolynomial (Fin m) L} (h : ¬ Irreducible P) : ¬ IsAbsIrreducible P := by
  intro habs
  apply h
  let ι : L →+* AlgebraicClosure L := algebraMap L (AlgebraicClosure L)
  have hinj : Function.Injective ι := ι.injective
  have hunit_of_map : ∀ a : MvPolynomial (Fin m) L, IsUnit (MvPolynomial.map ι a) → IsUnit a := by
    intro a ha
    rcases mvPoly_isUnit_iff_eq_C.mp ha with ⟨c, hc0, hca⟩
    have ha0 : a ≠ 0 := by
      intro h0; rw [h0, map_zero] at hca; exact hc0 (MvPolynomial.C_eq_zero.mp hca.symm)
    have hdeg0 : a.totalDegree = 0 := by
      have h1 : (MvPolynomial.map ι a).totalDegree = 0 := by rw [hca, MvPolynomial.totalDegree_C]
      rwa [totalDegree_map_eq_of_inj hinj] at h1
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg0
    exact mvPoly_isUnit_iff_eq_C.mpr ⟨a.coeff 0, by intro h0; apply ha0; rw [hdeg0, h0, map_zero], hdeg0⟩
  refine ⟨fun hu => habs.not_isUnit (hu.map (MvPolynomial.map ι)), fun a b hab => ?_⟩
  rcases habs.isUnit_or_isUnit (by rw [hab, map_mul]) with ha | hb
  · exact Or.inl (hunit_of_map a ha)
  · exact Or.inr (hunit_of_map b hb)

/-- Any polynomial of total degree `1` over a field `L` is irreducible. -/
private lemma irreducible_of_totalDegree_eq_one {L : Type} [Field L] {σ : Type*}
    {p : MvPolynomial σ L} (hp : p.totalDegree = 1) : Irreducible p := by
  have hp0 : p ≠ 0 := by intro h0; rw [h0, MvPolynomial.totalDegree_zero] at hp; omega
  refine ⟨?_, ?_⟩
  · intro hu
    rcases mvPoly_isUnit_iff_eq_C.mp hu with ⟨c, _, rfl⟩
    rw [MvPolynomial.totalDegree_C] at hp; omega
  · intro a b hab
    have ha0 : a ≠ 0 := by intro h0; rw [h0, zero_mul] at hab; exact hp0 hab
    have hb0 : b ≠ 0 := by intro h0; rw [h0, mul_zero] at hab; exact hp0 hab
    have hdeg : a.totalDegree + b.totalDegree = 1 := by
      rw [← MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0, ← hab, hp]
    rcases (by omega : a.totalDegree = 0 ∨ b.totalDegree = 0) with ha | hb
    · left
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at ha
      exact mvPoly_isUnit_iff_eq_C.mpr ⟨a.coeff 0, by intro h0; apply ha0; rw [ha, h0, map_zero], ha⟩
    · right
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hb
      exact mvPoly_isUnit_iff_eq_C.mpr ⟨b.coeff 0, by intro h0; apply hb0; rw [hb, h0, map_zero], hb⟩

/-- Degree sum bound for `sumAlgEquiv` coefficients: if `F_u.coeff α ≠ 0`, then
`(F_u.coeff α).totalDegree + α.sum (fun _ k => k) ≤ F.totalDegree`. -/
private lemma totalDegree_coeff_sumAlgEquiv_add_le {K : Type} [Field K] {n m : ℕ}
    (F : MvPolynomial (Fin n ⊕ Fin m) K) (α : Fin m →₀ ℕ) :
    let F_u := (MvPolynomial.sumAlgEquiv K (Fin m) (Fin n)) (MvPolynomial.rename (Equiv.sumComm _ _) F)
    F_u.coeff α ≠ 0 → (F_u.coeff α).totalDegree + α.sum (fun _ k => k) ≤ F.totalDegree := by
  classical
  dsimp only
  set F_u := (MvPolynomial.sumAlgEquiv K (Fin m) (Fin n)) (MvPolynomial.rename (Equiv.sumComm _ _) F)
  intro hne
  obtain ⟨e₀, he₀⟩ := MvPolynomial.support_nonempty.mpr hne
  have hsup : (F_u.coeff α).totalDegree ≤ F.totalDegree - α.sum (fun _ k => k) := by
    rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro e he
    have heF : e.mapDomain Sum.inl + α.mapDomain Sum.inr ∈ F.support := by
      rw [MvPolynomial.mem_support_iff, ← coeff_sumAlgEquiv_rename_sumComm]
      exact MvPolynomial.mem_support_iff.mp he
    have hsum : (e.mapDomain (Sum.inl : Fin n → Fin n ⊕ Fin m) +
        α.mapDomain (Sum.inr : Fin m → Fin n ⊕ Fin m)).sum (fun _ k => k) =
        e.sum (fun _ k => k) + α.sum (fun _ k => k) := by
      rw [Finsupp.sum_add_index' (by simp) (by intros; ring),
        Finsupp.sum_mapDomain_index (by simp) (by intros; ring),
        Finsupp.sum_mapDomain_index (by simp) (by intros; ring)]
    have hle : (e.mapDomain (Sum.inl : Fin n → Fin n ⊕ Fin m) +
        α.mapDomain (Sum.inr : Fin m → Fin n ⊕ Fin m)).sum (fun _ k => k) ≤ F.totalDegree :=
      Finset.le_sup (f := fun s : Fin n ⊕ Fin m →₀ ℕ => s.sum fun _ k => k) heF
    rw [hsum] at hle
    omega
  have he₀F : e₀.mapDomain Sum.inl + α.mapDomain Sum.inr ∈ F.support := by
    rw [MvPolynomial.mem_support_iff, ← coeff_sumAlgEquiv_rename_sumComm]
    exact MvPolynomial.mem_support_iff.mp he₀
  have hsum0 : (e₀.mapDomain (Sum.inl : Fin n → Fin n ⊕ Fin m) +
      α.mapDomain (Sum.inr : Fin m → Fin n ⊕ Fin m)).sum (fun _ k => k) =
      e₀.sum (fun _ k => k) + α.sum (fun _ k => k) := by
    rw [Finsupp.sum_add_index' (by simp) (by intros; ring),
      Finsupp.sum_mapDomain_index (by simp) (by intros; ring),
      Finsupp.sum_mapDomain_index (by simp) (by intros; ring)]
  have hle0 : (e₀.mapDomain (Sum.inl : Fin n → Fin n ⊕ Fin m) +
      α.mapDomain (Sum.inr : Fin m → Fin n ⊕ Fin m)).sum (fun _ k => k) ≤ F.totalDegree :=
    Finset.le_sup (f := fun s : Fin n ⊕ Fin m →₀ ℕ => s.sum fun _ k => k) he₀F
  rw [hsum0] at hle0
  omega

/-- **Degree-2 `v`-degree bound (`vdeg = 2`)**: If `F ∈ K[Fin n_out ⊕ Fin n_in]` has total degree `2`,
`v`-degree `2`, and is absolutely irreducible over `K(u)`, then any finite set `H_set` of pairwise
non-associate irreducibles `h ∈ K[Fin n_out]` of degree `≥ 2` with `(rename Sum.inl h, F)` non-prime
has cardinality `≤ 4`. -/
private lemma bound_H_set_vdeg2 {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {n_out n_in : ℕ}
    (F : MvPolynomial (Fin n_out ⊕ Fin n_in) K)
    (hF_deg : F.totalDegree = 2)
    (hvdeg2 : (toFieldPoly (F := FractionRing (MvPolynomial (Fin n_out) K))
      (algebraMap (MvPolynomial (Fin n_out) K) _) F).totalDegree = 2)
    (hF_abs : IsAbsIrredOverFrac F)
    (H_set : Finset (MvPolynomial (Fin n_out) K))
    (hH_irred : ∀ h ∈ H_set, Irreducible h ∧ 2 ≤ h.totalDegree)
    (hH_nonassoc : ∀ h₁ ∈ H_set, ∀ h₂ ∈ H_set, h₁ ≠ h₂ → ¬ Associated h₁ h₂)
    (hH_np : ∀ h ∈ H_set, ¬ (Ideal.span ({MvPolynomial.rename Sum.inl h, F} : Set _)).IsPrime) :
    H_set.card ≤ 4 := by
  classical
  set F_u : MvPolynomial (Fin n_in) (MvPolynomial (Fin n_out) K) :=
    (MvPolynomial.sumAlgEquiv K (Fin n_in) (Fin n_out)) (MvPolynomial.rename (Equiv.sumComm _ _) F)
  let K_frac := FractionRing (MvPolynomial (Fin n_out) K)
  set F_frac : MvPolynomial (Fin n_in) K_frac :=
    toFieldPoly (F := K_frac) (algebraMap (MvPolynomial (Fin n_out) K) K_frac) F
  have hF_frac_eq : F_frac = MvPolynomial.map (algebraMap (MvPolynomial (Fin n_out) K) K_frac) F_u :=
    toFieldPoly_eq_map_sumEquiv _ F
  have hF_u0 : F_u ≠ 0 := by
    intro h0
    have h1 : F_frac = 0 := by rw [hF_frac_eq, h0, map_zero]
    rw [h1, MvPolynomial.totalDegree_zero] at hvdeg2
    omega
  have hlc_ne : MonomialOrder.degLex.leadingCoeff F_u ≠ 0 :=
    MonomialOrder.degLex.leadingCoeff_ne_zero_iff.mpr hF_u0
  have hlc_unit : IsUnit (MonomialOrder.degLex.leadingCoeff F_u) := by
    have hdeg_le : (MonomialOrder.degLex.leadingCoeff F_u).totalDegree +
        (MonomialOrder.degLex.degree F_u).sum (fun _ k => k) ≤ F.totalDegree :=
      totalDegree_coeff_sumAlgEquiv_add_le F (MonomialOrder.degLex.degree F_u) hlc_ne
    have hge2 : 2 ≤ (MonomialOrder.degLex.degree F_u).sum (fun _ k => k) := by
      have hne_supp : F_frac.support.Nonempty := by
        rw [MvPolynomial.support_nonempty]
        intro h0; rw [h0, MvPolynomial.totalDegree_zero] at hvdeg2; omega
      obtain ⟨α, hα, hmax⟩ := Finset.exists_mem_eq_sup F_frac.support hne_supp
        (fun s : Fin n_in →₀ ℕ => s.sum fun _ k => k)
      have hα_deg : α.sum (fun _ k => k) = 2 := hmax.symm.trans hvdeg2
      have hα_u : α ∈ F_u.support := by
        rw [hF_frac_eq, MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hα
        exact MvPolynomial.mem_support_iff.mpr fun h0 => hα (by rw [h0, map_zero])
      have hsum_le := degLex_sum_le_of_le (MonomialOrder.degLex.le_degree hα_u)
      omega
    have hlc_deg0 : (MonomialOrder.degLex.leadingCoeff F_u).totalDegree = 0 := by omega
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hlc_deg0
    exact mvPoly_isUnit_iff_eq_C.mpr ⟨(MonomialOrder.degLex.leadingCoeff F_u).coeff 0,
      by intro h0; apply hlc_ne; rw [hlc_deg0, h0, map_zero], hlc_deg0⟩
  have hbound : H_set.card ≤ 2 * 2 := by
    refine quad_specialization_bound (hd := le_rfl) F (by omega) hvdeg2 hF_abs H_set
      hH_irred hH_nonassoc ?_
    intro h hh
    dsimp only
    let R_h := MvPolynomial (Fin n_out) K ⧸ Ideal.span ({h} : Set _)
    have hP : (Ideal.span ({h} : Set _)).IsPrime :=
      (Ideal.span_singleton_prime (hH_irred h hh).1.ne_zero).mpr (hH_irred h hh).1.prime
    haveI : IsDomain R_h := Ideal.Quotient.isDomain _
    right
    apply not_isAbsIrreducible_of_not_irreducible
    intro hirr_s
    let mk_h := Ideal.Quotient.mk (Ideal.span ({h} : Set _))
    have hnp_Rs : ¬ (Ideal.span ({MvPolynomial.map mk_h F_u} : Set _)).IsPrime :=
      mt (isPrime_span_pair_splitQuotMap h F).mpr (hH_np h hh)
    have hlc_u_unit : IsUnit (mk_h (MonomialOrder.degLex.leadingCoeff F_u)) := hlc_unit.map mk_h
    have hlc_u_ne : mk_h (MonomialOrder.degLex.leadingCoeff F_u) ≠ 0 := hlc_u_unit.ne_zero
    have hmap_ne : MvPolynomial.map mk_h F_u ≠ 0 := by
      intro h0
      have := (degLex_map_eq mk_h F_u hlc_u_ne).2
      rw [h0, MonomialOrder.leadingCoeff_zero] at this
      exact hlc_u_ne this.symm
    have hirr_map : Irreducible (MvPolynomial.map (algebraMap R_h (FractionRing R_h))
        (MvPolynomial.map mk_h F_u)) := by
      rw [MvPolynomial.map_map]
      rwa [← toFieldPoly_eq_map_sumEquiv]
    obtain ⟨k, g, hdvd, hndvd⟩ :=
      exists_dvd_C_leadingCoeff_pow_not_dvd hmap_ne hnp_Rs hirr_map
    rw [(degLex_map_eq mk_h F_u hlc_u_ne).2] at hdvd
    have hu_C : IsUnit (MvPolynomial.C (σ := Fin n_in)
        ((mk_h (MonomialOrder.degLex.leadingCoeff F_u)) ^ k)) :=
      (hlc_u_unit.pow k).map MvPolynomial.C
    exact hndvd (dvd_trans hdvd (by
      rcases hu_C with ⟨u, hu⟩
      exact ⟨u⁻¹.1, by rw [← hu, mul_right_comm, Units.mul_inv, one_mul]⟩))
  omega

/-- **Degree-1 `v`-degree bound (`vdeg = 1`)**: If `F ∈ K[Fin n_out ⊕ Fin n_in]` is irreducible of
total degree `2` with `v`-degree `1` and has a `v`-variable, then at most `2` disjoint-block
irreducibles `h_s ∈ K[Fin n_out]` of degree `≥ 2` have `(rename Sum.inl h_s, F)` non-prime. -/
private lemma bound_S_rem_vdeg1 {K : Type} [Field K]
    {β n_out n_in : ℕ}
    (F : MvPolynomial (Fin n_out ⊕ Fin n_in) K)
    (hF_deg : F.totalDegree = 2)
    (hF_irred : Irreducible F)
    (hF_not_out : ∃ j : Fin n_in, Sum.inr j ∈ F.vars)
    (hvdeg1 : (toFieldPoly (F := FractionRing (MvPolynomial (Fin n_out) K))
      (algebraMap (MvPolynomial (Fin n_out) K) _) F).totalDegree = 1)
    (blockOf : Fin n_out → Fin β)
    (S_rem : Finset (Fin β))
    (h_of : (s : Fin β) → s ∈ S_rem → MvPolynomial (Fin n_out) K)
    (hh_irred : ∀ s (hs : s ∈ S_rem), Irreducible (h_of s hs) ∧ 2 ≤ (h_of s hs).totalDegree)
    (hh_vars : ∀ s (hs : s ∈ S_rem), ∀ i ∈ (h_of s hs).vars, blockOf i = s)
    (hh_nonassoc : ∀ s₁ (hs₁ : s₁ ∈ S_rem) s₂ (hs₂ : s₂ ∈ S_rem), s₁ ≠ s₂ →
      ¬ Associated (h_of s₁ hs₁) (h_of s₂ hs₂))
    (hh_np : ∀ s (hs : s ∈ S_rem), ¬ (Ideal.span ({MvPolynomial.rename Sum.inl (h_of s hs), F} : Set _)).IsPrime) :
    S_rem.card ≤ 4 := by
  classical
  have _ := hF_not_out
  set F_u : MvPolynomial (Fin n_in) (MvPolynomial (Fin n_out) K) :=
    (MvPolynomial.sumAlgEquiv K (Fin n_in) (Fin n_out)) (MvPolynomial.rename (Equiv.sumComm _ _) F)
  let K_frac := FractionRing (MvPolynomial (Fin n_out) K)
  let ι_frac : MvPolynomial (Fin n_out) K →+* K_frac :=
    algebraMap (MvPolynomial (Fin n_out) K) K_frac
  set F_frac : MvPolynomial (Fin n_in) K_frac := toFieldPoly (F := K_frac) ι_frac F
  have hF_frac_eq : F_frac = MvPolynomial.map ι_frac F_u := toFieldPoly_eq_map_sumEquiv ι_frac F
  have hι_inj : Function.Injective ι_frac :=
    IsFractionRing.injective (MvPolynomial (Fin n_out) K) K_frac
  have hF_u0 : F_u ≠ 0 := by
    intro h0
    have h1 : F_frac = 0 := by rw [hF_frac_eq, h0, map_zero]
    rw [h1, MvPolynomial.totalDegree_zero] at hvdeg1
    omega
  set α_lc : Fin n_in →₀ ℕ := MonomialOrder.degLex.degree F_u
  set a₀ : MvPolynomial (Fin n_out) K := MonomialOrder.degLex.leadingCoeff F_u
  have ha₀_ne : a₀ ≠ 0 := MonomialOrder.degLex.leadingCoeff_ne_zero_iff.mpr hF_u0
  have hα_lc_sum : α_lc.sum (fun _ k => k) = 1 := by
    have hge1 : 1 ≤ α_lc.sum (fun _ k => k) := by
      have hne_supp : F_frac.support.Nonempty := by
        rw [MvPolynomial.support_nonempty]
        intro h0; rw [h0, MvPolynomial.totalDegree_zero] at hvdeg1; omega
      obtain ⟨α, hα, hmax⟩ := Finset.exists_mem_eq_sup F_frac.support hne_supp
        (fun s : Fin n_in →₀ ℕ => s.sum fun _ k => k)
      have hα_deg : α.sum (fun _ k => k) = 1 := hmax.symm.trans hvdeg1
      have hα_u : α ∈ F_u.support := by
        rw [hF_frac_eq, MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hα
        exact MvPolynomial.mem_support_iff.mpr fun h0 => hα (by rw [h0, map_zero])
      have hsum_le := degLex_sum_le_of_le (MonomialOrder.degLex.le_degree hα_u)
      change α.sum (fun _ k => k) ≤ α_lc.sum (fun _ k => k) at hsum_le
      omega
    have hle1 : α_lc.sum (fun _ k => k) ≤ 1 := by
      have hα_frac : α_lc ∈ F_frac.support := by
        rw [hF_frac_eq, MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
        intro h0
        change ι_frac a₀ = 0 at h0
        exact ha₀_ne (hι_inj (by rw [h0, map_zero]))
      have hle := Finset.le_sup (f := fun s : Fin n_in →₀ ℕ => s.sum fun _ k => k) hα_frac
      exact le_trans hle (le_of_eq hvdeg1)
    omega
  have ha₀_deg_le : a₀.totalDegree ≤ 1 := by
    have h1 := totalDegree_coeff_sumAlgEquiv_add_le F α_lc ha₀_ne
    change a₀.totalDegree + α_lc.sum (fun _ k => k) ≤ F.totalDegree at h1
    omega
  -- Helper: for every `s ∈ S_rem`, `mk_h a₀ ≠ 0` and there is `k, g` with `p ∣ C((mk_h a₀)^k) * g` and `¬ p ∣ g`.
  have hs_bad : ∀ s (hs : s ∈ S_rem),
      let h := h_of s hs
      let mk_h := Ideal.Quotient.mk (Ideal.span ({h} : Set _))
      mk_h a₀ ≠ 0 ∧
      ∃ (k : ℕ) (g : MvPolynomial (Fin n_in) (MvPolynomial (Fin n_out) K ⧸ Ideal.span ({h} : Set _))),
        MvPolynomial.map mk_h F_u ∣ MvPolynomial.C ((mk_h a₀) ^ k) * g ∧
        ¬ MvPolynomial.map mk_h F_u ∣ g := by
    intro s hs
    dsimp only
    let h := h_of s hs
    let R_h := MvPolynomial (Fin n_out) K ⧸ Ideal.span ({h} : Set _)
    let mk_h := Ideal.Quotient.mk (Ideal.span ({h} : Set _))
    have hh_irr : Irreducible h := (hh_irred s hs).1
    have hh_deg2 : 2 ≤ h.totalDegree := (hh_irred s hs).2
    haveI : (Ideal.span ({h} : Set _)).IsPrime :=
      (Ideal.span_singleton_prime hh_irr.ne_zero).mpr hh_irr.prime
    haveI : IsDomain R_h := Ideal.Quotient.isDomain _
    have hmk_a₀_ne : mk_h a₀ ≠ 0 := by
      intro h0
      have hdvd : h ∣ a₀ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
      rcases hdvd with ⟨q, hq⟩
      have hq0 : q ≠ 0 := by intro hq0; rw [hq0, mul_zero] at hq; exact ha₀_ne hq
      have hdeg := MvPolynomial.totalDegree_mul_of_isDomain hh_irr.ne_zero hq0
      rw [← hq] at hdeg
      omega
    refine ⟨hmk_a₀_ne, ?_⟩
    have hnp_Rs : ¬ (Ideal.span ({MvPolynomial.map mk_h F_u} : Set _)).IsPrime :=
      mt (isPrime_span_pair_splitQuotMap h F).mpr (hh_np s hs)
    have hdeg_map := degLex_map_eq mk_h F_u hmk_a₀_ne
    have hmap_ne : MvPolynomial.map mk_h F_u ≠ 0 := by
      intro h0
      have h1 := hdeg_map.2
      rw [h0, MonomialOrder.leadingCoeff_zero] at h1
      exact hmk_a₀_ne h1.symm
    let ι_h : R_h →+* FractionRing R_h := algebraMap R_h (FractionRing R_h)
    have hι_h_inj : Function.Injective ι_h := IsFractionRing.injective R_h (FractionRing R_h)
    have hirr_map : Irreducible (MvPolynomial.map ι_h (MvPolynomial.map mk_h F_u)) := by
      apply irreducible_of_totalDegree_eq_one
      apply le_antisymm
      · rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
        intro α hα
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map, MvPolynomial.coeff_map] at hα
        have hFu_ne : F_u.coeff α ≠ 0 := fun h0 => hα (by rw [h0, map_zero, map_zero])
        have hα_frac : α ∈ F_frac.support := by
          rw [hF_frac_eq, MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
          intro h0; exact hFu_ne (hι_inj (by rw [h0, map_zero]))
        exact le_trans (Finset.le_sup (f := fun s : Fin n_in →₀ ℕ => s.sum fun _ k => k) hα_frac)
          (le_of_eq hvdeg1)
      · have hα_mem : α_lc ∈ (MvPolynomial.map ι_h (MvPolynomial.map mk_h F_u)).support := by
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map, MvPolynomial.coeff_map]
          intro h0
          change ι_h (mk_h a₀) = 0 at h0
          exact hmk_a₀_ne (hι_h_inj (by rw [h0, map_zero]))
        have hle : α_lc.sum (fun _ k => k) ≤ (MvPolynomial.map ι_h (MvPolynomial.map mk_h F_u)).totalDegree :=
          Finset.le_sup (f := fun s : Fin n_in →₀ ℕ => s.sum fun _ k => k) hα_mem
        omega
    obtain ⟨k, g, hdvd, hndvd⟩ :=
      exists_dvd_C_leadingCoeff_pow_not_dvd hmap_ne hnp_Rs hirr_map
    rw [hdeg_map.2] at hdvd
    exact ⟨k, g, hdvd, hndvd⟩
  -- Split on `a₀.totalDegree = 0` vs `a₀.totalDegree = 1`.
  rcases Nat.eq_zero_or_pos a₀.totalDegree with ha₀_deg0 | ha₀_deg_pos
  · -- Case `a₀.totalDegree = 0`: `a₀` is a unit, so `S_rem = ∅`.
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at ha₀_deg0
    have ha₀_unit : IsUnit a₀ := mvPoly_isUnit_iff_eq_C.mpr
      ⟨a₀.coeff 0, by intro h0; apply ha₀_ne; rw [ha₀_deg0, h0, map_zero], ha₀_deg0⟩
    have hS_empty : S_rem = ∅ := by
      ext s
      simp only [Finset.notMem_empty, iff_false]
      intro hs
      obtain ⟨_, k, g, hdvd, hndvd⟩ := hs_bad s hs
      let mk_h := Ideal.Quotient.mk (Ideal.span ({h_of s hs} : Set _))
      have hu_C : IsUnit (MvPolynomial.C (σ := Fin n_in) ((mk_h a₀) ^ k)) :=
        ((ha₀_unit.map mk_h).pow k).map MvPolynomial.C
      exact hndvd (dvd_trans hdvd (by
        rcases hu_C with ⟨u, hu⟩
        exact ⟨u⁻¹.1, by rw [← hu, mul_right_comm, Units.mul_inv, one_mul]⟩))
    rw [hS_empty, Finset.card_empty]
    omega
  · -- Case `a₀.totalDegree = 1`: linear elimination along a variable `i₀` of `a₀`.
    have ha₀_deg1 : a₀.totalDegree = 1 := by omega
    have ha₀_irred : Irreducible a₀ := irreducible_of_totalDegree_eq_one ha₀_deg1
    -- Write `a₀ = C c₀ * X i₀ + a_rest` with `c₀ ≠ 0`, `i₀ ∉ a_rest.vars`, `a_rest.totalDegree ≤ 1`.
    have ha₀_supp_ne : a₀.support.Nonempty := MvPolynomial.support_nonempty.mpr ha₀_ne
    obtain ⟨e₀, he₀_supp, he₀_max⟩ := Finset.exists_mem_eq_sup a₀.support ha₀_supp_ne
      (fun e : Fin n_out →₀ ℕ => e.sum fun _ k => k)
    have he₀_sum : e₀.sum (fun _ k => k) = 1 := he₀_max.symm.trans ha₀_deg1
    have he₀_ne : e₀ ≠ 0 := by
      intro h0; rw [h0, Finsupp.sum_zero_index] at he₀_sum; omega
    obtain ⟨i₀, hi₀_mem⟩ := Finsupp.support_nonempty_iff.mpr he₀_ne
    have he₀_eq : e₀ = Finsupp.single i₀ 1 := by
      have hi₀_pos : 1 ≤ e₀ i₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀_mem)
      have hi₀_le : e₀ i₀ ≤ e₀.sum (fun _ k => k) := by
        rw [Finsupp.sum]
        exact Finset.single_le_sum (f := fun j => e₀ j) (fun _ _ => Nat.zero_le _) hi₀_mem
      have hi₀_eq1 : e₀ i₀ = 1 := by omega
      ext j
      by_cases hj : j = i₀
      · subst hj; simp [hi₀_eq1]
      · simp only [Finsupp.single_eq_of_ne hj]
        by_contra hj0
        have hj_mem : j ∈ e₀.support := Finsupp.mem_support_iff.mpr hj0
        have hj_pos : 1 ≤ e₀ j := Nat.pos_of_ne_zero hj0
        have hsum2 : e₀ i₀ + e₀ j ≤ e₀.sum (fun _ k => k) := by
          rw [Finsupp.sum]
          have hsub : ({i₀, j} : Finset (Fin n_out)) ⊆ e₀.support := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          calc e₀ i₀ + e₀ j = ∑ x ∈ ({i₀, j} : Finset (Fin n_out)), e₀ x := by
                rw [Finset.sum_pair (Ne.symm hj)]
            _ ≤ ∑ x ∈ e₀.support, e₀ x := Finset.sum_le_sum_of_subset hsub
        omega
    let c₀ : K := a₀.coeff (Finsupp.single i₀ 1)
    have hc₀ : c₀ ≠ 0 := by
      have := MvPolynomial.mem_support_iff.mp he₀_supp
      rwa [he₀_eq] at this
    let a_rest : MvPolynomial (Fin n_out) K := a₀ - MvPolynomial.C c₀ * MvPolynomial.X i₀
    have ha₀_eq : a₀ = MvPolynomial.C c₀ * MvPolynomial.X i₀ + a_rest := by
      dsimp only [a_rest]; ring
    have ha_rest_supp : a_rest.support ⊆ a₀.support := by
      intro e he
      rw [MvPolynomial.mem_support_iff] at he ⊢
      intro h0
      apply he
      dsimp only [a_rest]
      rw [MvPolynomial.coeff_sub, h0, zero_sub, neg_eq_zero]
      by_cases he1 : e = Finsupp.single i₀ 1
      · subst he1; exact absurd h0 hc₀
      · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X']
        simp [Ne.symm he1]
    have ha_rest_i₀ : i₀ ∉ a_rest.vars := by
      intro hi₀_vars
      have hex_e : ∃ e ∈ a_rest.support, e i₀ ≠ 0 := by
        rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.degrees_def] at hi₀_vars
        suffices ∀ (S : Finset (Fin n_out →₀ ℕ)), i₀ ∈ S.sup Finsupp.toMultiset → ∃ e ∈ S, e i₀ ≠ 0 from
          this _ hi₀_vars
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a s has ih =>
          rw [Finset.sup_insert]
          intro hmem
          rcases Multiset.mem_union.mp hmem with ha | hs
          · exact ⟨a, Finset.mem_insert_self a s, by
              have := Multiset.count_pos.mpr ha
              rw [Finsupp.count_toMultiset] at this
              omega⟩
          · rcases ih hs with ⟨e, hes, he0⟩
            exact ⟨e, Finset.mem_insert_of_mem hes, he0⟩
      rcases hex_e with ⟨e, he_supp, he_i₀_ne⟩
      have he_i₀ : i₀ ∈ e.support := Finsupp.mem_support_iff.mpr he_i₀_ne
      have he_ne : e ≠ Finsupp.single i₀ 1 := by
        intro heq
        have hcoeff0 : a_rest.coeff e = 0 := by
          subst heq
          dsimp only [a_rest]
          rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
          simp [c₀]
        exact MvPolynomial.mem_support_iff.mp he_supp hcoeff0
      have he_sum_le : e.sum (fun _ k => k) ≤ 1 := by
        have hle := Finset.le_sup (f := fun s : Fin n_out →₀ ℕ => s.sum fun _ k => k) (ha_rest_supp he_supp)
        omega
      have hi₀_pos : 1 ≤ e i₀ := Nat.pos_of_ne_zero he_i₀_ne
      have hi₀_le : e i₀ ≤ e.sum (fun _ k => k) := by
        rw [Finsupp.sum]
        exact Finset.single_le_sum (f := fun j => e j) (fun _ _ => Nat.zero_le _) he_i₀
      have hi₀_eq1 : e i₀ = 1 := by omega
      apply he_ne
      ext j
      by_cases hj : j = i₀
      · subst hj; simp [hi₀_eq1]
      · simp only [Finsupp.single_eq_of_ne hj]
        by_contra hj0
        have hj_mem : j ∈ e.support := Finsupp.mem_support_iff.mpr hj0
        have hj_pos : 1 ≤ e j := Nat.pos_of_ne_zero hj0
        have hsum2 : e i₀ + e j ≤ e.sum (fun _ k => k) := by
          rw [Finsupp.sum]
          have hsub : ({i₀, j} : Finset (Fin n_out)) ⊆ e.support := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          calc e i₀ + e j = ∑ x ∈ ({i₀, j} : Finset (Fin n_out)), e x := by
                rw [Finset.sum_pair (Ne.symm hj)]
            _ ≤ ∑ x ∈ e.support, e x := Finset.sum_le_sum_of_subset hsub
        omega
    have ha_rest_deg : a_rest.totalDegree ≤ 1 := by
      rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
      intro e he
      have hle := Finset.le_sup (f := fun s : Fin n_out →₀ ℕ => s.sum fun _ k => k) (ha_rest_supp he)
      omega
    -- Define the linear elimination homomorphism `τ : X i₀ ↦ -C c₀⁻¹ * a_rest`.
    let τ : MvPolynomial (Fin n_out) K →ₐ[K] MvPolynomial (Fin n_out) K :=
      MvPolynomial.aeval (fun i => if i = i₀ then -MvPolynomial.C c₀⁻¹ * a_rest else MvPolynomial.X i)
    have hτ_fix : ∀ f : MvPolynomial (Fin n_out) K, i₀ ∉ f.vars → τ f = f := by
      intro f hf
      have h1 : τ f = MvPolynomial.aeval (MvPolynomial.X (R := K)) f := by
        rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq]
        refine Finset.sum_congr rfl fun e he => ?_
        congr 1
        refine Finset.prod_congr rfl fun v hv => ?_
        have hv_vars : v ∈ f.vars := mem_vars_of_mem_support he (Finsupp.mem_support_iff.mp hv)
        have hne : v ≠ i₀ := fun heq => hf (heq ▸ hv_vars)
        simp [hne]
      rw [h1, MvPolynomial.aeval_X_left_apply]
    have hτ_a₀ : τ a₀ = 0 := by
      rw [ha₀_eq, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, if_pos rfl,
        hτ_fix a_rest ha_rest_i₀]
      change MvPolynomial.C c₀ * (-MvPolynomial.C c₀⁻¹ * a_rest) + a_rest = 0
      have hmul : (MvPolynomial.C c₀ : MvPolynomial (Fin n_out) K) * -MvPolynomial.C c₀⁻¹ = -1 := by
        rw [mul_neg, ← map_mul, mul_inv_cancel₀ hc₀, map_one]
      rw [← mul_assoc, hmul, neg_one_mul, neg_add_cancel]
    have hτ_sub_mem : ∀ f : MvPolynomial (Fin n_out) K, f - τ f ∈ Ideal.span ({a₀} : Set _) := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C c =>
        rw [MvPolynomial.aeval_C]
        change MvPolynomial.C c - MvPolynomial.C c ∈ _
        rw [sub_self]; exact Ideal.zero_mem _
      | add p₁ p₂ h₁ h₂ =>
        rw [map_add]
        have : p₁ + p₂ - (τ p₁ + τ p₂) = (p₁ - τ p₁) + (p₂ - τ p₂) := by ring
        rw [this]; exact Ideal.add_mem _ h₁ h₂
      | mul_X p v hp =>
        rw [map_mul]
        have hXv : MvPolynomial.X v - τ (MvPolynomial.X v) ∈ Ideal.span ({a₀} : Set _) := by
          rw [MvPolynomial.aeval_X]
          split_ifs with hv
          · subst hv
            rw [Ideal.mem_span_singleton]
            refine ⟨MvPolynomial.C c₀⁻¹, ?_⟩
            rw [ha₀_eq, add_mul]
            have h1 : MvPolynomial.C c₀ * MvPolynomial.X v * MvPolynomial.C c₀⁻¹ = MvPolynomial.X v := by
              rw [mul_right_comm, ← map_mul, mul_inv_cancel₀ hc₀, map_one, one_mul]
            rw [h1]; ring
          · rw [sub_self]; exact Ideal.zero_mem _
        have : p * MvPolynomial.X v - τ p * τ (MvPolynomial.X v) =
            (p - τ p) * MvPolynomial.X v + τ p * (MvPolynomial.X v - τ (MvPolynomial.X v)) := by
          ring
        rw [this]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ hXv)
    have hτ_deg_le : ∀ f : MvPolynomial (Fin n_out) K, (τ f).totalDegree ≤ f.totalDegree := by
      intro f
      conv_lhs => rw [f.as_sum, map_sum]
      have hsum_deg_le : ∀ (S : Finset (Fin n_out →₀ ℕ)) (g : (Fin n_out →₀ ℕ) → MvPolynomial (Fin n_out) K) (B : ℕ),
          (∀ e ∈ S, (g e).totalDegree ≤ B) → (∑ e ∈ S, g e).totalDegree ≤ B := by
        intro S g B hB
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a s has ih =>
          rw [Finset.sum_insert has]
          exact le_trans (MvPolynomial.totalDegree_add _ _)
            (max_le (hB a (Finset.mem_insert_self a s))
              (ih fun e he => hB e (Finset.mem_insert_of_mem he)))
      refine hsum_deg_le _ _ _ fun e he => ?_
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod, MvPolynomial.aeval_C]
      have hC_deg : ((algebraMap K (MvPolynomial (Fin n_out) K)) (f.coeff e)).totalDegree ≤ 0 := by
        change (MvPolynomial.C (f.coeff e)).totalDegree ≤ 0
        rw [MvPolynomial.totalDegree_C]
      have hprod_deg : (∏ v ∈ e.support, τ (MvPolynomial.X v ^ e v)).totalDegree ≤
          e.sum (fun _ k => k) := by
        have hprod_le : ∀ (S : Finset (Fin n_out)) (g : Fin n_out → MvPolynomial (Fin n_out) K),
            (∏ v ∈ S, g v).totalDegree ≤ ∑ v ∈ S, (g v).totalDegree := by
          intro S g
          induction S using Finset.induction_on with
          | empty => simp
          | @insert a s has ih =>
            rw [Finset.prod_insert has, Finset.sum_insert has]
            exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)
        calc (∏ v ∈ e.support, τ (MvPolynomial.X v ^ e v)).totalDegree
            ≤ ∑ v ∈ e.support, (τ (MvPolynomial.X v ^ e v)).totalDegree := hprod_le _ _
          _ ≤ ∑ v ∈ e.support, e v := by
              refine Finset.sum_le_sum fun v _ => ?_
              rw [map_pow]
              have hXv_deg : (τ (MvPolynomial.X v)).totalDegree ≤ 1 := by
                rw [MvPolynomial.aeval_X]
                split_ifs
                · calc (-MvPolynomial.C c₀⁻¹ * a_rest).totalDegree
                      ≤ (-MvPolynomial.C c₀⁻¹ : MvPolynomial (Fin n_out) K).totalDegree +
                          a_rest.totalDegree := MvPolynomial.totalDegree_mul _ _
                    _ ≤ 0 + 1 := by
                        have hneg : (-MvPolynomial.C c₀⁻¹ : MvPolynomial (Fin n_out) K).totalDegree = 0 := by
                          rw [← map_neg, MvPolynomial.totalDegree_C]
                        omega
                    _ = 1 := by omega
                · exact le_of_eq (MvPolynomial.totalDegree_X v)
              calc ((τ (MvPolynomial.X v)) ^ e v).totalDegree
                  ≤ e v * (τ (MvPolynomial.X v)).totalDegree := MvPolynomial.totalDegree_pow _ _
                _ ≤ e v * 1 := Nat.mul_le_mul_left _ hXv_deg
                _ = e v := Nat.mul_one _
          _ = e.sum (fun _ k => k) := rfl
      calc ((algebraMap K (MvPolynomial (Fin n_out) K)) (f.coeff e) *
            ∏ v ∈ e.support, τ (MvPolynomial.X v ^ e v)).totalDegree
          ≤ ((algebraMap K (MvPolynomial (Fin n_out) K)) (f.coeff e)).totalDegree +
              (∏ v ∈ e.support, τ (MvPolynomial.X v ^ e v)).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + e.sum (fun _ k => k) := Nat.add_le_add hC_deg hprod_deg
        _ = e.sum (fun _ k => k) := Nat.zero_add _
        _ ≤ f.totalDegree := Finset.le_sup (f := fun s : Fin n_out →₀ ℕ => s.sum fun _ k => k) he
    -- Find a coefficient `b₀ := F_u.coeff α₂` with `¬ a₀ ∣ b₀`.
    have hex_b₀ : ∃ α₂ : Fin n_in →₀ ℕ, ¬ a₀ ∣ F_u.coeff α₂ := by
      by_contra hall
      push_neg at hall
      choose qF hqF using hall
      let Q : MvPolynomial (Fin n_in) (MvPolynomial (Fin n_out) K) :=
        ∑ α ∈ F_u.support, MvPolynomial.monomial α (qF α)
      have hFu_eq : F_u = MvPolynomial.C a₀ * Q := by
        apply MvPolynomial.ext
        intro α
        rw [MvPolynomial.coeff_C_mul]
        simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
          MvPolynomial.mem_support_iff]
        split_ifs with hne
        · exact hqF α
        · rw [not_not.mp hne, mul_zero]
      let e_equiv : MvPolynomial (Fin n_out ⊕ Fin n_in) K ≃+*
          MvPolynomial (Fin n_in) (MvPolynomial (Fin n_out) K) :=
        (MvPolynomial.renameEquiv K (Equiv.sumComm (Fin n_out) (Fin n_in))).toRingEquiv.trans
          (MvPolynomial.sumAlgEquiv K (Fin n_in) (Fin n_out)).toRingEquiv
      have he_a₀ : e_equiv (MvPolynomial.rename Sum.inl a₀) = MvPolynomial.C a₀ :=
        sumAlgEquiv_rename_sumComm_inl a₀
      have hF_dvd : MvPolynomial.rename Sum.inl a₀ ∣ F := by
        refine ⟨e_equiv.symm Q, ?_⟩
        apply e_equiv.injective
        rw [map_mul, he_a₀, e_equiv.apply_symm_apply]
        exact hFu_eq
      rcases hF_dvd with ⟨W, hW⟩
      rcases hF_irred.isUnit_or_isUnit hW with hu | hw
      · rcases mvPoly_isUnit_iff_eq_C.mp hu with ⟨c, _, hc⟩
        have hdeg1 : (MvPolynomial.rename (Sum.inl : Fin n_out → Fin n_out ⊕ Fin n_in) a₀).totalDegree = 1 := by
          rw [totalDegree_rename_eq_of_inj Sum.inl_injective, ha₀_deg1]
        rw [hc, MvPolynomial.totalDegree_C] at hdeg1
        omega
      · rcases mvPoly_isUnit_iff_eq_C.mp hw with ⟨c, hc0, hc⟩
        have hW_deg : W.totalDegree = 0 := by rw [hc, MvPolynomial.totalDegree_C]
        have ha_ne : MvPolynomial.rename (Sum.inl : Fin n_out → Fin n_out ⊕ Fin n_in) a₀ ≠ 0 := by
          intro h0
          have := totalDegree_rename_eq_of_inj (f := (Sum.inl : Fin n_out → Fin n_out ⊕ Fin n_in))
            Sum.inl_injective a₀
          rw [h0, MvPolynomial.totalDegree_zero] at this
          omega
        have hW_ne : W ≠ 0 := by rw [hc]; exact MvPolynomial.C_ne_zero.mpr hc0
        have hdeg := MvPolynomial.totalDegree_mul_of_isDomain ha_ne hW_ne
        rw [← hW, hF_deg, totalDegree_rename_eq_of_inj Sum.inl_injective, ha₀_deg1, hW_deg] at hdeg
        omega
    obtain ⟨α₂, hα₂_ndvd⟩ := hex_b₀
    set b₀ : MvPolynomial (Fin n_out) K := F_u.coeff α₂
    have hb₀_ne : b₀ ≠ 0 := fun h0 => hα₂_ndvd (h0 ▸ dvd_zero a₀)
    have hb₀_deg : b₀.totalDegree ≤ 2 := by
      have h1 := totalDegree_coeff_sumAlgEquiv_add_le F α₂ hb₀_ne
      change b₀.totalDegree + α₂.sum (fun _ k => k) ≤ F.totalDegree at h1
      omega
    have hτb₀_ne : τ b₀ ≠ 0 := by
      intro h0
      have hmem := hτ_sub_mem b₀
      rw [h0, sub_zero, Ideal.mem_span_singleton] at hmem
      exact hα₂_ndvd hmem
    have hτb₀_deg : (τ b₀).totalDegree ≤ 2 := le_trans (hτ_deg_le b₀) hb₀_deg
    -- For every `s ∈ S_rem.erase (blockOf i₀)`, prove `h_of s hs ∣ τ b₀`.
    let s₁ : Fin β := blockOf i₀
    have hdvd_τb₀ : ∀ s (hs : s ∈ S_rem.erase s₁), h_of s (Finset.mem_of_mem_erase hs) ∣ τ b₀ := by
      intro s hs_er
      have hs : s ∈ S_rem := Finset.mem_of_mem_erase hs_er
      have hs_ne : s ≠ s₁ := (Finset.mem_erase.mp hs_er).1
      let h := h_of s hs
      let R_h := MvPolynomial (Fin n_out) K ⧸ Ideal.span ({h} : Set _)
      let mk_h := Ideal.Quotient.mk (Ideal.span ({h} : Set _))
      have hh_irr : Irreducible h := (hh_irred s hs).1
      haveI : (Ideal.span ({h} : Set _)).IsPrime :=
        (Ideal.span_singleton_prime hh_irr.ne_zero).mpr hh_irr.prime
      haveI : IsDomain R_h := Ideal.Quotient.isDomain _
      have hh_i₀ : i₀ ∉ h.vars := fun hi₀ => hs_ne (hh_vars s hs i₀ hi₀).symm
      have hτ_h : τ h = h := hτ_fix h hh_i₀
      -- Induce `ψ_bar : R_h →+* R_h` with `ψ_bar (mk_h f) = mk_h (τ f)`.
      let ψ_bar : R_h →+* R_h :=
        Ideal.Quotient.lift (Ideal.span ({h} : Set _)) (mk_h.comp τ.toRingHom) (by
          intro x hx
          rcases Ideal.mem_span_singleton.mp hx with ⟨r, rfl⟩
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, hτ_h]
          have hmk0 : mk_h h = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton h))
          rw [hmk0, zero_mul])
      have hψ_mk : ∀ f : MvPolynomial (Fin n_out) K, ψ_bar (mk_h f) = mk_h (τ f) := fun _ => rfl
      have hψ_a₀ : ψ_bar (mk_h a₀) = 0 := by rw [hψ_mk, hτ_a₀, map_zero]
      have hψ_ker : ∀ y : R_h, ψ_bar y = 0 → mk_h a₀ ∣ y := by
        intro y hy
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [hψ_mk] at hy
        obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (hτ_sub_mem f)
        refine ⟨mk_h u, ?_⟩
        have hf_eq : f = τ f + a₀ * u := by linear_combination hu
        calc mk_h f = mk_h (τ f + a₀ * u) := congr_arg mk_h hf_eq
          _ = mk_h (τ f) + mk_h a₀ * mk_h u := by rw [map_add, map_mul]
          _ = mk_h a₀ * mk_h u := by rw [hy, zero_add]
      obtain ⟨hmk_a₀_ne, k, g, hdvd_k, hndvd_g⟩ := hs_bad s hs
      -- Reduce `p ∣ C ((mk_h a₀)^k) * g` to `p ∣ C (mk_h a₀) * g'` with `¬ p ∣ g'`.
      have hpow_eq : (mk_h a₀) ^ k = mk_h ((Multiset.replicate k a₀).prod) := by
        rw [Multiset.prod_replicate, map_pow]
      rw [hpow_eq] at hdvd_k
      obtain ⟨q_elt, hq_mem, g', hdvd1, hndvd1⟩ :=
        exists_mem_bad_of_dvd_prod mk_h hdvd_k hndvd_g
      rw [Multiset.mem_replicate] at hq_mem
      rw [hq_mem.2] at hdvd1
      rcases hdvd1 with ⟨q', hq'⟩
      have hmap0 : MvPolynomial.map ψ_bar (MvPolynomial.map mk_h F_u) *
          MvPolynomial.map ψ_bar q' = 0 := by
        rw [← map_mul, ← hq', map_mul, MvPolynomial.map_C, hψ_a₀, map_zero, zero_mul]
      rcases mul_eq_zero.mp hmap0 with hp0 | hq'0
      · have hcoeff0 : (MvPolynomial.map ψ_bar (MvPolynomial.map mk_h F_u)).coeff α₂ = 0 := by
          rw [hp0]; simp
        rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, hψ_mk] at hcoeff0
        exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hcoeff0)
      · exfalso
        have hq'_coeff : ∀ α : Fin n_in →₀ ℕ, mk_h a₀ ∣ q'.coeff α := by
          intro α
          apply hψ_ker
          have h0 : (MvPolynomial.map ψ_bar q').coeff α = 0 := by rw [hq'0]; simp
          rwa [MvPolynomial.coeff_map] at h0
        choose rF hrF using hq'_coeff
        let q'' : MvPolynomial (Fin n_in) R_h :=
          ∑ α ∈ q'.support, MvPolynomial.monomial α (rF α)
        have hq'_eq : q' = MvPolynomial.C (mk_h a₀) * q'' := by
          apply MvPolynomial.ext
          intro α
          rw [MvPolynomial.coeff_C_mul]
          simp only [q'', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
            MvPolynomial.mem_support_iff]
          split_ifs with hne
          · exact hrF α
          · rw [not_not.mp hne, mul_zero]
        have hg'_eq : g' = MvPolynomial.map mk_h F_u * q'' := by
          have hCa0 : (MvPolynomial.C (mk_h a₀) : MvPolynomial (Fin n_in) R_h) ≠ 0 :=
            MvPolynomial.C_ne_zero.mpr hmk_a₀_ne
          apply mul_left_cancel₀ hCa0
          rw [hq', hq'_eq]; ring
        exact hndvd1 ⟨q'', hg'_eq⟩
    -- Count `(S_rem.erase s₁).card ≤ (τ b₀).totalDegree ≤ 2`, hence `S_rem.card ≤ 3 ≤ 4`.
    let H_er : Finset (MvPolynomial (Fin n_out) K) :=
      (S_rem.erase s₁).attach.image (fun x => h_of x.1 (Finset.mem_of_mem_erase x.2))
    have hH_card : H_er.card = (S_rem.erase s₁).card := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_attach
      · intro x y hxy
        dsimp only at hxy
        by_contra hne
        have h1ne : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
        exact hh_nonassoc x.1 (Finset.mem_of_mem_erase x.2) y.1 (Finset.mem_of_mem_erase y.2) h1ne
          (by rw [hxy])
    have hH_le : H_er.card ≤ (τ b₀).totalDegree := by
      refine card_le_totalDegree_of_dvd_deg1 hτb₀_ne H_er ?_ ?_ ?_
      · intro h hh
        rcases Finset.mem_image.mp hh with ⟨x, _, rfl⟩
        exact (hh_irred x.1 (Finset.mem_of_mem_erase x.2)).1
      · intro h₁ hh₁ h₂ hh₂ hne
        rcases Finset.mem_image.mp hh₁ with ⟨x₁, _, rfl⟩
        rcases Finset.mem_image.mp hh₂ with ⟨x₂, _, rfl⟩
        have hx_ne : x₁.1 ≠ x₂.1 := fun heq => hne (by
          have : x₁ = x₂ := Subtype.ext heq
          rw [this])
        exact hh_nonassoc x₁.1 (Finset.mem_of_mem_erase x₁.2) x₂.1 (Finset.mem_of_mem_erase x₂.2) hx_ne
      · intro h hh
        rcases Finset.mem_image.mp hh with ⟨x, _, rfl⟩
        exact hdvd_τb₀ x.1 x.2
    have hS_er_card : S_rem.card ≤ (S_rem.erase s₁).card + 1 := by
      by_cases hs₁ : s₁ ∈ S_rem
      · have := Finset.card_erase_add_one hs₁; omega
      · rw [Finset.erase_eq_of_notMem hs₁]; omega
    omega

/-- **Case 2, Part (a), Subcase B**: If `∀ v ∈ q.vars, wA v < w_q` (`w_q = 2`, `d = 3`), then at
most `8 ≤ 9` indices `s` have `(H s, q)` non-prime. -/
private lemma bound_S_q_a_subB {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {β d w_q : ℕ} (hd : 2 ≤ d) (hd3 : d ≤ 3) (hwq_lt : w_q < d)
    (sz : Fin β → ℕ)
    (wA : Option (Σ s : Fin β, Fin (sz s)) → ℕ)
    (hwA_z : wA none = 1) (hwA_pos : ∀ v, 1 ≤ wA v ∧ wA v < d)
    (H : Fin β → MvPolynomial (Option (Σ s : Fin β, Fin (sz s))) K)
    (hH_hom : ∀ s, (H s).IsWeightedHomogeneous wA d)
    (hH_irred : ∀ s, Irreducible (H s))
    (hH_nz : ∀ s, ¬ MvPolynomial.X none ∣ H s)
    (hH_vars : ∀ s v, v ∈ (H s).vars → v = none ∨ ∃ j, v = some ⟨s, j⟩)
    (q : MvPolynomial (Option (Σ s : Fin β, Fin (sz s))) K)
    (hq_hom : q.IsWeightedHomogeneous wA w_q)
    (hq_irred : Irreducible q)
    (hq_not_z : ¬ Associated q (MvPolynomial.X none))
    (hvars_lt : ∀ v ∈ q.vars, wA v < w_q)
    (S_a : Finset (Fin β))
    (hS_a : ∀ s ∈ S_a, ¬ (Ideal.span ({H s, q} : Set _)).IsPrime) :
    S_a.card ≤ 9 := by
  classical
  let ιB := Σ s : Fin β, Fin (sz s)
  let ιA := Option ιB
  -- Step 1: Deduce `w_q = 2`, `d = 3`, and `wA v = 1` for all `v ∈ q.vars`.
  have hq_vars_ne : q.vars.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdeg0 : q.totalDegree = 0 := by
      rw [MvPolynomial.totalDegree]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun e he => ?_)
      rw [Finsupp.sum]
      refine Nat.le_of_eq (Finset.sum_eq_zero fun v hv => ?_)
      have hv_vars : v ∈ q.vars := mem_vars_of_mem_support he (Finsupp.mem_support_iff.mp hv)
      rw [hemp] at hv_vars; simp at hv_vars
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg0
    have hc0 : q.coeff 0 ≠ 0 := by intro h0; apply hq_irred.ne_zero; rw [hdeg0, h0, map_zero]
    exact hq_irred.not_isUnit (mvPoly_isUnit_iff_eq_C.mpr ⟨q.coeff 0, hc0, hdeg0⟩)
  obtain ⟨v_any, hv_any⟩ := hq_vars_ne
  have hw_any : 1 ≤ wA v_any ∧ wA v_any < w_q := ⟨(hwA_pos v_any).1, hvars_lt v_any hv_any⟩
  have hwq2 : w_q = 2 := by omega
  have hd_eq3 : d = 3 := by omega
  have hwA_q1 : ∀ v ∈ q.vars, wA v = 1 := fun v hv => by
    have h1 := (hwA_pos v).1; have h2 := hvars_lt v hv; omega
  have hq_nz : ¬ MvPolynomial.X none ∣ q := by
    rintro ⟨u, hu⟩
    rcases hq_irred.isUnit_or_isUnit hu with hXu | huu
    · exact MvPolynomial.prime_X.not_isUnit hXu
    · exact hq_not_z ⟨huu.unit⁻¹, by rw [hu, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
  have hq_deg : q.totalDegree ≤ 2 := by
    rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro e he
    have hwe : Finsupp.weight wA e = 2 := hwq2 ▸ hq_hom (MvPolynomial.mem_support_iff.mp he)
    have heq : e.sum (fun _ k => k) = Finsupp.weight wA e := by
      rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv_vars : v ∈ q.vars := mem_vars_of_mem_support he (Finsupp.mem_support_iff.mp hv)
      rw [hwA_q1 v hv_vars, smul_eq_mul, mul_one]
    omega
  -- Step 2: Dehomogenize `q` to `q₁ ∈ K[ιB]` (`Irreducible q₁`, `q₁.totalDegree = 2`).
  let q₁ : MvPolynomial ιB K := dehomog q
  have hq₁_irred : Irreducible q₁ :=
    irreducible_dehomog hwA_z (fun v => (hwA_pos v).1) hq_hom hq_irred hq_nz
  have hq₁_deg_le : q₁.totalDegree ≤ 2 := by
    rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro e' he'
    rw [MvPolynomial.mem_support_iff] at he'
    dsimp only [q₁] at he'
    conv_lhs at he' => rw [q.as_sum, map_sum]
    rw [MvPolynomial.coeff_sum] at he'
    obtain ⟨e, he_supp, he_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he'
    rw [dehomog_monomial, MvPolynomial.coeff_monomial] at he_ne
    split_ifs at he_ne with hcom
    · subst hcom
      have h1 := weight_option_split (w := fun _ => 1) rfl e
      simp only [Finsupp.weight_apply, smul_eq_mul, mul_one, Function.comp_apply] at h1
      have hle : e.sum (fun _ k => k) ≤ q.totalDegree :=
        Finset.le_sup (f := fun s : ιA →₀ ℕ => s.sum fun _ k => k) he_supp
      exact le_trans (by omega : (e.comapDomain some (Option.some_injective ιB).injOn).sum (fun _ k => k) ≤ e.sum (fun _ k => k)) (le_trans hle hq_deg)
    · exact absurd rfl he_ne
  have hq₁_deg_ge : 2 ≤ q₁.totalDegree := by
    have hz0_ne : evalZ0 q ≠ 0 := mt (evalZ0_eq_zero_iff_X_none_dvd q).mp hq_nz
    obtain ⟨e', he'⟩ := MvPolynomial.support_nonempty.mpr hz0_ne
    rw [MvPolynomial.mem_support_iff] at he'
    conv_lhs at he' => rw [q.as_sum, map_sum]
    rw [MvPolynomial.coeff_sum] at he'
    obtain ⟨e, he_supp, he_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he'
    rw [evalZ0_monomial] at he_ne
    split_ifs at he_ne with h0
    · have hcom_mem : e.comapDomain some (Option.some_injective ιB).injOn ∈ q₁.support := by
        rw [MvPolynomial.mem_support_iff, coeff_dehomog_of_isWeightedHomog hwA_z hq_hom he_supp]
        exact MvPolynomial.mem_support_iff.mp he_supp
      have h1 := weight_option_split hwA_z e
      have hwe : Finsupp.weight wA e = 2 := hwq2 ▸ hq_hom (MvPolynomial.mem_support_iff.mp he_supp)
      have hsum_eq : (e.comapDomain some (Option.some_injective ιB).injOn).sum (fun _ k => k) =
          Finsupp.weight (wA ∘ some) (e.comapDomain some (Option.some_injective ιB).injOn) := by
        rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hte : e (some t) ≠ 0 := by simpa [Finsupp.comapDomain_apply] using Finsupp.mem_support_iff.mp ht
        have hv_vars : some t ∈ q.vars := mem_vars_of_mem_support he_supp hte
        simp only [Function.comp_apply, hwA_q1 (some t) hv_vars, smul_eq_mul, mul_one]
      have hle : (e.comapDomain some (Option.some_injective ιB).injOn).sum (fun _ k => k) ≤
          q₁.totalDegree :=
        Finset.le_sup (f := fun s : ιB →₀ ℕ => s.sum fun _ k => k) hcom_mem
      omega
    · simp at he_ne
  have hq₁_deg : q₁.totalDegree = 2 := le_antisymm hq₁_deg_le hq₁_deg_ge
  -- Step 3: Greedy absolute-irreducibility block split on `q₁' := rename Sum.inl q₁ : K[ιB ⊕ Fin 0]`.
  let q₁' : MvPolynomial (ιB ⊕ Fin 0) K := MvPolynomial.rename Sum.inl q₁
  let e0 : ιB ≃ ιB ⊕ Fin 0 := (Equiv.sumEmpty ιB (Fin 0)).symm
  have hq₁'_eq : q₁' = MvPolynomial.rename e0 q₁ := rfl
  have hq₁'_irred : Irreducible q₁' := by
    rw [hq₁'_eq]
    exact (MulEquiv.irreducible_iff (MvPolynomial.renameEquiv K e0).toMulEquiv).mpr hq₁_irred
  have hq₁'_deg : q₁'.totalDegree = 2 := by
    rw [hq₁'_eq, totalDegree_rename_eq_of_inj e0.injective, hq₁_deg]
  have hq₁_vars_ne : q₁.vars.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdeg0 : q₁.totalDegree = 0 := by
      rw [MvPolynomial.totalDegree]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun e he => ?_)
      rw [Finsupp.sum]
      refine Nat.le_of_eq (Finset.sum_eq_zero fun v hv => ?_)
      have hv_vars : v ∈ q₁.vars := mem_vars_of_mem_support he (Finsupp.mem_support_iff.mp hv)
      rw [hemp] at hv_vars; simp at hv_vars
    omega
  obtain ⟨p_init, hp_init⟩ := hq₁_vars_ne
  let s_init : Fin β := p_init.1
  have hq₁'_in : ∃ x ∈ q₁'.vars, (blockSplitEquiv (r' := 0) sz {s_init} x).isRight := by
    refine ⟨Sum.inl p_init, ?_, ?_⟩
    · rw [hq₁'_eq, vars_rename_eq_of_inj e0.injective]
      exact Finset.mem_image_of_mem e0 hp_init
    · simp [blockSplitEquiv, s_init]
  obtain ⟨T₀, hT₀_sub, hT₀_card, hT₀_dich⟩ :=
    exists_absIrred_block_split (hm₀ := (by omega : 1 ≤ 2)) sz q₁' hq₁'_irred (by omega) {s_init} hq₁'_in
  simp only [Finset.card_singleton] at hT₀_card
  -- If `T₀ = Finset.univ`, `S_a.card ≤ T₀.card ≤ 2 ≤ 9`.
  rcases hT₀_dich with hT₀_univ | hF_abs
  · have hle : S_a.card ≤ T₀.card := Finset.card_le_card (by rw [hT₀_univ]; exact Finset.subset_univ _)
    omega
  -- Otherwise, `F := blockSplitPoly sz T₀ q₁'` is absolutely irreducible over `Frac(K[out(T₀)])`.
  set F := blockSplitPoly sz T₀ q₁'
  let n_out := Fintype.card {p : ιB // p.1 ∉ T₀}
  let n_in := Fintype.card ({p : ιB // p.1 ∈ T₀} ⊕ Fin 0)
  have hF_deg : F.totalDegree = 2 := by
    change (MvPolynomial.rename (blockSplitEquiv sz T₀) q₁').totalDegree = 2
    rw [totalDegree_rename_eq_of_inj (blockSplitEquiv sz T₀).injective, hq₁'_deg]
  have hF_irred : Irreducible F :=
    (MulEquiv.irreducible_iff (MvPolynomial.renameEquiv K (blockSplitEquiv sz T₀)).toMulEquiv).mpr hq₁'_irred
  -- Step 4: Bound `S_z0 := {s ∈ S_a \ T₀ | ∃ p, Irreducible p ∧ p ∣ evalZ0 (H s) ∧ p ∣ evalZ0 q}` by `≤ 2`.
  let S_rest := S_a \ T₀
  let S_z0 := S_rest.filter (fun s => ∃ p : MvPolynomial ιB K, Irreducible p ∧ p ∣ evalZ0 (H s) ∧ p ∣ evalZ0 q)
  have hS_z0_card : S_z0.card ≤ 2 := by
    have hq0_ne : evalZ0 q ≠ 0 := mt (evalZ0_eq_zero_iff_X_none_dvd q).mp hq_nz
    have hq0_deg : (evalZ0 q).totalDegree ≤ 2 := le_trans (totalDegree_evalZ0_le q) hq_deg
    have hfac : ∀ s ∈ S_z0, ∃ p : MvPolynomial ιB K, Irreducible p ∧ p ∣ evalZ0 (H s) ∧ p ∣ evalZ0 q :=
      fun s hs => (Finset.mem_filter.mp hs).2
    choose p hp_irred hp_H hp_q using fun s (hs : s ∈ S_z0) => hfac s hs
    let Pset : Finset (MvPolynomial ιB K) := S_z0.attach.image fun s => p s.1 s.2
    have hp_vars : ∀ s (hs : s ∈ S_z0), ∀ v ∈ (p s hs).vars, v.1 = s := by
      intro s hs v hv
      have hH0_ne : evalZ0 (H s) ≠ 0 := mt (evalZ0_eq_zero_iff_X_none_dvd (H s)).mp (hH_nz s)
      have hv2 : some v ∈ (H s).vars := evalZ0_vars_subset (H s) (vars_subset_of_dvd hH0_ne (hp_H s hs) hv)
      rcases hH_vars s (some v) hv2 with hno | ⟨j, hj⟩
      · exact absurd hno (Option.some_ne_none v)
      · rw [Option.some_injective _ hj]
    have hp_nonempty : ∀ s (hs : s ∈ S_z0), (p s hs).vars.Nonempty := by
      intro s hs
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hdeg0 : (p s hs).totalDegree = 0 := by
        rw [MvPolynomial.totalDegree]
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun e he => ?_)
        rw [Finsupp.sum]
        refine Nat.le_of_eq (Finset.sum_eq_zero fun v hv => ?_)
        have hv_vars : v ∈ (p s hs).vars := mem_vars_of_mem_support he (Finsupp.mem_support_iff.mp hv)
        rw [hemp] at hv_vars; simp at hv_vars
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg0
      have hc0 : (p s hs).coeff 0 ≠ 0 := by intro h0; apply (hp_irred s hs).ne_zero; rw [hdeg0, h0, map_zero]
      exact (hp_irred s hs).not_isUnit (mvPoly_isUnit_iff_eq_C.mpr ⟨(p s hs).coeff 0, hc0, hdeg0⟩)
    have hp_nonassoc : ∀ s₁ (hs₁ : s₁ ∈ S_z0) s₂ (hs₂ : s₂ ∈ S_z0), s₁ ≠ s₂ →
        ¬ Associated (p s₁ hs₁) (p s₂ hs₂) := by
      intro s₁ hs₁ s₂ hs₂ hne hassoc
      obtain ⟨v, hv⟩ := hp_nonempty s₁ hs₁
      have hv2 : v ∈ (p s₂ hs₂).vars := vars_subset_of_dvd (hp_irred s₂ hs₂).ne_zero hassoc.dvd hv
      exact hne ((hp_vars s₁ hs₁ v hv).symm.trans (hp_vars s₂ hs₂ v hv2))
    have hinj : Function.Injective (fun s : {x // x ∈ S_z0} => p s.1 s.2) := by
      intro a b hab
      by_contra hne
      dsimp only at hab
      exact hp_nonassoc a.1 a.2 b.1 b.2 (fun h => hne (Subtype.ext h)) (by rw [hab])
    have hcard_eq : Pset.card = S_z0.card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
    have hcard_le : Pset.card ≤ (evalZ0 q).totalDegree := by
      refine card_le_totalDegree_of_dvd_deg1 hq0_ne Pset ?_ ?_ ?_
      · intro h hh; rcases Finset.mem_image.mp hh with ⟨s, _, rfl⟩; exact hp_irred s.1 s.2
      · intro h₁ hh₁ h₂ hh₂ hne
        rcases Finset.mem_image.mp hh₁ with ⟨s₁, _, rfl⟩
        rcases Finset.mem_image.mp hh₂ with ⟨s₂, _, rfl⟩
        exact hp_nonassoc s₁.1 s₁.2 s₂.1 s₂.2 (fun h => hne (by congr 1))
      · intro h hh; rcases Finset.mem_image.mp hh with ⟨s, _, rfl⟩; exact hp_q s.1 s.2
    omega
  -- Step 5: For every `s ∈ S_rem := S_rest \ S_z0`, construct `h_s ∈ K[Fin n_out]` with
  -- `Irreducible h_s`, `2 ≤ h_s.totalDegree`, pairwise non-associate, and `¬ (rename Sum.inl h_s, F).IsPrime`.
  let S_rem := S_rest \ S_z0
  -- For `s ∉ T₀`, transport `dehomog (H s)` into `K[Fin n_out]`.
  let liftOut : ∀ (s : Fin β), s ∉ T₀ → MvPolynomial (Fin n_out) K := fun s hs =>
    MvPolynomial.aeval (fun p : ιB =>
      if hp : p.1 ∉ T₀ then MvPolynomial.X (blockOutEquiv sz T₀ ⟨p, hp⟩) else 0) (dehomog (H s))
  have hdehomH_vars : ∀ s v, v ∈ (dehomog (H s)).vars → v.1 = s := by
    intro s v hv
    -- If `v ∈ (dehomog (H s)).vars`, then `some v ∈ (H s).vars`.
    have hmem_supp : ∃ d ∈ (dehomog (H s)).support, d v ≠ 0 := by
      rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.degrees_def] at hv
      suffices ∀ (S : Finset (ιB →₀ ℕ)), v ∈ S.sup Finsupp.toMultiset → ∃ d ∈ S, d v ≠ 0 from this _ hv
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a t hat ih =>
        rw [Finset.sup_insert]
        intro hm
        rcases Multiset.mem_union.mp hm with ha | ht
        · exact ⟨a, Finset.mem_insert_self a t, by
            have := Multiset.count_pos.mpr ha; rw [Finsupp.count_toMultiset] at this; omega⟩
        · rcases ih ht with ⟨d, hd, hdv⟩; exact ⟨d, Finset.mem_insert_of_mem hd, hdv⟩
    rcases hmem_supp with ⟨d, hd_supp, hdv⟩
    rw [MvPolynomial.mem_support_iff] at hd_supp
    conv_lhs at hd_supp => rw [(H s).as_sum, map_sum]
    rw [MvPolynomial.coeff_sum] at hd_supp
    obtain ⟨e, he_supp, he_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd_supp
    rw [dehomog_monomial, MvPolynomial.coeff_monomial] at he_ne
    split_ifs at he_ne with hcom
    · subst hcom
      have hev : e (some v) ≠ 0 := by simpa [Finsupp.comapDomain_apply] using hdv
      rcases hH_vars s (some v) (mem_vars_of_mem_support he_supp hev) with hno | ⟨j, hj⟩
      · exact absurd hno (Option.some_ne_none v)
      · rw [Option.some_injective _ hj]
    · exact absurd rfl he_ne
  have hliftOut_eq : ∀ (s : Fin β) (hs : s ∉ T₀),
      MvPolynomial.rename (Sum.inl : Fin n_out → Fin n_out ⊕ Fin n_in) (liftOut s hs) =
        blockSplitPoly sz T₀ (MvPolynomial.rename Sum.inl (dehomog (H s))) := by
    intro s hs
    change MvPolynomial.rename Sum.inl (liftOut s hs) =
      MvPolynomial.rename (blockSplitEquiv sz T₀) (MvPolynomial.rename Sum.inl (dehomog (H s)))
    have h1 : MvPolynomial.rename (Sum.inl : Fin n_out → Fin n_out ⊕ Fin n_in) (liftOut s hs) =
        MvPolynomial.aeval (fun p : ιB =>
          if hp : p.1 ∉ T₀ then MvPolynomial.X (Sum.inl (blockOutEquiv sz T₀ ⟨p, hp⟩)) else 0)
          (dehomog (H s)) := by
      dsimp only [liftOut]
      rw [← AlgHom.comp_apply]
      have hcomp : (MvPolynomial.rename (R := K) (Sum.inl : Fin n_out → Fin n_out ⊕ Fin n_in)).comp
          (MvPolynomial.aeval fun p : ιB =>
            if hp : p.1 ∉ T₀ then MvPolynomial.X (blockOutEquiv sz T₀ ⟨p, hp⟩) else 0) =
          MvPolynomial.aeval (fun p : ιB =>
            if hp : p.1 ∉ T₀ then MvPolynomial.X (Sum.inl (blockOutEquiv sz T₀ ⟨p, hp⟩)) else 0) := by
        apply MvPolynomial.algHom_ext
        intro p
        simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
        split_ifs <;> simp
      rw [hcomp]
    have h2 : MvPolynomial.rename (blockSplitEquiv (r' := 0) sz T₀)
        (MvPolynomial.rename Sum.inl (dehomog (H s))) =
        MvPolynomial.aeval (fun p : ιB => MvPolynomial.X (blockSplitEquiv (r' := 0) sz T₀ (Sum.inl p)))
          (dehomog (H s)) := by
      rw [MvPolynomial.rename_rename, MvPolynomial.rename_eq_aeval]
      rfl
    rw [h1, h2, MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq]
    refine Finset.sum_congr rfl fun e he => ?_
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_vars : p ∈ (dehomog (H s)).vars := mem_vars_of_mem_support he (Finsupp.mem_support_iff.mp hp)
    have hp_s : p.1 = s := hdehomH_vars s p hp_vars
    have hp_notin : p.1 ∉ T₀ := hp_s ▸ hs
    simp [hp_notin, blockSplitEquiv]
  have hliftOut_irred : ∀ (s : Fin β) (hs : s ∉ T₀),
      Irreducible (liftOut s hs) ∧ 2 ≤ (liftOut s hs).totalDegree := by
    intro s hs
    have hdehom_irred : Irreducible (dehomog (H s)) :=
      irreducible_dehomog hwA_z (fun v => (hwA_pos v).1) (hH_hom s) (hH_irred s) (hH_nz s)
    have hdehom_deg : 2 ≤ (dehomog (H s)).totalDegree :=
      two_le_totalDegree_dehomog hwA_z hwA_pos hd (hH_hom s) (hH_irred s).ne_zero (hH_nz s)
    have hren_eq := hliftOut_eq s hs
    have hren_irred : Irreducible (MvPolynomial.rename (Sum.inl : Fin n_out → Fin n_out ⊕ Fin n_in) (liftOut s hs)) := by
      rw [hren_eq]
      exact (MulEquiv.irreducible_iff (MvPolynomial.renameEquiv K (blockSplitEquiv sz T₀)).toMulEquiv).mpr
        ((MulEquiv.irreducible_iff (MvPolynomial.renameEquiv K e0).toMulEquiv).mpr hdehom_irred)
    have hren_deg : (MvPolynomial.rename (Sum.inl : Fin n_out → Fin n_out ⊕ Fin n_in) (liftOut s hs)).totalDegree =
        (dehomog (H s)).totalDegree := by
      rw [hren_eq]
      change (MvPolynomial.rename (blockSplitEquiv sz T₀) (MvPolynomial.rename e0 (dehomog (H s)))).totalDegree = _
      rw [totalDegree_rename_eq_of_inj (blockSplitEquiv sz T₀).injective,
        totalDegree_rename_eq_of_inj e0.injective]
    constructor
    · refine ⟨?_, ?_⟩
      · intro hu
        exact hren_irred.not_isUnit (hu.map (MvPolynomial.rename Sum.inl).toRingHom)
      · intro a b hab
        have hmap : MvPolynomial.rename (Sum.inl : Fin n_out → Fin n_out ⊕ Fin n_in) (liftOut s hs) =
            MvPolynomial.rename Sum.inl a * MvPolynomial.rename Sum.inl b := by rw [hab, map_mul]
        have hu_desc : ∀ x : MvPolynomial (Fin n_out) K,
            IsUnit (MvPolynomial.rename (Sum.inl : Fin n_out → Fin n_out ⊕ Fin n_in) x) → IsUnit x := by
          intro x hx
          rcases mvPoly_isUnit_iff_eq_C.mp hx with ⟨c, hc0, hcx⟩
          exact mvPoly_isUnit_iff_eq_C.mpr ⟨c, hc0, MvPolynomial.rename_injective Sum.inl Sum.inl_injective
            (by rw [hcx, MvPolynomial.rename_C])⟩
        rcases hren_irred.isUnit_or_isUnit hmap with ha | hb
        · exact Or.inl (hu_desc a ha)
        · exact Or.inr (hu_desc b hb)
    · rw [← totalDegree_rename_eq_of_inj (f := (Sum.inl : Fin n_out → Fin n_out ⊕ Fin n_in))
        Sum.inl_injective, hren_deg]
      exact hdehom_deg
  have hliftOut_vars : ∀ (s : Fin β) (hs : s ∉ T₀) (i : Fin n_out),
      i ∈ (liftOut s hs).vars → ((blockOutEquiv sz T₀).symm i).1.1 = s := by
    intro s hs i hi
    have hi_ren : Sum.inl i ∈ (MvPolynomial.rename (Sum.inl : Fin n_out → Fin n_out ⊕ Fin n_in) (liftOut s hs)).vars := by
      rw [vars_rename_eq_of_inj Sum.inl_injective]
      exact Finset.mem_image_of_mem Sum.inl hi
    rw [hliftOut_eq s hs] at hi_ren
    change Sum.inl i ∈ (MvPolynomial.rename (blockSplitEquiv sz T₀) (MvPolynomial.rename e0 (dehomog (H s)))).vars at hi_ren
    rw [vars_rename_eq_of_inj (blockSplitEquiv sz T₀).injective,
      vars_rename_eq_of_inj e0.injective] at hi_ren
    rcases Finset.mem_image.mp hi_ren with ⟨x, hx, hxeq⟩
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    have hpeq : (blockSplitEquiv (r' := 0) sz T₀).symm (Sum.inl i) = e0 p := by
      rw [← hxeq, Equiv.symm_apply_apply]
    simp only [blockSplitEquiv, Equiv.coe_fn_symm_mk, e0, Equiv.sumEmpty_symm_apply] at hpeq
    have hp_eq : ((blockOutEquiv sz T₀).symm i).1 = p := Sum.inl_injective hpeq
    rw [hp_eq]
    exact hdehomH_vars s p hp
  have hliftOut_nonassoc : ∀ s₁ (hs₁ : s₁ ∉ T₀) s₂ (hs₂ : s₂ ∉ T₀), s₁ ≠ s₂ →
      ¬ Associated (liftOut s₁ hs₁) (liftOut s₂ hs₂) := by
    intro s₁ hs₁ s₂ hs₂ hne hassoc
    have hne_vars : (liftOut s₁ hs₁).vars.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hdeg0 : (liftOut s₁ hs₁).totalDegree = 0 := by
        rw [MvPolynomial.totalDegree]
        refine Nat.eq_zero_of_le_zero (Finset.sup_le fun e he => ?_)
        rw [Finsupp.sum]
        refine Nat.le_of_eq (Finset.sum_eq_zero fun v hv => ?_)
        have hv_vars : v ∈ (liftOut s₁ hs₁).vars := mem_vars_of_mem_support he (Finsupp.mem_support_iff.mp hv)
        rw [hemp] at hv_vars; simp at hv_vars
      have := (hliftOut_irred s₁ hs₁).2
      omega
    obtain ⟨i, hi⟩ := hne_vars
    have hi2 : i ∈ (liftOut s₂ hs₂).vars :=
      vars_subset_of_dvd (hliftOut_irred s₂ hs₂).1.ne_zero hassoc.dvd hi
    exact hne ((hliftOut_vars s₁ hs₁ i hi).symm.trans (hliftOut_vars s₂ hs₂ i hi2))
  have hrem_np : ∀ s (hs : s ∈ S_rem),
      let hs_out : s ∉ T₀ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hs).1).2
      ¬ (Ideal.span ({MvPolynomial.rename Sum.inl (liftOut s hs_out), F} : Set _)).IsPrime := by
    intro s hs
    dsimp only
    have hs_rest : s ∈ S_rest := (Finset.mem_sdiff.mp hs).1
    have hs_a : s ∈ S_a := (Finset.mem_sdiff.mp hs_rest).1
    have hs_out : s ∉ T₀ := (Finset.mem_sdiff.mp hs_rest).2
    have hs_notz0 : s ∉ S_z0 := (Finset.mem_sdiff.mp hs).2
    have hcop : ∀ p : MvPolynomial ιB K, Irreducible p → p ∣ evalZ0 (H s) → ¬ p ∣ evalZ0 q := by
      intro p hp hH0 hq0
      apply hs_notz0
      exact Finset.mem_filter.mpr ⟨hs_rest, p, hp, hH0, hq0⟩
    have hnp_dehom : ¬ (Ideal.span ({dehomog (H s), q₁} : Set _)).IsPrime := fun hp₁ =>
      hS_a s hs_a (isPrime_span_pair_of_dehomog_isPrime hwA_z (hH_hom s) hq_hom (hH_nz s) hcop hp₁)
    intro hpF
    apply hnp_dehom
    let φ : MvPolynomial ιB K ≃+* MvPolynomial (Fin n_out ⊕ Fin n_in) K :=
      (MvPolynomial.renameEquiv K e0).toRingEquiv.trans
        (MvPolynomial.renameEquiv K (blockSplitEquiv sz T₀)).toRingEquiv
    have hcomap : Ideal.comap φ.toRingHom
        (Ideal.span ({MvPolynomial.rename Sum.inl (liftOut s hs_out), F} : Set _)) =
        Ideal.span ({dehomog (H s), q₁} : Set _) := by
      ext x
      rw [Ideal.mem_comap, Ideal.mem_span_pair, Ideal.mem_span_pair]
      have hφH : φ (dehomog (H s)) = MvPolynomial.rename Sum.inl (liftOut s hs_out) :=
        (hliftOut_eq s hs_out).symm
      have hφq : φ q₁ = F := rfl
      constructor
      · rintro ⟨a, b, hab⟩
        refine ⟨φ.symm a, φ.symm b, ?_⟩
        apply φ.injective
        rw [map_add, map_mul, map_mul, φ.apply_symm_apply, φ.apply_symm_apply, hφH, hφq]
        exact hab
      · rintro ⟨a, b, rfl⟩
        refine ⟨φ a, φ b, ?_⟩
        change φ a * MvPolynomial.rename Sum.inl (liftOut s hs_out) + φ b * F =
          φ (a * dehomog (H s) + b * q₁)
        rw [map_add, map_mul, map_mul, hφH, hφq]
    rw [← hcomap]
    exact Ideal.comap_isPrime φ.toRingHom _
  -- Step 6: Split on `vdeg := (toFieldPoly (algebraMap ...) F).totalDegree ∈ {1, 2}`.
  set F_u : MvPolynomial (Fin n_in) (MvPolynomial (Fin n_out) K) :=
    (MvPolynomial.sumAlgEquiv K (Fin n_in) (Fin n_out)) (MvPolynomial.rename (Equiv.sumComm _ _) F)
  let K_frac := FractionRing (MvPolynomial (Fin n_out) K)
  set F_frac : MvPolynomial (Fin n_in) K_frac :=
    toFieldPoly (F := K_frac) (algebraMap (MvPolynomial (Fin n_out) K) K_frac) F
  have hF_frac_eq : F_frac = MvPolynomial.map (algebraMap (MvPolynomial (Fin n_out) K) K_frac) F_u :=
    toFieldPoly_eq_map_sumEquiv _ F
  have hvdeg_le : F_frac.totalDegree ≤ 2 := by
    rw [hF_frac_eq, MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro α hα
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hα
    have hne : F_u.coeff α ≠ 0 := fun h0 => hα (by rw [h0, map_zero])
    have hle : (F_u.coeff α).totalDegree + α.sum (fun _ k => k) ≤ F.totalDegree :=
      totalDegree_coeff_sumAlgEquiv_add_le F α hne
    omega
  have hvdeg_ge : 1 ≤ F_frac.totalDegree := by
    have hp_in_T₀ : p_init.1 ∈ T₀ := hT₀_sub (Finset.mem_singleton_self s_init)
    let j_init : Fin n_in := blockInEquiv (r' := 0) sz T₀ (Sum.inl ⟨p_init, hp_in_T₀⟩)
    have hj_vars : Sum.inr j_init ∈ F.vars := by
      change Sum.inr j_init ∈ (MvPolynomial.rename (blockSplitEquiv sz T₀) q₁').vars
      rw [vars_rename_eq_of_inj (blockSplitEquiv sz T₀).injective]
      refine Finset.mem_image.mpr ⟨Sum.inl p_init, ?_, ?_⟩
      · rw [hq₁'_eq, vars_rename_eq_of_inj e0.injective]
        exact Finset.mem_image_of_mem e0 hp_init
      · simp [blockSplitEquiv, hp_in_T₀, j_init]
    have hmem_supp : ∃ d ∈ F.support, d (Sum.inr j_init) ≠ 0 := by
      rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.degrees_def] at hj_vars
      suffices ∀ (S : Finset (Fin n_out ⊕ Fin n_in →₀ ℕ)), Sum.inr j_init ∈ S.sup Finsupp.toMultiset →
          ∃ d ∈ S, d (Sum.inr j_init) ≠ 0 from this _ hj_vars
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a t hat ih =>
        rw [Finset.sup_insert]
        intro hm
        rcases Multiset.mem_union.mp hm with ha | ht
        · exact ⟨a, Finset.mem_insert_self a t, by
            have := Multiset.count_pos.mpr ha; rw [Finsupp.count_toMultiset] at this; omega⟩
        · rcases ih ht with ⟨d, hd, hdj⟩; exact ⟨d, Finset.mem_insert_of_mem hd, hdj⟩
    rcases hmem_supp with ⟨d, hd_supp, hdj⟩
    let α := d.comapDomain Sum.inr Sum.inr_injective.injOn
    let e := d.comapDomain Sum.inl Sum.inl_injective.injOn
    have hd_split : e.mapDomain (Sum.inl : Fin n_out → Fin n_out ⊕ Fin n_in) +
        α.mapDomain (Sum.inr : Fin n_in → Fin n_out ⊕ Fin n_in) = d := by
      ext x
      cases x with
      | inl i =>
        have hnr : (α.mapDomain (Sum.inr : Fin n_in → Fin n_out ⊕ Fin n_in)) (Sum.inl i) = 0 :=
          Finsupp.mapDomain_of_notMem_range α (Sum.inl i) (by simp)
        simp only [Finsupp.add_apply, mapDomain_apply_inj Sum.inl_injective, hnr, add_zero, e,
          Finsupp.comapDomain_apply]
      | inr j =>
        have hnr : (e.mapDomain (Sum.inl : Fin n_out → Fin n_out ⊕ Fin n_in)) (Sum.inr j) = 0 :=
          Finsupp.mapDomain_of_notMem_range e (Sum.inr j) (by simp)
        simp only [Finsupp.add_apply, mapDomain_apply_inj Sum.inr_injective, hnr, zero_add, α,
          Finsupp.comapDomain_apply]
    have hFu_ne : F_u.coeff α ≠ 0 := by
      intro h0
      have hc0 : (F_u.coeff α).coeff e = 0 := by rw [h0]; simp
      rw [coeff_sumAlgEquiv_rename_sumComm, hd_split] at hc0
      exact MvPolynomial.mem_support_iff.mp hd_supp hc0
    have hα_mem : α ∈ F_frac.support := by
      rw [hF_frac_eq, MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
      intro h0
      exact hFu_ne (IsFractionRing.injective (MvPolynomial (Fin n_out) K) K_frac (by rw [h0, map_zero]))
    have hα_pos : 1 ≤ α.sum (fun _ k => k) := by
      have h1 : 1 ≤ α j_init := Nat.one_le_iff_ne_zero.mpr (by simpa [α, Finsupp.comapDomain_apply] using hdj)
      have hle : α j_init ≤ α.sum (fun _ k => k) := by
        rw [Finsupp.sum]
        exact Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr (by omega))
      omega
    exact le_trans hα_pos (Finset.le_sup (f := fun s : Fin n_in →₀ ℕ => s.sum fun _ k => k) hα_mem)
  -- Split on `F_frac.totalDegree = 2` vs `F_frac.totalDegree = 1`.
  have hS_rem_card : S_rem.card ≤ 4 := by
    rcases (by omega : F_frac.totalDegree = 2 ∨ F_frac.totalDegree = 1) with hvdeg2 | hvdeg1
    · let H_set : Finset (MvPolynomial (Fin n_out) K) :=
        S_rem.attach.image fun s => liftOut s.1 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp s.2).1).2
      have hinj : Function.Injective (fun s : {x // x ∈ S_rem} =>
          liftOut s.1 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp s.2).1).2) := by
        intro a b hab
        by_contra hne
        dsimp only at hab
        exact hliftOut_nonassoc a.1 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp a.2).1).2
          b.1 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp b.2).1).2
          (fun h => hne (Subtype.ext h)) (by rw [hab])
      have hcard_eq : H_set.card = S_rem.card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
      have hbound : H_set.card ≤ 4 := by
        refine bound_H_set_vdeg2 F hF_deg hvdeg2 hF_abs H_set ?_ ?_ ?_
        · intro h hh
          rcases Finset.mem_image.mp hh with ⟨s, _, rfl⟩
          exact hliftOut_irred s.1 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp s.2).1).2
        · intro h₁ hh₁ h₂ hh₂ hne
          rcases Finset.mem_image.mp hh₁ with ⟨s₁, _, rfl⟩
          rcases Finset.mem_image.mp hh₂ with ⟨s₂, _, rfl⟩
          exact hliftOut_nonassoc s₁.1 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp s₁.2).1).2
            s₂.1 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp s₂.2).1).2 (fun h => by
            have hs_eq : s₁ = s₂ := Subtype.ext h
            subst hs_eq; exact hne rfl)
        · intro h hh; rcases Finset.mem_image.mp hh with ⟨s, _, rfl⟩; exact hrem_np s.1 s.2
      omega
    · have hF_not_out : ∃ j : Fin n_in, Sum.inr j ∈ F.vars := by
        have hp_in_T₀ : p_init.1 ∈ T₀ := hT₀_sub (Finset.mem_singleton_self s_init)
        refine ⟨blockInEquiv (r' := 0) sz T₀ (Sum.inl ⟨p_init, hp_in_T₀⟩), ?_⟩
        change _ ∈ (MvPolynomial.rename (blockSplitEquiv sz T₀) q₁').vars
        rw [vars_rename_eq_of_inj (blockSplitEquiv sz T₀).injective]
        refine Finset.mem_image.mpr ⟨Sum.inl p_init, ?_, ?_⟩
        · rw [hq₁'_eq, vars_rename_eq_of_inj e0.injective]
          exact Finset.mem_image_of_mem e0 hp_init
        · simp [blockSplitEquiv, hp_in_T₀]
      exact bound_S_rem_vdeg1 F hF_deg hF_irred hF_not_out hvdeg1
        (fun i => ((blockOutEquiv sz T₀).symm i).1.1) S_rem
        (fun s hs => liftOut s (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hs).1).2)
        (fun s hs => hliftOut_irred s (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hs).1).2)
        (fun s hs => hliftOut_vars s (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hs).1).2)
        (fun s₁ hs₁ s₂ hs₂ hne => hliftOut_nonassoc s₁ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hs₁).1).2
          s₂ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hs₂).1).2 hne)
        (fun s hs => hrem_np s hs)
  -- Combine `S_a.card ≤ T₀.card + S_z0.card + S_rem.card ≤ 2 + 2 + 4 = 8 ≤ 9`.
  have hS_a_split : S_a.card ≤ T₀.card + S_rest.card := by
    have hsub : S_a ⊆ T₀ ∪ S_rest := by
      intro s hs; by_cases ht : s ∈ T₀
      · exact Finset.mem_union_left _ ht
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hs, ht⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hS_rest_split : S_rest.card ≤ S_z0.card + S_rem.card := by
    have hsub : S_rest ⊆ S_z0 ∪ S_rem := by
      intro s hs; by_cases hz : s ∈ S_z0
      · exact Finset.mem_union_left _ hz
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hs, hz⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  omega

end FactorBounds

/-! ## 3. Main Theorem (`disjoint_block_nonprime_SII`) -/

/-- Helper for Step 3 of `disjoint_block_nonprime_SII`: for `s ∈ S_II`, `dnpPolyRs` has a bad
factor in `F₁`. -/
private lemma exists_mem_badFor_of_S_II {K : Type} [Field K]
    {β d r : ℕ}
    (sz : Fin β → ℕ)
    (wA : Option (Σ s : Fin β, Fin (sz s)) → ℕ)
    (H : Fin β → MvPolynomial (Option (Σ s : Fin β, Fin (sz s))) K)
    (hH_hom : ∀ s, (H s).IsWeightedHomogeneous wA d)
    (hH_irred : ∀ s, Irreducible (H s))
    (P : MvPolynomial (Option (Σ s : Fin β, Fin (sz s)) ⊕ Fin r) K)
    {w₁ : ℕ} (hw₁_lt : w₁ < d)
    (F₁ : Multiset (MvPolynomial (Option (Σ s : Fin β, Fin (sz s))) K))
    (hF₁_assoc : Associated F₁.prod
      (MonomialOrder.degLex.leadingCoeff
        ((MvPolynomial.sumAlgEquiv K (Fin r) (Option (Σ s : Fin β, Fin (sz s))))
          (MvPolynomial.rename (Equiv.sumComm _ _) P))))
    (hf₁_hom : (MonomialOrder.degLex.leadingCoeff
        ((MvPolynomial.sumAlgEquiv K (Fin r) (Option (Σ s : Fin β, Fin (sz s))))
          (MvPolynomial.rename (Equiv.sumComm _ _) P))).IsWeightedHomogeneous wA w₁)
    (hf₁_ne : MonomialOrder.degLex.leadingCoeff
        ((MvPolynomial.sumAlgEquiv K (Fin r) (Option (Σ s : Fin β, Fin (sz s))))
          (MvPolynomial.rename (Equiv.sumComm _ _) P)) ≠ 0)
    (s : Fin β)
    (hnp : ¬ (Ideal.span ({MvPolynomial.rename Sum.inl (H s), P} : Set _)).IsPrime)
    (hirr : Irreducible (dnpPolyKs sz H hH_irred P s)) :
    ∃ q ∈ F₁, BadFor sz H P q s := by
  classical
  let ιB := Σ s : Fin β, Fin (sz s)
  let ιA := Option ιB
  set P_A : MvPolynomial (Fin r) (MvPolynomial ιA K) :=
    (MvPolynomial.sumAlgEquiv K (Fin r) ιA) (MvPolynomial.rename (Equiv.sumComm ιA (Fin r)) P)
  set f₁ : MvPolynomial ιA K := MonomialOrder.degLex.leadingCoeff P_A
  let R_s := MvPolynomial ιA K ⧸ Ideal.span ({H s} : Set _)
  have hHs_prime : (Ideal.span ({H s} : Set _)).IsPrime :=
    (Ideal.span_singleton_prime (hH_irred s).ne_zero).mpr (hH_irred s).prime
  haveI : IsDomain R_s := Ideal.Quotient.isDomain _
  let π_s := Ideal.Quotient.mk (Ideal.span ({H s} : Set _))
  have hπf₁_ne : π_s f₁ ≠ 0 := by
    intro h0
    have hdvd : H s ∣ f₁ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    exact not_dvd_of_lt_weight (hH_hom s) hf₁_hom hf₁_ne hw₁_lt hdvd
  have hnp_Rs : ¬ (Ideal.span ({dnpPolyRs sz H P s} : Set _)).IsPrime :=
    mt (isPrime_span_pair_splitQuotMap (H s) P).mpr hnp
  have hp_ne : dnpPolyRs sz H P s ≠ 0 := by
    intro h0
    have hlc := (degLex_map_eq π_s P_A hπf₁_ne).2
    change MonomialOrder.degLex.leadingCoeff (dnpPolyRs sz H P s) = π_s f₁ at hlc
    rw [h0, MonomialOrder.leadingCoeff_zero] at hlc
    exact hπf₁_ne hlc.symm
  obtain ⟨k, g, hdvd_k, hndvd⟩ :=
    exists_dvd_C_leadingCoeff_pow_not_dvd hp_ne hnp_Rs hirr
  have hlc_eq : MonomialOrder.degLex.leadingCoeff (dnpPolyRs sz H P s) = π_s f₁ :=
    (degLex_map_eq π_s P_A hπf₁_ne).2
  rw [hlc_eq] at hdvd_k
  rcases hF₁_assoc with ⟨u, hu⟩
  have hdvd_F₁ : dnpPolyRs sz H P s ∣
      MvPolynomial.C (π_s (k • F₁).prod) * (MvPolynomial.C (π_s (u.1 ^ k)) * g) := by
    rw [Multiset.prod_nsmul, ← mul_assoc, ← map_mul, ← map_mul, ← mul_pow, hu]
    exact hdvd_k
  have hndvd_u : ¬ dnpPolyRs sz H P s ∣ MvPolynomial.C (π_s (u.1 ^ k)) * g := by
    intro h
    apply hndvd
    have hu_inv : MvPolynomial.C (π_s ((u⁻¹ : (MvPolynomial ιA K)ˣ).1 ^ k)) *
        (MvPolynomial.C (π_s (u.1 ^ k)) * g) = g := by
      rw [← mul_assoc, ← map_mul, ← map_mul, ← mul_pow, Units.inv_mul, one_pow, map_one, map_one, one_mul]
    rw [← hu_inv]
    exact dvd_mul_of_dvd_right h _
  obtain ⟨q, hq_mem, g', h1, h2⟩ := exists_mem_bad_of_dvd_prod π_s hdvd_F₁ hndvd_u
  exact ⟨q, Multiset.mem_of_mem_nsmul hq_mem, g', h1, h2⟩

/-- **Theorem 6.6, Part 1 (`S_II` Bound for `2 ≤ d ≤ 3`)**: At most `22` indices `s ∈ S_II`
have `P` irreducible in `K_s[y]` while `(H_s, P)A[y]` is not prime. -/
theorem disjoint_block_nonprime_SII {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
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
    (S_II : Finset (Fin β))
    (hS_II_np : ∀ s ∈ S_II,
      ¬ (Ideal.span ({MvPolynomial.rename Sum.inl (H s), P} : Set _)).IsPrime)
    (hS_II_irr : ∀ s ∈ S_II, Irreducible (dnpPolyKs sz H hH_irred P s)) :
    S_II.card ≤ 22 := by
  classical
  let ιB := Σ s : Fin β, Fin (sz s)
  let ιA := Option ιB
  set P_A : MvPolynomial (Fin r) (MvPolynomial ιA K) :=
    (MvPolynomial.sumAlgEquiv K (Fin r) ιA) (MvPolynomial.rename (Equiv.sumComm ιA (Fin r)) P)
  -- Step 1: `P_A` has positive `y`-degree, so its `degLex`-leading coefficient `f₁` is nonzero and
  -- weighted-homogeneous of weight `w₁ ≤ m - 1 ≤ d - 1 ≤ 2`.
  have hP_A_pos : ∃ α ∈ P_A.support, α ≠ 0 := by
    rcases hP_notA with ⟨j, hj⟩
    have hmem_supp : ∃ d ∈ P.support, d (Sum.inr j) ≠ 0 := by
      rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.degrees_def] at hj
      suffices ∀ (S : Finset (ιA ⊕ Fin r →₀ ℕ)), Sum.inr j ∈ S.sup Finsupp.toMultiset →
          ∃ d ∈ S, d (Sum.inr j) ≠ 0 from this _ hj
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a t hat ih =>
        rw [Finset.sup_insert]
        intro hm
        rcases Multiset.mem_union.mp hm with ha | ht
        · exact ⟨a, Finset.mem_insert_self a t, by
            have := Multiset.count_pos.mpr ha; rw [Finsupp.count_toMultiset] at this; omega⟩
        · rcases ih ht with ⟨d, hd, hdj⟩; exact ⟨d, Finset.mem_insert_of_mem hd, hdj⟩
    rcases hmem_supp with ⟨d₀, hd₀_supp, hd₀_j⟩
    let α := d₀.comapDomain Sum.inr Sum.inr_injective.injOn
    let e := d₀.comapDomain Sum.inl Sum.inl_injective.injOn
    have hd₀_split : e.mapDomain (Sum.inl : ιA → ιA ⊕ Fin r) +
        α.mapDomain (Sum.inr : Fin r → ιA ⊕ Fin r) = d₀ := by
      ext x
      cases x with
      | inl a =>
        have hnr : (α.mapDomain (Sum.inr : Fin r → ιA ⊕ Fin r)) (Sum.inl a) = 0 :=
          Finsupp.mapDomain_of_notMem_range α (Sum.inl a) (by simp)
        simp only [Finsupp.add_apply, mapDomain_apply_inj Sum.inl_injective, hnr, add_zero, e,
          Finsupp.comapDomain_apply]
      | inr b =>
        have hnr : (e.mapDomain (Sum.inl : ιA → ιA ⊕ Fin r)) (Sum.inr b) = 0 :=
          Finsupp.mapDomain_of_notMem_range e (Sum.inr b) (by simp)
        simp only [Finsupp.add_apply, mapDomain_apply_inj Sum.inr_injective, hnr, zero_add, α,
          Finsupp.comapDomain_apply]
    refine ⟨α, ?_, ?_⟩
    · rw [MvPolynomial.mem_support_iff]
      intro h0
      have hc0 : (P_A.coeff α).coeff e = 0 := by rw [h0]; simp
      rw [coeff_sumAlgEquiv_rename_sumComm, hd₀_split] at hc0
      exact MvPolynomial.mem_support_iff.mp hd₀_supp hc0
    · intro hα0
      have : α j = 0 := by rw [hα0]; rfl
      simp only [α, Finsupp.comapDomain_apply] at this
      exact hd₀_j this
  have hP_A_ne : P_A ≠ 0 := by
    rcases hP_A_pos with ⟨α, hα, _⟩
    exact MvPolynomial.support_nonempty.mp ⟨α, hα⟩
  set α_top := MonomialOrder.degLex.degree P_A
  set f₁ : MvPolynomial ιA K := MonomialOrder.degLex.leadingCoeff P_A
  have hf₁_ne : f₁ ≠ 0 := MonomialOrder.degLex.leadingCoeff_ne_zero_iff.mpr hP_A_ne
  have hα_top_ne : α_top ≠ 0 := by
    rcases hP_A_pos with ⟨α, hα, hα_ne⟩
    have hle := MonomialOrder.degLex.le_degree hα
    have hα_pos : 0 < α.sum (fun _ k => k) := by
      obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hα_ne
      have h1 : 0 < α j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
      have hle' : α j ≤ α.sum (fun _ k => k) := by
        rw [Finsupp.sum]
        exact Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) hj
      omega
    have hsum_le : α.sum (fun _ k => k) ≤ α_top.sum (fun _ k => k) := degLex_sum_le_of_le hle
    intro h0; rw [h0, Finsupp.sum_zero_index] at hsum_le; omega
  have hwy_top_pos : 1 ≤ Finsupp.weight wy α_top := by
    obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hα_top_ne
    have h1 : 1 ≤ α_top j * wy j := Nat.mul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)) (hwy_pos j).1
    have hle : α_top j * wy j ≤ Finsupp.weight wy α_top := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      exact Finset.single_le_sum (f := fun i => α_top i • wy i) (fun _ _ => Nat.zero_le _) hj
    omega
  have hf₁_hom : f₁.IsWeightedHomogeneous wA (m - Finsupp.weight wy α_top) :=
    (isWeightedHomog_coeff_sumAlgEquiv hP_hom α_top).1
  set w₁ := m - Finsupp.weight wy α_top
  have hw₁_le : w₁ ≤ d - 1 := by omega
  -- Step 2: Factor `f₁` in the UFD `K[ιA]` into `F₁` (`F₁.card ≤ w₁ ≤ 2`).
  letI : StrongNormalizationMonoid (MvPolynomial ιA K) := UniqueFactorizationMonoid.strongNormalizationMonoid
  letI : NormalizedGCDMonoid (MvPolynomial ιA K) := UniqueFactorizationMonoid.toNormalizedGCDMonoid _
  let F₁ := UniqueFactorizationMonoid.normalizedFactors f₁
  have hF₁_assoc : Associated F₁.prod f₁ := UniqueFactorizationMonoid.prod_normalizedFactors hf₁_ne
  have hF₁_irred : ∀ q ∈ F₁, Irreducible q := fun q hq =>
    UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq
  have hF₁_card : F₁.card ≤ 2 :=
    le_trans (card_factors_le_weight (fun v => (hwA_pos v).1) hf₁_hom hf₁_ne F₁ hF₁_irred hF₁_assoc)
      (by omega)
  -- Step 3: Every `s ∈ S_II` satisfies `BadFor sz H P q s` for some `q ∈ F₁`.
  have hS_II_cover : S_II ⊆ F₁.toFinset.biUnion (fun q => S_II.filter (BadFor sz H P q)) := by
    intro s hs
    obtain ⟨q, hq_F₁, hbad⟩ := exists_mem_badFor_of_S_II sz wA H hH_hom hH_irred P (by omega)
      F₁ hF₁_assoc hf₁_hom hf₁_ne s (hS_II_np s hs) (hS_II_irr s hs)
    exact Finset.mem_biUnion.mpr ⟨q, Multiset.mem_toFinset.mpr hq_F₁, Finset.mem_filter.mpr ⟨hs, hbad⟩⟩
  -- Step 4: Bound `(S_II.filter (BadFor sz H P q)).card ≤ 11` for each `q ∈ F₁`.
  have hS_q_bound : ∀ q ∈ F₁.toFinset, (S_II.filter (BadFor sz H P q)).card ≤ 11 := by
    intro q hq_fin
    have hq_F₁ : q ∈ F₁ := Multiset.mem_toFinset.mp hq_fin
    have hq_irred : Irreducible q := hF₁_irred q hq_F₁
    have hq_dvd_f₁ : q ∣ f₁ := dvd_trans (Multiset.dvd_prod hq_F₁) hF₁_assoc.dvd
    obtain ⟨w_q, hwq_le, hq_hom⟩ := isWeightedHomogeneous_of_dvd hf₁_hom hf₁_ne hq_dvd_f₁
    set S_q := S_II.filter (BadFor sz H P q)
    have hS_q : ∀ s ∈ S_q, BadFor sz H P q s := fun s hs => (Finset.mem_filter.mp hs).2
    by_cases hq_z : Associated q (MvPolynomial.X none)
    · exact bound_S_q_case1 hd hd3 hmd sz wA hwA_z hwA_pos wy H hH_hom hH_irred hH_nz hH_vars
        P hP_hom hP_irred hP_notA q hq_z S_q hS_q
    · -- Case 2: `¬ Associated q (X none)`. Split `S_q ⊆ S_q_a ∪ S_q_b`.
      obtain ⟨α₂, hα₂⟩ := exists_coeff_not_dvd_of_irred hP_irred hP_notA hq_irred
      set f₂ : MvPolynomial ιA K := P_A.coeff α₂
      have hf₂_hom : f₂.IsWeightedHomogeneous wA (m - Finsupp.weight wy α₂) :=
        (isWeightedHomog_coeff_sumAlgEquiv hP_hom α₂).1
      let S_q_a := S_q.filter (fun s => ¬ (Ideal.span ({H s, q} : Set _)).IsPrime)
      let S_q_b := S_q.filter (fun s => (Ideal.span ({H s, q} : Set _)).IsPrime ∧
        f₂ ∈ Ideal.span ({H s, q} : Set _))
      have hsplit : S_q ⊆ S_q_a ∪ S_q_b := by
        intro s hs
        by_cases hp : (Ideal.span ({H s, q} : Set _)).IsPrime
        · apply Finset.mem_union_right
          refine Finset.mem_filter.mpr ⟨hs, hp, ?_⟩
          by_contra hf₂_not
          obtain ⟨g, ⟨Q, hQ⟩, hndvd⟩ := hS_q s hs
          let R_s := MvPolynomial ιA K ⧸ Ideal.span ({H s} : Set _)
          have hHs_prime : (Ideal.span ({H s} : Set _)).IsPrime :=
            (Ideal.span_singleton_prime (hH_irred s).ne_zero).mpr (hH_irred s).prime
          haveI : IsDomain R_s := Ideal.Quotient.isDomain _
          let π_s := Ideal.Quotient.mk (Ideal.span ({H s} : Set _))
          obtain ⟨gL, rfl⟩ := MvPolynomial.map_surjective π_s Ideal.Quotient.mk_surjective g
          obtain ⟨QL, rfl⟩ := MvPolynomial.map_surjective π_s Ideal.Quotient.mk_surjective Q
          have hdiff0 : MvPolynomial.map π_s (MvPolynomial.C q * gL - P_A * QL) = 0 := by
            rw [map_sub, map_mul, map_mul, MvPolynomial.map_C]
            change MvPolynomial.C (π_s q) * MvPolynomial.map π_s gL -
              dnpPolyRs sz H P s * MvPolynomial.map π_s QL = 0
            rw [hQ, sub_self]
          have hQL_mem : ∀ α : Fin r →₀ ℕ, QL.coeff α ∈ Ideal.span ({H s, q} : Set _) := by
            haveI : IsDomain (MvPolynomial ιA K ⧸ Ideal.span ({H s, q} : Set _)) :=
              Ideal.Quotient.isDomain _
            let mk_hq := Ideal.Quotient.mk (Ideal.span ({H s, q} : Set _))
            have hprod0 : MvPolynomial.map mk_hq P_A * MvPolynomial.map mk_hq QL = 0 := by
              rw [← map_mul]
              apply MvPolynomial.ext
              intro α
              rw [MvPolynomial.coeff_map]
              simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
              rw [Ideal.Quotient.eq_zero_iff_mem]
              have hc0 : (MvPolynomial.map π_s (MvPolynomial.C q * gL - P_A * QL)).coeff α = 0 := by
                rw [hdiff0]; simp
              rw [MvPolynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] at hc0
              have hc_hq : (MvPolynomial.C q * gL - P_A * QL).coeff α ∈ Ideal.span ({H s, q} : Set _) :=
                Ideal.span_mono (by intro x hx; simp at hx; simp [hx]) hc0
              have hq_mem : (MvPolynomial.C q * gL).coeff α ∈ Ideal.span ({H s, q} : Set _) := by
                rw [MvPolynomial.coeff_C_mul]
                exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
              have hsub := Ideal.sub_mem _ hq_mem hc_hq
              have heq : (MvPolynomial.C q * gL).coeff α - (MvPolynomial.C q * gL - P_A * QL).coeff α =
                  (P_A * QL).coeff α := by
                rw [MvPolynomial.coeff_sub]; ring
              rwa [heq] at hsub
            have hPA_ne : MvPolynomial.map mk_hq P_A ≠ 0 := by
              intro h0
              have hc : (MvPolynomial.map mk_hq P_A).coeff α₂ = 0 := by rw [h0]; simp
              rw [MvPolynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] at hc
              exact hf₂_not hc
            have hQL0 : MvPolynomial.map mk_hq QL = 0 := (mul_eq_zero.mp hprod0).resolve_left hPA_ne
            intro α
            have hc : (MvPolynomial.map mk_hq QL).coeff α = 0 := by rw [hQL0]; simp
            rwa [MvPolynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem] at hc
          have hQ_dvd : ∀ α : Fin r →₀ ℕ, π_s q ∣ (MvPolynomial.map π_s QL).coeff α := by
            intro α
            rw [MvPolynomial.coeff_map]
            rcases Ideal.mem_span_pair.mp (hQL_mem α) with ⟨u, v, huv⟩
            refine ⟨π_s v, ?_⟩
            rw [← huv, map_add, map_mul, map_mul]
            have hh0 : π_s (H s) = 0 :=
              Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton (H s)))
            rw [hh0, mul_zero, zero_add, mul_comm]
          choose qF hqF using hQ_dvd
          let Q₁ : MvPolynomial (Fin r) R_s :=
            ∑ α ∈ (MvPolynomial.map π_s QL).support, MvPolynomial.monomial α (qF α)
          have hQ_eq : MvPolynomial.map π_s QL = MvPolynomial.C (π_s q) * Q₁ := by
            apply MvPolynomial.ext
            intro α
            rw [MvPolynomial.coeff_C_mul]
            simp only [Q₁, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
              MvPolynomial.mem_support_iff]
            split_ifs with hne
            · exact hqF α
            · rw [not_not.mp hne, mul_zero]
          rw [hQ_eq] at hQ
          have hπq_ne : π_s q ≠ 0 := by
            intro h0
            have hdvd : H s ∣ q := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
            exact not_dvd_of_lt_weight (hH_hom s) hq_hom hq_irred.ne_zero (by omega) hdvd
          have hg_eq : MvPolynomial.map π_s gL = dnpPolyRs sz H P s * Q₁ := by
            apply mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr hπq_ne)
            rw [hQ]; ring
          exact hndvd ⟨Q₁, hg_eq⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, hp⟩)
      have hSb_card : S_q_b.card ≤ 2 :=
        bound_S_q_b hd (by omega) sz wA hwA_pos H hH_hom hH_nz hH_vars q f₂ hq_hom hq_irred hq_z
          hf₂_hom hα₂ S_q_b (fun s hs => (Finset.mem_filter.mp hs).2.2)
      have hSa_card : S_q_a.card ≤ 9 := by
        by_cases hv : ∃ v₀ ∈ q.vars, wA v₀ = w_q
        · exact bound_S_q_a_subA sz wA hwA_z hwA_pos H hH_irred hH_vars q hq_hom hq_irred hq_z hv
            S_q_a (fun s hs => (Finset.mem_filter.mp hs).2)
        · push Not at hv
          have hlt : ∀ v ∈ q.vars, wA v < w_q := by
            intro v hv_mem
            have hne := hv v hv_mem
            -- `v ∈ q.vars` implies `wA v ≤ w_q`.
            have hmem_supp : ∃ e ∈ q.support, e v ≠ 0 := by
              rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.degrees_def] at hv_mem
              suffices ∀ (S : Finset (ιA →₀ ℕ)), v ∈ S.sup Finsupp.toMultiset →
                  ∃ e ∈ S, e v ≠ 0 from this _ hv_mem
              intro S
              induction S using Finset.induction_on with
              | empty => simp
              | @insert a t hat ih =>
                rw [Finset.sup_insert]
                intro hm
                rcases Multiset.mem_union.mp hm with ha | ht
                · exact ⟨a, Finset.mem_insert_self a t, by
                    have := Multiset.count_pos.mpr ha; rw [Finsupp.count_toMultiset] at this; omega⟩
                · rcases ih ht with ⟨e, he, hev⟩; exact ⟨e, Finset.mem_insert_of_mem he, hev⟩
            rcases hmem_supp with ⟨e, he, hev⟩
            have hwe : Finsupp.weight wA e = w_q := hq_hom (MvPolynomial.mem_support_iff.mp he)
            have hle : e v * wA v ≤ Finsupp.weight wA e := by
              rw [Finsupp.weight_apply, Finsupp.sum]
              exact Finset.single_le_sum (f := fun i => e i • wA i) (fun _ _ => Nat.zero_le _)
                (Finsupp.mem_support_iff.mpr hev)
            have hpos : 1 ≤ e v := Nat.one_le_iff_ne_zero.mpr hev
            have hle' : wA v ≤ w_q := by nlinarith
            omega
          exact bound_S_q_a_subB hd hd3 (by omega) sz wA hwA_z hwA_pos H hH_hom hH_irred hH_nz hH_vars
            q hq_hom hq_irred hq_z hlt S_q_a (fun s hs => (Finset.mem_filter.mp hs).2)
      have hle_union := le_trans (Finset.card_le_card hsplit) (Finset.card_union_le S_q_a S_q_b)
      omega
  -- Step 5: Assemble `S_II.card ≤ F₁.toFinset.card * 11 ≤ 2 * 11 = 22`.
  have h1 : S_II.card ≤ ∑ q ∈ F₁.toFinset, (S_II.filter (BadFor sz H P q)).card :=
    le_trans (Finset.card_le_card hS_II_cover) Finset.card_biUnion_le
  have h2 : ∑ q ∈ F₁.toFinset, (S_II.filter (BadFor sz H P q)).card ≤ F₁.toFinset.card * 11 := by
    calc ∑ q ∈ F₁.toFinset, (S_II.filter (BadFor sz H P q)).card
        ≤ ∑ _q ∈ F₁.toFinset, 11 := Finset.sum_le_sum hS_q_bound
      _ = F₁.toFinset.card * 11 := by simp
  have h3 : F₁.toFinset.card ≤ F₁.card := Multiset.toFinset_card_le F₁
  omega

end Depth4RankBound
