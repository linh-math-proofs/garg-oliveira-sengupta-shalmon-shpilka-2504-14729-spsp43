module

public import Defs
public import Common
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Reduction: Characteristic-Zero Algebraic Closure Reduction, Homogenization, and Multiplicity Transfer

Formalizes Section 1 of the paper:
- `reduce_to_algClosed` (`§1.1`): passes from an arbitrary characteristic-zero field `K` to
  `AlgebraicClosure K` while preserving simplicity (via Gauss's lemma / Bézout identity in
  `K(x_{≠ l})[x_l]`), minimality, and algebraic rank (via `K`-basis expansion of polynomial relations).
- `homogenize_circuit` (`Proposition 1.4`): homogenizes a simple minimal `Σ^k Π Σ Π^d` identity
  over an algebraically closed field `K` with a fresh variable `z` into a simple minimal
  `QuotCircuit` over `U = 0` in `K[x_1, ..., x_n, z]`, and deduces `HasAlgRankLe` from
  `finrank K (span K C.irredSet) ≤ L`.
- `gcd_simplify_circuit` & `multiplicity_transfer` (`Lemma 1.5(a)–(c)`): GCD simplification and
  multiplicity transfer of symmetric-difference irreducibles across graded homomorphisms of UFDs.
-/

@[expose] public section

namespace Depth4RankBound

/-! ## Section 1.1: Passing to `AlgebraicClosure K` -/

/-- Extending scalars from `K` to an extension field `L` preserves algebraic independence of
families of multivariate polynomials `K[x_1, ..., x_n]`. -/
private lemma algebraicIndependent_map_mvPolynomial {K L : Type} [Field K] [Field L]
    [Algebra K L] {n r : ℕ} {f : Fin r → MvPolynomial (Fin n) K}
    (hf : AlgebraicIndependent K f) :
    AlgebraicIndependent L (fun j => MvPolynomial.map (algebraMap K L) (f j)) := by
  rw [algebraicIndependent_iff_injective_aeval] at hf ⊢
  let b := Module.Basis.ofVectorSpace K L
  let proj (m : _) (P : MvPolynomial (Fin r) L) : MvPolynomial (Fin r) K :=
    ∑ s ∈ P.support, MvPolynomial.monomial s (b.coord m (P.coeff s))
  have hproj_coeff : ∀ m P s, (proj m P).coeff s = b.coord m (P.coeff s) := by
    intro m P s
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hs : s ∈ P.support
    · rw [Finset.sum_eq_single s]
      · simp
      · intro t _ hts; exact ite_eq_right (fun h => absurd h hts)
      · intro h; exact absurd hs h
    · rw [Finset.sum_eq_zero]
      · rw [MvPolynomial.notMem_support_iff.mp hs, map_zero]
      · intro t ht
        exact ite_eq_right (fun h => absurd (h ▸ ht) hs)
  have hproj_add : ∀ m P₁ P₂, proj m (P₁ + P₂) = proj m P₁ + proj m P₂ := by
    intro m P₁ P₂
    ext s
    simp [hproj_coeff]
  have hproj_monomial : ∀ m s c, proj m (MvPolynomial.monomial s c) =
      MvPolynomial.monomial s (b.coord m c) := by
    intro m s c
    ext t
    rw [hproj_coeff, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs <;> simp
  have hcoeff_aeval : ∀ m (P : MvPolynomial (Fin r) L) (e : Fin n →₀ ℕ),
      b.coord m ((MvPolynomial.aeval (fun j => MvPolynomial.map (algebraMap K L) (f j)) P).coeff e) =
      (MvPolynomial.aeval f (proj m P)).coeff e := by
    intro m P e
    induction P using MvPolynomial.induction_on' with
    | monomial s c =>
      rw [hproj_monomial, MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
      have hprod : (s.prod fun i k => MvPolynomial.map (algebraMap K L) (f i) ^ k) =
          MvPolynomial.map (algebraMap K L) (s.prod fun i k => f i ^ k) := by
        simp only [Finsupp.prod, map_prod, map_pow]
      rw [hprod]
      change b.coord m ((MvPolynomial.C c *
          MvPolynomial.map (algebraMap K L) (s.prod fun i k => f i ^ k)).coeff e) =
        (MvPolynomial.C (b.coord m c) * (s.prod fun i k => f i ^ k)).coeff e
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
        mul_comm c, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    | add P₁ P₂ ih₁ ih₂ =>
      simp only [hproj_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih₁, ih₂]
  intro P₁ P₂ hEq
  have hsub : MvPolynomial.aeval (fun j => MvPolynomial.map (algebraMap K L) (f j)) (P₁ - P₂) = 0 := by
    rw [map_sub, hEq, sub_self]
  have hproj0 : ∀ m, proj m (P₁ - P₂) = 0 := by
    intro m
    apply hf
    rw [map_zero]
    ext e
    rw [← hcoeff_aeval m (P₁ - P₂) e, hsub]
    simp
  apply sub_eq_zero.mp
  ext s
  apply b.repr.injective
  ext m
  have h0 := congrArg (fun p : MvPolynomial (Fin r) K => p.coeff s) (hproj0 m)
  rw [hproj_coeff] at h0
  simpa using h0

/-- For a simple family `T : Fin k → K[x_1, ..., x_n]` of nonzero polynomials and any variable
`l : Fin n`, there is a Bézout combination `∑ a_i T_i = c ≠ 0` independent of `x_l`. -/
private lemma exists_bezout_elim_var {K : Type} [Field K] {n k : ℕ}
    (T : Fin k → MvPolynomial (Fin n) K)
    (hTne : ∀ i, T i ≠ 0)
    (hSimple : ∀ g : MvPolynomial (Fin n) K, (∀ i, g ∣ T i) → IsUnit g)
    (l : Fin n) :
    ∃ (a : Fin k → MvPolynomial (Fin n) K) (c : MvPolynomial (Fin n) K),
      c ≠ 0 ∧ c.degreeOf l = 0 ∧ ∑ i : Fin k, a i * T i = c := by
  classical
  have hne_k : Nonempty (Fin k) := by
    by_contra h
    have : IsEmpty (Fin k) := not_nonempty_iff.mp h
    have h0 : IsUnit (0 : MvPolynomial (Fin n) K) := hSimple 0 fun i => (IsEmpty.false i).elim
    exact not_isUnit_zero h0
  let e : Fin n ≃ Option {j : Fin n // j ≠ l} :=
    { toFun := fun j => if h : j = l then none else some ⟨j, h⟩
      invFun := Option.elim' l Subtype.val
      left_inv := fun j => by by_cases h : j = l <;> simp [h]
      right_inv := fun o => by
        cases o with
        | none => simp
        | some j => simp [j.2] }
  let A := MvPolynomial {j : Fin n // j ≠ l} K
  let F := FractionRing A
  let : StrongNormalizationMonoid A := UniqueFactorizationMonoid.strongNormalizationMonoid
  let : NormalizedGCDMonoid A := UniqueFactorizationMonoid.toNormalizedGCDMonoid A
  let ψ : MvPolynomial (Fin n) K ≃ₐ[K] Polynomial A :=
    (MvPolynomial.renameEquiv K e).trans (MvPolynomial.optionEquivLeft K {j : Fin n // j ≠ l})
  let ιF : Polynomial A →+* Polynomial F := Polynomial.mapRingHom (algebraMap A F)
  have hιF_inj : Function.Injective ιF :=
    Polynomial.map_injective (algebraMap A F) (IsFractionRing.injective A F)
  let I : Ideal (Polynomial F) := Ideal.span (Set.range fun i => ιF (ψ (T i)))
  let g : Polynomial F := Submodule.IsPrincipal.generator I
  have hg_span : Ideal.span ({g} : Set (Polynomial F)) = I :=
    Submodule.IsPrincipal.span_singleton_generator I
  have hg_dvd : ∀ i : Fin k, g ∣ ιF (ψ (T i)) := by
    intro i
    have hmem : ιF (ψ (T i)) ∈ Ideal.span ({g} : Set (Polynomial F)) := by
      rw [hg_span]
      exact Ideal.subset_span ⟨i, rfl⟩
    exact Ideal.mem_span_singleton.mp hmem
  have hg_ne : g ≠ 0 := by
    intro h0
    obtain ⟨i₀⟩ := hne_k
    have hd := hg_dvd i₀
    rw [h0, zero_dvd_iff] at hd
    have hT0 : ψ (T i₀) = 0 := hιF_inj (by simpa using hd)
    exact hTne i₀ (ψ.injective (by simpa using hT0))
  have hg_unit : IsUnit g := by
    let pA : Polynomial A := IsLocalization.integerNormalization (nonZeroDivisors A) g
    obtain ⟨c₀, hc₀, hpA_spec⟩ :=
      IsLocalization.integerNormalization_spec (nonZeroDivisors A) g
    have hc₀_ne : c₀ ≠ 0 := nonZeroDivisors.ne_zero hc₀
    have hpA_map : ιF pA = Polynomial.C (algebraMap A F c₀) * g := by
      change Polynomial.map (algebraMap A F) pA = _
      rw [hpA_spec, Algebra.smul_def]
      rfl
    have hpA_ne : pA ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hpA_map
      have hcF : algebraMap A F c₀ ≠ 0 := fun h =>
        hc₀_ne ((IsFractionRing.injective A F) (by simpa using h))
      have hCF : (Polynomial.C (algebraMap A F c₀) : Polynomial F) ≠ 0 :=
        Polynomial.C_ne_zero.mpr hcF
      exact mul_ne_zero hCF hg_ne hpA_map.symm
    let qA : Polynomial A := pA.primPart
    have hqA_prim : qA.IsPrimitive := Polynomial.isPrimitive_primPart pA
    have hcontent_ne : pA.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hpA_ne
    have hqA_assoc : Associated (ιF qA) g := by
      have h1 : ιF pA = Polynomial.C (algebraMap A F pA.content) * ιF qA := by
        have := congrArg ιF (Polynomial.eq_C_content_mul_primPart pA)
        simpa [ιF, Polynomial.map_mul, Polynomial.map_C] using this
      have hcF : IsUnit (Polynomial.C (algebraMap A F c₀) : Polynomial F) :=
        Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h =>
          hc₀_ne ((IsFractionRing.injective A F) (by simpa using h))))
      have hcntF : IsUnit (Polynomial.C (algebraMap A F pA.content) : Polynomial F) :=
        Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h =>
          hcontent_ne ((IsFractionRing.injective A F) (by simpa using h))))
      have h_a1 : Associated (ιF qA) (ιF pA) := by
        rcases hcntF with ⟨u, hu⟩
        refine ⟨u, ?_⟩
        rw [hu, mul_comm, ← h1]
      have h_a2 : Associated (ιF pA) g := by
        rcases hcF with ⟨u, hu⟩
        refine ⟨u⁻¹, ?_⟩
        rw [hpA_map, ← hu, mul_comm (u : Polynomial F) g, mul_assoc, Units.mul_inv, mul_one]
      exact h_a1.trans h_a2
    have hqA_dvd_all : ∀ i : Fin k, qA ∣ ψ (T i) := by
      intro i
      have hd1 : ιF qA ∣ ιF (ψ (T i)) := hqA_assoc.dvd_iff_dvd_left.mpr (hg_dvd i)
      exact (Polynomial.IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map F hqA_prim).mpr hd1
    have hψqA_dvd : ∀ i : Fin k, ψ.symm qA ∣ T i := fun i => by
      rcases hqA_dvd_all i with ⟨r, hr⟩
      exact ⟨ψ.symm r, by rw [← map_mul, ← hr, ψ.symm_apply_apply]⟩
    have hunit_qA : IsUnit qA := by
      have hu := hSimple (ψ.symm qA) hψqA_dvd
      simpa using hu.map ψ
    exact hqA_assoc.isUnit_iff.mp (hunit_qA.map ιF)
  have h1_mem : (1 : Polynomial F) ∈ I := by
    rw [← hg_span, Ideal.mem_span_singleton]
    exact hg_unit.dvd
  rw [Ideal.mem_span_range_iff_exists_fun] at h1_mem
  rcases h1_mem with ⟨b, hb⟩
  have hclear : ∀ i : Fin k, ∃ (s : A) (bA : Polynomial A),
      s ≠ 0 ∧ ιF bA = Polynomial.C (algebraMap A F s) * b i := by
    intro i
    obtain ⟨s, hs, hspec⟩ :=
      IsLocalization.integerNormalization_spec (nonZeroDivisors A) (b i)
    refine ⟨s, IsLocalization.integerNormalization (nonZeroDivisors A) (b i),
      nonZeroDivisors.ne_zero hs, ?_⟩
    change Polynomial.map (algebraMap A F) _ = _
    rw [hspec, Algebra.smul_def]
    rfl
  choose s bA hs_ne hbA using hclear
  let S : A := ∏ i : Fin k, s i
  have hS_ne : S ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hs_ne i
  let aA : Fin k → Polynomial A := fun i =>
    Polynomial.C (∏ j ∈ Finset.univ.erase i, s j) * bA i
  have hsum_F : ιF (∑ i : Fin k, aA i * ψ (T i)) = ιF (Polynomial.C S) := by
    rw [map_sum]
    have hterm : ∀ i : Fin k,
        ιF (aA i * ψ (T i)) = Polynomial.C (algebraMap A F S) * (b i * ιF (ψ (T i))) := by
      intro i
      simp only [aA, map_mul, hbA i]
      have hC : ιF (Polynomial.C (∏ j ∈ Finset.univ.erase i, s j)) *
          Polynomial.C (algebraMap A F (s i)) = Polynomial.C (algebraMap A F S) := by
        change Polynomial.map (algebraMap A F) (Polynomial.C _) * _ = _
        rw [Polynomial.map_C, ← Polynomial.C_mul, ← map_mul, mul_comm _ (s i),
          Finset.mul_prod_erase Finset.univ s (Finset.mem_univ i)]
      calc ιF (Polynomial.C (∏ j ∈ Finset.univ.erase i, s j)) *
              (Polynomial.C (algebraMap A F (s i)) * b i) * ιF (ψ (T i))
          = (ιF (Polynomial.C (∏ j ∈ Finset.univ.erase i, s j)) *
              Polynomial.C (algebraMap A F (s i))) * (b i * ιF (ψ (T i))) := by ring
        _ = Polynomial.C (algebraMap A F S) * (b i * ιF (ψ (T i))) := by rw [hC]
    simp_rw [hterm, ← Finset.mul_sum]
    have hb' : ∑ i : Fin k, b i * ιF (ψ (T i)) = 1 := by
      simpa [smul_eq_mul] using hb
    rw [hb', mul_one]
    simp [ιF]
  have hsum_A : ∑ i : Fin k, aA i * ψ (T i) = Polynomial.C S := hιF_inj hsum_F
  refine ⟨fun i => ψ.symm (aA i), ψ.symm (Polynomial.C S), ?_, ?_, ?_⟩
  · intro h0
    have := ψ.symm.injective (h0.trans (map_zero ψ.symm).symm)
    exact hS_ne (Polynomial.C_eq_zero.mp this)
  · have hrename : ψ.symm (Polynomial.C S) = MvPolynomial.rename Subtype.val S := by
      apply ψ.injective
      rw [ψ.apply_symm_apply]
      symm
      change MvPolynomial.optionEquivLeft K _ (MvPolynomial.rename e (MvPolynomial.rename Subtype.val S)) =
        Polynomial.C S
      rw [MvPolynomial.rename_rename]
      have hcomp : e ∘ Subtype.val = Option.some := by
        funext j; simp [e, j.2]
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
      have h1 := congrArg (fun f : Fin n →₀ ℕ => f l) hd
      have hnot : l ∉ Set.range (Subtype.val : {j : Fin n // j ≠ l} → Fin n) := by
        rintro ⟨⟨j, hj⟩, h⟩; exact hj h
      have hzero : Finsupp.mapDomain Subtype.val d l = 0 :=
        Finsupp.mapDomain_of_notMem_range d l hnot
      exact absurd (h1.symm.trans hzero) hml'
    exact hm hcoeff0
  · calc ∑ i : Fin k, ψ.symm (aA i) * T i
        = ∑ i : Fin k, ψ.symm (aA i * ψ (T i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          symm
          rw [map_mul, ψ.symm_apply_apply]
      _ = ψ.symm (∑ i : Fin k, aA i * ψ (T i)) := (map_sum ψ.symm _ _).symm
      _ = ψ.symm (Polynomial.C S) := by rw [hsum_A]

/-- If `g ∣ h` in `L[x_1, ..., x_n]` with `h ≠ 0` and `h.degreeOf l = 0`, then `g.degreeOf l = 0`. -/
private lemma degreeOf_eq_zero_of_dvd {L : Type} [Field L] {n : ℕ}
    {g h : MvPolynomial (Fin n) L} (hdvd : g ∣ h) (hh : h ≠ 0) (l : Fin n)
    (hl : h.degreeOf l = 0) : g.degreeOf l = 0 := by
  classical
  let e : Fin n ≃ Option {j : Fin n // j ≠ l} :=
    { toFun := fun j => if hj : j = l then none else some ⟨j, hj⟩
      invFun := Option.elim' l Subtype.val
      left_inv := fun j => by by_cases hj : j = l <;> simp [hj]
      right_inv := fun o => by
        cases o with
        | none => simp
        | some j => simp [j.2] }
  let ψ : MvPolynomial (Fin n) L ≃ₐ[L] Polynomial (MvPolynomial {j : Fin n // j ≠ l} L) :=
    (MvPolynomial.renameEquiv L e).trans (MvPolynomial.optionEquivLeft L {j : Fin n // j ≠ l})
  have hψ_rename : ∀ p : MvPolynomial {j : Fin n // j ≠ l} L,
      ψ (MvPolynomial.rename Subtype.val p) = Polynomial.C p := by
    intro p
    change MvPolynomial.optionEquivLeft L _ (MvPolynomial.rename e (MvPolynomial.rename Subtype.val p)) =
      Polynomial.C p
    rw [MvPolynomial.rename_rename]
    have hcomp : e ∘ Subtype.val = Option.some := by funext j; simp [e, j.2]
    rw [hcomp]
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add a b iha ihb => simp [iha, ihb]
    | mul_X a j ih => simp [ih]
  -- `h` has degree 0 in `l`, so `ψ h` is a constant polynomial `C h'`
  have hdeg_h : (ψ h).natDegree = 0 := by
    have hC : ∃ h' : MvPolynomial {j : Fin n // j ≠ l} L, MvPolynomial.rename Subtype.val h' = h := by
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
    have h1 := congrArg (fun f : Fin n →₀ ℕ => f l) hd
    have hnot : l ∉ Set.range (Subtype.val : {j : Fin n // j ≠ l} → Fin n) := by
      rintro ⟨⟨j, hj⟩, h⟩; exact hj h
    have hzero : Finsupp.mapDomain Subtype.val d l = 0 :=
      Finsupp.mapDomain_of_notMem_range d l hnot
    exact absurd (h1.symm.trans hzero) hml'
  exact hm hcoeff0

/-- **Section 1.1**: Passing from `AlgebraicClosure K` to an arbitrary characteristic-zero field `K`
for `HasRankBound k d`. -/
theorem reduce_to_algClosed {k d : ℕ} (h : HasRankBoundAlgClosed k d) :
    HasRankBound k d := by
  rcases h with ⟨R, hR⟩
  refine ⟨R, fun K _ _ n hn Φ hSimple hMin hEval => ?_⟩
  let L := AlgebraicClosure K
  let ι : K →+* L := algebraMap K L
  have : CharZero L := charZero_of_injective_algebraMap ι.injective
  have hmap_inj : Function.Injective (MvPolynomial.map ι : MvPolynomial (Fin n) K → MvPolynomial (Fin n) L) :=
    MvPolynomial.map_injective ι ι.injective
  let ΦL : Depth4Circuit L n k d :=
    { factors := fun i => (Φ.factors i).map (MvPolynomial.map ι)
      factor_ne_zero := fun i p hp => by
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        exact fun h0 => Φ.factor_ne_zero i q hq (hmap_inj (by simpa using h0))
      factor_degree_le := fun i p hp => by
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        have hle : (MvPolynomial.map ι q).totalDegree ≤ q.totalDegree := by
          rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree]
          exact Finset.sup_mono (MvPolynomial.support_map_subset ι q)
        exact le_trans hle (Φ.factor_degree_le i q hq) }
  have htermL : ∀ i : Fin k, ΦL.term i = MvPolynomial.map ι (Φ.term i) := fun i => by
    simp [Depth4Circuit.term, ΦL, map_list_prod]
  have hTne : ∀ i : Fin k, Φ.term i ≠ 0 := fun i =>
    List.prod_ne_zero fun h0 => Φ.factor_ne_zero i 0 h0 rfl
  have hSimpleL : ΦL.IsSimple := by
    intro G hG
    have hdeg0 : ∀ l : Fin n, G.degreeOf l = 0 := by
      intro l
      rcases exists_bezout_elim_var Φ.term hTne hSimple l with ⟨a, c, hc_ne, hc_deg, hbez⟩
      have hGdvd : G ∣ MvPolynomial.map ι c := by
        rw [← hbez, map_sum]
        refine Finset.dvd_sum fun i _ => ?_
        rw [map_mul, ← htermL i]
        exact dvd_mul_of_dvd_right (hG i) _
      have hcL_ne : MvPolynomial.map ι c ≠ 0 := fun h0 => hc_ne (hmap_inj (by simpa using h0))
      have hcL_deg : (MvPolynomial.map ι c).degreeOf l = 0 := by
        rw [MvPolynomial.degreeOf_def, MvPolynomial.degrees_map_of_injective c ι.injective,
          ← MvPolynomial.degreeOf_def]
        exact hc_deg
      exact degreeOf_eq_zero_of_dvd hGdvd hcL_ne l hcL_deg
    have hG_ne : G ≠ 0 := by
      have hne_k : Nonempty (Fin k) := by
        by_contra h
        have : IsEmpty (Fin k) := not_nonempty_iff.mp h
        exact not_isUnit_zero (hSimple 0 fun i => (IsEmpty.false i).elim)
      obtain ⟨i₀⟩ := hne_k
      intro h0
      have hd := hG i₀
      rw [h0, zero_dvd_iff, htermL i₀] at hd
      exact hTne i₀ (hmap_inj (by simpa using hd))
    have htot0 : G.totalDegree = 0 := by
      have hle : G.totalDegree ≤ ∑ l : Fin n, G.degreeOf l := by
        rw [MvPolynomial.totalDegree]
        refine Finset.sup_le fun s hs => ?_
        calc s.sum (fun _ e => e) = ∑ l : Fin n, s l := by
              rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          _ ≤ ∑ l : Fin n, G.degreeOf l :=
              Finset.sum_le_sum fun l _ => MvPolynomial.monomial_le_degreeOf l hs
      simp only [hdeg0, Finset.sum_const_zero] at hle
      omega
    have hGC : G = MvPolynomial.C (MvPolynomial.constantCoeff G) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htot0
    rw [hGC]
    refine isUnit_iff_ne_zero.mpr ?_ |>.map MvPolynomial.C
    intro h0
    apply hG_ne
    rw [hGC, h0, map_zero]
  have hMinL : ΦL.IsMinimal := by
    intro S hSne hSuniv hS0
    apply hMin S hSne hSuniv
    apply hmap_inj
    rw [map_zero, map_sum]
    simpa [htermL] using hS0
  have hEvalL : ΦL.eval = 0 := by
    rw [Depth4Circuit.eval]
    simp_rw [htermL, ← map_sum]
    change MvPolynomial.map ι Φ.eval = 0
    rw [hEval, map_zero]
  have hRankL : ΦL.HasAlgRankLe R := hR L n hn ΦL hSimpleL hMinL hEvalL
  intro r f hf_mem hf_indep
  refine hRankL r (fun j => MvPolynomial.map ι (f j)) ?_ (algebraicIndependent_map_mvPolynomial hf_indep)
  intro j
  rcases hf_mem j with ⟨i, hi⟩
  exact ⟨i, List.mem_map_of_mem hi⟩

/-! ## Proposition 1.4: Homogenization and Transcendence Degree Transfer -/

/-- Homogenize `p ∈ K[x_1, ..., x_n]` to degree `m` using the fresh variable `z = X (Fin.last n)`. -/
private noncomputable def homogWith {K : Type} [Field K] {n : ℕ} (m : ℕ)
    (p : MvPolynomial (Fin n) K) : MvPolynomial (Fin (n + 1)) K :=
  ∑ s ∈ p.support,
    MvPolynomial.monomial
      (s.mapDomain Fin.castSucc + Finsupp.single (Fin.last n) (m - s.sum fun _ e => e))
      (p.coeff s)

/-- Dehomogenization `z ↦ 1` as a `K`-algebra homomorphism `K[x_1, ..., x_n, z] →ₐ[K] K[x_1, ..., x_n]`. -/
private noncomputable def dehomog {K : Type} [Field K] {n : ℕ} :
    MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval (Fin.snoc (fun i : Fin n => MvPolynomial.X i) (1 : MvPolynomial (Fin n) K))

private lemma dehomog_X_castSucc {K : Type} [Field K] {n : ℕ} (i : Fin n) :
    dehomog (K := K) (MvPolynomial.X (Fin.castSucc i)) = MvPolynomial.X i := by
  simp [dehomog]

private lemma dehomog_X_last {K : Type} [Field K] {n : ℕ} :
    dehomog (K := K) (MvPolynomial.X (Fin.last n)) = 1 := by
  simp [dehomog]

private lemma dehomog_monomial {K : Type} [Field K] {n : ℕ}
    (t : Fin (n + 1) →₀ ℕ) (c : K) :
    dehomog (MvPolynomial.monomial t c) =
      MvPolynomial.monomial (t.comapDomain Fin.castSucc (Fin.castSucc_injective n).injOn) c := by
  rw [dehomog, MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_castSucc]
  simp [Finsupp.comapDomain_apply]

private lemma homogWith_isHomogeneous {K : Type} [Field K] {n : ℕ} {m : ℕ}
    {p : MvPolynomial (Fin n) K} (hm : p.totalDegree ≤ m) :
    (homogWith m p).IsHomogeneous m := by
  rw [homogWith]
  refine Submodule.sum_mem (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K m) fun s hs => ?_
  apply MvPolynomial.isHomogeneous_monomial
  have hs_le : s.sum (fun _ e => e) ≤ m := le_trans (MvPolynomial.le_totalDegree hs) hm
  have h1 : (s.mapDomain Fin.castSucc).sum (fun _ e => e) = s.sum (fun _ e => e) :=
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
  have h2 : (Finsupp.single (Fin.last n) (m - s.sum fun _ e => e)).sum (fun _ e => e) =
      m - s.sum (fun _ e => e) :=
    Finsupp.sum_single_index rfl
  rw [map_add]
  change ((s.mapDomain Fin.castSucc).sum fun _ e => e) +
    ((Finsupp.single (Fin.last n) (m - s.sum fun _ e => e)).sum fun _ e => e) = m
  rw [h1, h2]
  omega

private lemma dehomog_homogWith {K : Type} [Field K] {n : ℕ} (m : ℕ)
    (p : MvPolynomial (Fin n) K) :
    dehomog (homogWith m p) = p := by
  rw [homogWith, map_sum]
  conv_rhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [dehomog_monomial]
  congr 2
  ext i
  rw [Finsupp.comapDomain_apply, Finsupp.add_apply,
    Finsupp.mapDomain_apply' Set.univ s (Set.subset_univ _) (Fin.castSucc_injective n).injOn (Set.mem_univ i),
    Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i), add_zero]

private lemma dehomog_inj_on_homogeneous {K : Type} [Field K] {n m : ℕ}
    {F G : MvPolynomial (Fin (n + 1)) K}
    (hF : F.IsHomogeneous m) (hG : G.IsHomogeneous m)
    (heq : dehomog F = dehomog G) : F = G := by
  have hH : (F - G).IsHomogeneous m := hF.sub hG
  have hde0 : dehomog (F - G) = 0 := by rw [map_sub, heq, sub_self]
  apply sub_eq_zero.mp
  ext t
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases ht : t.sum (fun _ e => e) = m
  · let s : Fin n →₀ ℕ := t.comapDomain Fin.castSucc (Fin.castSucc_injective n).injOn
    have hcoeff0 : (dehomog (F - G)).coeff s = 0 := by rw [hde0]; simp
    have hexpand : dehomog (F - G) =
        ∑ u ∈ (F - G).support,
          MvPolynomial.monomial (u.comapDomain Fin.castSucc (Fin.castSucc_injective n).injOn)
            ((F - G).coeff u) := by
      conv_lhs => rw [(F - G).as_sum, map_sum]
      exact Finset.sum_congr rfl fun u _ => dehomog_monomial u _
    rw [hexpand, MvPolynomial.coeff_sum] at hcoeff0
    simp_rw [MvPolynomial.coeff_monomial] at hcoeff0
    have hu_eq : ∀ u ∈ (F - G).support,
        u.comapDomain Fin.castSucc (Fin.castSucc_injective n).injOn = s → u = t := by
      intro u hu hus
      have hu_deg : u.sum (fun _ e => e) = m := by
        simpa [Finsupp.weight_apply] using hH (MvPolynomial.mem_support_iff.mp hu)
      have hcast : ∀ i : Fin n, u (Fin.castSucc i) = t (Fin.castSucc i) := fun i => by
        have := congrArg (fun f : Fin n →₀ ℕ => f i) hus
        simpa [s, Finsupp.comapDomain_apply] using this
      have hsum_u : u.sum (fun _ e => e) = (∑ i : Fin n, u (Fin.castSucc i)) + u (Fin.last n) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_castSucc]
      have hsum_t : t.sum (fun _ e => e) = (∑ i : Fin n, t (Fin.castSucc i)) + t (Fin.last n) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_castSucc]
      have hlast : u (Fin.last n) = t (Fin.last n) := by
        have hsum_eq : ∑ i : Fin n, u (Fin.castSucc i) = ∑ i : Fin n, t (Fin.castSucc i) :=
          Finset.sum_congr rfl fun i _ => hcast i
        omega
      ext j
      refine Fin.lastCases hlast hcast j
    by_cases ht_mem : t ∈ (F - G).support
    · rw [Finset.sum_eq_single t] at hcoeff0
      · simpa [s] using hcoeff0
      · intro u hu hut
        exact ite_eq_right (fun hus => absurd (hu_eq u hu hus) hut)
      · intro h; exact absurd ht_mem h
    · exact MvPolynomial.notMem_support_iff.mp ht_mem
  · by_contra hne
    exact ht (by simpa [Finsupp.weight_apply] using hH hne)

private lemma homogWith_mul {K : Type} [Field K] {n m₁ m₂ : ℕ}
    {p q : MvPolynomial (Fin n) K} (hp : p.totalDegree ≤ m₁) (hq : q.totalDegree ≤ m₂) :
    homogWith (m₁ + m₂) (p * q) = homogWith m₁ p * homogWith m₂ q := by
  have hpq : (p * q).totalDegree ≤ m₁ + m₂ :=
    le_trans (MvPolynomial.totalDegree_mul p q) (Nat.add_le_add hp hq)
  apply dehomog_inj_on_homogeneous (homogWith_isHomogeneous hpq)
    ((homogWith_isHomogeneous hp).mul (homogWith_isHomogeneous hq))
  rw [dehomog_homogWith, map_mul, dehomog_homogWith, dehomog_homogWith]

private lemma homogWith_add {K : Type} [Field K] {n m : ℕ}
    {p q : MvPolynomial (Fin n) K} (hp : p.totalDegree ≤ m) (hq : q.totalDegree ≤ m) :
    homogWith m (p + q) = homogWith m p + homogWith m q := by
  have hpq : (p + q).totalDegree ≤ m :=
    le_trans (MvPolynomial.totalDegree_add p q) (max_le hp hq)
  apply dehomog_inj_on_homogeneous (homogWith_isHomogeneous hpq)
    ((homogWith_isHomogeneous hp).add (homogWith_isHomogeneous hq))
  rw [dehomog_homogWith, map_add, dehomog_homogWith, dehomog_homogWith]

private lemma homogWith_add_right {K : Type} [Field K] {n m r : ℕ}
    {p : MvPolynomial (Fin n) K} (hp : p.totalDegree ≤ m) :
    homogWith (m + r) p = (MvPolynomial.X (Fin.last n)) ^ r * homogWith m p := by
  have h1 : (homogWith (m + r) p).IsHomogeneous (m + r) :=
    homogWith_isHomogeneous (le_trans hp (Nat.le_add_right m r))
  have h2 : ((MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) K) ^ r *
      homogWith m p).IsHomogeneous (m + r) := by
    simpa [one_mul, add_comm m r] using
      ((MvPolynomial.isHomogeneous_X K (Fin.last n)).pow r).mul (homogWith_isHomogeneous hp)
  apply dehomog_inj_on_homogeneous h1 h2
  rw [dehomog_homogWith, map_mul, map_pow, dehomog_X_last, one_pow, one_mul, dehomog_homogWith]

private lemma not_X_last_dvd_homogWith_self {K : Type} [Field K] {n : ℕ}
    {p : MvPolynomial (Fin n) K} (hp : p ≠ 0) :
    ¬ (MvPolynomial.X (Fin.last n) ∣ homogWith p.totalDegree p) := by
  have hsupp : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  obtain ⟨s, hs, hs_max⟩ := Finset.exists_mem_eq_sup' hsupp (fun u : Fin n →₀ ℕ => u.sum fun _ e => e)
  have hs_deg : s.sum (fun _ e => e) = p.totalDegree := by
    rw [MvPolynomial.totalDegree, ← Finset.sup'_eq_sup hsupp]
    exact hs_max.symm
  let t : Fin (n + 1) →₀ ℕ := s.mapDomain Fin.castSucc
  have ht_last : t (Fin.last n) = 0 := by
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨i, hi⟩
    exact Fin.castSucc_ne_last i hi
  have hcoeff_ne : (homogWith p.totalDegree p).coeff t ≠ 0 := by
    rw [homogWith, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single s]
    · have ht_eq : s.mapDomain Fin.castSucc +
          Finsupp.single (Fin.last n) (p.totalDegree - s.sum fun _ e => e) = t := by
        rw [hs_deg, Nat.sub_self, Finsupp.single_zero, add_zero]
      rw [ht_eq]
      simp [MvPolynomial.mem_support_iff.mp hs]
    · intro u _ hus
      refine ite_eq_right fun hu => ?_
      apply hus
      ext i
      have h1 := congrArg (fun f : Fin (n + 1) →₀ ℕ => f (Fin.castSucc i)) hu
      simp only [t, Finsupp.add_apply,
        Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) (Fin.castSucc_injective n).injOn (Set.mem_univ i),
        Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i), add_zero] at h1
      exact h1
    · intro h; exact absurd hs h
  rintro ⟨Q, hQ⟩
  apply hcoeff_ne
  rw [hQ]
  conv_lhs => rw [Q.as_sum]
  rw [Finset.mul_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
  refine ite_eq_right fun h => ?_
  have h1 := congrArg (fun f : Fin (n + 1) →₀ ℕ => f (Fin.last n)) h
  simp [ht_last] at h1

/-! ## Helper Lemmas for Graded Quotients and UFD Multiplicities -/

/-- Every element of `U.quotRing` is a finite sum of its homogeneous components. -/
private lemma exists_sum_quotHomogComp {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) (x : U.quotRing) :
    ∃ M : ℕ, ∑ j ∈ Finset.range (M + 1), quotHomogComp U j x = x := by
  rcases Ideal.Quotient.mk_surjective x with ⟨F, rfl⟩
  refine ⟨F.totalDegree, ?_⟩
  change ∑ j ∈ Finset.range (F.totalDegree + 1), quotHomogComp U j (U.quotMap F) = U.quotMap F
  simp_rw [quotHomogComp_quotMap, ← map_sum, MvPolynomial.sum_homogeneousComponent]

/-- Homogeneous component of a product of two homogeneous elements in `U.quotRing`. -/
private lemma quotHomogComp_mul_of_isQuotForm {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) {m₁ m₂ k : ℕ} {a b : U.quotRing}
    (ha : IsQuotForm U m₁ a) (hb : IsQuotForm U m₂ b) :
    quotHomogComp U k (a * b) = if m₁ + m₂ = k then a * b else 0 := by
  rcases ha with ⟨Fa, hFa, rfl⟩
  rcases hb with ⟨Fb, hFb, rfl⟩
  rw [← map_mul, quotHomogComp_quotMap,
    MvPolynomial.homogeneousComponent_of_mem (hFa.mul hFb)]
  by_cases h : m₁ + m₂ = k
  · simp [h]
  · simp [h, Ne.symm h]

/-- Every `quotHomogComp U j x` is a homogeneous form of degree `j`. -/
private lemma isQuotForm_quotHomogComp {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) (j : ℕ) (x : U.quotRing) :
    IsQuotForm U j (quotHomogComp U j x) := by
  rcases Ideal.Quotient.mk_surjective x with ⟨F, rfl⟩
  exact ⟨MvPolynomial.homogeneousComponent j F,
    MvPolynomial.homogeneousComponent_isHomogeneous j F, rfl⟩

/-- If `a * b = c ≠ 0` in the positively graded domain `U.quotRing` and `c` is homogeneous of
degree `m`, then `a` and `b` are homogeneous of degrees `ma, mb` with `ma + mb = m`. -/
private lemma isQuotForm_of_mul_eq {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) [IsDomain U.quotRing]
    {m : ℕ} {a b c : U.quotRing} (hab : a * b = c) (hc : c ≠ 0) (hm : IsQuotForm U m c) :
    ∃ ma mb, ma + mb = m ∧ IsQuotForm U ma a ∧ IsQuotForm U mb b := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at hab; exact hc hab.symm
  have hb0 : b ≠ 0 := by rintro rfl; simp at hab; exact hc hab.symm
  rcases exists_sum_quotHomogComp U a with ⟨Ma, hMa⟩
  rcases exists_sum_quotHomogComp U b with ⟨Mb, hMb⟩
  classical
  let Sa : Finset ℕ := (Finset.range (Ma + 1)).filter (fun j => quotHomogComp U j a ≠ 0)
  let Sb : Finset ℕ := (Finset.range (Mb + 1)).filter (fun j => quotHomogComp U j b ≠ 0)
  have hSa_sum : ∑ j ∈ Sa, quotHomogComp U j a = a := by
    change ∑ j ∈ (Finset.range (Ma + 1)).filter (fun j => quotHomogComp U j a ≠ 0),
      quotHomogComp U j a = a
    rw [Finset.sum_filter_ne_zero, hMa]
  have hSb_sum : ∑ j ∈ Sb, quotHomogComp U j b = b := by
    change ∑ j ∈ (Finset.range (Mb + 1)).filter (fun j => quotHomogComp U j b ≠ 0),
      quotHomogComp U j b = b
    rw [Finset.sum_filter_ne_zero, hMb]
  have hSa_ne : Sa.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hSa_sum
    exact ha0 hSa_sum.symm
  have hSb_ne : Sb.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hSb_sum
    exact hb0 hSb_sum.symm
  have hcomp_mul : ∀ k : ℕ, quotHomogComp U k c =
      ∑ i ∈ Sa, ∑ j ∈ Sb, if i + j = k then quotHomogComp U i a * quotHomogComp U j b else 0 := by
    intro k
    calc quotHomogComp U k c
        = quotHomogComp U k ((∑ i ∈ Sa, quotHomogComp U i a) * (∑ j ∈ Sb, quotHomogComp U j b)) := by
          rw [hSa_sum, hSb_sum, hab]
      _ = ∑ i ∈ Sa, ∑ j ∈ Sb, quotHomogComp U k (quotHomogComp U i a * quotHomogComp U j b) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
      _ = ∑ i ∈ Sa, ∑ j ∈ Sb, if i + j = k then quotHomogComp U i a * quotHomogComp U j b else 0 :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            quotHomogComp_mul_of_isQuotForm U
              (isQuotForm_quotHomogComp U i a) (isQuotForm_quotHomogComp U j b)
  let amin := Sa.min' hSa_ne
  let amax := Sa.max' hSa_ne
  let bmin := Sb.min' hSb_ne
  let bmax := Sb.max' hSb_ne
  have hmin_eq : quotHomogComp U (amin + bmin) c =
      quotHomogComp U amin a * quotHomogComp U bmin b := by
    rw [hcomp_mul (amin + bmin)]
    rw [Finset.sum_eq_single amin]
    · rw [Finset.sum_eq_single bmin]
      · simp
      · intro j hj hjb
        have h1 : bmin ≤ j := Finset.min'_le Sb j hj
        have hne : amin + j ≠ amin + bmin := by omega
        exact ite_eq_right (fun h => absurd h hne)
      · intro h; exact absurd (Finset.min'_mem Sb hSb_ne) h
    · intro i hi hia
      refine Finset.sum_eq_zero fun j hj => ?_
      have h1 : amin ≤ i := Finset.min'_le Sa i hi
      have h2 : bmin ≤ j := Finset.min'_le Sb j hj
      have : i + j ≠ amin + bmin := by omega
      simp [this]
    · intro h; exact absurd (Finset.min'_mem Sa hSa_ne) h
  have hmax_eq : quotHomogComp U (amax + bmax) c =
      quotHomogComp U amax a * quotHomogComp U bmax b := by
    rw [hcomp_mul (amax + bmax)]
    rw [Finset.sum_eq_single amax]
    · rw [Finset.sum_eq_single bmax]
      · simp
      · intro j hj hjb
        have h1 : j ≤ bmax := Finset.le_max' Sb j hj
        have hne : amax + j ≠ amax + bmax := by omega
        exact ite_eq_right (fun h => absurd h hne)
      · intro h; exact absurd (Finset.max'_mem Sb hSb_ne) h
    · intro i hi hia
      refine Finset.sum_eq_zero fun j hj => ?_
      have h1 : i ≤ amax := Finset.le_max' Sa i hi
      have h2 : j ≤ bmax := Finset.le_max' Sb j hj
      have : i + j ≠ amax + bmax := by omega
      simp [this]
    · intro h; exact absurd (Finset.max'_mem Sa hSa_ne) h
  have hmin_ne : quotHomogComp U (amin + bmin) c ≠ 0 := by
    rw [hmin_eq]
    exact mul_ne_zero (Finset.mem_filter.mp (Finset.min'_mem Sa hSa_ne)).2
      (Finset.mem_filter.mp (Finset.min'_mem Sb hSb_ne)).2
  have hmax_ne : quotHomogComp U (amax + bmax) c ≠ 0 := by
    rw [hmax_eq]
    exact mul_ne_zero (Finset.mem_filter.mp (Finset.max'_mem Sa hSa_ne)).2
      (Finset.mem_filter.mp (Finset.max'_mem Sb hSb_ne)).2
  have hcomp_c : ∀ k, k ≠ m → quotHomogComp U k c = 0 := by
    intro k hkm
    rcases hm with ⟨Fc, hFc, rfl⟩
    rw [quotHomogComp_quotMap, MvPolynomial.homogeneousComponent_of_mem hFc]
    simp [hkm]
  have hmin_m : amin + bmin = m := by
    by_contra hne; exact hmin_ne (hcomp_c _ hne)
  have hmax_m : amax + bmax = m := by
    by_contra hne; exact hmax_ne (hcomp_c _ hne)
  have hamin_le : amin ≤ amax := Finset.min'_le Sa amax (Finset.max'_mem Sa hSa_ne)
  have hbmin_le : bmin ≤ bmax := Finset.min'_le Sb bmax (Finset.max'_mem Sb hSb_ne)
  have ha_eq : amin = amax := by omega
  have hb_eq : bmin = bmax := by omega
  refine ⟨amin, bmin, hmin_m, ?_, ?_⟩
  · have hSa_sub : Sa = {amin} := by
      ext j
      simp only [Finset.mem_singleton]
      constructor
      · intro hj
        have h1 : amin ≤ j := Finset.min'_le Sa j hj
        have h2 : j ≤ amax := Finset.le_max' Sa j hj
        omega
      · rintro rfl; exact Finset.min'_mem Sa hSa_ne
    rw [hSa_sub, Finset.sum_singleton] at hSa_sum
    rw [← hSa_sum]
    exact isQuotForm_quotHomogComp U amin a
  · have hSb_sub : Sb = {bmin} := by
      ext j
      simp only [Finset.mem_singleton]
      constructor
      · intro hj
        have h1 : bmin ≤ j := Finset.min'_le Sb j hj
        have h2 : j ≤ bmax := Finset.le_max' Sb j hj
        omega
      · rintro rfl; exact Finset.min'_mem Sb hSb_ne
    rw [hSb_sub, Finset.sum_singleton] at hSb_sum
    rw [← hSb_sum]
    exact isQuotForm_quotHomogComp U bmin b

/-- Every unit of `U.quotRing` is homogeneous of degree `0`. -/
private lemma isQuotForm_zero_of_isUnit {K : Type} [Field K] {N e : ℕ}
    (U : GradedSubspace K N e) [IsDomain U.quotRing] {u : U.quotRing} (hu : IsUnit u) :
    IsQuotForm U 0 u := by
  rcases hu with ⟨u, rfl⟩
  have h1 : IsQuotForm U 0 (1 : U.quotRing) :=
    (isQuotForm_zero_iff U 1).mpr ⟨1, map_one _⟩
  rcases isQuotForm_of_mul_eq U u.mul_inv one_ne_zero h1 with ⟨ma, mb, hsum, hma, _⟩
  have : ma = 0 := by omega
  rwa [this] at hma

/-- **Proposition 1.4**: Homogenization reduces `HasRankBoundAlgClosed k d` (`k ≥ 2`, `d ≥ 1`)
to the quotient-ring rank theorem `MainQuotBound k d d` at `U = 0`. -/
theorem homogenize_circuit {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d)
    (hT : MainQuotBound k d d) : HasRankBoundAlgClosed k d := by
  classical
  rcases hT with ⟨μ, ξ, _, _, hBound⟩
  refine ⟨ξ (fun _ => 0), fun K _ _ _ n hn Φ hSimple hMin hEval => ?_⟩
  let U0 : GradedSubspace K (n + 1) d :=
    { piece := fun _ => ⊥
      isHomogeneous := fun _ _ h => by
        rw [Submodule.mem_bot] at h; subst h; exact MvPolynomial.isHomogeneous_zero _ _ _ }
  have hU0_dim : U0.dimSeq = fun _ => 0 := by
    funext i; simp [GradedSubspace.dimSeq, U0]
  have hU0_strong : U0.IsStrong μ := fun i =>
    ⟨fun F hF => U0.isHomogeneous i F hF,
     fun F hF hne => absurd ((Submodule.mem_bot K).mp hF) hne⟩
  have hU0_ideal : U0.ideal = ⊥ := by
    rw [GradedSubspace.ideal, GradedSubspace.toSubmodule]
    have htop : (⨆ i : Fin d, U0.piece i) = ⊥ := by simp [U0]
    rw [htop]
    simp
  have hU0_inj : Function.Injective U0.quotMap := by
    intro a b hab
    have hsub : U0.quotMap (a - b) = 0 := by rw [map_sub, hab, sub_self]
    rw [GradedSubspace.quotMap, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
      hU0_ideal, Ideal.mem_bot] at hsub
    exact sub_eq_zero.mp hsub
  have hU0_bij : Function.Bijective U0.quotMap :=
    ⟨hU0_inj, Ideal.Quotient.mk_surjective⟩
  let e0 : MvPolynomial (Fin (n + 1)) K ≃ₐ[K] U0.quotRing :=
    AlgEquiv.ofBijective U0.quotMap hU0_bij
  have : IsDomain U0.quotRing := Function.Injective.isDomain e0.symm.toRingHom e0.symm.injective
  have : UniqueFactorizationMonoid U0.quotRing :=
    MulEquiv.uniqueFactorizationMonoid e0.toMulEquiv inferInstance
  -- Define gate degrees and max degree D
  let Di : Fin k → ℕ := fun i => ((Φ.factors i).map MvPolynomial.totalDegree).sum
  let D : ℕ := Finset.univ.sup Di
  have hterm_homog : ∀ i : Fin k,
      ((Φ.factors i).map (fun p => homogWith p.totalDegree p)).prod =
        homogWith (Di i) (Φ.term i) ∧ (Φ.term i).totalDegree ≤ Di i := by
    intro i
    change ((Φ.factors i).map (fun p => homogWith p.totalDegree p)).prod =
        homogWith (((Φ.factors i).map MvPolynomial.totalDegree).sum) (Φ.factors i).prod ∧
      (Φ.factors i).prod.totalDegree ≤ ((Φ.factors i).map MvPolynomial.totalDegree).sum
    induction Φ.factors i with
    | nil =>
      refine ⟨?_, by simp⟩
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      apply dehomog_inj_on_homogeneous (MvPolynomial.isHomogeneous_one (Fin (n + 1)) K)
        (homogWith_isHomogeneous (by simp))
      rw [map_one, dehomog_homogWith]
    | cons p l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      refine ⟨?_, le_trans (MvPolynomial.totalDegree_mul p l.prod) (Nat.add_le_add_left ih.2 _)⟩
      rw [ih.1, ← homogWith_mul le_rfl ih.2]
  let factorsHom : Fin k → List (MvPolynomial (Fin (n + 1)) K) := fun i =>
    List.replicate (D - Di i) (MvPolynomial.X (Fin.last n)) ++
    (Φ.factors i).map (fun p => homogWith p.totalDegree p)
  have hfactorsHom_prod : ∀ i : Fin k,
      (factorsHom i).prod = homogWith D (Φ.term i) := by
    intro i
    simp only [factorsHom, List.prod_append, List.prod_replicate, (hterm_homog i).1]
    have hle : Di i ≤ D := Finset.le_sup (Finset.mem_univ i)
    have hD : Di i + (D - Di i) = D := Nat.add_sub_of_le hle
    conv_rhs => rw [← hD]
    exact (homogWith_add_right (hterm_homog i).2).symm
  let C : QuotCircuit U0 k d :=
    { factors := fun i => (factorsHom i).map U0.quotMap
      factor_ne_zero := fun i q hq => by
        rcases List.mem_map.mp hq with ⟨P, hP, rfl⟩
        intro h0
        have hP0 : P = 0 := hU0_inj (by simpa using h0)
        rcases List.mem_append.mp hP with hX | hF
        · rw [List.mem_replicate] at hX
          exact MvPolynomial.X_ne_zero (Fin.last n) (hX.2 ▸ hP0)
        · rcases List.mem_map.mp hF with ⟨p, hp, rfl⟩
          have hp0 : p = 0 := by
            rw [← dehomog_homogWith p.totalDegree p, hP0, map_zero]
          exact Φ.factor_ne_zero i p hp hp0
      factor_homog := fun i q hq => by
        rcases List.mem_map.mp hq with ⟨P, hP, rfl⟩
        rcases List.mem_append.mp hP with hX | hF
        · rw [List.mem_replicate] at hX
          rw [hX.2]
          exact ⟨1, hd, MvPolynomial.X (Fin.last n), MvPolynomial.isHomogeneous_X K (Fin.last n), rfl⟩
        · rcases List.mem_map.mp hF with ⟨p, hp, rfl⟩
          exact ⟨p.totalDegree, Φ.factor_degree_le i p hp, homogWith p.totalDegree p,
            homogWith_isHomogeneous le_rfl, rfl⟩ }
  have hC_term : ∀ i : Fin k, C.term i = U0.quotMap (homogWith D (Φ.term i)) := fun i => by
    change ((factorsHom i).map U0.quotMap).prod = U0.quotMap (homogWith D (Φ.term i))
    rw [← map_list_prod, hfactorsHom_prod]
  have hC_sum : ∀ S : Finset (Fin k),
      ∑ i ∈ S, C.term i = U0.quotMap (homogWith D (∑ i ∈ S, Φ.term i)) ∧
      (∑ i ∈ S, Φ.term i).totalDegree ≤ D := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨by simp [homogWith], by simp⟩
    | @insert a s ha ih =>
      have ha_le : (Φ.term a).totalDegree ≤ D :=
        le_trans (hterm_homog a).2 (Finset.le_sup (Finset.mem_univ a))
      refine ⟨?_, ?_⟩
      · rw [Finset.sum_insert ha, Finset.sum_insert ha, hC_term a, ih.1, ← map_add,
          ← homogWith_add ha_le ih.2]
      · rw [Finset.sum_insert ha]
        exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le ha_le ih.2)
  have hC_eval : C.eval = 0 := by
    rw [QuotCircuit.eval, (hC_sum Finset.univ).1,
      show ∑ i : Fin k, Φ.term i = Φ.eval from rfl, hEval]
    simp [homogWith]
  have hC_min : C.IsMinimal := by
    intro S hSne hSuniv hS0
    apply hMin S hSne hSuniv
    have h0 : homogWith D (∑ i ∈ S, Φ.term i) = 0 :=
      hU0_inj (by rw [← (hC_sum S).1, hS0, map_zero])
    rw [← dehomog_homogWith D (∑ i ∈ S, Φ.term i), h0, map_zero]
  have hC_simple : C.IsSimple := by
    intro g hg
    let G : MvPolynomial (Fin (n + 1)) K := e0.symm g
    have hg_eq : g = U0.quotMap G := (e0.apply_symm_apply g).symm
    have hGdvd : ∀ i : Fin k, G ∣ homogWith D (Φ.term i) := fun i => by
      rcases hg i with ⟨q, hq⟩
      refine ⟨e0.symm q, ?_⟩
      apply hU0_inj
      rw [map_mul, ← hg_eq, show U0.quotMap (e0.symm q) = q from e0.apply_symm_apply q,
        ← hC_term i]
      exact hq
    -- Pick i₀ maximizing Di
    have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_mem_eq_sup' huniv_ne Di
    have hi₀_eq : Di i₀ = D := by
      rw [Finset.sup'_eq_sup] at hi₀_max
      exact hi₀_max.symm
    have hTi₀_ne : homogWith D (Φ.term i₀) ≠ 0 := by
      intro h0
      have hterm0 : Φ.term i₀ = 0 := by rw [← dehomog_homogWith D (Φ.term i₀), h0, map_zero]
      exact (List.prod_ne_zero fun hz => Φ.factor_ne_zero i₀ 0 hz rfl) hterm0
    -- G is homogeneous of some degree m
    have hG_hom : ∃ m : ℕ, G.IsHomogeneous m := by
      rcases hGdvd i₀ with ⟨Q, hQ⟩
      have hQ' : g * U0.quotMap Q = U0.quotMap (homogWith D (Φ.term i₀)) := by
        rw [hg_eq, ← map_mul, ← hQ]
      have hne' : U0.quotMap (homogWith D (Φ.term i₀)) ≠ 0 := fun h0 =>
        hTi₀_ne (hU0_inj (by simpa using h0))
      have hhom' : IsQuotForm U0 D (U0.quotMap (homogWith D (Φ.term i₀))) :=
        ⟨homogWith D (Φ.term i₀),
         homogWith_isHomogeneous (le_trans (hterm_homog i₀).2 (Finset.le_sup (Finset.mem_univ i₀))),
         rfl⟩
      rcases isQuotForm_of_mul_eq U0 hQ' hne' hhom' with ⟨m, _, _, hm, _⟩
      rcases hm with ⟨F, hF, hFeq⟩
      have hFG : F = G := hU0_inj (hFeq.trans hg_eq)
      exact ⟨m, hFG ▸ hF⟩
    rcases hG_hom with ⟨m, hGm⟩
    -- dehomog G divides Φ.term i for all i, so IsUnit (dehomog G)
    have hde_unit : IsUnit (dehomog G) := by
      apply hSimple (dehomog G)
      intro i
      rcases hGdvd i with ⟨Q, hQ⟩
      exact ⟨dehomog Q, by rw [← map_mul, ← hQ, dehomog_homogWith]⟩
    have hde_C : ∃ c : K, c ≠ 0 ∧ dehomog G = MvPolynomial.C c := by
      have hdeg0 : ∀ l : Fin n, (dehomog G).degreeOf l = 0 := fun l =>
        degreeOf_eq_zero_of_dvd hde_unit.dvd one_ne_zero l (MvPolynomial.degreeOf_one l)
      have htot0 : (dehomog G).totalDegree = 0 := by
        have hle : (dehomog G).totalDegree ≤ ∑ l : Fin n, (dehomog G).degreeOf l := by
          rw [MvPolynomial.totalDegree]
          refine Finset.sup_le fun s hs => ?_
          calc s.sum (fun _ e => e) = ∑ l : Fin n, s l := by
                rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
            _ ≤ ∑ l : Fin n, (dehomog G).degreeOf l :=
                Finset.sum_le_sum fun l _ => MvPolynomial.monomial_le_degreeOf l hs
        simp only [hdeg0, Finset.sum_const_zero] at hle
        omega
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htot0
      refine ⟨(dehomog G).coeff 0, ?_, hC⟩
      intro h0
      rw [h0, map_zero] at hC
      exact hde_unit.ne_zero hC
    rcases hde_C with ⟨c, hc_ne, hde_eq⟩
    have hG_eq : G = MvPolynomial.C c * (MvPolynomial.X (Fin.last n)) ^ m := by
      have h2 : (MvPolynomial.C c * (MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) K) ^ m).IsHomogeneous m := by
        simpa using (MvPolynomial.isHomogeneous_C (Fin (n + 1)) c).mul
          ((MvPolynomial.isHomogeneous_X K (Fin.last n)).pow m)
      apply dehomog_inj_on_homogeneous hGm h2
      rw [hde_eq, map_mul, map_pow, dehomog_X_last, one_pow, mul_one]
      simp [dehomog]
    have hm0 : m = 0 := by
      by_contra hm_ne
      have hXdvdG : MvPolynomial.X (Fin.last n) ∣ G := by
        rw [hG_eq]
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
        exact ⟨MvPolynomial.C c * (MvPolynomial.X (Fin.last n)) ^ m', by rw [pow_succ']; ring⟩
      have hXdvdT : MvPolynomial.X (Fin.last n) ∣ homogWith (Di i₀) (Φ.term i₀) := by
        rw [hi₀_eq]; exact hXdvdG.trans (hGdvd i₀)
      rw [← (hterm_homog i₀).1] at hXdvdT
      have hXirr : Irreducible (MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) K) := by
        refine ⟨?_, fun a b hab => ?_⟩
        · intro hu
          have h0 := degreeOf_eq_zero_of_dvd hu.dvd one_ne_zero (Fin.last n)
            (MvPolynomial.degreeOf_one (Fin.last n))
          rw [MvPolynomial.degreeOf_X_self] at h0
          omega
        · have hab' : U0.quotMap a * U0.quotMap b = U0.quotMap (MvPolynomial.X (Fin.last n)) := by
            rw [← map_mul, ← hab]
          have hne' : U0.quotMap (MvPolynomial.X (Fin.last n)) ≠ 0 := fun h0 =>
            MvPolynomial.X_ne_zero (Fin.last n) (hU0_inj (by simpa using h0))
          have hhom' : IsQuotForm U0 1 (U0.quotMap (MvPolynomial.X (Fin.last n))) :=
            ⟨MvPolynomial.X (Fin.last n), MvPolynomial.isHomogeneous_X K (Fin.last n), rfl⟩
          rcases isQuotForm_of_mul_eq U0 hab' hne' hhom' with ⟨ma, mb, hsum, hma, hmb⟩
          have hunit_of_zero : ∀ x : MvPolynomial (Fin (n + 1)) K,
              x ≠ 0 → IsQuotForm U0 0 (U0.quotMap x) → IsUnit x := by
            intro x hx h0
            rcases (isQuotForm_zero_iff U0 (U0.quotMap x)).mp h0 with ⟨cx, hcx⟩
            have hxC : x = MvPolynomial.C cx := hU0_inj hcx.symm
            rw [hxC]
            refine (isUnit_iff_ne_zero.mpr ?_).map MvPolynomial.C
            intro hc0; exact hx (by rw [hxC, hc0, map_zero])
          have ha_ne : a ≠ 0 := by rintro rfl; simp at hab
          have hb_ne : b ≠ 0 := by rintro rfl; simp at hab
          by_cases hma0 : ma = 0
          · exact Or.inl (hunit_of_zero a ha_ne (hma0 ▸ hma))
          · have hmb0 : mb = 0 := by omega
            exact Or.inr (hunit_of_zero b hb_ne (hmb0 ▸ hmb))
      have hXprime : Prime (MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) K) :=
        UniqueFactorizationMonoid.irreducible_iff_prime.mp hXirr
      have hdvd_mem : ∀ (l : List (MvPolynomial (Fin (n + 1)) K)),
          MvPolynomial.X (Fin.last n) ∣ l.prod → ∃ q ∈ l, MvPolynomial.X (Fin.last n) ∣ q := by
        intro l
        induction l with
        | nil => intro h; exact absurd (isUnit_of_dvd_one h) hXprime.not_isUnit
        | cons a l ih =>
          rw [List.prod_cons]; intro h
          rcases hXprime.dvd_or_dvd h with ha | hl
          · exact ⟨a, List.mem_cons_self, ha⟩
          · rcases ih hl with ⟨q, hql, hq⟩; exact ⟨q, List.mem_cons_of_mem a hql, hq⟩
      rcases hdvd_mem _ hXdvdT with ⟨q, hq_mem, hXq⟩
      rcases List.mem_map.mp hq_mem with ⟨p, hp_mem, rfl⟩
      exact not_X_last_dvd_homogWith_self (Φ.factor_ne_zero i₀ p hp_mem) hXq
    rw [hm0, pow_zero, mul_one] at hG_eq
    rw [hg_eq, hG_eq]
    exact ((isUnit_iff_ne_zero.mpr hc_ne).map MvPolynomial.C).map U0.quotMap
  -- Apply MainQuotBound at U0
  obtain ⟨hFD, hRank⟩ := hBound K (n + 1) (by omega) U0 C hU0_strong hC_simple hC_min hC_eval
  rw [hU0_dim] at hRank
  -- Lift finrank K (span K C.irredSet) ≤ ξ 0 to Φ.HasAlgRankLe (ξ 0)
  let W := Submodule.span K C.irredSet
  let m := Module.finrank K W
  have hm_le : m ≤ ξ (fun _ => 0) := hRank
  let B := Module.finBasis K W
  let ψ : U0.quotRing →ₐ[K] MvPolynomial (Fin n) K := dehomog.comp e0.symm.toAlgHom
  let b : Fin m → MvPolynomial (Fin n) K := fun u => ψ (B u).1
  let A : Subalgebra K (MvPolynomial (Fin n) K) := Algebra.adjoin K (Set.range b)
  have hmem_A : ∀ p ∈ Φ.bottomPolys, p ∈ A := by
    rintro p ⟨i, hp_mem⟩
    let hp_hom : U0.quotRing := U0.quotMap (homogWith p.totalDegree p)
    have hp_hom_ne : hp_hom ≠ 0 := by
      intro h0
      have hP0 : homogWith p.totalDegree p = 0 := hU0_inj (by simpa [hp_hom] using h0)
      exact Φ.factor_ne_zero i p hp_mem (by rw [← dehomog_homogWith p.totalDegree p, hP0, map_zero])
    have hp_dvd : hp_hom ∣ C.term i := by
      have hmem_f : hp_hom ∈ C.factors i := by
        refine List.mem_map_of_mem ?_
        exact List.mem_append_right _ (List.mem_map_of_mem hp_mem)
      exact List.dvd_prod hmem_f
    rcases UniqueFactorizationMonoid.exists_prime_factors hp_hom hp_hom_ne with ⟨fac, hfac_p, hfac_assoc⟩
    rcases hfac_assoc with ⟨u, hu⟩
    have hp_eq : p = ψ hp_hom := by
      simp [ψ, hp_hom, e0, dehomog_homogWith]
    rw [hp_eq, ← hu, map_mul, map_multiset_prod]
    refine A.mul_mem ?_ ?_
    · refine A.multiset_prod_mem fun y hy => ?_
      rcases Multiset.mem_map.mp hy with ⟨q, hq_fac, rfl⟩
      have hq_irr : Irreducible q := (hfac_p q hq_fac).irreducible
      have hq_dvd : q ∣ C.term i := by
        have h1 : q ∣ hp_hom := by
          rw [← hu]; exact dvd_mul_of_dvd_left (Multiset.dvd_prod hq_fac) _
        exact h1.trans hp_dvd
      have hq_W : q ∈ W := Submodule.subset_span ⟨hq_irr, i, hq_dvd⟩
      have hq_span : (⟨q, hq_W⟩ : W) = ∑ j : Fin m, B.repr ⟨q, hq_W⟩ j • B j :=
        (B.sum_repr ⟨q, hq_W⟩).symm
      have hq_eq : q = ∑ j : Fin m, B.repr ⟨q, hq_W⟩ j • (B j).1 := by
        have h1 := congrArg W.subtype hq_span
        simp only [map_sum, map_smul] at h1
        exact h1
      rw [hq_eq, map_sum]
      refine A.sum_mem fun j _ => ?_
      rw [map_smul]
      exact A.smul_mem (Algebra.subset_adjoin ⟨j, rfl⟩) _
    · have hu0 : IsQuotForm U0 0 (u : U0.quotRing) := isQuotForm_zero_of_isUnit U0 u.isUnit
      rcases (isQuotForm_zero_iff U0 (u : U0.quotRing)).mp hu0 with ⟨c, hc⟩
      rw [← hc, AlgHom.commutes]
      exact A.algebraMap_mem c
  intro r f hf_mem hf_indep
  let fA : Fin r → A := fun j => ⟨f j, hmem_A (f j) (hf_mem j)⟩
  have hfA_indep : AlgebraicIndependent K fA := by
    rw [algebraicIndependent_iff_injective_aeval] at hf_indep ⊢
    intro P₁ P₂ hEq
    apply hf_indep
    have hcomp : MvPolynomial.aeval f = A.val.comp (MvPolynomial.aeval fA) := by
      ext j; simp [fA]
    rw [hcomp, AlgHom.comp_apply, AlgHom.comp_apply, hEq]
  have hr_le_trdeg : (r : Cardinal) ≤ Algebra.trdeg K A := by
    have := hfA_indep.cardinalMk_le_trdeg
    simpa using this
  let sA : Set A := Set.range fun u : Fin m => (⟨b u, Algebra.subset_adjoin ⟨u, rfl⟩⟩ : A)
  have hadj_top : Algebra.adjoin K sA = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hle : A ≤ (Algebra.adjoin K sA).map A.val := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨u, rfl⟩
      exact ⟨⟨b u, Algebra.subset_adjoin ⟨u, rfl⟩⟩, Algebra.subset_adjoin ⟨u, rfl⟩, rfl⟩
    rcases hle hx with ⟨y, hy, hyx⟩
    have : y = ⟨x, hx⟩ := Subtype.ext hyx
    exact this ▸ hy
  have halg : Algebra.IsAlgebraic (Algebra.adjoin K sA) A := by
    rw [hadj_top]
    constructor
    intro x
    exact ⟨Polynomial.X - Polynomial.C ⟨x, trivial⟩, Polynomial.X_sub_C_ne_zero _, by simp⟩
  have htrdeg_le : Algebra.trdeg K A ≤ (m : Cardinal) := by
    calc Algebra.trdeg K A ≤ Cardinal.mk sA :=
          Algebra.IsAlgebraic.trdeg_le_cardinalMk K sA
      _ ≤ Cardinal.mk (Fin m) := Cardinal.mk_range_le
      _ = (m : Cardinal) := by simp
  have hrm : (r : Cardinal) ≤ (m : Cardinal) := le_trans hr_le_trdeg htrdeg_le
  exact le_trans (Nat.cast_le.mp hrm) hm_le

/-- In a UFD, `q ∈ symmDiffSet T₁ T₂` iff `q` is irreducible and has different multiplicities
in `T₁` and `T₂`. -/
private lemma mem_symmDiffSet_iff_emultiplicity_ne {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {T₁ T₂ q : R} (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0) :
    q ∈ symmDiffSet T₁ T₂ ↔ Irreducible q ∧ emultiplicity q T₁ ≠ emultiplicity q T₂ := by
  constructor
  · rintro ⟨hq, n, hn⟩
    refine ⟨hq, fun heq => hn ?_⟩
    rw [pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity, heq]
  · rintro ⟨hq, hne⟩
    refine ⟨hq, ?_⟩
    have hfin1 : FiniteMultiplicity q T₁ :=
      FiniteMultiplicity.of_not_isUnit hq.not_isUnit hT₁
    have hfin2 : FiniteMultiplicity q T₂ :=
      FiniteMultiplicity.of_not_isUnit hq.not_isUnit hT₂
    rw [hfin1.emultiplicity_eq_multiplicity, hfin2.emultiplicity_eq_multiplicity] at hne
    have hne' : multiplicity q T₁ ≠ multiplicity q T₂ := fun h => hne (by rw [h])
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · refine ⟨multiplicity q T₂, ?_⟩
      rw [pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity,
        hfin1.emultiplicity_eq_multiplicity, hfin2.emultiplicity_eq_multiplicity]
      simp only [Nat.cast_le, le_rfl, iff_true, not_le]
      exact hlt
    · refine ⟨multiplicity q T₁, ?_⟩
      rw [pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity,
        hfin1.emultiplicity_eq_multiplicity, hfin2.emultiplicity_eq_multiplicity]
      simp only [Nat.cast_le, le_rfl, true_iff, not_le]
      exact hgt

/-- **Lemma 1.5(a)–(b)**: Dividing a minimal homogeneous identity in a positively graded UFD
`U.quotRing` by `gcd(T_1, ..., T_k)` yields a simple minimal `QuotCircuit U k d` with the same
pairwise symmetric differences `symmDiffSet`. -/
theorem gcd_simplify_circuit {K : Type} [Field K] {N e k d : ℕ}
    {U : GradedSubspace K N e}
    [IsDomain U.quotRing] [UniqueFactorizationMonoid U.quotRing]
    (hk : 2 ≤ k) (C : QuotCircuit U k d)
    (hMin : C.IsMinimal) (hEval : C.eval = 0) :
    ∃ (C' : QuotCircuit U k d) (G : U.quotRing),
      G ≠ 0 ∧
      C'.IsSimple ∧ C'.IsMinimal ∧ C'.eval = 0 ∧
      (∀ i : Fin k, G * C'.term i = C.term i) ∧
      (∀ i j : Fin k, symmDiffSet (C'.term i) (C'.term j) = symmDiffSet (C.term i) (C.term j)) ∧
      C'.irredSet ⊆ C.irredSet := by
  classical
  let : StrongNormalizationMonoid U.quotRing := UniqueFactorizationMonoid.strongNormalizationMonoid
  let : NormalizedGCDMonoid U.quotRing :=
    UniqueFactorizationMonoid.toNormalizedGCDMonoid U.quotRing
  have hterm_ne : ∀ i : Fin k, C.term i ≠ 0 := fun i =>
    List.prod_ne_zero fun h0 => C.factor_ne_zero i 0 h0 rfl
  let G : U.quotRing := Finset.univ.gcd C.term
  have hGdvd : ∀ i : Fin k, G ∣ C.term i := fun i => Finset.gcd_dvd (Finset.mem_univ i)
  have hGne : G ≠ 0 := by
    intro h0
    have i0 : Fin k := ⟨0, by omega⟩
    have hd := hGdvd i0
    rw [h0, zero_dvd_iff] at hd
    exact hterm_ne i0 hd
  have hquot : ∀ i : Fin k, ∃ t : U.quotRing, G * t = C.term i := fun i => by
    rcases hGdvd i with ⟨t, ht⟩
    exact ⟨t, ht.symm⟩
  choose t ht using hquot
  have ht_ne : ∀ i : Fin k, t i ≠ 0 := fun i h0 => by
    have := ht i
    rw [h0, mul_zero] at this
    exact hterm_ne i this.symm
  -- Factor each `t i` into a unit times a list of irreducibles
  have hfac : ∀ i : Fin k, ∃ L : List U.quotRing,
      L.prod = t i ∧ (∀ p ∈ L, p ≠ 0) ∧ (∀ p ∈ L, ∃ dp, dp ≤ d ∧ IsQuotForm U dp p) := by
    intro i
    rcases UniqueFactorizationMonoid.exists_prime_factors (t i) (ht_ne i) with ⟨f, hf_irr, hf_assoc⟩
    rcases hf_assoc with ⟨u, hu⟩
    -- `f.prod * u = t i`, so `((u : U.quotRing) :: f.toList).prod = t i`
    refine ⟨(u : U.quotRing) :: f.toList, ?_, ?_, ?_⟩
    · simp only [List.prod_cons, Multiset.prod_toList, mul_comm (u : U.quotRing), hu]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact u.ne_zero
      · exact (hf_irr p (Multiset.mem_toList.mp hp')).ne_zero
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨0, Nat.zero_le d, isQuotForm_zero_of_isUnit U u.isUnit⟩
      · have hp_prime : Prime p := hf_irr p (Multiset.mem_toList.mp hp')
        have hp_dvd_t : p ∣ t i := by
          rw [← hu]
          exact dvd_mul_of_dvd_left (Multiset.dvd_prod (Multiset.mem_toList.mp hp')) _
        have hp_dvd_term : p ∣ (C.factors i).prod := by
          change p ∣ C.term i
          rw [← ht i]
          exact dvd_mul_of_dvd_right hp_dvd_t G
        have hdvd_mem : ∀ (l : List U.quotRing), p ∣ l.prod → ∃ q ∈ l, p ∣ q := by
          intro l
          induction l with
          | nil => intro h; exact absurd (isUnit_of_dvd_one h) hp_prime.not_isUnit
          | cons a l ih =>
            rw [List.prod_cons]
            intro h
            rcases hp_prime.dvd_or_dvd h with ha | hl
            · exact ⟨a, List.mem_cons_self, ha⟩
            · rcases ih hl with ⟨q, hql, hq⟩
              exact ⟨q, List.mem_cons_of_mem a hql, hq⟩
        rcases hdvd_mem (C.factors i) hp_dvd_term with ⟨q, hq_mem, hp_dvd_q⟩
        rcases C.factor_homog i q hq_mem with ⟨dq, hdq_le, hq_hom⟩
        rcases hp_dvd_q with ⟨r, hr⟩
        rcases isQuotForm_of_mul_eq U hr.symm (C.factor_ne_zero i q hq_mem) hq_hom with
          ⟨mp, mr, hsum, hmp, _⟩
        exact ⟨mp, by omega, hmp⟩
  choose L hL_prod hL_ne hL_hom using hfac
  let C' : QuotCircuit U k d :=
    { factors := L
      factor_ne_zero := hL_ne
      factor_homog := hL_hom }
  have hC'_term : ∀ i : Fin k, C'.term i = t i := hL_prod
  refine ⟨C', G, hGne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- C'.IsSimple
    intro g hg
    have hGg : ∀ i : Fin k, G * g ∣ C.term i := fun i => by
      rw [← ht i, ← hC'_term i]
      exact mul_dvd_mul_left G (hg i)
    have hGg_dvd : G * g ∣ G := Finset.dvd_gcd fun i _ => hGg i
    rcases hGg_dvd with ⟨h, hh⟩
    have h1 : g * h = 1 := by
      apply mul_left_cancel₀ hGne
      calc G * (g * h) = G * g * h := (mul_assoc G g h).symm
        _ = G := hh.symm
        _ = G * 1 := (mul_one G).symm
    exact isUnit_iff_exists_inv.mpr ⟨h, h1⟩
  · -- C'.IsMinimal
    intro S hSne hSuniv hS0
    apply hMin S hSne hSuniv
    have : ∑ i ∈ S, C.term i = G * ∑ i ∈ S, C'.term i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hC'_term i, ht i]
    rw [this, hS0, mul_zero]
  · -- C'.eval = 0
    apply mul_left_cancel₀ hGne
    rw [mul_zero]
    calc G * C'.eval = ∑ i : Fin k, G * C'.term i := by
          rw [QuotCircuit.eval, Finset.mul_sum]
      _ = ∑ i : Fin k, C.term i := Finset.sum_congr rfl fun i _ => by rw [hC'_term i, ht i]
      _ = C.eval := rfl
      _ = 0 := hEval
  · -- G * C'.term i = C.term i
    intro i; rw [hC'_term i, ht i]
  · -- symmDiffSet equality
    intro i j
    ext q
    rw [mem_symmDiffSet_iff_emultiplicity_ne (by rw [hC'_term]; exact ht_ne i)
      (by rw [hC'_term]; exact ht_ne j),
      mem_symmDiffSet_iff_emultiplicity_ne (hterm_ne i) (hterm_ne j)]
    refine and_congr_right fun hq => ?_
    have hqp : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq
    have hfinG : FiniteMultiplicity q G :=
      FiniteMultiplicity.of_not_isUnit hq.not_isUnit hGne
    rw [← ht i, ← ht j, ← hC'_term i, ← hC'_term j,
      emultiplicity_mul hqp, emultiplicity_mul hqp,
      hfinG.emultiplicity_eq_multiplicity]
    constructor
    · intro hne heq
      exact hne (WithTop.add_left_cancel (ENat.natCast_ne_top _) heq)
    · intro hne heq
      exact hne (congrArg ((multiplicity q G : ℕ∞) + ·) heq)
  · -- C'.irredSet ⊆ C.irredSet
    rintro q ⟨hq, i, hdvd⟩
    refine ⟨hq, i, ?_⟩
    rw [← ht i, ← hC'_term i]
    exact dvd_mul_of_dvd_right hdvd G

/-- **Lemma 1.5(c) (Multiplicity Transfer)**: If `Φ : U.quotRing →ₐ[K] U'.quotRing` is a
homomorphism between UFDs with `Φ T₁ ≠ 0`, `Φ T₂ ≠ 0`, `P ∈ symmDiffSet T₁ T₂`, and `Q` is an
irreducible divisor of `Φ P` that does not divide `Φ F` for any `F ∈ symmDiffSet T₁ T₂` non-associate
to `P`, then `Q ∈ symmDiffSet (Φ T₁) (Φ T₂)`. -/
theorem multiplicity_transfer {K : Type} [Field K] {N N' e e' : ℕ}
    {U : GradedSubspace K N e} {U' : GradedSubspace K N' e'}
    [IsDomain U.quotRing] [UniqueFactorizationMonoid U.quotRing]
    [IsDomain U'.quotRing] [UniqueFactorizationMonoid U'.quotRing]
    (Φ : U.quotRing →ₐ[K] U'.quotRing)
    {T₁ T₂ P Q : U.quotRing} (hT₁ : T₁ ≠ 0) (hT₂ : T₂ ≠ 0)
    (hΦ₁ : Φ T₁ ≠ 0) (hΦ₂ : Φ T₂ ≠ 0)
    (hP : P ∈ symmDiffSet T₁ T₂)
    {Q' : U'.quotRing} (hQ' : Irreducible Q') (hdvd : Q' ∣ Φ P)
    (hAvoid : ∀ F ∈ symmDiffSet T₁ T₂, ¬ Associated F P → ¬ Q' ∣ Φ F) :
    Q' ∈ symmDiffSet (Φ T₁) (Φ T₂) := by
  classical
  let : StrongNormalizationMonoid U.quotRing := UniqueFactorizationMonoid.strongNormalizationMonoid
  let : NormalizedGCDMonoid U.quotRing :=
    UniqueFactorizationMonoid.toNormalizedGCDMonoid U.quotRing
  rw [mem_symmDiffSet_iff_emultiplicity_ne hΦ₁ hΦ₂]
  refine ⟨hQ', ?_⟩
  have hQ'p : Prime Q' := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ'
  -- Express `emultiplicity Q' (Φ T)` as a sum over `normalizedFactors T`
  have hmul_sum : ∀ T : U.quotRing, T ≠ 0 →
      emultiplicity Q' (Φ T) =
        ((UniqueFactorizationMonoid.normalizedFactors T).map
          (fun F => emultiplicity Q' (Φ F))).sum := by
    intro T hT
    have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hT
    rcases hassoc with ⟨u, hu⟩
    have hΦT : Φ T = Φ (UniqueFactorizationMonoid.normalizedFactors T).prod * Φ u := by
      rw [← map_mul, hu]
    rw [hΦT, emultiplicity_mul hQ'p,
      emultiplicity_eq_zero.mpr (fun hd => hQ'p.not_isUnit (isUnit_of_dvd_unit hd (u.isUnit.map Φ))),
      add_zero, map_multiset_prod]
    -- induction on multiset
    generalize UniqueFactorizationMonoid.normalizedFactors T = s
    induction s using Multiset.induction_on with
    | empty =>
      simp [emultiplicity_eq_zero.mpr (fun hd => hQ'p.not_isUnit (isUnit_of_dvd_one hd))]
    | @cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
        emultiplicity_mul hQ'p, ih]
  let f₁ := UniqueFactorizationMonoid.normalizedFactors T₁
  let f₂ := UniqueFactorizationMonoid.normalizedFactors T₂
  let S : Finset U.quotRing := f₁.toFinset ∪ f₂.toFinset
  have hsum_finset : ∀ (f : Multiset U.quotRing), f.toFinset ⊆ S →
      (f.map (fun F => emultiplicity Q' (Φ F))).sum =
        ∑ F ∈ S, (f.count F : ℕ∞) * emultiplicity Q' (Φ F) := by
    intro f hf
    have h1 : (f.map (fun F => emultiplicity Q' (Φ F))).sum =
        ∑ F ∈ f.toFinset, (f.count F : ℕ∞) * emultiplicity Q' (Φ F) := by
      -- easier by induction on f
      clear hf
      induction f using Multiset.induction_on with
      | empty => simp
      | @cons a s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, ih]
        by_cases ha : a ∈ s.toFinset
        · have hto : (a ::ₘ s).toFinset = s.toFinset := by
            ext x; simp only [Multiset.mem_toFinset, Multiset.mem_cons]
            exact ⟨fun h => h.elim (fun hx => hx ▸ Multiset.mem_toFinset.mp ha) id, Or.inr⟩
          rw [hto]
          rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ ha]
          have hrest : ∑ x ∈ s.toFinset.erase a, ((a ::ₘ s).count x : ℕ∞) * emultiplicity Q' (Φ x) =
              ∑ x ∈ s.toFinset.erase a, (s.count x : ℕ∞) * emultiplicity Q' (Φ x) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
          rw [hrest, Multiset.count_cons_self, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          ac_rfl
        · have hto : (a ::ₘ s).toFinset = insert a s.toFinset := by
            ext x; simp [Multiset.mem_toFinset]
          rw [hto, Finset.sum_insert ha, Multiset.count_cons_self,
            Multiset.count_eq_zero.mpr (by simpa using ha), zero_add, Nat.cast_one, one_mul]
          congr 1
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxa : x ≠ a := fun h => ha (h ▸ hx)
          rw [Multiset.count_cons_of_ne hxa]
    rw [h1]
    refine Finset.sum_subset hf fun x _ hx => ?_
    rw [Multiset.count_eq_zero.mpr (by simpa using hx), Nat.cast_zero, zero_mul]
  rw [hmul_sum T₁ hT₁, hmul_sum T₂ hT₂,
    hsum_finset f₁ Finset.subset_union_left, hsum_finset f₂ Finset.subset_union_right]
  -- Let P₀ = normalize P
  let P₀ : U.quotRing := normalize P
  have hP_irr : Irreducible P := hP.1
  have hP₀_assoc : Associated P₀ P := normalize_associated P
  have hP₀_irr : Irreducible P₀ := hP₀_assoc.irreducible_iff.mpr hP_irr
  have hcount_eq_mult : ∀ (T : U.quotRing) (hT : T ≠ 0) (F : U.quotRing),
      Irreducible F → normalize F = F →
      ((UniqueFactorizationMonoid.normalizedFactors T).count F : ℕ∞) = emultiplicity F T := by
    intro T hT F hF hFn
    have hfin : FiniteMultiplicity F T :=
      FiniteMultiplicity.of_not_isUnit hF.not_isUnit hT
    rw [hfin.emultiplicity_eq_multiplicity]
    congr 1
    rw [UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hF, hFn]
  have hP₀_count_ne : f₁.count P₀ ≠ f₂.count P₀ := by
    intro heq
    have hP₀_mem : P₀ ∈ symmDiffSet T₁ T₂ := by
      rw [mem_symmDiffSet_iff_emultiplicity_ne hT₁ hT₂] at hP ⊢
      refine ⟨hP₀_irr, ?_⟩
      rw [emultiplicity_eq_of_associated_left hP₀_assoc.symm,
        emultiplicity_eq_of_associated_left hP₀_assoc.symm]
      exact hP.2
    rw [mem_symmDiffSet_iff_emultiplicity_ne hT₁ hT₂] at hP₀_mem
    have h1 := hcount_eq_mult T₁ hT₁ P₀ hP₀_irr (normalize_idem P)
    have h2 := hcount_eq_mult T₂ hT₂ P₀ hP₀_irr (normalize_idem P)
    exact hP₀_mem.2 (by rw [← h1, ← h2, heq])
  have hP₀_mem_S : P₀ ∈ S := by
    by_contra hnot
    have h1 : f₁.count P₀ = 0 := Multiset.count_eq_zero.mpr (fun h => hnot (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr h)))
    have h2 : f₂.count P₀ = 0 := Multiset.count_eq_zero.mpr (fun h => hnot (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr h)))
    exact hP₀_count_ne (h1.trans h2.symm)
  -- Split off P₀ from both sums
  rw [← Finset.add_sum_erase _ _ hP₀_mem_S, ← Finset.add_sum_erase _ _ hP₀_mem_S]
  -- Every F ∈ S.erase P₀ has equal terms
  have hrest_eq :
      ∑ F ∈ S.erase P₀, (f₁.count F : ℕ∞) * emultiplicity Q' (Φ F) =
      ∑ F ∈ S.erase P₀, (f₂.count F : ℕ∞) * emultiplicity Q' (Φ F) := by
    refine Finset.sum_congr rfl fun F hF => ?_
    have hFP₀ : F ≠ P₀ := Finset.ne_of_mem_erase hF
    have hFS : F ∈ S := Finset.mem_of_mem_erase hF
    have hF_irr : Irreducible F := by
      rcases Finset.mem_union.mp hFS with h1 | h2
      · exact UniqueFactorizationMonoid.irreducible_of_normalized_factor F (Multiset.mem_toFinset.mp h1)
      · exact UniqueFactorizationMonoid.irreducible_of_normalized_factor F (Multiset.mem_toFinset.mp h2)
    have hF_norm : normalize F = F := by
      rcases Finset.mem_union.mp hFS with h1 | h2
      · exact UniqueFactorizationMonoid.normalize_normalized_factor F (Multiset.mem_toFinset.mp h1)
      · exact UniqueFactorizationMonoid.normalize_normalized_factor F (Multiset.mem_toFinset.mp h2)
    by_cases hcnt : f₁.count F = f₂.count F
    · rw [hcnt]
    · have hF_symm : F ∈ symmDiffSet T₁ T₂ := by
        rw [mem_symmDiffSet_iff_emultiplicity_ne hT₁ hT₂]
        refine ⟨hF_irr, ?_⟩
        rw [← hcount_eq_mult T₁ hT₁ F hF_irr hF_norm, ← hcount_eq_mult T₂ hT₂ F hF_irr hF_norm]
        exact fun h => hcnt (Nat.cast_injective h)
      have hF_not_assoc : ¬ Associated F P := by
        intro hass
        apply hFP₀
        have := normalize_eq_normalize_iff.mpr hass.dvd_dvd
        rwa [hF_norm] at this
      have hndvd : ¬ Q' ∣ Φ F := hAvoid F hF_symm hF_not_assoc
      rw [emultiplicity_eq_zero.mpr hndvd, mul_zero, mul_zero]
  rw [hrest_eq]
  -- Show the rest sum is finite (not ⊤)
  have hrest_ne_top :
      ∑ F ∈ S.erase P₀, (f₂.count F : ℕ∞) * emultiplicity Q' (Φ F) ≠ ⊤ := by
    have hfin2 : FiniteMultiplicity Q' (Φ T₂) :=
      FiniteMultiplicity.of_not_isUnit hQ'.not_isUnit hΦ₂
    have hle : ∑ F ∈ S.erase P₀, (f₂.count F : ℕ∞) * emultiplicity Q' (Φ F) ≤
        emultiplicity Q' (Φ T₂) := by
      rw [hmul_sum T₂ hT₂, hsum_finset f₂ Finset.subset_union_right,
        ← Finset.add_sum_erase _ _ hP₀_mem_S]
      exact le_add_self
    exact ne_top_of_le_ne_top (by rw [hfin2.emultiplicity_eq_multiplicity]; exact ENat.natCast_ne_top _) hle
  -- Show the P₀ terms are unequal
  have hP₀_dvd : Q' ∣ Φ P₀ := by
    rcases hP₀_assoc with ⟨u, hu⟩
    have hΦP : Φ P = Φ P₀ * Φ u := by rw [← map_mul, hu]
    rw [hΦP] at hdvd
    exact (hQ'p.dvd_mul.mp hdvd).resolve_right
      (fun h => hQ'p.not_isUnit (isUnit_of_dvd_unit h (u.isUnit.map Φ)))
  have hΦP₀_ne : Φ P₀ ≠ 0 := by
    intro h0
    rcases Finset.mem_union.mp hP₀_mem_S with h1 | h2
    · have hd := Multiset.dvd_prod (Multiset.mem_toFinset.mp h1)
      rcases UniqueFactorizationMonoid.prod_normalizedFactors hT₁ with ⟨u, hu⟩
      have hd1 : P₀ ∣ T₁ := by rw [← hu]; exact dvd_mul_of_dvd_left hd _
      rcases hd1 with ⟨r, hr⟩
      exact hΦ₁ (by rw [hr, map_mul, h0, zero_mul])
    · have hd := Multiset.dvd_prod (Multiset.mem_toFinset.mp h2)
      rcases UniqueFactorizationMonoid.prod_normalizedFactors hT₂ with ⟨u, hu⟩
      have hd2 : P₀ ∣ T₂ := by rw [← hu]; exact dvd_mul_of_dvd_left hd _
      rcases hd2 with ⟨r, hr⟩
      exact hΦ₂ (by rw [hr, map_mul, h0, zero_mul])
  have hfinP₀ : FiniteMultiplicity Q' (Φ P₀) :=
    FiniteMultiplicity.of_not_isUnit hQ'.not_isUnit hΦP₀_ne
  have hmP₀_pos : 0 < multiplicity Q' (Φ P₀) := by
    have h1 : ((1 : ℕ) : ℕ∞) ≤ emultiplicity Q' (Φ P₀) := by
      rw [← pow_dvd_iff_le_emultiplicity, pow_one]; exact hP₀_dvd
    rw [hfinP₀.emultiplicity_eq_multiplicity] at h1
    exact Nat.cast_le.mp h1
  intro heq
  have hcancel := WithTop.add_right_cancel hrest_ne_top heq
  rw [hfinP₀.emultiplicity_eq_multiplicity, ← Nat.cast_mul, ← Nat.cast_mul] at hcancel
  have hnat : f₁.count P₀ * multiplicity Q' (Φ P₀) = f₂.count P₀ * multiplicity Q' (Φ P₀) :=
    Nat.cast_injective hcancel
  exact hP₀_count_ne (Nat.eq_of_mul_eq_mul_right hmP₀_pos hnat)

end Depth4RankBound
